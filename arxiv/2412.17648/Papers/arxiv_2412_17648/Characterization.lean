module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary and K. V. Krishna,
"Characterization of Word-Representable Graphs using Modular Decomposition",
arXiv:2412.17648v1, https://arxiv.org/abs/2412.17648v1. Original paper copyright (c) 2024
Tithi Dwary and K. V. Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2412_17648/README.md.
-/

public import Papers.arxiv_2412_17648.ModuleTheorems

/-!
# Modular Decomposition and Lexicographic Product Characterizations of Word-Representable Graphs

This module establishes the characterization of word-representable graphs and their representation
numbers under lexicographic products and modular decomposition, completing the main results of
Dwary and Krishna (`arXiv:2412.17648v1`).

## Main declarations

* **Disjoint sums and Gallai graph substitutions**:
  `Papers.arxiv_2412_17648.IsKWordRepresentable.sum`,
  `Papers.arxiv_2412_17648.IsWordRepresentable.sum`,
  `Papers.arxiv_2412_17648.isWordRepresentable_sum_iff`,
  `Papers.arxiv_2412_17648.IsKWordRepresentable.subst`,
  `Papers.arxiv_2412_17648.IsWordRepresentable.subst`,
  `Papers.arxiv_2412_17648.IsKPermRepresentable.subst`.
* **Lexicographic products (`G.lexProd G'`)**:
  `Papers.arxiv_2412_17648.IsWordRepresentable.lexProd`,
  `Papers.arxiv_2412_17648.representationNumber_lexProd_le`,
  `Papers.arxiv_2412_17648.isWordRepresentable_lexProd_iff`,
  `Papers.arxiv_2412_17648.representationNumber_lexProd_eq`,
  `Papers.arxiv_2412_17648.representationNumber_lexProd`,
  `Papers.arxiv_2412_17648.IsComparabilityGraph.lexProd`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_lexProd_iff`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_lexProd_eq`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_lexProd`.
* **Proper modules and modular decomposition (`G.IsModularPartition P`)**:
  `Papers.arxiv_2412_17648.IsModule.isKPermRepresentable_induce_of_connected`,
  `Papers.arxiv_2412_17648.IsModule.permRepresentationNumber_induce_le`,
  `Papers.arxiv_2412_17648.IsModule.isComparabilityGraph_induce_of_connected`,
  `Papers.arxiv_2412_17648.IsModule.isComparabilityGraph_induce_of_not_isTrivialModule`,
  `Papers.arxiv_2412_17648.IsModularPartition.nontrivial_iff_forall_ne_univ`,
  `Papers.arxiv_2412_17648.IsModularPartition.isWordRepresentable_iff`,
  `Papers.arxiv_2412_17648.IsModularPartition.representationNumber_eq_sup`,
  `Papers.arxiv_2412_17648.IsModularPartition.permRepresentationNumber_eq_sup`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition.isWordRepresentable_iff`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition.representationNumber_eq_sup`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition.permRepresentationNumber_eq_sup`,
  `not_isWordRepresentable_of_exists_isMaximalStrongModule_not_isComparabilityGraph`,
  `Papers.arxiv_2412_17648.isWordRepresentable_iff_maximalStrongModule`.
* **Intended-domain benchmark and hypothesis-sharpness witnesses**:
  `Papers.arxiv_2412_17648.lexProd_fin_one_cycleGraph_five_isWordRepresentable`,
  `Papers.arxiv_2412_17648.representationNumber_lexProd_fin_one_cycleGraph_six_ne`,
  `Papers.arxiv_2412_17648.isWordRepresentable_bot_fin_two_lexProd_cycleGraph_five`,
  `Papers.arxiv_2412_17648.lexProd_disconnected_sharpness`,
  `Papers.arxiv_2412_17648.mod_word_rp_disconnected_sharpness`,
  `Papers.arxiv_2412_17648.modularPartition_unit_univ_erratum`,
  `Papers.arxiv_2412_17648.modularPartition_unit_univ_representationNumber_erratum`,
  `Papers.arxiv_2412_17648.representationNumber_replaceWithModule_cycleGraph_five_cycleGraph_six`.

## Source correspondence

* Section 2, Theorem 6 (`main.tex` lines 234--240):
  `Papers.arxiv_2412_17648.IsWordRepresentable.lexProd`,
  `Papers.arxiv_2412_17648.representationNumber_lexProd_le`,
  `Papers.arxiv_2412_17648.isWordRepresentable_lexProd_iff`,
  `Papers.arxiv_2412_17648.representationNumber_lexProd_eq`,
  `Papers.arxiv_2412_17648.representationNumber_lexProd`.
* Section 2, Theorem 7 (`main.tex` lines 244--246):
  `Papers.arxiv_2412_17648.IsComparabilityGraph.lexProd`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_lexProd_iff`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_lexProd_eq`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_lexProd`.
* Section 2, Lemma 1 (`main.tex` lines 251--257):
  `Papers.arxiv_2412_17648.IsModule.isComparabilityGraph_induce_of_connected`,
  `Papers.arxiv_2412_17648.IsModule.isComparabilityGraph_induce_of_not_isTrivialModule`.
* Section 2, Theorem 8 (`main.tex` lines 261--281):
  `Papers.arxiv_2412_17648.IsModularPartition.isWordRepresentable_iff`,
  `Papers.arxiv_2412_17648.IsModularPartition.representationNumber_eq_sup`,
  `Papers.arxiv_2412_17648.IsModularPartition.permRepresentationNumber_eq_sup`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition.isWordRepresentable_iff`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition.representationNumber_eq_sup`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition.permRepresentationNumber_eq_sup`.
* Section 3, Concluding Remarks (`main.tex` line 286):
  `not_isWordRepresentable_of_exists_isMaximalStrongModule_not_isComparabilityGraph`,
  `Papers.arxiv_2412_17648.isWordRepresentable_iff_maximalStrongModule`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17648

open SimpleGraph

/-! ### 1. Disjoint sums and iterative Gallai substitutions -/

section DisjointSumAndSubst

private lemma letterCount_map_of_injective {W V : Type*} {f : W → V} (hf : Function.Injective f)
    (w : List W) (x : W) : letterCount (w.map f) (f x) = letterCount w x := by
  induction w with
  | nil => simp
  | cons y l ih =>
    by_cases hyx : y = x
    · subst hyx; simp [ih]
    · rw [List.map_cons, letterCount_cons_of_ne (hf.ne hyx), letterCount_cons_of_ne hyx, ih]

private lemma wordRestrict_eq_self_of_forall_mem {V : Type*} (w : List V) {B : Set V}
    (hw : ∀ x ∈ w, x ∈ B) : wordRestrict w B = w := by
  induction w with
  | nil => simp
  | cons x l ih =>
    rw [wordRestrict_cons_of_mem (hw x List.mem_cons_self),
      ih fun y hy ↦ hw y (List.mem_cons_of_mem x hy)]

private lemma wordRestrict_eq_nil_of_forall_notMem {V : Type*} (w : List V) {B : Set V}
    (hw : ∀ x ∈ w, x ∉ B) : wordRestrict w B = [] := by
  induction w with
  | nil => simp
  | cons x l ih =>
    rw [wordRestrict_cons_of_notMem (hw x List.mem_cons_self),
      ih fun y hy ↦ hw y (List.mem_cons_of_mem x hy)]

private lemma exists_cons_cons_of_forall_eq {V : Type*} {l : List V} {a : V}
    (hall : ∀ z ∈ l, z = a) (hcnt : 2 ≤ letterCount l a) :
    ∃ tl : List V, l = a :: a :: tl := by
  cases l with
  | nil => simp at hcnt
  | cons z₁ l₁ =>
    rcases hall z₁ List.mem_cons_self with rfl
    cases l₁ with
    | nil => simp at hcnt
    | cons z₂ tl =>
      rcases hall z₂ (List.mem_cons_of_mem _ List.mem_cons_self) with rfl
      exact ⟨tl, rfl⟩

/-- If $G$ and $H$ are $k$-word-representable with $2 \le k$, then their disjoint sum $G \oplus H$
is $k$-word-representable. -/
theorem IsKWordRepresentable.sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hk : 2 ≤ k) (hG : IsKWordRepresentable G k) (hH : IsKWordRepresentable H k) :
    IsKWordRepresentable (G ⊕g H) k := by
  obtain ⟨wG, hunifG, hrepG⟩ := isKWordRepresentable_iff.mp hG
  obtain ⟨wH, hunifH, hrepH⟩ := isKWordRepresentable_iff.mp hH
  let w : List (V ⊕ W) := wG.map Sum.inl ++ wH.map Sum.inr
  have hunif : IsUniformWord w k := isUniformWord_iff.mpr fun z ↦ by
    rcases z with u | v
    · rw [letterCount_append, letterCount_map_of_injective Sum.inl_injective,
        (letterCount_eq_zero_iff_notMem (w := wH.map Sum.inr)).mpr (by simp),
        isUniformWord_iff.mp hunifG u, add_zero]
    · rw [letterCount_append,
        (letterCount_eq_zero_iff_notMem (w := wG.map Sum.inl)).mpr (by simp),
        letterCount_map_of_injective Sum.inr_injective, isUniformWord_iff.mp hunifH v, zero_add]
  have hrest_inl : wordRestrict w (Set.range Sum.inl) = wG.map Sum.inl := by
    rw [wordRestrict_append,
      wordRestrict_eq_self_of_forall_mem _ (by simp),
      wordRestrict_eq_nil_of_forall_notMem _ (by simp), List.append_nil]
  have hrest_inr : wordRestrict w (Set.range Sum.inr) = wH.map Sum.inr := by
    rw [wordRestrict_append,
      wordRestrict_eq_nil_of_forall_notMem _ (by simp),
      wordRestrict_eq_self_of_forall_mem _ (by simp), List.nil_append]
  have hnot_cross : ∀ (u : V) (v : W), ¬ WordAlternates w (.inl u) (.inr v) := by
    intro u v halt
    have hc := (wordAlternates_iff_isChain.mp halt).2.2.2
    let l₁ := wordRestrict (wG.map Sum.inl) ({.inl u, .inr v} : Set (V ⊕ W))
    have hl₁_eq : ∀ z ∈ l₁, z = .inl u := by
      intro z hz
      obtain ⟨hz_mem, hz_pair⟩ := mem_wordRestrict_iff.mp hz
      obtain ⟨u', _, rfl⟩ := List.mem_map.mp hz_mem
      simpa using hz_pair
    have hl₁_cnt : 2 ≤ letterCount l₁ (.inl u) := by
      rw [letterCount_wordRestrict_of_mem _ (by simp),
        letterCount_map_of_injective Sum.inl_injective, isUniformWord_iff.mp hunifG u]
      exact hk
    obtain ⟨tl, htl⟩ := exists_cons_cons_of_forall_eq hl₁_eq hl₁_cnt
    rw [wordRestrict_append, show wordRestrict (wG.map Sum.inl) {.inl u, .inr v} = l₁ from rfl,
      htl, List.cons_append, List.cons_append] at hc
    exact (List.isChain_cons_cons.mp hc).1 rfl
  refine isKWordRepresentable_iff.mpr ⟨w, hunif, representsWord_iff.mpr ⟨fun z ↦ ?_, fun x y ↦ ?_⟩⟩
  · rw [← letterCount_pos_iff_mem, isUniformWord_iff.mp hunif z]
    omega
  · rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
    · rw [sum_adj_inl, hrepG.adj_iff, ← wordAlternates_map_iff Sum.inl_injective, ← hrest_inl,
        wordAlternates_wordRestrict_iff (B := Set.range Sum.inl) ⟨u₁, rfl⟩ ⟨u₂, rfl⟩]
    · exact iff_of_false (by simp) (hnot_cross u₁ v₂)
    · exact iff_of_false (by simp) fun h ↦ hnot_cross u₂ v₁ h.symm
    · rw [sum_adj_inr, hrepH.adj_iff, ← wordAlternates_map_iff Sum.inr_injective, ← hrest_inr,
        wordAlternates_wordRestrict_iff (B := Set.range Sum.inr) ⟨v₁, rfl⟩ ⟨v₂, rfl⟩]

/-- The disjoint sum $G \oplus H$ of two word-representable graphs is word-representable. -/
theorem IsWordRepresentable.sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsWordRepresentable G) (hH : IsWordRepresentable H) :
    IsWordRepresentable (G ⊕g H) := by
  obtain ⟨k₁, hk₁⟩ := isWordRepresentable_iff_exists_isKWordRepresentable.mp hG
  obtain ⟨k₂, hk₂⟩ := isWordRepresentable_iff_exists_isKWordRepresentable.mp hH
  exact ((hk₁.mono ((le_max_left k₁ k₂).trans (le_max_right 2 _))).sum (le_max_left 2 _)
    (hk₂.mono ((le_max_right k₁ k₂).trans (le_max_right 2 _)))).isWordRepresentable

/-- A disjoint sum $G \oplus H$ is word-representable if and only if both $G$ and $H$ are
word-representable. -/
@[simp]
theorem isWordRepresentable_sum_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    IsWordRepresentable (G ⊕g H) ↔ IsWordRepresentable G ∧ IsWordRepresentable H :=
  ⟨fun h ↦ ⟨Embedding.isWordRepresentable Embedding.sumInl h,
      Embedding.isWordRepresentable Embedding.sumInr h⟩,
    fun ⟨hG, hH⟩ ↦ hG.sum hH⟩

/-- If $Q$ is $t$-word-representable and every nonempty fiber graph $H_i$ is permutationally
$t$-representable, then the Gallai substitution `Q.subst H` is $t$-word-representable. -/
theorem IsKWordRepresentable.subst {I : Type*} {W : I → Type*} {Q : SimpleGraph I}
    {H : ∀ i, SimpleGraph (W i)} {t : ℕ} (hW : ∀ i, Nonempty (W i))
    (hQ : IsKWordRepresentable Q t) (hH : ∀ i, IsKPermRepresentable (H i) t) :
    IsKWordRepresentable (Q.subst H) t := by
  classical
  have : Finite I := hQ.finite
  cases nonempty_fintype I
  have hstep : ∀ S : Finset I,
      IsKWordRepresentable (Q.subst (partialFiberGraph H (S : Set I))) t := by
    intro S
    induction S using Finset.induction with
    | empty =>
      rw [Finset.coe_empty]
      exact (Iso.isKWordRepresentable_iff (partialSubstEmptyIso Q H)).mpr hQ
    | insert a s ha ih =>
      have ha' : a ∉ (s : Set I) := by simpa using ha
      have : Nonempty (W a) := hW a
      let a₀ : Σ i, PartialFiber W (s : Set I) i := ⟨a, Sum.inl ⟨(), ha'⟩⟩
      have hrep := max_self t ▸ ih.replaceWithModule_of_isKPermRepresentable (a := a₀) (hH a)
      rw [Finset.coe_insert]
      exact (Iso.isKWordRepresentable_iff (partialSubstInsertIso Q H ha')).mp hrep
  have huniv := hstep Finset.univ
  rw [Finset.coe_univ] at huniv
  exact (Iso.isKWordRepresentable_iff (partialSubstUnivIso Q H)).mp huniv

/-- If $Q$ is word-representable and every finite fiber graph $H_i$ is a comparability graph, then
the Gallai substitution `Q.subst H` is word-representable. -/
theorem IsWordRepresentable.subst {I : Type*} {W : I → Type*} [∀ i, Finite (W i)]
    {Q : SimpleGraph I} {H : ∀ i, SimpleGraph (W i)}
    (hQ : IsWordRepresentable Q) (hH : ∀ i, IsComparabilityGraph (H i)) :
    IsWordRepresentable (Q.subst H) := by
  classical
  have : Finite I := hQ.finite
  cases nonempty_fintype I
  have hstep : ∀ S : Finset I,
      IsWordRepresentable (Q.subst (partialFiberGraph H (S : Set I))) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      rw [Finset.coe_empty]
      exact (Iso.isWordRepresentable_iff (partialSubstEmptyIso Q H)).mpr hQ
    | insert a s ha ih =>
      have ha' : a ∉ (s : Set I) := by simpa using ha
      rw [Finset.coe_insert]
      exact (Iso.isWordRepresentable_iff (partialSubstInsertIso Q H ha')).mp
        (ih.replaceWithModule (hH a))
  have huniv := hstep Finset.univ
  rw [Finset.coe_univ] at huniv
  exact (Iso.isWordRepresentable_iff (partialSubstUnivIso Q H)).mp huniv

/-- If $Q$ is permutationally $t$-representable and every nonempty fiber graph $H_i$ is
permutationally $t$-representable, then `Q.subst H` is permutationally $t$-representable. -/
theorem IsKPermRepresentable.subst {I : Type*} {W : I → Type*} {Q : SimpleGraph I}
    {H : ∀ i, SimpleGraph (W i)} {t : ℕ} (hW : ∀ i, Nonempty (W i))
    (hQ : IsKPermRepresentable Q t) (hH : ∀ i, IsKPermRepresentable (H i) t) :
    IsKPermRepresentable (Q.subst H) t := by
  classical
  have : Finite I := hQ.finite
  cases nonempty_fintype I
  have hstep : ∀ S : Finset I,
      IsKPermRepresentable (Q.subst (partialFiberGraph H (S : Set I))) t := by
    intro S
    induction S using Finset.induction with
    | empty =>
      rw [Finset.coe_empty]
      exact (Iso.isKPermRepresentable_iff (partialSubstEmptyIso Q H)).mpr hQ
    | insert a s ha ih =>
      have ha' : a ∉ (s : Set I) := by simpa using ha
      have : Nonempty (W a) := hW a
      let a₀ : Σ i, PartialFiber W (s : Set I) i := ⟨a, Sum.inl ⟨(), ha'⟩⟩
      have hrep := max_self t ▸ ih.replaceWithModule (a := a₀) (hH a)
      rw [Finset.coe_insert]
      exact (Iso.isKPermRepresentable_iff (partialSubstInsertIso Q H ha')).mp hrep
  have huniv := hstep Finset.univ
  rw [Finset.coe_univ] at huniv
  exact (Iso.isKPermRepresentable_iff (partialSubstUnivIso Q H)).mp huniv

end DisjointSumAndSubst

/-! ### 2. Proper modules in connected word-representable graphs -/

section ProperModules

private lemma isKPermRepresentable_of_isEmpty {W : Type*} [IsEmpty W] (H : SimpleGraph W)
    (k : ℕ) : IsKPermRepresentable H k :=
  isKPermRepresentable_iff.mpr
    ⟨List.replicate k [], List.length_replicate,
      fun _ hp ↦ List.eq_of_mem_replicate hp ▸
        isPermWord_iff.mpr ⟨List.nodup_nil, fun v ↦ isEmptyElim v⟩,
      representsWord_iff.mpr ⟨fun v ↦ isEmptyElim v, fun a _ ↦ isEmptyElim a⟩⟩

/-- In a connected $k$-word-representable graph $G$, every proper module $M \neq V$ induces a
permutationally $k$-representable subgraph $G[M]$. -/
theorem IsModule.isKPermRepresentable_induce_of_connected {V : Type*} {G : SimpleGraph V}
    {M : Set V} {k : ℕ} (hM : G.IsModule M) (hG_conn : G.Connected)
    (hG : IsKWordRepresentable G k) (hM_ne : M ≠ Set.univ) :
    IsKPermRepresentable (G.induce M) k := by
  by_cases hne : M.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hex : ∃ x₀ : V, x₀ ∉ M := by
      by_contra hall
      push Not at hall
      exact hM_ne (Set.eq_univ_of_forall hall)
    obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨p⟩ := hG_conn.preconnected u₀ x₀
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart M hu₀ hx₀
    have hsub : M ⊆ G.neighborSet d.snd := fun u hu ↦
      (G.mem_neighborSet d.snd u).mpr ((hM.adj_iff hdsnd hdfst hu).mp d.adj.symm)
    let emb : G.induce M ↪g G.induce (G.neighborSet d.snd) :=
      { toFun := fun u ↦ ⟨u.1, hsub u.2⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G.neighborSet d.snd → V) h)
        map_rel_iff' := Iff.rfl }
    exact Embedding.isKPermRepresentable emb (hG.isKPermRepresentable_induce_neighborSet d.snd)
  · have : IsEmpty M := Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.isEmpty_coe_sort.mpr rfl
    exact isKPermRepresentable_of_isEmpty (G.induce M) k

/-- In a connected word-representable graph $G$, every proper module $M \neq V$ satisfies
$\mathcal{R}^p(G[M]) \le \mathcal{R}(G)$. -/
theorem IsModule.permRepresentationNumber_induce_le {V : Type*} {G : SimpleGraph V} {M : Set V}
    (hM : G.IsModule M) (hG_conn : G.Connected) (hG : IsWordRepresentable G)
    (hM_ne : M ≠ Set.univ) :
    permRepresentationNumber (G.induce M) ≤ representationNumber G :=
  (IsModule.isKPermRepresentable_induce_of_connected hM hG_conn
    hG.isKWordRepresentable_representationNumber hM_ne).permRepresentationNumber_le

/-- In a connected word-representable graph $G$, the subgraph $G[M]$ induced by any proper module
$M \neq V$ is a comparability graph. -/
theorem IsModule.isComparabilityGraph_induce_of_connected {V : Type*} {G : SimpleGraph V}
    {M : Set V} (hM : G.IsModule M) (hG_conn : G.Connected) (hG : IsWordRepresentable G)
    (hM_ne : M ≠ Set.univ) : IsComparabilityGraph (G.induce M) := by
  obtain ⟨k, hk⟩ := isWordRepresentable_iff_exists_isKWordRepresentable.mp hG
  exact (isPermRepresentable_iff.mpr
    ⟨k, IsModule.isKPermRepresentable_induce_of_connected hM hG_conn hk hM_ne⟩).isComparabilityGraph

/-- In a connected word-representable graph $G$, the subgraph $G[M]$ induced by any non-trivial
module $M$ (`¬ IsTrivialModule M`) is a comparability graph. -/
theorem IsModule.isComparabilityGraph_induce_of_not_isTrivialModule {V : Type*}
    {G : SimpleGraph V} {M : Set V} (hM : G.IsModule M) (hG_conn : G.Connected)
    (hG : IsWordRepresentable G) (hntriv : ¬ IsTrivialModule M) :
    IsComparabilityGraph (G.induce M) :=
  IsModule.isComparabilityGraph_induce_of_connected hM hG_conn hG
    (not_isTrivialModule_iff.mp hntriv).1

end ProperModules

/-! ### 3. Word-representability and comparability of lexicographic products -/

section LexProdCharacterization

/-- If $G$ is a word-representable graph and $G'$ is a finite comparability graph, then their
lexicographic product `G.lexProd G'` is word-representable. -/
theorem IsWordRepresentable.lexProd {V V' : Type*} [Finite V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (hG : IsWordRepresentable G) (hG' : IsComparabilityGraph G') :
    IsWordRepresentable (G.lexProd G') :=
  (Iso.isWordRepresentable_iff (Iso.lexProdSubst G G')).mpr (hG.subst fun _ ↦ hG')

/-- For any word-representable graph $G$ and nonempty finite comparability graph $G'$,
$\mathcal{R}(G[G']) \le \max\{\mathcal{R}(G), \mathcal{R}^p(G')\}$. -/
theorem representationNumber_lexProd_le {V V' : Type*} [Finite V'] [Nonempty V']
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (hG : IsWordRepresentable G) (hG' : IsComparabilityGraph G') :
    representationNumber (G.lexProd G') ≤
      max (representationNumber G) (permRepresentationNumber G') := by
  have hpG' : IsPermRepresentable G' := isComparabilityGraph_iff_isPermRepresentable.mp hG'
  let t := max (representationNumber G) (permRepresentationNumber G')
  have htG : IsKWordRepresentable G t :=
    hG.isKWordRepresentable_representationNumber.mono (le_max_left _ _)
  have htG' : IsKPermRepresentable G' t :=
    hpG'.isKPermRepresentable_permRepresentationNumber.mono (le_max_right _ _)
      hpG'.one_le_permRepresentationNumber
  have hlex : IsKWordRepresentable (G.lexProd G') t :=
    (Iso.isKWordRepresentable_iff (Iso.lexProdSubst G G')).mpr
      (htG.subst (fun _ ↦ ‹Nonempty V'›) (fun _ ↦ htG'))
  exact hlex.representationNumber_le

private lemma isKPermRepresentable_fiber_of_lexProd {V V' : Type*} [Nontrivial V] [Nonempty V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} {k : ℕ} (hG_conn : G.Connected)
    (hk : IsKWordRepresentable (G.lexProd G') k) : IsKPermRepresentable G' k := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  obtain ⟨w₀⟩ := ‹Nonempty V'›
  have hM : (G.lexProd G').IsModule ({a} ×ˢ (Set.univ : Set V')) :=
    isModule_lexProd_fiber G G' a
  have hM_ne : ({a} ×ˢ (Set.univ : Set V')) ≠ Set.univ := fun huniv ↦ by
    have hmem : (b, w₀) ∈ ({a} : Set V) ×ˢ (Set.univ : Set V') := huniv ▸ Set.mem_univ (b, w₀)
    exact hab hmem.1.symm
  have hconn : (G.lexProd G').Connected := hG_conn.lexProd_of_nontrivial G'
  have hind := IsModule.isKPermRepresentable_induce_of_connected hM hconn hk hM_ne
  let emb : G' ↪g (G.lexProd G').induce ({a} ×ˢ (Set.univ : Set V')) :=
    { toFun := fun w ↦ ⟨(a, w), ⟨rfl, Set.mem_univ w⟩⟩
      inj' := fun _ _ h ↦ (Prod.mk.inj (congrArg Subtype.val h)).2
      map_rel_iff' := lexProd_adj_same_fst }
  exact Embedding.isKPermRepresentable emb hind

/-- For a connected graph $G$ on a nontrivial vertex type and a graph $G'$ on a nonempty finite
vertex type, `G.lexProd G'` is word-representable if and only if $G$ is word-representable and $G'$
is a comparability graph. -/
theorem isWordRepresentable_lexProd_iff {V V' : Type*} [Nontrivial V] [Finite V'] [Nonempty V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} (hG_conn : G.Connected) :
    IsWordRepresentable (G.lexProd G') ↔ IsWordRepresentable G ∧ IsComparabilityGraph G' := by
  refine ⟨fun hlex ↦ ⟨?_, ?_⟩, fun ⟨hG, hG'⟩ ↦ hG.lexProd hG'⟩
  · obtain ⟨w₀⟩ := ‹Nonempty V'›
    exact Embedding.isWordRepresentable (Embedding.lexProdBase G G' w₀) hlex
  · obtain ⟨k, hk⟩ := isWordRepresentable_iff_exists_isKWordRepresentable.mp hlex
    exact (isPermRepresentable_iff.mpr
      ⟨k, isKPermRepresentable_fiber_of_lexProd hG_conn hk⟩).isComparabilityGraph

/-- For a connected word-representable graph $G$ on a nontrivial vertex type and a nonempty finite
comparability graph $G'$, $\mathcal{R}(G[G']) = \max\{\mathcal{R}(G), \mathcal{R}^p(G')\}$. -/
theorem representationNumber_lexProd_eq {V V' : Type*} [Nontrivial V] [Finite V'] [Nonempty V']
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (hG_conn : G.Connected) (hG : IsWordRepresentable G) (hG' : IsComparabilityGraph G') :
    representationNumber (G.lexProd G') =
      max (representationNumber G) (permRepresentationNumber G') := by
  have hlex : IsWordRepresentable (G.lexProd G') := hG.lexProd hG'
  refine le_antisymm (representationNumber_lexProd_le hG hG') (max_le ?_ ?_)
  · obtain ⟨w₀⟩ := ‹Nonempty V'›
    exact Embedding.representationNumber_le (Embedding.lexProdBase G G' w₀) hlex
  · exact (isKPermRepresentable_fiber_of_lexProd hG_conn
      hlex.isKWordRepresentable_representationNumber).permRepresentationNumber_le

/-- For a connected word-representable graph $G$ on a nontrivial vertex type and a nonempty finite
comparability graph $G'$, if $\mathcal{R}(G) = k$ and $\mathcal{R}^p(G') = k'$, then
$\mathcal{R}(G[G']) = \max\{k, k'\}$. -/
theorem representationNumber_lexProd {V V' : Type*} [Nontrivial V] [Finite V'] [Nonempty V']
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (hG_conn : G.Connected) (hG : IsWordRepresentable G) (hG' : IsComparabilityGraph G')
    {k k' : ℕ} (hk : representationNumber G = k) (hk' : permRepresentationNumber G' = k') :
    representationNumber (G.lexProd G') = max k k' :=
  hk ▸ hk' ▸ representationNumber_lexProd_eq hG_conn hG hG'

/-- The lexicographic product of any two comparability graphs is a comparability graph. -/
theorem IsComparabilityGraph.lexProd {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (hG : IsComparabilityGraph G) (hG' : IsComparabilityGraph G') :
    IsComparabilityGraph (G.lexProd G') :=
  (Iso.isComparabilityGraph_iff (Iso.lexProdSubst G G')).mpr
    (isComparabilityGraph_subst_of_all hG fun _ ↦ hG')

/-- On nonempty vertex types $V$ and $V'$, the lexicographic product `G.lexProd G'` is a
comparability graph if and only if both $G$ and $G'$ are comparability graphs. -/
theorem isComparabilityGraph_lexProd_iff {V V' : Type*} [Nonempty V] [Nonempty V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} :
    IsComparabilityGraph (G.lexProd G') ↔ IsComparabilityGraph G ∧ IsComparabilityGraph G' := by
  rw [Iso.isComparabilityGraph_iff (Iso.lexProdSubst G G'),
    isComparabilityGraph_subst_iff fun _ : V ↦ ‹Nonempty V'›, forall_const]

/-- For nonempty finite comparability graphs $G$ and $G'$, the permutation-representation number of
`G.lexProd G'` equals $\max\{\mathcal{R}^p(G), \mathcal{R}^p(G')\}$. -/
theorem permRepresentationNumber_lexProd_eq {V V' : Type*} [Finite V] [Nonempty V]
    [Finite V'] [Nonempty V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (hG : IsComparabilityGraph G) (hG' : IsComparabilityGraph G') :
    permRepresentationNumber (G.lexProd G') =
      max (permRepresentationNumber G) (permRepresentationNumber G') := by
  have hpG : IsPermRepresentable G := isComparabilityGraph_iff_isPermRepresentable.mp hG
  have hpG' : IsPermRepresentable G' := isComparabilityGraph_iff_isPermRepresentable.mp hG'
  let t := max (permRepresentationNumber G) (permRepresentationNumber G')
  have htG : IsKPermRepresentable G t :=
    hpG.isKPermRepresentable_permRepresentationNumber.mono (le_max_left _ _)
      hpG.one_le_permRepresentationNumber
  have htG' : IsKPermRepresentable G' t :=
    hpG'.isKPermRepresentable_permRepresentationNumber.mono (le_max_right _ _)
      hpG'.one_le_permRepresentationNumber
  have hK : IsKPermRepresentable (G.lexProd G') t :=
    (Iso.isKPermRepresentable_iff (Iso.lexProdSubst G G')).mpr
      (htG.subst (fun _ ↦ ‹Nonempty V'›) (fun _ ↦ htG'))
  have hpLex : IsPermRepresentable (G.lexProd G') := isPermRepresentable_iff.mpr ⟨t, hK⟩
  refine le_antisymm hK.permRepresentationNumber_le (max_le ?_ ?_)
  · obtain ⟨w₀⟩ := ‹Nonempty V'›
    exact Embedding.permRepresentationNumber_le (Embedding.lexProdBase G G' w₀) hpLex
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Embedding.permRepresentationNumber_le (Embedding.lexProdFiber G G' v₀) hpLex

/-- For nonempty finite comparability graphs $G$ and $G'$, if $\mathcal{R}^p(G) = k$ and
$\mathcal{R}^p(G') = k'$, then $\mathcal{R}^p(G[G']) = \max\{k, k'\}$. -/
theorem permRepresentationNumber_lexProd {V V' : Type*} [Finite V] [Nonempty V]
    [Finite V'] [Nonempty V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    (hG : IsComparabilityGraph G) (hG' : IsComparabilityGraph G')
    {k k' : ℕ} (hk : permRepresentationNumber G = k) (hk' : permRepresentationNumber G' = k') :
    permRepresentationNumber (G.lexProd G') = max k k' :=
  hk ▸ hk' ▸ permRepresentationNumber_lexProd_eq hG hG'

end LexProdCharacterization

/-! ### 4. Modular decomposition characterization of word-representable graphs -/

section ModularDecompositionCharacterization

private lemma IsModularPartition.part_ne_univ_of_nontrivial {I V : Type*} [Nontrivial I]
    {G : SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P) (i : I) :
    P i ≠ Set.univ := by
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨x, hx⟩ := hP.nonempty j
  exact fun huniv ↦ Set.disjoint_left.mp (hP.disjoint hij.symm) (huniv ▸ Set.mem_univ x) hx

/-- On a nonempty vertex type $V$, the index type $I$ of a modular partition `P : I → Set V` is
nontrivial if and only if every part `P i` is a proper subset of $V$. -/
theorem IsModularPartition.nontrivial_iff_forall_ne_univ {I V : Type*} [Nonempty V]
    {G : SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P) :
    Nontrivial I ↔ ∀ i : I, P i ≠ Set.univ := by
  refine ⟨fun _ i ↦ IsModularPartition.part_ne_univ_of_nontrivial hP i, fun hproper ↦ ?_⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨i₀, hv₀, _⟩ := hP.exists_unique_mem v₀
  have hex : ∃ v₁ : V, v₁ ∉ P i₀ := by
    by_contra hall
    push Not at hall
    exact hproper i₀ (Set.eq_univ_of_forall hall)
  obtain ⟨v₁, hv₁⟩ := hex
  obtain ⟨i₁, hv₁', _⟩ := hP.exists_unique_mem v₁
  exact ⟨⟨i₀, i₁, fun h ↦ hv₁ (h ▸ hv₁')⟩⟩

/-- For a nontrivial modular partition `P : I → Set V` (`|I| ≥ 2`) of a finite connected graph $G$,
$G$ is word-representable if and only if every induced module subgraph `G.induce (P i)` is a
comparability graph and the modular quotient `G.modularQuotient P` is word-representable. -/
theorem IsModularPartition.isWordRepresentable_iff {I V : Type*} [Finite V] [Nontrivial I]
    {G : SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P) (hG_conn : G.Connected) :
    IsWordRepresentable G ↔
      (∀ i : I, IsComparabilityGraph (G.induce (P i))) ∧
        IsWordRepresentable (G.modularQuotient P) := by
  refine ⟨fun hG ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hH, hQ⟩ ↦ ?_⟩
  · exact IsModule.isComparabilityGraph_induce_of_connected (hP.isModule i) hG_conn hG
      (IsModularPartition.part_ne_univ_of_nontrivial hP i)
  · obtain ⟨f⟩ := hP.nonempty_quotient_embedding
    exact Embedding.isWordRepresentable f hG
  · exact (Iso.isWordRepresentable_iff hP.substIso).mp (hQ.subst hH)

/-- For a nontrivial modular partition `P : I → Set V` (`|I| ≥ 2`) of a connected
word-representable graph $G$,
$\mathcal{R}(G) = \max\{\mathcal{R}(G / P), \sup_{i : I} \mathcal{R}^p(G[P_i])\}$. -/
theorem IsModularPartition.representationNumber_eq_sup {I V : Type*} [Nontrivial I]
    {G : SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P)
    (hG_conn : G.Connected) (hG : IsWordRepresentable G) :
    representationNumber G =
      max (representationNumber (G.modularQuotient P))
        (⨆ i : I, permRepresentationNumber (G.induce (P i))) := by
  have : Finite V := hG.finite
  obtain ⟨hH, hQ⟩ := (IsModularPartition.isWordRepresentable_iff hP hG_conn).mp hG
  have : Finite I := hQ.finite
  have hbdd : BddAbove (Set.range fun i : I ↦ permRepresentationNumber (G.induce (P i))) :=
    (Set.finite_range _).bddAbove
  let t := max (representationNumber (G.modularQuotient P))
    (⨆ i : I, permRepresentationNumber (G.induce (P i)))
  have htQ : IsKWordRepresentable (G.modularQuotient P) t :=
    hQ.isKWordRepresentable_representationNumber.mono (le_max_left _ _)
  have htH : ∀ i : I, IsKPermRepresentable (G.induce (P i)) t := fun i ↦ by
    have : Nonempty (P i) := (hP.nonempty i).to_subtype
    have hp := isComparabilityGraph_iff_isPermRepresentable.mp (hH i)
    exact hp.isKPermRepresentable_permRepresentationNumber.mono
      ((le_ciSup hbdd i).trans (le_max_right _ _)) hp.one_le_permRepresentationNumber
  have hKG : IsKWordRepresentable G t :=
    (Iso.isKWordRepresentable_iff hP.substIso).mp
      (htQ.subst (fun i ↦ (hP.nonempty i).to_subtype) htH)
  refine le_antisymm hKG.representationNumber_le (max_le ?_ ?_)
  · obtain ⟨f⟩ := hP.nonempty_quotient_embedding
    exact Embedding.representationNumber_le f hG
  · exact ciSup_le fun i ↦
      IsModule.permRepresentationNumber_induce_le (hP.isModule i) hG_conn hG
        (IsModularPartition.part_ne_univ_of_nontrivial hP i)

/-- For any modular partition `P : I → Set V` of a finite comparability graph $G$,
$\mathcal{R}^p(G) = \max\{\mathcal{R}^p(G / P), \sup_{i : I} \mathcal{R}^p(G[P_i])\}$. -/
theorem IsModularPartition.permRepresentationNumber_eq_sup {I V : Type*} [Finite V]
    {G : SimpleGraph V} {P : I → Set V} (hP : G.IsModularPartition P)
    (hG : IsComparabilityGraph G) :
    permRepresentationNumber G =
      max (permRepresentationNumber (G.modularQuotient P))
        (⨆ i : I, permRepresentationNumber (G.induce (P i))) := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    obtain ⟨i₀, _, _⟩ := hP.exists_unique_mem v₀
    have : Nonempty I := ⟨i₀⟩
    obtain ⟨f⟩ := hP.nonempty_quotient_embedding
    have : Finite I := Finite.of_injective f f.injective
    obtain ⟨hQ, hH⟩ := (IsModularPartition.isComparabilityGraph_iff hP).mp hG
    have hpG : IsPermRepresentable G := isComparabilityGraph_iff_isPermRepresentable.mp hG
    have hpQ : IsPermRepresentable (G.modularQuotient P) :=
      isComparabilityGraph_iff_isPermRepresentable.mp hQ
    have hbdd : BddAbove (Set.range fun i : I ↦ permRepresentationNumber (G.induce (P i))) :=
      (Set.finite_range _).bddAbove
    let t := max (permRepresentationNumber (G.modularQuotient P))
      (⨆ i : I, permRepresentationNumber (G.induce (P i)))
    have htQ : IsKPermRepresentable (G.modularQuotient P) t :=
      hpQ.isKPermRepresentable_permRepresentationNumber.mono (le_max_left _ _)
        hpQ.one_le_permRepresentationNumber
    have htH : ∀ i : I, IsKPermRepresentable (G.induce (P i)) t := fun i ↦ by
      have : Nonempty (P i) := (hP.nonempty i).to_subtype
      have hp := isComparabilityGraph_iff_isPermRepresentable.mp (hH i)
      exact hp.isKPermRepresentable_permRepresentationNumber.mono
        ((le_ciSup hbdd i).trans (le_max_right _ _)) hp.one_le_permRepresentationNumber
    have hKG : IsKPermRepresentable G t :=
      (Iso.isKPermRepresentable_iff hP.substIso).mp
        (htQ.subst (fun i ↦ (hP.nonempty i).to_subtype) htH)
    refine le_antisymm hKG.permRepresentationNumber_le (max_le ?_ ?_)
    · exact Embedding.permRepresentationNumber_le f hpG
    · exact ciSup_le fun i ↦ Embedding.permRepresentationNumber_le (Embedding.induce (P i)) hpG
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty I := ⟨fun i ↦ isEmptyElim (hP.nonempty i).some⟩
    have h0G : permRepresentationNumber G = 0 :=
      Nat.eq_zero_of_le_zero (isKPermRepresentable_of_isEmpty G 0).permRepresentationNumber_le
    have h0Q : permRepresentationNumber (G.modularQuotient P) = 0 :=
      Nat.eq_zero_of_le_zero
        (isKPermRepresentable_of_isEmpty (G.modularQuotient P) 0).permRepresentationNumber_le
    rw [h0G, h0Q, ciSup_of_empty, bot_eq_zero, max_self]

/-- For the maximal modular partition `P : I → Set V` of a finite connected graph $G$, $G$ is
word-representable if and only if every maximal strong module subgraph `G.induce (P i)` is a
comparability graph and the modular quotient `G.modularQuotient P` is word-representable. -/
theorem IsMaximalModularPartition.isWordRepresentable_iff {I V : Type*} [Finite V]
    {G : SimpleGraph V} {P : I → Set V} (hP : IsMaximalModularPartition G P)
    (hG_conn : G.Connected) :
    IsWordRepresentable G ↔
      (∀ i : I, IsComparabilityGraph (G.induce (P i))) ∧
        IsWordRepresentable (G.modularQuotient P) := by
  have : Nonempty V := hG_conn.nonempty
  have : Nontrivial I := hP.nontrivial
  exact IsModularPartition.isWordRepresentable_iff hP.isModularPartition hG_conn

/-- For the maximal modular partition `P : I → Set V` of a connected word-representable graph $G$,
$\mathcal{R}(G) = \max\{\mathcal{R}(G / P), \sup_{i : I} \mathcal{R}^p(G[P_i])\}$. -/
theorem IsMaximalModularPartition.representationNumber_eq_sup {I V : Type*}
    {G : SimpleGraph V} {P : I → Set V} (hP : IsMaximalModularPartition G P)
    (hG_conn : G.Connected) (hG : IsWordRepresentable G) :
    representationNumber G =
      max (representationNumber (G.modularQuotient P))
        (⨆ i : I, permRepresentationNumber (G.induce (P i))) := by
  have : Nonempty V := hG_conn.nonempty
  have : Nontrivial I := hP.nontrivial
  exact IsModularPartition.representationNumber_eq_sup hP.isModularPartition hG_conn hG

/-- For any maximal modular partition `P : I → Set V` of a finite comparability graph $G$,
$\mathcal{R}^p(G) = \max\{\mathcal{R}^p(G / P), \sup_{i : I} \mathcal{R}^p(G[P_i])\}$. -/
theorem IsMaximalModularPartition.permRepresentationNumber_eq_sup {I V : Type*} [Finite V]
    {G : SimpleGraph V} {P : I → Set V} (hP : IsMaximalModularPartition G P)
    (hG : IsComparabilityGraph G) :
    permRepresentationNumber G =
      max (permRepresentationNumber (G.modularQuotient P))
        (⨆ i : I, permRepresentationNumber (G.induce (P i))) :=
  IsModularPartition.permRepresentationNumber_eq_sup hP.isModularPartition hG

/-- Modular decomposition certificate for non-word-representability: if a connected graph $G$ has a
maximal strong module $M$ whose induced subgraph $G[M]$ is not a comparability graph, then $G$ is
not word-representable. -/
theorem not_isWordRepresentable_of_exists_isMaximalStrongModule_not_isComparabilityGraph
    {V : Type*} {G : SimpleGraph V} (hG_conn : G.Connected)
    (hex : ∃ M : Set V, IsMaximalStrongModule G M ∧ ¬ IsComparabilityGraph (G.induce M)) :
    ¬ IsWordRepresentable G := by
  rintro hG
  obtain ⟨M, hM, hnot⟩ := hex
  exact hnot (IsModule.isComparabilityGraph_induce_of_connected hM.isModule hG_conn hG hM.ne_univ)

/-- Canonical reduction along Habib--Paul's unique maximal modular partition: a finite connected
graph $G$ on a nontrivial vertex type is word-representable if and only if every maximal strong
module induces a comparability graph and the quotient by maximal strong modules is
word-representable. -/
theorem isWordRepresentable_iff_maximalStrongModule {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG_conn : G.Connected) :
    IsWordRepresentable G ↔
      (∀ M : {M : Set V // IsMaximalStrongModule G M}, IsComparabilityGraph (G.induce M.1)) ∧
        IsWordRepresentable (G.modularQuotient
          (Subtype.val : {M : Set V // IsMaximalStrongModule G M} → Set V)) :=
  (isMaximalModularPartition_maximalStrongModule G).isWordRepresentable_iff hG_conn

end ModularDecompositionCharacterization

/-! ### 5. Intended-domain benchmark and hypothesis-sharpness witnesses -/

section BenchmarksAndSharpness

private def botFinTwoLexProdIsoSum {W : Type*} (H : SimpleGraph W) :
    (⊥ : SimpleGraph (Fin 2)).lexProd H ≃g H ⊕g H where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun | .inl w => (0, w) | .inr w => (1, w)
  left_inv := fun ⟨i, w⟩ ↦ by fin_cases i <;> rfl
  right_inv | .inl _ => rfl | .inr _ => rfl
  map_rel_iff' := fun {p q} ↦ by
    rcases p with ⟨i, w₁⟩
    rcases q with ⟨j, w₂⟩
    fin_cases i <;> fin_cases j <;> simp

/-- Single-vertex sharpness witness for `isWordRepresentable_lexProd_iff`: on the $1$-vertex
connected graph $K_1$, the lexicographic product $K_1[C_5] \cong C_5$ is word-representable even
though $C_5$ is not a comparability graph. -/
theorem lexProd_fin_one_cycleGraph_five_isWordRepresentable :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      IsWordRepresentable (⊤ : SimpleGraph (Fin 1)) ∧
      IsWordRepresentable ((⊤ : SimpleGraph (Fin 1)).lexProd (cycleGraph 5)) ∧
      ¬ IsComparabilityGraph (cycleGraph 5) :=
  ⟨⟨fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a⟩,
    (isKWordRepresentable_one_iff_eq_top.mpr rfl).isWordRepresentable,
    (Iso.isWordRepresentable_iff (lexProdUniqueLeftIso (⊤ : SimpleGraph (Fin 1))
      (cycleGraph 5))).mpr isWordRepresentable_cycleGraph_five,
    not_isComparabilityGraph_cycleGraph_five⟩

/-- Single-vertex sharpness witness for `representationNumber_lexProd`: on the $1$-vertex connected
graph $K_1$, $K_1[C_6] \cong C_6$ has representation number
$2 \neq \max\{\mathcal{R}(K_1), \mathcal{R}^p(C_6)\} = 3$. -/
theorem representationNumber_lexProd_fin_one_cycleGraph_six_ne :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      IsWordRepresentable (⊤ : SimpleGraph (Fin 1)) ∧
      IsComparabilityGraph (cycleGraph 6) ∧
      representationNumber ((⊤ : SimpleGraph (Fin 1)).lexProd (cycleGraph 6)) ≠
        max (representationNumber (⊤ : SimpleGraph (Fin 1)))
          (permRepresentationNumber (cycleGraph 6)) := by
  refine ⟨⟨fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a⟩,
    (isKWordRepresentable_one_iff_eq_top.mpr rfl).isWordRepresentable,
    isComparabilityGraph_cycleGraph_six, ?_⟩
  rw [Iso.representationNumber_eq (lexProdUniqueLeftIso (⊤ : SimpleGraph (Fin 1)) (cycleGraph 6)),
    representationNumber_cycleGraph_six, representationNumber_top,
    permRepresentationNumber_cycleGraph_six]
  decide

/-- The lexicographic product $\overline{K_2}[C_5] \cong C_5 \oplus C_5$ is word-representable. -/
theorem isWordRepresentable_bot_fin_two_lexProd_cycleGraph_five :
    IsWordRepresentable ((⊥ : SimpleGraph (Fin 2)).lexProd (cycleGraph 5)) :=
  (Iso.isWordRepresentable_iff (botFinTwoLexProdIsoSum (cycleGraph 5))).mpr
    (isWordRepresentable_cycleGraph_five.sum isWordRepresentable_cycleGraph_five)

/-- Disconnectedness sharpness witness for `isWordRepresentable_lexProd_iff`: on the nontrivial
disconnected edgeless graph $\overline{K_2}$, $\overline{K_2}$ and $\overline{K_2}[C_5]$ are
word-representable even though $C_5$ is not a comparability graph. -/
theorem lexProd_disconnected_sharpness :
    Nontrivial (Fin 2) ∧
      IsWordRepresentable (⊥ : SimpleGraph (Fin 2)) ∧
      IsWordRepresentable ((⊥ : SimpleGraph (Fin 2)).lexProd (cycleGraph 5)) ∧
      ¬ IsComparabilityGraph (cycleGraph 5) :=
  ⟨inferInstance,
    (isComparabilityGraph_iff_isPermRepresentable.mp
      (isComparabilityGraph_bot (V := Fin 2))).isWordRepresentable,
    isWordRepresentable_bot_fin_two_lexProd_cycleGraph_five,
    not_isComparabilityGraph_cycleGraph_five⟩

/-- Connectedness sharpness witness for
`IsModule.isComparabilityGraph_induce_of_not_isTrivialModule`: in the disconnected
word-representable graph $C_5 \oplus K_1$, the left component $C_5$ is a non-trivial module whose
induced subgraph is not a comparability graph. -/
theorem mod_word_rp_disconnected_sharpness :
    let G := cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 1))
    let M : Set (Fin 5 ⊕ Fin 1) := Set.range Sum.inl
    IsWordRepresentable G ∧ G.IsModule M ∧ ¬ IsTrivialModule M ∧
      ¬ IsComparabilityGraph (G.induce M) := by
  intro G M
  have hword : IsWordRepresentable G :=
    isWordRepresentable_cycleGraph_five.sum
      (isKWordRepresentable_one_iff_eq_top.mpr rfl).isWordRepresentable
  have hM : G.IsModule M := isModule_sum_range_inl _ _
  have hntriv : ¬ IsTrivialModule M :=
    not_isTrivialModule_iff.mpr
      ⟨fun huniv ↦ by
          have hmem : (Sum.inr 0 : Fin 5 ⊕ Fin 1) ∈ M := huniv ▸ Set.mem_univ _
          simp [M] at hmem,
        ⟨.inl 0, ⟨0, rfl⟩, .inl 1, ⟨1, rfl⟩, by decide⟩⟩
  have hnot_comp : ¬ IsComparabilityGraph (G.induce M) := by
    intro hcomp
    let emb : cycleGraph 5 ↪g G.induce M :=
      { toFun := fun u ↦ ⟨.inl u, ⟨u, rfl⟩⟩
        inj' := fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)
        map_rel_iff' := Iff.rfl }
    exact not_isComparabilityGraph_cycleGraph_five (Embedding.isComparabilityGraph emb hcomp)
  exact ⟨hword, hM, hntriv, hnot_comp⟩

/-- Trivial $1$-part modular partition sharpness witness for
`IsModularPartition.isWordRepresentable_iff`: the $6$-vertex graph $G = (C_5)_0[K_2]$ is connected,
decomposable (`¬ G.IsPrimeGraph`), and word-representable, and `fun _ : Unit ↦ Set.univ` is a
modular partition of $G$, yet the sole module subgraph $G[V]$ is not a comparability graph. -/
theorem modularPartition_unit_univ_erratum :
    let G := replaceWithModule (cycleGraph 5) (0 : Fin 5) (⊤ : SimpleGraph (Fin 2))
    let P : Unit → Set ({v : Fin 5 // v ≠ 0} ⊕ Fin 2) := fun _ ↦ Set.univ
    G.Connected ∧ ¬ G.IsPrimeGraph ∧ IsWordRepresentable G ∧
      G.IsModularPartition P ∧ ¬ IsComparabilityGraph (G.induce (P ())) := by
  intro G P
  have hconn : G.Connected :=
    Connected.replaceWithModule_of_nontrivial (connected_cycleGraph_add_one (n := 4)) 0 _
  have hdecomp : ¬ G.IsPrimeGraph :=
    not_isPrimeGraph_iff.mpr ⟨Set.range Sum.inr, isModule_replaceWithModule_inr _ _ _,
      fun huniv ↦ by
        have hmem : (Sum.inl ⟨1, by decide⟩ : {v : Fin 5 // v ≠ 0} ⊕ Fin 2) ∈ Set.range Sum.inr :=
          huniv ▸ Set.mem_univ _
        simp at hmem,
      ⟨.inr 0, ⟨0, rfl⟩, .inr 1, ⟨1, rfl⟩, by decide⟩⟩
  have hword : IsWordRepresentable G :=
    isWordRepresentable_cycleGraph_five.replaceWithModule isComparabilityGraph_top
  have hP : G.IsModularPartition P := isModularPartition_iff.mpr
    ⟨fun _ ↦ ⟨.inr 0, Set.mem_univ _⟩, fun _ _ h ↦ (h rfl).elim,
      Set.iUnion_const _, fun _ ↦ isModule_univ G⟩
  have hnot_comp : ¬ IsComparabilityGraph (G.induce (P ())) := by
    intro hcomp
    let embUniv : G ↪g G.induce (P ()) :=
      { toFun := fun x ↦ ⟨x, Set.mem_univ x⟩
        inj' := fun _ _ h ↦ congrArg Subtype.val h
        map_rel_iff' := Iff.rfl }
    have hG_comp : IsComparabilityGraph G := Embedding.isComparabilityGraph embUniv hcomp
    exact not_isComparabilityGraph_cycleGraph_five
      (Embedding.isComparabilityGraph
        (Embedding.replaceWithModuleBase (cycleGraph 5) 0 (⊤ : SimpleGraph (Fin 2)) 0) hG_comp)
  exact ⟨hconn, hdecomp, hword, hP, hnot_comp⟩

/-- Trivial $1$-part modular partition sharpness witness for
`IsModularPartition.representationNumber_eq_sup`: the $7$-vertex graph $G = (C_6)_0[K_2]$ is
connected, decomposable (`¬ G.IsPrimeGraph`), word-representable, and a comparability graph, and
`fun _ : Unit ↦ Set.univ` is a modular partition of $G$, yet
$\mathcal{R}(G) = 2 \neq \max\{\mathcal{R}(G / P), \mathcal{R}^p(G[V])\} = 3$. -/
theorem modularPartition_unit_univ_representationNumber_erratum :
    let G := replaceWithModule (cycleGraph 6) (0 : Fin 6) (⊤ : SimpleGraph (Fin 2))
    let P : Unit → Set ({v : Fin 6 // v ≠ 0} ⊕ Fin 2) := fun _ ↦ Set.univ
    G.Connected ∧ ¬ G.IsPrimeGraph ∧ IsWordRepresentable G ∧ IsComparabilityGraph G ∧
      G.IsModularPartition P ∧
      representationNumber G ≠
        max (representationNumber (G.modularQuotient P))
          (⨆ i : Unit, permRepresentationNumber (G.induce (P i))) := by
  intro G P
  have hconnC6 : (cycleGraph 6).Connected := connected_cycleGraph_add_one (n := 5)
  have hconn : G.Connected := Connected.replaceWithModule_of_nontrivial hconnC6 0 _
  have hdecomp : ¬ G.IsPrimeGraph :=
    not_isPrimeGraph_iff.mpr ⟨Set.range Sum.inr, isModule_replaceWithModule_inr _ _ _,
      fun huniv ↦ by
        have hmem : (Sum.inl ⟨1, by decide⟩ : {v : Fin 6 // v ≠ 0} ⊕ Fin 2) ∈ Set.range Sum.inr :=
          huniv ▸ Set.mem_univ _
        simp at hmem,
      ⟨.inr 0, ⟨0, rfl⟩, .inr 1, ⟨1, rfl⟩, by decide⟩⟩
  have hword : IsWordRepresentable G :=
    isWordRepresentable_cycleGraph_six.replaceWithModule isComparabilityGraph_top
  have hcomp : IsComparabilityGraph G :=
    isComparabilityGraph_cycleGraph_six.replaceWithModule isComparabilityGraph_top
  have hP : G.IsModularPartition P := isModularPartition_iff.mpr
    ⟨fun _ ↦ ⟨.inr 0, Set.mem_univ _⟩, fun _ _ h ↦ (h rfl).elim,
      Set.iUnion_const _, fun _ ↦ isModule_univ G⟩
  have hrep : representationNumber G = 2 := by
    rw [representationNumber_replaceWithModule_eq hconnC6 isWordRepresentable_cycleGraph_six
      isComparabilityGraph_top, representationNumber_cycleGraph_six, permRepresentationNumber_top]
    rfl
  have hprnG : permRepresentationNumber G = 3 := by
    rw [permRepresentationNumber_replaceWithModule_eq isComparabilityGraph_cycleGraph_six
      isComparabilityGraph_top, permRepresentationNumber_cycleGraph_six,
      permRepresentationNumber_top]
    rfl
  have hquotTop : G.modularQuotient P = ⊤ := by
    ext i j
    cases i; cases j; simp
  have hrepQuot : representationNumber (G.modularQuotient P) = 1 := by
    rw [hquotTop, representationNumber_top]
  let isoUniv : G ≃g G.induce (P ()) :=
    { toFun := fun x ↦ ⟨x, Set.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hsup : (⨆ i : Unit, permRepresentationNumber (G.induce (P i))) = 3 := by
    rw [ciSup_unique, ← Iso.permRepresentationNumber_eq isoUniv, hprnG]
  refine ⟨hconn, hdecomp, hword, hcomp, hP, ?_⟩
  rw [hrep, hrepQuot, hsup]
  decide

private def cycleFiveSixPartition (i : Fin 5) : Set ({v : Fin 5 // v ≠ 0} ⊕ Fin 6) :=
  if hi : i = 0 then Set.range Sum.inr else {Sum.inl ⟨i, hi⟩}

private lemma isModularPartition_cycleFiveSixPartition :
    (replaceWithModule (cycleGraph 5) (0 : Fin 5) (cycleGraph 6)).IsModularPartition
      cycleFiveSixPartition := by
  refine isModularPartition_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · by_cases hi : i = 0
    · exact ⟨.inr 0, by simp [cycleFiveSixPartition, hi]⟩
    · exact ⟨.inl ⟨i, hi⟩, by simp [cycleFiveSixPartition, hi]⟩
  · change Disjoint (cycleFiveSixPartition i) (cycleFiveSixPartition j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hij (hi.trans hj.symm)
    · simp only [cycleFiveSixPartition, hi, hj, ↓reduceDIte, Set.mem_range,
        Set.mem_singleton_iff] at hxi hxj
      obtain ⟨_, rfl⟩ := hxi
      exact Sum.inl_ne_inr hxj.symm
    · simp only [cycleFiveSixPartition, hi, hj, ↓reduceDIte, Set.mem_range,
        Set.mem_singleton_iff] at hxi hxj
      obtain ⟨_, rfl⟩ := hxj
      exact Sum.inl_ne_inr hxi.symm
    · simp only [cycleFiveSixPartition, hi, hj, ↓reduceDIte, Set.mem_singleton_iff] at hxi hxj
      exact hij (congrArg Subtype.val (Sum.inl.inj (hxi.symm.trans hxj)))
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    rcases x with ⟨v, hv⟩ | b
    · exact ⟨v, by simp [cycleFiveSixPartition, hv]⟩
    · exact ⟨0, by simp [cycleFiveSixPartition]⟩
  · by_cases hi : i = 0
    · simp only [cycleFiveSixPartition, hi, ↓reduceDIte]
      exact isModule_replaceWithModule_inr _ _ _
    · simp only [cycleFiveSixPartition, hi, ↓reduceDIte]
      exact isModule_singleton _ _

/-- Intended-domain non-vacuity benchmark for `IsModularPartition.isWordRepresentable_iff` and
`IsModularPartition.representationNumber_eq_sup`: on the $10$-vertex connected, decomposable,
non-comparability graph $G = (C_5)_0[C_6]$, the $5$-part modular partition decomposing $G$ into
quotient $C_5$ and non-trivial module $C_6$ certifies word-representability and computes
$\mathcal{R}(G) = \max\{2, 3\} = 3$. -/
theorem representationNumber_replaceWithModule_cycleGraph_five_cycleGraph_six :
    let G := replaceWithModule (cycleGraph 5) (0 : Fin 5) (cycleGraph 6)
    G.Connected ∧ ¬ G.IsPrimeGraph ∧ ¬ IsComparabilityGraph G ∧
      ∃ P : Fin 5 → Set ({v : Fin 5 // v ≠ 0} ⊕ Fin 6),
        G.IsModularPartition P ∧ G.modularQuotient P = cycleGraph 5 ∧
        IsWordRepresentable G ∧ representationNumber G = 3 := by
  intro G
  have hconn : G.Connected :=
    Connected.replaceWithModule_of_nontrivial (connected_cycleGraph_add_one (n := 4)) 0
      (cycleGraph 6)
  have hdecomp : ¬ G.IsPrimeGraph :=
    not_isPrimeGraph_iff.mpr ⟨Set.range Sum.inr, isModule_replaceWithModule_inr _ _ _,
      fun huniv ↦ by
        have hmem : (Sum.inl ⟨1, by decide⟩ : {v : Fin 5 // v ≠ 0} ⊕ Fin 6) ∈ Set.range Sum.inr :=
          huniv ▸ Set.mem_univ _
        simp at hmem,
      ⟨.inr 0, ⟨0, rfl⟩, .inr 1, ⟨1, rfl⟩, by decide⟩⟩
  have hnot_comp : ¬ IsComparabilityGraph G := fun hcomp ↦
    not_isComparabilityGraph_cycleGraph_five
      (Embedding.isComparabilityGraph
        (Embedding.replaceWithModuleBase (cycleGraph 5) 0 (cycleGraph 6) 0) hcomp)
  have hP : G.IsModularPartition cycleFiveSixPartition := isModularPartition_cycleFiveSixPartition
  let r := Embedding.replaceWithModuleBase (cycleGraph 5) 0 (cycleGraph 6) 0
  have hr : ∀ i : Fin 5, r i ∈ cycleFiveSixPartition i := fun i ↦ by
    by_cases hi : i = 0
    · subst hi
      simp [r, cycleFiveSixPartition]
    · simp [r, Embedding.replaceWithModuleBase_apply_of_ne (cycleGraph 5) (cycleGraph 6) 0 hi,
        cycleFiveSixPartition, hi]
  have hquot : G.modularQuotient cycleFiveSixPartition = cycleGraph 5 := by
    ext i j
    exact (hP.quotientEmbedding r hr).map_adj_iff.symm.trans r.map_adj_iff
  let iso0 : cycleGraph 6 ≃g G.induce (cycleFiveSixPartition 0) :=
    { toFun := fun b ↦ ⟨.inr b, by simp [cycleFiveSixPartition]⟩
      invFun := fun
        | ⟨.inr b, _⟩ => b
        | ⟨.inl _, hu⟩ => (by simp [cycleFiveSixPartition] at hu : False).elim
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | ⟨.inr _, _⟩ => rfl
        | ⟨.inl _, hu⟩ => (by simp [cycleFiveSixPartition] at hu : False).elim
      map_rel_iff' := Iff.rfl }
  have hcomp_parts : ∀ i : Fin 5, IsComparabilityGraph (G.induce (cycleFiveSixPartition i)) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      exact (Iso.isComparabilityGraph_iff iso0).mp isComparabilityGraph_cycleGraph_six
    · have hsub : Subsingleton (cycleFiveSixPartition i) := by
        simp only [cycleFiveSixPartition, hi, ↓reduceDIte]
        exact Set.subsingleton_singleton.coe_sort
      exact isComparabilityGraph_of_subsingleton _
  have hword : IsWordRepresentable G :=
    (IsModularPartition.isWordRepresentable_iff hP hconn).mpr
      ⟨hcomp_parts, hquot ▸ isWordRepresentable_cycleGraph_five⟩
  have hsup : (⨆ i : Fin 5, permRepresentationNumber (G.induce (cycleFiveSixPartition i))) = 3 := by
    have h0 : permRepresentationNumber (G.induce (cycleFiveSixPartition 0)) = 3 :=
      (Iso.permRepresentationNumber_eq iso0.symm).trans permRepresentationNumber_cycleGraph_six
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · by_cases hi : i = 0
      · subst hi; exact h0.le
      · have hsub : Subsingleton (cycleFiveSixPartition i) := by
          simp only [cycleFiveSixPartition, hi, ↓reduceDIte]
          exact Set.subsingleton_singleton.coe_sort
        have : Nonempty (cycleFiveSixPartition i) := (hP.nonempty i).to_subtype
        have htop : G.induce (cycleFiveSixPartition i) = ⊤ := by
          ext u v
          rw [hsub.elim u v]
          simp
        rw [htop, permRepresentationNumber_top]
        omega
    · have hbdd : BddAbove (Set.range fun i : Fin 5 ↦
          permRepresentationNumber (G.induce (cycleFiveSixPartition i))) :=
        (Set.finite_range _).bddAbove
      exact h0 ▸ le_ciSup hbdd 0
  have hrep : representationNumber G = 3 := by
    rw [IsModularPartition.representationNumber_eq_sup hP hconn hword, hquot,
      representationNumber_cycleGraph_five, hsup]
    rfl
  exact ⟨hconn, hdecomp, hnot_comp, cycleFiveSixPartition, hP, hquot, hword, hrep⟩

end BenchmarksAndSharpness

end Papers.arxiv_2412_17648
