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

public import Papers.arxiv_2412_17648.Comparability
public import Papers.arxiv_2412_17648.Defs
public import Papers.arxiv_2412_17648.ModularReplacement

/-!
# Word-Representability and Comparability of Vertex-Module Replacements

This module establishes the equivalence between comparability graphs and permutationally
representable graphs (Kitaev--Seif), the bridge between permutation-representation number
$\mathcal{R}^p(G)$ and Dushnik--Miller poset order dimension $\dim(P_G)$, the characterization of
word-representability and comparability for the vertex-module replacement $G_a[M]$ together with
exact formulas for $\mathcal{R}(G_a[M])$ and $\mathcal{R}^p(G_a[M])$, and the concrete wheel-graph
benchmarks $W_5$ and $W_6$ from Dwary and Krishna (`arXiv:2412.17648v1`).

## Main declarations

* **Finiteness of represented graphs**:
  `Papers.arxiv_2412_17648.RepresentsWord.finite`,
  `Papers.arxiv_2412_17648.IsWordRepresentable.finite`,
  `Papers.arxiv_2412_17648.IsKWordRepresentable.finite`,
  `Papers.arxiv_2412_17648.IsKPermRepresentable.finite`,
  `Papers.arxiv_2412_17648.IsPermRepresentable.finite`.
* **Kitaev--Seif equivalence, order dimension bridge, and neighborhood comparability**:
  `Papers.arxiv_2412_17648.Order.IsLinearExtensionList.isKPermRepresentable`,
  `Papers.arxiv_2412_17648.IsPermRepresentable.isComparabilityGraph`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_iff_isPermRepresentable`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_le_orderDimension`,
  `Papers.arxiv_2412_17648.IsTransitiveOrientation.permRepresentationNumber_le_orderDimension`,
  `Papers.arxiv_2412_17648.IsComparabilityGraph.exists_orderDimension_eq_permRepresentationNumber`,
  `Papers.arxiv_2412_17648.IsComparabilityGraph.exists_partialOrder_orderDimension_eq`,
  `Papers.arxiv_2412_17648.IsKPermRepresentable.isComparabilityGraph_compl`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_cycleGraph_six`,
  `Papers.arxiv_2412_17648.IsWordRepresentable.isComparabilityGraph_induce_neighborSet`.
* **Word-representability and representation number of $G_a[M]$**:
  `Papers.arxiv_2412_17648.IsKWordRepresentable.replaceWithModule_of_isKPermRepresentable`,
  `Papers.arxiv_2412_17648.IsWordRepresentable.replaceWithModule`,
  `Papers.arxiv_2412_17648.representationNumber_replaceWithModule_le`,
  `Papers.arxiv_2412_17648.representationNumber_replaceWithModule_of_exists_adj`,
  `Papers.arxiv_2412_17648.isWordRepresentable_replaceWithModule_iff_of_exists_adj`,
  `Papers.arxiv_2412_17648.representationNumber_replaceWithModule_eq`,
  `Papers.arxiv_2412_17648.representationNumber_replaceWithModule`,
  `Papers.arxiv_2412_17648.isWordRepresentable_replaceWithModule_iff`.
* **Comparability and permutation-representation number of $G_a[M]$**:
  `Papers.arxiv_2412_17648.IsKPermRepresentable.replaceWithModule`,
  `Papers.arxiv_2412_17648.IsPermRepresentable.replaceWithModule`,
  `Papers.arxiv_2412_17648.isPermRepresentable_replaceWithModule_iff`,
  `Papers.arxiv_2412_17648.IsComparabilityGraph.replaceWithModule`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_replaceWithModule_iff`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_replaceWithModule_eq`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_replaceWithModule`.
* **Wheel-graph benchmarks ($W_5$ and $W_6$) and single-vertex sharpness witnesses**:
  `Papers.arxiv_2412_17648.not_isWordRepresentable_wheelGraph_five`,
  `Papers.arxiv_2412_17648.isWordRepresentable_wheelGraph_six`,
  `Papers.arxiv_2412_17648.representationNumber_wheelGraph_six`,
  `Papers.arxiv_2412_17648.representationNumber_wheelGraph_six_ne_max_rep`,
  `Papers.arxiv_2412_17648.isWordRepresentable_replaceWithModule_fin_one_cycleGraph_five`,
  `Papers.arxiv_2412_17648.representationNumber_replaceWithModule_fin_one_cycleGraph_six_ne`.

## Source correspondence

* Section 1 (`main.tex` lines 71--73):
  `Papers.arxiv_2412_17648.isComparabilityGraph_iff_isPermRepresentable`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_le_orderDimension`,
  `Papers.arxiv_2412_17648.IsComparabilityGraph.exists_partialOrder_orderDimension_eq`.
* Section 2, Remark 2 and Figure 1 (`main.tex` lines 106--108):
  `Papers.arxiv_2412_17648.not_isWordRepresentable_wheelGraph_five`.
* Section 2, Theorem 2 (`main.tex` lines 172--174):
  `Papers.arxiv_2412_17648.IsWordRepresentable.replaceWithModule`.
* Section 2, Example 1 on $W_6$ (`main.tex` lines 178--180):
  `Papers.arxiv_2412_17648.permRepresentationNumber_cycleGraph_six`,
  `Papers.arxiv_2412_17648.isWordRepresentable_wheelGraph_six`,
  `Papers.arxiv_2412_17648.representationNumber_wheelGraph_six`,
  `Papers.arxiv_2412_17648.representationNumber_wheelGraph_six_ne_max_rep`.
* Section 2, Theorem 3 (`main.tex` lines 184--186):
  `Papers.arxiv_2412_17648.representationNumber_replaceWithModule_eq`,
  `Papers.arxiv_2412_17648.representationNumber_replaceWithModule`.
* Section 2, Theorem 4 (`main.tex` lines 191--198):
  `Papers.arxiv_2412_17648.IsWordRepresentable.isComparabilityGraph_induce_neighborSet`,
  `Papers.arxiv_2412_17648.isWordRepresentable_replaceWithModule_iff`.
* Section 2, Theorem 5 (`main.tex` lines 202--218):
  `Papers.arxiv_2412_17648.isComparabilityGraph_replaceWithModule_iff`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_replaceWithModule_eq`,
  `Papers.arxiv_2412_17648.permRepresentationNumber_replaceWithModule`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17648

open SimpleGraph

/-! ### 1. Finiteness of word-representable and permutationally representable graphs -/

section Finiteness

/-- Any graph represented by a finite word over its vertex type has a finite vertex type. -/
theorem RepresentsWord.finite {V : Type*} {G : SimpleGraph V} {w : List V}
    (h : RepresentsWord G w) : Finite V :=
  Finite.of_surjective w.get fun v ↦ List.mem_iff_get.mp (h.mem v)

/-- Every word-representable simple graph lives on a finite vertex type. -/
theorem IsWordRepresentable.finite {V : Type*} {G : SimpleGraph V}
    (h : IsWordRepresentable G) : Finite V :=
  let ⟨_, hw⟩ := isWordRepresentable_iff.mp h
  hw.finite

/-- Every $k$-word-representable simple graph lives on a finite vertex type. -/
theorem IsKWordRepresentable.finite {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsKWordRepresentable G k) : Finite V :=
  h.isWordRepresentable.finite

/-- Every permutationally $k$-representable simple graph lives on a finite vertex type. -/
theorem IsKPermRepresentable.finite {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsKPermRepresentable G k) : Finite V :=
  h.isKWordRepresentable.finite

/-- Every permutationally representable simple graph lives on a finite vertex type. -/
theorem IsPermRepresentable.finite {V : Type*} {G : SimpleGraph V}
    (h : IsPermRepresentable G) : Finite V :=
  h.isWordRepresentable.finite

end Finiteness

/-! ### 2. Kitaev--Seif equivalence, poset order dimension, and $C_6$ benchmark -/

section KitaevSeifAndOrderDimension

private lemma isPermWord_ofFn {P : Type*} [Fintype P] (e : Fin (Fintype.card P) ≃ P) :
    IsPermWord (List.ofFn e) :=
  isPermWord_iff.mpr ⟨List.nodup_ofFn.mpr e.injective,
    fun v ↦ List.mem_ofFn.mpr ⟨e.symm v, e.apply_symm_apply v⟩⟩

private lemma sublist_pair_ofFn_lt {α : Type*} {n : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) {i j : Fin n} (h : [f i, f j].Sublist (List.ofFn f)) :
    i < j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ] at h
    rcases List.sublist_cons_iff.mp h with hsub | ⟨u, heq, hsub⟩
    · obtain ⟨i', hi'⟩ := List.mem_ofFn.mp (hsub.subset List.mem_cons_self)
      obtain ⟨j', hj'⟩ := List.mem_ofFn.mp (hsub.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [← hf hi', ← hf hj'] at hsub ⊢
      exact Fin.succ_lt_succ_iff.mpr (ih (hf.comp (Fin.succ_injective n)) hsub)
    · obtain ⟨hf0, rfl⟩ := List.cons.inj heq
      obtain ⟨j', hj'⟩ := List.mem_ofFn.mp (hsub.subset List.mem_cons_self)
      rw [hf hf0, ← hf hj']
      exact Fin.succ_pos j'

private lemma wordRestrict_ofFn_pair_eq_iff {P : Type*} {n : ℕ} (e : Fin n ≃ P) (x y : P) :
    wordRestrict (List.ofFn e) {x, y} = [x, y] ↔ e.symm x < e.symm y := by
  refine ⟨fun h ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : [e (e.symm x), e (e.symm y)].Sublist (List.ofFn e) := by
      simpa only [e.apply_symm_apply, ← h] using wordRestrict_sublist (List.ofFn e) {x, y}
    exact sublist_pair_ofFn_lt e.injective hsub
  · have hxy : x ≠ y := fun h ↦ hlt.ne (congrArg e.symm h)
    have hnd : (List.ofFn e).Nodup := List.nodup_ofFn.mpr e.injective
    have hp : IsPermWord (List.ofFn e) :=
      isPermWord_iff.mpr ⟨hnd, fun v ↦ List.mem_ofFn.mpr ⟨e.symm v, e.apply_symm_apply v⟩⟩
    rcases wordRestrict_pair_of_isPermWord hp hxy with h | h
    · exact h
    · have hsub : [e (e.symm y), e (e.symm x)].Sublist (List.ofFn e) := by
        simpa only [e.apply_symm_apply, ← h] using wordRestrict_sublist (List.ofFn e) {x, y}
      exact (lt_asymm hlt (sublist_pair_ofFn_lt e.injective hsub)).elim

private lemma length_of_isPermWord {V : Type*} [Fintype V] {p : List V} (hp : IsPermWord p) :
    p.length = Fintype.card V := by
  classical
  obtain ⟨hnd, hmem⟩ := isPermWord_iff.mp hp
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
  exact congrArg Finset.card (Finset.ext fun v ↦ by simp [hmem v])

private noncomputable def permWordEquiv {V : Type*} [Fintype V] {p : List V}
    (hp : IsPermWord p) : Fin (Fintype.card V) ≃ V :=
  (finCongr (length_of_isPermWord hp).symm).trans
    (Equiv.ofBijective p.get ⟨List.nodup_iff_injective_get.mp (isPermWord_iff.mp hp).1,
      fun v ↦ List.mem_iff_get.mp ((isPermWord_iff.mp hp).2 v)⟩)

private lemma ofFn_permWordEquiv {V : Type*} [Fintype V] {p : List V} (hp : IsPermWord p) :
    List.ofFn (permWordEquiv hp) = p :=
  List.ext_getElem (by simp [length_of_isPermWord hp]) fun _ _ _ ↦ by
    simp [permWordEquiv, Equiv.ofBijective]

private lemma wordRestrict_permWord_pair_eq_iff {V : Type*} [Fintype V] {p : List V}
    (hp : IsPermWord p) (x y : V) :
    wordRestrict p {x, y} = [x, y] ↔ (permWordEquiv hp).symm x < (permWordEquiv hp).symm y := by
  rw [← wordRestrict_ofFn_pair_eq_iff (permWordEquiv hp), ofFn_permWordEquiv]

/-- Every linear extension realizer of length $k$ on a finite poset $P$ induces a permutational
$k$-representation of its comparability graph. -/
theorem Order.IsLinearExtensionList.isKPermRepresentable {P : Type*} [PartialOrder P]
    [Fintype P] {G : SimpleGraph P} (hG : ∀ a b : P, G.Adj a b ↔ a < b ∨ b < a)
    {es : List (Fin (Fintype.card P) ≃ P)} (hes : Order.IsLinearExtensionList es) :
    IsKPermRepresentable G es.length := by
  let ps : List (List P) := es.map fun (e : Fin (Fintype.card P) ≃ P) ↦ List.ofFn e
  have hps : ∀ p ∈ ps, IsPermWord p := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    exact isPermWord_ofFn e
  have hps_ne : ps ≠ [] := by simpa [ps] using hes.ne_nil
  refine isKPermRepresentable_iff.mpr ⟨ps, by simp [ps], hps,
    representsWord_iff.mpr ⟨fun v ↦ ?_, fun a b ↦ ?_⟩⟩
  · obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil es hes.ne_nil
    exact List.mem_flatten.mpr ⟨List.ofFn e₀, List.mem_map_of_mem he₀,
      (isPermWord_iff.mp (isPermWord_ofFn e₀)).2 v⟩
  · rw [hG a b, wordAlternates_flatten_of_isPermWord hps hps_ne]
    refine or_congr ?_ ?_
    · rw [hes.lt_iff]
      simp only [ps, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        wordRestrict_ofFn_pair_eq_iff]
    · rw [hes.lt_iff]
      simp only [ps, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun e _ ↦ ?_
      rw [Set.pair_comm a b, wordRestrict_ofFn_pair_eq_iff]

private lemma exists_isTransitiveOrientation_and_realizer_of_isKPermRepresentable
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (h : IsKPermRepresentable G k) :
    ∃ (r : V → V → Prop) (hr : IsTransitiveOrientation G r)
      (es : List (Fin (Fintype.card V) ≃ V)),
      es.length = k ∧ @Order.IsLinearExtensionList V hr.toPartialOrder ‹_› es := by
  obtain ⟨ps, hlen, hps, hrep⟩ := isKPermRepresentable_iff.mp h
  have hk : 1 ≤ k := h.one_le
  have hne : ps ≠ [] := by
    rintro rfl
    simp at hlen
    omega
  let r : V → V → Prop := fun a b ↦ a ≠ b ∧ ∀ p ∈ ps, wordRestrict p {a, b} = [a, b]
  have hr : IsTransitiveOrientation G r := by
    refine isTransitiveOrientation_iff.mpr ⟨fun a b ↦ ?_, fun a b hab hba ↦ ?_,
      fun a b c hab hbc ↦ ?_⟩
    · by_cases hab : a = b
      · subst hab
        simp [r]
      · rw [hrep.adj_iff, wordAlternates_flatten_of_isPermWord hps hne]
        refine or_congr ?_ ?_
        · simp [r, hab]
        · simp [r, Ne.symm hab, Set.pair_comm a b]
    · obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil ps hne
      have h1 := (wordRestrict_permWord_pair_eq_iff (hps p₀ hp₀) a b).mp (hab.2 p₀ hp₀)
      have h2 := (wordRestrict_permWord_pair_eq_iff (hps p₀ hp₀) b a).mp (hba.2 p₀ hp₀)
      exact lt_asymm h1 h2
    · obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil ps hne
      have hlt_all : ∀ (p : List V) (hp : p ∈ ps),
          (permWordEquiv (hps p hp)).symm a < (permWordEquiv (hps p hp)).symm c := fun p hp ↦
        lt_trans
          ((wordRestrict_permWord_pair_eq_iff (hps p hp) a b).mp (hab.2 p hp))
          ((wordRestrict_permWord_pair_eq_iff (hps p hp) b c).mp (hbc.2 p hp))
      have hac : a ≠ c := fun heq ↦ (hlt_all p₀ hp₀).ne (congrArg _ heq)
      exact ⟨hac, fun p hp ↦ (wordRestrict_permWord_pair_eq_iff (hps p hp) a c).mpr (hlt_all p hp)⟩
  let _ : PartialOrder V := hr.toPartialOrder
  let es : List (Fin (Fintype.card V) ≃ V) := ps.pmap (fun p hp ↦ permWordEquiv hp) hps
  have hes_ne : es ≠ [] := by
    rintro hnil
    exact hne (List.length_eq_zero_iff.mp (by simpa [es] using congrArg List.length hnil))
  have hes_ext : ∀ e ∈ es, e.IsLinearExtension := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_pmap.mp he
    refine Equiv.isLinearExtension_iff_lt.mpr fun i j hij ↦ ?_
    rw [hr.toPartialOrder_lt_iff] at hij
    have hlt := (wordRestrict_permWord_pair_eq_iff (hps p hp) _ _).mp (hij.2 p hp)
    simpa only [Equiv.symm_apply_apply] using hlt
  refine ⟨r, hr, es, by simp [es, hlen], Order.isLinearExtensionList_iff.mpr
    ⟨hes_ne, hes_ext, fun x y ↦ ⟨fun hxy e he ↦ (hes_ext e he).symm_le_of_le hxy, fun hall ↦ ?_⟩⟩⟩
  rw [hr.toPartialOrder_le_iff]
  by_cases hxy : x = y
  · exact Or.inl hxy
  · refine Or.inr ⟨hxy, fun p hp ↦ (wordRestrict_permWord_pair_eq_iff (hps p hp) x y).mpr ?_⟩
    have hle := hall (permWordEquiv (hps p hp)) (List.mem_pmap.mpr ⟨p, hp, rfl⟩)
    exact lt_of_le_of_ne hle fun heq ↦ hxy ((permWordEquiv (hps p hp)).symm.injective heq)

/-- Every permutationally representable simple graph is a comparability graph. -/
theorem IsPermRepresentable.isComparabilityGraph {V : Type*} {G : SimpleGraph V}
    (h : IsPermRepresentable G) : IsComparabilityGraph G := by
  have : Finite V := h.finite
  cases nonempty_fintype V
  by_cases hV : Nonempty V
  · obtain ⟨k, hk⟩ := isPermRepresentable_iff.mp h
    obtain ⟨r, hr, _, _, _⟩ :=
      exists_isTransitiveOrientation_and_realizer_of_isKPermRepresentable hk
    exact isComparabilityGraph_iff.mpr ⟨r, hr⟩
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp fun hnt ↦ hV hnt.to_nonempty
    exact isComparabilityGraph_of_subsingleton G

/-- **Kitaev--Seif Theorem**: on a finite vertex type, a simple graph is a comparability graph if
and only if it is permutationally representable. -/
theorem isComparabilityGraph_iff_isPermRepresentable {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsComparabilityGraph G ↔ IsPermRepresentable G := by
  cases nonempty_fintype V
  refine ⟨fun hG ↦ ?_, IsPermRepresentable.isComparabilityGraph⟩
  obtain ⟨po, hpo⟩ := isComparabilityGraph_iff_exists_partialOrder.mp hG
  let _ : PartialOrder V := po
  obtain ⟨es, hes⟩ := Order.exists_isLinearExtensionList (P := V)
  exact isPermRepresentable_iff.mpr ⟨es.length, hes.isKPermRepresentable hpo⟩

/-- For any finite poset structure on $V$ whose strict comparability relation coincides with
adjacency in $G$, the permutation-representation number $\mathcal{R}^p(G)$ is at most the
Dushnik--Miller order dimension $\dim(V)$. -/
theorem permRepresentationNumber_le_orderDimension {V : Type*} [PartialOrder V] [Fintype V]
    {G : SimpleGraph V} (hG : ∀ a b : V, G.Adj a b ↔ a < b ∨ b < a) :
    permRepresentationNumber G ≤ Order.orderDimension V := by
  obtain ⟨es, hlen, hes⟩ := Order.exists_isLinearExtensionList_length_eq_orderDimension (P := V)
  exact hlen ▸ (hes.isKPermRepresentable hG).permRepresentationNumber_le

/-- For any transitive orientation $r$ of a finite simple graph $G$, the permutation-representation
number $\mathcal{R}^p(G)$ is at most the order dimension of the poset induced by $r$. -/
theorem IsTransitiveOrientation.permRepresentationNumber_le_orderDimension {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : V → V → Prop} (hr : IsTransitiveOrientation G r) :
    permRepresentationNumber G ≤ @Order.orderDimension V hr.toPartialOrder ‹_› :=
  let _ : PartialOrder V := hr.toPartialOrder
  Papers.arxiv_2412_17648.permRepresentationNumber_le_orderDimension fun _ _ ↦ hr.adj_iff

/-- Every nonempty finite comparability graph $G$ admits a transitive orientation $r$ whose induced
poset has Dushnik--Miller order dimension equal to $\mathcal{R}^p(G)$. -/
theorem IsComparabilityGraph.exists_orderDimension_eq_permRepresentationNumber
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : IsComparabilityGraph G) :
    ∃ (r : V → V → Prop) (hr : IsTransitiveOrientation G r),
      @Order.orderDimension V hr.toPartialOrder ‹_› = permRepresentationNumber G := by
  have hp : IsPermRepresentable G := isComparabilityGraph_iff_isPermRepresentable.mp hG
  obtain ⟨r, hr, es, hlen, hes⟩ :=
    exists_isTransitiveOrientation_and_realizer_of_isKPermRepresentable
      hp.isKPermRepresentable_permRepresentationNumber
  refine ⟨r, hr, le_antisymm ?_ hr.permRepresentationNumber_le_orderDimension⟩
  let _ : PartialOrder V := hr.toPartialOrder
  exact hlen ▸ hes.orderDimension_le

/-- Every nonempty finite comparability graph $G$ induces a partial order $P_G$ on $V$ whose strict
comparability graph is $G$ and whose order dimension equals $\mathcal{R}^p(G)$. -/
theorem IsComparabilityGraph.exists_partialOrder_orderDimension_eq
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : IsComparabilityGraph G) :
    ∃ (po : PartialOrder V),
      (∀ a b : V, G.Adj a b ↔ @LT.lt V po.toLT a b ∨ @LT.lt V po.toLT b a) ∧
        @Order.orderDimension V po ‹_› = permRepresentationNumber G := by
  obtain ⟨r, hr, heq⟩ := hG.exists_orderDimension_eq_permRepresentationNumber
  exact ⟨hr.toPartialOrder, fun _ _ ↦ hr.adj_iff, heq⟩

/-- If a simple graph $G$ is permutationally $2$-representable, then its complement $G^c$ is a
comparability graph (i.e., $G$ is a permutation graph). -/
theorem IsKPermRepresentable.isComparabilityGraph_compl {V : Type*} {G : SimpleGraph V}
    (h : IsKPermRepresentable G 2) : IsComparabilityGraph Gᶜ := by
  have : Finite V := h.finite
  cases nonempty_fintype V
  obtain ⟨ps, hlen, hps, hrep⟩ := isKPermRepresentable_iff.mp h
  obtain ⟨p₁, p₂, rfl⟩ := List.length_eq_two.mp hlen
  let e₁ := permWordEquiv (hps p₁ List.mem_cons_self)
  let e₂ := permWordEquiv (hps p₂ (List.mem_cons_of_mem _ List.mem_cons_self))
  let r : V → V → Prop := fun a b ↦ e₁.symm a < e₁.symm b ∧ e₂.symm b < e₂.symm a
  refine isComparabilityGraph_iff.mpr ⟨r, isTransitiveOrientation_iff.mpr
    ⟨fun a b ↦ ?_, fun a b hab hba ↦ lt_asymm hab.1 hba.1,
      fun a b c hab hbc ↦ ⟨lt_trans hab.1 hbc.1, lt_trans hbc.2 hab.2⟩⟩⟩
  by_cases hab : a = b
  · subst hab
    simp [r]
  · rw [compl_adj, hrep.adj_iff, wordAlternates_flatten_of_isPermWord hps (by simp)]
    have hmem : ∀ P : List V → Prop, (∀ p ∈ [p₁, p₂], P p) ↔ P p₁ ∧ P p₂ := fun P ↦ by simp
    rw [hmem, hmem,
      wordRestrict_permWord_pair_eq_iff (hps p₁ List.mem_cons_self) a b,
      wordRestrict_permWord_pair_eq_iff (hps p₂ (List.mem_cons_of_mem _ List.mem_cons_self)) a b,
      Set.pair_comm a b,
      wordRestrict_permWord_pair_eq_iff (hps p₁ List.mem_cons_self) b a,
      wordRestrict_permWord_pair_eq_iff (hps p₂ (List.mem_cons_of_mem _ List.mem_cons_self)) b a]
    change (a ≠ b ∧ ¬ ((e₁.symm a < e₁.symm b ∧ e₂.symm a < e₂.symm b) ∨
        (e₁.symm b < e₁.symm a ∧ e₂.symm b < e₂.symm a))) ↔
      (e₁.symm a < e₁.symm b ∧ e₂.symm b < e₂.symm a) ∨
        (e₁.symm b < e₁.symm a ∧ e₂.symm a < e₂.symm b)
    rcases lt_or_gt_of_ne (e₁.symm.injective.ne hab) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (e₂.symm.injective.ne hab) with h2 | h2 <;>
      simp [hab, h1, h2, lt_asymm h1, lt_asymm h2]

/-- The permutation-representation number of the $6$-cycle $C_6$ equals $3$. -/
theorem permRepresentationNumber_cycleGraph_six :
    permRepresentationNumber (cycleGraph 6) = 3 := by
  have h3 : IsKPermRepresentable (cycleGraph 6) 3 := isKPermRepresentable_cycleGraph_six_three
  have hp : IsPermRepresentable (cycleGraph 6) := isPermRepresentable_iff.mpr ⟨3, h3⟩
  have hle : permRepresentationNumber (cycleGraph 6) ≤ 3 := h3.permRepresentationNumber_le
  have hge : 1 ≤ permRepresentationNumber (cycleGraph 6) := hp.one_le_permRepresentationNumber
  have hne1 : permRepresentationNumber (cycleGraph 6) ≠ 1 := by
    intro h1
    have htop : cycleGraph 6 = ⊤ := isKPermRepresentable_one_iff_eq_top.mp
      (h1 ▸ hp.isKPermRepresentable_permRepresentationNumber)
    rw [cycleGraph_eq_top_iff] at htop
    omega
  have hne2 : permRepresentationNumber (cycleGraph 6) ≠ 2 := by
    intro h2
    have h2p : IsKPermRepresentable (cycleGraph 6) 2 :=
      h2 ▸ hp.isKPermRepresentable_permRepresentationNumber
    exact not_isComparabilityGraph_compl_cycleGraph_six h2p.isComparabilityGraph_compl
  omega

/-- **Kitaev--Pyatkin Neighborhood Comparability Theorem**: in any word-representable graph $G$,
the subgraph induced by the open neighborhood $N_G(b)$ of any vertex $b$ is a comparability
graph. -/
theorem IsWordRepresentable.isComparabilityGraph_induce_neighborSet {V : Type*}
    {G : SimpleGraph V} (hG : IsWordRepresentable G) (b : V) :
    IsComparabilityGraph (G.induce (G.neighborSet b)) :=
  (hG.isPermRepresentable_induce_neighborSet b).isComparabilityGraph

end KitaevSeifAndOrderDimension

/-! ### 3. Word substitution at a vertex and module replacement theorems -/

section WordSubstitution

private def substAtVertex {V V' : Type*} [DecidableEq V] (a : V) :
    List V → List (List V') → List ({v : V // v ≠ a} ⊕ V')
  | [], _ => []
  | x :: u, qs =>
    if hx : x = a then
      match qs with
      | [] => []
      | q :: qs' => q.map Sum.inr ++ substAtVertex a u qs'
    else
      Sum.inl ⟨x, hx⟩ :: substAtVertex a u qs

@[simp] private lemma substAtVertex_nil {V V' : Type*} [DecidableEq V] (a : V)
    (qs : List (List V')) : substAtVertex a [] qs = [] := rfl

@[simp] private lemma substAtVertex_cons_self {V V' : Type*} [DecidableEq V] (a : V)
    (u : List V) (q : List V') (qs : List (List V')) :
    substAtVertex a (a :: u) (q :: qs) = q.map Sum.inr ++ substAtVertex a u qs := by
  simp [substAtVertex]

private lemma substAtVertex_cons_of_ne {V V' : Type*} [DecidableEq V] {a x : V} (hx : x ≠ a)
    (u : List V) (qs : List (List V')) :
    substAtVertex a (x :: u) qs = Sum.inl ⟨x, hx⟩ :: substAtVertex a u qs := by
  simp [substAtVertex, hx]

private lemma substAtVertex_ind {V V' : Type*} (a : V)
    {P : List V → List (List V') → Prop}
    (hnil : P [] [])
    (hself : ∀ (u : List V) (q : List V') (qs : List (List V')),
      letterCount u a = qs.length → P u qs → P (a :: u) (q :: qs))
    (hne : ∀ {x : V}, x ≠ a → ∀ (u : List V) (qs : List (List V')),
      letterCount u a = qs.length → P u qs → P (x :: u) qs) :
    ∀ (u : List V) (qs : List (List V')), letterCount u a = qs.length → P u qs := by
  classical
  intro u
  induction u with
  | nil =>
    intro qs hcnt
    rw [letterCount_nil] at hcnt
    exact List.length_eq_zero_iff.mp hcnt.symm ▸ hnil
  | cons x u' ih =>
    intro qs hcnt
    by_cases hx : x = a
    · subst hx
      rw [letterCount_cons_self] at hcnt
      cases qs with
      | nil => simp at hcnt
      | cons q qs' =>
        have hcnt' : letterCount u' x = qs'.length := Nat.succ.inj hcnt
        exact hself u' q qs' hcnt' (ih qs' hcnt')
    · rw [letterCount_cons_of_ne hx] at hcnt
      exact hne hx u' qs hcnt (ih qs hcnt)

private lemma letterCount_map_inr {V V' : Type*} {a : V} (q : List V') (y : V') :
    letterCount (q.map Sum.inr : List ({v : V // v ≠ a} ⊕ V')) (.inr y) = letterCount q y := by
  induction q with
  | nil => simp
  | cons z l ih =>
    by_cases hzy : z = y
    · subst hzy; simp [ih]
    · rw [List.map_cons, letterCount_cons_of_ne (Sum.inr_injective.ne hzy),
        letterCount_cons_of_ne hzy, ih]

private lemma letterCount_substAtVertex_inl {V V' : Type*} [DecidableEq V] (a : V)
    (u : List V) (qs : List (List V')) (hcnt : letterCount u a = qs.length)
    (c : {v : V // v ≠ a}) :
    letterCount (substAtVertex a u qs) (.inl c) = letterCount u c.1 := by
  refine substAtVertex_ind a (P := fun u qs ↦
    letterCount (substAtVertex a u qs) (.inl c) = letterCount u c.1) (by simp) ?_ ?_ u qs hcnt
  · intro u' q qs' _ ih
    have hnot : (.inl c : {v : V // v ≠ a} ⊕ V') ∉ q.map Sum.inr := by simp
    rw [substAtVertex_cons_self, letterCount_append, letterCount_eq_zero_iff_notMem.mpr hnot,
      zero_add, ih, letterCount_cons_of_ne c.2.symm]
  · intro x hx u' qs' _ ih
    rw [substAtVertex_cons_of_ne hx]
    by_cases hxc : x = c.1
    · rw [show (⟨x, hx⟩ : {v : V // v ≠ a}) = c from Subtype.ext hxc, hxc,
        letterCount_cons_self, letterCount_cons_self, ih]
    · have hne : (Sum.inl ⟨x, hx⟩ : {v : V // v ≠ a} ⊕ V') ≠ .inl c :=
        fun h ↦ hxc (congrArg Subtype.val (Sum.inl.inj h))
      rw [letterCount_cons_of_ne hne, letterCount_cons_of_ne hxc, ih]

private lemma letterCount_substAtVertex_inr {V V' : Type*} [DecidableEq V] (a : V)
    (u : List V) (qs : List (List V')) (hcnt : letterCount u a = qs.length)
    (hqs : ∀ q ∈ qs, IsPermWord q) (y : V') :
    letterCount (substAtVertex a u qs) (.inr y) = qs.length := by
  refine substAtVertex_ind a (P := fun u qs ↦
    (∀ q ∈ qs, IsPermWord q) → letterCount (substAtVertex a u qs) (.inr y) = qs.length)
    (fun _ ↦ by simp) ?_ ?_ u qs hcnt hqs
  · intro u' q qs' _ ih hqs_all
    have hq := isPermWord_iff_isUniformWord_one.mp (hqs_all q List.mem_cons_self)
    rw [substAtVertex_cons_self, letterCount_append, letterCount_map_inr,
      isUniformWord_iff.mp hq y, ih (fun q' hq' ↦ hqs_all q' (List.mem_cons_of_mem _ hq')),
      List.length_cons, Nat.add_comm]
  · intro x hx u' qs' _ ih hqs_all
    rw [substAtVertex_cons_of_ne hx, letterCount_cons_of_ne Sum.inl_ne_inr, ih hqs_all]

private def embedBase {V V' : Type*} [DecidableEq V] (a : V) (y : V') (z : V) :
    {v : V // v ≠ a} ⊕ V' :=
  if hz : z = a then .inr y else .inl ⟨z, hz⟩

private lemma embedBase_injective {V V' : Type*} [DecidableEq V] (a : V) (y : V') :
    Function.Injective (embedBase a y) := by
  intro z₁ z₂ h
  by_cases h₁ : z₁ = a <;> by_cases h₂ : z₂ = a
  · exact h₁.trans h₂.symm
  · simp [embedBase, h₁, h₂] at h
  · simp [embedBase, h₁, h₂] at h
  · simp only [embedBase, h₁, h₂, ↓reduceDIte] at h
    exact congrArg Subtype.val (Sum.inl.inj h)

private lemma wordRestrict_cons_inl_embedBase {V V' : Type*} [DecidableEq V] {a x : V}
    (hx : x ≠ a) (y : V') {B : Set ({v : V // v ≠ a} ⊕ V')} {C : Set V}
    (hBC : (Sum.inl ⟨x, hx⟩ : {v : V // v ≠ a} ⊕ V') ∈ B ↔ x ∈ C)
    (l : List ({v : V // v ≠ a} ⊕ V')) (u : List V)
    (ih : wordRestrict l B = (wordRestrict u C).map (embedBase a y)) :
    wordRestrict (Sum.inl ⟨x, hx⟩ :: l) B = (wordRestrict (x :: u) C).map (embedBase a y) := by
  by_cases hmem : x ∈ C
  · rw [wordRestrict_cons_of_mem (hBC.mpr hmem), wordRestrict_cons_of_mem hmem,
      List.map_cons, ih]
    simp [embedBase, hx]
  · rw [wordRestrict_cons_of_notMem (mt hBC.mp hmem), wordRestrict_cons_of_notMem hmem, ih]

private lemma wordRestrict_map_inr_eq_nil {V V' : Type*} {a : V} {l : List V'}
    {B : Set ({v : V // v ≠ a} ⊕ V')} (hl : ∀ z ∈ l, (.inr z : {v : V // v ≠ a} ⊕ V') ∉ B) :
    wordRestrict (l.map Sum.inr) B = [] := by
  induction l with
  | nil => simp
  | cons z ws ih =>
    rw [List.map_cons, wordRestrict_cons_of_notMem (hl z List.mem_cons_self),
      ih fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)]

private lemma wordRestrict_substAtVertex_inl_inl {V V' : Type*} [DecidableEq V] (a : V) (y : V')
    (u : List V) (qs : List (List V')) (hcnt : letterCount u a = qs.length)
    (c₁ c₂ : {v : V // v ≠ a}) :
    wordRestrict (substAtVertex a u qs) {.inl c₁, .inl c₂} =
      (wordRestrict u {c₁.1, c₂.1}).map (embedBase a y) := by
  refine substAtVertex_ind a (P := fun u qs ↦
    wordRestrict (substAtVertex a u qs) {.inl c₁, .inl c₂} =
      (wordRestrict u {c₁.1, c₂.1}).map (embedBase a y)) (by simp) ?_ ?_ u qs hcnt
  · intro u' q qs' _ ih
    rw [substAtVertex_cons_self, wordRestrict_append,
      wordRestrict_map_inr_eq_nil (fun _ _ ↦ by simp), List.nil_append,
      wordRestrict_cons_of_notMem (by simp [c₁.2.symm, c₂.2.symm]), ih]
  · intro x hx u' qs' _ ih
    rw [substAtVertex_cons_of_ne hx]
    exact wordRestrict_cons_inl_embedBase hx y (by simp [Subtype.ext_iff]) _ _ ih

private lemma wordRestrict_map_inr_inl_inr {V V' : Type*} {a : V} {q : List V'}
    (hq : IsPermWord q) (c : {v : V // v ≠ a}) (y : V') :
    wordRestrict (q.map Sum.inr : List ({v : V // v ≠ a} ⊕ V')) {.inl c, .inr y} = [.inr y] := by
  obtain ⟨hnd, hmem⟩ := isPermWord_iff.mp hq
  have hy : y ∈ q := hmem y
  clear hq hmem
  induction q with
  | nil => simp at hy
  | cons z l ih =>
    obtain ⟨hz_not, hnd_l⟩ := List.nodup_cons.mp hnd
    by_cases hzy : z = y
    · subst hzy
      rw [List.map_cons, wordRestrict_cons_of_mem (by simp),
        wordRestrict_map_inr_eq_nil fun w hw ↦ by simp [show w ≠ z from fun h ↦ hz_not (h ▸ hw)]]
    · rw [List.map_cons, wordRestrict_cons_of_notMem (by simp [hzy]),
        ih hnd_l ((List.mem_cons.mp hy).resolve_left (Ne.symm hzy))]

private lemma wordRestrict_substAtVertex_inl_inr {V V' : Type*} [DecidableEq V] (a : V) (y : V')
    (u : List V) (qs : List (List V')) (hcnt : letterCount u a = qs.length)
    (hqs : ∀ q ∈ qs, IsPermWord q) (c : {v : V // v ≠ a}) :
    wordRestrict (substAtVertex a u qs) {.inl c, .inr y} =
      (wordRestrict u {c.1, a}).map (embedBase a y) := by
  refine substAtVertex_ind a (P := fun u qs ↦ (∀ q ∈ qs, IsPermWord q) →
    wordRestrict (substAtVertex a u qs) {.inl c, .inr y} =
      (wordRestrict u {c.1, a}).map (embedBase a y)) (fun _ ↦ by simp) ?_ ?_ u qs hcnt hqs
  · intro u' q qs' _ ih hqs_all
    rw [substAtVertex_cons_self, wordRestrict_append,
      wordRestrict_map_inr_inl_inr (hqs_all q List.mem_cons_self) c y, List.singleton_append,
      wordRestrict_cons_of_mem (by simp), List.map_cons,
      ih (fun q' hq' ↦ hqs_all q' (List.mem_cons_of_mem _ hq'))]
    simp [embedBase]
  · intro x hx u' qs' _ ih hqs_all
    rw [substAtVertex_cons_of_ne hx]
    exact wordRestrict_cons_inl_embedBase hx y (by simp [Subtype.ext_iff, hx]) _ _ (ih hqs_all)

private lemma wordRestrict_substAtVertex_inr_inr {V V' : Type*} [DecidableEq V] (a : V)
    (u : List V) (qs : List (List V')) (hcnt : letterCount u a = qs.length) (y₁ y₂ : V') :
    wordRestrict (substAtVertex a u qs) {.inr y₁, .inr y₂} =
      (wordRestrict qs.flatten {y₁, y₂}).map Sum.inr := by
  refine substAtVertex_ind a (P := fun u qs ↦
    wordRestrict (substAtVertex a u qs) {.inr y₁, .inr y₂} =
      (wordRestrict qs.flatten {y₁, y₂}).map Sum.inr) (by simp) ?_ ?_ u qs hcnt
  · intro u' q qs' _ ih
    have himg : (Sum.inr '' ({y₁, y₂} : Set V') : Set ({v : V // v ≠ a} ⊕ V')) =
        {.inr y₁, .inr y₂} := by simp
    rw [substAtVertex_cons_self, wordRestrict_append, List.flatten_cons, wordRestrict_append,
      List.map_append, ← himg, wordRestrict_map_image Sum.inr_injective, himg, ih]
  · intro x hx u' qs' _ ih
    rw [substAtVertex_cons_of_ne hx, wordRestrict_cons_of_notMem (by simp), ih]

private lemma wordAlternates_of_wordRestrict_map {W U : Type*} {f : W → U}
    (hf : Function.Injective f) {v : List U} {w : List W} {x y : W}
    (hrest : wordRestrict v {f x, f y} = (wordRestrict w {x, y}).map f) :
    WordAlternates v (f x) (f y) ↔ WordAlternates w x y := by
  have himg : f '' ({x, y} : Set W) = {f x, f y} := by simp
  have hmap : wordRestrict (w.map f) {f x, f y} = (wordRestrict w {x, y}).map f := by
    rw [← himg, wordRestrict_map_image hf]
  have heq : wordRestrict v {f x, f y} = wordRestrict (w.map f) {f x, f y} := hrest.trans hmap.symm
  rw [← wordAlternates_map_iff hf]
  simp only [wordAlternates_iff, heq]

private lemma representsWord_substAtVertex {V V' : Type*} [DecidableEq V] [Nonempty V']
    {G : SimpleGraph V} {a : V} {M : SimpleGraph V'} {t : ℕ} (ht : 1 ≤ t)
    {w : List V} (hw_unif : IsUniformWord w t) (hw_rep : RepresentsWord G w)
    {ps' : List (List V')} (hps'_len : ps'.length = t) (hps' : ∀ p' ∈ ps', IsPermWord p')
    (hM_rep : RepresentsWord M ps'.flatten) :
    IsUniformWord (substAtVertex a w ps') t ∧
      RepresentsWord (replaceWithModule G a M) (substAtVertex a w ps') := by
  have hcnt : letterCount w a = ps'.length := (isUniformWord_iff.mp hw_unif a).trans hps'_len.symm
  have hunif : IsUniformWord (substAtVertex a w ps') t := isUniformWord_iff.mpr fun z ↦ by
    rcases z with c | y
    · rw [letterCount_substAtVertex_inl a w ps' hcnt c, isUniformWord_iff.mp hw_unif c.1]
    · rw [letterCount_substAtVertex_inr a w ps' hcnt hps' y, hps'_len]
  refine ⟨hunif, representsWord_iff.mpr ⟨fun z ↦ ?_, fun x z ↦ ?_⟩⟩
  · rw [← letterCount_pos_iff_mem, isUniformWord_iff.mp hunif z]; omega
  · rcases x with c₁ | y₁ <;> rcases z with c₂ | y₂
    · obtain ⟨y₀⟩ := ‹Nonempty V'›
      have hc₁ : embedBase a y₀ c₁.1 = .inl c₁ := by simp [embedBase, c₁.2]
      have hc₂ : embedBase a y₀ c₂.1 = .inl c₂ := by simp [embedBase, c₂.2]
      rw [replaceWithModule_adj_inl_inl, hw_rep.adj_iff, ← hc₁, ← hc₂]
      exact (wordAlternates_of_wordRestrict_map (embedBase_injective a y₀)
        (by rw [hc₁, hc₂]; exact wordRestrict_substAtVertex_inl_inl a y₀ w ps' hcnt c₁ c₂)).symm
    · have hc₁ : embedBase a y₂ c₁.1 = .inl c₁ := by simp [embedBase, c₁.2]
      have ha : embedBase a y₂ a = .inr y₂ := by simp [embedBase]
      rw [replaceWithModule_adj_inl_inr, hw_rep.adj_iff, ← hc₁, ← ha]
      exact (wordAlternates_of_wordRestrict_map (embedBase_injective a y₂)
        (by rw [hc₁, ha]; exact wordRestrict_substAtVertex_inl_inr a y₂ w ps' hcnt hps' c₁)).symm
    · have hc₂ : embedBase a y₁ c₂.1 = .inl c₂ := by simp [embedBase, c₂.2]
      have ha : embedBase a y₁ a = .inr y₁ := by simp [embedBase]
      rw [replaceWithModule_adj_inr_inl, G.adj_comm, hw_rep.adj_iff,
        wordAlternates_comm (a := Sum.inr y₁) (b := Sum.inl c₂), ← hc₂, ← ha]
      exact (wordAlternates_of_wordRestrict_map (embedBase_injective a y₁)
        (by rw [hc₂, ha]; exact wordRestrict_substAtVertex_inl_inr a y₁ w ps' hcnt hps' c₂)).symm
    · rw [replaceWithModule_adj_inr_inr, hM_rep.adj_iff]
      exact (wordAlternates_of_wordRestrict_map Sum.inr_injective
        (wordRestrict_substAtVertex_inr_inr a w ps' hcnt y₁ y₂)).symm

private lemma substAtVertex_append {V V' : Type*} [DecidableEq V] (a : V)
    (u₁ u₂ : List V) (qs₁ qs₂ : List (List V')) (hcnt₁ : letterCount u₁ a = qs₁.length) :
    substAtVertex a (u₁ ++ u₂) (qs₁ ++ qs₂) =
      substAtVertex a u₁ qs₁ ++ substAtVertex a u₂ qs₂ := by
  refine substAtVertex_ind a (P := fun u₁ qs₁ ↦
    substAtVertex a (u₁ ++ u₂) (qs₁ ++ qs₂) =
      substAtVertex a u₁ qs₁ ++ substAtVertex a u₂ qs₂) (by simp) ?_ ?_ u₁ qs₁ hcnt₁
  · intro u' q qs' _ ih
    simp only [List.cons_append, substAtVertex_cons_self, List.append_assoc, ih]
  · intro x hx u' qs' _ ih
    simp only [List.cons_append, substAtVertex_cons_of_ne hx, ih]

private lemma substAtVertex_flatten_eq_zipWith {V V' : Type*} [DecidableEq V] (a : V)
    (ps : List (List V)) (ps' : List (List V')) (hlen : ps.length = ps'.length)
    (hps : ∀ p ∈ ps, IsPermWord p) :
    substAtVertex a ps.flatten ps' =
      (List.zipWith (fun p p' ↦ substAtVertex a p [p']) ps ps').flatten := by
  induction ps generalizing ps' with
  | nil =>
    have hnil : ps' = [] := List.length_eq_zero_iff.mp hlen.symm
    subst hnil
    simp
  | cons p ps_tl ih =>
    cases ps' with
    | nil => simp at hlen
    | cons p' ps'_tl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hp_cnt : letterCount p a = [p'].length :=
        isUniformWord_iff.mp (isPermWord_iff_isUniformWord_one.mp (hps p List.mem_cons_self)) a
      change substAtVertex a (p ++ ps_tl.flatten) ([p'] ++ ps'_tl) =
        substAtVertex a p [p'] ++
          (List.zipWith (fun p p' ↦ substAtVertex a p [p']) ps_tl ps'_tl).flatten
      rw [substAtVertex_append a p ps_tl.flatten [p'] ps'_tl hp_cnt,
        ih ps'_tl hlen (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))]

private lemma isUniformWord_flatten_of_isPermWord {V : Type*} {ps : List (List V)}
    (hps : ∀ p ∈ ps, IsPermWord p) : IsUniformWord ps.flatten ps.length := by
  induction ps with
  | nil => exact isUniformWord_iff.mpr fun _ ↦ by simp
  | cons p ps_tl ih =>
    have hp := isPermWord_iff_isUniformWord_one.mp (hps p List.mem_cons_self)
    have htl := ih (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))
    exact isUniformWord_iff.mpr fun v ↦ by
      simpa [Nat.add_comm] using isUniformWord_iff.mp (hp.append htl) v

/-- If $G$ is $k$-word-representable and $M$ is permutationally $k'$-representable on a nonempty
vertex type, then $G_a[M]$ is $(\max\{k, k'\})$-word-representable. -/
theorem IsKWordRepresentable.replaceWithModule_of_isKPermRepresentable {V V' : Type*}
    [Nonempty V'] {G : SimpleGraph V} {a : V} {M : SimpleGraph V'} {k k' : ℕ}
    (hG : IsKWordRepresentable G k) (hM : IsKPermRepresentable M k') :
    IsKWordRepresentable (replaceWithModule G a M) (max k k') := by
  classical
  have : Nonempty V := ⟨a⟩
  have hk : 1 ≤ k := hG.one_le
  have hk' : 1 ≤ k' := hM.one_le
  let t := max k k'
  have ht : 1 ≤ t := le_trans hk (le_max_left k k')
  obtain ⟨w, hw_unif, hw_rep⟩ := isKWordRepresentable_iff.mp (hG.mono (le_max_left k k'))
  obtain ⟨ps', hps'_len, hps', hM_rep⟩ :=
    isKPermRepresentable_iff.mp (hM.mono (le_max_right k k') hk')
  exact isKWordRepresentable_iff.mpr
    ⟨substAtVertex a w ps', representsWord_substAtVertex ht hw_unif hw_rep hps'_len hps' hM_rep⟩

/-- If $G$ is permutationally $k$-representable and $M$ is permutationally $k'$-representable on a
nonempty vertex type, then $G_a[M]$ is permutationally $(\max\{k, k'\})$-representable. -/
theorem IsKPermRepresentable.replaceWithModule {V V' : Type*} [Nonempty V']
    {G : SimpleGraph V} {a : V} {M : SimpleGraph V'} {k k' : ℕ}
    (hG : IsKPermRepresentable G k) (hM : IsKPermRepresentable M k') :
    IsKPermRepresentable (replaceWithModule G a M) (max k k') := by
  classical
  have : Nonempty V := ⟨a⟩
  have hk : 1 ≤ k := hG.one_le
  have hk' : 1 ≤ k' := hM.one_le
  have ht : 1 ≤ max k k' := le_trans hk (le_max_left k k')
  obtain ⟨ps, hps_len, hps, hw_rep⟩ :=
    isKPermRepresentable_iff.mp (hG.mono (le_max_left k k') hk)
  obtain ⟨ps', hps'_len, hps', hM_rep⟩ :=
    isKPermRepresentable_iff.mp (hM.mono (le_max_right k k') hk')
  have hw_unif : IsUniformWord ps.flatten (max k k') :=
    hps_len ▸ isUniformWord_flatten_of_isPermWord hps
  let vs := List.zipWith (fun p p' ↦ substAtVertex a p [p']) ps ps'
  have hvs_perm : ∀ v ∈ vs, IsPermWord v := by
    have hzip : ∀ {l₁ : List (List V)} {l₂ : List (List V')} {v : List ({x : V // x ≠ a} ⊕ V')},
        (∀ p ∈ l₁, IsPermWord p) → (∀ p' ∈ l₂, IsPermWord p') →
        v ∈ List.zipWith (fun p p' ↦ substAtVertex a p [p']) l₁ l₂ → IsPermWord v := by
      intro l₁; induction l₁ with
      | nil => simp
      | cons p l₁_tl ih =>
        intro l₂ v hl₁ hl₂ hv; cases l₂ with
        | nil => simp at hv
        | cons p' l₂_tl =>
          rcases List.mem_cons.mp hv with rfl | hv_tl
          · have hp₁ := isPermWord_iff_isUniformWord_one.mp (hl₁ p List.mem_cons_self)
            have hp_cnt : letterCount p a = [p'].length := isUniformWord_iff.mp hp₁ a
            refine isPermWord_iff_isUniformWord_one.mpr (isUniformWord_iff.mpr fun z ↦ ?_)
            rcases z with c | y
            · rw [letterCount_substAtVertex_inl a p [p'] hp_cnt c]
              exact isUniformWord_iff.mp hp₁ c.1
            · rw [letterCount_substAtVertex_inr a p [p'] hp_cnt
                (by simp [hl₂ p' List.mem_cons_self]) y]; rfl
          · exact ih (fun q hq ↦ hl₁ q (List.mem_cons_of_mem _ hq))
              (fun q' hq' ↦ hl₂ q' (List.mem_cons_of_mem _ hq')) hv_tl
    exact fun v hv ↦ hzip hps hps' hv
  have hrep := (representsWord_substAtVertex (a := a) ht hw_unif hw_rep hps'_len hps' hM_rep).2
  rw [substAtVertex_flatten_eq_zipWith a ps ps' (hps_len.trans hps'_len.symm) hps] at hrep
  exact isKPermRepresentable_iff.mpr ⟨vs, by simp [vs, hps_len, hps'_len], hvs_perm, hrep⟩

private def replaceWithModuleEmptyRightIso {V V' : Type*} [IsEmpty V']
    (G : SimpleGraph V) (a : V) (M : SimpleGraph V') :
    replaceWithModule G a M ≃g G.induce {v : V | v ≠ a} where
  toFun | .inl u => u | .inr b => isEmptyElim b
  invFun u := .inl u
  left_inv | .inl _ => rfl | .inr b => isEmptyElim b
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with _ | b
    · cases y with | inl _ => exact Iff.rfl | inr b => exact isEmptyElim b
    · exact isEmptyElim b

/-- If $G$ is a word-representable graph and $M$ is a finite comparability graph, then the
vertex-module replacement $G_a[M]$ is word-representable. -/
theorem IsWordRepresentable.replaceWithModule {V V' : Type*} [Finite V']
    {G : SimpleGraph V} {a : V} {M : SimpleGraph V'}
    (hG : IsWordRepresentable G) (hM : IsComparabilityGraph M) :
    IsWordRepresentable (replaceWithModule G a M) := by
  by_cases hV' : Nonempty V'
  · obtain ⟨k, hk⟩ := isWordRepresentable_iff_exists_isKWordRepresentable.mp hG
    obtain ⟨k', hk'⟩ :=
      isPermRepresentable_iff.mp (isComparabilityGraph_iff_isPermRepresentable.mp hM)
    exact (hk.replaceWithModule_of_isKPermRepresentable hk').isWordRepresentable
  · have : IsEmpty V' := not_nonempty_iff.mp hV'
    exact (Iso.isWordRepresentable_iff (replaceWithModuleEmptyRightIso G a M)).mpr
      (Embedding.isWordRepresentable (Embedding.induce {v : V | v ≠ a}) hG)

/-- For any word-representable graph $G$ and nonempty finite comparability graph $M$, the
representation number of $G_a[M]$ satisfies
$\mathcal{R}(G_a[M]) \le \max\{\mathcal{R}(G), \mathcal{R}^p(M)\}$. -/
theorem representationNumber_replaceWithModule_le {V V' : Type*} [Finite V'] [Nonempty V']
    {G : SimpleGraph V} {a : V} {M : SimpleGraph V'}
    (hG : IsWordRepresentable G) (hM : IsComparabilityGraph M) :
    representationNumber (replaceWithModule G a M) ≤
      max (representationNumber G) (permRepresentationNumber M) := by
  have hpM : IsPermRepresentable M := isComparabilityGraph_iff_isPermRepresentable.mp hM
  exact (hG.isKWordRepresentable_representationNumber.replaceWithModule_of_isKPermRepresentable
    hpM.isKPermRepresentable_permRepresentationNumber).representationNumber_le

private lemma isKPermRepresentable_of_replaceWithModule_of_adj {V V' : Type*}
    {G : SimpleGraph V} {a b : V} (hab : G.Adj b a) {M : SimpleGraph V'} {t : ℕ}
    (h : IsKWordRepresentable (replaceWithModule G a M) t) :
    IsKPermRepresentable M t := by
  have hjoin : IsKWordRepresentable ((⊥ : SimpleGraph Unit).join M) t :=
    Embedding.isKWordRepresentable (Embedding.joinUnitReplaceWithModule hab M) h
  exact (Iso.isKPermRepresentable_iff (joinUnitNeighborInduceIso M)).mp
    (hjoin.isKPermRepresentable_induce_neighborSet (.inl ()))

/-- When the replaced vertex $a$ has at least one neighbor in $G$ and $M$ is a nonempty finite
comparability graph, $\mathcal{R}(G_a[M]) = \max\{\mathcal{R}(G), \mathcal{R}^p(M)\}$. -/
theorem representationNumber_replaceWithModule_of_exists_adj {V V' : Type*}
    [Finite V'] [Nonempty V'] {G : SimpleGraph V} {a : V} {M : SimpleGraph V'}
    (hex : ∃ b : V, G.Adj b a) (hG : IsWordRepresentable G) (hM : IsComparabilityGraph M) :
    representationNumber (replaceWithModule G a M) =
      max (representationNumber G) (permRepresentationNumber M) := by
  refine le_antisymm (representationNumber_replaceWithModule_le hG hM) (max_le ?_ ?_)
  · obtain ⟨b₀⟩ := ‹Nonempty V'›
    exact Embedding.representationNumber_le (Embedding.replaceWithModuleBase G a M b₀)
      (hG.replaceWithModule hM)
  · obtain ⟨b, hab⟩ := hex
    have hrep := (hG.replaceWithModule (a := a) hM).isKWordRepresentable_representationNumber
    exact (isKPermRepresentable_of_replaceWithModule_of_adj hab hrep).permRepresentationNumber_le

/-- When the replaced vertex $a$ has at least one neighbor in $G$ and $V'$ is nonempty and finite,
$G_a[M]$ is word-representable if and only if $G$ is word-representable and $M$ is a comparability
graph. -/
theorem isWordRepresentable_replaceWithModule_iff_of_exists_adj {V V' : Type*}
    [Finite V'] [Nonempty V'] {G : SimpleGraph V} {a : V} {M : SimpleGraph V'}
    (hex : ∃ b : V, G.Adj b a) :
    IsWordRepresentable (replaceWithModule G a M) ↔
      IsWordRepresentable G ∧ IsComparabilityGraph M := by
  refine ⟨fun hGM ↦ ⟨?_, ?_⟩, fun ⟨hG, hM⟩ ↦ hG.replaceWithModule hM⟩
  · obtain ⟨b₀⟩ := ‹Nonempty V'›
    exact Embedding.isWordRepresentable (Embedding.replaceWithModuleBase G a M b₀) hGM
  · obtain ⟨b, hab⟩ := hex
    obtain ⟨t, ht⟩ := isWordRepresentable_iff_exists_isKWordRepresentable.mp hGM
    exact (IsPermRepresentable.isComparabilityGraph
      (isPermRepresentable_iff.mpr ⟨t, isKPermRepresentable_of_replaceWithModule_of_adj hab ht⟩))

private lemma Connected.exists_adj_of_nontrivial {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (a : V) : ∃ b : V, G.Adj b a := by
  obtain ⟨v, hv⟩ := exists_ne a
  obtain ⟨p⟩ := hG.preconnected a v
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ b _ hadj _ => exact ⟨b, hadj.symm⟩

/-- For a connected word-representable graph $G$ on a nontrivial vertex type and a nonempty finite
comparability graph $M$, the representation number of $G_a[M]$ equals
$\max\{\mathcal{R}(G), \mathcal{R}^p(M)\}$. -/
theorem representationNumber_replaceWithModule_eq {V V' : Type*} [Nontrivial V]
    [Finite V'] [Nonempty V'] {G : SimpleGraph V} {a : V} {M : SimpleGraph V'}
    (hG_conn : G.Connected) (hG : IsWordRepresentable G) (hM : IsComparabilityGraph M) :
    representationNumber (replaceWithModule G a M) =
      max (representationNumber G) (permRepresentationNumber M) :=
  representationNumber_replaceWithModule_of_exists_adj
    (Connected.exists_adj_of_nontrivial hG_conn a) hG hM

/-- For a connected word-representable graph $G$ on a nontrivial vertex type and a nonempty finite
comparability graph $M$, if $\mathcal{R}(G) = k$ and $\mathcal{R}^p(M) = k'$, then
$\mathcal{R}(G_a[M]) = \max\{k, k'\}$. -/
theorem representationNumber_replaceWithModule {V V' : Type*} [Nontrivial V]
    [Finite V'] [Nonempty V'] {G : SimpleGraph V} {a : V} {M : SimpleGraph V'}
    (hG_conn : G.Connected) (hG : IsWordRepresentable G) (hM : IsComparabilityGraph M)
    {k k' : ℕ} (hk : representationNumber G = k) (hk' : permRepresentationNumber M = k') :
    representationNumber (replaceWithModule G a M) = max k k' :=
  hk ▸ hk' ▸ representationNumber_replaceWithModule_eq hG_conn hG hM

/-- For a connected graph $G$ on a nontrivial vertex type and a graph $M$ on a nonempty finite
vertex type, $G_a[M]$ is word-representable if and only if $G$ is word-representable and $M$ is a
comparability graph. -/
theorem isWordRepresentable_replaceWithModule_iff {V V' : Type*} [Nontrivial V]
    [Finite V'] [Nonempty V'] {G : SimpleGraph V} {a : V} {M : SimpleGraph V'}
    (hG_conn : G.Connected) :
    IsWordRepresentable (replaceWithModule G a M) ↔
      IsWordRepresentable G ∧ IsComparabilityGraph M :=
  isWordRepresentable_replaceWithModule_iff_of_exists_adj
    (Connected.exists_adj_of_nontrivial hG_conn a)

end WordSubstitution

/-! ### 4. Comparability and permutation-representation number of $G_a[M]$ -/

section ComparabilityReplacement

/-- Replacing any vertex $a$ of a comparability graph $G$ with a comparability graph $M$ produces a
comparability graph $G_a[M]$. -/
theorem IsComparabilityGraph.replaceWithModule {V V' : Type*} {G : SimpleGraph V} {a : V}
    {M : SimpleGraph V'} (hG : IsComparabilityGraph G) (hM : IsComparabilityGraph M) :
    IsComparabilityGraph (replaceWithModule G a M) := by
  obtain ⟨rG, hrG⟩ := isComparabilityGraph_iff.mp hG
  obtain ⟨rM, hrM⟩ := isComparabilityGraph_iff.mp hM
  let r : ({v : V // v ≠ a} ⊕ V') → ({v : V // v ≠ a} ⊕ V') → Prop
    | .inl u, .inl v => rG u.1 v.1 | .inr b₁, .inr b₂ => rM b₁ b₂
    | .inl c, .inr _ => rG c.1 a | .inr _, .inl c => rG a c.1
  refine isComparabilityGraph_iff.mpr ⟨r, isTransitiveOrientation_iff.mpr
    ⟨fun x y ↦ ?_, fun x y h ↦ ?_, fun x y z h₁ h₂ ↦ ?_⟩⟩
  · rcases x with u | b₁ <;> rcases y with v | b₂ <;> simp [r, hrG.adj_iff, hrM.adj_iff]
  · rcases x with u | b₁ <;> rcases y with v | b₂
    · exact hrG.asymm h
    · exact hrG.asymm h
    · exact hrG.asymm h
    · exact hrM.asymm h
  · rcases x with u | b₁ <;> rcases y with v | b₂ <;> rcases z with w | b₃
    · exact hrG.trans h₁ h₂
    · exact hrG.trans h₁ h₂
    · exact hrG.trans h₁ h₂
    · exact h₁
    · exact hrG.trans h₁ h₂
    · exact (hrG.asymm h₁ h₂).elim
    · exact h₂
    · exact hrM.trans h₁ h₂

/-- When $M$ has a nonempty vertex type, $G_a[M]$ is a comparability graph if and only if both $G$
and $M$ are comparability graphs. -/
theorem isComparabilityGraph_replaceWithModule_iff {V V' : Type*} [Nonempty V']
    {G : SimpleGraph V} {a : V} {M : SimpleGraph V'} :
    IsComparabilityGraph (replaceWithModule G a M) ↔
      IsComparabilityGraph G ∧ IsComparabilityGraph M := by
  refine ⟨fun h ↦ ⟨?_, Embedding.isComparabilityGraph (Embedding.replaceWithModuleInr G a M) h⟩,
    fun ⟨hG, hM⟩ ↦ hG.replaceWithModule hM⟩
  obtain ⟨b₀⟩ := ‹Nonempty V'›
  exact Embedding.isComparabilityGraph (Embedding.replaceWithModuleBase G a M b₀) h

/-- Replacing any vertex $a$ of a permutationally representable graph $G$ with a permutationally
representable graph $M$ produces a permutationally representable graph $G_a[M]$. -/
theorem IsPermRepresentable.replaceWithModule {V V' : Type*} {G : SimpleGraph V} {a : V}
    {M : SimpleGraph V'} (hG : IsPermRepresentable G) (hM : IsPermRepresentable M) :
    IsPermRepresentable (replaceWithModule G a M) := by
  by_cases hV' : Nonempty V'
  · obtain ⟨k, hk⟩ := isPermRepresentable_iff.mp hG
    obtain ⟨k', hk'⟩ := isPermRepresentable_iff.mp hM
    exact isPermRepresentable_iff.mpr ⟨max k k', hk.replaceWithModule hk'⟩
  · have : IsEmpty V' := not_nonempty_iff.mp hV'
    exact (Iso.isPermRepresentable_iff (replaceWithModuleEmptyRightIso G a M)).mpr
      (Embedding.isPermRepresentable (Embedding.induce {v : V | v ≠ a}) hG)

/-- When $M$ has a nonempty vertex type, $G_a[M]$ is permutationally representable if and only if
both $G$ and $M$ are permutationally representable. -/
theorem isPermRepresentable_replaceWithModule_iff {V V' : Type*} [Nonempty V']
    {G : SimpleGraph V} {a : V} {M : SimpleGraph V'} :
    IsPermRepresentable (replaceWithModule G a M) ↔
      IsPermRepresentable G ∧ IsPermRepresentable M := by
  refine ⟨fun h ↦ ⟨?_, Embedding.isPermRepresentable (Embedding.replaceWithModuleInr G a M) h⟩,
    fun ⟨hG, hM⟩ ↦ hG.replaceWithModule hM⟩
  obtain ⟨b₀⟩ := ‹Nonempty V'›
  exact Embedding.isPermRepresentable (Embedding.replaceWithModuleBase G a M b₀) h

/-- For finite comparability graphs $G$ and $M$ with $V'$ nonempty, the permutation-representation
number of $G_a[M]$ equals $\max\{\mathcal{R}^p(G), \mathcal{R}^p(M)\}$. -/
theorem permRepresentationNumber_replaceWithModule_eq {V V' : Type*}
    [Finite V] [Finite V'] [Nonempty V'] {G : SimpleGraph V} {a : V} {M : SimpleGraph V'}
    (hG : IsComparabilityGraph G) (hM : IsComparabilityGraph M) :
    permRepresentationNumber (replaceWithModule G a M) =
      max (permRepresentationNumber G) (permRepresentationNumber M) := by
  have hpG : IsPermRepresentable G := isComparabilityGraph_iff_isPermRepresentable.mp hG
  have hpM : IsPermRepresentable M := isComparabilityGraph_iff_isPermRepresentable.mp hM
  have hK : IsKPermRepresentable (replaceWithModule G a M)
      (max (permRepresentationNumber G) (permRepresentationNumber M)) :=
    hpG.isKPermRepresentable_permRepresentationNumber.replaceWithModule
      hpM.isKPermRepresentable_permRepresentationNumber
  have hpGM : IsPermRepresentable (replaceWithModule G a M) :=
    isPermRepresentable_iff.mpr ⟨_, hK⟩
  refine le_antisymm hK.permRepresentationNumber_le (max_le ?_ ?_)
  · obtain ⟨b₀⟩ := ‹Nonempty V'›
    exact Embedding.permRepresentationNumber_le (Embedding.replaceWithModuleBase G a M b₀) hpGM
  · exact Embedding.permRepresentationNumber_le (Embedding.replaceWithModuleInr G a M) hpGM

/-- For finite comparability graphs $G$ and $M$ with $V'$ nonempty, if $\mathcal{R}^p(G) = k$ and
$\mathcal{R}^p(M) = k'$, then $\mathcal{R}^p(G_a[M]) = \max\{k, k'\}$. -/
theorem permRepresentationNumber_replaceWithModule {V V' : Type*}
    [Finite V] [Finite V'] [Nonempty V'] {G : SimpleGraph V} {a : V} {M : SimpleGraph V'}
    (hG : IsComparabilityGraph G) (hM : IsComparabilityGraph M)
    {k k' : ℕ} (hk : permRepresentationNumber G = k) (hk' : permRepresentationNumber M = k') :
    permRepresentationNumber (replaceWithModule G a M) = max k k' :=
  hk ▸ hk' ▸ permRepresentationNumber_replaceWithModule_eq hG hM

end ComparabilityReplacement

/-! ### 5. Wheel-graph benchmarks ($W_5$ and $W_6$) and single-vertex sharpness witnesses -/

section WheelAndSharpnessBenchmarks

private lemma connected_top_fin_two : (⊤ : SimpleGraph (Fin 2)).Connected :=
  ⟨fun a b ↦ if h : a = b then h ▸ Reachable.refl a else Adj.reachable h⟩

private lemma isWordRepresentable_top_fin_two : IsWordRepresentable (⊤ : SimpleGraph (Fin 2)) :=
  (isKWordRepresentable_one_iff_eq_top.mpr rfl).isWordRepresentable

/-- The $5$-spoked wheel graph $W_5 \cong (K_2)_0[C_5]$ is not word-representable, witnessing that
replacing a vertex of a word-representable graph with a word-representable module need not preserve
word-representability. -/
theorem not_isWordRepresentable_wheelGraph_five : ¬ IsWordRepresentable (wheelGraph 5) := by
  rw [← Iso.isWordRepresentable_iff (completeGraphTwoReplaceIsoWheel 5),
    isWordRepresentable_replaceWithModule_iff connected_top_fin_two]
  exact fun ⟨_, hC5⟩ ↦ not_isComparabilityGraph_cycleGraph_five hC5

/-- The $6$-spoked wheel graph $W_6 \cong (K_2)_0[C_6]$ is word-representable. -/
theorem isWordRepresentable_wheelGraph_six : IsWordRepresentable (wheelGraph 6) :=
  (Iso.isWordRepresentable_iff (completeGraphTwoReplaceIsoWheel 6)).mp
    (isWordRepresentable_top_fin_two.replaceWithModule isComparabilityGraph_cycleGraph_six)

/-- The representation number of the $6$-spoked wheel graph $W_6$ equals $3$. -/
theorem representationNumber_wheelGraph_six : representationNumber (wheelGraph 6) = 3 := by
  rw [← Iso.representationNumber_eq (completeGraphTwoReplaceIsoWheel 6),
    representationNumber_replaceWithModule_eq connected_top_fin_two
      isWordRepresentable_top_fin_two isComparabilityGraph_cycleGraph_six,
    representationNumber_top, permRepresentationNumber_cycleGraph_six]
  rfl

/-- The representation number of $W_6 \cong (K_2)_0[C_6]$ is $3$, strictly exceeding
$\max\{\mathcal{R}(K_2), \mathcal{R}(C_6)\} = \max\{1, 2\} = 2$. -/
theorem representationNumber_wheelGraph_six_ne_max_rep :
    representationNumber (wheelGraph 6) ≠
      max (representationNumber (⊤ : SimpleGraph (Fin 2)))
        (representationNumber (cycleGraph 6)) := by
  rw [representationNumber_wheelGraph_six, representationNumber_top,
    representationNumber_cycleGraph_six]
  decide

/-- Single-vertex sharpness witness: on the $1$-vertex connected graph $K_1$, replacing its unique
vertex with $C_5$ yields a word-representable graph isomorphic to $C_5$ even though $C_5$ is not a
comparability graph, showing `[Nontrivial V]` is required in
`Papers.arxiv_2412_17648.isWordRepresentable_replaceWithModule_iff`. -/
theorem isWordRepresentable_replaceWithModule_fin_one_cycleGraph_five :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      IsWordRepresentable (replaceWithModule (⊤ : SimpleGraph (Fin 1)) 0 (cycleGraph 5)) ∧
      ¬ IsComparabilityGraph (cycleGraph 5) :=
  ⟨⟨fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a⟩,
    (Iso.isWordRepresentable_iff (replaceWithModuleUniqueLeftIso (⊤ : SimpleGraph (Fin 1)) 0
      (cycleGraph 5))).mpr isWordRepresentable_cycleGraph_five,
    not_isComparabilityGraph_cycleGraph_five⟩

/-- Single-vertex sharpness witness: on the $1$-vertex connected graph $K_1$, replacing its unique
vertex with the comparability graph $C_6$ yields a graph with representation number
$2 \neq \max\{\mathcal{R}(K_1), \mathcal{R}^p(C_6)\} = 3$, showing `[Nontrivial V]` is required in
`Papers.arxiv_2412_17648.representationNumber_replaceWithModule`. -/
theorem representationNumber_replaceWithModule_fin_one_cycleGraph_six_ne :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      IsWordRepresentable (⊤ : SimpleGraph (Fin 1)) ∧
      IsComparabilityGraph (cycleGraph 6) ∧
      representationNumber (replaceWithModule (⊤ : SimpleGraph (Fin 1)) 0 (cycleGraph 6)) ≠
        max (representationNumber (⊤ : SimpleGraph (Fin 1)))
          (permRepresentationNumber (cycleGraph 6)) := by
  refine ⟨⟨fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a⟩,
    (isKWordRepresentable_one_iff_eq_top.mpr rfl).isWordRepresentable,
    isComparabilityGraph_cycleGraph_six, ?_⟩
  rw [Iso.representationNumber_eq (replaceWithModuleUniqueLeftIso (⊤ : SimpleGraph (Fin 1)) 0
      (cycleGraph 6)),
    representationNumber_cycleGraph_six, representationNumber_top,
    permRepresentationNumber_cycleGraph_six]
  decide

end WheelAndSharpnessBenchmarks

end Papers.arxiv_2412_17648
