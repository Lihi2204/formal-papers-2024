module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.ElementarySubhypergraphs

/-!
# Worked Examples from Section 6 (Examples 6.1, 6.2, and 6.3)

Formalizes the finite worked examples of Section 6 in R. Vishnupriya and R. Rajkumar,
"New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`), using 0-based `Fin n`
indices (`0 ↦ 1, ..., n - 1 ↦ n`):

1. **Example 6.1 (`Part1.tex:454--468`, Fig. `F1.pdf`)**: `ex61Hypergraph` on `Fin 6`
   (`eIndex = 9`), its literal elementary `9`-subhypergraph `(H₁, {C₁}, ℰ₁)` and sharp
   edge-minimal counterpart `ex61Sub_i` dropping the unused edge `{2, 3}` (`{3, 4}`), and the
   `{0, 1, 2}`-induced elementary `3`-subhypergraph `ex61Sub_ii` (`ex61_part_i_literal`,
   `ex61_part_i_sharp`, `ex61_part_ii`).
2. **Example 6.2 (`Part1.tex:469--482`, Fig. `FIG4.pdf`)**: `ex62Hypergraph` on `Fin 8`, Triplet 1
   `ex62Sub_1` (`14`-subhypergraph using all 7 edges, sharp and literal) and Triplet 2
   `ex62Sub_2_literal` / sharp `ex62Sub_2_sharp` (dropping unused edge `{0, 1, 5}` = `{1, 2, 6}`).
3. **Example 6.3 (`Part1.tex:542--558`, Fig. `Determinant1.pdf`)**: `ex63Hypergraph` on `Fin 7`
   (`eIndex = 10`), complete classification `ex63_elementarySubhypergraphs_ten` showing
   `elementarySubhypergraphs ex63Hypergraph 10 = {ex63Sub1, ex63Sub2, ex63Sub3}`, and the
   resulting determinant evaluation `ex63_det_unifiedMatrix` (`2 + (-1) + (-1) = 0`).

All results are proved under standard Lean axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 6:
  - Example 6.1 (`lines 454--468`, Fig. `F1.pdf`)
  - Example 6.2 (`lines 469--482`, Fig. `FIG4.pdf`)
  - Example 6.3 (`lines 542--558`, Fig. `Determinant1.pdf`)

## Formalization Notes and notes

- **Example 6.1(i), Example 6.2 Triplet 2 (`Part1.tex:459, 476`)**: because Definition 6.1(i) lacks
  edge-minimality, the paper writes `H₁` and `H₂` as the subhypergraph component even when edges
  `{3, 4}` (Ex. 6.1(i)) and `{1, 2, 6}` (Ex. 6.2 Triplet 2) do not participate; both literal and
  sharp edge-minimal versions are proved below.
- **Example 6.2 Triplet 2 (`Part1.tex:476`)**: misprints `e₄ = {3, 4, 5}` for `e₄ = {4, 5, 6}`
  (`{3, 4, 5}` in 0-based `Fin 8`), matching Fig. `FIG4.pdf` and `{{6}, {4, 5}} ∈ ℰ₂`.
- **Example 6.3(i) (`Part1.tex:551`)**: writes `\mathcal{C}(H₁) = {{1}, {2}, {3}, {4}}` (a set
  of singletons) rather than the exact 4-cycle `{1}, {2}, {3}, {4}, {1}`.
-/

public section

open scoped Finset BigOperators Matrix

namespace Papers.arxiv_2411_07214

section ExamplesSection6

private lemma subset_pair_cases {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (hab : a ≠ b) (hSne : S.Nonempty) (hSsub : S ⊂ ({a, b} : Finset α)) :
    S = {a} ∨ S = {b} := by
  have hc : #S < 2 := (Finset.card_lt_card hSsub).trans_eq (Finset.card_pair hab)
  have hpos : 0 < #S := Finset.card_pos.mpr hSne
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show #S = 1 by omega)
  rcases Finset.mem_insert.mp (hSsub.subset (Finset.mem_singleton_self x)) with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (congrArg (fun y : α ↦ ({y} : Finset α)) (Finset.mem_singleton.mp hx))

private lemma subset_triple_cases {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hSne : S.Nonempty) (hSsub : S ⊂ ({a, b, c} : Finset α)) :
    S = {a} ∨ S = {b} ∨ S = {c} ∨ S = {a, b} ∨ S = {a, c} ∨ S = {b, c} := by
  have hmem : ∀ x ∈ S, x = a ∨ x = b ∨ x = c := fun x hx ↦ by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hSsub.subset hx
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
  · exfalso
    refine hSsub.not_subset fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · right; right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto,
      by rintro (rfl | rfl) <;> assumption⟩
  · right; right; right; right; left; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto,
      by rintro (rfl | rfl) <;> assumption⟩
  · left; ext x; simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto, fun hx ↦ hx ▸ ha⟩
  · right; right; right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto,
      by rintro (rfl | rfl) <;> assumption⟩
  · right; left; ext x; simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto, fun hx ↦ hx ▸ hb⟩
  · right; right; left; ext x; simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> tauto, fun hx ↦ hx ▸ hc⟩
  · exfalso; obtain ⟨x, hx⟩ := hSne; rcases hmem x hx with rfl | rfl | rfl <;> contradiction

private lemma ssubset_of_disjoint_union {α : Type*} [DecidableEq α] {A B E : Finset α}
    (hB : B.Nonempty) (hd : Disjoint A B) (hu : A ∪ B = E) : A ⊂ E :=
  Finset.ssubset_iff_subset_ne.mpr ⟨hu ▸ Finset.subset_union_left, fun heq ↦
    let ⟨x, hx⟩ := hB
    Finset.disjoint_left.mp hd (by rw [heq, ← hu]; exact Finset.subset_union_right hx) hx⟩

private lemma ex_isExactCycleSet_three {V E : Type*} [DecidableEq V] {H : MultiHypergraph V E}
    {A₀ A₁ A₂ : Finset V} {e₀ e₁ e₂ : E}
    (hA₀ : A₀.Nonempty) (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (h01 : A₀ ≠ A₁) (h12 : A₁ ≠ A₂) (h20 : A₂ ≠ A₀)
    (hd01 : Disjoint A₀ A₁) (hd12 : Disjoint A₁ A₂) (hd20 : Disjoint A₂ A₀)
    (he0 : e₀ ∈ H.edges) (he1 : e₁ ∈ H.edges) (he2 : e₂ ∈ H.edges)
    (hu0 : A₀ ∪ A₁ = H.inc e₀) (hu1 : A₁ ∪ A₂ = H.inc e₁) (hu2 : A₂ ∪ A₀ = H.inc e₂) :
    IsExactCycleSet H {s(A₀, A₁), s(A₁, A₂), s(A₂, A₀)} := by
  classical
  let s0 : unifiedIndex H := ⟨A₀, mem_unifiedIndex_iff.mpr
    (Or.inr ⟨e₀, he0, hA₀, ssubset_of_disjoint_union hA₁ hd01 hu0⟩)⟩
  let s1 : unifiedIndex H := ⟨A₁, mem_unifiedIndex_iff.mpr
    (Or.inr ⟨e₁, he1, hA₁, ssubset_of_disjoint_union hA₂ hd12 hu1⟩)⟩
  let s2 : unifiedIndex H := ⟨A₂, mem_unifiedIndex_iff.mpr
    (Or.inr ⟨e₂, he2, hA₂, ssubset_of_disjoint_union hA₀ hd20 hu2⟩)⟩
  let w : ExactWalk H s0 s0 :=
    ExactWalk.consOfUnion (S₁ := s1) e₀ he0 hd01 hu0
      (ExactWalk.consOfUnion (S₁ := s2) e₁ he1 hd12 hu1
        (ExactWalk.consOfUnion (S₁ := s0) e₂ he2 hd20 hu2 .nil))
  have hnd : w.parts.tail.Nodup := List.Nodup.of_map Subtype.val (by
    change ([A₁, A₂, A₀] : List (Finset V)).Nodup
    simp [h12, h20, h01.symm])
  let γ : ExactCycle H := ⟨w.partPairs.toFinset, s0, w,
    ExactWalk.isExactCycle_iff_three_le_length_and_nodup_tail.mpr ⟨by simp [w], hnd⟩,
    fun _ ↦ List.mem_toFinset⟩
  refine (isExactCycleSet_def H _).mpr ⟨γ, ?_⟩
  rw [Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance]
  have hwpp : w.partPairs = [s(s0, s1), s(s1, s2), s(s2, s0)] := rfl
  ext p
  rw [ExactCycle.partPairSet_def]
  simp only [γ, hwpp, List.toFinset_cons, List.toFinset_nil, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨s(s0, s1), Or.inl rfl, rfl⟩
    · exact ⟨s(s1, s2), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨s(s2, s0), Or.inr (Or.inr rfl), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rcases hq with rfl | rfl | rfl <;> simp [s0, s1, s2]

private lemma ex_isExactCycleSet_four {V E : Type*} [DecidableEq V] {H : MultiHypergraph V E}
    {A₀ A₁ A₂ A₃ : Finset V} {e₀ e₁ e₂ e₃ : E}
    (hA₀ : A₀.Nonempty) (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hA₃ : A₃.Nonempty)
    (h01 : A₀ ≠ A₁) (h02 : A₀ ≠ A₂) (h03 : A₀ ≠ A₃)
    (h12 : A₁ ≠ A₂) (h13 : A₁ ≠ A₃) (h23 : A₂ ≠ A₃)
    (hd01 : Disjoint A₀ A₁) (hd12 : Disjoint A₁ A₂)
    (hd23 : Disjoint A₂ A₃) (hd30 : Disjoint A₃ A₀)
    (he0 : e₀ ∈ H.edges) (he1 : e₁ ∈ H.edges) (he2 : e₂ ∈ H.edges) (he3 : e₃ ∈ H.edges)
    (hu0 : A₀ ∪ A₁ = H.inc e₀) (hu1 : A₁ ∪ A₂ = H.inc e₁)
    (hu2 : A₂ ∪ A₃ = H.inc e₂) (hu3 : A₃ ∪ A₀ = H.inc e₃) :
    IsExactCycleSet H {s(A₀, A₁), s(A₁, A₂), s(A₂, A₃), s(A₃, A₀)} := by
  classical
  let s0 : unifiedIndex H := ⟨A₀, mem_unifiedIndex_iff.mpr
    (Or.inr ⟨e₀, he0, hA₀, ssubset_of_disjoint_union hA₁ hd01 hu0⟩)⟩
  let s1 : unifiedIndex H := ⟨A₁, mem_unifiedIndex_iff.mpr
    (Or.inr ⟨e₁, he1, hA₁, ssubset_of_disjoint_union hA₂ hd12 hu1⟩)⟩
  let s2 : unifiedIndex H := ⟨A₂, mem_unifiedIndex_iff.mpr
    (Or.inr ⟨e₂, he2, hA₂, ssubset_of_disjoint_union hA₃ hd23 hu2⟩)⟩
  let s3 : unifiedIndex H := ⟨A₃, mem_unifiedIndex_iff.mpr
    (Or.inr ⟨e₃, he3, hA₃, ssubset_of_disjoint_union hA₀ hd30 hu3⟩)⟩
  let w : ExactWalk H s0 s0 :=
    ExactWalk.consOfUnion (S₁ := s1) e₀ he0 hd01 hu0
      (ExactWalk.consOfUnion (S₁ := s2) e₁ he1 hd12 hu1
        (ExactWalk.consOfUnion (S₁ := s3) e₂ he2 hd23 hu2
          (ExactWalk.consOfUnion (S₁ := s0) e₃ he3 hd30 hu3 .nil)))
  have hnd : w.parts.tail.Nodup := List.Nodup.of_map Subtype.val (by
    change ([A₁, A₂, A₃, A₀] : List (Finset V)).Nodup
    simp [h12, h13, h01.symm, h23, h02.symm, h03.symm])
  let γ : ExactCycle H := ⟨w.partPairs.toFinset, s0, w,
    ExactWalk.isExactCycle_iff_three_le_length_and_nodup_tail.mpr ⟨by simp [w], hnd⟩,
    fun _ ↦ List.mem_toFinset⟩
  refine (isExactCycleSet_def H _).mpr ⟨γ, ?_⟩
  rw [Subsingleton.elim (Classical.decEq (Sym2 (Finset V))) inferInstance]
  have hwpp : w.partPairs = [s(s0, s1), s(s1, s2), s(s2, s3), s(s3, s0)] := rfl
  ext p
  rw [ExactCycle.partPairSet_def]
  simp only [γ, hwpp, List.toFinset_cons, List.toFinset_nil, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨s(s0, s1), Or.inl rfl, rfl⟩
    · exact ⟨s(s1, s2), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨s(s2, s3), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨s(s3, s0), Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rcases hq with rfl | rfl | rfl | rfl <;> simp [s0, s1, s2, s3]

/-! ### 1. Example 6.1 (`Part1.tex:454--468`, Fig. `F1.pdf`) -/

/-- Hyperedges of Example 6.1 (`H₁`, `Part1.tex:454--468`, Fig. `F1.pdf`) on `Fin 6`
(`0 ↦ 1, ..., 5 ↦ 6`): `{1,2}`, `{2,3}`, `{1,3}`, `{3,4}`, `{4,5,6}`. -/
@[expose] def ex61Edges : Fin 5 → Finset (Fin 6)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}
  | 3 => {2, 3}
  | 4 => {3, 4, 5}

/-- The 6-vertex, 5-edge simple hypergraph `H₁` of Example 6.1 (`Part1.tex:454--468`). -/
@[expose] def ex61Hypergraph : MultiHypergraph (Fin 6) (Fin 5) where
  verts := Finset.univ
  edges := Finset.univ
  inc := ex61Edges
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

theorem ex61_isSimple : IsSimple ex61Hypergraph := by
  refine ⟨fun e _ ↦ by fin_cases e <;> decide, fun e₁ _ e₂ _ heq ↦ ?_⟩
  fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | (exfalso; revert heq; decide)

/-- Enumeration of `I(H₁)` (`9` elements). -/
@[expose] def ex61Parts : Fin 9 → Finset (Fin 6)
  | 0 => {0} | 1 => {1} | 2 => {2} | 3 => {3} | 4 => {4} | 5 => {5}
  | 6 => {3, 4} | 7 => {3, 5} | 8 => {4, 5}

private lemma ex61Parts_injective : Function.Injective ex61Parts := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

private lemma mem_unifiedIndex_ex61_iff {S : Finset (Fin 6)} :
    S ∈ unifiedIndex ex61Hypergraph ↔ ∃ i : Fin 9, S = ex61Parts i := by
  rw [mem_unifiedIndex_iff]
  constructor
  · rintro (⟨v, _, rfl⟩ | ⟨e, _, hSne, hSsub⟩)
    · fin_cases v <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩;
        exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]
    · fin_cases e <;> dsimp [ex61Hypergraph, ex61Edges] at hSsub
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨8, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl ⟨0, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨1, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨2, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨3, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨4, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨5, Finset.mem_univ _, rfl⟩
    · exact Or.inr ⟨4, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨4, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨4, Finset.mem_univ _, by decide, by decide⟩

theorem ex61_eIndex : eIndex ex61Hypergraph = 9 := by
  classical
  rw [eIndex_def, show unifiedIndex ex61Hypergraph = Finset.univ.image ex61Parts by
    ext S; rw [mem_unifiedIndex_ex61_iff, Finset.mem_image]; simp [eq_comm],
    Finset.card_image_of_injective _ ex61Parts_injective, Finset.card_fin]

/-- Exact 3-cycle `C₁` (`{1}, {2}, {3}, {1}`) in Example 6.1 (`{0}, {1}, {2}, {0}`). -/
@[expose] def ex61C1 : Finset (Sym2 (Finset (Fin 6))) :=
  {s({0}, {1}), s({1}, {2}), s({2}, {0})}

/-- All 2-partitions `ℰ₁ = τ({3, 4, 5})` of `{4, 5, 6}` in Example 6.1(i). -/
@[expose] def ex61E1 : Finset (Finset (Finset (Fin 6))) :=
  {({({(3 : Fin 6)} : Finset (Fin 6)), {4, 5}} : Finset (Finset (Fin 6))),
    {{4}, {3, 5}}, {{5}, {3, 4}}}

lemma ex61E1_eq_twoPartitions : ex61E1 = twoPartitions ({3, 4, 5} : Finset (Fin 6)) := by
  ext T
  rw [mem_twoPartitions_iff, Subsingleton.elim (Classical.decEq (Fin 6)) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset (Fin 6))) inferInstance]
  constructor
  · intro hT
    simp only [ex61E1, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact ⟨{3}, {4, 5}, Finset.singleton_nonempty _, by decide, by decide, by decide, rfl⟩
    · exact ⟨{4}, {3, 5}, Finset.singleton_nonempty _, by decide, by decide, by decide, rfl⟩
    · exact ⟨{5}, {3, 4}, Finset.singleton_nonempty _, by decide, by decide, by decide, rfl⟩
  · rintro ⟨A, B, hAne, hBne, hd, hu, rfl⟩
    have hAsub : A ⊂ ({3, 4, 5} : Finset (Fin 6)) := ssubset_of_disjoint_union hBne hd hu
    have hBeq : B = ({3, 4, 5} : Finset (Fin 6)) \ A := by
      rw [← hu, Finset.union_sdiff_cancel_left hd]
    subst hBeq
    rcases subset_triple_cases hAne hAsub with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Sharp edge-minimal elementary `9`-subhypergraph for Example 6.1(i) (omits unused edge `{2, 3}`).
-/
noncomputable def ex61Sub_i : ElementarySubhypergraph (Fin 6) (Fin 5) :=
  ⟨edgeRestrict ex61Hypergraph {0, 1, 2, 4}, {ex61C1}, ex61E1⟩

/-- **Example 6.1(i), literal (`Part1.tex:456--459`)**: `(ex61Hypergraph, {ex61C1}, ex61E1)`
satisfies the literal Definition 6.1 conditions for `q = 9`. -/
theorem ex61_part_i_literal :
    IsElementarySubhypergraphLiteral ex61Hypergraph 9 ⟨ex61Hypergraph, {ex61C1}, ex61E1⟩ := by
  rw [isElementarySubhypergraphLiteral_iff]
  refine ⟨IsSubhypergraph.refl _, fun C hC ↦ ?_,
    fun C₁ h₁ C₂ h₂ hne ↦ (hne ((Finset.mem_singleton.mp h₁).trans
      (Finset.mem_singleton.mp h₂).symm)).elim,
    fun T hT ↦ ⟨4, Finset.mem_univ _, ex61E1_eq_twoPartitions ▸ hT⟩,
    by decide, fun T hT ↦ ?_, fun T₁ h₁ T₂ h₂ hne ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hC]
    exact ex_isExactCycleSet_three (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Finset.mem_univ 0) (Finset.mem_univ 1) (Finset.mem_univ 2)
      (by decide) (by decide) (by decide)
  · simp only [ex61E1, Finset.mem_insert, Finset.mem_singleton] at hT
    rw [Finset.disjoint_left]; intro S hSc hST
    rw [ElementarySubhypergraph.mem_cycleCoverUnion_iff] at hSc
    rcases hSc with ⟨C, hC, p, hp, hSp⟩
    rw [Finset.mem_singleton.mp hC] at hp
    simp only [ex61C1, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hSp with rfl | rfl <;>
      rcases hT with rfl | rfl | rfl <;> exact absurd hST (by decide)
  · simp only [ex61E1, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide

/-- **Example 6.1(i), sharp (`Part1.tex:456--459`)**: omitting the inactive edge `3 = {2, 3}` gives
the genuine sharp elementary `9`-subhypergraph `ex61Sub_i` of `ex61Hypergraph`. -/
theorem ex61_part_i_sharp : IsElementarySubhypergraph ex61Hypergraph 9 ex61Sub_i := by
  rw [isElementarySubhypergraph_iff, isElementarySubhypergraphLiteral_iff]
  have hmem : ∀ e ∈ ({0, 1, 2, 4} : Finset (Fin 5)), e ∈ ex61Sub_i.sub.edges := fun e he ↦
    mem_edgeRestrict_edges_iff.mpr ⟨he, Finset.mem_univ e⟩
  have hinc : ∀ e ∈ ({0, 1, 2, 4} : Finset (Fin 5)), ex61Sub_i.sub.inc e = ex61Edges e :=
    fun e he ↦ edgeRestrict_inc_of_mem (hmem e he)
  refine ⟨⟨by dsimp only [ex61Sub_i]; exact isSubhypergraph_edgeRestrict _ _, fun C hC ↦ ?_,
      fun C₁ h₁ C₂ h₂ hne ↦ (hne ((Finset.mem_singleton.mp h₁).trans
        (Finset.mem_singleton.mp h₂).symm)).elim,
      fun T hT ↦ ⟨4, hmem 4 (by decide), by
        rw [hinc 4 (by decide), show ex61Edges 4 = {3, 4, 5} from rfl,
          ← ex61E1_eq_twoPartitions]
        exact hT⟩,
      by dsimp only [ex61Sub_i]; decide, fun T hT ↦ ?_, fun T₁ h₁ T₂ h₂ hne ↦ ?_⟩,
    fun e he ↦ ?_,
    by dsimp only [ex61Sub_i]
       rw [edgeRestrict_verts_eq_biUnion_inc,
         Subsingleton.elim (Classical.decEq (Fin 6)) inferInstance]⟩
  · rw [Finset.mem_singleton.mp hC]
    exact ex_isExactCycleSet_three (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hmem 0 (by decide)) (hmem 1 (by decide)) (hmem 2 (by decide))
      (by rw [hinc 0 (by decide)]; decide)
      (by rw [hinc 1 (by decide)]; decide)
      (by rw [hinc 2 (by decide)]; decide)
  · rw [Finset.disjoint_left]; intro S hSc hST
    rw [ElementarySubhypergraph.mem_cycleCoverUnion_iff] at hSc
    rcases hSc with ⟨C, hC, p, hp, hSp⟩
    rw [Finset.mem_singleton.mp hC] at hp
    simp only [ex61C1, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [ex61Sub_i, ex61E1, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hp with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hSp with rfl | rfl <;>
      rcases hT with rfl | rfl | rfl <;> exact absurd hST (by decide)
  · simp only [ex61Sub_i, ex61E1, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · have he' := (mem_edgeRestrict_edges_iff.mp he).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨ex61C1, Finset.mem_singleton_self _, s({0}, {1}), by decide,
        by rw [hinc 0 (by decide)]; decide⟩
    · exact Or.inl ⟨ex61C1, Finset.mem_singleton_self _, s({1}, {2}), by decide,
        by rw [hinc 1 (by decide)]; decide⟩
    · exact Or.inl ⟨ex61C1, Finset.mem_singleton_self _, s({2}, {0}), by decide,
        by rw [hinc 2 (by decide)]; decide⟩
    · exact Or.inr ⟨({({3} : Finset (Fin 6)), {4, 5}} : Finset (Finset (Fin 6))),
        by decide, by
          rw [hinc 4 (by decide), show ex61Edges 4 = {3, 4, 5} from rfl,
            ← ex61E1_eq_twoPartitions]
          decide⟩

/-- Induced elementary `3`-subhypergraph `(H₁[{0, 1, 2}], {C₁}, ∅)` of Example 6.1(ii). -/
noncomputable def ex61Sub_ii : ElementarySubhypergraph (Fin 6) (Fin 5) :=
  ⟨ex61Hypergraph.induce {0, 1, 2}, {ex61C1}, ∅⟩

/-- **Example 6.1(ii) (`Part1.tex:461`)**: `ex61Sub_ii` is both a literal and sharp elementary
`3`-subhypergraph of `ex61Hypergraph`. -/
theorem ex61_part_ii :
    IsElementarySubhypergraph ex61Hypergraph 3 ex61Sub_ii ∧
      IsElementarySubhypergraphLiteral ex61Hypergraph 3 ex61Sub_ii := by
  have hedges : ex61Sub_ii.sub.edges = {0, 1, 2} := by
    ext e; change e ∈ (ex61Hypergraph.induce {0, 1, 2}).edges ↔ _
    rw [MultiHypergraph.mem_induce_edges_iff]
    fin_cases e <;> decide
  have hmem : ∀ e ∈ ({0, 1, 2} : Finset (Fin 5)), e ∈ ex61Sub_ii.sub.edges := fun e he ↦
    hedges ▸ he
  have hinc : ∀ e ∈ ({0, 1, 2} : Finset (Fin 5)), ex61Sub_ii.sub.inc e = ex61Edges e :=
    fun e he ↦ MultiHypergraph.induce_inc_of_mem (hmem e he)
  have hsharp : IsElementarySubhypergraph ex61Hypergraph 3 ex61Sub_ii := by
    rw [isElementarySubhypergraph_iff, isElementarySubhypergraphLiteral_iff]
    refine ⟨⟨by
          dsimp only [ex61Sub_ii]
          exact isSubhypergraph_iff_multiHypergraph.mpr
            (MultiHypergraph.isSubhypergraph_induce _ _),
        fun C hC ↦ ?_,
        fun C₁ h₁ C₂ h₂ hne ↦ (hne ((Finset.mem_singleton.mp h₁).trans
          (Finset.mem_singleton.mp h₂).symm)).elim,
        fun _ hT ↦ absurd hT (Finset.notMem_empty _),
        by dsimp only [ex61Sub_ii]; decide, fun _ hT ↦ absurd hT (Finset.notMem_empty _),
        fun _ hT ↦ absurd hT (Finset.notMem_empty _)⟩, fun e he ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hC]
      exact ex_isExactCycleSet_three (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (hmem 0 (by decide)) (hmem 1 (by decide)) (hmem 2 (by decide))
        (by rw [hinc 0 (by decide)]; decide)
        (by rw [hinc 1 (by decide)]; decide)
        (by rw [hinc 2 (by decide)]; decide)
    · rw [hedges] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inl ⟨ex61C1, Finset.mem_singleton_self _, s({0}, {1}), by decide,
          by rw [hinc 0 (by decide)]; decide⟩
      · exact Or.inl ⟨ex61C1, Finset.mem_singleton_self _, s({1}, {2}), by decide,
          by rw [hinc 1 (by decide)]; decide⟩
      · exact Or.inl ⟨ex61C1, Finset.mem_singleton_self _, s({2}, {0}), by decide,
          by rw [hinc 2 (by decide)]; decide⟩
    · ext v
      change v ∈ (ex61Hypergraph.induce {0, 1, 2}).verts ↔ _
      rw [MultiHypergraph.mem_induce_verts_iff, Finset.mem_biUnion, hedges]
      constructor
      · rintro ⟨_, hv⟩
        fin_cases v <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        · exact ⟨0, by decide, by rw [hinc 0 (by decide)]; decide⟩
        · exact ⟨0, by decide, by rw [hinc 0 (by decide)]; decide⟩
        · exact ⟨1, by decide, by rw [hinc 1 (by decide)]; decide⟩
        · exfalso; revert hv; decide
        · exfalso; revert hv; decide
        · exfalso; revert hv; decide
      · rintro ⟨e, he, hve⟩
        rw [hinc e he] at hve
        exact ⟨Finset.mem_univ _, by fin_cases e <;> revert v he hve <;> decide⟩
  exact ⟨hsharp, hsharp.toLiteral⟩

/-! ### 2. Example 6.2 (`Part1.tex:469--482`, Fig. `FIG4.pdf`) -/

/-- Hyperedges of Example 6.2 (`H₂`, `Part1.tex:469--482`, Fig. `FIG4.pdf`) on `Fin 8`
(`0 ↦ 1, ..., 7 ↦ 8`): `e₀={1,2,3}`, `e₁={3,4,5}`, `e₂={2,3,7}`, `e₃={4,5,6}`, `e₄={7,8}`,
`e₅={1,8}`, `e₆={1,2,6}`. -/
@[expose] def ex62Edges : Fin 7 → Finset (Fin 8)
  | 0 => {0, 1, 2}
  | 1 => {2, 3, 4}
  | 2 => {1, 2, 6}
  | 3 => {3, 4, 5}
  | 4 => {6, 7}
  | 5 => {0, 7}
  | 6 => {0, 1, 5}

/-- The 8-vertex, 7-edge simple hypergraph `H₂` of Example 6.2 (`Part1.tex:469--482`). -/
@[expose] def ex62Hypergraph : MultiHypergraph (Fin 8) (Fin 7) where
  verts := Finset.univ
  edges := Finset.univ
  inc := ex62Edges
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

theorem ex62_isSimple : IsSimple ex62Hypergraph := by
  refine ⟨fun e _ ↦ by fin_cases e <;> decide, fun e₁ _ e₂ _ heq ↦ ?_⟩
  fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | (exfalso; revert heq; decide)

/-- First exact 4-cycle `C₁` (`{1}, {2, 3}, {7}, {8}, {1}`). -/
@[expose] def ex62C1 : Finset (Sym2 (Finset (Fin 8))) :=
  {s({0}, {1, 2}), s({1, 2}, {6}), s({6}, {7}), s({7}, {0})}

/-- Second exact 4-cycle `C₂` (`{3}, {4, 5}, {6}, {1, 2}, {3}`). -/
@[expose] def ex62C2 : Finset (Sym2 (Finset (Fin 8))) :=
  {s({2}, {3, 4}), s({3, 4}, {5}), s({5}, {0, 1}), s({0, 1}, {2})}

/-- Triplet-1 2-partition set `ℰ₁`. -/
@[expose] def ex62E1 : Finset (Finset (Finset (Fin 8))) :=
  {({({(1 : Fin 8)} : Finset (Fin 8)), {0, 2}} : Finset (Finset (Fin 8))),
    {{3}, {2, 4}}, {{4}, {2, 3}}}

/-- Triplet-2 2-partition set `ℰ₂` (includes `{{6}, {4, 5}} = {{5}, {3, 4}}` from edge `{4,5,6}`).
-/
@[expose] def ex62E2 : Finset (Finset (Finset (Fin 8))) :=
  {({({(1 : Fin 8)} : Finset (Fin 8)), {2, 6}} : Finset (Finset (Fin 8))),
    {{2}, {0, 1}}, {{3}, {2, 4}}, {{4}, {2, 3}}, {{5}, {3, 4}}}

/-- First elementary `14`-subhypergraph of `H₂` (Example 6.2 Triplet 1). -/
@[expose] def ex62Sub_1 : ElementarySubhypergraph (Fin 8) (Fin 7) :=
  ⟨ex62Hypergraph, {ex62C1, ex62C2}, ex62E1⟩

/-- Sharp edge-minimal counterpart of Example 6.2 Triplet 2 (omits unused edge `6 = {0, 1, 5}`). -/
noncomputable def ex62Sub_2_sharp : ElementarySubhypergraph (Fin 8) (Fin 7) :=
  ⟨edgeRestrict ex62Hypergraph {0, 1, 2, 3, 4, 5}, {ex62C1}, ex62E2⟩

/-- **Example 6.2, Triplet 1 (`Part1.tex:471--473`)**: `ex62Sub_1` is both a sharp and literal
elementary `14`-subhypergraph of `ex62Hypergraph`. -/
theorem ex62_triplet1 :
    IsElementarySubhypergraph ex62Hypergraph 14 ex62Sub_1 ∧
      IsElementarySubhypergraphLiteral ex62Hypergraph 14 ex62Sub_1 := by
  have hC1 : IsExactCycleSet ex62Hypergraph ex62C1 :=
    ex_isExactCycleSet_four (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (Finset.mem_univ 0) (Finset.mem_univ 2) (Finset.mem_univ 4) (Finset.mem_univ 5)
      (by decide) (by decide) (by decide) (by decide)
  have hC2 : IsExactCycleSet ex62Hypergraph ex62C2 :=
    ex_isExactCycleSet_four (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (Finset.mem_univ 1) (Finset.mem_univ 3) (Finset.mem_univ 6) (Finset.mem_univ 0)
      (by decide) (by decide) (by decide) (by decide)
  have hsharp : IsElementarySubhypergraph ex62Hypergraph 14 ex62Sub_1 := by
    rw [isElementarySubhypergraph_iff, isElementarySubhypergraphLiteral_iff]
    refine ⟨⟨IsSubhypergraph.refl _, fun C hC ↦ ?_, fun C₁ h₁ C₂ h₂ hne ↦ ?_,
        fun T hT ↦ ?_, by decide, fun T hT ↦ ?_, fun T₁ h₁ T₂ h₂ hne ↦ ?_⟩,
      fun e _ ↦ ?_, ?_⟩
    · simp only [ex62Sub_1, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption
    · simp only [ex62Sub_1, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    · simp only [ex62Sub_1, ex62E1, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl
      · exact ⟨0, Finset.mem_univ _, mem_twoPartitions_iff_disjoint_union.mpr
          ⟨by decide, by decide, by decide, by decide⟩⟩
      · exact ⟨1, Finset.mem_univ _, mem_twoPartitions_iff_disjoint_union.mpr
          ⟨by decide, by decide, by decide, by decide⟩⟩
      · exact ⟨1, Finset.mem_univ _, mem_twoPartitions_iff_disjoint_union.mpr
          ⟨by decide, by decide, by decide, by decide⟩⟩
    · rw [Finset.disjoint_left]; intro S hSc hST
      rw [ElementarySubhypergraph.mem_cycleCoverUnion_iff] at hSc
      rcases hSc with ⟨C, hC, p, hp, hSp⟩
      simp only [ex62Sub_1, Finset.mem_insert, Finset.mem_singleton, ex62E1] at hC hT
      rcases hC with rfl | rfl
      · simp only [ex62C1, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hSp with rfl | rfl <;>
          rcases hT with rfl | rfl | rfl <;> exact absurd hST (by decide)
      · simp only [ex62C2, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hSp with rfl | rfl <;>
          rcases hT with rfl | rfl | rfl <;> exact absurd hST (by decide)
    · simp only [ex62Sub_1, ex62E1, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    · fin_cases e
      · exact Or.inl ⟨ex62C1, by simp [ex62Sub_1], s({0}, {1, 2}), by decide, by decide⟩
      · exact Or.inl ⟨ex62C2, by simp [ex62Sub_1], s({2}, {3, 4}), by decide, by decide⟩
      · exact Or.inl ⟨ex62C1, by simp [ex62Sub_1], s({1, 2}, {6}), by decide, by decide⟩
      · exact Or.inl ⟨ex62C2, by simp [ex62Sub_1], s({3, 4}, {5}), by decide, by decide⟩
      · exact Or.inl ⟨ex62C1, by simp [ex62Sub_1], s({6}, {7}), by decide, by decide⟩
      · exact Or.inl ⟨ex62C1, by simp [ex62Sub_1], s({7}, {0}), by decide, by decide⟩
      · exact Or.inl ⟨ex62C2, by simp [ex62Sub_1], s({5}, {0, 1}), by decide, by decide⟩
    · ext v; constructor <;> intro _
      · fin_cases v <;> [exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by decide⟩;
          exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by decide⟩;
          exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by decide⟩;
          exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by decide⟩;
          exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by decide⟩;
          exact Finset.mem_biUnion.mpr ⟨3, Finset.mem_univ _, by decide⟩;
          exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, by decide⟩;
          exact Finset.mem_biUnion.mpr ⟨4, Finset.mem_univ _, by decide⟩]
      · exact Finset.mem_univ _
  exact ⟨hsharp, hsharp.toLiteral⟩

/-- **Example 6.2, Triplet 2 (`Part1.tex:475--476`)**: `(ex62Hypergraph, {ex62C1}, ex62E2)`
satisfies the literal Definition 6.1 conditions, while dropping the unused edge `6 = {0, 1, 5}`
gives the sharp elementary `14`-subhypergraph `ex62Sub_2_sharp`. Notice `{5}, {3, 4}` is a
2-partition of edge `3 = {3, 4, 5}` (`{4, 5, 6}` in `FIG4.pdf`). -/
theorem ex62_triplet2 :
    IsElementarySubhypergraph ex62Hypergraph 14 ex62Sub_2_sharp ∧
      IsElementarySubhypergraphLiteral ex62Hypergraph 14 ⟨ex62Hypergraph, {ex62C1}, ex62E2⟩ := by
  have hmem : ∀ e ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)), e ∈ ex62Sub_2_sharp.sub.edges :=
    fun e he ↦ mem_edgeRestrict_edges_iff.mpr ⟨he, Finset.mem_univ e⟩
  have hinc : ∀ e ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)),
      ex62Sub_2_sharp.sub.inc e = ex62Edges e :=
    fun e he ↦ edgeRestrict_inc_of_mem (hmem e he)
  have hC_sharp : IsExactCycleSet ex62Sub_2_sharp.sub ex62C1 :=
    ex_isExactCycleSet_four (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (hmem 0 (by decide)) (hmem 2 (by decide)) (hmem 4 (by decide)) (hmem 5 (by decide))
      (by rw [hinc 0 (by decide)]; decide) (by rw [hinc 2 (by decide)]; decide)
      (by rw [hinc 4 (by decide)]; decide) (by rw [hinc 5 (by decide)]; decide)
  have hdisjCE : ∀ {X : ElementarySubhypergraph (Fin 8) (Fin 7)}, X.cycles = {ex62C1} →
      ∀ T ∈ ex62E2, Disjoint X.cycleCoverUnion T := fun hXcyc T hT ↦ by
    rw [Finset.disjoint_left]; intro S hSc hST
    rw [ElementarySubhypergraph.mem_cycleCoverUnion_iff, hXcyc] at hSc
    rcases hSc with ⟨C, hC, p, hp, hSp⟩
    rw [Finset.mem_singleton.mp hC] at hp
    simp only [ex62C1, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [ex62E2, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hp with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hSp with rfl | rfl <;>
      rcases hT with rfl | rfl | rfl | rfl | rfl <;> exact absurd hST (by decide)
  have hdisjE : ∀ ⦃T₁⦄, T₁ ∈ ex62E2 → ∀ ⦃T₂⦄, T₂ ∈ ex62E2 → T₁ ≠ T₂ → Disjoint T₁ T₂ := by
    intro T₁ h₁ T₂ h₂ hne
    simp only [ex62E2, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  have hsharp : IsElementarySubhypergraph ex62Hypergraph 14 ex62Sub_2_sharp := by
    rw [isElementarySubhypergraph_iff, isElementarySubhypergraphLiteral_iff]
    refine ⟨⟨by dsimp only [ex62Sub_2_sharp]; exact isSubhypergraph_edgeRestrict _ _,
        fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ hC_sharp,
        fun C₁ h₁ C₂ h₂ hne ↦ (hne ((Finset.mem_singleton.mp h₁).trans
          (Finset.mem_singleton.mp h₂).symm)).elim,
        fun T hT ↦ ?_, by dsimp only [ex62Sub_2_sharp]; decide,
        fun T hT ↦ hdisjCE (by dsimp only [ex62Sub_2_sharp]) T hT, hdisjE⟩,
      fun e he ↦ ?_,
      by dsimp only [ex62Sub_2_sharp]
         rw [edgeRestrict_verts_eq_biUnion_inc,
           Subsingleton.elim (Classical.decEq (Fin 8)) inferInstance]⟩
    · simp only [ex62Sub_2_sharp, ex62E2, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl
      · exact ⟨2, hmem 2 (by decide), by
          rw [hinc 2 (by decide)]
          exact mem_twoPartitions_iff_disjoint_union.mpr
            ⟨by decide, by decide, by decide, by decide⟩⟩
      · exact ⟨0, hmem 0 (by decide), by
          rw [hinc 0 (by decide)]
          exact mem_twoPartitions_iff_disjoint_union.mpr
            ⟨by decide, by decide, by decide, by decide⟩⟩
      · exact ⟨1, hmem 1 (by decide), by
          rw [hinc 1 (by decide)]
          exact mem_twoPartitions_iff_disjoint_union.mpr
            ⟨by decide, by decide, by decide, by decide⟩⟩
      · exact ⟨1, hmem 1 (by decide), by
          rw [hinc 1 (by decide)]
          exact mem_twoPartitions_iff_disjoint_union.mpr
            ⟨by decide, by decide, by decide, by decide⟩⟩
      · exact ⟨3, hmem 3 (by decide), by
          rw [hinc 3 (by decide)]
          exact mem_twoPartitions_iff_disjoint_union.mpr
            ⟨by decide, by decide, by decide, by decide⟩⟩
    · have he' := (mem_edgeRestrict_edges_iff.mp he).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨ex62C1, Finset.mem_singleton_self _, s({0}, {1, 2}), by decide,
          by rw [hinc 0 (by decide)]; decide⟩
      · exact Or.inr ⟨({({3} : Finset (Fin 8)), {2, 4}} : Finset (Finset (Fin 8))), by decide, by
          rw [hinc 1 (by decide), show ex62Edges 1 = {2, 3, 4} from rfl]
          exact mem_twoPartitions_iff_disjoint_union.mpr
            ⟨by decide, by decide, by decide, by decide⟩⟩
      · exact Or.inl ⟨ex62C1, Finset.mem_singleton_self _, s({1, 2}, {6}), by decide,
          by rw [hinc 2 (by decide)]; decide⟩
      · exact Or.inr ⟨({({5} : Finset (Fin 8)), {3, 4}} : Finset (Finset (Fin 8))), by decide, by
          rw [hinc 3 (by decide), show ex62Edges 3 = {3, 4, 5} from rfl]
          exact mem_twoPartitions_iff_disjoint_union.mpr
            ⟨by decide, by decide, by decide, by decide⟩⟩
      · exact Or.inl ⟨ex62C1, Finset.mem_singleton_self _, s({6}, {7}), by decide,
          by rw [hinc 4 (by decide)]; decide⟩
      · exact Or.inl ⟨ex62C1, Finset.mem_singleton_self _, s({7}, {0}), by decide,
          by rw [hinc 5 (by decide)]; decide⟩
  have hlit : IsElementarySubhypergraphLiteral ex62Hypergraph 14
      ⟨ex62Hypergraph, {ex62C1}, ex62E2⟩ := by
    rw [isElementarySubhypergraphLiteral_iff]
    refine ⟨IsSubhypergraph.refl _, fun C hC ↦ by
        rw [Finset.mem_singleton.mp hC]
        exact IsExactCycleSet.of_isSubhypergraph (isSubhypergraph_edgeRestrict _ _) hC_sharp,
      fun C₁ h₁ C₂ h₂ hne ↦ (hne ((Finset.mem_singleton.mp h₁).trans
        (Finset.mem_singleton.mp h₂).symm)).elim,
      fun T hT ↦ ?_, by decide, fun T hT ↦ hdisjCE rfl T hT, hdisjE⟩
    simp only [ex62E2, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, Finset.mem_univ _, mem_twoPartitions_iff_disjoint_union.mpr
        ⟨by decide, by decide, by decide, by decide⟩⟩
    · exact ⟨0, Finset.mem_univ _, mem_twoPartitions_iff_disjoint_union.mpr
        ⟨by decide, by decide, by decide, by decide⟩⟩
    · exact ⟨1, Finset.mem_univ _, mem_twoPartitions_iff_disjoint_union.mpr
        ⟨by decide, by decide, by decide, by decide⟩⟩
    · exact ⟨1, Finset.mem_univ _, mem_twoPartitions_iff_disjoint_union.mpr
        ⟨by decide, by decide, by decide, by decide⟩⟩
    · exact ⟨3, Finset.mem_univ _, mem_twoPartitions_iff_disjoint_union.mpr
        ⟨by decide, by decide, by decide, by decide⟩⟩
  exact ⟨hsharp, hlit⟩

/-! ### 3. Example 6.3 (`Part1.tex:542--558`, Fig. `Determinant1.pdf`) -/

/-- Hyperedges of Example 6.3 (`H`, `Part1.tex:542--558`, Fig. `Determinant1.pdf`) on `Fin 7`
(`0 ↦ 1, ..., 6 ↦ 7`): `{1,2}`, `{2,3}`, `{3,4}`, `{1,4}`, `{3,5}`, `{5,6,7}`. -/
@[expose] def ex63Edges : Fin 6 → Finset (Fin 7)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 3}
  | 3 => {0, 3}
  | 4 => {2, 4}
  | 5 => {4, 5, 6}

/-- The 7-vertex, 6-edge simple hypergraph `H` of Example 6.3 (`Part1.tex:542--558`). -/
@[expose] def ex63Hypergraph : MultiHypergraph (Fin 7) (Fin 6) where
  verts := Finset.univ
  edges := Finset.univ
  inc := ex63Edges
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

theorem ex63_isSimple : IsSimple ex63Hypergraph := by
  refine ⟨fun e _ ↦ by fin_cases e <;> decide, fun e₁ _ e₂ _ heq ↦ ?_⟩
  fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | (exfalso; revert heq; decide)

/-- Enumeration of `I(H)` (`10` elements) in Example 6.3. -/
@[expose] def ex63Parts : Fin 10 → Finset (Fin 7)
  | 0 => {0} | 1 => {1} | 2 => {2} | 3 => {3} | 4 => {4}
  | 5 => {5} | 6 => {6} | 7 => {4, 5} | 8 => {4, 6} | 9 => {5, 6}

private lemma ex63Parts_injective : Function.Injective ex63Parts := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

private lemma mem_unifiedIndex_ex63_iff {S : Finset (Fin 7)} :
    S ∈ unifiedIndex ex63Hypergraph ↔ ∃ i : Fin 10, S = ex63Parts i := by
  rw [mem_unifiedIndex_iff]
  constructor
  · rintro (⟨v, _, rfl⟩ | ⟨e, _, hSne, hSsub⟩)
    · fin_cases v <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩;
        exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩; exact ⟨6, rfl⟩]
    · fin_cases e <;> dsimp [ex63Hypergraph, ex63Edges] at hSsub
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl <;>
          [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl <;>
          [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl <;>
          [exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl <;>
          [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩]
      · rcases subset_pair_cases (by decide) hSne hSsub with rfl | rfl <;>
          [exact ⟨2, rfl⟩; exact ⟨4, rfl⟩]
      · rcases subset_triple_cases hSne hSsub with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨9, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl ⟨0, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨1, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨2, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨3, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨4, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨5, Finset.mem_univ _, rfl⟩
    · exact Or.inl ⟨6, Finset.mem_univ _, rfl⟩
    · exact Or.inr ⟨5, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨5, Finset.mem_univ _, by decide, by decide⟩
    · exact Or.inr ⟨5, Finset.mem_univ _, by decide, by decide⟩

theorem ex63_eIndex : eIndex ex63Hypergraph = 10 := by
  classical
  rw [eIndex_def, show unifiedIndex ex63Hypergraph = Finset.univ.image ex63Parts by
    ext S; rw [mem_unifiedIndex_ex63_iff, Finset.mem_image]; simp [eq_comm],
    Finset.card_image_of_injective _ ex63Parts_injective, Finset.card_fin]

/-- Exact 4-cycle `{1}, {2}, {3}, {4}, {1}` in Example 6.3 (`{0}, {1}, {2}, {3}, {0}`). -/
@[expose] def ex63C4 : Finset (Sym2 (Finset (Fin 7))) :=
  {s({0}, {1}), s({1}, {2}), s({2}, {3}), s({3}, {0})}

/-- 2-partitions `τ({5, 6, 7}) = τ({4, 5, 6})` in Example 6.3. -/
@[expose] def ex63Tau567 : Finset (Finset (Finset (Fin 7))) :=
  {({({(4 : Fin 7)} : Finset (Fin 7)), {5, 6}} : Finset (Finset (Fin 7))),
    {{5}, {4, 6}}, {{6}, {4, 5}}}

private lemma ex63Tau567_eq_twoPartitions :
    ex63Tau567 = twoPartitions ({4, 5, 6} : Finset (Fin 7)) := by
  ext T
  rw [mem_twoPartitions_iff, Subsingleton.elim (Classical.decEq (Fin 7)) inferInstance,
    Subsingleton.elim (Classical.decEq (Finset (Fin 7))) inferInstance]
  constructor
  · intro hT
    simp only [ex63Tau567, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact ⟨{4}, {5, 6}, Finset.singleton_nonempty _, by decide, by decide, by decide, rfl⟩
    · exact ⟨{5}, {4, 6}, Finset.singleton_nonempty _, by decide, by decide, by decide, rfl⟩
    · exact ⟨{6}, {4, 5}, Finset.singleton_nonempty _, by decide, by decide, by decide, rfl⟩
  · rintro ⟨A, B, hAne, hBne, hd, hu, rfl⟩
    have hAsub : A ⊂ ({4, 5, 6} : Finset (Fin 7)) := ssubset_of_disjoint_union hBne hd hu
    have hBeq : B = ({4, 5, 6} : Finset (Fin 7)) \ A := by
      rw [← hu, Finset.union_sdiff_cancel_left hd]
    subst hBeq
    rcases subset_triple_cases hAne hAsub with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- First elementary `10`-subhypergraph `H₁` in Example 6.3 (`Fig. Determinant1.pdf`). -/
noncomputable def ex63Sub1 : ElementarySubhypergraph (Fin 7) (Fin 6) :=
  ⟨edgeRestrict ex63Hypergraph {0, 1, 2, 3, 5}, {ex63C4}, ex63Tau567⟩

/-- Second elementary `10`-subhypergraph `H₂` in Example 6.3 (`Fig. Determinant1.pdf`). -/
noncomputable def ex63Sub2 : ElementarySubhypergraph (Fin 7) (Fin 6) :=
  ⟨edgeRestrict ex63Hypergraph {0, 2, 5}, ∅, ex63Tau567 ∪ {{{0}, {1}}, {{2}, {3}}}⟩

/-- Third elementary `10`-subhypergraph `H₃` in Example 6.3 (`Fig. Determinant1.pdf`). -/
noncomputable def ex63Sub3 : ElementarySubhypergraph (Fin 7) (Fin 6) :=
  ⟨edgeRestrict ex63Hypergraph {1, 3, 5}, ∅, ex63Tau567 ∪ {{{0}, {3}}, {{1}, {2}}}⟩

private lemma ex63Sub1_isElem : IsElementarySubhypergraph ex63Hypergraph 10 ex63Sub1 := by
  dsimp only [ex63Sub1]
  rw [isElementarySubhypergraph_iff, isElementarySubhypergraphLiteral_iff]
  have hmem : ∀ e ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)),
      e ∈ (edgeRestrict ex63Hypergraph {0, 1, 2, 3, 5}).edges := fun e he ↦
    mem_edgeRestrict_edges_iff.mpr ⟨he, Finset.mem_univ e⟩
  have hinc : ∀ e ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)),
      (edgeRestrict ex63Hypergraph {0, 1, 2, 3, 5}).inc e = ex63Edges e :=
    fun e he ↦ edgeRestrict_inc_of_mem (hmem e he)
  refine ⟨⟨isSubhypergraph_edgeRestrict _ _, fun C hC ↦ ?_,
      fun C₁ h₁ C₂ h₂ hne ↦ (hne ((Finset.mem_singleton.mp h₁).trans
        (Finset.mem_singleton.mp h₂).symm)).elim,
      fun T hT ↦ ⟨5, hmem 5 (by decide), by
        rw [hinc 5 (by decide), show ex63Edges 5 = {4, 5, 6} from rfl,
          ← ex63Tau567_eq_twoPartitions]
        exact hT⟩,
      by decide, fun T hT ↦ ?_, fun T₁ h₁ T₂ h₂ hne ↦ ?_⟩,
    fun e he ↦ ?_,
    by rw [edgeRestrict_verts_eq_biUnion_inc,
      Subsingleton.elim (Classical.decEq (Fin 7)) inferInstance]⟩
  · rw [Finset.mem_singleton.mp hC]
    exact ex_isExactCycleSet_four (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (hmem 0 (by decide)) (hmem 1 (by decide)) (hmem 2 (by decide)) (hmem 3 (by decide))
      (by rw [hinc 0 (by decide)]; decide) (by rw [hinc 1 (by decide)]; decide)
      (by rw [hinc 2 (by decide)]; decide) (by rw [hinc 3 (by decide)]; decide)
  · rw [Finset.disjoint_left]; intro S hSc hST
    rw [ElementarySubhypergraph.mem_cycleCoverUnion_iff] at hSc
    rcases hSc with ⟨C, hC, p, hp, hSp⟩
    rw [Finset.mem_singleton.mp hC] at hp
    simp only [ex63C4, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [ex63Tau567, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hp with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hSp with rfl | rfl <;>
      rcases hT with rfl | rfl | rfl <;> exact absurd hST (by decide)
  · simp only [ex63Tau567, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · have he' := (mem_edgeRestrict_edges_iff.mp he).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨ex63C4, Finset.mem_singleton_self _, s({0}, {1}), by decide,
        by rw [hinc 0 (by decide)]; decide⟩
    · exact Or.inl ⟨ex63C4, Finset.mem_singleton_self _, s({1}, {2}), by decide,
        by rw [hinc 1 (by decide)]; decide⟩
    · exact Or.inl ⟨ex63C4, Finset.mem_singleton_self _, s({2}, {3}), by decide,
        by rw [hinc 2 (by decide)]; decide⟩
    · exact Or.inl ⟨ex63C4, Finset.mem_singleton_self _, s({3}, {0}), by decide,
        by rw [hinc 3 (by decide)]; decide⟩
    · exact Or.inr ⟨({({4} : Finset (Fin 7)), {5, 6}} : Finset (Finset (Fin 7))),
        by decide, by
          rw [hinc 5 (by decide), show ex63Edges 5 = {4, 5, 6} from rfl,
            ← ex63Tau567_eq_twoPartitions]
          decide⟩

private lemma ex63Sub_empty_cyc_isElem (e₀ e₁ : Fin 6) (T₀ T₁ : Finset (Finset (Fin 7)))
    (hT₀ : T₀ ∈ twoPartitions (ex63Edges e₀)) (hT₁ : T₁ ∈ twoPartitions (ex63Edges e₁))
    (hne : T₀ ≠ T₁)
    (hd₀ : ∀ T ∈ ex63Tau567, Disjoint T T₀) (hd₁ : ∀ T ∈ ex63Tau567, Disjoint T T₁)
    (hd₀₁ : Disjoint T₀ T₁) :
    IsElementarySubhypergraph ex63Hypergraph 10
      ⟨edgeRestrict ex63Hypergraph {e₀, e₁, 5}, ∅, ex63Tau567 ∪ {T₀, T₁}⟩ := by
  have hnonempty_of_tp : ∀ {e T}, T ∈ twoPartitions (ex63Edges e) → T.Nonempty := fun h ↦ by
    classical
    rcases mem_twoPartitions_iff.mp h with ⟨A, _, _, _, _, _, rfl⟩
    rw [Subsingleton.elim (Classical.decEq (Finset (Fin 7))) inferInstance]
    exact ⟨A, Finset.mem_insert_self _ _⟩
  have hdisj_union : Disjoint ex63Tau567 ({T₀, T₁} : Finset (Finset (Finset (Fin 7)))) := by
    rw [Finset.disjoint_right]
    intro T hT hTtau
    rcases Finset.mem_insert.mp hT with hTeq | hT'
    · obtain ⟨A, hA⟩ := hnonempty_of_tp hT₀
      exact Finset.disjoint_left.mp (hd₀ T₀ (hTeq ▸ hTtau)) hA hA
    · have hTeq := Finset.mem_singleton.mp hT'
      obtain ⟨A, hA⟩ := hnonempty_of_tp hT₁
      exact Finset.disjoint_left.mp (hd₁ T₁ (hTeq ▸ hTtau)) hA hA
  have hcard : #(ex63Tau567 ∪ {T₀, T₁}) = 5 := by
    rw [Finset.card_union_of_disjoint hdisj_union, show #ex63Tau567 = 3 from by decide,
      Finset.card_pair hne]
  have hdisj_tau : ∀ ⦃A⦄, A ∈ ex63Tau567 → ∀ ⦃B⦄, B ∈ ex63Tau567 → A ≠ B → Disjoint A B := by
    intro A hA B hB hAB
    simp only [ex63Tau567, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact (hAB rfl).elim | decide
  have hdisj : ∀ ⦃A⦄, A ∈ ex63Tau567 ∪ {T₀, T₁} →
      ∀ ⦃B⦄, B ∈ ex63Tau567 ∪ {T₀, T₁} → A ≠ B → Disjoint A B := by
    intro A hA B hB hAB
    rcases Finset.mem_union.mp hA with hAt | hA01 <;>
      rcases Finset.mem_union.mp hB with hBt | hB01
    · exact hdisj_tau hAt hBt hAB
    · rcases Finset.mem_insert.mp hB01 with rfl | hB1
      · exact hd₀ A hAt
      · rw [Finset.mem_singleton.mp hB1]; exact hd₁ A hAt
    · rcases Finset.mem_insert.mp hA01 with rfl | hA1
      · exact (hd₀ B hBt).symm
      · rw [Finset.mem_singleton.mp hA1]; exact (hd₁ B hBt).symm
    · rcases Finset.mem_insert.mp hA01 with rfl | hA1 <;>
        rcases Finset.mem_insert.mp hB01 with rfl | hB1
      · exact (hAB rfl).elim
      · rw [Finset.mem_singleton.mp hB1]; exact hd₀₁
      · rw [Finset.mem_singleton.mp hA1]; exact hd₀₁.symm
      · exact (hAB ((Finset.mem_singleton.mp hA1).trans
          (Finset.mem_singleton.mp hB1).symm)).elim
  rw [isElementarySubhypergraph_iff, isElementarySubhypergraphLiteral_iff]
  have hmem : ∀ e ∈ ({e₀, e₁, 5} : Finset (Fin 6)),
      e ∈ (edgeRestrict ex63Hypergraph {e₀, e₁, 5}).edges := fun e he ↦
    mem_edgeRestrict_edges_iff.mpr ⟨he, Finset.mem_univ e⟩
  have hinc : ∀ e ∈ ({e₀, e₁, 5} : Finset (Fin 6)),
      (edgeRestrict ex63Hypergraph {e₀, e₁, 5}).inc e = ex63Edges e :=
    fun e he ↦ edgeRestrict_inc_of_mem (hmem e he)
  have h5 : (5 : Fin 6) ∈ ({e₀, e₁, 5} : Finset (Fin 6)) := by simp
  have he₀ : e₀ ∈ ({e₀, e₁, 5} : Finset (Fin 6)) := by simp
  have he₁ : e₁ ∈ ({e₀, e₁, 5} : Finset (Fin 6)) := by simp
  refine ⟨⟨isSubhypergraph_edgeRestrict _ _, by simp, by simp, fun T hT ↦ ?_,
      by dsimp only; rw [Finset.sum_empty, zero_add, hcard], by simp, hdisj⟩,
    fun e he ↦ ?_,
    by rw [edgeRestrict_verts_eq_biUnion_inc,
      Subsingleton.elim (Classical.decEq (Fin 7)) inferInstance]⟩
  · rw [Finset.mem_union] at hT
    rcases hT with hT5 | hT01
    · exact ⟨5, hmem 5 h5, by
        rw [hinc 5 h5, show ex63Edges 5 = {4, 5, 6} from rfl, ← ex63Tau567_eq_twoPartitions]
        exact hT5⟩
    · rcases Finset.mem_insert.mp hT01 with rfl | hT1
      · exact ⟨e₀, hmem e₀ he₀, by rw [hinc e₀ he₀]; exact hT₀⟩
      · rw [Finset.mem_singleton.mp hT1]
        exact ⟨e₁, hmem e₁ he₁, by rw [hinc e₁ he₁]; exact hT₁⟩
  · have he' := (mem_edgeRestrict_edges_iff.mp he).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl | rfl
    · exact Or.inr ⟨T₀, by simp, by rw [hinc _ he₀]; exact hT₀⟩
    · exact Or.inr ⟨T₁, by simp, by rw [hinc _ he₁]; exact hT₁⟩
    · exact Or.inr ⟨({({4} : Finset (Fin 7)), {5, 6}} : Finset (Finset (Fin 7))),
        Finset.mem_union_left _ (by decide),
        by rw [hinc 5 h5, show ex63Edges 5 = {4, 5, 6} from rfl, ← ex63Tau567_eq_twoPartitions]
           decide⟩

private lemma ex63Sub2_isElem : IsElementarySubhypergraph ex63Hypergraph 10 ex63Sub2 :=
  ex63Sub_empty_cyc_isElem 0 2 {{0}, {1}} {{2}, {3}}
    (mem_twoPartitions_iff_disjoint_union.mpr ⟨by decide, by decide, by decide, by decide⟩)
    (mem_twoPartitions_iff_disjoint_union.mpr ⟨by decide, by decide, by decide, by decide⟩)
    (by decide)
    (fun T hT ↦ by
      simp only [ex63Tau567, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl <;> decide)
    (fun T hT ↦ by
      simp only [ex63Tau567, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl <;> decide)
    (by decide)

private lemma ex63Sub3_isElem : IsElementarySubhypergraph ex63Hypergraph 10 ex63Sub3 := by
  have heq : (ex63Tau567 ∪ {{{1}, {2}}, {{0}, {3}}} : Finset (Finset (Finset (Fin 7)))) =
      ex63Tau567 ∪ {{{0}, {3}}, {{1}, {2}}} := by rw [Finset.pair_comm]
  have h := ex63Sub_empty_cyc_isElem 1 3 {{1}, {2}} {{0}, {3}}
    (mem_twoPartitions_iff_disjoint_union.mpr ⟨by decide, by decide, by decide, by decide⟩)
    (mem_twoPartitions_iff_disjoint_union.mpr ⟨by decide, by decide, by decide, by decide⟩)
    (by decide)
    (fun T hT ↦ by
      simp only [ex63Tau567, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl <;> decide)
    (fun T hT ↦ by
      simp only [ex63Tau567, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl <;> decide)
    (by decide)
  rw [heq] at h
  exact h

private lemma ex63_cover_eq_unifiedIndex {X : ElementarySubhypergraph (Fin 7) (Fin 6)}
    (hX : IsElementarySubhypergraph ex63Hypergraph 10 X) :
    X.cycleCoverUnion ∪ X.edgeParts.biUnion id = unifiedIndex ex63Hypergraph := by
  classical
  have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
  have hsubX := isSubhypergraph_iff.mp hl.1
  have hsub : X.cycleCoverUnion ∪ X.edgeParts.biUnion id ⊆ unifiedIndex ex63Hypergraph := by
    intro S hS
    rcases Finset.mem_union.mp hS with hSc | hSe
    · rw [ElementarySubhypergraph.mem_cycleCoverUnion_iff] at hSc
      rcases hSc with ⟨C, hC, p, hp, hSp⟩
      obtain ⟨γ, hγ⟩ := (isExactCycleSet_def _ _).mp
        (IsExactCycleSet.of_isSubhypergraph hl.1 (hl.2.1 C hC))
      rw [hγ, Subsingleton.elim (Classical.decEq (Sym2 (Finset (Fin 7)))) inferInstance,
        Finset.mem_image] at hp
      rcases hp with ⟨q, _, rfl⟩
      induction q using Sym2.ind with | _ A B =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hSp
        exact hSp.elim (· ▸ A.2) (· ▸ B.2)
    · rcases Finset.mem_biUnion.mp hSe with ⟨T, hT, hST⟩
      obtain ⟨e, he, hTp⟩ := hl.2.2.2.1 T hT
      rcases mem_twoPartitions_iff.mp hTp with ⟨A, B, hAne, hBne, hd, hu, rfl⟩
      rw [Subsingleton.elim (Classical.decEq (Fin 7)) inferInstance] at hu
      rw [Subsingleton.elim (Classical.decEq (Finset (Fin 7))) inferInstance] at hST
      have hu' : A ∪ B = ex63Hypergraph.inc e := hu.trans (hsubX.2.2 _ he)
      rcases Finset.mem_insert.mp hST with rfl | hB'
      · exact mem_unifiedIndex_iff.mpr (Or.inr ⟨e, hsubX.2.1 he, hAne,
          ssubset_of_disjoint_union hBne hd hu'⟩)
      · rw [Finset.mem_singleton.mp hB']
        exact mem_unifiedIndex_iff.mpr (Or.inr ⟨e, hsubX.2.1 he, hBne,
          ssubset_of_disjoint_union hAne hd.symm (Finset.union_comm A B ▸ hu')⟩)
  have hdisj : Disjoint X.cycleCoverUnion (X.edgeParts.biUnion id) :=
    (Finset.disjoint_biUnion_right _ _ _).mpr fun T hT ↦ hl.2.2.2.2.2.1 T hT
  have hcard_ep : #(X.edgeParts.biUnion id) = 2 * #X.edgeParts := by
    rw [show X.edgeParts.biUnion id = X.edgeParts.biUnion (fun T ↦ T) from rfl,
      Finset.card_biUnion (fun T₁ h₁ T₂ h₂ hne ↦ hl.2.2.2.2.2.2 h₁ h₂ hne)]
    calc ∑ T ∈ X.edgeParts, #T = ∑ _T ∈ X.edgeParts, 2 := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          obtain ⟨e, _, hTp⟩ := hl.2.2.2.1 T hT
          rcases mem_twoPartitions_iff.mp hTp with ⟨A, B, hAne, hBne, hd, _, rfl⟩
          have hne : A ≠ B := fun h ↦
            let ⟨a, ha⟩ := hAne
            Finset.disjoint_left.mp hd ha (h ▸ ha)
          rw [Subsingleton.elim (Classical.decEq (Finset (Fin 7))) inferInstance]
          exact Finset.card_pair hne
      _ = #X.edgeParts * 2 := Finset.sum_const _
      _ = 2 * #X.edgeParts := mul_comm _ _
  have hcard_union : #(X.cycleCoverUnion ∪ X.edgeParts.biUnion id) = 10 := by
    rw [Finset.card_union_of_disjoint hdisj, card_cycleCoverUnion_eq_sum_length hX.toLiteral,
      hcard_ep]
    exact hl.2.2.2.2.1
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [hcard_union, ← eIndex_def, ex63_eIndex]

private lemma ex63_pair567_notMem_cycleCoverUnion {X : ElementarySubhypergraph (Fin 7) (Fin 6)}
    (hX : IsElementarySubhypergraph ex63Hypergraph 10 X)
    {S : Finset (Fin 7)} (hS : S = {4, 5} ∨ S = {4, 6} ∨ S = {5, 6}) :
    S ∉ X.cycleCoverUnion := fun hSc ↦ by
  classical
  have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
  rw [ElementarySubhypergraph.mem_cycleCoverUnion_iff] at hSc
  rcases hSc with ⟨C, hC, p, hp, hSp⟩
  obtain ⟨c, hc, hCeq⟩ := (isExactCycleSet_iff_exists_simpleCycle ex63Hypergraph C).mp
    (IsExactCycleSet.of_isSubhypergraph hl.1 (hl.2.1 C hC))
  rw [hCeq, Subsingleton.elim (Classical.decEq (Sym2 (Finset (Fin 7)))) inferInstance,
    Finset.mem_image] at hp
  rcases hp with ⟨q, hq, rfl⟩
  let γ : SimpleGraph.SimpleCycle (assocGraph ex63Hypergraph) := ⟨c, hc⟩
  have hS_idx : S ∈ unifiedIndex ex63Hypergraph := mem_unifiedIndex_ex63_iff.mpr (by
    rcases hS with rfl | rfl | rfl <;> [exact ⟨7, rfl⟩; exact ⟨8, rfl⟩; exact ⟨9, rfl⟩])
  let sS : unifiedIndex ex63Hypergraph := ⟨S, hS_idx⟩
  have hsS_mem : ∃ e ∈ γ.edges, sS ∈ e := ⟨q, hq, by
    induction q using Sym2.ind with | _ A B =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hSp
      exact hSp.elim (fun h ↦ (Subtype.ext h.symm : A = sS) ▸ Sym2.mem_mk_left A B)
        (fun h ↦ (Subtype.ext h.symm : B = sS) ▸ Sym2.mem_mk_right A B)⟩
  have h2 := γ.card_edges_incident_of_mem hsS_mem
  let partnerS : Finset (Fin 7) := ({4, 5, 6} : Finset (Fin 7)) \ S
  have hp_idx : partnerS ∈ unifiedIndex ex63Hypergraph := mem_unifiedIndex_ex63_iff.mpr (by
    rcases hS with rfl | rfl | rfl <;> [exact ⟨6, rfl⟩; exact ⟨5, rfl⟩; exact ⟨4, rfl⟩])
  let sP : unifiedIndex ex63Hypergraph := ⟨partnerS, hp_idx⟩
  have hsub1 : c.filter (sS ∈ ·) ⊆ {s(sS, sP)} := fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨hec, hse⟩
    obtain ⟨B, rfl⟩ := Sym2.mem_iff_exists.mp hse
    have hadj := hc.edges_subset_edgeSet hec
    rw [SimpleGraph.mem_edgeSet, assocGraph_adj_iff, partAdj_iff,
      Subsingleton.elim (Classical.decEq (Fin 7)) inferInstance] at hadj
    obtain ⟨edge, _, hinc⟩ := mem_distinctEdges_iff.mp
      (mem_distinctEdges_iff_edgeMult_pos.mpr hadj.2.2.2)
    have hBeq : B = sP := Subtype.ext <| by
      obtain ⟨j, hj⟩ := mem_unifiedIndex_ex63_iff.mp B.2
      have hd_sb : Disjoint S (ex63Parts j) := by simpa [sS, hj] using hadj.2.2.1
      have hinc_sb : ex63Hypergraph.inc edge = S ∪ ex63Parts j := by
        simpa [sS, hj] using hinc
      change B.1 = partnerS
      rw [hj]
      rcases hS with rfl | rfl | rfl <;> fin_cases edge <;> fin_cases j <;>
        first | rfl | (exfalso; revert hd_sb hinc_sb; decide)
    rw [hBeq, Finset.mem_singleton]
  have hcard := Finset.card_le_card hsub1
  change #({e ∈ γ.edges | sS ∈ e}) ≤ _ at hcard
  rw [h2, Finset.card_singleton] at hcard
  omega

private lemma ex63_tau567_subset_edgeParts {X : ElementarySubhypergraph (Fin 7) (Fin 6)}
    (hX : IsElementarySubhypergraph ex63Hypergraph 10 X) :
    ex63Tau567 ⊆ X.edgeParts := by
  have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
  have hsubX := isSubhypergraph_iff.mp hl.1
  have hcov := ex63_cover_eq_unifiedIndex hX
  have hmem_ep : ∀ {S : Finset (Fin 7)}, (S = {4, 5} ∨ S = {4, 6} ∨ S = {5, 6}) →
      ∃ T ∈ X.edgeParts, S ∈ T := fun {S} hS ↦ by
    have hSm : S ∈ unifiedIndex ex63Hypergraph := mem_unifiedIndex_ex63_iff.mpr (by
      rcases hS with rfl | rfl | rfl <;> [exact ⟨7, rfl⟩; exact ⟨8, rfl⟩; exact ⟨9, rfl⟩])
    rw [← hcov, Finset.mem_union] at hSm
    exact Finset.mem_biUnion.mp (hSm.resolve_left (ex63_pair567_notMem_cycleCoverUnion hX hS))
  have hforce : ∀ {S B : Finset (Fin 7)}, (S = {4, 5} ∨ S = {4, 6} ∨ S = {5, 6}) →
      B = ({4, 5, 6} : Finset (Fin 7)) \ S →
      ({B, S} : Finset (Finset (Fin 7))) ∈ X.edgeParts := fun {S B} hS hB ↦ by
    obtain ⟨T, hT, hST⟩ := hmem_ep hS
    obtain ⟨e, he, hTp⟩ := hl.2.2.2.1 T hT
    rcases mem_twoPartitions_iff.mp hTp with ⟨P, Q, hPne, hQne, hd, hu, rfl⟩
    rw [Subsingleton.elim (Classical.decEq (Fin 7)) inferInstance] at hu
    rw [Subsingleton.elim (Classical.decEq (Finset (Fin 7))) inferInstance] at hT hST
    have hu' : P ∪ Q = ex63Edges e := hu.trans (hsubX.2.2 _ he)
    have he5 : e = 5 := by
      rcases Finset.mem_insert.mp hST with rfl | hQ
      · have hsub : S ⊂ ex63Edges e := ssubset_of_disjoint_union hQne hd hu'
        rcases hS with rfl | rfl | rfl <;> fin_cases e <;>
          first | rfl | (exfalso; revert hsub; decide)
      · have hSQ := Finset.mem_singleton.mp hQ
        subst hSQ
        have hsub : S ⊂ ex63Edges e :=
          ssubset_of_disjoint_union hPne hd.symm (Finset.union_comm P S ▸ hu')
        rcases hS with rfl | rfl | rfl <;> fin_cases e <;>
          first | rfl | (exfalso; revert hsub; decide)
    rw [he5] at hu'
    dsimp only [ex63Edges] at hu'
    have hTeq : ({P, Q} : Finset (Finset (Fin 7))) = {B, S} := by
      rcases Finset.mem_insert.mp hST with rfl | hQ
      · have hQeq : Q = ({4, 5, 6} : Finset (Fin 7)) \ S := by
          rw [← hu', Finset.union_sdiff_cancel_left hd]
        rw [← hB] at hQeq; rw [hQeq, Finset.pair_comm]
      · have hQ' := Finset.mem_singleton.mp hQ; subst hQ'
        have hPeq : P = ({4, 5, 6} : Finset (Fin 7)) \ S := by
          rw [← hu', Finset.union_sdiff_cancel_right hd]
        rw [← hB] at hPeq; rw [hPeq]
    exact hTeq ▸ hT
  intro T hT
  simp only [ex63Tau567, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl
  · exact hforce (Or.inr (Or.inr rfl)) (by decide)
  · exact hforce (Or.inr (Or.inl rfl)) (by decide)
  · exact hforce (Or.inl rfl) (by decide)

/-- **Example 6.3 (`Part1.tex:549--554`, Fig. `Determinant1.pdf`)**: the sharp elementary
`10`-subhypergraphs of `ex63Hypergraph` are precisely `{ex63Sub1, ex63Sub2, ex63Sub3}`. -/
theorem ex63_elementarySubhypergraphs_ten :
    let _ := Classical.decEq (ElementarySubhypergraph (Fin 7) (Fin 6))
    elementarySubhypergraphs ex63Hypergraph 10 = {ex63Sub1, ex63Sub2, ex63Sub3} := by
  intro _
  ext X; rw [mem_elementarySubhypergraphs_iff, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton]
  classical
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have hl := isElementarySubhypergraphLiteral_iff.mp (isElementarySubhypergraph_iff.mp hX).1
    have htau : ex63Tau567 ⊆ X.edgeParts := ex63_tau567_subset_edgeParts hX
    have htau_parts : ∀ S ∈ ({({4} : Finset (Fin 7)), {5}, {6}, {4, 5}, {4, 6}, {5, 6}} :
        Finset (Finset (Fin 7))), S ∈ X.edgeParts.biUnion id := fun S hS ↦ by
      refine Finset.mem_biUnion.mpr ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨{{4}, {5, 6}}, htau (by decide), by decide⟩
      · exact ⟨{{5}, {4, 6}}, htau (by decide), by decide⟩
      · exact ⟨{{6}, {4, 5}}, htau (by decide), by decide⟩
      · exact ⟨{{6}, {4, 5}}, htau (by decide), by decide⟩
      · exact ⟨{{5}, {4, 6}}, htau (by decide), by decide⟩
      · exact ⟨{{4}, {5, 6}}, htau (by decide), by decide⟩
    let E_rem := X.edgeParts \ ex63Tau567
    have hcard_tau : #ex63Tau567 = 3 := by decide
    have hsum_rem : (∑ C ∈ X.cycles, #C) + 2 * #E_rem = 4 := by
      have hs := Finset.card_sdiff_add_card_inter X.edgeParts ex63Tau567
      rw [Finset.inter_eq_right.mpr htau, hcard_tau,
        show X.edgeParts \ ex63Tau567 = E_rem from rfl] at hs
      have htot := hl.2.2.2.2.1; omega
    have hrem_cases : ∀ T ∈ E_rem,
        T = ({({(0 : Fin 7)} : Finset (Fin 7)), {1}} : Finset (Finset (Fin 7))) ∨
        T = {{1}, {2}} ∨ T = {{2}, {3}} ∨ T = {{0}, {3}} := fun T hT ↦ by
      rcases Finset.mem_sdiff.mp hT with ⟨hTX, hnt⟩
      obtain ⟨e, he, hTp⟩ := hl.2.2.2.1 T hTX
      have hsubX := isSubhypergraph_iff.mp hl.1
      rw [hsubX.2.2 _ he] at hTp
      have hpair : ∀ (a b : Fin 7), a ≠ b → T ∈ twoPartitions ({a, b} : Finset (Fin 7)) →
          T = {{a}, {b}} := fun a b hab h ↦ by
        rw [twoPartitions_pair hab,
          Subsingleton.elim (Classical.decEq (Finset (Finset (Fin 7)))) inferInstance,
          Subsingleton.elim (Classical.decEq (Finset (Fin 7))) inferInstance] at h
        exact Finset.mem_singleton.mp h
      fin_cases e <;> dsimp only [ex63Hypergraph, ex63Edges] at hTp
      · exact Or.inl (hpair 0 1 (by decide) hTp)
      · exact Or.inr (Or.inl (hpair 1 2 (by decide) hTp))
      · exact Or.inr (Or.inr (Or.inl (hpair 2 3 (by decide) hTp)))
      · exact Or.inr (Or.inr (Or.inr (hpair 0 3 (by decide) hTp)))
      · exfalso
        have hT24 : T = {{2}, {4}} := hpair 2 4 (by decide) hTp
        have hT4 : ({4} : Finset (Fin 7)) ∈ T := by rw [hT24]; decide
        have h456 : ({{4}, {5, 6}} : Finset (Finset (Fin 7))) ∈ X.edgeParts := htau (by decide)
        have hne : T ≠ {{4}, {5, 6}} := fun heq ↦ hnt (heq ▸ by decide)
        exact Finset.disjoint_left.mp (hl.2.2.2.2.2.2 hTX h456 hne) hT4 (by decide)
      · exfalso
        rw [← ex63Tau567_eq_twoPartitions] at hTp
        exact hnt hTp
    by_cases hcy : X.cycles = ∅
    · have hrem2 : #E_rem = 2 := by rw [hcy, Finset.sum_empty, zero_add] at hsum_rem; omega
      obtain ⟨T₁, T₂, h12, hE12⟩ := Finset.card_eq_two.mp hrem2
      have hT₁ := hrem_cases T₁ (hE12 ▸ Finset.mem_insert_self _ _)
      have hT₂ := hrem_cases T₂ (hE12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hdisj12 : Disjoint T₁ T₂ := hl.2.2.2.2.2.2
        (Finset.mem_sdiff.mp (hE12 ▸ Finset.mem_insert_self _ _)).1
        (Finset.mem_sdiff.mp (hE12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
        h12
      have hdisj_rem : Disjoint ex63Tau567 E_rem := Finset.disjoint_sdiff
      have hep_eq : X.edgeParts = ex63Tau567 ∪ E_rem := (Finset.union_sdiff_of_subset htau).symm
      rcases hT₁ with rfl | rfl | rfl | rfl <;> rcases hT₂ with rfl | rfl | rfl | rfl <;>
        (try exact absurd rfl h12) <;> (try exact absurd hdisj12 (by decide))
      · right; left
        exact IsElementarySubhypergraph.sub_eq_of_cycles_eq_of_edgeParts_eq ex63_isSimple hX
          ex63Sub2_isElem hcy (by rw [hep_eq, hE12]; simp [ex63Sub2])
      · right; right
        exact IsElementarySubhypergraph.sub_eq_of_cycles_eq_of_edgeParts_eq ex63_isSimple hX
          ex63Sub3_isElem hcy (by rw [hep_eq, hE12, Finset.pair_comm]; simp [ex63Sub3])
      · right; left
        exact IsElementarySubhypergraph.sub_eq_of_cycles_eq_of_edgeParts_eq ex63_isSimple hX
          ex63Sub2_isElem hcy (by rw [hep_eq, hE12, Finset.pair_comm]; simp [ex63Sub2])
      · right; right
        exact IsElementarySubhypergraph.sub_eq_of_cycles_eq_of_edgeParts_eq ex63_isSimple hX
          ex63Sub3_isElem hcy (by rw [hep_eq, hE12]; simp [ex63Sub3])
    · obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hcy
      have h3C : 3 ≤ #C := (hl.2.1 C hC).three_le_card
      have hle_sum : #C ≤ ∑ C' ∈ X.cycles, #C' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hC
      have hE0 : E_rem = ∅ := Finset.card_eq_zero.mp (by omega)
      have hep_eq : X.edgeParts = ex63Tau567 := by
        rw [← Finset.union_sdiff_of_subset htau, show X.edgeParts \ ex63Tau567 = E_rem from rfl,
          hE0, Finset.union_empty]
      have hC_sum4 : ∑ C' ∈ X.cycles, #C' = 4 := by
        have : #E_rem = 0 := by rw [hE0, Finset.card_empty]
        omega
      have hcyc_eq : X.cycles = {C} := by
        by_contra hne
        obtain ⟨C', hC', hCC'⟩ := Finset.exists_mem_ne (Finset.one_lt_card.mpr ⟨C, hC, by
          by_contra hall
          push Not at hall
          exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hC, fun x hx ↦ (hall x hx).symm⟩)⟩) C
        have h3C' := (hl.2.1 C' hC').three_le_card
        have hsub2 : ({C, C'} : Finset (Finset (Sym2 (Finset (Fin 7))))) ⊆ X.cycles := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hC
          · exact (Finset.mem_singleton.mp hx') ▸ hC'
        have hsum2 := Finset.sum_le_sum_of_subset
          (f := fun S : Finset (Sym2 (Finset (Fin 7))) ↦ #S) hsub2
        rw [Finset.sum_pair hCC'.symm] at hsum2
        omega
      have hC4 : #C = 4 := by rw [hcyc_eq, Finset.sum_singleton] at hC_sum4; exact hC_sum4
      have hC_sub : C ⊆ ex63C4 := by
        obtain ⟨c, hc, hCeq⟩ := (isExactCycleSet_iff_exists_simpleCycle ex63Hypergraph C).mp
          (IsExactCycleSet.of_isSubhypergraph hl.1 (hl.2.1 C hC))
        intro p hp
        rw [hCeq, Subsingleton.elim (Classical.decEq (Sym2 (Finset (Fin 7)))) inferInstance,
          Finset.mem_image] at hp
        rcases hp with ⟨q, hq, rfl⟩
        induction q using Sym2.ind with | _ A B =>
          have hmem_cover : ∀ Z ∈ ({A, B} : Finset (unifiedIndex ex63Hypergraph)),
              Z.1 ∈ X.cycleCoverUnion := fun Z hZ ↦
            ElementarySubhypergraph.mem_cycleCoverUnion_iff.mpr ⟨C, hC,
              Sym2.map Subtype.val s(A, B), by
                rw [hCeq,
                  Subsingleton.elim (Classical.decEq (Sym2 (Finset (Fin 7)))) inferInstance]
                exact Finset.mem_image_of_mem _ hq,
              Sym2.mem_toFinset.mp (by
                rcases Finset.mem_insert.mp hZ with rfl | hZB
                · simp
                · rw [Finset.mem_singleton.mp hZB]; simp)⟩
          have hnot_tau : ∀ Z ∈ ({A, B} : Finset (unifiedIndex ex63Hypergraph)),
              Z.1 ∉ ({({4} : Finset (Fin 7)), {5}, {6}, {4, 5}, {4, 6}, {5, 6}} :
                Finset (Finset (Fin 7))) := fun Z hZ hm ↦
            Finset.disjoint_left.mp
              ((Finset.disjoint_biUnion_right _ _ _).mpr fun T hT ↦ hl.2.2.2.2.2.1 T hT)
              (hmem_cover Z hZ) (htau_parts Z.1 hm)
          obtain ⟨iA, hiA⟩ := mem_unifiedIndex_ex63_iff.mp A.2
          obtain ⟨iB, hiB⟩ := mem_unifiedIndex_ex63_iff.mp B.2
          have hA_nt := hnot_tau A (Finset.mem_insert_self _ _)
          have hB_nt := hnot_tau B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hadj := hc.edges_subset_edgeSet hq
          rw [SimpleGraph.mem_edgeSet, assocGraph_adj_iff, partAdj_iff,
            Subsingleton.elim (Classical.decEq (Fin 7)) inferInstance] at hadj
          obtain ⟨edge, _, hinc⟩ := mem_distinctEdges_iff.mp
            (mem_distinctEdges_iff_edgeMult_pos.mpr hadj.2.2.2)
          rw [hiA] at hA_nt hinc hadj; rw [hiB] at hB_nt hinc hadj
          have hiA4 : iA = 0 ∨ iA = 1 ∨ iA = 2 ∨ iA = 3 := by
            fin_cases iA <;> first
              | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
              | exact Or.inr (Or.inr (Or.inl rfl))
              | exact Or.inr (Or.inr (Or.inr rfl))
              | (exfalso; revert hA_nt; decide)
          have hiB4 : iB = 0 ∨ iB = 1 ∨ iB = 2 ∨ iB = 3 := by
            fin_cases iB <;> first
              | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
              | exact Or.inr (Or.inr (Or.inl rfl))
              | exact Or.inr (Or.inr (Or.inr rfl))
              | (exfalso; revert hB_nt; decide)
          have hdisjAB := hadj.2.2.1
          change s(A.1, B.1) ∈ ex63C4
          rw [hiA, hiB]
          rcases hiA4 with rfl | rfl | rfl | rfl <;>
            rcases hiB4 with rfl | rfl | rfl | rfl <;>
            first
              | (simp only [ex63C4, ex63Parts, Finset.mem_insert, Finset.mem_singleton,
                  Sym2.eq_iff]; simp; done)
              | exact absurd hdisjAB (by decide)
              | (exfalso; fin_cases edge <;> (revert hinc; decide))
      have hC_eq : C = ex63C4 := Finset.eq_of_subset_of_card_le hC_sub (by rw [hC4]; decide)
      left
      exact IsElementarySubhypergraph.sub_eq_of_cycles_eq_of_edgeParts_eq ex63_isSimple hX
        ex63Sub1_isElem (by rw [hcyc_eq, hC_eq]; simp [ex63Sub1])
        (by rw [hep_eq]; simp [ex63Sub1])
  · rintro (rfl | rfl | rfl)
    · exact ex63Sub1_isElem
    · exact ex63Sub2_isElem
    · exact ex63Sub3_isElem

/-- **Example 6.3 (`Part1.tex:557`)**: summing the Sachs-type formula over `{ex63Sub1, ex63Sub2,
ex63Sub3}` gives `det(U(H)) = (-1)^{10-1-3} 2^1 + (-1)^{10-0-5} 2^0 + (-1)^{10-0-5} 2^0 = 0` over
any commutative ring `R`. -/
theorem ex63_det_unifiedMatrix (R : Type*) [CommRing R] :
    (unifiedMatrix R ex63Hypergraph).det = 0 := by
  classical
  rw [det_unifiedMatrix_eq_sum_elementarySubhypergraphs R ex63_isSimple, ex63_eIndex,
    ex63_elementarySubhypergraphs_ten]
  have h12 :
      ex63Sub1 ∉ ({ex63Sub2, ex63Sub3} : Finset (ElementarySubhypergraph (Fin 7) (Fin 6))) :=
    fun h ↦ by
      rcases Finset.mem_insert.mp h with h1 | h1
      · have hc := congrArg ElementarySubhypergraph.cycles h1
        simp [ex63Sub1, ex63Sub2] at hc
      · have hc := congrArg ElementarySubhypergraph.cycles (Finset.mem_singleton.mp h1)
        simp [ex63Sub1, ex63Sub3] at hc
  have h23 : ex63Sub2 ≠ ex63Sub3 := fun h ↦ by
    have he := congrArg (fun X ↦ ({{0}, {1}} : Finset (Finset (Fin 7))) ∈ X.edgeParts) h
    revert he; decide
  rw [Finset.sum_insert h12, Finset.sum_pair h23]
  have hc1 : ex63Sub1.cycleCount = 1 := by simp [ElementarySubhypergraph.cycleCount_def, ex63Sub1]
  have he1 : ex63Sub1.edgeCount = 3 := by
    rw [ElementarySubhypergraph.edgeCount_def]; exact (by decide : #ex63Tau567 = 3)
  have hc2 : ex63Sub2.cycleCount = 0 := by simp [ElementarySubhypergraph.cycleCount_def, ex63Sub2]
  have he2 : ex63Sub2.edgeCount = 5 := by
    rw [ElementarySubhypergraph.edgeCount_def]; exact (by decide : #ex63Sub2.edgeParts = 5)
  have hc3 : ex63Sub3.cycleCount = 0 := by simp [ElementarySubhypergraph.cycleCount_def, ex63Sub3]
  have he3 : ex63Sub3.edgeCount = 5 := by
    rw [ElementarySubhypergraph.edgeCount_def]; exact (by decide : #ex63Sub3.edgeParts = 5)
  rw [hc1, he1, hc2, he2, hc3, he3]
  norm_num

end ExamplesSection6

end Papers.arxiv_2411_07214
