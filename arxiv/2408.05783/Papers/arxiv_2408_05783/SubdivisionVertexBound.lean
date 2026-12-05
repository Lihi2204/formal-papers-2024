module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei, Rozhin Zarifian, "Exact double
   domination in subdivision, Mycielskian and middle graphs", arXiv:2408.05783,
   https://arxiv.org/abs/2408.05783v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei and Rozhin Zarifian,
"Exact double domination in subdivision, Mycielskian and middle graphs",
arXiv:2408.05783 (v1), https://arxiv.org/abs/2408.05783v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_05783/README.md.
-/

public import Papers.arxiv_2408_05783.Subdivision

/-!
# Original-Vertex Domination Bound in Subdivision Graphs

Formalization of the original-vertex domination bound $|D \cap V(G)| \le |V(G)| - 1$ for an
exact doubly dominating set $D$ of $S(G)$, together with the equality characterization
$G \in \{P_3, C_3\}$, explicit witnesses on $S(P_3)$ and $S(C_3)$, and the isomorphism
$S(P_5) \cong P_9$ showing $S(P_5)$ admits no exact doubly dominating set, corresponding to
`main.tex`, lines 173 and 178–196, of Ali Behtoei
and Rozhin Zarifian, *Exact double domination in subdivision, Mycielskian and middle graphs*
(arXiv:2408.05783v1).

## Main declarations

- **Original-vertex domination bound and equality characterization** (`Papers.arxiv_2408_05783`):
  - `IsExactDoubleDominatingSet.ncard_subdivision_eq_two_mul_inter_range_inl`,
    `IsExactDoubleDominatingSet.not_mem_subdivision_and_endpoints_mem`,
    `ncard_inter_range_inl_le_of_isExactDoubleDominatingSet_subdivision`,
    `ncard_inter_range_inl_eq_iff_of_isExactDoubleDominatingSet_subdivision`.
- **Concrete witnesses**:
  - `pathGraphThreeSubdivisionDomSet`, `isExactDoubleDominatingSet_subdivision_pathGraph_three`,
    `ncard_pathGraphThreeSubdivisionDomSet_inter_range_inl`, `cycleGraphThreeSubdivisionDomSet`,
    `isExactDoubleDominatingSet_subdivision_cycleGraph_three`,
    `ncard_cycleGraphThreeSubdivisionDomSet_inter_range_inl`,
    `subdivisionPathGraphFiveIsoPathGraphNine`,
    `not_exists_isExactDoubleDominatingSet_subdivision_pathGraph_five`.

## Source correspondence

- `\label{NotV(G)}` (`main.tex`, lines 178–196):
  `ncard_inter_range_inl_le_of_isExactDoubleDominatingSet_subdivision`,
  `ncard_inter_range_inl_eq_iff_of_isExactDoubleDominatingSet_subdivision`,
  `isExactDoubleDominatingSet_subdivision_pathGraph_three`,
  `isExactDoubleDominatingSet_subdivision_cycleGraph_three`.
- Figure 1 (`\label{subdiv-myciels}`, `main.tex`, lines 137–174):
  `subdivisionPathGraphFiveIsoPathGraphNine`,
  `not_exists_isExactDoubleDominatingSet_subdivision_pathGraph_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_05783

open SimpleGraph

section VertexBoundAndWitnesses

variable {V : Type*}

/-- In a finite subdivision graph `subdivision G`, every exact doubly dominating set `D` pairs
original vertices in `D` bijectively with subdivision vertices in `D`, so
`|D| = 2 |D ∩ V(G)|`. -/
lemma IsExactDoubleDominatingSet.ncard_subdivision_eq_two_mul_inter_range_inl [Finite V]
    {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)}
    (hD : IsExactDoubleDominatingSet (subdivision G) D) :
    D.ncard = 2 * (D ∩ Set.range Sum.inl).ncard := by
  classical
  let A : Set (V ⊕ G.edgeSet) := D ∩ Set.range Sum.inl
  let B : Set (V ⊕ G.edgeSet) := D ∩ Set.range Sum.inr
  have hunion : A ∪ B = D := by ext x; cases x <;> simp [A, B]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]; rintro _ ⟨_, v, rfl⟩ ⟨_, e, h⟩; cases h
  have hA_to_B : ∀ a : A, ∃ b : B, (subdivision G).Adj a.1 b.1 := by
    rintro ⟨a, haD, v, rfl⟩; obtain ⟨b, ⟨hbD, hadj⟩, _⟩ := hD.existsUnique_adj_mem haD
    cases b with | inl _ => simp at hadj | inr e => exact ⟨⟨Sum.inr e, hbD, e, rfl⟩, hadj⟩
  have hB_to_A : ∀ b : B, ∃ a : A, (subdivision G).Adj b.1 a.1 := by
    rintro ⟨b, hbD, e, rfl⟩; obtain ⟨a, ⟨haD, hadj⟩, _⟩ := hD.existsUnique_adj_mem hbD
    cases a with | inl v => exact ⟨⟨Sum.inl v, haD, v, rfl⟩, hadj⟩ | inr _ => simp at hadj
  let φ : A ≃ B :=
    { toFun := fun a ↦ (hA_to_B a).choose, invFun := fun b ↦ (hB_to_A b).choose
      left_inv := fun a ↦ by
        obtain ⟨_, _, huniq⟩ := hD.existsUnique_adj_mem ((hA_to_B a).choose.2.1)
        exact Subtype.ext ((huniq _ ⟨(hB_to_A _).choose.2.1, (hB_to_A _).choose_spec⟩).trans
          (huniq a.1 ⟨a.2.1, (hA_to_B a).choose_spec.symm⟩).symm)
      right_inv := fun b ↦ by
        obtain ⟨_, _, huniq⟩ := hD.existsUnique_adj_mem ((hB_to_A b).choose.2.1)
        exact Subtype.ext ((huniq _ ⟨(hA_to_B _).choose.2.1, (hA_to_B _).choose_spec⟩).trans
          (huniq b.1 ⟨b.2.1, (hB_to_A b).choose_spec.symm⟩).symm) }
  have hAB : A.ncard = B.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr φ
  have hcard : D.ncard = A.ncard + B.ncard := by rw [← hunion, Set.ncard_union_eq hdisj]
  change D.ncard = 2 * A.ncard; omega

/-- No exact doubly dominating set `D` of `subdivision G` can contain an edge subdivision vertex
`Sum.inr e` together with both endpoints of `e`. -/
lemma IsExactDoubleDominatingSet.not_mem_subdivision_and_endpoints_mem [Finite V]
    {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)}
    (hD : IsExactDoubleDominatingSet (subdivision G) D)
    {e : G.edgeSet} {a b : V} (he : (e : Sym2 V) = s(a, b))
    (ha : Sum.inl a ∈ D) (hb : Sum.inl b ∈ D) (heD : Sum.inr e ∈ D) : False := by
  have hab : a ≠ b := G.ne_of_adj (by rw [← G.mem_edgeSet, ← he]; exact e.2)
  have htriple : ({Sum.inl a, Sum.inl b, Sum.inr e} : Set (V ⊕ G.edgeSet)) ⊆
      (subdivision G).closedNeighborSet (Sum.inr e) ∩ D := by
    rintro z (rfl | rfl | rfl)
    · exact ⟨Or.inr (by
        rw [mem_neighborSet, subdivision_adj_inr_inl, he]; exact Sym2.mem_mk_left a b), ha⟩
    · exact ⟨Or.inr (by
        rw [mem_neighborSet, subdivision_adj_inr_inl, he]; exact Sym2.mem_mk_right a b), hb⟩
    · exact ⟨self_mem_closedNeighborSet _ _, heD⟩
  have h1 : (Sum.inl a : V ⊕ G.edgeSet) ∉ ({Sum.inl b, Sum.inr e} : Set (V ⊕ G.edgeSet)) := by
    simp [hab]
  have h3 : (3 : ℕ) ≤ 2 := by
    calc (3 : ℕ) = ({Sum.inl a, Sum.inl b, Sum.inr e} : Set (V ⊕ G.edgeSet)).ncard := by
          rw [Set.ncard_insert_of_notMem h1, Set.ncard_pair (by simp)]
      _ ≤ ((subdivision G).closedNeighborSet (Sum.inr e) ∩ D).ncard := Set.ncard_le_ncard htriple
      _ = 2 := hD.ncard_closedNeighborSet_inter _
  omega

/-- Every exact doubly dominating set $D$ of $S(G)$ on a nonempty finite graph $G$ contains at
most $|V(G)| - 1$ original vertices. -/
theorem ncard_inter_range_inl_le_of_isExactDoubleDominatingSet_subdivision [Finite V] [Nonempty V]
    {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)}
    (hD : IsExactDoubleDominatingSet (subdivision G) D) :
    (D ∩ Set.range Sum.inl).ncard ≤ Nat.card V - 1 := by
  have hsub : D ∩ Set.range Sum.inl ⊆ Set.range Sum.inl := Set.inter_subset_right
  have hrange : (Set.range (Sum.inl : V → V ⊕ G.edgeSet)).ncard = Nat.card V :=
    Set.ncard_range_of_injective Sum.inl_injective
  have hle : (D ∩ Set.range Sum.inl).ncard ≤ Nat.card V :=
    (Set.ncard_le_ncard hsub).trans_eq hrange
  have hpos : 0 < Nat.card V := Nat.card_pos
  suffices hne : (D ∩ Set.range Sum.inl).ncard ≠ Nat.card V by omega
  intro heq
  have hinl_sub : Set.range Sum.inl ⊆ D := by
    rw [← Set.eq_of_subset_of_ncard_le hsub (heq.trans hrange.symm).ge]
    exact Set.inter_subset_left
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard₀ := hD.ncard_closedNeighborSet_inter (Sum.inl v₀)
  have hnot_sub : ¬ ((subdivision G).closedNeighborSet (Sum.inl v₀) ∩ D ⊆ {Sum.inl v₀}) := by
    intro hsub₀; have := (Set.ncard_le_ncard hsub₀).trans_eq (Set.ncard_singleton _); omega
  obtain ⟨x, ⟨hxN, hxD⟩, hxne⟩ := Set.not_subset.mp hnot_sub
  cases x with
  | inl u => exact hxN.elim hxne (by simp)
  | inr e =>
    rcases e with ⟨⟨u, w⟩, _⟩
    exact hD.not_mem_subdivision_and_endpoints_mem rfl (hinl_sub ⟨u, rfl⟩) (hinl_sub ⟨w, rfl⟩) hxD

private def pathGraphFiveIsoSubdivision : pathGraph 5 ≃g subdivision (pathGraph 3) where
  toFun
    | 0 => Sum.inl 0 | 1 => Sum.inr ⟨s(0, 1), by simp [pathGraph_adj]⟩
    | 2 => Sum.inl 1 | 3 => Sum.inr ⟨s(1, 2), by simp [pathGraph_adj]⟩ | 4 => Sum.inl 2
  invFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr e =>
      ⟨Sym2.lift ⟨fun a b : Fin 3 ↦ a.val + b.val, fun _ _ ↦ Nat.add_comm _ _⟩ e.1, by
        rcases e with ⟨⟨a, b⟩, hab⟩
        rw [mem_edgeSet, pathGraph_adj] at hab
        change a.val + b.val < 5; omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with i | ⟨⟨a, b⟩, hab⟩
    · fin_cases i <;> rfl
    · rw [mem_edgeSet] at hab
      fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj, Sym2.eq_swap]
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]

private def cycleGraphSixIsoSubdivision : cycleGraph 6 ≃g subdivision (cycleGraph 3) where
  toFun
    | 0 => Sum.inl 0 | 1 => Sum.inr ⟨s(0, 1), by decide⟩ | 2 => Sum.inl 1
    | 3 => Sum.inr ⟨s(1, 2), by decide⟩ | 4 => Sum.inl 2 | 5 => Sum.inr ⟨s(2, 0), by decide⟩
  invFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr e => Sym2.lift ⟨fun a b : Fin 3 ↦ if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1
        else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 3 else 5, by decide⟩ e.1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with i | ⟨⟨a, b⟩, hab⟩
    · fin_cases i <;> rfl
    · rw [mem_edgeSet] at hab; fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Explicit exact doubly dominating set of `subdivision (pathGraph 3)` containing `2 = 3 - 1`
original vertices. -/
def pathGraphThreeSubdivisionDomSet : Set (Fin 3 ⊕ (pathGraph 3).edgeSet) :=
  {Sum.inl 0, Sum.inl 2, Sum.inr ⟨s(0, 1), by simp [pathGraph_adj]⟩,
    Sum.inr ⟨s(1, 2), by simp [pathGraph_adj]⟩}

/-- `pathGraphThreeSubdivisionDomSet` is an exact doubly dominating set of
`subdivision (pathGraph 3)`. -/
theorem isExactDoubleDominatingSet_subdivision_pathGraph_three :
    IsExactDoubleDominatingSet (subdivision (pathGraph 3)) pathGraphThreeSubdivisionDomSet := by
  let S : Set (Fin 5) := {0, 1, 3, 4}
  have hS : IsExactDoubleDominatingSet (pathGraph 5) S := by
    rw [isExactDoubleDominatingSet_iff_exists_pair]; intro v; fin_cases v
    · exact ⟨0, 1, by decide, by ext z; fin_cases z <;> simp [S, pathGraph_adj]⟩
    · exact ⟨0, 1, by decide, by ext z; fin_cases z <;> simp [S, pathGraph_adj]⟩
    · exact ⟨1, 3, by decide, by ext z; fin_cases z <;> simp [S, pathGraph_adj]⟩
    · exact ⟨3, 4, by decide, by ext z; fin_cases z <;> simp [S, pathGraph_adj]⟩
    · exact ⟨3, 4, by decide, by ext z; fin_cases z <;> simp [S, pathGraph_adj]⟩
  have himg : pathGraphThreeSubdivisionDomSet = pathGraphFiveIsoSubdivision '' S := by
    ext x; rcases x with i | ⟨⟨a, b⟩, hab⟩
    · fin_cases i <;> simp [pathGraphThreeSubdivisionDomSet, pathGraphFiveIsoSubdivision, S]
    · rw [mem_edgeSet] at hab; fin_cases a <;> fin_cases b <;>
        simp_all [pathGraphThreeSubdivisionDomSet, pathGraphFiveIsoSubdivision, S,
          pathGraph_adj, Sym2.eq_swap]
  rw [himg]; exact (isExactDoubleDominatingSet_iso_image_iff pathGraphFiveIsoSubdivision S).mpr hS

/-- `pathGraphThreeSubdivisionDomSet` attains the upper bound `Nat.card (Fin 3) - 1 = 2`. -/
theorem ncard_pathGraphThreeSubdivisionDomSet_inter_range_inl :
    (pathGraphThreeSubdivisionDomSet ∩ Set.range Sum.inl).ncard = Nat.card (Fin 3) - 1 := by
  rw [show pathGraphThreeSubdivisionDomSet ∩ Set.range Sum.inl = {Sum.inl 0, Sum.inl 2} by
    ext x; rcases x with i | ⟨⟨a, b⟩, _⟩
    · fin_cases i <;> simp [pathGraphThreeSubdivisionDomSet]
    · simp [pathGraphThreeSubdivisionDomSet], Set.ncard_pair (by simp), Nat.card_fin]

/-- Explicit exact doubly dominating set of `subdivision (cycleGraph 3)` containing `2 = 3 - 1`
original vertices. -/
def cycleGraphThreeSubdivisionDomSet : Set (Fin 3 ⊕ (cycleGraph 3).edgeSet) :=
  {Sum.inl 0, Sum.inl 2, Sum.inr ⟨s(0, 1), by decide⟩, Sum.inr ⟨s(1, 2), by decide⟩}

/-- `cycleGraphThreeSubdivisionDomSet` is an exact doubly dominating set of
`subdivision (cycleGraph 3)`. -/
theorem isExactDoubleDominatingSet_subdivision_cycleGraph_three :
    IsExactDoubleDominatingSet (subdivision (cycleGraph 3)) cycleGraphThreeSubdivisionDomSet := by
  let S : Set (Fin 6) := {0, 1, 3, 4}
  have hS : IsExactDoubleDominatingSet (cycleGraph 6) S := by
    rw [isExactDoubleDominatingSet_iff_exists_pair]; intro v
    have hpair : ∀ (a b : Fin 6), a ≠ b →
        (∀ z : Fin 6, (z = v ∨ (cycleGraph 6).Adj v z) ∧ z ∈ S ↔ z = a ∨ z = b) →
        ∃ a' b', a' ≠ b' ∧ (cycleGraph 6).closedNeighborSet v ∩ S = {a', b'} :=
      fun a b hne h ↦ ⟨a, b, hne, by ext z; exact h z⟩
    fin_cases v
    · exact hpair 0 1 (by decide) (by intro z; fin_cases z <;> decide)
    · exact hpair 0 1 (by decide) (by intro z; fin_cases z <;> decide)
    · exact hpair 1 3 (by decide) (by intro z; fin_cases z <;> decide)
    · exact hpair 3 4 (by decide) (by intro z; fin_cases z <;> decide)
    · exact hpair 3 4 (by decide) (by intro z; fin_cases z <;> decide)
    · exact hpair 4 0 (by decide) (by intro z; fin_cases z <;> decide)
  have himg : cycleGraphThreeSubdivisionDomSet = cycleGraphSixIsoSubdivision '' S := by
    ext x; rcases x with i | ⟨⟨a, b⟩, hab⟩
    · fin_cases i <;> simp [cycleGraphThreeSubdivisionDomSet, cycleGraphSixIsoSubdivision, S]
    · rw [mem_edgeSet] at hab; fin_cases a <;> fin_cases b <;>
        simp_all [cycleGraphThreeSubdivisionDomSet, cycleGraphSixIsoSubdivision, S, Sym2.eq_swap]
  rw [himg]; exact (isExactDoubleDominatingSet_iso_image_iff cycleGraphSixIsoSubdivision S).mpr hS

/-- `cycleGraphThreeSubdivisionDomSet` attains the upper bound `Nat.card (Fin 3) - 1 = 2`. -/
theorem ncard_cycleGraphThreeSubdivisionDomSet_inter_range_inl :
    (cycleGraphThreeSubdivisionDomSet ∩ Set.range Sum.inl).ncard = Nat.card (Fin 3) - 1 := by
  rw [show cycleGraphThreeSubdivisionDomSet ∩ Set.range Sum.inl = {Sum.inl 0, Sum.inl 2} by
    ext x; rcases x with i | ⟨⟨a, b⟩, _⟩
    · fin_cases i <;> simp [cycleGraphThreeSubdivisionDomSet]
    · simp [cycleGraphThreeSubdivisionDomSet], Set.ncard_pair (by simp), Nat.card_fin]

/-- Equality in $|D \cap V(G)| \le |V(G)| - 1$ for an exact doubly dominating set $D$ of $S(G)$
holds if and only if $G \cong P_3$ or $G \cong C_3$. -/
theorem ncard_inter_range_inl_eq_iff_of_isExactDoubleDominatingSet_subdivision
    [Finite V] [Nonempty V] {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)}
    (hD : IsExactDoubleDominatingSet (subdivision G) D) :
    (D ∩ Set.range Sum.inl).ncard = Nat.card V - 1 ↔
      Nonempty (G ≃g pathGraph 3) ∨ Nonempty (G ≃g cycleGraph 3) := by
  constructor
  · intro heq
    have hsub : D ∩ Set.range Sum.inl ⊆ Set.range Sum.inl := Set.inter_subset_right
    have hrange : (Set.range (Sum.inl : V → V ⊕ G.edgeSet)).ncard = Nat.card V :=
      Set.ncard_range_of_injective Sum.inl_injective
    have hpos : 0 < Nat.card V := Nat.card_pos
    have hsdiff_card : (Set.range (Sum.inl : V → V ⊕ G.edgeSet) \ D).ncard = 1 := by
      rw [show Set.range (Sum.inl : V → V ⊕ G.edgeSet) \ D =
          Set.range Sum.inl \ (D ∩ Set.range Sum.inl) by ext x; simp [and_comm],
        Set.ncard_sdiff hsub, hrange, heq]; omega
    obtain ⟨x₁, hx₁_eq⟩ := Set.ncard_eq_one.mp hsdiff_card
    obtain ⟨⟨v₁, rfl⟩, hv₁_notD⟩ : x₁ ∈ Set.range (Sum.inl : V → V ⊕ G.edgeSet) \ D := by
      rw [hx₁_eq]; exact Set.mem_singleton x₁
    have hmem_inl : ∀ v : V, Sum.inl v ∈ D ↔ v ≠ v₁ := fun v ↦
      ⟨fun hv hveq ↦ hv₁_notD (hveq ▸ hv), fun hne ↦ by
        by_contra hnot
        have hmem : (Sum.inl v : V ⊕ G.edgeSet) ∈ Set.range Sum.inl \ D := ⟨⟨v, rfl⟩, hnot⟩
        rw [hx₁_eq, Set.mem_singleton_iff, Sum.inl.injEq] at hmem; exact hne hmem⟩
    obtain ⟨y₁, y₂, hy_ne, hy_set⟩ := hD.exists_adj_of_notMem hv₁_notD
    have hy₁_adj : (subdivision G).Adj (Sum.inl v₁) y₁ :=
      (hy_set ▸ Set.mem_insert y₁ {y₂} : y₁ ∈ _ ∩ D).1
    have hy₂_adj : (subdivision G).Adj (Sum.inl v₁) y₂ :=
      (hy_set ▸ Set.mem_insert_of_mem y₁ rfl : y₂ ∈ _ ∩ D).1
    rcases y₁ with _ | e₁; · simp at hy₁_adj
    rcases y₂ with _ | e₂; · simp at hy₂_adj
    let v₀ : V := Sym2.Mem.other hy₁_adj
    let v₂ : V := Sym2.Mem.other hy₂_adj
    have he₁_spec : s(v₁, v₀) = (e₁ : Sym2 V) := Sym2.other_spec hy₁_adj
    have he₂_spec : s(v₁, v₂) = (e₂ : Sym2 V) := Sym2.other_spec hy₂_adj
    have hadj₀₁ : G.Adj v₀ v₁ :=
      (by rw [← G.mem_edgeSet, he₁_spec]; exact e₁.2 : G.Adj v₁ v₀).symm
    have hadj₁₂ : G.Adj v₁ v₂ := by rw [← G.mem_edgeSet, he₂_spec]; exact e₂.2
    have hv₀₁ : v₀ ≠ v₁ := G.ne_of_adj hadj₀₁
    have hv₁₂ : v₁ ≠ v₂ := G.ne_of_adj hadj₁₂
    have hv₀₂ : v₀ ≠ v₂ := fun h ↦ hy_ne (by congr 1; ext1; rw [← he₁_spec, ← he₂_spec, h])
    have honly_edges : ∀ e : G.edgeSet, Sum.inr e ∈ D → e = e₁ ∨ e = e₂ := by
      intro e heD
      have hv₁_e : v₁ ∈ (e : Sym2 V) := by
        rcases e with ⟨⟨a, b⟩, hab⟩; by_contra hnot_v₁
        exact hD.not_mem_subdivision_and_endpoints_mem rfl
          ((hmem_inl a).mpr fun h ↦ hnot_v₁ (h ▸ Sym2.mem_mk_left a b))
          ((hmem_inl b).mpr fun h ↦ hnot_v₁ (h ▸ Sym2.mem_mk_right a b)) heD
      have hmem : (Sum.inr e : V ⊕ G.edgeSet) ∈
          (subdivision G).neighborSet (Sum.inl v₁) ∩ D := ⟨hv₁_e, heD⟩
      rw [hy_set, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq,
        Sum.inr.injEq] at hmem; exact hmem
    have hV : ∀ v : V, v = v₀ ∨ v = v₁ ∨ v = v₂ := by
      intro v; by_cases hv : v = v₁
      · exact Or.inr (Or.inl hv)
      · obtain ⟨z, ⟨hzD, hadjz⟩, _⟩ := hD.existsUnique_adj_mem ((hmem_inl v).mpr hv)
        rcases z with _ | e; · simp at hadjz
        rcases honly_edges e hzD with rfl | rfl
        · exact (Sym2.mem_iff.mp (he₁_spec ▸ hadjz : v ∈ s(v₁, v₀))).elim
            (fun h ↦ Or.inr (Or.inl h)) Or.inl
        · exact (Sym2.mem_iff.mp (he₂_spec ▸ hadjz : v ∈ s(v₁, v₂))).elim
            (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
    classical
    let φ : Fin 3 ≃ V :=
      { toFun := fun i ↦ if i = 0 then v₀ else if i = 1 then v₁ else v₂
        invFun := fun v ↦ if v = v₀ then 0 else if v = v₁ then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> simp [hv₀₁.symm, hv₀₂.symm, hv₁₂.symm]
        right_inv := fun v ↦ by
          rcases hV v with rfl | rfl | rfl <;> simp [hv₀₁.symm, hv₀₂.symm, hv₁₂.symm] }
    by_cases h02 : G.Adj v₀ v₂
    · refine Or.inr ⟨RelIso.symm ⟨φ, ?_⟩⟩
      intro i j
      obtain ⟨hc01, hc12, hc02⟩ : (cycleGraph 3).Adj 0 1 ∧ (cycleGraph 3).Adj 1 2 ∧
          (cycleGraph 3).Adj 0 2 := by decide
      fin_cases i <;> fin_cases j <;>
        simp [φ, hc01, hc01.symm, hc12, hc12.symm, hc02, hc02.symm,
          hadj₀₁, hadj₀₁.symm, hadj₁₂, hadj₁₂.symm, h02, h02.symm]
    · refine Or.inl ⟨RelIso.symm ⟨φ, ?_⟩⟩
      intro i j
      obtain ⟨hp01, hp12, hp02⟩ : (pathGraph 3).Adj 0 1 ∧ (pathGraph 3).Adj 1 2 ∧
          ¬ (pathGraph 3).Adj 0 2 := by decide
      fin_cases i <;> fin_cases j <;>
        simp [φ, hp01, hp01.symm, hp12, hp12.symm, hp02, mt Adj.symm hp02,
          hadj₀₁, hadj₀₁.symm, hadj₁₂, hadj₁₂.symm, h02, mt Adj.symm h02]
  · rintro (h | h)
    · obtain ⟨f⟩ := h
      have hcardV : Nat.card V = 3 := by simpa [Nat.card_fin] using Nat.card_congr f.toEquiv
      let e := (subdivisionIso f).trans pathGraphFiveIsoSubdivision.symm
      have hmul := three_mul_ncard_of_isExactDoubleDominatingSet_pathGraph (by decide : 1 ≤ 5)
        ((isExactDoubleDominatingSet_iso_image_iff e D).mpr hD)
      rw [Set.ncard_image_of_injective _ e.injective,
        hD.ncard_subdivision_eq_two_mul_inter_range_inl] at hmul; omega
    · obtain ⟨f⟩ := h
      have hcardV : Nat.card V = 3 := by simpa [Nat.card_fin] using Nat.card_congr f.toEquiv
      let e := (subdivisionIso f).trans cycleGraphSixIsoSubdivision.symm
      have hmul := three_mul_ncard_of_isExactDoubleDominatingSet_cycleGraph (by decide : 3 ≤ 6)
        ((isExactDoubleDominatingSet_iso_image_iff e D).mpr hD)
      rw [Set.ncard_image_of_injective _ e.injective,
        hD.ncard_subdivision_eq_two_mul_inter_range_inl] at hmul; omega

/-- Graph isomorphism `subdivision (pathGraph 5) ≃g pathGraph 9`. -/
def subdivisionPathGraphFiveIsoPathGraphNine :
    subdivision (pathGraph 5) ≃g pathGraph 9 where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr e =>
      ⟨Sym2.lift ⟨fun a b : Fin 5 ↦ a.val + b.val, fun _ _ ↦ Nat.add_comm _ _⟩ e.1, by
        rcases e with ⟨⟨a, b⟩, hab⟩
        rw [mem_edgeSet, pathGraph_adj] at hab
        change a.val + b.val < 9; omega⟩
  invFun
    | 0 => Sum.inl 0 | 1 => Sum.inr ⟨s(0, 1), by simp [pathGraph_adj]⟩
    | 2 => Sum.inl 1 | 3 => Sum.inr ⟨s(1, 2), by simp [pathGraph_adj]⟩
    | 4 => Sum.inl 2 | 5 => Sum.inr ⟨s(2, 3), by simp [pathGraph_adj]⟩
    | 6 => Sum.inl 3 | 7 => Sum.inr ⟨s(3, 4), by simp [pathGraph_adj]⟩ | 8 => Sum.inl 4
  left_inv x := by
    rcases x with i | ⟨⟨a, b⟩, hab⟩
    · fin_cases i <;> rfl
    · rw [mem_edgeSet] at hab
      fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj, Sym2.eq_swap]
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    have hlift : ∀ (a b : Fin 5),
        Sym2.lift ⟨fun u v : Fin 5 ↦ u.val + v.val, fun _ _ ↦ Nat.add_comm _ _⟩ s(a, b) =
          a.val + b.val := fun _ _ ↦ rfl
    rcases x with i | ⟨⟨a, b⟩, hab⟩ <;> rcases y with j | ⟨⟨c, d⟩, hcd⟩
    · simp only [Equiv.coe_fn_mk, subdivision_adj_inl_inl, pathGraph_adj, iff_false]
      rintro (h | h) <;> omega
    · rw [mem_edgeSet, pathGraph_adj] at hcd
      simp only [Equiv.coe_fn_mk, subdivision_adj_inl_inr, Sym2.mem_iff, Fin.ext_iff,
        pathGraph_adj, hlift]; omega
    · rw [mem_edgeSet, pathGraph_adj] at hab
      simp only [Equiv.coe_fn_mk, subdivision_adj_inr_inl, Sym2.mem_iff, Fin.ext_iff,
        pathGraph_adj, hlift]; omega
    · rw [mem_edgeSet, pathGraph_adj] at hab hcd
      simp only [Equiv.coe_fn_mk, subdivision_adj_inr_inr, pathGraph_adj, hlift, iff_false]
      rintro (h | h) <;> omega

/-- The subdivision graph $S(P_5) \cong P_9$ admits no exact doubly dominating set. -/
theorem not_exists_isExactDoubleDominatingSet_subdivision_pathGraph_five :
    ¬ ∃ D, IsExactDoubleDominatingSet (subdivision (pathGraph 5)) D := by
  rw [exists_isExactDoubleDominatingSet_iso_iff subdivisionPathGraphFiveIsoPathGraphNine,
    exists_isExactDoubleDominatingSet_pathGraph_iff (by decide : 1 ≤ 9)]
  decide

end VertexBoundAndWitnesses

end Papers.arxiv_2408_05783
