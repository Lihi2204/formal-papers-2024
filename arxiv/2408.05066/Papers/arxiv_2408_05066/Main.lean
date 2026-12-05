module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "A note on
   semi-transitivity of Mycielski graphs", arXiv:2408.05066, https://arxiv.org/abs/2408.05066.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05066.OddCycleMycielski
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Classification of Semi-Transitive Mycielski Graphs and Figure 1 Witnesses

Completes the formalization of Kitaev and Pyatkin's note *"A note on semi-transitivity of
Mycielski graphs"* (`arXiv:2408.05066`) under standard Lean axioms:

1. **Main classification theorem (`isSemiTransitive_mycielski_iff`) and confirmation of Hameed's
   conjecture (`HameedConjecture`, `hameedConjecture`)**: for every simple graph `G` on an
   arbitrary (possibly empty or infinite) vertex type `V`, `mycielski G` is semi-transitive if and
   only if `G` is bipartite.
2. **Extended Mycielski classification (`isSemiTransitive_extMycielski_iff`)**: alternative proof of
   Hameed's classification of semi-transitive extended Mycielski graphs `extMycielski G` via the
   shared odd-cycle theorem `not_isSemiTransitive_extMycielski_cycleGraph_odd`.
3. **Comparability Mycielski dichotomy (`isSemiTransitive_mycielski_iff_of_isComparability`,
   `isSemiTransitive_mycielski_iff_cliqueFree_three_of_isComparability`)**: specialization to
   comparability graphs via the triangle-free comparability dichotomy.
4. **Figure 1 (`grotzschGraph`, `extMycielskiCycleFive`) and separation witnesses**: explicit
   formalization of the Grötzsch graph `μ(C₅)` and extended Mycielskian `μ'(C₅)` (`11` vertices,
   `20` vs `30` edges, triangle-freeness vs triangles, non-semi-transitivity), together with
   non-vacuity and separation witnesses (`C₄`, `C₅`, `K₃`, and a minimal `4`-vertex shortcut).

## Main declarations

- `isSemiTransitive_mycielski_iff`, `HameedConjecture`, `hameedConjecture`
- `isSemiTransitive_extMycielski_iff`, `isSemiTransitive_mycielski_iff_of_isComparability`,
  `isSemiTransitive_mycielski_iff_cliqueFree_three_of_isComparability`
- `grotzschGraph`, `extMycielskiCycleFive`, `grotzschGraph_lt_extMycielskiCycleFive`,
  `grotzschGraph_edgeSet_ncard`, `extMycielskiCycleFive_edgeSet_ncard`,
  `grotzschGraph_cliqueFree_three`, `not_cliqueFree_three_extMycielskiCycleFive`,
  `not_isSemiTransitive_grotzschGraph`, `not_isSemiTransitive_extMycielskiCycleFive`
- `isSemiTransitive_mycielski_cycleGraph_four`, `isSemiTransitive_cycleGraph_five`,
  `not_isComparability_cycleGraph_five`, `isComparability_top_fin_three`,
  `shortcutWitnessFinFour`, `isShortcut_shortcutWitnessFinFour`

## Source correspondence

- `main.tex` (`arXiv:2408.05066`):
  - Section 1.1, lines 72–163 (Figure 1, `\label{Mycielski}`): `grotzschGraph`,
    `extMycielskiCycleFive`, `grotzschGraph_card_vertices`, `grotzschGraph_edgeSet_ncard`,
    `extMycielskiCycleFive_edgeSet_ncard`, `grotzschGraph_lt_extMycielskiCycleFive`,
    `grotzschGraph_cliqueFree_three`, `not_cliqueFree_three_extMycielskiCycleFive`,
    `not_isSemiTransitive_grotzschGraph`, `not_isSemiTransitive_extMycielskiCycleFive`.
  - Section 1.1, line 183 (Theorem 2, `\label{Hameed-thm}`):
    `isSemiTransitive_extMycielski_iff`.
  - Section 1.1, line 187 (Theorem 3, `\label{comp-myc-thm}`):
    `isSemiTransitive_mycielski_iff_of_isComparability`,
    `isSemiTransitive_mycielski_iff_cliqueFree_three_of_isComparability`.
  - Section 1.1, line 190 (Conjecture 1, `\label{conj}`): `HameedConjecture`,
    `hameedConjecture`.
  - Section 2, lines 230–235 (Theorem 6, `\label{main-thm}`): `isSemiTransitive_mycielski_iff`.
-/

public section

namespace Papers.arxiv_2408_05066

open Function

section MainTheorems

universe u

/-- **Main classification theorem**: the Mycielski graph `mycielski G` of a simple graph `G`
on an arbitrary vertex type `V` is semi-transitive if and only if `G` is bipartite. -/
theorem isSemiTransitive_mycielski_iff {V : Type*} (G : SimpleGraph V) :
    IsSemiTransitive (mycielski G) ↔ G.IsBipartite := by
  constructor
  · intro hst
    by_contra hnb
    obtain ⟨k, hk, ⟨f⟩⟩ := exists_mycielski_cycleGraph_odd_embedding_of_not_isBipartite hnb
    exact not_isSemiTransitive_mycielski_cycleGraph_odd k hk (hst.of_embedding f)
  · exact isBipartite_isSemiTransitive_mycielski

/-- **Hameed's conjecture**: for every simple graph `G` (on vertex type `V : Type u`),
the Mycielski graph `mycielski G` is semi-transitive if and only if `G` is bipartite. -/
def HameedConjecture : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V), IsSemiTransitive (mycielski G) ↔ G.IsBipartite

/-- Definitional unfolding of `HameedConjecture`. -/
lemma hameedConjecture_def :
    HameedConjecture.{u} =
      ∀ {V : Type u} (G : SimpleGraph V), IsSemiTransitive (mycielski G) ↔ G.IsBipartite := by
  rfl

/-- Characterization of `HameedConjecture`. -/
@[grind =] theorem hameedConjecture_iff :
    HameedConjecture.{u} ↔
      ∀ {V : Type u} (G : SimpleGraph V), IsSemiTransitive (mycielski G) ↔ G.IsBipartite := .rfl

/-- **Resolution of Hameed's conjecture**: `HameedConjecture` holds unconditionally in every
universe `u`. -/
theorem hameedConjecture : HameedConjecture.{u} :=
  fun G ↦ isSemiTransitive_mycielski_iff G

/-- **Classification of semi-transitive extended Mycielski graphs** (Hameed): for every simple
graph `G` on an arbitrary vertex type `V`, `extMycielski G` is semi-transitive if and only if
`G` is bipartite, proved via `not_isSemiTransitive_extMycielski_cycleGraph_odd`. -/
theorem isSemiTransitive_extMycielski_iff {V : Type*} (G : SimpleGraph V) :
    IsSemiTransitive (extMycielski G) ↔ G.IsBipartite := by
  constructor
  · intro hst
    by_contra hnb
    obtain ⟨k, hk, ⟨f⟩⟩ := exists_extMycielski_cycleGraph_odd_embedding_of_not_isBipartite hnb
    exact not_isSemiTransitive_extMycielski_cycleGraph_odd k hk (hst.of_embedding f)
  · exact isBipartite_isSemiTransitive_extMycielski

/-- **Hameed's comparability Mycielski theorem**: if `G` is a comparability graph, then
`mycielski G` is semi-transitive if and only if `G` is bipartite (proved via the triangle-free
comparability dichotomy and non-semi-transitivity of `mycielski (cycleGraph 3)`). -/
theorem isSemiTransitive_mycielski_iff_of_isComparability {V : Type*} {G : SimpleGraph V}
    (hG : IsComparability G) :
    IsSemiTransitive (mycielski G) ↔ G.IsBipartite := by
  constructor
  · intro hst
    refine hG.isBipartite_iff_cliqueFree_three.mpr fun s hs ↦ ?_
    classical
    obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs.2
    have ha : a ∈ s := hs_eq ▸ by simp
    have hb : b ∈ s := hs_eq ▸ by simp
    have hc : c ∈ s := hs_eq ▸ by simp
    have h1 : G.Adj a b := hs.1 ha hb hab
    have h2 : G.Adj a c := hs.1 ha hc hac
    have h3 : G.Adj b c := hs.1 hb hc hbc
    let f : SimpleGraph.cycleGraph 3 ↪g G :=
      { toFun := ![a, b, c]
        inj' := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all
        map_rel_iff' := by
          intro i j
          change G.Adj (![a, b, c] i) (![a, b, c] j) ↔ (SimpleGraph.cycleGraph 3).Adj i j
          rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj]
          fin_cases i <;> fin_cases j <;>
            first
            | exact iff_of_false (G.loopless.irrefl _) (by decide)
            | exact iff_of_true h1 (by decide)
            | exact iff_of_true h1.symm (by decide)
            | exact iff_of_true h2 (by decide)
            | exact iff_of_true h2.symm (by decide)
            | exact iff_of_true h3 (by decide)
            | exact iff_of_true h3.symm (by decide) }
    exact not_isSemiTransitive_mycielski_cycleGraph_odd 1 le_rfl
      (hst.of_embedding (mycielskiMap f))
  · exact isBipartite_isSemiTransitive_mycielski

/-- For a comparability graph `G`, `mycielski G` is semi-transitive if and only if `G` is
triangle-free. -/
theorem isSemiTransitive_mycielski_iff_cliqueFree_three_of_isComparability {V : Type*}
    {G : SimpleGraph V} (hG : IsComparability G) :
    IsSemiTransitive (mycielski G) ↔ G.CliqueFree 3 :=
  (isSemiTransitive_mycielski_iff_of_isComparability hG).trans
    hG.isBipartite_iff_cliqueFree_three

end MainTheorems

section FigureOneAndWitnesses

/-- The Grötzsch graph `μ(C₅)` displayed on the left of Figure 1. -/
def grotzschGraph : SimpleGraph (Fin 5 ⊕ Fin 5 ⊕ Unit) :=
  mycielski (SimpleGraph.cycleGraph 5)

/-- Definitional unfolding of `grotzschGraph`. -/
lemma grotzschGraph_def :
    grotzschGraph = mycielski (SimpleGraph.cycleGraph 5) := by rfl

/-- The extended Mycielski graph `μ'(C₅)` displayed on the right of Figure 1. -/
def extMycielskiCycleFive : SimpleGraph (Fin 5 ⊕ Fin 5 ⊕ Unit) :=
  extMycielski (SimpleGraph.cycleGraph 5)

/-- Definitional unfolding of `extMycielskiCycleFive`. -/
lemma extMycielskiCycleFive_def :
    extMycielskiCycleFive = extMycielski (SimpleGraph.cycleGraph 5) := by rfl

/-- Both Figure 1 graphs have `11` vertices (`5` cycle vertices, `5` shadows, and `1` apex). -/
theorem grotzschGraph_card_vertices :
    Fintype.card (Fin 5 ⊕ Fin 5 ⊕ Unit) = 11 := by decide

/-- `grotzschGraph` is a spanning subgraph of `extMycielskiCycleFive`. -/
theorem grotzschGraph_le_extMycielskiCycleFive :
    grotzschGraph ≤ extMycielskiCycleFive :=
  mycielski_le_extMycielski (SimpleGraph.cycleGraph 5)

/-- `grotzschGraph` is a proper spanning subgraph of `extMycielskiCycleFive`. -/
theorem grotzschGraph_lt_extMycielskiCycleFive :
    grotzschGraph < extMycielskiCycleFive := by
  refine lt_of_le_of_ne grotzschGraph_le_extMycielskiCycleFive fun heq ↦ ?_
  have hadj : extMycielskiCycleFive.Adj (.inl 0) (.inr (.inl 2)) := by
    rw [extMycielskiCycleFive_def, extMycielski_adj_inl_inr_inl]
    decide
  rw [← heq, grotzschGraph_def, mycielski_adj_inl_inr_inl, SimpleGraph.cycleGraph_adj] at hadj
  revert hadj
  decide

private lemma grotzschGraph_degree_eq [DecidableRel grotzschGraph.Adj]
    (x : Fin 5 ⊕ Fin 5 ⊕ Unit) :
    grotzschGraph.degree x = match x with
      | .inl _ => 4
      | .inr (.inl _) => 3
      | .inr (.inr _) => 5 := by
  have hdeg : ∀ S : Finset (Fin 5 ⊕ Fin 5 ⊕ Unit),
      (∀ y, grotzschGraph.Adj x y ↔ y ∈ S) → grotzschGraph.degree x = S.card := by
    intro S hS
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext y
    rw [SimpleGraph.mem_neighborFinset, hS]
  rcases x with u | u | ux
  · refine (hdeg { .inl (u - 1), .inl (u + 1), .inr (.inl (u - 1)), .inr (.inl (u + 1)) } ?_).trans
      ?_
    · rintro (v | v | vy)
      · rw [grotzschGraph_def, mycielski_adj_inl_inl, SimpleGraph.cycleGraph_adj]
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
        fin_cases u <;> fin_cases v <;> decide
      · rw [grotzschGraph_def, mycielski_adj_inl_inr_inl, SimpleGraph.cycleGraph_adj]
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
          Sum.inl.injEq, false_or]
        fin_cases u <;> fin_cases v <;> decide
      · cases vy
        simp [grotzschGraph_def]
    · fin_cases u <;> decide
  · refine (hdeg { .inl (u - 1), .inl (u + 1), .inr (.inr ()) } ?_).trans ?_
    · rintro (v | v | vy)
      · rw [grotzschGraph_def, mycielski_adj_inr_inl_inl, SimpleGraph.cycleGraph_adj]
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
        fin_cases u <;> fin_cases v <;> decide
      · simp [grotzschGraph_def]
      · cases vy
        simp [grotzschGraph_def]
    · fin_cases u <;> decide
  · cases ux
    refine (hdeg (Finset.univ.image (fun v : Fin 5 ↦ .inr (.inl v))) ?_).trans ?_
    · rintro (v | v | vy)
      · simp [grotzschGraph_def]
      · simp [grotzschGraph_def]
      · cases vy
        simp [grotzschGraph_def]
    · rw [Finset.card_image_of_injective Finset.univ
        (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)), Finset.card_fin]

/-- The Grötzsch graph `μ(C₅)` has `20` edges. -/
theorem grotzschGraph_edgeSet_ncard :
    grotzschGraph.edgeSet.ncard = 20 := by
  classical
  have hsum := grotzschGraph.sum_degrees_eq_twice_card_edges
  have h40 : ∑ x : Fin 5 ⊕ Fin 5 ⊕ Unit, grotzschGraph.degree x = 40 := by
    simp only [grotzschGraph_degree_eq, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_unit, smul_eq_mul]
    decide
  rw [Set.ncard_eq_toFinset_card' grotzschGraph.edgeSet]
  change grotzschGraph.edgeFinset.card = 20
  omega

private lemma extMycielskiCycleFive_degree_eq [DecidableRel extMycielskiCycleFive.Adj]
    (x : Fin 5 ⊕ Fin 5 ⊕ Unit) :
    extMycielskiCycleFive.degree x = match x with
      | .inl _ => 6
      | .inr (.inl _) => 5
      | .inr (.inr _) => 5 := by
  have hdeg : ∀ S : Finset (Fin 5 ⊕ Fin 5 ⊕ Unit),
      (∀ y, extMycielskiCycleFive.Adj x y ↔ y ∈ S) → extMycielskiCycleFive.degree x = S.card := by
    intro S hS
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext y
    rw [SimpleGraph.mem_neighborFinset, hS]
  rcases x with u | u | ux
  · let S : Finset (Fin 5 ⊕ Fin 5 ⊕ Unit) :=
      insert (.inl (u - 1)) (insert (.inl (u + 1))
        ((Finset.univ.erase u).image (fun v : Fin 5 ↦ .inr (.inl v))))
    refine (hdeg S ?_).trans ?_
    · rintro (v | v | vy)
      · rw [extMycielskiCycleFive_def, extMycielski_adj_inl_inl, SimpleGraph.cycleGraph_adj]
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
          and_true, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
        fin_cases u <;> fin_cases v <;> decide
      · rw [extMycielskiCycleFive_def, extMycielski_adj_inl_inr_inl]
        simp only [S, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true, Sum.inr.injEq, Sum.inl.injEq, exists_eq_right, false_or]
        exact ne_comm
      · cases vy
        simp [S, extMycielskiCycleFive_def]
    · have h1 : (.inl (u - 1) : Fin 5 ⊕ Fin 5 ⊕ Unit) ∉ insert (.inl (u + 1))
          ((Finset.univ.erase u).image (fun v : Fin 5 ↦ .inr (.inl v))) := by
        simp only [Finset.mem_insert, Sum.inl.injEq, Finset.mem_image, reduceCtorEq, and_false,
          exists_false, or_false]
        fin_cases u <;> decide
      have h2 : (.inl (u + 1) : Fin 5 ⊕ Fin 5 ⊕ Unit) ∉
          ((Finset.univ.erase u).image (fun v : Fin 5 ↦ .inr (.inl v))) := by
        simp
      have h3 : ((Finset.univ.erase u).image (fun v : Fin 5 ↦
          (.inr (.inl v) : Fin 5 ⊕ Fin 5 ⊕ Unit))).card = 4 := by
        rw [Finset.card_image_of_injective (Finset.univ.erase u)
          (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      simp only [S, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, h3]
  · let S : Finset (Fin 5 ⊕ Fin 5 ⊕ Unit) :=
      insert (.inr (.inr ())) ((Finset.univ.erase u).image (fun v : Fin 5 ↦ .inl v))
    refine (hdeg S ?_).trans ?_
    · rintro (v | v | vy)
      · rw [extMycielskiCycleFive_def, extMycielski_adj_inr_inl_inl]
        simp only [S, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true, Sum.inl.injEq, exists_eq_right, false_or]
        exact ne_comm
      · simp [S, extMycielskiCycleFive_def]
      · cases vy
        simp [S, extMycielskiCycleFive_def]
    · have h1 : (.inr (.inr ()) : Fin 5 ⊕ Fin 5 ⊕ Unit) ∉
          ((Finset.univ.erase u).image (fun v : Fin 5 ↦ .inl v)) := by
        simp
      have h2 : ((Finset.univ.erase u).image (fun v : Fin 5 ↦
          (.inl v : Fin 5 ⊕ Fin 5 ⊕ Unit))).card = 4 := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      simp only [S, Finset.card_insert_of_notMem h1, h2]
  · cases ux
    refine (hdeg (Finset.univ.image (fun v : Fin 5 ↦ .inr (.inl v))) ?_).trans ?_
    · rintro (v | v | vy)
      · simp [extMycielskiCycleFive_def]
      · simp [extMycielskiCycleFive_def]
      · cases vy
        simp [extMycielskiCycleFive_def]
    · rw [Finset.card_image_of_injective Finset.univ
        (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)), Finset.card_fin]

/-- The extended Mycielski graph `μ'(C₅)` has `30` edges. -/
theorem extMycielskiCycleFive_edgeSet_ncard :
    extMycielskiCycleFive.edgeSet.ncard = 30 := by
  classical
  have hsum := extMycielskiCycleFive.sum_degrees_eq_twice_card_edges
  have h60 : ∑ x : Fin 5 ⊕ Fin 5 ⊕ Unit, extMycielskiCycleFive.degree x = 60 := by
    simp only [extMycielskiCycleFive_degree_eq, Fintype.sum_sum_type, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_unit, smul_eq_mul]
    decide
  rw [Set.ncard_eq_toFinset_card' extMycielskiCycleFive.edgeSet]
  change extMycielskiCycleFive.edgeFinset.card = 30
  omega

/-- `C₅` is triangle-free. -/
theorem cycleGraph_five_cliqueFree_three :
    (SimpleGraph.cycleGraph 5).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs.2
  have ha : a ∈ s := hs_eq ▸ by simp
  have hb : b ∈ s := hs_eq ▸ by simp
  have hc : c ∈ s := hs_eq ▸ by simp
  have h1 := hs.1 ha hb hab
  have h2 := hs.1 ha hc hac
  have h3 := hs.1 hb hc hbc
  rw [SimpleGraph.cycleGraph_adj] at h1 h2 h3
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact hab rfl
    | exact hac rfl
    | exact hbc rfl
    | exact absurd h1 (by decide)
    | exact absurd h2 (by decide)
    | exact absurd h3 (by decide)

/-- The Grötzsch graph `μ(C₅)` is triangle-free. -/
theorem grotzschGraph_cliqueFree_three : grotzschGraph.CliqueFree 3 :=
  (cliqueFree_three_mycielski_iff (SimpleGraph.cycleGraph 5)).mpr
    cycleGraph_five_cliqueFree_three

/-- Unlike `μ(C₅)`, the extended Mycielski graph `μ'(C₅)` contains a triangle
`{0, 1, 2'}`. -/
theorem not_cliqueFree_three_extMycielskiCycleFive :
    ¬ extMycielskiCycleFive.CliqueFree 3 := by
  intro hcf
  let s : Finset (Fin 5 ⊕ Fin 5 ⊕ Unit) := {.inl 0, .inl 1, .inr (.inl 2)}
  refine hcf s ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · rw [extMycielskiCycleFive_def, extMycielski_adj_inl_inl, SimpleGraph.cycleGraph_adj]
      decide
    · rw [extMycielskiCycleFive_def, extMycielski_adj_inl_inr_inl]
      decide
    · rw [extMycielskiCycleFive_def, extMycielski_adj_inl_inl, SimpleGraph.cycleGraph_adj]
      decide
    · exact (hxy rfl).elim
    · rw [extMycielskiCycleFive_def, extMycielski_adj_inl_inr_inl]
      decide
    · rw [extMycielskiCycleFive_def, extMycielski_adj_inr_inl_inl]
      decide
    · rw [extMycielskiCycleFive_def, extMycielski_adj_inr_inl_inl]
      decide
    · exact (hxy rfl).elim
  · decide

/-- Neither Figure 1 graph is semi-transitive: `μ(C₅)` is not semi-transitive. -/
theorem not_isSemiTransitive_grotzschGraph : ¬ IsSemiTransitive grotzschGraph :=
  not_isSemiTransitive_mycielski_cycleGraph_odd 2 (by decide)

/-- Neither Figure 1 graph is semi-transitive: `μ'(C₅)` is not semi-transitive. -/
theorem not_isSemiTransitive_extMycielskiCycleFive :
    ¬ IsSemiTransitive extMycielskiCycleFive :=
  not_isSemiTransitive_extMycielski_cycleGraph_odd 2 (by decide)

/-- Positive non-vacuity witness: `C₄` is a non-empty, non-trivial bipartite graph. -/
theorem isBipartite_cycleGraph_four : (SimpleGraph.cycleGraph 4).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun i : Fin 4 ↦ if i.val % 2 = 0 then 0 else 1) ?_⟩
  intro u v huv
  rw [SimpleGraph.cycleGraph_adj] at huv
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd huv (by decide)
    | decide

/-- `μ(C₄)` is semi-transitive, jointly witnessing the bipartite case of
`isSemiTransitive_mycielski_iff` on a non-tree, non-empty graph. -/
theorem isSemiTransitive_mycielski_cycleGraph_four :
    IsSemiTransitive (mycielski (SimpleGraph.cycleGraph 4)) :=
  (isSemiTransitive_mycielski_iff (SimpleGraph.cycleGraph 4)).mpr isBipartite_cycleGraph_four

/-- `μ'(C₄)` is semi-transitive. -/
theorem isSemiTransitive_extMycielski_cycleGraph_four :
    IsSemiTransitive (extMycielski (SimpleGraph.cycleGraph 4)) :=
  (isSemiTransitive_extMycielski_iff (SimpleGraph.cycleGraph 4)).mpr isBipartite_cycleGraph_four

/-- Separation witness: `C₅` is `3`-colorable and hence semi-transitive. -/
theorem isSemiTransitive_cycleGraph_five :
    IsSemiTransitive (SimpleGraph.cycleGraph 5) := by
  refine colorable_isSemiTransitive_three ⟨SimpleGraph.Coloring.mk
    ![0, 1, 0, 1, 2] ?_⟩
  intro u v huv
  rw [SimpleGraph.cycleGraph_adj] at huv
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd huv (by decide)
    | decide

/-- Separation witness: `C₅` is not bipartite. -/
theorem not_isBipartite_cycleGraph_five :
    ¬ (SimpleGraph.cycleGraph 5).IsBipartite := by
  intro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have h12 : c 1 ≠ c 2 := c.valid (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have h23 : c 2 ≠ c 3 := c.valid (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have h34 : c 3 ≠ c 4 := c.valid (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have h40 : c 4 ≠ c 0 := c.valid (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have hb : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rcases hb (c 0) with h0 | h0 <;> rcases hb (c 1) with h1 | h1 <;>
    rcases hb (c 2) with h2 | h2 <;> rcases hb (c 3) with h3 | h3 <;>
    rcases hb (c 4) with h4 | h4 <;> simp_all

/-- Separation witness: `C₅` is semi-transitive yet not a comparability graph. -/
theorem not_isComparability_cycleGraph_five :
    ¬ IsComparability (SimpleGraph.cycleGraph 5) :=
  fun hc ↦ not_isBipartite_cycleGraph_five
    (hc.isBipartite_iff_cliqueFree_three.mpr cycleGraph_five_cliqueFree_three)

/-- Separation witness: the complete graph `K₃` is a comparability graph (hence semi-transitive),
yet not bipartite. -/
theorem isComparability_top_fin_three :
    IsComparability (⊤ : SimpleGraph (Fin 3)) := by
  rw [isComparability_iff]
  refine ⟨⟨fun i j : Fin 3 ↦ i < j⟩, ?_, ?_⟩
  · refine Digraph.isOrientationOf_iff.mpr ⟨Digraph.isOriented_iff.mpr fun _ _ h1 h2 ↦
      lt_asymm h1 h2, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_or_gt_of_ne h⟩⟩
  · rw [isTransitiveDigraph_iff]
    exact fun _ _ _ h1 h2 ↦ h1.trans h2

/-- On `K₃`, `extMycielski` and `mycielski` coincide and fail to be semi-transitive. -/
theorem not_isSemiTransitive_mycielski_top_fin_three :
    extMycielski (⊤ : SimpleGraph (Fin 3)) = mycielski (⊤ : SimpleGraph (Fin 3)) ∧
      ¬ IsSemiTransitive (mycielski (⊤ : SimpleGraph (Fin 3))) := by
  refine ⟨extMycielski_top, ?_⟩
  rw [← SimpleGraph.cycleGraph_three_eq_top]
  exact not_isSemiTransitive_mycielski_cycleGraph_odd 1 le_rfl

/-- Concrete `4`-vertex acyclic non-transitive digraph `0 → 1 → 2 → 3` with shortcutting arc
`0 → 3` (and no `0 → 2` or `1 → 3`), witnessing non-vacuity and sharpness of `IsShortcut`. -/
def shortcutWitnessFinFour : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)

/-- Definitional unfolding of `shortcutWitnessFinFour`. -/
lemma shortcutWitnessFinFour_def :
    shortcutWitnessFinFour =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)⟩ := by
  rfl

/-- Adjacency characterization for `shortcutWitnessFinFour`. -/
@[simp, grind =] theorem shortcutWitnessFinFour_adj (u v : Fin 4) :
    shortcutWitnessFinFour.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3) := .rfl

/-- `shortcutWitnessFinFour` is acyclic and its full vertex set forms a `4`-vertex shortcut,
so `shortcutWitnessFinFour` is not semi-transitive. -/
theorem isShortcut_shortcutWitnessFinFour :
    shortcutWitnessFinFour.IsAcyclic ∧
      IsShortcut shortcutWitnessFinFour Finset.univ ∧
      ¬ IsSemiTransitiveDigraph shortcutWitnessFinFour := by
  have hlt : ∀ {u v : Fin 4}, Relation.TransGen shortcutWitnessFinFour.Adj u v → u < v := by
    intro u v huv
    induction huv with
    | single hadj =>
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hadj ih =>
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hacyc : shortcutWitnessFinFour.IsAcyclic :=
    Digraph.isAcyclic_iff.mpr fun v hv ↦ lt_irrefl v (hlt hv)
  have hntrans : ¬ IsTransitiveDigraph
      (shortcutWitnessFinFour.induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))) :=
    fun ht ↦ by
      let u0 : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := ⟨0, by simp⟩
      let u1 : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := ⟨1, by simp⟩
      let u2 : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := ⟨2, by simp⟩
      have h02 := ht.adj
        (Digraph.induce_adj.mpr (by simp [u0, u1] : shortcutWitnessFinFour.Adj u0.1 u1.1))
        (Digraph.induce_adj.mpr (by simp [u1, u2] : shortcutWitnessFinFour.Adj u1.1 u2.1))
      have h02' := Digraph.induce_adj.mp h02
      simp only [shortcutWitnessFinFour_adj, u0, u2] at h02'
      revert h02'
      decide
  have hS : IsShortcut shortcutWitnessFinFour Finset.univ := by
    rw [isShortcut_iff]
    refine ⟨hacyc.induce _, hntrans, 3, by decide, id, injective_id, ?_, ?_,
      by simp [shortcutWitnessFinFour_adj]⟩
    · ext x
      simp
    · rintro ⟨_ | _ | _ | _, hi⟩ <;> simp [shortcutWitnessFinFour_adj]
      omega
  have hnpt : ¬ IsPathTransitive shortcutWitnessFinFour := by
    rw [isPathTransitive_iff_isShortcutFree_of_isAcyclic hacyc, isShortcutFree_iff]
    push Not
    exact ⟨Finset.univ, hS⟩
  exact ⟨hacyc, hS, fun hst ↦ hnpt hst.isPathTransitive⟩

end FigureOneAndWitnesses

end Papers.arxiv_2408_05066
