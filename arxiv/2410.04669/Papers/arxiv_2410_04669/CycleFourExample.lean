module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A lift of chromatic
   symmetric functions to NSym", arXiv:2410.04669 (arXiv:2410.04669v1),
   https://arxiv.org/abs/2410.04669. Original paper copyright (c) 2024 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticSymmetric.GeneratingSets
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Graph $C_4$ Chromatic Symmetric Function Expansion (`arXiv:2410.04669v1`)

This module formalizes Example 1 (`\eqref{XGtopSageC4}`, `main.tex:268-281`) of John M. Campbell,
*"A lift of chromatic symmetric functions to $\textsf{NSym}$"* (`arXiv:2410.04669v1`), computing the
explicit power-sum expansion of Stanley's chromatic symmetric function for the $4$-cycle $C_4$:
$$X_{C_4} = p_{1111} - 4 p_{211} + 2 p_{22} + 4 p_{31} - 3 p_{4},$$
together with the four partitions of $4$ (`partitionFour1111`, `partitionFour211`,
`partitionFour22`, `partitionFour31`) used in Examples 1, 6, and 7.

## Main declarations

- `Papers.arxiv_2410_04669.partitionFour1111`, `Papers.arxiv_2410_04669.partitionFour211`,
  `Papers.arxiv_2410_04669.partitionFour22`, `Papers.arxiv_2410_04669.partitionFour31`
- `Papers.arxiv_2410_04669.chromaticSymm_cycleGraph_four` (`\eqref{XGtopSageC4}`)

## Source correspondence

- `main.tex` (`arXiv:2410.04669v1`), Section 3:
  - Example 1 (`main.tex:268-281`, Eq. `\eqref{XGtopSageC4}`):
    `Papers.arxiv_2410_04669.chromaticSymm_cycleGraph_four`.

## Formalization Notes

None for the statements in this module.
-/

public section

namespace Papers.arxiv_2410_04669

open SimpleGraph DirectSum Finset TauCeti

section CycleFour

/-- The partition $(1, 1, 1, 1) \vdash 4$. -/
def partitionFour1111 : (4 : ℕ).Partition := Nat.Partition.ones 4

/-- The partition $(2, 1, 1) \vdash 4$. -/
def partitionFour211 : (4 : ℕ).Partition := starPartition 3 1 (by decide)

/-- The partition $(2, 2) \vdash 4$. -/
def partitionFour22 : (4 : ℕ).Partition where
  parts := {2, 2}
  parts_pos {k} hk := by simp at hk; omega
  parts_sum := by decide

/-- The partition $(3, 1) \vdash 4$. -/
def partitionFour31 : (4 : ℕ).Partition := starPartition 3 2 (by decide)

@[simp, grind =] theorem partitionFour1111_parts : partitionFour1111.parts = {1, 1, 1, 1} := by
  rw [partitionFour1111, Nat.Partition.ones_parts]; decide

@[simp, grind =] theorem partitionFour211_parts : partitionFour211.parts = {2, 1, 1} := by
  rw [partitionFour211, starPartition_parts]; decide

@[simp, grind =] theorem partitionFour22_parts : partitionFour22.parts = {2, 2} := (rfl)

@[simp, grind =] theorem partitionFour31_parts : partitionFour31.parts = {3, 1} := by
  rw [partitionFour31, starPartition_parts]; decide

private def reachStep (S : Finset (Sym2 (Fin 4))) (A : Finset (Fin 4)) : Finset (Fin 4) :=
  A ∪ Finset.univ.filter fun y ↦ ∃ x ∈ A, s(x, y) ∈ S ∧ x ≠ y

private def reachFinset (S : Finset (Sym2 (Fin 4))) (v : Fin 4) : Finset (Fin 4) :=
  (reachStep S)^[4] {v}

private lemma mem_reachFinset_iff (S : Finset (Sym2 (Fin 4))) (u v : Fin 4) :
    v ∈ reachFinset S u ↔ (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 4)))).Reachable u v := by
  let H : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 4)))
  have hsub_step : ∀ A : Finset (Fin 4), A ⊆ reachStep S A := fun A x hx ↦
    Finset.mem_union_left _ hx
  have hmono_step : ∀ A B : Finset (Fin 4), A ⊆ B → reachStep S A ⊆ reachStep S B :=
    fun A B hAB y hy ↦ by
      rcases Finset.mem_union.mp hy with hyA | hyF
      · exact Finset.mem_union_left _ (hAB hyA)
      · obtain ⟨_, x, hxA, hS, hne⟩ := Finset.mem_filter.mp hyF
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, hAB hxA, hS, hne⟩)
  have hiter_sub : ∀ k : ℕ, (reachStep S)^[k] {u} ⊆ (reachStep S)^[k + 1] {u} := by
    intro k
    induction k with
    | zero => exact hsub_step {u}
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono_step _ _ ih
  have hreach_sound : ∀ k : ℕ, ∀ y ∈ (reachStep S)^[k] {u}, H.Reachable u y := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [Function.iterate_zero_apply, Finset.mem_singleton] at hy
      subst hy
      exact Reachable.refl y
    | succ k ih =>
      intro y hy
      rw [Function.iterate_succ_apply'] at hy
      rcases Finset.mem_union.mp hy with hy_prev | hy_new
      · exact ih y hy_prev
      · obtain ⟨_, x, hx, hS, hne⟩ := Finset.mem_filter.mp hy_new
        have hadj : H.Adj x y := by
          simpa [H, SimpleGraph.fromEdgeSet_adj] using ⟨hS, hne⟩
        exact (ih x hx).trans hadj.reachable
  constructor
  · exact hreach_sound 4 v
  · intro hreach
    let R4 := reachFinset S u
    have hclosed : reachStep S R4 = R4 := by
      by_contra hne
      have h_strict : ∀ k < 4, (reachStep S)^[k] {u} ⊂ (reachStep S)^[k + 1] {u} := by
        intro k hk
        refine ssubset_of_subset_of_ne (hiter_sub k) fun heq ↦ hne ?_
        have hfix : ∀ m : ℕ, (reachStep S)^[k + m] {u} = (reachStep S)^[k] {u} := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [← Nat.add_assoc, Function.iterate_succ_apply' (reachStep S) (k + m) {u}, ihm,
              ← Function.iterate_succ_apply' (reachStep S) k {u}, heq]
        have h4 : R4 = (reachStep S)^[k] {u} := by
          change (reachStep S)^[4] {u} = _
          have hfx := hfix (4 - k)
          rwa [show k + (4 - k) = 4 by omega] at hfx
        change reachStep S R4 = R4
        rw [h4, ← Function.iterate_succ_apply' (reachStep S) k {u}, heq]
      have c0 : 1 ≤ ({u} : Finset (Fin 4)).card := by simp
      have c1 := Finset.card_lt_card (h_strict 0 (by omega))
      have c2 := Finset.card_lt_card (h_strict 1 (by omega))
      have c3 := Finset.card_lt_card (h_strict 2 (by omega))
      have c4 := Finset.card_lt_card (h_strict 3 (by omega))
      have hlt0 : 1 < ((reachStep S)^[1] {u}).card := c0.trans_lt c1
      have hlt1 : 2 < ((reachStep S)^[2] {u}).card := by
        simpa [Nat.succ_eq_add_one] using Nat.lt_of_le_of_lt hlt0 c2
      have hlt2 : 3 < ((reachStep S)^[3] {u}).card := by
        simpa [Nat.succ_eq_add_one] using Nat.lt_of_le_of_lt hlt1 c3
      have hlt3 : 4 < ((reachStep S)^[4] {u}).card := by
        simpa [Nat.succ_eq_add_one] using Nat.lt_of_le_of_lt hlt2 c4
      have cub : ((reachStep S)^[4] {u}).card ≤ 4 :=
        (Finset.card_le_univ _).trans (by simp)
      omega
    obtain ⟨w⟩ := hreach
    have hw : ∀ {x y : Fin 4} (p : H.Walk x y), x ∈ R4 → y ∈ R4 := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha
        apply ih
        rw [← hclosed]
        refine Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, ha, ?_⟩)
        simpa [H, SimpleGraph.fromEdgeSet_adj] using hab
    refine hw w ?_
    have h01 := hiter_sub 0
    have h12 := hiter_sub 1
    have h23 := hiter_sub 2
    have h34 := hiter_sub 3
    exact h34 (h23 (h12 (h01 (Finset.mem_singleton_self u))))

private def compPartsFin4 (S : Finset (Sym2 (Fin 4))) : Multiset ℕ :=
  ((Finset.univ : Finset (Fin 4)).image (reachFinset S)).val.map Finset.card

private lemma componentPartition_parts_fin4 (S : Finset (Sym2 (Fin 4))) :
    (componentPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 4))))).parts =
      compPartsFin4 S := by
  classical
  let H : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 4)))
  have hsupp_eq : ∀ u : Fin 4,
      (H.connectedComponentMk u).supp = ((reachFinset S u : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u
    ext v
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Finset.mem_coe,
      mem_reachFinset_iff, H]
    exact reachable_comm
  let f : H.ConnectedComponent → Finset (Fin 4) := fun c ↦ c.supp.toFinset
  have hf_mk : ∀ u : Fin 4, f (H.connectedComponentMk u) = reachFinset S u := fun u ↦ by
    ext v
    simp [f, hsupp_eq u]
  have hf_inj : Function.Injective f := fun c₁ c₂ hEq ↦ by
    obtain ⟨v, hv⟩ := c₁.nonempty_supp
    have hv₂ : v ∈ c₂.supp := by
      have hm : v ∈ c₁.supp.toFinset := Set.mem_toFinset.mpr hv
      change v ∈ f c₁ at hm
      rw [hEq] at hm
      exact Set.mem_toFinset.mp hm
    have h1 : H.connectedComponentMk v = c₁ := by
      induction c₁ using ConnectedComponent.ind with
      | h u => exact ConnectedComponent.sound (ConnectedComponent.exact hv)
    have h2 : H.connectedComponentMk v = c₂ := by
      induction c₂ using ConnectedComponent.ind with
      | h u => exact ConnectedComponent.sound (ConnectedComponent.exact hv₂)
    exact h1.symm.trans h2
  have himg_eq : (Finset.univ : Finset H.ConnectedComponent).image f =
      (Finset.univ : Finset (Fin 4)).image (reachFinset S) := by
    ext A
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, rfl⟩
      induction c using ConnectedComponent.ind with
      | h u => exact ⟨u, (hf_mk u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨H.connectedComponentMk u, hf_mk u⟩
  rw [componentPartition_parts (G := H), compPartsFin4, ← himg_eq,
    Finset.image_val_of_injOn (fun _ _ _ _ h ↦ hf_inj h), Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ ↦ ?_
  simp [f, Set.ncard_eq_toFinset_card']

private def reachStepB (m : Bool × Bool × Bool × Bool) (A : Finset (Fin 4)) : Finset (Fin 4) :=
  A ∪ (if m.1 then (if (0 : Fin 4) ∈ A then {1} else ∅) ∪
          (if (1 : Fin 4) ∈ A then {0} else ∅) else ∅) ∪
      (if m.2.1 then (if (1 : Fin 4) ∈ A then {2} else ∅) ∪
          (if (2 : Fin 4) ∈ A then {1} else ∅) else ∅) ∪
      (if m.2.2.1 then (if (2 : Fin 4) ∈ A then {3} else ∅) ∪
          (if (3 : Fin 4) ∈ A then {2} else ∅) else ∅) ∪
      (if m.2.2.2 then (if (3 : Fin 4) ∈ A then {0} else ∅) ∪
          (if (0 : Fin 4) ∈ A then {3} else ∅) else ∅)

private def partsB (m : Bool × Bool × Bool × Bool) : List ℕ :=
  ((List.finRange 4).map fun v ↦
    (reachStepB m)^[4] {v}).dedup.map Finset.card

private lemma partsB_perm (m : Bool × Bool × Bool × Bool) :
    (partsB m).Perm
      (if m.1 = false ∧ m.2.1 = false ∧ m.2.2.1 = false ∧ m.2.2.2 = false then [1, 1, 1, 1]
        else if [m.1, m.2.1, m.2.2.1, m.2.2.2].count true = 1 then [2, 1, 1]
        else if (m = (true, false, true, false) ∨ m = (false, true, false, true)) then [2, 2]
        else if [m.1, m.2.1, m.2.2.1, m.2.2.2].count true = 2 then [3, 1]
        else [4]) := by
  revert m
  decide

private lemma partitionFour_fromEdgeSet_subset {S : Finset (Sym2 (Fin 4))}
    (hS : S ⊆ {s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0)}) :
    componentPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 4)))) =
      (if S.card = 0 then partitionFour1111
      else if S.card = 1 then partitionFour211
      else if S = {s(0, 1), s(2, 3)} ∨ S = {s(1, 2), s(3, 0)} then partitionFour22
      else if S.card = 2 then partitionFour31
      else Nat.Partition.indiscrete 4) := by
  classical
  let e01 : Sym2 (Fin 4) := s(0, 1)
  let e12 : Sym2 (Fin 4) := s(1, 2)
  let e23 : Sym2 (Fin 4) := s(2, 3)
  let e30 : Sym2 (Fin 4) := s(3, 0)
  let maskS : Bool → Bool → Bool → Bool → Finset (Sym2 (Fin 4)) := fun a b c d ↦
    (if a then {e01} else ∅) ∪ (if b then {e12} else ∅) ∪
      (if c then {e23} else ∅) ∪ (if d then {e30} else ∅)
  have hS_mask : ∃ a b c d : Bool, S = maskS a b c d := by
    refine ⟨decide (e01 ∈ S), decide (e12 ∈ S), decide (e23 ∈ S), decide (e30 ∈ S), ?_⟩
    ext e
    constructor
    · intro he
      have hm := hS he
      have hor : e = e01 ∨ e = e12 ∨ e = e23 ∨ e = e30 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hm
      rcases hor with rfl | rfl | rfl | rfl
      · simp [maskS, he]
      · simp [maskS, he]
      · simp [maskS, he]
      · simp [maskS, he]
    · intro he
      simp only [maskS, Finset.mem_union, decide_eq_true_eq] at he
      rcases he with ((h | h) | h) | h <;> split_ifs at h with hb
      · rw [Finset.mem_singleton.mp h]; exact hb
      · exact (Finset.notMem_empty _ h).elim
      · rw [Finset.mem_singleton.mp h]; exact hb
      · exact (Finset.notMem_empty _ h).elim
      · rw [Finset.mem_singleton.mp h]; exact hb
      · exact (Finset.notMem_empty _ h).elim
      · rw [Finset.mem_singleton.mp h]; exact hb
      · exact (Finset.notMem_empty _ h).elim
  rcases hS_mask with ⟨a, b, c, d, rfl⟩
  have hmem_ite : ∀ (p : Bool) (e e' : Sym2 (Fin 4)),
      (e ∈ if p then ({e'} : Finset (Sym2 (Fin 4))) else ∅) ↔ p = true ∧ e = e' :=
    fun p e e' ↦ by cases p <;> simp
  have hstep_eq : ∀ (a b c d : Bool) (A : Finset (Fin 4)),
      reachStep (maskS a b c d) A = reachStepB (a, b, c, d) A := by
    intro a b c d A
    ext y
    simp only [reachStep, reachStepB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, maskS, hmem_ite]
    constructor
    · rintro (hy | ⟨x, hxA, hS', _⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hy)))
      · rcases hS' with ((⟨ha, he⟩ | ⟨hb, he⟩) | ⟨hc, he⟩) | ⟨hd, he⟩
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inr (by simp [ha, hxA]))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (by simp [ha, hxA]))))
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inl (Or.inr (by simp [hb, hxA])))
          · exact Or.inl (Or.inl (Or.inr (by simp [hb, hxA])))
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inr (by simp [hc, hxA]))
          · exact Or.inl (Or.inr (by simp [hc, hxA]))
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (by simp [hd, hxA])
          · exact Or.inr (by simp [hd, hxA])
    · rintro ((((hy | h) | h) | h) | h)
      · exact Or.inl hy
      · by_cases ha : a = true
        · simp only [ha, ↓reduceIte, Finset.mem_union] at h
          rcases h with h0 | h1
          · by_cases h0A : (0 : Fin 4) ∈ A
            · simp only [h0A, ↓reduceIte, Finset.mem_singleton] at h0; subst h0
              exact Or.inr ⟨0, h0A, Or.inl (Or.inl (Or.inl ⟨ha, rfl⟩)), by decide⟩
            · simp [h0A] at h0
          · by_cases h1A : (1 : Fin 4) ∈ A
            · simp only [h1A, ↓reduceIte, Finset.mem_singleton] at h1; subst h1
              exact Or.inr ⟨1, h1A, Or.inl (Or.inl (Or.inl ⟨ha, Sym2.eq_swap⟩)), by decide⟩
            · simp [h1A] at h1
        · simp [ha] at h
      · by_cases hb : b = true
        · simp only [hb, ↓reduceIte, Finset.mem_union] at h
          rcases h with h0 | h1
          · by_cases h1A : (1 : Fin 4) ∈ A
            · simp only [h1A, ↓reduceIte, Finset.mem_singleton] at h0; subst h0
              exact Or.inr ⟨1, h1A, Or.inl (Or.inl (Or.inr ⟨hb, rfl⟩)), by decide⟩
            · simp [h1A] at h0
          · by_cases h2A : (2 : Fin 4) ∈ A
            · simp only [h2A, ↓reduceIte, Finset.mem_singleton] at h1; subst h1
              exact Or.inr ⟨2, h2A, Or.inl (Or.inl (Or.inr ⟨hb, Sym2.eq_swap⟩)), by decide⟩
            · simp [h2A] at h1
        · simp [hb] at h
      · by_cases hc : c = true
        · simp only [hc, ↓reduceIte, Finset.mem_union] at h
          rcases h with h0 | h1
          · by_cases h2A : (2 : Fin 4) ∈ A
            · simp only [h2A, ↓reduceIte, Finset.mem_singleton] at h0; subst h0
              exact Or.inr ⟨2, h2A, Or.inl (Or.inr ⟨hc, rfl⟩), by decide⟩
            · simp [h2A] at h0
          · by_cases h3A : (3 : Fin 4) ∈ A
            · simp only [h3A, ↓reduceIte, Finset.mem_singleton] at h1; subst h1
              exact Or.inr ⟨3, h3A, Or.inl (Or.inr ⟨hc, Sym2.eq_swap⟩), by decide⟩
            · simp [h3A] at h1
        · simp [hc] at h
      · by_cases hd : d = true
        · simp only [hd, ↓reduceIte, Finset.mem_union] at h
          rcases h with h0 | h1
          · by_cases h3A : (3 : Fin 4) ∈ A
            · simp only [h3A, ↓reduceIte, Finset.mem_singleton] at h0; subst h0
              exact Or.inr ⟨3, h3A, Or.inr ⟨hd, rfl⟩, by decide⟩
            · simp [h3A] at h0
          · by_cases h0A : (0 : Fin 4) ∈ A
            · simp only [h0A, ↓reduceIte, Finset.mem_singleton] at h1; subst h1
              exact Or.inr ⟨0, h0A, Or.inr ⟨hd, Sym2.eq_swap⟩, by decide⟩
            · simp [h0A] at h1
        · simp [hd] at h
  have hiter_eq : ∀ (a b c d : Bool) (v : Fin 4),
      reachFinset (maskS a b c d) v = (reachStepB (a, b, c, d))^[4] {v} := fun a b c d v ↦ by
    simp [reachFinset, hstep_eq a b c d]
  have hcomp_eq : ∀ a b c d : Bool,
      (componentPartition (SimpleGraph.fromEdgeSet (maskS a b c d : Set (Sym2 (Fin 4))))).parts =
        Multiset.ofList (partsB (a, b, c, d)) := fun a b c d ↦ by
    rw [componentPartition_parts_fin4, compPartsFin4]
    have hl : (Finset.univ : Finset (Fin 4)).val = Multiset.ofList (List.finRange 4) := by
      have hL : (Finset.univ : Finset (Fin 4)) = (List.finRange 4).toFinset := by
        ext x; simp
      rw [hL, List.toFinset_val, List.dedup_eq_self.mpr (List.nodup_finRange 4)]
    have himg : ((Finset.univ : Finset (Fin 4)).image (reachFinset (maskS a b c d))).val =
        Multiset.ofList (((List.finRange 4).map fun v ↦
          (reachStepB (a, b, c, d))^[4] {v}).dedup) := by
      rw [Finset.image_val, hl]
      simp_rw [hiter_eq a b c d]
      rw [Multiset.map_coe, Multiset.coe_dedup]
    rw [himg]
    rfl
  apply Nat.Partition.ext
  rw [hcomp_eq]
  have hperm := Multiset.coe_eq_coe.mpr (partsB_perm (a, b, c, d))
  refine hperm.trans ?_
  have hp1111 : Multiset.ofList [1, 1, 1, 1] = partitionFour1111.parts := by
    rw [partitionFour1111_parts]; decide
  have hp211 : Multiset.ofList [2, 1, 1] = partitionFour211.parts := by
    rw [partitionFour211_parts]; decide
  have hp22 : Multiset.ofList [2, 2] = partitionFour22.parts := by
    rw [partitionFour22_parts]; decide
  have hp31 : Multiset.ofList [3, 1] = partitionFour31.parts := by
    rw [partitionFour31_parts]; decide
  have hp4 : Multiset.ofList [4] = (Nat.Partition.indiscrete 4).parts := by
    rw [Nat.Partition.indiscrete_parts (by decide)]; decide
  cases a <;> cases b <;> cases c <;> cases d <;>
    first
    | (rw [ite_eq_left (by decide)]; exact hp1111)
    | (rw [ite_eq_right (by decide), ite_eq_left (by decide)]; exact hp211)
    | (rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)];
        exact hp22)
    | (rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide)]; exact hp31)
    | (rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide)]; exact hp4)

/-- **Example 1** (`\eqref{XGtopSageC4}`, `main.tex:268-281`): over any commutative ring $R$, the
chromatic symmetric function of the $4$-cycle `cycleGraph 4` is
$$X_{C_4} = p_{1111} - 4 p_{211} + 2 p_{22} + 4 p_{31} - 3 p_{4}.$$ -/
theorem chromaticSymm_cycleGraph_four (R : Type*) [CommRing R] :
    chromaticSymm R (cycleGraph 4) =
      DirectSum.of _ 4 (stablePsumPartBases R partitionFour1111) -
        (4 : R) • DirectSum.of _ 4 (stablePsumPartBases R partitionFour211) +
        (2 : R) • DirectSum.of _ 4 (stablePsumPartBases R partitionFour22) +
        (4 : R) • DirectSum.of _ 4 (stablePsumPartBases R partitionFour31) -
        (3 : R) • DirectSum.of _ 4 (stablePsumPartBases R (Nat.Partition.indiscrete 4)) := by
  rw [chromaticSymm_eq_sum_psumPart]
  let e01 : Sym2 (Fin 4) := s(0, 1)
  let e12 : Sym2 (Fin 4) := s(1, 2)
  let e23 : Sym2 (Fin 4) := s(2, 3)
  let e30 : Sym2 (Fin 4) := s(3, 0)
  have hedge : (cycleGraph 4).edgeFinset = {e01, e12, e23, e30} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset]
      revert u v
      decide
  let classify : Finset (Sym2 (Fin 4)) → (4 : ℕ).Partition := fun S ↦
    if S.card = 0 then partitionFour1111
    else if S.card = 1 then partitionFour211
    else if S = {e01, e23} ∨ S = {e12, e30} then partitionFour22
    else if S.card = 2 then partitionFour31
    else Nat.Partition.indiscrete 4
  have hpart : ∀ S ∈ ({e01, e12, e23, e30} : Finset (Sym2 (Fin 4))).powerset,
      componentPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 4)))) = classify S :=
    fun S hS ↦ partitionFour_fromEdgeSet_subset (Finset.mem_powerset.mp hS)
  rw [hedge]
  have hcongr : (∑ S ∈ ({e01, e12, e23, e30} : Finset (Sym2 (Fin 4))).powerset,
        ((-1 : R) ^ S.card) • DirectSum.of _ (Fintype.card (Fin 4))
          (stablePsumPartBases R
            (componentPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 4))))))) =
      ∑ S ∈ ({e01, e12, e23, e30} : Finset (Sym2 (Fin 4))).powerset,
        ((-1 : R) ^ S.card) •
          DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) 4
            (stablePsumPartBases R (classify S)) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hpart S hS]
    rfl
  rw [hcongr]
  let p0 := DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) 4
    (stablePsumPartBases R partitionFour1111)
  let p211 := DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) 4
    (stablePsumPartBases R partitionFour211)
  let p22 := DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) 4
    (stablePsumPartBases R partitionFour22)
  let p31 := DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) 4
    (stablePsumPartBases R partitionFour31)
  let p4 := DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) 4
    (stablePsumPartBases R (Nat.Partition.indiscrete 4))
  have hterm : ∀ S ∈ ({e01, e12, e23, e30} : Finset (Sym2 (Fin 4))).powerset,
      ((-1 : R) ^ S.card) •
          DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) 4
            (stablePsumPartBases R (classify S)) =
        ((if S.card = 0 then (-1 : ℤ) ^ S.card else 0 : ℤ) : R) • p0 +
        ((if S.card = 1 then (-1 : ℤ) ^ S.card else 0 : ℤ) : R) • p211 +
        ((if S = {e01, e23} ∨ S = {e12, e30} then (-1 : ℤ) ^ S.card else 0 : ℤ) : R) • p22 +
        ((if ¬ (S = {e01, e23} ∨ S = {e12, e30}) ∧ S.card = 2 then
            (-1 : ℤ) ^ S.card else 0 : ℤ) : R) • p31 +
        ((if 3 ≤ S.card then (-1 : ℤ) ^ S.card else 0 : ℤ) : R) • p4 := by
    intro S _
    rcases eq_or_ne S.card 0 with h0 | h0
    · have hnot22 : ¬ (S = {e01, e23} ∨ S = {e12, e30}) := by
        rintro (rfl | rfl) <;> revert h0 <;> decide
      have hclass : classify S = partitionFour1111 := ite_eq_left h0
      rw [hclass]
      simp [h0, hnot22, p0]
    rcases eq_or_ne S.card 1 with h1 | h1
    · have hnot22 : ¬ (S = {e01, e23} ∨ S = {e12, e30}) := by
        rintro (rfl | rfl) <;> revert h1 <;> decide
      have hclass : classify S = partitionFour211 := by
        dsimp [classify]
        rw [ite_eq_right h0, ite_eq_left h1]
      rw [hclass]
      simp [h1, hnot22, p211]
    by_cases hpair : S = {e01, e23} ∨ S = {e12, e30}
    · have hc2 : S.card = 2 := by
        rcases hpair with rfl | rfl <;> decide
      have hclass : classify S = partitionFour22 := by
        dsimp [classify]
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left hpair]
      rw [hclass]
      simp [hpair, hc2, p22]
    rcases eq_or_ne S.card 2 with h2 | h2
    · have hclass : classify S = partitionFour31 := by
        dsimp [classify]
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hpair, ite_eq_left h2]
      rw [hclass]
      simp [hpair, h2, p31]
    · have h3 : 3 ≤ S.card := by omega
      have hclass : classify S = Nat.Partition.indiscrete 4 := by
        dsimp [classify]
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hpair, ite_eq_right h2]
      rw [hclass]
      simp [h0, h1, hpair, h2, h3, p4]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Int.cast_sum]
  have c0 : (∑ S ∈ ({e01, e12, e23, e30} : Finset (Sym2 (Fin 4))).powerset,
      (if S.card = 0 then (-1 : ℤ) ^ S.card else 0)) = 1 := by decide
  have c1 : (∑ S ∈ ({e01, e12, e23, e30} : Finset (Sym2 (Fin 4))).powerset,
      (if S.card = 1 then (-1 : ℤ) ^ S.card else 0)) = -4 := by decide
  have c22 : (∑ S ∈ ({e01, e12, e23, e30} : Finset (Sym2 (Fin 4))).powerset,
      (if S = {e01, e23} ∨ S = {e12, e30} then (-1 : ℤ) ^ S.card else 0)) = 2 := by decide
  have c31 : (∑ S ∈ ({e01, e12, e23, e30} : Finset (Sym2 (Fin 4))).powerset,
      (if ¬ (S = {e01, e23} ∨ S = {e12, e30}) ∧ S.card = 2 then
        (-1 : ℤ) ^ S.card else 0)) = 4 := by decide
  have c4 : (∑ S ∈ ({e01, e12, e23, e30} : Finset (Sym2 (Fin 4))).powerset,
      (if 3 ≤ S.card then (-1 : ℤ) ^ S.card else 0)) = -3 := by decide
  rw [c0, c1, c22, c31, c4]
  simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_smul, neg_smul]
  abel

end CycleFour

end Papers.arxiv_2410_04669
