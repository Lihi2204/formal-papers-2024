module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.PrnCharacterization
public import PaperLib.Order.Dimension.Product
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# $prn$-Irreducible Comparability Graphs

This module formalizes Definition 1, Remark 5, and Examples 3–4 from Section 5 of
Tithi Dwary and K. V. Krishna, *Word-Representability of Graphs with respect to Split
Recomposition* (`arXiv:2401.01954v1`).

## Main declarations

- `Papers.arxiv_2401_01954.IsKPrnIrreducible`,
  `Papers.arxiv_2401_01954.IsPrnIrreducible`: Definition 1 (`paper.tex`, line 597),
  $k$-*prn*-irreducible and *prn*-irreducible comparability graphs for $k \ge 2$.
- `Papers.arxiv_2401_01954.isTwoPrnIrreducible_iff_edgeless_two`: Remark 5 (`paper.tex`,
  line 601), a comparability graph is $2$-*prn*-irreducible iff it is edgeless on $2$ vertices.
- `Papers.arxiv_2401_01954.crownGraph`,
  `Papers.arxiv_2401_01954.prn_crownGraph`,
  `Papers.arxiv_2401_01954.isPrnIrreducible_crownGraph`: Example 3 (`paper.tex`, line 606),
  the crown graph $H_{n,n}$ ($n \ge 3$) is $n$-*prn*-irreducible.
- `Papers.arxiv_2401_01954.prn_pathGraph_of_three_le`,
  `Papers.arxiv_2401_01954.prn_evenCycle`,
  `Papers.arxiv_2401_01954.isPrnIrreducible_evenCycle`: Example 4 (`paper.tex`, line 610),
  the even cycle $C_{2n}$ ($n \ge 3$) is $3$-*prn*-irreducible.

## Source correspondence

- Section 5 (`paper.tex`, lines 593–617): Definition 1,
  Remark 5, Example 3, and Example 4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section PrnIrreducibleDefs

/-- **Definition 1** (`paper.tex`, line 597): a comparability graph $C = (V, E)$ is
*$k$-prn-irreducible* for $k \ge 2$ if $\mathcal{R}^p(C) = k$ and
$\mathcal{R}^p(C[V \setminus \{a\}]) = k - 1$ for every $a \in V$. -/
def IsKPrnIrreducible {V : Type*} (C : SimpleGraph V) (k : ℕ) : Prop :=
  2 ≤ k ∧ C.IsComparabilityGraph ∧ prn C = k ∧
    ∀ a : V, prn (C.induce {v : V | v ≠ a}) = k - 1

/-- **Definition 1** (`paper.tex`, line 597): a comparability graph is *prn-irreducible* if it is
$k$-*prn*-irreducible for some $k \ge 2$. -/
def IsPrnIrreducible {V : Type*} (C : SimpleGraph V) : Prop :=
  ∃ k : ℕ, IsKPrnIrreducible C k

end PrnIrreducibleDefs

section Helpers

private lemma ofFn_ne_nil_irr {α : Type*} {n : ℕ} (hn : 1 ≤ n) (f : Fin n → α) :
    List.ofFn f ≠ [] := by
  intro h
  have hlen : (List.ofFn f).length = 0 := by rw [h]; rfl
  rw [List.length_ofFn] at hlen
  omega

private lemma isPermutationallyRepresentable_of_words_irr {W : Type*}
    {G : SimpleGraph W} {k : ℕ} (hk : 1 ≤ k) (ps : Fin k → List W)
    (hperm : ∀ i, IsPermutationWord W (ps i))
    (hadj : ∀ {x y : W}, x ≠ y →
      (G.Adj x y ↔ (∀ i, subword (ps i) {x, y} = [x, y]) ∨
        (∀ i, subword (ps i) {x, y} = [y, x]))) :
    IsPermutationallyRepresentable G k := by
  have hne : List.ofFn ps ≠ [] := ofFn_ne_nil_irr hk ps
  refine ⟨ps, hperm, ?_⟩
  refine ⟨fun v ↦ List.mem_flatten.mpr ⟨ps ⟨0, by omega⟩,
    List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩, (hperm _).2 v⟩, fun {x y} hxy ↦ ?_⟩
  rw [hadj hxy, alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

private lemma prn_eq_one_iff_eq_top {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    prn G = 1 ↔ G = ⊤ := by
  refine ⟨fun hprn ↦ ?_, fun htop ↦ prn_top htop⟩
  have hex : ∃ k, IsPermutationallyRepresentable G k := by
    by_contra hno
    have h0 : prn G = 0 := prn_eq_zero_of_not_exists hno
    omega
  have hrep : IsPermutationallyRepresentable G 1 := by
    rw [← hprn]; exact isPermutationallyRepresentable_prn hex
  obtain ⟨ps, hperm, _, hadj⟩ := hrep
  have hne : List.ofFn ps ≠ [] := ofFn_ne_nil_irr (le_refl 1) ps
  ext x y
  simp only [top_adj]
  refine ⟨fun h ↦ G.ne_of_adj h, fun hxy ↦ ?_⟩
  rw [hadj x y hxy, alternates_flatten_perms_iff hxy hne (fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hperm i)]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  rcases (hperm 0).subword_pair_eq hxy with h1 | h2
  · left; intro i; fin_cases i; exact h1
  · right; intro i; fin_cases i; exact h2

private lemma isBipartite_isComparabilityGraph {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) : G.IsComparabilityGraph := by
  obtain ⟨c⟩ := hbip
  refine ⟨⟨⟨fun u v ↦ G.Adj u v ∧ c u = 0 ∧ c v = 1⟩, ⟨?_, ?_⟩, ?_⟩⟩
  · intro u v h1 h2; omega
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hadj ↦ ?_⟩
    · rcases hor with ⟨hadj, _, _⟩ | ⟨hadj, _, _⟩
      · exact hadj
      · exact hadj.symm
    · have hne : c u ≠ c v := c.valid hadj
      have hu : c u = 0 ∨ c u = 1 := by omega
      have hv : c v = 0 ∨ c v = 1 := by omega
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
      · exact absurd (hu0.trans hv0.symm) hne
      · exact ⟨G.ne_of_adj hadj, Or.inl ⟨hadj, hu0, hv1⟩⟩
      · exact ⟨G.ne_of_adj hadj, Or.inr ⟨hadj.symm, hv0, hu1⟩⟩
      · exact absurd (hu1.trans hv1.symm) hne
  · intro a b d h1 h2; omega

private lemma prn_evenCycle_le_three {n : ℕ} (hn : 3 ≤ n) :
    prn (cycleGraph (2 * n)) ≤ 3 := by
  have _ : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  let G := cycleGraph (2 * n)
  have hadj_iff : ∀ u v : Fin (2 * n), G.Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = 2 * n - 1) ∨ (v.val = 0 ∧ u.val = 2 * n - 1)) := by
    intro u v
    dsimp only [G]
    rw [cycleGraph_adj']
    have hu := u.isLt; have hv := v.isLt
    constructor
    · rintro (h | h) <;> {
        simp only [Fin.val_sub] at h
        by_cases hle : v.val ≤ u.val
        · have hm : (2 * n - v.val + u.val) % (2 * n) = u.val - v.val := by
            rw [show 2 * n - v.val + u.val = 2 * n + (u.val - v.val) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have hm' : (2 * n - u.val + v.val) % (2 * n) =
              if u.val = v.val then 0 else 2 * n - u.val + v.val := by
            split_ifs with heq
            · rw [heq, Nat.sub_add_cancel (by omega), Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          split_ifs at hm' <;> omega
        · have hm : (2 * n - v.val + u.val) % (2 * n) = 2 * n - v.val + u.val :=
            Nat.mod_eq_of_lt (by omega)
          have hm' : (2 * n - u.val + v.val) % (2 * n) = v.val - u.val := by
            rw [show 2 * n - u.val + v.val = 2 * n + (v.val - u.val) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          omega }
    · intro h
      rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; simp only [Fin.val_sub]
        rw [show 2 * n - u.val + v.val = 2 * n + 1 by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      · left; simp only [Fin.val_sub]
        rw [show 2 * n - v.val + u.val = 2 * n + 1 by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      · left; simp only [Fin.val_sub, h1, h2]
        rw [show 2 * n - (2 * n - 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · right; simp only [Fin.val_sub, h1, h2]
        rw [show 2 * n - (2 * n - 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  let ρ : G.TransitiveOrientation :=
    ⟨⟨fun u v ↦ G.Adj u v ∧ u.val % 2 = 0 ∧ v.val % 2 = 1⟩,
      ⟨fun _ _ h1 h2 ↦ by omega, by
        ext u v
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        refine ⟨fun ⟨_, hor⟩ ↦ hor.elim (fun h ↦ h.1) (fun h ↦ h.1.symm), fun hadj ↦ ?_⟩
        have hrel := (hadj_iff u v).mp hadj
        have hpar : u.val % 2 ≠ v.val % 2 := by omega
        refine ⟨G.ne_of_adj hadj, ?_⟩
        by_cases hu : u.val % 2 = 0
        · exact Or.inl ⟨hadj, hu, by omega⟩
        · exact Or.inr ⟨hadj.symm, by omega, by omega⟩⟩,
      fun _ _ _ h1 h2 ↦ by omega⟩
  let P : PartialOrder (Fin (2 * n)) := ρ.toPartialOrder
  let rk0 : Fin (2 * n) → ℕ := fun x ↦
    if x.val = 0 then 0
    else if x.val % 2 = 0 then x.val - 1
    else if x.val = 2 * n - 1 then 2 * n - 1
    else x.val + 1
  let rk1 : Fin (2 * n) → ℕ := fun x ↦
    if x.val = 2 * n - 1 then 2 * n - 1
    else if x.val = 2 * n - 2 then 0
    else if x.val % 2 = 0 then 2 * n - 3 - x.val
    else 2 * n - 1 - x.val
  let rk2 : Fin (2 * n) → ℕ := fun x ↦
    if x.val = 0 then 0
    else if x.val = 2 * n - 2 then 1
    else if x.val = 2 * n - 1 then 2
    else if x.val % 2 = 0 then x.val + 3
    else 2 * n + x.val + 3
  have hrk0_inj : Function.Injective rk0 := by
    intro x y hxy; have hx := x.isLt; have hy := y.isLt
    dsimp only [rk0] at hxy; split_ifs at hxy <;> exact Fin.ext (by omega)
  have hrk1_inj : Function.Injective rk1 := by
    intro x y hxy; have hx := x.isLt; have hy := y.isLt
    dsimp only [rk1] at hxy; split_ifs at hxy <;> exact Fin.ext (by omega)
  have hrk2_inj : Function.Injective rk2 := by
    intro x y hxy; have hx := x.isLt; have hy := y.isLt
    dsimp only [rk2] at hxy; split_ifs at hxy <;> exact Fin.ext (by omega)
  let rks : Fin 3 → Fin (2 * n) → ℕ := ![rk0, rk1, rk2]
  have hinj : ∀ i, Function.Injective (rks i) := fun i ↦ by fin_cases i <;> assumption
  let L : Fin 3 → Fin (2 * n) → Fin (2 * n) → Prop := fun i x y ↦ rks i x ≤ rks i y
  have hL : @Order.IsRealizer (Fin (2 * n)) P.toLE (Fin 3) L := by
    refine @Order.IsRealizer.of_forall_isLinearOrder (Fin (2 * n)) P.toLE (Fin 3) L
      (fun i ↦
        { refl := fun _ ↦ le_refl _
          trans := fun _ _ _ ↦ le_trans
          antisymm := fun _ _ h1 h2 ↦ hinj i (le_antisymm h1 h2)
          total := fun _ _ ↦ le_total _ _ })
      fun x y ↦ ?_
    have hx := x.isLt; have hy := y.isLt
    refine ⟨fun hxy i ↦ ?_, fun hall ↦ ?_⟩
    · rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_refl _
      · rcases hlt.1 with rfl | hadj
        · exact absurd rfl (ne_of_lt hlt)
        · obtain ⟨hadj', hxe, hyo⟩ := show G.Adj x y ∧ x.val % 2 = 0 ∧ y.val % 2 = 1 from hadj
          have hrel := (hadj_iff x y).mp hadj'
          clear hlt hxy hadj hadj'
          fin_cases i
          · change rk0 x ≤ rk0 y; dsimp only [rk0]; split_ifs <;> omega
          · change rk1 x ≤ rk1 y; dsimp only [rk1]; split_ifs <;> omega
          · change rk2 x ≤ rk2 y; dsimp only [rk2]; split_ifs <;> omega
    · by_cases hxy : x = y
      · subst hxy; exact le_refl _
      · have h0 : rk0 x ≤ rk0 y := hall 0
        have h1 : rk1 x ≤ rk1 y := hall 1
        have h2 : rk2 x ≤ rk2 y := hall 2
        have hne : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
        by_cases hadj' : G.Adj x y ∧ x.val % 2 = 0 ∧ y.val % 2 = 1
        · exact Or.inr hadj'
        · exfalso
          have hrel : ¬ ((x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
              (x.val = 0 ∧ y.val = 2 * n - 1) ∨ (y.val = 0 ∧ x.val = 2 * n - 1)) ∧
              x.val % 2 = 0 ∧ y.val % 2 = 1) := fun h ↦
            hadj' ⟨(hadj_iff x y).mpr h.1, h.2.1, h.2.2⟩
          by_cases hxlast : x.val = 2 * n - 1
          · dsimp only [rk0] at h0; simp only [hxlast] at h0; split_ifs at h0 <;> omega
          · by_cases hylast : y.val = 2 * n - 1
            · dsimp only [rk2] at h2; simp only [hylast] at h2; split_ifs at h2 <;> omega
            · dsimp only [rk0] at h0; dsimp only [rk1] at h1
              simp only [hxlast, hylast, ↓reduceIte] at h0 h1
              split_ifs at h0 h1 <;> omega
  have hdim : @Order.posetDim (Fin (2 * n)) P _ ≤ 3 :=
    (@Order.posetDim_le_iff_exists_isRealizer (Fin (2 * n)) P _ 3).mpr ⟨L, hL⟩
  exact (prn_le_max_one_posetDim ρ).trans (by omega)

end Helpers

section Remark27

/-- **Remark 5** (`paper.tex`, line 601): a comparability graph is $2$-*prn*-irreducible if and
only if it is an edgeless graph on two vertices. -/
theorem isTwoPrnIrreducible_iff_edgeless_two {V : Type*} [Finite V] (C : SimpleGraph V) :
    IsKPrnIrreducible C 2 ↔ Nat.card V = 2 ∧ C = ⊥ := by
  classical
  refine ⟨fun ⟨_, _, hprn, hdel⟩ ↦ ?_, fun ⟨hcard, hbot⟩ ↦ ?_⟩
  · have hcard_ge2 : 2 ≤ Nat.card V := by
      by_contra hlt
      have hsub : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
      by_cases hne : Nonempty V
      · have htop : C = ⊤ := Subsingleton.elim C ⊤
        rw [(prn_eq_one_iff_eq_top C).mpr htop] at hprn
        omega
      · have hemp : C = ⊥ := by ext x; exact False.elim (hne ⟨x⟩)
        have h0 : IsPermutationallyRepresentable C 0 :=
          ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ⟨fun v ↦ False.elim (hne ⟨v⟩),
            fun x _ _ ↦ False.elim (hne ⟨x⟩)⟩⟩
        have hle0 := h0.prn_le
        omega
    have _ : Nonempty V := by
      let : Fintype V := Fintype.ofFinite V
      exact Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hnot_top : C ≠ ⊤ := fun htop ↦ by
      rw [(prn_eq_one_iff_eq_top C).mpr htop] at hprn; omega
    have hcard_le2 : Nat.card V ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ Nat.card V := by omega
      apply hnot_top
      ext x y
      simp only [top_adj]
      refine ⟨fun h ↦ C.ne_of_adj h, fun hxy ↦ ?_⟩
      let : Fintype V := Fintype.ofFinite V
      have hcard_fin : 3 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
      have hne_set : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
      have hex_a : ∃ a : V, a ∉ ({x, y} : Finset V) := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ {x, y} := fun v _ ↦ hall v
        have := Finset.card_le_card hsub
        rw [Finset.card_univ] at this
        omega
      obtain ⟨a, ha⟩ := hex_a
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      have _ : Nonempty {v : V | v ≠ a} := ⟨⟨x, Ne.symm ha.1⟩⟩
      have htop_del : C.induce {v : V | v ≠ a} = ⊤ :=
        (prn_eq_one_iff_eq_top _).mp (hdel a)
      have hadj_del : (C.induce {v : V | v ≠ a}).Adj ⟨x, Ne.symm ha.1⟩ ⟨y, Ne.symm ha.2⟩ := by
        rw [htop_del, top_adj]
        exact fun h ↦ hxy (congrArg Subtype.val h)
      exact hadj_del
    have hcard_eq2 : Nat.card V = 2 := by omega
    refine ⟨hcard_eq2, ?_⟩
    ext x y
    simp only [bot_adj, iff_false]
    intro hadj
    apply hnot_top
    ext u v
    simp only [top_adj]
    refine ⟨fun h ↦ C.ne_of_adj h, fun huv ↦ ?_⟩
    let : Fintype V := Fintype.ofFinite V
    have hcard_fin : Fintype.card V = 2 := by rwa [← Nat.card_eq_fintype_card]
    have hxy : x ≠ y := C.ne_of_adj hadj
    have huniv_xy : (Finset.univ : Finset V) = {x, y} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hcard_fin, Finset.card_pair hxy])).symm
    have hu_mem : u ∈ ({x, y} : Finset V) := huniv_xy ▸ Finset.mem_univ u
    have hv_mem : v ∈ ({x, y} : Finset V) := huniv_xy ▸ Finset.mem_univ v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
    · exact absurd rfl huv
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl huv
  · subst hbot
    have _ : Nonempty V := by
      let : Fintype V := Fintype.ofFinite V
      exact Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hbip : (⊥ : SimpleGraph V).IsBipartite := ⟨⟨fun _ ↦ 0, fun hadj ↦ False.elim hadj⟩⟩
    have hcomp_bot : (⊥ : SimpleGraph V).IsComparabilityGraph :=
      isBipartite_isComparabilityGraph hbip
    have hnot_top : (⊥ : SimpleGraph V) ≠ ⊤ := by
      intro htop
      have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, y, hxy⟩ := exists_pair_ne V
      have : (⊥ : SimpleGraph V).Adj x y := by rw [htop, top_adj]; exact hxy
      exact this
    have hprn_eq2 : prn (⊥ : SimpleGraph V) = 2 := by
      have hge2 : 2 ≤ prn (⊥ : SimpleGraph V) := by
        have hpos := prn_pos (IsComparabilityGraph.exists_isPermutationallyRepresentable hcomp_bot)
        have hne1 : prn (⊥ : SimpleGraph V) ≠ 1 := fun h1 ↦
          hnot_top ((prn_eq_one_iff_eq_top _).mp h1)
        omega
      let : Fintype V := Fintype.ofFinite V
      let p : List V := (Finset.univ : Finset V).toList
      have hp_perm : IsPermutationWord V p :=
        ⟨Finset.nodup_toList _, fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)⟩
      have hrep2 : IsPermutationallyRepresentable (⊥ : SimpleGraph V) 2 := by
        refine isPermutationallyRepresentable_of_words_irr (by omega) ![p, p.reverse]
          (fun i ↦ by
            fin_cases i
            · exact hp_perm
            · exact ⟨List.nodup_reverse.mpr hp_perm.1, fun v ↦ List.mem_reverse.mpr (hp_perm.2 v)⟩)
          fun {x y} hxy ↦ ?_
        simp only [bot_adj, false_iff, not_or, not_forall]
        rcases hp_perm.subword_pair_eq hxy with h1 | h2
        · have hrev : subword p.reverse {x, y} = [y, x] := by
            simp only [subword_def, List.filter_reverse] at h1 ⊢
            rw [h1]; rfl
          refine ⟨⟨1, fun h ↦ by
              change subword p.reverse {x, y} = [x, y] at h
              rw [hrev] at h; exact hxy (List.cons.inj h).1.symm⟩,
            ⟨0, fun h ↦ by
              change subword p {x, y} = [y, x] at h
              rw [h1] at h; exact hxy (List.cons.inj h).1⟩⟩
        · have hrev : subword p.reverse {x, y} = [x, y] := by
            simp only [subword_def, List.filter_reverse] at h2 ⊢
            rw [h2]; rfl
          refine ⟨⟨0, fun h ↦ by
              change subword p {x, y} = [x, y] at h
              rw [h2] at h; exact hxy (List.cons.inj h).1.symm⟩,
            ⟨1, fun h ↦ by
              change subword p.reverse {x, y} = [y, x] at h
              rw [hrev] at h; exact hxy (List.cons.inj h).1⟩⟩
      have := hrep2.prn_le
      omega
    refine ⟨le_refl 2, hcomp_bot, hprn_eq2, fun a ↦ ?_⟩
    let : Fintype V := Fintype.ofFinite V
    have hcard_fin : Fintype.card V = 2 := by rwa [← Nat.card_eq_fintype_card]
    have hne_sub : Nonempty {v : V | v ≠ a} := by
      have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨b, hb⟩ := exists_ne a
      exact ⟨⟨b, hb⟩⟩
    have hsub : Subsingleton {v : V | v ≠ a} := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      by_contra hxy
      have hxy' : x ≠ y := fun h ↦ hxy (Subtype.ext h)
      have hcard3 : 3 ≤ Fintype.card V := by
        have hsub3 : ({a, x, y} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        have hc3 : ({a, x, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm hx, Ne.symm hy]),
            Finset.card_pair hxy']
        omega
      omega
    have htop_ind : ((⊥ : SimpleGraph V).induce {v : V | v ≠ a}) = ⊤ := Subsingleton.elim _ _
    exact prn_top htop_ind

end Remark27

section Example28

/-- The crown graph $H_{n,n}$ (`paper.tex`, line 606), obtained by deleting a perfect matching
from $K_{n,n}$, realized canonically as the comparability graph of `Order.StandardExample n`. -/
def crownGraph (n : ℕ) : SimpleGraph (Order.StandardExample n) :=
  Order.comparabilityGraph (Order.StandardExample n)

@[simp]
lemma crownGraph_adj (n : ℕ) (x y : Order.StandardExample n) :
    (crownGraph n).Adj x y ↔ x < y ∨ y < x :=
  Order.comparabilityGraph_adj

/-- For $n \ge 2$, $\mathcal{R}^p(H_{n,n}) = n$ (`paper.tex`, line 607). -/
theorem prn_crownGraph {n : ℕ} (hn : 2 ≤ n) : prn (crownGraph n) = n := by
  have hdim : Order.posetDim (Order.StandardExample n) = n := Order.posetDim_standardExample hn
  have hge : n ≤ prn (crownGraph n) := by
    let ρ₀ := Order.comparabilityGraphTransitiveOrientation (Order.StandardExample n)
    have hle := posetDim_toPartialOrder_le_prn ρ₀
    have heq_dim := posetDim_eq_of_comparabilityGraph_eq ρ₀.toPartialOrder inferInstance
      ρ₀.comparabilityGraph_toPartialOrder
    rw [heq_dim, hdim] at hle
    exact hle
  have hle : prn (crownGraph n) ≤ n := by
    obtain ⟨L, hL⟩ := Order.exists_isRealizer_posetDim (P := Order.StandardExample n)
    let L' : Fin n → Order.StandardExample n → Order.StandardExample n → Prop :=
      fun i ↦ L (Fin.cast hdim.symm i)
    have hL' : Order.IsRealizer L' :=
      Order.IsRealizer.of_forall_isLinearOrder (fun i ↦ hL.isLinearOrder _) fun a b ↦ by
        rw [hL.le_iff]
        refine ⟨fun h i ↦ h _, fun h i ↦ ?_⟩
        have hi := h (Fin.cast hdim i)
        simpa [L'] using hi
    exact (IsPermutationallyRepresentable.of_isRealizer
      (inferInstance : PartialOrder (Order.StandardExample n)) rfl (by omega : 1 ≤ n) hL').prn_le
  omega

private lemma posetDim_standardExample_del_atom {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin (m + 1)) :
    Order.posetDim
      {v : Order.StandardExample (m + 1) | v ≠ Order.StandardExample.atom i₀} ≤ m := by
  let S := {v : Order.StandardExample (m + 1) | v ≠ Order.StandardExample.atom i₀}
  let rk : Fin m → S → ℤ := fun r x ↦
    let j : Fin (m + 1) := i₀.succAbove r
    if x.1.upper = false then
      if x.1.idx = j then (m : ℤ) + 1
      else if r.val = 0 then (x.1.idx.val : ℤ) - (m : ℤ) - 1
      else -(x.1.idx.val : ℤ) - 1
    else
      if x.1.idx = i₀ then (m : ℤ) + 2
      else if x.1.idx = j then (m : ℤ)
      else (m : ℤ) + 3 +
        (if r.val = 0 then (x.1.idx.val : ℤ) else (m : ℤ) + 1 - (x.1.idx.val : ℤ))
  have hrk_lo : ∀ (r : Fin m) (z : S), z.1.upper = false → rk r z ≤ (m : ℤ) + 1 := by
    intro r z hz; have := z.1.idx.isLt; simp only [rk, hz, ↓reduceIte]; split_ifs <;> omega
  have hrk_lo_ne : ∀ (r : Fin m) (z : S),
      z.1.upper = false → z.1.idx ≠ i₀.succAbove r → rk r z ≤ -1 := by
    intro r z hz hne; have := z.1.idx.isLt; simp only [rk, hz, hne, ↓reduceIte]
    split_ifs <;> omega
  have hrk_hi : ∀ (r : Fin m) (z : S), z.1.upper = true → (m : ℤ) ≤ rk r z := by
    intro r z hz; have := z.1.idx.isLt; simp only [rk, hz, Bool.true_eq_false, ↓reduceIte]
    split_ifs <;> omega
  have hrk_hi_ne : ∀ (r : Fin m) (z : S),
      z.1.upper = true → z.1.idx ≠ i₀.succAbove r → (m : ℤ) + 2 ≤ rk r z := by
    intro r z hz hne; have := z.1.idx.isLt; simp only [rk, hz, hne, Bool.true_eq_false, ↓reduceIte]
    split_ifs <;> omega
  have hrk_hi_ne_both : ∀ (r : Fin m) (z : S),
      z.1.upper = true → z.1.idx ≠ i₀ → z.1.idx ≠ i₀.succAbove r → (m : ℤ) + 3 ≤ rk r z := by
    intro r z hz hne0 hne; have := z.1.idx.isLt
    simp only [rk, hz, hne0, hne, Bool.true_eq_false, ↓reduceIte]; split_ifs <;> omega
  have hrk_inj : ∀ r : Fin m, Function.Injective (rk r) := by
    intro r x y hxy
    have hxi := x.1.idx.isLt
    have hyi := y.1.idx.isLt
    rcases hx_u : x.1.upper with _ | _ <;> rcases hy_u : y.1.upper with _ | _
    · simp only [rk, hx_u, hy_u, ↓reduceIte] at hxy
      split_ifs at hxy with hxj hyj hr0 hyj2 hr02 <;> try omega
      · exact Subtype.ext (Order.StandardExample.ext (hx_u.trans hy_u.symm) (hxj.trans hyj.symm))
      · exact Subtype.ext (Order.StandardExample.ext (hx_u.trans hy_u.symm) (Fin.ext (by omega)))
      · exact Subtype.ext (Order.StandardExample.ext (hx_u.trans hy_u.symm) (Fin.ext (by omega)))
    · have := hrk_lo r x hx_u; have := hrk_hi r y hy_u
      by_cases hxj : x.1.idx = i₀.succAbove r
      · have hyj : y.1.idx ≠ i₀.succAbove r := by
          intro hyj; have hyi0 : y.1.idx ≠ i₀ := hyj ▸ Fin.succAbove_ne i₀ r
          simp only [rk, hx_u, hy_u, hxj, hyj, Bool.true_eq_false, ↓reduceIte] at hxy
          omega
        have := hrk_hi_ne r y hy_u hyj; omega
      · have := hrk_lo_ne r x hx_u hxj; omega
    · have := hrk_hi r x hx_u; have := hrk_lo r y hy_u
      by_cases hyj : y.1.idx = i₀.succAbove r
      · have hxj : x.1.idx ≠ i₀.succAbove r := by
          intro hxj; have hxi0 : x.1.idx ≠ i₀ := hxj ▸ Fin.succAbove_ne i₀ r
          simp only [rk, hx_u, hy_u, hxj, hyj, Bool.true_eq_false, ↓reduceIte] at hxy
          omega
        have := hrk_hi_ne r x hx_u hxj; omega
      · have := hrk_lo_ne r y hy_u hyj; omega
    · simp only [rk, hx_u, hy_u, Bool.true_eq_false, ↓reduceIte] at hxy
      split_ifs at hxy <;> try omega
      all_goals exact Subtype.ext (Order.StandardExample.ext (hx_u.trans hy_u.symm)
        (Fin.ext (by grind)))
  let L : Fin m → S → S → Prop := fun r x y ↦ rk r x ≤ rk r y
  have hL : Order.IsRealizer L := by
    refine Order.IsRealizer.of_forall_isLinearOrder
      (fun r ↦
        { refl := fun _ ↦ le_refl _
          trans := fun _ _ _ ↦ le_trans
          antisymm := fun _ _ h1 h2 ↦ hrk_inj r (le_antisymm h1 h2)
          total := fun _ _ ↦ le_total _ _ })
      fun x y ↦ ?_
    refine ⟨fun hle r ↦ ?_, fun hall ↦ ?_⟩
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_refl _
      · rcases hlt.1 with heq | ⟨hxu, hyu, hne⟩
        · exact absurd (Subtype.ext heq) (ne_of_lt hlt)
        · dsimp only [L]
          by_cases hxj : x.1.idx = i₀.succAbove r
          · have hyj : y.1.idx ≠ i₀.succAbove r := fun h ↦ hne (hxj.trans h.symm)
            have := hrk_lo r x hxu; have := hrk_hi_ne r y hyu hyj; omega
          · have := hrk_lo_ne r x hxu hxj; have := hrk_hi r y hyu; omega
    · by_cases hxy : x = y
      · subst hxy; exact le_refl _
      · have h0 := hall ⟨0, by omega⟩
        have hxi := x.1.idx.isLt
        have hyi := y.1.idx.isLt
        rcases hx_u : x.1.upper with _ | _ <;> rcases hy_u : y.1.upper with _ | _
        · exfalso
          have hidx_ne : x.1.idx ≠ y.1.idx := fun h ↦
            hxy (Subtype.ext (Order.StandardExample.ext (hx_u.trans hy_u.symm) h))
          have hxi0 : x.1.idx ≠ i₀ := fun h ↦ x.2 (Order.StandardExample.ext hx_u h)
          obtain ⟨rx, hrx⟩ := Fin.exists_succAbove_eq hxi0
          have hrx_le := hall rx
          have hy_ne : y.1.idx ≠ i₀.succAbove rx := by rw [hrx]; exact hidx_ne.symm
          have h1' : rk rx x = (m : ℤ) + 1 := by
            simp only [rk, hx_u, hrx, ↓reduceIte]
          have h2' := hrk_lo_ne rx y hy_u hy_ne
          dsimp only [L] at hrx_le; omega
        · right
          refine ⟨hx_u, hy_u, fun hidx ↦ ?_⟩
          have hxi0 : x.1.idx ≠ i₀ := fun h ↦ x.2 (Order.StandardExample.ext hx_u h)
          obtain ⟨rx, hrx⟩ := Fin.exists_succAbove_eq hxi0
          have hyi0 : y.1.idx ≠ i₀ := hidx ▸ hxi0
          have hrx_le := hall rx
          have h1' : rk rx x = (m : ℤ) + 1 := by
            simp only [rk, hx_u, hrx, ↓reduceIte]
          have h2' : rk rx y = (m : ℤ) := by
            simp only [rk, hy_u, hyi0, hidx, hrx, Bool.true_eq_false, ↓reduceIte]
          dsimp only [L] at hrx_le; omega
        · exfalso
          by_cases hidx : x.1.idx = y.1.idx
          · have hyi0 : y.1.idx ≠ i₀ := fun h ↦ y.2 (Order.StandardExample.ext hy_u h)
            obtain ⟨ry, hry⟩ := Fin.exists_succAbove_eq hyi0
            let r' : Fin m := ⟨if ry.val = 0 then 1 else 0, by split_ifs <;> omega⟩
            have hr'_ne : r' ≠ ry := by
              intro h; have := congrArg Fin.val h; dsimp [r'] at this; split_ifs at this <;> omega
            have hj_ne : y.1.idx ≠ i₀.succAbove r' := by
              rw [← hry]
              exact Fin.succAbove_right_injective.ne hr'_ne.symm
            have hr'_le := hall r'
            have h1' := hrk_hi_ne r' x hx_u (hidx ▸ hj_ne)
            have h2' := hrk_lo_ne r' y hy_u hj_ne
            dsimp only [L] at hr'_le; omega
          · by_cases hyj0 : y.1.idx = i₀.succAbove ⟨0, by omega⟩
            · have hxj0 : x.1.idx ≠ i₀.succAbove ⟨0, by omega⟩ := fun h ↦ hidx (h.trans hyj0.symm)
              have h1' := hrk_hi_ne ⟨0, by omega⟩ x hx_u hxj0
              have h2' := hrk_lo ⟨0, by omega⟩ y hy_u
              dsimp only [L] at h0; omega
            · have h1' := hrk_hi ⟨0, by omega⟩ x hx_u
              have h2' := hrk_lo_ne ⟨0, by omega⟩ y hy_u hyj0
              dsimp only [L] at h0; omega
        · exfalso
          have hidx_ne : x.1.idx ≠ y.1.idx := fun h ↦
            hxy (Subtype.ext (Order.StandardExample.ext (hx_u.trans hy_u.symm) h))
          by_cases hyi0 : y.1.idx = i₀
          · have hxi0 : x.1.idx ≠ i₀ := fun h ↦ hidx_ne (h.trans hyi0.symm)
            obtain ⟨rx, hrx⟩ := Fin.exists_succAbove_eq hxi0
            let r' : Fin m := ⟨if rx.val = 0 then 1 else 0, by split_ifs <;> omega⟩
            have hr'_ne : r' ≠ rx := by
              intro h; have := congrArg Fin.val h; dsimp [r'] at this; split_ifs at this <;> omega
            have hx_ne : x.1.idx ≠ i₀.succAbove r' := by
              rw [← hrx]; exact Fin.succAbove_right_injective.ne hr'_ne.symm
            have hr'_le := hall r'
            have h1' := hrk_hi_ne_both r' x hx_u hxi0 hx_ne
            have h2' : rk r' y = (m : ℤ) + 2 := by
              simp only [rk, hy_u, hyi0, Bool.true_eq_false, ↓reduceIte]
            dsimp only [L] at hr'_le; omega
          · obtain ⟨ry, hry⟩ := Fin.exists_succAbove_eq hyi0
            have hx_ne : x.1.idx ≠ i₀.succAbove ry := fun h ↦ hidx_ne (h.trans hry)
            have hry_le := hall ry
            have h1' := hrk_hi_ne ry x hx_u hx_ne
            have h2' : rk ry y = (m : ℤ) := by
              simp only [rk, hy_u, hyi0, hry, Bool.true_eq_false, ↓reduceIte]
            dsimp only [L] at hry_le; omega
  exact Order.posetDim_le_iff_exists_isRealizer.mpr ⟨L, hL⟩

private lemma posetDim_standardExample_del_coatom {m : ℕ} (hm : 2 ≤ m) (i₀ : Fin (m + 1)) :
    Order.posetDim
      {v : Order.StandardExample (m + 1) | v ≠ Order.StandardExample.coatom i₀} ≤ m := by
  let S_atom := {v : Order.StandardExample (m + 1) | v ≠ Order.StandardExample.atom i₀}
  let S_coatom := {v : Order.StandardExample (m + 1) | v ≠ Order.StandardExample.coatom i₀}
  obtain ⟨L, hL⟩ := Order.posetDim_le_iff_exists_isRealizer.mp
    (posetDim_standardExample_del_atom hm i₀)
  let flip : S_coatom → S_atom := fun ⟨v, hv⟩ ↦
    ⟨⟨!v.upper, v.idx⟩, fun h ↦ by
      have hu := congrArg Order.StandardExample.upper h
      have hi := congrArg Order.StandardExample.idx h
      simp only [Order.StandardExample.upper_atom, Order.StandardExample.idx_atom,
        Bool.not_eq_false'] at hu hi
      exact hv (Order.StandardExample.ext
        (hu.trans (Order.StandardExample.upper_coatom i₀).symm)
        (hi.trans (Order.StandardExample.idx_coatom i₀).symm))⟩
  have hflip_inj : Function.Injective flip := by
    rintro ⟨⟨ux, ix⟩, _⟩ ⟨⟨uy, iy⟩, _⟩ h
    have h1 := congrArg (fun z : S_atom ↦ z.1.upper) h
    have h2 := congrArg (fun z : S_atom ↦ z.1.idx) h
    cases ux <;> cases uy <;> simp only [flip, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false] at h1 h2
    · exact Subtype.ext (Order.StandardExample.ext rfl h2)
    · exact Subtype.ext (Order.StandardExample.ext rfl h2)
  have hflip_le : ∀ x y : S_coatom, x ≤ y ↔ flip y ≤ flip x := by
    rintro ⟨⟨ux, ix⟩, _⟩ ⟨⟨uy, iy⟩, _⟩
    simp only [Subtype.mk_le_mk, flip]
    change (_ = _ ∨ _) ↔ (_ = _ ∨ _)
    cases ux <;> cases uy <;> simp [Order.StandardExample.ext_iff, eq_comm]
  let L' : Fin m → S_coatom → S_coatom → Prop := fun r x y ↦ L r (flip y) (flip x)
  have hL' : Order.IsRealizer L' :=
    Order.IsRealizer.of_forall_isLinearOrder
      (fun r ↦
        { refl := fun x ↦ (hL.isLinearOrder r).refl (flip x)
          trans := fun x y z h1 h2 ↦ (hL.isLinearOrder r).trans (flip z) (flip y) (flip x) h2 h1
          antisymm := fun x y h1 h2 ↦
            (hflip_inj ((hL.isLinearOrder r).antisymm (flip y) (flip x) h1 h2)).symm
          total := fun x y ↦ (hL.isLinearOrder r).total (flip y) (flip x) })
      fun x y ↦ by rw [hflip_le, hL.le_iff]
  exact Order.posetDim_le_iff_exists_isRealizer.mpr ⟨L', hL'⟩

/-- **Example 3** (`paper.tex`, line 606): for $n \ge 3$, the crown graph $H_{n,n}$ is
$n$-*prn*-irreducible. -/
theorem isPrnIrreducible_crownGraph {n : ℕ} (hn : 3 ≤ n) :
    IsKPrnIrreducible (crownGraph n) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  refine ⟨by omega, Order.isComparabilityGraph_comparabilityGraph (Order.StandardExample (m + 1)),
    prn_crownGraph (by omega), fun a ↦ ?_⟩
  have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm_sub]
  let H' := (crownGraph (m + 1)).induce {v : Order.StandardExample (m + 1) | v ≠ a}
  have hge : m ≤ prn H' := by
    let f : Order.StandardExample m → {v : Order.StandardExample (m + 1) | v ≠ a} := fun x ↦
      ⟨⟨x.upper, a.idx.succAbove x.idx⟩, fun h ↦
        Fin.succAbove_ne a.idx x.idx (congrArg (fun z ↦ z.idx) h)⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h1 : x.upper = y.upper := congrArg (fun z ↦ z.1.upper) hxy
      have h2 : a.idx.succAbove x.idx = a.idx.succAbove y.idx := congrArg (fun z ↦ z.1.idx) hxy
      exact Order.StandardExample.ext h1 (Fin.succAbove_right_injective h2)
    have hemb : crownGraph m ↪g H' :=
      ⟨⟨f, hf_inj⟩, fun {x y} ↦ by
        simp only [H', SimpleGraph.comap_adj, Function.Embedding.coeFn_mk, crownGraph,
          Order.comparabilityGraph_adj, Order.StandardExample.lt_iff, f]
        rcases x with ⟨ux, ix⟩; rcases y with ⟨uy, iy⟩
        cases ux <;> cases uy <;> simp⟩
    have hcomp_H' : H'.IsComparabilityGraph :=
      IsComparabilityGraph.of_embedding (Embedding.induce _)
        (Order.isComparabilityGraph_comparabilityGraph (Order.StandardExample (m + 1)))
    calc m = prn (crownGraph m) := (prn_crownGraph hm).symm
      _ ≤ prn H' := prn_le_of_embedding hemb
          (IsComparabilityGraph.exists_isPermutationallyRepresentable hcomp_H')
  have hle : prn H' ≤ m := by
    let S := {v : Order.StandardExample (m + 1) | v ≠ a}
    have hcomp_eq : Order.comparabilityGraph S = H' := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp [S, H', crownGraph, Order.comparabilityGraph_adj]
    rw [← hcomp_eq]
    have hdim : Order.posetDim S ≤ m := by
      rcases a with ⟨false | true, i₀⟩
      · exact posetDim_standardExample_del_atom hm i₀
      · exact posetDim_standardExample_del_coatom hm i₀
    let ρ' : (Order.comparabilityGraph S).TransitiveOrientation :=
      Order.comparabilityGraphTransitiveOrientation S
    have hdim' : @Order.posetDim S ρ'.toPartialOrder inferInstance ≤ m := by
      rw [posetDim_eq_of_comparabilityGraph_eq ρ'.toPartialOrder inferInstance
        ρ'.comparabilityGraph_toPartialOrder]
      exact hdim
    exact (prn_le_max_one_posetDim ρ').trans (Nat.max_le.mpr ⟨by omega, hdim'⟩)
  dsimp only [H'] at hge hle
  omega

end Example28

section Example29

/-- For $m \ge 3$, $\mathcal{R}^p(P_m) = 2$ (`paper.tex`, line 612). -/
theorem prn_pathGraph_of_three_le {m : ℕ} (hm : 3 ≤ m) : prn (pathGraph m) = 2 := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hnot_top : pathGraph m ≠ ⊤ := by
    intro htop
    have hadj : (pathGraph m).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
      rw [htop, top_adj]; intro h; injection h with h'; omega
    rw [pathGraph_adj] at hadj
    simp at hadj
  let W := PLift (Fin m)
  let rk0 : W → ℕ := fun x ↦ if x.down.val % 2 = 0 then x.down.val else x.down.val + 2
  let rk1 : W → ℕ := fun x ↦ m + 2 - (if x.down.val % 2 = 0 then x.down.val + 2 else x.down.val)
  have hrk0_inj : Function.Injective rk0 := by
    intro ⟨x⟩ ⟨y⟩ hxy
    dsimp only [rk0] at hxy; split_ifs at hxy <;> exact congrArg PLift.up (Fin.ext (by omega))
  have hrk1_inj : Function.Injective rk1 := by
    intro ⟨x⟩ ⟨y⟩ hxy; dsimp only [rk1] at hxy; have := x.isLt; have := y.isLt
    split_ifs at hxy <;> exact congrArg PLift.up (Fin.ext (by omega))
  let L : Fin 2 → W → W → Prop := fun i x y ↦
    if i = 0 then rk0 x ≤ rk0 y else rk1 x ≤ rk1 y
  have hlin : ∀ i, IsLinearOrder W (L i) := fun i ↦
    { refl := fun _ ↦ by dsimp [L]; split_ifs <;> exact le_refl _
      trans := fun _ _ _ h1 h2 ↦ by
        dsimp [L] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> exact le_trans h1 h2
      antisymm := fun a b h1 h2 ↦ by
        dsimp [L] at h1 h2; split_ifs at h1 h2
        · exact hrk0_inj (le_antisymm h1 h2)
        · exact hrk1_inj (le_antisymm h1 h2)
      total := fun a b ↦ by dsimp [L]; split_ifs <;> exact le_total _ _ }
  let P_fence : PartialOrder W :=
    { le := fun x y ↦ ∀ i, L i x y
      le_refl := fun x i ↦ (hlin i).refl x
      le_trans := fun a b c h1 h2 i ↦ (hlin i).trans a b c (h1 i) (h2 i)
      le_antisymm := fun a b h1 h2 ↦ (hlin 0).antisymm a b (h1 0) (h2 0) }
  let _ : PartialOrder W := P_fence
  have hL_real : Order.IsRealizer L :=
    Order.IsRealizer.of_forall_isLinearOrder hlin fun _ _ ↦ Iff.rfl
  have hcomp_eq : Order.comparabilityGraph W = (pathGraph m).comap PLift.down := by
    ext ⟨x⟩ ⟨y⟩
    simp only [Order.comparabilityGraph_adj, SimpleGraph.comap_adj, pathGraph_adj, lt_iff_le_and_ne]
    have hx := x.isLt; have hy := y.isLt
    refine ⟨fun hor ↦ ?_, fun hor ↦ ?_⟩
    · rcases hor with ⟨hle, hne⟩ | ⟨hle, hne⟩
      · have h0 := hle 0; have h1 := hle 1
        dsimp [L, rk0, rk1] at h0 h1
        have hv : x.val ≠ y.val := fun h ↦ hne (congrArg PLift.up (Fin.ext h))
        split_ifs at h0 h1 <;> omega
      · have h0 := hle 0; have h1 := hle 1
        dsimp [L, rk0, rk1] at h0 h1
        have hv : x.val ≠ y.val := fun h ↦ hne.symm (congrArg PLift.up (Fin.ext h))
        split_ifs at h0 h1 <;> omega
    · rcases hor with h1 | h2
      · by_cases hev : x.val % 2 = 0
        · left; refine ⟨fun i ↦ ?_, fun h ↦ by injection h with h'; subst h'; omega⟩
          fin_cases i <;> dsimp [L, rk0, rk1] <;> split_ifs <;> omega
        · right; refine ⟨fun i ↦ ?_, fun h ↦ by injection h with h'; subst h'; omega⟩
          fin_cases i <;> dsimp [L, rk0, rk1] <;> split_ifs <;> omega
      · by_cases hev : y.val % 2 = 0
        · right; refine ⟨fun i ↦ ?_, fun h ↦ by injection h with h'; subst h'; omega⟩
          fin_cases i <;> dsimp [L, rk0, rk1] <;> split_ifs <;> omega
        · left; refine ⟨fun i ↦ ?_, fun h ↦ by injection h with h'; subst h'; omega⟩
          fin_cases i <;> dsimp [L, rk0, rk1] <;> split_ifs <;> omega
  have hrep2 : IsPermutationallyRepresentable ((pathGraph m).comap PLift.down) 2 :=
    IsPermutationallyRepresentable.of_isRealizer P_fence hcomp_eq (by omega : 1 ≤ 2) hL_real
  have hiso_W : (pathGraph m).comap PLift.down ≃g pathGraph m := ⟨Equiv.plift, Iff.rfl⟩
  rw [← prn_congr hiso_W]
  have hge2 : 2 ≤ prn ((pathGraph m).comap PLift.down) := by
    have hpos := prn_pos ⟨2, hrep2⟩
    have hne1 : prn ((pathGraph m).comap PLift.down) ≠ 1 := fun h1 ↦ by
      have htopW : (pathGraph m).comap PLift.down = ⊤ := (prn_eq_one_iff_eq_top _).mp h1
      apply hnot_top
      ext x y
      have h1' := congrFun (congrFun (congrArg SimpleGraph.Adj htopW) ⟨x⟩) ⟨y⟩
      simpa [SimpleGraph.comap_adj, top_adj] using h1'
    omega
  have hle2 : prn ((pathGraph m).comap PLift.down) ≤ 2 := hrep2.prn_le
  omega

@[instance_reducible] private def dualPartialOrder {α : Type*} (P : PartialOrder α) :
    PartialOrder α where
  le a b := P.le b a
  lt a b := P.lt b a
  le_refl a := P.le_refl a
  le_trans _ _ _ h1 h2 := P.le_trans _ _ _ h2 h1
  lt_iff_le_not_ge _ _ := P.lt_iff_le_not_ge _ _
  le_antisymm _ _ h1 h2 := P.le_antisymm _ _ h2 h1

/-- For $n \ge 3$, $\mathcal{R}^p(C_{2n}) = 3$ (`paper.tex`, line 612). -/
theorem prn_evenCycle {n : ℕ} (hn : 3 ≤ n) : prn (cycleGraph (2 * n)) = 3 := by
  have _ : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have hbip := SimpleGraph.IsBipartite.cycleGraph_of_even (even_two_mul n)
  have hle3 : prn (cycleGraph (2 * n)) ≤ 3 := prn_evenCycle_le_three hn
  have hge3 : 3 ≤ prn (cycleGraph (2 * n)) := by
    by_contra hlt
    have hex := IsComparabilityGraph.exists_isPermutationallyRepresentable
      (isBipartite_isComparabilityGraph hbip)
    have hpos := prn_pos hex
    have hle2 : prn (cycleGraph (2 * n)) ≤ 2 := by omega
    have hrep2 : IsPermutationallyRepresentable (cycleGraph (2 * n)) 2 :=
      (prn_le_iff hex).mp hle2
    obtain ⟨P, L, hcomp, hL⟩ := hrep2.exists_partialOrder_realizer (by omega : 1 ≤ 2)
    let W := PLift (Fin (2 * n))
    let PW : PartialOrder W := @PartialOrder.lift W (Fin (2 * n)) P PLift.down PLift.down_injective
    let _ : PartialOrder W := PW
    let LW : Fin 2 → W → W → Prop := fun i a b ↦ L i a.down b.down
    have hLW : Order.IsRealizer LW :=
      Order.IsRealizer.of_forall_isLinearOrder (fun i ↦
        let inst := @Order.IsRealizer.isLinearOrder (Fin (2 * n)) P.toLE (Fin 2) L hL i
        { refl := fun a ↦ inst.refl a.down
          trans := fun a b c h1 h2 ↦ inst.trans a.down b.down c.down h1 h2
          antisymm := fun a b h1 h2 ↦ PLift.down_injective (inst.antisymm a.down b.down h1 h2)
          total := fun a b ↦ inst.total a.down b.down }) fun a b ↦
        @Order.IsRealizer.le_iff (Fin (2 * n)) P.toLE (Fin 2) L hL a.down b.down
    have hcompW : Order.comparabilityGraph W = (cycleGraph (2 * n)).comap PLift.down := by
      ext ⟨a⟩ ⟨b⟩
      simp only [Order.comparabilityGraph_adj, SimpleGraph.comap_adj]
      rw [← hcomp, Order.comparabilityGraph_adj]
      exact Iff.rfl
    let v : ℕ → W := fun k ↦ ⟨⟨k % (2 * n), Nat.mod_lt _ (by omega)⟩⟩
    have hadj_succ_PW : ∀ k : ℕ, k + 1 < 2 * n →
        @LT.lt W PW.toLT (v k) (v (k + 1)) ∨ @LT.lt W PW.toLT (v (k + 1)) (v k) := by
      intro k hk
      change (Order.comparabilityGraph W).Adj (v k) (v (k + 1))
      rw [hcompW, SimpleGraph.comap_adj, cycleGraph_adj']
      right
      have hvk : (v k).down.val = k := Nat.mod_eq_of_lt (by omega)
      have hvk1 : (v (k + 1)).down.val = k + 1 := Nat.mod_eq_of_lt hk
      rw [Fin.val_sub, hvk, hvk1]
      have heq : 2 * n - k + (k + 1) = 2 * n + 1 := by omega
      rw [heq, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    suffices hdir : ∀ (Q : PartialOrder W) (M : Fin 2 → W → W → Prop),
        @Order.IsRealizer W Q.toLE (Fin 2) M →
        @Order.comparabilityGraph W Q = (cycleGraph (2 * n)).comap PLift.down →
        @LT.lt W Q.toLT (v 0) (v 1) → False by
      rcases hadj_succ_PW 0 (by omega) with h01 | h10
      · exact hdir PW LW hLW hcompW h01
      · refine hdir (dualPartialOrder PW) (fun i a b ↦ LW i b a) ?_ ?_ h10
        · refine @Order.IsRealizer.of_forall_isLinearOrder W (dualPartialOrder PW).toLE (Fin 2) _
            (fun i ↦
              { refl := fun a ↦ (hLW.isLinearOrder i).refl a
                trans := fun a b c h1 h2 ↦ (hLW.isLinearOrder i).trans c b a h2 h1
                antisymm := fun a b h1 h2 ↦ ((hLW.isLinearOrder i).antisymm b a h1 h2).symm
                total := fun a b ↦ (hLW.isLinearOrder i).total b a })
            fun a b ↦ @Order.IsRealizer.le_iff W PW.toLE (Fin 2) LW hLW b a
        · ext a b
          simp only [Order.comparabilityGraph_adj]
          rw [← hcompW, Order.comparabilityGraph_adj]
          exact or_comm
    intro Q M hM hcompQ h01
    let _ : PartialOrder W := Q
    have hM0 := hM.isLinearOrder 0
    have hM1 := hM.isLinearOrder 1
    have hadj_succ : ∀ k : ℕ, k + 1 < 2 * n → (v k < v (k + 1) ∨ v (k + 1) < v k) := by
      intro k hk
      rw [← Order.comparabilityGraph_adj, hcompQ, SimpleGraph.comap_adj, cycleGraph_adj']
      right
      have hvk : (v k).down.val = k := Nat.mod_eq_of_lt (by omega)
      have hvk1 : (v (k + 1)).down.val = k + 1 := Nat.mod_eq_of_lt hk
      rw [Fin.val_sub, hvk, hvk1]
      have heq : 2 * n - k + (k + 1) = 2 * n + 1 := by omega
      rw [heq, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hnot_compQ : ∀ j k : ℕ, j + 2 ≤ k → k < 2 * n → (j = 0 → k + 1 < 2 * n) →
        ¬ (v j ≤ v k) ∧ ¬ (v k ≤ v j) := by
      intro j k hjk hk hwrap
      have hnot_adj : ¬ ((cycleGraph (2 * n)).comap PLift.down).Adj (v j) (v k) := by
        simp only [SimpleGraph.comap_adj, cycleGraph_adj']
        have hvj : (v j).down.val = j := Nat.mod_eq_of_lt (by omega)
        have hvk : (v k).down.val = k := Nat.mod_eq_of_lt hk
        rw [Fin.val_sub, Fin.val_sub, hvj, hvk]
        push Not
        refine ⟨?_, ?_⟩
        · have : (2 * n - k + j) % (2 * n) = 2 * n - k + j := Nat.mod_eq_of_lt (by omega)
          omega
        · have : (2 * n - j + k) % (2 * n) = k - j := by
            have heq : 2 * n - j + k = 2 * n + (k - j) := by omega
            rw [heq, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          omega
      rw [← hcompQ, Order.comparabilityGraph_adj] at hnot_adj
      push Not at hnot_adj
      exact ⟨fun hle ↦ hnot_adj.1 (lt_of_le_of_ne hle (fun h ↦ by
        have := congrArg (fun z : W ↦ z.down.val) h; dsimp [v] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk] at this; omega)),
        fun hle ↦ hnot_adj.2 (lt_of_le_of_ne hle (fun h ↦ by
        have := congrArg (fun z : W ↦ z.down.val) h; dsimp [v] at this
        rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)] at this; omega))⟩
    have halt_lt : ∀ k : ℕ, k + 1 < 2 * n →
        (k % 2 = 0 → v k < v (k + 1)) ∧ (k % 2 = 1 → v (k + 1) < v k) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨fun _ ↦ h01, fun h ↦ by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨ih0, ih1⟩ := ih (by omega)
        rcases hadj_succ (k + 1) hk with hlt | hgt
        · refine ⟨fun _ ↦ hlt, fun hodd ↦ ?_⟩
          exfalso
          have hprev : v k < v (k + 1) := ih0 (by omega)
          exact (hnot_compQ k (k + 2) (by omega) hk (fun _ ↦ by omega)).1
            (le_of_lt (lt_trans hprev hlt))
        · refine ⟨fun hev ↦ ?_, fun _ ↦ hgt⟩
          exfalso
          have hprev : v (k + 1) < v k := ih1 (by omega)
          exact (hnot_compQ k (k + 2) (by omega) hk (fun _ ↦ by omega)).2
            (le_of_lt (lt_trans hgt hprev))
    suffices hM_orient : ∀ (N : Fin 2 → W → W → Prop),
        Order.IsRealizer N → N 0 (v 0) (v 2) → False by
      rcases hM0.total (v 0) (v 2) with h02 | h20
      · exact hM_orient M hM h02
      · refine hM_orient ![M 1, M 0] ?_ ?_
        · refine Order.IsRealizer.of_forall_isLinearOrder
            (fun i : Fin 2 ↦ by fin_cases i <;> assumption) fun a b ↦ ?_
          rw [hM.le_iff]
          refine ⟨fun hall i ↦ by fin_cases i <;> [exact hall 1; exact hall 0],
            fun hall i ↦ by fin_cases i <;> [exact hall 1; exact hall 0]⟩
        · dsimp
          by_contra hnot
          have h20' : M 1 (v 2) (v 0) := (hM1.total (v 0) (v 2)).resolve_left hnot
          refine (hnot_compQ 0 2 (by omega) (by omega) (fun _ ↦ by omega)).2
            (hM.le_iff.mpr fun i ↦ ?_)
          fin_cases i
          · exact h20
          · exact h20'
    intro N hN hN02
    have hN0 := hN.isLinearOrder 0
    have hN1 := hN.isLinearOrder 1
    have hN1_20 : N 1 (v 2) (v 0) := by
      by_contra hnot
      have h02' : N 1 (v 0) (v 2) := (hN1.total (v 2) (v 0)).resolve_left hnot
      refine (hnot_compQ 0 2 (by omega) (by omega) (fun _ ↦ by omega)).1
        (hN.le_iff.mpr fun i ↦ ?_)
      fin_cases i
      · exact hN02
      · exact h02'
    have hind : ∀ r : ℕ, 2 * r + 1 < 2 * n →
        N 0 (v (2 * r)) (v (2 * r + 1)) ∧
        N 1 (v (2 * r)) (v (2 * r + 1)) ∧
        (1 ≤ r → N 0 (v (2 * r - 1)) (v (2 * r + 1)) ∧
                 N 1 (v (2 * r)) (v (2 * r - 2)) ∧
                 N 1 (v (2 * r + 1)) (v (2 * r - 2))) := by
      intro r
      induction r with
      | zero =>
        intro _
        exact ⟨hN.le_of_le 0 (le_of_lt h01), hN.le_of_le 1 (le_of_lt h01), fun h ↦ by omega⟩
      | succ r ih =>
        intro hr
        obtain ⟨ihN0_even, ihN1_even, ih_rest⟩ := ih (by omega)
        have hlt_a : v (2 * r + 2) < v (2 * r + 1) := (halt_lt (2 * r + 1) (by omega)).2 (by omega)
        have hlt_b : v (2 * r + 2) < v (2 * r + 3) := (halt_lt (2 * r + 2) hr).1 (by omega)
        have hN0_2r2_2r1 : N 0 (v (2 * r + 2)) (v (2 * r + 1)) := hN.le_of_le 0 (le_of_lt hlt_a)
        have hN1_2r2_2r1 : N 1 (v (2 * r + 2)) (v (2 * r + 1)) := hN.le_of_le 1 (le_of_lt hlt_a)
        have hN0_2r2_2r3 : N 0 (v (2 * r + 2)) (v (2 * r + 3)) := hN.le_of_le 0 (le_of_lt hlt_b)
        have hN1_2r2_2r3 : N 1 (v (2 * r + 2)) (v (2 * r + 3)) := hN.le_of_le 1 (le_of_lt hlt_b)
        have hN1_2r2_2r : N 1 (v (2 * r + 2)) (v (2 * r)) := by
          by_cases hr0 : r = 0
          · subst hr0; exact hN1_20
          · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
            by_contra hnot
            have hle1 : N 1 (v (2 * r)) (v (2 * r + 2)) :=
              (hN1.total (v (2 * r)) (v (2 * r + 2))).resolve_right hnot
            have hle0 : N 0 (v (2 * r + 2)) (v (2 * r)) := by
              by_contra hnot0
              have h0_2r_2r2 := (hN0.total (v (2 * r)) (v (2 * r + 2))).resolve_right hnot0
              exact (hnot_compQ (2 * r) (2 * r + 2) (by omega) (by omega) (fun _ ↦ by omega)).1
                (hN.le_iff.mpr fun i ↦ by fin_cases i <;> [exact h0_2r_2r2; exact hle1])
            have hlt_prev : v (2 * r) < v (2 * r - 1) := by
              have h' := (halt_lt (2 * r - 1) (by omega)).2 (by omega)
              have heq : 2 * r - 1 + 1 = 2 * r := by omega
              rwa [heq] at h'
            have hN0_2r_2rm1 : N 0 (v (2 * r)) (v (2 * r - 1)) := hN.le_of_le 0 (le_of_lt hlt_prev)
            have hN0_2r2_2rm1 : N 0 (v (2 * r + 2)) (v (2 * r - 1)) :=
              hN0.trans _ _ _ hle0 hN0_2r_2rm1
            have hlt_prev2 : v (2 * r - 2) < v (2 * r - 1) := by
              have h' := (halt_lt (2 * r - 2) (by omega)).1 (by omega)
              have heq : 2 * r - 2 + 1 = 2 * r - 1 := by omega
              rwa [heq] at h'
            have hN1_2rm2_2rm1 : N 1 (v (2 * r - 2)) (v (2 * r - 1)) :=
              hN.le_of_le 1 (le_of_lt hlt_prev2)
            have hN1_2r2_2rm1 : N 1 (v (2 * r + 2)) (v (2 * r - 1)) :=
              hN1.trans _ _ _ hN1_2r2_2r1
                (hN1.trans _ _ _ (ih_rest hr_pos).2.2 hN1_2rm2_2rm1)
            refine (hnot_compQ (2 * r - 1) (2 * r + 2) (by omega) (by omega) (fun _ ↦ by omega)).2
              (hN.le_iff.mpr fun i ↦ ?_)
            fin_cases i
            · exact hN0_2r2_2rm1
            · exact hN1_2r2_2rm1
        have hN0_2r_2r2 : N 0 (v (2 * r)) (v (2 * r + 2)) := by
          by_contra hnot0
          have hle0 := (hN0.total (v (2 * r + 2)) (v (2 * r))).resolve_right hnot0
          exact (hnot_compQ (2 * r) (2 * r + 2) (by omega) (by omega) (fun _ ↦ by omega)).2
            (hN.le_iff.mpr fun i ↦ by fin_cases i <;> [exact hle0; exact hN1_2r2_2r])
        have hN0_2r_2r3 : N 0 (v (2 * r)) (v (2 * r + 3)) :=
          hN0.trans _ _ _ hN0_2r_2r2 hN0_2r2_2r3
        have hN1_2r3_2r : N 1 (v (2 * r + 3)) (v (2 * r)) := by
          by_contra hnot1
          have hle1 := (hN1.total (v (2 * r)) (v (2 * r + 3))).resolve_right hnot1
          exact (hnot_compQ (2 * r) (2 * r + 3) (by omega) hr (fun _ ↦ by omega)).1
            (hN.le_iff.mpr fun i ↦ by fin_cases i <;> [exact hN0_2r_2r3; exact hle1])
        have hN1_2r3_2r1 : N 1 (v (2 * r + 3)) (v (2 * r + 1)) :=
          hN1.trans _ _ _ hN1_2r3_2r ihN1_even
        have hN0_2r1_2r3 : N 0 (v (2 * r + 1)) (v (2 * r + 3)) := by
          by_contra hnot0'
          have hle0' := (hN0.total (v (2 * r + 3)) (v (2 * r + 1))).resolve_right hnot0'
          exact (hnot_compQ (2 * r + 1) (2 * r + 3) (by omega) hr (fun _ ↦ by omega)).2
            (hN.le_iff.mpr fun i ↦ by fin_cases i <;> [exact hle0'; exact hN1_2r3_2r1])
        refine ⟨hN0_2r2_2r3, hN1_2r2_2r3, fun _ ↦ ?_⟩
        have h2r2_sub : 2 * (r + 1) - 2 = 2 * r := by omega
        have h2r1_sub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        have h2r3_sub : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
        rw [h2r2_sub, h2r1_sub, h2r3_sub]
        exact ⟨hN0_2r1_2r3, hN1_2r2_2r, hN1_2r3_2r⟩
    have hN0_0_last : ∀ r : ℕ, 2 * r + 1 < 2 * n → N 0 (v 0) (v (2 * r + 1)) := by
      intro r
      induction r with
      | zero => intro hr; exact (hind 0 hr).1
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := (hind (r + 1) hr).2.2 (by omega)
        have h2r1_sub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        have h2r3_sub : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
        rw [h2r1_sub, h2r3_sub] at h2
        exact hN0.trans _ _ _ h1 h2.1
    have hN1_even_0 : ∀ r : ℕ, 1 ≤ r → 2 * r + 1 < 2 * n → N 1 (v (2 * r)) (v 0) := by
      intro r
      induction r with
      | zero => intro h; omega
      | succ r ih =>
        intro _ hr
        by_cases hr0 : r = 0
        · subst hr0; exact hN1_20
        · have h1 := (hind (r + 1) hr).2.2 (by omega)
          have h2r2_sub : 2 * (r + 1) - 2 = 2 * r := by omega
          rw [h2r2_sub] at h1
          exact hN1.trans _ _ _ h1.2.1 (ih (by omega) (by omega))
    have hN0_fin : N 0 (v 0) (v (2 * n - 1)) := by
      have h := hN0_0_last (n - 1) (by omega)
      have heq : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
      rwa [heq] at h
    have hN1_fin : N 1 (v (2 * n - 1)) (v 0) := by
      have h := (hind (n - 1) (by omega)).2.2 (by omega)
      have heq1 : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
      have heq2 : 2 * (n - 1) - 2 = 2 * (n - 2) := by omega
      rw [heq1, heq2] at h
      exact hN1.trans _ _ _ h.2.2 (hN1_even_0 (n - 2) (by omega) (by omega))
    have hadj_wrap : ((cycleGraph (2 * n)).comap PLift.down).Adj (v 0) (v (2 * n - 1)) := by
      simp only [SimpleGraph.comap_adj, cycleGraph_adj']
      left
      have hv0 : (v 0).down.val = 0 := rfl
      have hvlast : (v (2 * n - 1)).down.val = 2 * n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_sub, hv0, hvlast]
      have : (2 * n - (2 * n - 1) + 0) % (2 * n) = 1 := by
        have : 2 * n - (2 * n - 1) + 0 = 1 := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      exact this
    rw [← hcompQ, Order.comparabilityGraph_adj] at hadj_wrap
    rcases hadj_wrap with hlt_w | hgt_w
    · have hN1_0_last : N 1 (v 0) (v (2 * n - 1)) := hN.le_of_le 1 (le_of_lt hlt_w)
      exact ne_of_lt hlt_w (hN1.antisymm _ _ hN1_0_last hN1_fin)
    · have hN0_last_0 : N 0 (v (2 * n - 1)) (v 0) := hN.le_of_le 0 (le_of_lt hgt_w)
      exact ne_of_gt hgt_w (hN0.antisymm _ _ hN0_fin hN0_last_0)
  omega

/-- **Example 4** (`paper.tex`, line 610): for $n \ge 3$, the cycle $C_{2n}$ is
$3$-*prn*-irreducible. -/
theorem isPrnIrreducible_evenCycle {n : ℕ} (hn : 3 ≤ n) :
    IsKPrnIrreducible (cycleGraph (2 * n)) 3 := by
  have _ : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨by omega, isBipartite_isComparabilityGraph
    (SimpleGraph.IsBipartite.cycleGraph_of_even (even_two_mul n)), prn_evenCycle hn, fun a ↦ ?_⟩
  let m := 2 * n - 1
  have hm : 5 ≤ m := by omega
  let H' := (cycleGraph (2 * n)).induce {v : Fin (2 * n) | v ≠ a}
  let f : Fin m → {v : Fin (2 * n) | v ≠ a} := fun k ↦
    ⟨a + ⟨k.val + 1, by omega⟩, fun h ↦ by
      have hsub := congrArg (· - a) h
      simp only [add_sub_cancel_left, sub_self] at hsub
      have hval := congrArg Fin.val hsub
      simp at hval⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have h1 := add_left_cancel (congrArg Subtype.val h)
    have h2 := congrArg Fin.val h1
    simp only at h2
    exact Fin.ext (by omega)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hya⟩
    let d : Fin (2 * n) := y - a
    have hd0 : d.val ≠ 0 := fun h ↦ hya (sub_eq_zero.mp (Fin.ext h))
    have hd_lt : d.val < 2 * n := d.isLt
    refine ⟨⟨d.val - 1, by omega⟩, Subtype.ext ?_⟩
    dsimp only [f]
    have hd_eq : (⟨d.val - 1 + 1, by omega⟩ : Fin (2 * n)) = d := by
      ext; dsimp [d]; omega
    rw [hd_eq]
    exact add_sub_cancel a y
  have hf_adj : ∀ k₁ k₂ : Fin m, H'.Adj (f k₁) (f k₂) ↔ (pathGraph m).Adj k₁ k₂ := by
    intro k₁ k₂
    simp only [H', SimpleGraph.comap_adj, Function.Embedding.coe_subtype, f, pathGraph_adj,
      cycleGraph_adj']
    have hsub1 : (a + ⟨k₁.val + 1, by omega⟩) - (a + ⟨k₂.val + 1, by omega⟩) =
        (⟨k₁.val + 1, by omega⟩ : Fin (2 * n)) - ⟨k₂.val + 1, by omega⟩ :=
      add_sub_add_left_eq_sub _ _ _
    have hsub2 : (a + ⟨k₂.val + 1, by omega⟩) - (a + ⟨k₁.val + 1, by omega⟩) =
        (⟨k₂.val + 1, by omega⟩ : Fin (2 * n)) - ⟨k₁.val + 1, by omega⟩ :=
      add_sub_add_left_eq_sub _ _ _
    simp only [hsub1, hsub2, Fin.val_sub]
    have hk1 := k₁.isLt; have hk2 := k₂.isLt
    by_cases heq : k₁.val = k₂.val
    · simp only [heq, Nat.sub_add_cancel (by omega : k₂.val + 1 ≤ 2 * n), Nat.mod_self,
        zero_ne_one, or_self, false_iff]
      omega
    · by_cases hle : k₂.val ≤ k₁.val
      · have h1 : (2 * n - (k₂.val + 1) + (k₁.val + 1)) % (2 * n) = k₁.val - k₂.val := by
          have heq1 : 2 * n - (k₂.val + 1) + (k₁.val + 1) = 2 * n + (k₁.val - k₂.val) := by omega
          rw [heq1, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * n - (k₁.val + 1) + (k₂.val + 1)) % (2 * n) =
            2 * n - (k₁.val + 1) + (k₂.val + 1) := Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (2 * n - (k₂.val + 1) + (k₁.val + 1)) % (2 * n) =
            2 * n - (k₂.val + 1) + (k₁.val + 1) := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * n - (k₁.val + 1) + (k₂.val + 1)) % (2 * n) = k₂.val - k₁.val := by
          have heq2 : 2 * n - (k₁.val + 1) + (k₂.val + 1) = 2 * n + (k₂.val - k₁.val) := by omega
          rw [heq2, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        omega
  have hiso : pathGraph m ≃g H' :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := fun {k₁ k₂} ↦ hf_adj k₁ k₂ }
  rw [← prn_congr hiso]
  exact prn_pathGraph_of_three_le (by omega)

end Example29

end Papers.arxiv_2401_01954
