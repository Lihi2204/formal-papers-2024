module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12876.Defs
public import Papers.arxiv_2405_12876.MatchingShrink

import Papers.arxiv_2405_12876.RootedForest
import Papers.arxiv_2405_12876.TJoinPolyhedron
import CslibFrontier.Algorithms.Lean.Euler.Circuit
import CslibFrontier.Algorithms.Lean.Euler.Handshake
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eulerian Tour Splicing, Branching Doubling, Forest Grafting, and OTSP Parity Correction

Implements the Eulerian walk, doubling, forest-grafting, and $O$-join parity-correction
constructions used in Sections 3 and 4 of Böhm–Friggstad–Mömke–Spoerhase (`arXiv:2405.12876`),
built on top of `Cslib.Algorithms.Lean.Euler.eulerCircuit` and our Edmonds–Johnson $T$-join
integrality theorem `exists_oJoin_cost_le`.

## Main results

- `branching_to_path`: converts an `s`-branching `B` containing `t` into an `s`-`t` walk covering
  `branchingVerts s B` of cost at most `2 * digraphArcCost c B - c s t` (used in Algorithms 2 and
  3, Lemmas 7 and 10).
- `graft_forest_into_paths`: doubles a `T'`-rooted spanning forest `F` and grafts its components
  into paths `P_0, ..., P_{k-1}` to yield a feasible `k`-TSPP solution of cost at most
  `ktsppCost c P + 2 * forestCost (edgeCostOfMetric c hc) F` (used in Algorithms 2, 3, Lemma 9).
- `otsp_parity_correction_projected` and `otsp_parity_correction`: Lemma 6 (`lem:parity`,
  `main.tex:334`) — given `o_i`-branchings `B_i` reaching `o_{i+1}` (directly on `V` or via
  colocated copies `π : W → V`), a `T'`-rooted spanning forest `F`, and a fractional cut-`≥ 1`
  vector `y`, constructs a feasible OTSP tour of cost at most
  `∑ i, digraphArcCost c (B i) + forestCost c F + sym2VecCost c y`.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators
open Cslib.Algorithms.Lean.Euler

section EulerianEngine

variable {V : Type*}

private theorem eqvGen_mono {α : Type*} {r₁ r₂ : α → α → Prop}
    (h : ∀ a b, r₁ a b → r₂ a b) {x y : α} (hxy : Relation.EqvGen r₁ x y) :
    Relation.EqvGen r₂ x y := by
  induction hxy with
  | rel a b hab => exact .rel a b (h a b hab)
  | refl a => exact .refl a
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private theorem list_map_toList_sum {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (f : α → β) : (s.toList.map f).sum = ∑ x ∈ s, f x := by
  classical
  have h1 := List.sum_toFinset f (Finset.nodup_toList s)
  rw [Finset.toList_toFinset] at h1
  exact h1.symm

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (f : α → List β) :
    ∀ l : List α, (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, List.sum_append, list_sum_flatMap f l]

private theorem pathCost_eq_sum_consecutivePairs (c : V → V → ℝ) :
    ∀ w : List V, pathCost c w = (w.consecutivePairs.map fun e ↦ c e.1 e.2).sum
  | [] => by simp
  | [_] => by simp
  | u :: v :: rest => by
    rw [pathCost_cons_cons, List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons,
      pathCost_eq_sum_consecutivePairs c (v :: rest)]

private theorem pathCost_map {W : Type*} (c : V → V → ℝ) (π : W → V) :
    ∀ w : List W, pathCost c (w.map π) = pathCost (fun u v ↦ c (π u) (π v)) w
  | [] => by simp
  | [_] => by simp
  | u :: v :: rest => by
    rw [List.map_cons, List.map_cons, pathCost_cons_cons, pathCost_cons_cons,
      ← List.map_cons, pathCost_map c π (v :: rest)]

private theorem cost_head_last_le_pathCost {c : V → V → ℝ} (hc : IsPseudometric c) :
    ∀ {w : List V} {s t : V}, w.head? = some s → w.getLast? = some t →
      c s t ≤ pathCost c w
  | [], _, _, hs, _ => by simp at hs
  | [a], s, t, hs, ht => by
    simp only [List.head?_cons, Option.some.injEq] at hs
    simp only [List.getLast?_singleton, Option.some.injEq] at ht
    subst hs; subst ht; simp [hc.self_eq_zero]
  | a :: b :: rest, s, t, hs, ht => by
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    have ht' : (b :: rest).getLast? = some t := by simpa using ht
    have ih := cost_head_last_le_pathCost hc (w := b :: rest) rfl ht'
    rw [pathCost_cons_cons]
    linarith [hc.triangle a b t]

private theorem exists_mem_consecutivePairs_of_mem :
    ∀ {a b : V} {bs : List V} {x : V}, x ∈ a :: b :: bs →
      ∃ p ∈ (a :: b :: bs).consecutivePairs, x = p.1 ∨ x = p.2
  | a, b, [], x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact ⟨(x, b), by simp, Or.inl rfl⟩
    · rcases List.mem_singleton.1 hx' with rfl
      exact ⟨(a, x), by simp, Or.inr rfl⟩
  | a, b, c :: cs, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact ⟨(x, b), by simp, Or.inl rfl⟩
    · obtain ⟨p, hp, hxp⟩ := exists_mem_consecutivePairs_of_mem hx'
      exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩

private theorem mem_of_isEulerCircuit_mem {H : List (V × V)} {u : V} {C : List V}
    (hC : IsEulerCircuit H u C) {x : V} (hx : x ∈ C) :
    x = u ∨ ∃ e ∈ H, x = e.1 ∨ x = e.2 := by
  obtain ⟨C₁, rfl⟩ := List.head?_eq_some_iff.1 hC.head
  cases C₁ with
  | nil => exact Or.inl (List.mem_singleton.1 hx)
  | cons b bs =>
    right
    obtain ⟨p, hp, hxp⟩ := exists_mem_consecutivePairs_of_mem hx
    obtain ⟨e, heH, hEq⟩ := List.mem_map.1 (hC.perm.subset (List.mem_map_of_mem hp))
    simp only [undirected, Sym2.eq_iff] at hEq
    refine ⟨e, heH, ?_⟩
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hxp with rfl | rfl
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    · rcases hxp with rfl | rfl
      · exact Or.inr h2.symm
      · exact Or.inl h1.symm

private theorem exists_splice_walk {c : V → V → ℝ} {w C : List V} {u : V}
    (hu : u ∈ w) (hC1 : C.head? = some u) (hC2 : C.getLast? = some u) :
    ∃ w' : List V, w'.head? = w.head? ∧ w'.getLast? = w.getLast? ∧ w.Sublist w' ∧
      (∀ x, x ∈ w' ↔ x ∈ w ∨ x ∈ C) ∧ pathCost c w' = pathCost c w + pathCost c C := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hu
  refine ⟨A ++ C ++ B, head?_append_append hC1, getLast?_append_append hC2, ?_, ?_, ?_⟩
  · obtain ⟨C₁, hC_eq⟩ := List.head?_eq_some_iff.1 hC1
    rw [hC_eq, List.append_assoc]
    have h1 : (u :: B).Sublist ((u :: C₁) ++ B) := by
      rw [List.cons_append]
      exact List.Sublist.cons_cons u (List.sublist_append_right C₁ B)
    exact (List.Sublist.refl A).append h1
  · intro x
    have huC : u ∈ C := List.mem_of_mem_head? hC1
    simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro ((hA | hC) | hB)
      · exact Or.inl (Or.inl hA)
      · exact Or.inr hC
      · exact Or.inl (Or.inr (Or.inr hB))
    · rintro ((hA | rfl | hB) | hC)
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr huC)
      · exact Or.inr hB
      · exact Or.inl (Or.inr hC)
  · rw [pathCost_eq_sum_consecutivePairs, pathCost_eq_sum_consecutivePairs,
      pathCost_eq_sum_consecutivePairs]
    have hp := consecutivePairs_append_append (A := A) (B := B) hC1 hC2
    simpa [List.map_append, List.sum_append] using (hp.map (fun e : V × V ↦ c e.1 e.2)).sum_eq

private theorem perm_filter_partition {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter (fun x ↦ !p x))
  | [] => List.Perm.refl []
  | a :: l => by
    have ih := perm_filter_partition p l
    cases h : p a
    · simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [List.filter_cons, h, Bool.not_true, ↓reduceIte, List.cons_append]
      exact ih.cons a

private theorem graft_even_multigraph [DecidableEq V] {c : V → V → ℝ}
    (hc_symm : ∀ u v, c u v = c v u) :
    ∀ (n : ℕ) (w : List V) (H : List (V × V)), H.length ≤ n →
      (∀ v, Even (degree H v)) →
      (∀ e ∈ H, ∃ u ∈ w, Relation.EqvGen (fun a b ↦ (a, b) ∈ H) e.1 u) →
      ∃ w' : List V, w'.head? = w.head? ∧ w'.getLast? = w.getLast? ∧ w.Sublist w' ∧
        (∀ e ∈ H, e.1 ∈ w' ∧ e.2 ∈ w') ∧
        (∀ x ∈ w', x ∈ w ∨ ∃ e ∈ H, x = e.1 ∨ x = e.2) ∧
        pathCost c w' = pathCost c w + (H.map fun e ↦ c e.1 e.2).sum := by
  intro n
  induction n with
  | zero =>
    intro w H hlen _ _
    have hnil : H = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
    subst hnil
    exact ⟨w, rfl, rfl, List.Sublist.refl w, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ hx ↦ Or.inl hx, by simp⟩
  | succ n ih =>
    intro w H hlen heven hconn
    classical
    cases H with
    | nil =>
      exact ⟨w, rfl, rfl, List.Sublist.refl w, fun _ h ↦ (List.not_mem_nil h).elim,
        fun _ hx ↦ Or.inl hx, by simp⟩
    | cons e₀ rest =>
      let H' := e₀ :: rest
      obtain ⟨u₀, hu₀w, hu₀_conn⟩ := hconn e₀ List.mem_cons_self
      let inComp : V → Prop := fun x ↦ Relation.EqvGen (fun a b ↦ (a, b) ∈ H') x u₀
      let p : V × V → Bool := fun e ↦ decide (inComp e.1)
      let H₁ : List (V × V) := H'.filter p
      let H₂ : List (V × V) := H'.filter (fun e ↦ !p e)
      have hperm : H'.Perm (H₁ ++ H₂) := perm_filter_partition p H'
      have hinComp_edge : ∀ e ∈ H', inComp e.1 ↔ inComp e.2 := by
        intro e he
        exact ⟨fun h ↦ .trans _ _ _ (.symm _ _ (.rel _ _ he)) h,
          fun h ↦ .trans _ _ _ (.rel _ _ he) h⟩
      have he₀_H₁ : e₀ ∈ H₁ :=
        List.mem_filter.2 ⟨List.mem_cons_self, by
          simp only [p, inComp, decide_eq_true_eq]
          exact hu₀_conn⟩
      have hH₂_len : H₂.length ≤ n := by
        have h1 : H'.length = H₁.length + H₂.length := by
          simpa [List.length_append] using hperm.length_eq
        have hlen' : H'.length ≤ n + 1 := hlen
        have hpos : 0 < H₁.length := List.length_pos_of_mem he₀_H₁
        omega
      have hdeg_split : ∀ x, degree H' x = degree H₁ x + degree H₂ x := by
        intro x
        rw [← degree_append]
        exact degree_eq_of_perm (hperm.map undirected) x
      have hdeg_zero_H₁ : ∀ x, ¬ inComp x → degree H₁ x = 0 := by
        intro x hx
        suffices ∀ l : List (V × V), (∀ e ∈ l, e ∈ H₁) → degree l x = 0 from
          this H₁ (fun _ h ↦ h)
        intro l hl
        induction l with
        | nil => rfl
        | cons e l ih_l =>
          rw [degree_cons, ih_l (fun f hf ↦ hl f (List.mem_cons_of_mem _ hf)), add_zero]
          have he₁ := hl e List.mem_cons_self
          have heH' : e ∈ H' := (List.mem_filter.1 he₁).1
          have h1 : inComp e.1 := by simpa [p] using (List.mem_filter.1 he₁).2
          have h2 : inComp e.2 := (hinComp_edge e heH').1 h1
          have hne1 : x ≠ e.1 := fun h ↦ hx (h ▸ h1)
          have hne2 : x ≠ e.2 := fun h ↦ hx (h ▸ h2)
          simp [ends, hne1, hne2]
      have hdeg_zero_H₂ : ∀ x, inComp x → degree H₂ x = 0 := by
        intro x hx
        suffices ∀ l : List (V × V), (∀ e ∈ l, e ∈ H₂) → degree l x = 0 from
          this H₂ (fun _ h ↦ h)
        intro l hl
        induction l with
        | nil => rfl
        | cons e l ih_l =>
          rw [degree_cons, ih_l (fun f hf ↦ hl f (List.mem_cons_of_mem _ hf)), add_zero]
          have he₂ := hl e List.mem_cons_self
          have heH' : e ∈ H' := (List.mem_filter.1 he₂).1
          have h1 : ¬ inComp e.1 := by simpa [p] using (List.mem_filter.1 he₂).2
          have h2 : ¬ inComp e.2 := fun h ↦ h1 ((hinComp_edge e heH').2 h)
          have hne1 : x ≠ e.1 := fun h ↦ h1 (h ▸ hx)
          have hne2 : x ≠ e.2 := fun h ↦ h2 (h ▸ hx)
          simp [ends, hne1, hne2]
      have heven₁ : ∀ x, Even (degree H₁ x) := by
        intro x
        by_cases hx : inComp x
        · have h := hdeg_split x; rw [hdeg_zero_H₂ x hx, add_zero] at h; rw [← h]; exact heven x
        · rw [hdeg_zero_H₁ x hx]; exact ⟨0, rfl⟩
      have heven₂ : ∀ x, Even (degree H₂ x) := by
        intro x
        by_cases hx : inComp x
        · rw [hdeg_zero_H₂ x hx]; exact ⟨0, rfl⟩
        · have h := hdeg_split x; rw [hdeg_zero_H₁ x hx, zero_add] at h; rw [← h]; exact heven x
      have heqv_H₁ : ∀ x y, Relation.EqvGen (fun a b ↦ (a, b) ∈ H') x y → inComp x →
          Relation.EqvGen (fun a b ↦ (a, b) ∈ H₁) x y := by
        intro x y hxy
        induction hxy with
        | rel a b hab =>
          intro ha
          exact .rel a b (List.mem_filter.2 ⟨hab, by simp [p, ha]⟩)
        | refl a => intro _; exact .refl a
        | symm a b hab ih_e =>
          intro hb
          have ha : inComp a := .trans _ _ _ hab hb
          exact .symm _ _ (ih_e ha)
        | trans a b c hab hbc ih1 ih2 =>
          intro ha
          have hb : inComp b := .trans _ _ _ (.symm _ _ hab) ha
          exact .trans _ _ _ (ih1 ha) (ih2 hb)
      have heqv_H₂ : ∀ x y, Relation.EqvGen (fun a b ↦ (a, b) ∈ H') x y → ¬ inComp x →
          Relation.EqvGen (fun a b ↦ (a, b) ∈ H₂) x y := by
        intro x y hxy
        induction hxy with
        | rel a b hab =>
          intro ha
          exact .rel a b (List.mem_filter.2 ⟨hab, by simp [p, ha]⟩)
        | refl a => intro _; exact .refl a
        | symm a b hab ih_e =>
          intro hb
          have ha : ¬ inComp a := fun h ↦ hb (.trans _ _ _ (.symm _ _ hab) h)
          exact .symm _ _ (ih_e ha)
        | trans a b c hab hbc ih1 ih2 =>
          intro ha
          have hb : ¬ inComp b := fun h ↦ ha (.trans _ _ _ hab h)
          exact .trans _ _ _ (ih1 ha) (ih2 hb)
      have hconn₁ : ∀ e ∈ H₁, Relation.EqvGen (fun a b ↦ (a, b) ∈ H₁) e.1 u₀ := by
        intro e he
        have h1 : inComp e.1 := by simpa [p] using (List.mem_filter.1 he).2
        exact heqv_H₁ e.1 u₀ h1 h1
      let C := eulerCircuit H₁ u₀
      have hC : IsEulerCircuit H₁ u₀ C := isEulerCircuit_eulerCircuit heven₁ hconn₁
      have hC_cost : pathCost c C = (H₁.map fun e ↦ c e.1 e.2).sum := by
        rw [pathCost_eq_sum_consecutivePairs]
        exact sum_map_consecutivePairs_eq hc_symm hC
      obtain ⟨w₁, hw₁_h, hw₁_l, hw₁_sub, hw₁_mem, hw₁_cost⟩ :=
        exists_splice_walk (c := c) hu₀w hC.head hC.getLast
      have hconn₂ : ∀ e ∈ H₂, ∃ u ∈ w₁, Relation.EqvGen (fun a b ↦ (a, b) ∈ H₂) e.1 u := by
        intro e he
        have heH' : e ∈ H' := (List.mem_filter.1 he).1
        have hnot : ¬ inComp e.1 := by simpa [p] using (List.mem_filter.1 he).2
        obtain ⟨u, huw, hconn_u⟩ := hconn e heH'
        exact ⟨u, (hw₁_mem u).2 (Or.inl huw), heqv_H₂ e.1 u hconn_u hnot⟩
      obtain ⟨w₂, hw₂_h, hw₂_l, hw₂_sub, hw₂_edges, hw₂_mem, hw₂_cost⟩ :=
        ih w₁ H₂ hH₂_len heven₂ hconn₂
      refine ⟨w₂, hw₂_h.trans hw₁_h, hw₂_l.trans hw₁_l, hw₁_sub.trans hw₂_sub, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 (hperm.subset he) with he₁ | he₂
        · have h1 : e.1 ∈ C := mem_of_isEulerCircuit hC (hconn₁ e he₁)
          have h2 : e.2 ∈ C := mem_of_isEulerCircuit hC
            (.trans _ _ _ (.symm _ _ (.rel _ _ he₁)) (hconn₁ e he₁))
          exact ⟨hw₂_sub.subset ((hw₁_mem _).2 (Or.inr h1)),
            hw₂_sub.subset ((hw₁_mem _).2 (Or.inr h2))⟩
        · exact hw₂_edges e he₂
      · intro x hx
        rcases hw₂_mem x hx with hx₁ | ⟨e, he₂, hxe⟩
        · rcases (hw₁_mem x).1 hx₁ with hxw | hxC
          · exact Or.inl hxw
          · rcases mem_of_isEulerCircuit_mem hC hxC with rfl | ⟨e, he₁, hxe⟩
            · exact Or.inl hu₀w
            · exact Or.inr ⟨e, (List.mem_filter.1 he₁).1, hxe⟩
        · exact Or.inr ⟨e, (List.mem_filter.1 he₂).1, hxe⟩
      · have hsum_perm : (H'.map fun e ↦ c e.1 e.2).sum =
            (H₁.map fun e ↦ c e.1 e.2).sum + (H₂.map fun e ↦ c e.1 e.2).sum := by
          simpa [List.map_append, List.sum_append] using
            (hperm.map (fun e : V × V ↦ c e.1 e.2)).sum_eq
        linarith

private theorem exists_simple_digraph_path {B : Digraph V} {s t : V}
    (hreach : Relation.ReflTransGen B.Adj s t) :
    ∃ P : List V, P.head? = some s ∧ P.getLast? = some t ∧ P.Nodup ∧
      ∀ e ∈ P.consecutivePairs, B.Adj e.1 e.2 := by
  classical
  have hex_walk : ∃ n : ℕ, ∃ P : List V, P.length = n ∧ P.head? = some s ∧
      P.getLast? = some t ∧ ∀ e ∈ P.consecutivePairs, B.Adj e.1 e.2 := by
    induction hreach with
    | refl => exact ⟨1, [s], rfl, rfl, rfl, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, P, hlen, hh, hl, hadj⟩ := ih
      refine ⟨n + 1, P ++ [c], by simp [hlen], ?_, by simp, ?_⟩
      · cases P with
        | nil => simp at hh
        | cons a as => simpa using hh
      · obtain ⟨P₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
        have hcp : ((P₀ ++ [b]) ++ [c]).consecutivePairs =
            (P₀ ++ [b]).consecutivePairs ++ [(b, c)] := by
          rw [List.append_assoc, List.singleton_append, consecutivePairs_append_cons]
          simp
        rw [hcp]
        intro e he
        rcases List.mem_append.1 he with h1 | h2
        · exact hadj e h1
        · rw [List.mem_singleton.1 h2]; exact hbc
  let n₀ := Nat.find hex_walk
  obtain ⟨P, hlen, hh, hl, hadj⟩ := Nat.find_spec hex_walk
  refine ⟨P, hh, hl, ?_, hadj⟩
  by_contra hdup
  have hex_rep : ∃ (A C D : List V) (x : V), P = A ++ x :: C ++ x :: D := by
    clear hlen hh hl hadj
    induction P with
    | nil => exact (hdup List.nodup_nil).elim
    | cons a l ih =>
      rw [List.nodup_cons] at hdup
      push Not at hdup
      by_cases ha : a ∈ l
      · obtain ⟨C, D, rfl⟩ := List.append_of_mem ha
        exact ⟨[], C, D, a, rfl⟩
      · obtain ⟨A, C, D, x, rfl⟩ := ih (hdup ha)
        exact ⟨a :: A, C, D, x, rfl⟩
  obtain ⟨A, C, D, x, rfl⟩ := hex_rep
  let P' := A ++ x :: D
  have hlt : P'.length < n₀ := by
    have : P'.length < (A ++ x :: C ++ x :: D).length := by simp [P']
    omega
  have hh' : P'.head? = some s := by
    cases A with
    | nil => simpa [P'] using hh
    | cons a as => simpa [P'] using hh
  have hl' : P'.getLast? = some t := by
    have h1 : (A ++ x :: C ++ x :: D).getLast? = (x :: D).getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
    have h2 : P'.getLast? = (x :: D).getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
    rw [h2, ← h1, hl]
  have hadj' : ∀ e ∈ P'.consecutivePairs, B.Adj e.1 e.2 := by
    intro e he
    rw [consecutivePairs_append_cons] at he
    have hbig : (A ++ x :: C ++ x :: D).consecutivePairs =
        (A ++ [x]).consecutivePairs ++ (x :: C ++ [x]).consecutivePairs ++
          (x :: D).consecutivePairs := by
      rw [consecutivePairs_append_cons (A ++ x :: C) x D,
        List.append_assoc, List.cons_append, consecutivePairs_append_cons A x (C ++ [x])]
    apply hadj e
    rw [hbig]
    rcases List.mem_append.1 he with h1 | h2
    · exact List.mem_append_left _ (List.mem_append_left _ h1)
    · exact List.mem_append_right _ h2
  exact Nat.find_min hex_walk hlt ⟨P', rfl, hh', hl', hadj'⟩

private theorem nodup_consecutivePairs_of_nodup {P : List V} (h : P.Nodup) :
    P.consecutivePairs.Nodup := by
  have hmap : P.consecutivePairs.map Prod.fst = P.dropLast := by
    clear h
    induction P with
    | nil => simp
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b bs =>
        rw [List.consecutivePairs_cons_cons, List.map_cons, ih]
        simp
  have hsub : P.dropLast.Sublist P := List.dropLast_sublist P
  have hnd : (P.consecutivePairs.map Prod.fst).Nodup := by
    rw [hmap]; exact h.sublist hsub
  exact List.Nodup.of_map Prod.fst hnd

private theorem branching_path_and_remainder [Fintype V]
    {s t : V} {B : Digraph V} (ht : t ∈ branchingVerts s B) :
    ∃ (P₀ : List V) (R : List (V × V)),
      P₀.head? = some s ∧ P₀.getLast? = some t ∧
      (∀ v ∈ P₀, v ∈ branchingVerts s B) ∧
      (∀ e ∈ R, B.Adj e.1 e.2) ∧
      (∀ v ∈ branchingVerts s B, ∃ u ∈ P₀, Relation.EqvGen (fun a b ↦ (a, b) ∈ R) v u) ∧
      (∀ v ∈ branchingVerts s B, v ∈ P₀ ∨ ∃ e ∈ R, v = e.1 ∨ v = e.2) ∧
      (∀ c : V → V → ℝ, pathCost c P₀ + (R.map fun e ↦ c e.1 e.2).sum = digraphArcCost c B) := by
  classical
  obtain ⟨P₀, hh, hl, hnd, hadj⟩ := exists_simple_digraph_path (mem_branchingVerts.1 ht)
  let Rfin : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter fun p ↦ B.Adj p.1 p.2 ∧ p ∉ P₀.consecutivePairs
  let R : List (V × V) := Rfin.toList
  have hR_mem : ∀ p, p ∈ R ↔ B.Adj p.1 p.2 ∧ p ∉ P₀.consecutivePairs := by
    intro p; simp [R, Rfin]
  have hP₀_reach : ∀ v ∈ P₀, v ∈ branchingVerts s B := by
    intro v hv
    obtain ⟨l, hP₀_eq⟩ := List.head?_eq_some_iff.1 hh
    rw [hP₀_eq] at hv hadj
    rw [mem_branchingVerts]
    have hstep : ∀ x y, (x, y) ∈ (s :: l).consecutivePairs → B.Adj x y := fun x y h ↦ hadj (x, y) h
    clear hP₀_eq hh hl hnd hadj R Rfin hR_mem ht
    induction l generalizing s with
    | nil =>
      rw [List.mem_singleton.1 hv]
    | cons b bs ih =>
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact .refl
      · exact .head (hstep s b (by simp))
          (ih (s := b) hv' (fun x y h ↦ hstep x y (List.mem_cons_of_mem _ h)))
  have hR_conn : ∀ v ∈ branchingVerts s B,
      ∃ u ∈ P₀, Relation.EqvGen (fun a b ↦ (a, b) ∈ R) v u := by
    intro v hv
    rw [mem_branchingVerts] at hv
    induction hv with
    | refl => exact ⟨s, List.mem_of_mem_head? hh, .refl s⟩
    | @tail a b _ hab ih =>
      by_cases hcp : (a, b) ∈ P₀.consecutivePairs
      · exact ⟨b, (mem_of_mem_consecutivePairs hcp).2, .refl b⟩
      · obtain ⟨u, huP, hconn⟩ := ih
        have habR : (a, b) ∈ R := (hR_mem (a, b)).2 ⟨hab, hcp⟩
        exact ⟨u, huP, .trans _ _ _ (.symm _ _ (.rel a b habR)) hconn⟩
  have hR_cov : ∀ v ∈ branchingVerts s B, v ∈ P₀ ∨ ∃ e ∈ R, v = e.1 ∨ v = e.2 := by
    intro v hv
    rw [mem_branchingVerts] at hv
    rcases Relation.ReflTransGen.cases_tail hv with rfl | ⟨a, _, hav⟩
    · exact Or.inl (List.mem_of_mem_head? hh)
    · by_cases hcp : (a, v) ∈ P₀.consecutivePairs
      · exact Or.inl (mem_of_mem_consecutivePairs hcp).2
      · exact Or.inr ⟨(a, v), (hR_mem (a, v)).2 ⟨hav, hcp⟩, Or.inr rfl⟩
  refine ⟨P₀, R, hh, hl, hP₀_reach, fun e he ↦ ((hR_mem e).1 he).1, hR_conn, hR_cov, fun c ↦ ?_⟩
  rw [pathCost_eq_sum_consecutivePairs, digraphArcCost_eq_sum]
  have hnd_cp : P₀.consecutivePairs.Nodup := nodup_consecutivePairs_of_nodup hnd
  have hsum_P₀ : (P₀.consecutivePairs.map fun e ↦ c e.1 e.2).sum =
      ∑ e ∈ P₀.consecutivePairs.toFinset, c e.1 e.2 := (List.sum_toFinset _ hnd_cp).symm
  have hsum_R : (R.map fun e ↦ c e.1 e.2).sum = ∑ e ∈ Rfin, c e.1 e.2 :=
    list_map_toList_sum Rfin fun e ↦ c e.1 e.2
  rw [hsum_P₀, hsum_R, ← Finset.sum_union]
  · congr 1
    ext p
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Rfin]
    constructor
    · rintro (h1 | ⟨h2, _⟩)
      · exact hadj p h1
      · exact h2
    · intro hB_p
      by_cases hcp : p ∈ P₀.consecutivePairs
      · exact Or.inl hcp
      · exact Or.inr ⟨hB_p, hcp⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.1 hp2).2.2 (List.mem_toFinset.1 hp1)

/-- Converts an `s`-branching `B` containing `t` into an `s`-`t` walk covering precisely
`branchingVerts s B` with cost at most `2 * digraphArcCost c B - c s t` (used in Algorithms 2 and
3, Lemmas 7 and 10, `main.tex:374`, `main.tex:387`, `main.tex:438`). -/
theorem branching_to_path [Fintype V] {D : Digraph V} {c : V → V → ℝ}
    (hc : IsPseudometric c) {s t : V} {B : Digraph V} (hB : IsRootedBranching D s B)
    (ht : t ∈ branchingVerts s B) :
    ∃ P : List V, P.head? = some s ∧ P.getLast? = some t ∧
      (∀ v : V, v ∈ P ↔ v ∈ branchingVerts s B) ∧
      pathCost c P ≤ 2 * digraphArcCost c B - c s t := by
  classical
  obtain ⟨P₀, R, hh, hl, hP₀_reach, hR_adj, hR_conn, hR_cov, hcost⟩ :=
    branching_path_and_remainder ht
  let H := R ++ R
  have heven : ∀ x, Even (degree H x) := fun x ↦ by
    rw [degree_append]; exact ⟨degree R x, rfl⟩
  have hconn : ∀ e ∈ H, ∃ u ∈ P₀, Relation.EqvGen (fun a b ↦ (a, b) ∈ H) e.1 u := by
    intro e he
    have heR : e ∈ R := by rcases List.mem_append.1 he with h | h <;> exact h
    have hu_reach : e.1 ∈ branchingVerts s B :=
      mem_branchingVerts.2 (hB.reachable_tail e.1 e.2 (hR_adj e heR))
    obtain ⟨u, huP, hEqv⟩ := hR_conn e.1 hu_reach
    exact ⟨u, huP, eqvGen_mono (fun a b hab ↦ List.mem_append_left R hab) hEqv⟩
  obtain ⟨P, hPh, hPl, hPsub, hPedges, hPmem, hPcost⟩ :=
    graft_even_multigraph hc.symm H.length P₀ H le_rfl heven hconn
  refine ⟨P, hPh.trans hh, hPl.trans hl, fun v ↦ ⟨?_, ?_⟩, ?_⟩
  · intro hvP
    rcases hPmem v hvP with hv₀ | ⟨e, heH, hve⟩
    · exact hP₀_reach v hv₀
    · have heR : e ∈ R := by rcases List.mem_append.1 heH with h | h <;> exact h
      have hadj := hR_adj e heR
      have h1 := hB.reachable_tail e.1 e.2 hadj
      rcases hve with rfl | rfl
      · exact mem_branchingVerts.2 h1
      · exact mem_branchingVerts.2 (h1.tail hadj)
  · intro hvB
    rcases hR_cov v hvB with hv₀ | ⟨e, heR, hve⟩
    · exact hPsub.subset hv₀
    · have hed := hPedges e (List.mem_append_left R heR)
      rcases hve with rfl | rfl
      · exact hed.1
      · exact hed.2
  · have hHcost : (H.map fun e ↦ c e.1 e.2).sum = 2 * (R.map fun e ↦ c e.1 e.2).sum := by
      simp [H, List.map_append, List.sum_append]; ring
    have htri : c s t ≤ pathCost c P₀ := cost_head_last_le_pathCost hc hh hl
    have hBcost := hcost c
    linarith

private noncomputable def orientSym2 (e : Sym2 V) : V × V :=
  let a := (sym2_exists_eq e).choose
  let b := (sym2_exists_eq e).choose_spec.choose
  (a, b)

private theorem orientSym2_spec (e : Sym2 V) : s((orientSym2 e).1, (orientSym2 e).2) = e :=
  (sym2_exists_eq e).choose_spec.choose_spec.symm

private theorem ends_orientSym2_eq_ite [DecidableEq V] {e : Sym2 V} (hnd : ¬ e.IsDiag) (v : V) :
    ends v (orientSym2 e) = if v ∈ e then 1 else 0 := by
  have hspec := orientSym2_spec e
  have hne : (orientSym2 e).1 ≠ (orientSym2 e).2 := by
    rw [← hspec, Sym2.mk_isDiag_iff] at hnd; exact hnd
  have hmem : v ∈ e ↔ v = (orientSym2 e).1 ∨ v = (orientSym2 e).2 := by
    simpa [Sym2.mem_iff] using congrArg (v ∈ ·) hspec.symm
  dsimp only [ends]
  split_ifs with h1 h2 <;> try rfl
  · exact (hne (h1.symm.trans h2)).elim
  · exact (hne (h1.symm.trans h2)).elim
  · exact (‹v ∉ e› (hmem.2 (Or.inl h1))).elim
  · exact (‹v ∉ e› (hmem.2 (Or.inr ‹_›))).elim
  · exact ((hmem.1 ‹v ∈ e›).elim h1 ‹_›).elim

/-- Doubles a `T'`-rooted spanning forest `F` and grafts each component into a path covering its
root terminal, producing a feasible `k`-TSPP solution of cost at most
`ktsppCost c P + 2 * forestCost (edgeCostOfMetric c hc) F` (used in Algorithms 2 and 3 and
Lemma 9 / `lem:simple`, `main.tex:377`, `main.tex:415`, `main.tex:441`). -/
theorem graft_forest_into_paths [Fintype V] [DecidableEq V] {k : ℕ}
    {c : V → V → ℝ} (hc : IsPseudometric c)
    {s t : Fin k → V} {P : Fin k → List V}
    (hhead : ∀ i, (P i).head? = some (s i))
    (hlast : ∀ i, (P i).getLast? = some (t i))
    {F : SimpleGraph V}
    (hF : IsRootedSpanningForest ⊤
      (Finset.univ.filter fun v : V ↦ ∃ i : Fin k, v ∈ P i) F) :
    ∃ P' : Fin k → List V, IsKTSPPSolution s t P' ∧
      ktsppCost c P' ≤ ktsppCost c P + 2 * forestCost (edgeCostOfMetric c hc) F := by
  classical
  let owner : ∀ v : V, Fin k := fun v ↦
    (Finset.mem_filter.1 (terminalOf_mem hF v)).2.choose
  have howner_mem : ∀ v : V, terminalOf hF v ∈ P (owner v) := fun v ↦
    (Finset.mem_filter.1 (terminalOf_mem hF v)).2.choose_spec
  have howner_reach : ∀ {u v : V}, F.Reachable u v → owner u = owner v := by
    intro u v huv
    have hterm : terminalOf hF u = terminalOf hF v := (terminalOf_eq_iff hF).2 huv
    simp only [owner, hterm]
  let edgeOwner : Sym2 V → Fin k := fun e ↦ owner (orientSym2 e).1
  let bucketFin : Fin k → Finset (Sym2 V) :=
    fun i ↦ F.edgeFinset.filter fun e ↦ edgeOwner e = i
  let Elist : Fin k → List (V × V) := fun i ↦ (bucketFin i).toList.map orientSym2
  let H : Fin k → List (V × V) := fun i ↦ Elist i ++ Elist i
  have hwalk_in_H : ∀ {u v : V}, F.Reachable u v →
      Relation.EqvGen (fun a b ↦ (a, b) ∈ H (owner u)) u v := by
    intro u v ⟨walk⟩
    induction walk with
    | nil => exact .refl _
    | @cons a b d hab _ ih =>
      have hown : owner a = owner b := howner_reach hab.reachable
      have he_mem : s(a, b) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.2 hab
      have hspec := orientSym2_spec s(a, b)
      have he_own : edgeOwner s(a, b) = owner a := by
        dsimp only [edgeOwner]
        rcases Sym2.eq_iff.1 hspec with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]
        · rw [h1]; exact hown.symm
      have hor_in : orientSym2 s(a, b) ∈ H (owner a) := by
        refine List.mem_append_left _ (List.mem_map.2 ⟨s(a, b), ?_, rfl⟩)
        exact Finset.mem_toList.2 (Finset.mem_filter.2 ⟨he_mem, he_own⟩)
      have hstep : Relation.EqvGen (fun x y ↦ (x, y) ∈ H (owner a)) a b := by
        rcases Sym2.eq_iff.1 hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have heq : orientSym2 s(a, b) = (a, b) := Prod.ext h1 h2
          exact .rel a b (heq ▸ hor_in)
        · have heq : orientSym2 s(a, b) = (b, a) := Prod.ext h1 h2
          exact .symm _ _ (.rel b a (heq ▸ hor_in))
      rw [hown] at hstep ⊢
      exact .trans _ _ _ hstep ih
  have hex_i : ∀ i : Fin k, ∃ w : List V, w.head? = some (s i) ∧ w.getLast? = some (t i) ∧
      (P i).Sublist w ∧ (∀ e ∈ H i, e.1 ∈ w ∧ e.2 ∈ w) ∧
      pathCost c w = pathCost c (P i) + 2 * ∑ e ∈ bucketFin i, edgeCostOfMetric c hc e := by
    intro i
    have heven : ∀ x, Even (degree (H i) x) := fun x ↦ by
      rw [degree_append]; exact ⟨degree (Elist i) x, rfl⟩
    have hconn : ∀ e ∈ H i, ∃ u ∈ P i, Relation.EqvGen (fun a b ↦ (a, b) ∈ H i) e.1 u := by
      intro e he
      have heE : e ∈ Elist i := by rcases List.mem_append.1 he with h | h <;> exact h
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 heE
      have hbf := Finset.mem_filter.1 (Finset.mem_toList.1 hs₀)
      have hi_eq : owner (orientSym2 s₀).1 = i := hbf.2
      refine ⟨terminalOf hF (orientSym2 s₀).1, ?_, ?_⟩
      · rw [← hi_eq]; exact howner_mem _
      · rw [← hi_eq]; exact hwalk_in_H (reachable_terminalOf hF _)
    obtain ⟨w, hwh, hwl, hwsub, hwedges, _, hwcost⟩ :=
      graft_even_multigraph hc.symm (H i).length (P i) (H i) le_rfl heven hconn
    refine ⟨w, hwh.trans (hhead i), hwl.trans (hlast i), hwsub, hwedges, ?_⟩
    have hHcost : ((H i).map fun e ↦ c e.1 e.2).sum =
        2 * ∑ e ∈ bucketFin i, edgeCostOfMetric c hc e := by
      have hEcost : ((Elist i).map fun e ↦ c e.1 e.2).sum =
          ∑ e ∈ bucketFin i, edgeCostOfMetric c hc e := by
        dsimp only [Elist]
        rw [List.map_map, ← list_map_toList_sum]
        congr 1
        refine List.map_congr_left fun e _ ↦ ?_
        dsimp only [Function.comp_def]
        rw [← edgeCostOfMetric_mk c hc, orientSym2_spec]
      simp only [H, List.map_append, List.sum_append, hEcost]
      ring
    linarith
  let P' : Fin k → List V := fun i ↦ (hex_i i).choose
  have hP'_spec := fun i ↦ (hex_i i).choose_spec
  refine ⟨P', ⟨fun i ↦ (hP'_spec i).1, fun i ↦ (hP'_spec i).2.1, fun v ↦ ?_⟩, ?_⟩
  · let i := owner v
    refine ⟨i, ?_⟩
    by_cases hv : v = terminalOf hF v
    · rw [hv]
      exact (hP'_spec i).2.2.1.subset (howner_mem v)
    · have hreach := reachable_terminalOf hF v
      generalize ht_eq : terminalOf hF v = tv at hv hreach
      obtain ⟨walk⟩ := hreach
      cases walk with
      | nil => exact (hv rfl).elim
      | @cons _ w _ hvw _ =>
        have he_mem : s(v, w) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.2 hvw
        have hspec := orientSym2_spec s(v, w)
        have he_own : edgeOwner s(v, w) = i := by
          dsimp only [edgeOwner, i]
          rcases Sym2.eq_iff.1 hspec with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]
          · rw [h1]; exact (howner_reach hvw.reachable).symm
        have hor_in : orientSym2 s(v, w) ∈ H i :=
          List.mem_append_left _ (List.mem_map.2 ⟨s(v, w),
            Finset.mem_toList.2 (Finset.mem_filter.2 ⟨he_mem, he_own⟩), rfl⟩)
        have hed := (hP'_spec i).2.2.2.1 _ hor_in
        rcases Sym2.eq_iff.1 hspec with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ hed.1
        · exact h2 ▸ hed.2
  · rw [ktsppCost_eq_sum, ktsppCost_eq_sum, forestCost_eq_sum]
    have hsum : ∑ i : Fin k, pathCost c (P' i) =
        (∑ i : Fin k, pathCost c (P i)) +
        2 * ∑ i : Fin k, ∑ e ∈ bucketFin i, edgeCostOfMetric c hc e := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (hP'_spec i).2.2.2.2
    have hpart : ∑ i : Fin k, ∑ e ∈ bucketFin i, edgeCostOfMetric c hc e =
        ∑ e ∈ F.edgeFinset, edgeCostOfMetric c hc e :=
      Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := edgeOwner)
        (fun _ _ ↦ Finset.mem_univ _) (edgeCostOfMetric c hc)
    linarith

private theorem sublist_erase_of_not_mem [DecidableEq V] {l t : List V} {x : V}
    (hx : x ∉ l) (hsub : l.Sublist t) : l.Sublist (t.erase x) := by
  induction hsub with
  | slnil => exact List.Sublist.slnil
  | @cons l₁ t₁ y h ih =>
    by_cases hyx : y = x
    · subst hyx; simpa [List.erase_cons_head] using h
    · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hyx)]
      exact List.Sublist.cons y (ih hx)
  | @cons_cons l₁ t₁ y h ih =>
    have hyx : y ≠ x := fun hEq ↦ hx (hEq ▸ List.mem_cons_self)
    have hxl₁ : x ∉ l₁ := fun hmem ↦ hx (List.mem_cons_of_mem y hmem)
    rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hyx)]
    exact List.Sublist.cons_cons y (ih hxl₁)

private theorem shortcut_sublist_nodup {l W : List V} (hl : l.Nodup) (hsub : l.Sublist W) :
    ∃ tour : List V, tour.Sublist W ∧ tour.Nodup ∧ (∀ v, v ∈ tour ↔ v ∈ W) ∧ l.Sublist tour := by
  classical
  induction hsub with
  | slnil => exact ⟨[], List.Sublist.slnil, List.nodup_nil, fun _ ↦ Iff.rfl, List.Sublist.slnil⟩
  | @cons l₁ W₁ x h ih =>
    obtain ⟨tour₁, hsub₁, hnd₁, hmem₁, hl₁⟩ := ih hl
    by_cases hx : x ∈ tour₁
    · refine ⟨tour₁, List.Sublist.cons x hsub₁, hnd₁, fun v ↦ ?_, hl₁⟩
      rw [hmem₁ v, List.mem_cons]
      exact ⟨Or.inr, fun hv ↦ hv.elim (fun hEq ↦ hEq ▸ (hmem₁ x).1 hx) id⟩
    · refine ⟨x :: tour₁, List.Sublist.cons_cons x hsub₁, List.nodup_cons.2 ⟨hx, hnd₁⟩,
        fun v ↦ ?_, List.Sublist.cons x hl₁⟩
      simp [hmem₁ v]
  | @cons_cons l₁ W₁ x h ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨tour₁, hsub₁, hnd₁, hmem₁, hl₁⟩ := ih hl.2
    refine ⟨x :: tour₁.erase x,
      List.Sublist.cons_cons x ((List.erase_sublist (a := x) (l := tour₁)).trans hsub₁),
      List.nodup_cons.2 ⟨hnd₁.not_mem_erase, hnd₁.erase x⟩, fun v ↦ ?_,
      List.Sublist.cons_cons x (sublist_erase_of_not_mem hl.1 hl₁)⟩
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [hvx, List.mem_erase_of_ne hvx, hmem₁ v]

private theorem sublist_of_sublist_append_singleton_ne {l A : List V} {x : V}
    (hsub : l.Sublist (A ++ [x])) (hlast : l.getLast? ≠ some x) : l.Sublist A := by
  have hrev : l.reverse.Sublist (x :: A.reverse) := by
    simpa [List.reverse_append] using hsub.reverse
  generalize hlr : l.reverse = lr at hrev
  cases hrev with
  | cons _ h' => exact List.reverse_sublist.1 (hlr.symm ▸ h')
  | @cons_cons l' _ _ _ =>
    exfalso
    apply hlast
    have hhead : l.reverse.head? = some x := by rw [hlr]; rfl
    simpa [List.head?_reverse] using hhead

private theorem concatWalk_spec {c : V → V → ℝ} {w₁ w₂ : List V} {a b d : V}
    (h1h : w₁.head? = some a) (h1l : w₁.getLast? = some b)
    (h2h : w₂.head? = some b) (h2l : w₂.getLast? = some d) :
    let w := w₁.dropLast ++ w₂
    w.head? = some a ∧ w.getLast? = some d ∧ w₁.Sublist w ∧ w₂.Sublist w ∧
      (∀ x, x ∈ w ↔ x ∈ w₁ ∨ x ∈ w₂) ∧ pathCost c w = pathCost c w₁ + pathCost c w₂ := by
  obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 h1l
  obtain ⟨B, hB⟩ := List.head?_eq_some_iff.1 h2h
  have hdrop : w₁.dropLast = A := by
    rw [hA, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
  have h2ne : w₂ ≠ [] := by rw [hB]; exact List.cons_ne_nil _ _
  have hw_eq : w₁.dropLast ++ w₂ = A ++ b :: B := by rw [hdrop, hB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases A with
    | nil =>
      rw [hA, List.nil_append, List.head?_cons, Option.some.injEq] at h1h
      rw [hw_eq, List.nil_append, List.head?_cons, h1h]
    | cons x xs =>
      rw [hA, List.cons_append, List.head?_cons] at h1h
      rw [hw_eq, List.cons_append, List.head?_cons, h1h]
  · rw [List.getLast?_append_of_ne_nil _ h2ne, h2l]
  · rw [hw_eq, hA]
    exact (List.Sublist.refl A).append (List.Sublist.cons_cons b (List.nil_sublist B))
  · exact List.sublist_append_right _ _
  · intro x
    rw [hw_eq, hA, hB]
    simp only [List.mem_append, List.mem_cons]
    tauto
  · rw [hw_eq, pathCost_append c A B b, ← hA, ← hB]

private theorem fold_otsp_paths {k : ℕ} (hk : 0 < k) {c : V → V → ℝ}
    (o : Fin k → V) (ho : Function.Injective o) (P' : Fin k → List V)
    (hhead : ∀ i : Fin k, (P' i).head? = some (o i))
    (hlast : ∀ i : Fin k, (P' i).getLast? = some (o ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩)) :
    ∀ m : ℕ, (hm : 1 ≤ m) → (hmk : m ≤ k) →
      ∃ W : List V, W.head? = some (o ⟨0, hk⟩) ∧
        W.getLast? = some (o ⟨m % k, Nat.mod_lt _ hk⟩) ∧
        ((List.finRange m).map fun j ↦ o ⟨j.1, lt_of_lt_of_le j.2 hmk⟩).Sublist W ∧
        (∀ i : Fin k, i.1 < m → ∀ v ∈ P' i, v ∈ W) ∧
        pathCost c W = ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i ↦ i.1 < m),
          pathCost c (P' i) := by
  intro m hm hmk
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨P' ⟨0, hk⟩, hhead ⟨0, hk⟩, hlast ⟨0, hk⟩, ?_, ?_, ?_⟩
      · have hmem : o ⟨0, hk⟩ ∈ P' ⟨0, hk⟩ := List.mem_of_mem_head? (hhead ⟨0, hk⟩)
        have hfr : List.finRange 1 = [⟨0, by omega⟩] := rfl
        rw [hfr, List.map_singleton]
        exact List.singleton_sublist.2 hmem
      · intro i hi v hv
        have hi0 : i = ⟨0, hk⟩ := Fin.ext (show i.1 = 0 by omega)
        exact hi0 ▸ hv
      · have hf : (Finset.univ : Finset (Fin k)).filter (fun i ↦ i.1 < 1) = {⟨0, hk⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hf, Finset.sum_singleton]
    · have hm1 : 1 ≤ m := by omega
      have hmlt : m < k := by omega
      obtain ⟨W₁, hW₁h, hW₁l, hW₁sub, hW₁cov, hW₁cost⟩ := ih hm1 (by omega)
      let idx : Fin k := ⟨m, hmlt⟩
      have hm_mod : m % k = m := Nat.mod_eq_of_lt hmlt
      have hW₁l' : W₁.getLast? = some (o idx) := by
        simpa [idx, hm_mod] using hW₁l
      have hconcat := concatWalk_spec (c := c) hW₁h hW₁l' (hhead idx) (hlast idx)
      refine ⟨W₁.dropLast ++ P' idx, hconcat.1, hconcat.2.1, ?_, ?_, ?_⟩
      · have hfr : (List.finRange (m + 1)).map (fun j ↦ o ⟨j.1, lt_of_lt_of_le j.2 hmk⟩) =
            ((List.finRange m).map fun j ↦ o ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩) ++ [o idx] := by
          rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
          rfl
        rw [hfr]
        obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 hW₁l'
        obtain ⟨B, hB⟩ := List.head?_eq_some_iff.1 (hhead idx)
        have hdrop : W₁.dropLast = A := by
          rw [hA, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
        rw [hdrop, hB]
        have hsubA : ((List.finRange m).map fun j ↦ o ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩).Sublist
            A := by
          rw [hA] at hW₁sub
          refine sublist_of_sublist_append_singleton_ne hW₁sub ?_
          have hne_nil : ((List.finRange m).map fun j ↦ o ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩) ≠
              [] := by simp; omega
          rw [List.getLast?_eq_some_getLast hne_nil]
          intro hEq
          have hlast_eq : (((List.finRange m).map
              fun j ↦ o ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩).getLast hne_nil) =
              o ⟨m - 1, by omega⟩ := by
            rw [List.getLast_eq_getElem]
            simp
          rw [hlast_eq] at hEq
          have hfin : (⟨m - 1, by omega⟩ : Fin k) = idx := ho (Option.some.inj hEq)
          have : m - 1 = m := congrArg Fin.val hfin
          omega
        exact hsubA.append (List.Sublist.cons_cons (o idx) (List.nil_sublist B))
      · intro i hi v hv
        by_cases him : i.1 < m
        · exact (hconcat.2.2.2.2.1 v).2 (Or.inl (hW₁cov i him v hv))
        · have heq : i = idx := Fin.ext (show i.1 = m by omega)
          exact (hconcat.2.2.2.2.1 v).2 (Or.inr (heq ▸ hv))
      · have hfilt : (Finset.univ : Finset (Fin k)).filter (fun i ↦ i.1 < m + 1) =
            insert idx ((Finset.univ : Finset (Fin k)).filter fun i ↦ i.1 < m) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]; omega
        have hnot : idx ∉ (Finset.univ : Finset (Fin k)).filter fun i ↦ i.1 < m := by
          simp [idx]
        rw [hfilt, Finset.sum_insert hnot, hconcat.2.2.2.2.2, hW₁cost, add_comm]

/-- **Projected Lemma 6 (`lem:parity`, `main.tex:300`, `main.tex:334`)**: handles digraphs (in
particular `s' i`-branchings) `B_i` defined on an auxiliary vertex set `W` (such as the colocated
split-terminal graph `V ⊕ Fin k`) projected to `V` via `π : W → V` with pulled-back pseudometric
`c'(u, v) = I.cost (π u) (π v)`. -/
theorem otsp_parity_correction_projected [Fintype V] [DecidableEq V] {W : Type*} [Fintype W]
    {k : ℕ} (I : OTSPInstance V k) (π : W → V) (s' t' : Fin k → W)
    (hs' : ∀ i : Fin k, π (s' i) = I.ordered i)
    (ht' : ∀ i : Fin k, π (t' i) = I.ordered ⟨(i.1 + 1) % k, Nat.mod_lt _ I.hk⟩)
    (B : Fin k → Digraph W)
    (hreach : ∀ i : Fin k, t' i ∈ branchingVerts (s' i) (B i))
    (F : SimpleGraph V)
    (hF : IsRootedSpanningForest ⊤
      (Finset.univ.biUnion fun i : Fin k ↦ (branchingVerts (s' i) (B i)).image π) F)
    {y : Sym2 V → ℝ} (hy_nn : ∀ e, 0 ≤ y e)
    (hy_cut : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → 1 ≤ sym2CutSum U y) :
    ∃ tour : List V, IsOTSPTour I.ordered tour ∧
      tourCost I.cost tour ≤
        (∑ i : Fin k, digraphArcCost (fun u v ↦ I.cost (π u) (π v)) (B i)) +
        forestCost (edgeCostOfMetric I.cost I.isPseudometric) F +
        sym2VecCost (edgeCostOfMetric I.cost I.isPseudometric) y := by
  classical
  let c := I.cost
  let hc := I.isPseudometric
  let cW : W → W → ℝ := fun u v ↦ c (π u) (π v)
  let o := I.ordered
  have hk : 0 < k := I.hk
  let next : Fin k → Fin k := fun i ↦ ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
  have hbr := fun i : Fin k ↦ branching_path_and_remainder (hreach i)
  let P_W : Fin k → List W := fun i ↦ (hbr i).choose
  let R_W : Fin k → List (W × W) := fun i ↦ (hbr i).choose_spec.choose
  have hPW_h : ∀ i, (P_W i).head? = some (s' i) := fun i ↦ (hbr i).choose_spec.choose_spec.1
  have hPW_l : ∀ i, (P_W i).getLast? = some (t' i) := fun i ↦ (hbr i).choose_spec.choose_spec.2.1
  have hRW_conn : ∀ i, ∀ v ∈ branchingVerts (s' i) (B i),
      ∃ u ∈ P_W i, Relation.EqvGen (fun a b ↦ (a, b) ∈ R_W i) v u :=
    fun i ↦ (hbr i).choose_spec.choose_spec.2.2.2.2.1
  have hB_cost : ∀ i, pathCost cW (P_W i) + ((R_W i).map fun e ↦ cW e.1 e.2).sum =
      digraphArcCost cW (B i) :=
    fun i ↦ (hbr i).choose_spec.choose_spec.2.2.2.2.2.2 cW
  -- Project `P_W i` and `R_W i` to `V` via `π`!
  let P' : Fin k → List V := fun i ↦ (P_W i).map π
  let R : Fin k → List (V × V) := fun i ↦ (R_W i).map fun e ↦ (π e.1, π e.2)
  have hP'_h : ∀ i, (P' i).head? = some (o i) := fun i ↦ by
    simp [P', List.head?_map, hPW_h i, hs' i, o]
  have hP'_l : ∀ i, (P' i).getLast? = some (o (next i)) := fun i ↦ by
    simp [P', List.getLast?_map, hPW_l i, ht' i, o, next]
  have hR_conn : ∀ i, ∀ v ∈ (branchingVerts (s' i) (B i)).image π,
      ∃ u ∈ P' i, Relation.EqvGen (fun a b ↦ (a, b) ∈ R i) v u := by
    intro i v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨u, hu, hEqv⟩ := hRW_conn i w hw
    refine ⟨π u, List.mem_map_of_mem hu, ?_⟩
    clear hv hw hu
    induction hEqv with
    | rel a b hab => exact .rel (π a) (π b) (List.mem_map.2 ⟨(a, b), hab, rfl⟩)
    | refl a => exact .refl (π a)
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  have hB_cost_proj : ∀ i, pathCost c (P' i) + ((R i).map fun e ↦ c e.1 e.2).sum =
      digraphArcCost cW (B i) := by
    intro i
    have h1 : pathCost c (P' i) = pathCost cW (P_W i) := pathCost_map c π (P_W i)
    have h2 : ((R i).map fun e ↦ c e.1 e.2).sum = ((R_W i).map fun e ↦ cW e.1 e.2).sum := by
      simp [R, List.map_map, Function.comp_def, cW]
    rw [h1, h2, hB_cost i]
  obtain ⟨W₀, hW₀h, hW₀l, hW₀sub, hW₀cov, hW₀cost⟩ :=
    fold_otsp_paths hk o I.ordered_injective P' hP'_h hP'_l k hk le_rfl
  have hW₀l' : W₀.getLast? = some (o ⟨0, hk⟩) := by simpa [Nat.mod_self] using hW₀l
  have hW₀sub' : (List.ofFn o).Sublist W₀ := by
    have hEq : List.ofFn o = (List.finRange k).map fun j ↦ o ⟨j.1, j.2⟩ := by
      rw [← List.ofFn_eq_map]
    simpa [hEq] using hW₀sub
  have hW₀cost' : pathCost c W₀ = ∑ i : Fin k, pathCost c (P' i) := by
    have hf : (Finset.univ : Finset (Fin k)).filter (fun i ↦ i.1 < k) = Finset.univ := by
      ext i; simp
    rwa [hf] at hW₀cost
  let F_list : List (V × V) := F.edgeFinset.toList.map orientSym2
  let R_list : List (V × V) := (List.finRange k).flatMap R
  let F'_list : List (V × V) := R_list ++ F_list
  have hR_list_cost : (R_list.map fun e ↦ c e.1 e.2).sum =
      ∑ i : Fin k, ((R i).map fun e ↦ c e.1 e.2).sum := by
    dsimp only [R_list]
    rw [List.map_flatMap, list_sum_flatMap]
    have hfr : (List.finRange k).toFinset = Finset.univ := by ext i; simp
    rw [← hfr, ← List.sum_toFinset _ (List.nodup_finRange k)]
  have hF_list_cost : (F_list.map fun e ↦ c e.1 e.2).sum =
      forestCost (edgeCostOfMetric c hc) F := by
    dsimp only [F_list]
    rw [forestCost_eq_sum, List.map_map, ← list_map_toList_sum]
    congr 1
    refine List.map_congr_left fun e _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [← edgeCostOfMetric_mk c hc, orientSym2_spec]
  have hV_conn_F' : ∀ v : V, ∃ u ∈ W₀, Relation.EqvGen (fun a b ↦ (a, b) ∈ F'_list) v u := by
    intro v
    have hvt_reach : F.Reachable v (terminalOf hF v) := reachable_terminalOf hF v
    have hvt_mem := terminalOf_mem hF v
    generalize ht_eq : terminalOf hF v = t at hvt_reach hvt_mem
    have hvt_eqv : Relation.EqvGen (fun a b ↦ (a, b) ∈ F'_list) v t := by
      clear ht_eq hvt_mem
      obtain ⟨walk⟩ := hvt_reach
      induction walk with
      | nil => exact .refl _
      | @cons a b d hab _ ih =>
        have he_mem : s(a, b) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.2 hab
        have hspec := orientSym2_spec s(a, b)
        have hor_in : orientSym2 s(a, b) ∈ F'_list :=
          List.mem_append_right _ (List.mem_map.2 ⟨s(a, b), Finset.mem_toList.2 he_mem, rfl⟩)
        have hstep : Relation.EqvGen (fun x y ↦ (x, y) ∈ F'_list) a b := by
          rcases Sym2.eq_iff.1 hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have heq : orientSym2 s(a, b) = (a, b) := Prod.ext h1 h2
            exact .rel a b (heq ▸ hor_in)
          · have heq : orientSym2 s(a, b) = (b, a) := Prod.ext h1 h2
            exact .symm _ _ (.rel b a (heq ▸ hor_in))
        exact .trans _ _ _ hstep ih
    obtain ⟨i, _, ht_br⟩ := Finset.mem_biUnion.1 hvt_mem
    obtain ⟨u, huP', htu⟩ := hR_conn i t ht_br
    have htu' : Relation.EqvGen (fun a b ↦ (a, b) ∈ F'_list) t u :=
      eqvGen_mono (fun a b hab ↦ List.mem_append_left _
        (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hab⟩)) htu
    exact ⟨u, hW₀cov i i.2 u huP', .trans _ _ _ hvt_eqv htu'⟩
  let O : Finset V := Finset.univ.filter fun v ↦ Odd (degree F'_list v)
  have hO_even : Even O.card := by
    have hev := even_length_filter_odd_degree (H := F'_list) (V := (Finset.univ : Finset V).toList)
      (Finset.nodup_toList _) (fun _ _ ↦ ⟨Finset.mem_toList.2 (Finset.mem_univ _),
        Finset.mem_toList.2 (Finset.mem_univ _)⟩)
    have hcard : O.card = ((Finset.univ : Finset V).toList.filter fun x ↦
        Odd (degree F'_list x)).length := by
      have hnd : ((Finset.univ : Finset V).toList.filter fun x ↦
          Odd (degree F'_list x)).Nodup := (Finset.nodup_toList _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext v; simp [O]
    rwa [hcard]
  have hcut_O : ∀ U : Finset V, Odd (U ∩ O).card → 1 ≤ sym2CutSum U y := by
    intro U hUodd
    have hne : U.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [h0, Finset.empty_inter, Finset.card_empty] at hUodd
      exact Nat.not_odd_zero hUodd
    have hne_univ : U ≠ Finset.univ := by
      intro hU
      rw [hU, Finset.univ_inter] at hUodd
      exact (Nat.not_odd_iff_even.2 hO_even) hUodd
    exact hy_cut U hne hne_univ
  obtain ⟨J, hJ_ojoin, hJ_cost⟩ := exists_oJoin_cost_le hc.nonneg hc.symm hy_nn hcut_O
  have hcost_fn_eq : Sym2.lift ⟨c, hc.symm⟩ = edgeCostOfMetric c hc := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp
  have hJ_cost' : sym2SetCost (edgeCostOfMetric c hc) J ≤
      sym2VecCost (edgeCostOfMetric c hc) y := by
    rwa [hcost_fn_eq] at hJ_cost
  let J_list : List (V × V) := J.toList.map orientSym2
  have hJ_list_cost : (J_list.map fun e ↦ c e.1 e.2).sum =
      sym2SetCost (edgeCostOfMetric c hc) J := by
    rw [sym2SetCost_eq_toList_sum]
    dsimp only [J_list]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun e _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [← edgeCostOfMetric_mk c hc, orientSym2_spec]
  have hdeg_J : ∀ v : V, degree J_list v = (J.filter fun e ↦ v ∈ e).card := by
    intro v
    dsimp only [J_list, degree]
    rw [List.map_map, Finset.card_filter, ← list_map_toList_sum]
    congr 1
    refine List.map_congr_left fun e he ↦ ?_
    exact ends_orientSym2_eq_ite (hJ_ojoin.1 e (Finset.mem_toList.1 he)) v
  let H := F'_list ++ J_list
  have heven_H : ∀ v : V, Even (degree H v) := by
    intro v
    rw [degree_append, hdeg_J v]
    have hiff : Odd (J.filter fun e ↦ v ∈ e).card ↔ Odd (degree F'_list v) := by
      rw [hJ_ojoin.2 v]; simp [O]
    by_cases hodd : Odd (degree F'_list v)
    · exact Odd.add_odd hodd (hiff.2 hodd)
    · exact Even.add (Nat.not_odd_iff_even.1 hodd)
        (Nat.not_odd_iff_even.1 (fun h ↦ hodd (hiff.1 h)))
  have hconn_H : ∀ e ∈ H, ∃ u ∈ W₀, Relation.EqvGen (fun a b ↦ (a, b) ∈ H) e.1 u := by
    intro e _
    obtain ⟨u, huW₀, hEqv⟩ := hV_conn_F' e.1
    exact ⟨u, huW₀, eqvGen_mono (fun a b hab ↦ List.mem_append_left _ hab) hEqv⟩
  obtain ⟨W_walk, hWh, hWl, hWsub, hWedges, _, hWcost⟩ :=
    graft_even_multigraph hc.symm H.length W₀ H le_rfl heven_H hconn_H
  have hW_cov : ∀ v : V, v ∈ W_walk := by
    intro v
    obtain ⟨u, huW₀, hEqv⟩ := hV_conn_F' v
    have hstep : ∀ x y, Relation.EqvGen (fun a b ↦ (a, b) ∈ F'_list) x y →
        (x ∈ W_walk ↔ y ∈ W_walk) := by
      intro x y hxy
      induction hxy with
      | rel a b hab =>
        have hed := hWedges (a, b) (List.mem_append_left _ hab)
        exact ⟨fun _ ↦ hed.2, fun _ ↦ hed.1⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hstep v u hEqv).2 (hWsub.subset huW₀)
  let W_open : List V := if W_walk.length ≤ 1 then W_walk else W_walk.dropLast
  have hW_open_cost : tourCost c W_open = pathCost c W_walk := by
    have hWh' : W_walk.head? = some (o ⟨0, hk⟩) := hWh.trans hW₀h
    have hWl' : W_walk.getLast? = some (o ⟨0, hk⟩) := hWl.trans hW₀l'
    obtain ⟨rest, hW_eq⟩ := List.head?_eq_some_iff.1 hWh'
    cases rest with
    | nil =>
      simp only [W_open, hW_eq, List.length_singleton, le_refl, ↓reduceIte, tourCost_cons,
        List.singleton_append, pathCost_cons_cons, pathCost_singleton, add_zero]
      exact hc.self_eq_zero _
    | cons b bs =>
      have hgt : ¬ W_walk.length ≤ 1 := by simp [hW_eq]
      simp only [W_open, hgt, ↓reduceIte]
      obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 hWl'
      have hdrop : W_walk.dropLast = A := by
        rw [hA, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
      have hAne : A ≠ [] := by
        intro h0; rw [h0, List.nil_append] at hA; rw [hA] at hW_eq; simp at hW_eq
      obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hAne
      have ha_eq : a = o ⟨0, hk⟩ := by
        rw [hA, List.cons_append, List.head?_cons, Option.some.injEq] at hWh'; exact hWh'
      rw [hdrop, tourCost_cons, hA, ha_eq]
  have hW_open_cov : ∀ v : V, v ∈ W_open := by
    intro v
    have hv := hW_cov v
    have hWh' : W_walk.head? = some (o ⟨0, hk⟩) := hWh.trans hW₀h
    have hWl' : W_walk.getLast? = some (o ⟨0, hk⟩) := hWl.trans hW₀l'
    by_cases hlen : W_walk.length ≤ 1
    · simpa [W_open, hlen] using hv
    · simp only [W_open, hlen, ↓reduceIte]
      obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 hWl'
      have hdrop : W_walk.dropLast = A := by
        rw [hA, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
      rw [hdrop]
      rw [hA, List.mem_append, List.mem_singleton] at hv
      rcases hv with h1 | rfl
      · exact h1
      · have hAne : A ≠ [] := by
          intro h0; rw [h0] at hA; simp [hA] at hlen
        obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hAne
        rw [hA, List.cons_append, List.head?_cons, Option.some.injEq] at hWh'
        rw [← hWh']; exact List.mem_cons_self
  have hW_open_sub : (List.ofFn o).Sublist W_open := by
    have hsubW : (List.ofFn o).Sublist W_walk := hW₀sub'.trans hWsub
    by_cases hlen : W_walk.length ≤ 1
    · simpa [W_open, hlen] using hsubW
    · simp only [W_open, hlen, ↓reduceIte]
      have hWl' : W_walk.getLast? = some (o ⟨0, hk⟩) := hWl.trans hW₀l'
      obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 hWl'
      have hdrop : W_walk.dropLast = A := by
        rw [hA, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
      rw [hdrop]
      by_cases hk1 : k = 1
      · subst hk1
        have hEq : List.ofFn o = [o ⟨0, hk⟩] := by simp [List.ofFn_succ]
        rw [hEq, List.singleton_sublist]
        have hcov := hW_open_cov (o ⟨0, hk⟩)
        simpa [W_open, hlen, hdrop] using hcov
      · rw [hA] at hsubW
        refine sublist_of_sublist_append_singleton_ne hsubW ?_
        have hlast_ofFn : (List.ofFn o).getLast? = some (o ⟨k - 1, by omega⟩) := by
          rw [List.getLast?_eq_some_getLast (by simp; omega)]
          congr 1
          rw [List.getLast_eq_getElem]
          simp
        rw [hlast_ofFn]
        intro hEq
        have hfin : (⟨k - 1, by omega⟩ : Fin k) = ⟨0, hk⟩ :=
          I.ordered_injective (Option.some.inj hEq)
        have : k - 1 = 0 := congrArg Fin.val hfin
        omega
  have hofFn_nodup : (List.ofFn o).Nodup := List.nodup_ofFn.2 I.ordered_injective
  obtain ⟨tour, htour_sub, htour_nd, htour_mem, htour_ord⟩ :=
    shortcut_sublist_nodup hofFn_nodup hW_open_sub
  refine ⟨tour, ⟨htour_nd, fun v ↦ (htour_mem v).2 (hW_open_cov v),
    ⟨0, Or.inl (by simpa using htour_ord)⟩⟩, ?_⟩
  have hle_tour : tourCost c tour ≤ tourCost c W_open := tourCost_le_of_sublist hc htour_sub
  have hH_cost : (H.map fun e ↦ c e.1 e.2).sum =
      (∑ i : Fin k, ((R i).map fun e ↦ c e.1 e.2).sum) +
      forestCost (edgeCostOfMetric c hc) F + sym2SetCost (edgeCostOfMetric c hc) J := by
    simp only [H, F'_list, List.map_append, List.sum_append, hR_list_cost, hF_list_cost,
      hJ_list_cost]
  have hsum_B : ∑ i : Fin k, digraphArcCost cW (B i) =
      (∑ i : Fin k, pathCost c (P' i)) + ∑ i : Fin k, ((R i).map fun e ↦ c e.1 e.2).sum := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (hB_cost_proj i).symm
  linarith

/-- **Lemma 6 (`lem:parity`, `main.tex:334`)**: given digraphs (in particular `o_i`-branchings)
`B_i` each spanning `o_{i+1}`, a `T'`-rooted spanning forest `F` on `T' = ⋃_i V(B_i)`, and a
vector `y ≥ 0` crossing every nontrivial cut to weight at least `1`, constructs a feasible OTSP tour
of cost at most `∑ i, digraphArcCost c (B i) + forestCost c F + sym2VecCost c y`. -/
theorem otsp_parity_correction [Fintype V] [DecidableEq V] {k : ℕ}
    (I : OTSPInstance V k)
    (B : Fin k → Digraph V)
    (hreach : ∀ i : Fin k,
      I.ordered ⟨(i.1 + 1) % k, Nat.mod_lt _ I.hk⟩ ∈ branchingVerts (I.ordered i) (B i))
    (F : SimpleGraph V)
    (hF : IsRootedSpanningForest ⊤
      (Finset.univ.biUnion fun i : Fin k ↦ branchingVerts (I.ordered i) (B i)) F)
    {y : Sym2 V → ℝ} (hy_nn : ∀ e, 0 ≤ y e)
    (hy_cut : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → 1 ≤ sym2CutSum U y) :
    ∃ tour : List V, IsOTSPTour I.ordered tour ∧
      tourCost I.cost tour ≤
        (∑ i : Fin k, digraphArcCost I.cost (B i)) +
        forestCost (edgeCostOfMetric I.cost I.isPseudometric) F +
        sym2VecCost (edgeCostOfMetric I.cost I.isPseudometric) y := by
  have hF' : IsRootedSpanningForest ⊤
      (Finset.univ.biUnion fun i : Fin k ↦ (branchingVerts (I.ordered i) (B i)).image id) F := by
    simpa using hF
  exact otsp_parity_correction_projected I id I.ordered
    (fun i ↦ I.ordered ⟨(i.1 + 1) % k, Nat.mod_lt _ I.hk⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
    B hreach F hF' hy_nn hy_cut

end EulerianEngine

end Papers.arxiv_2405_12876
