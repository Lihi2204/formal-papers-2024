module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elaroussi, Lhouari Nourine, Simon
   Vilmin, "Half-space separation in monophonic convexity", arXiv:2404.17564 (v1),
   https://arxiv.org/abs/2404.17564v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.Complexity

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Reachability Characterization on Finite Graphs

This module provides reusable `SimpleGraph.FinGraph` array-machine combinators and exact walk
characterizations of `SimpleGraph.reachList` used across the polynomial-time subroutines for
Mohammed Elaroussi, Lhouari Nourine, and Simon Vilmin, *"Half-space separation in monophonic
convexity"* (`arXiv:2404.17564v1`), under standard Lean axioms:

1. **Bit-vector and `FinGraph` polynomial-time builders**:
   - `list_getD_map_range`, `list_getD_map_finRange`, `set_getD_map_finRange_eq`.
   - `computableInPolyTime_numVertices_finGraph`, `computableInPolyTime_iterUnary_param_bool`,
     and `computableInPolyTime_finGraph_of_bit`.
2. **Exact adjacency and walk characterization of `SimpleGraph.reachList`**:
   - `finGraphAdjBit_eq_true_iff`: exact agreement between `SimpleGraph.finGraphAdjBit` and
     `I.2.Adj`.
   - `reachList_nil_getD_eq_true_iff`: `(SimpleGraph.reachList I [] u.1 t).getD z.1 false = true`
     iff there exists a walk from `u` to `z` of length between `1` and `t + 1`.
   - `reachList_nil_getD_dist_iff` and `reachList_nil_reachable_iff`: distance and full
     reachability characterization for `SimpleGraph.reachList`.

## Main declarations

- `Papers.arxiv_2404_17564.computableInPolyTime_numVertices_finGraph`
- `Papers.arxiv_2404_17564.computableInPolyTime_iterUnary_param_bool`
- `Papers.arxiv_2404_17564.computableInPolyTime_finGraph_of_bit`
- `Papers.arxiv_2404_17564.finGraphAdjBit_eq_true_iff`
- `Papers.arxiv_2404_17564.reachList_nil_getD_eq_true_iff`
- `Papers.arxiv_2404_17564.reachList_nil_getD_dist_iff`
- `Papers.arxiv_2404_17564.reachList_nil_reachable_iff`

## Source correspondence

Supports the polynomial-time BFS, equivalence-relation, and connected-component subroutines of
`content.tex` (§3, lines 161–183 and 879–889).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

section PolyHelpers

open Computability

private lemma pfst {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma reencode_out {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List βΓ} {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime ea eb f) (heq : ∀ x, ec (g x) = eb (f x)) :
    ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

/-- Parametrized bounded unary iteration on `List Bool` states. -/
theorem computableInPolyTime_iterUnary_param_bool {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ iterUnary step init p.1 p.2) := by
  let step' : ((α × ℕ) × ℕ) × List Bool → List Bool := fun q ↦ step ((q.1.1.1, q.1.2), q.2)
  have heq : ∀ p k,
      iterUnary step' (init ∘ Prod.fst) p k = iterUnary step init p.1 k := fun p k ↦ by
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]
  have hstep' : ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
        (id : List Bool → List Bool)) (id : List Bool → List Bool) step' :=
    ((((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).prodMk psnd).comp hstep
  refine (psnd.iterate_unary (pfst.comp hinit) hstep' S fun p j _ ↦ ?_).of_eq fun p ↦ heq p p.2
  rw [heq p j]
  refine (hS p.1 j).trans (S.monotone_eval_nat ?_)
  simp [length_encodeProdList]

/-- Reading `I.1` from `SimpleGraph.encodeFinGraph` is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    simp [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Lookup of `(List.range n).map f` within bounds. -/
lemma list_getD_map_range {n i : ℕ} (f : ℕ → Bool) (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- Lookup of `(List.finRange n).map f` within bounds. -/
lemma list_getD_map_finRange {n : ℕ} (f : Fin n → Bool) (i : ℕ) (hi : i < n) :
    ((List.finRange n).map f).getD i false = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hi]), List.getElem_finRange]
  rfl

/-- Set equality between `((List.finRange n).map S).getD u.1 false = true` and `S u = true`. -/
lemma set_getD_map_finRange_eq (n : ℕ) (S : Fin n → Bool) :
    {u : Fin n | ((List.finRange n).map S).getD u.1 false = true} = {u : Fin n | S u = true} := by
  ext u
  simp only [Set.mem_ofPred_eq]
  rw [list_getD_map_finRange]

private lemma finRange_flatMap_map_eq_range (n : ℕ) (f : ℕ → ℕ → Bool) :
    ((List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ f i.1 j.1) =
      (List.range n).flatMap fun i ↦ (List.range n).map fun j ↦ f i j := by
  have hval : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hinner : ∀ i : ℕ, ((List.finRange n).map fun j ↦ f i j.1) =
      (List.range n).map fun j ↦ f i j := fun i ↦ by
    rw [← hval, List.map_map]
    rfl
  calc ((List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ f i.1 j.1)
      = (List.finRange n).flatMap fun i ↦ (List.range n).map fun j ↦ f i.1 j :=
        congrArg (fun g ↦ (List.finRange n).flatMap g) (funext fun i : Fin n ↦ hinner i.1)
    _ = ((List.finRange n).map Fin.val).flatMap fun i ↦ (List.range n).map fun j ↦ f i j := by
        rw [List.flatMap_map]
    _ = (List.range n).flatMap fun i ↦ (List.range n).map fun j ↦ f i j := by
        rw [hval]

/-- Constructing a `SimpleGraph.FinGraph` whose vertex count and adjacency bit-matrix entry
`bit ((x, u), v)` are computable in polynomial time yields a polynomial-time `FinGraph` builder. -/
theorem computableInPolyTime_finGraph_of_bit {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {fG : α → SimpleGraph.FinGraph} {bit : (α × ℕ) × ℕ → Bool}
    (hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (fG x).1))
    (hbit : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool bit)
    (hspec : ∀ x (u v : Fin (fG x).1),
      bit ((x, u.1), v.1) =
        (let _ := Classical.decRel (fG x).2.Adj; decide ((fG x).2.Adj u v))) :
    ComputableInPolyTime ea SimpleGraph.encodeFinGraph fG := by
  have hrow : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ (List.range (fG p.1).1).map fun j ↦ bit (p, j)) :=
    (pfst.comp hn).build_bool_list hbit
  have hmat := hn.build_flatMap_bool hrow
  refine reencode_out hmat fun x ↦ ?_
  dsimp only
  rw [SimpleGraph.encodeFinGraph_def, ← finRange_flatMap_map_eq_range]
  exact congrArg (fun g ↦ (List.finRange (fG x).1).flatMap g) (funext fun i ↦
    congrArg (fun h ↦ (List.finRange (fG x).1).map h) (funext fun j ↦ (hspec x i j).symm))

end PolyHelpers

section ReachListWalks

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    have hge : (f a).length ≤ (k + 1) * m + j := by rw [hf, Nat.add_one_mul]; omega
    rw [List.flatMap_cons, List.getElem?_append_right hge,
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

/-- Exact agreement between `SimpleGraph.finGraphAdjBit` and `I.2.Adj` for `u, v < I.1`. -/
theorem finGraphAdjBit_eq_true_iff (I : SimpleGraph.FinGraph) {u v : ℕ}
    (hu : u < I.1) (hv : v < I.1) :
    SimpleGraph.finGraphAdjBit I u v = true ↔ I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  change (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false = true ↔ _
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ u v hv]
  simp [hu, hv]

/-- Exact walk characterization of `SimpleGraph.reachList I [] u.1 t`: bit `z` is `true` iff
there is a walk from `u` to `z` of length between `1` and `t + 1`. -/
theorem reachList_nil_getD_eq_true_iff (I : SimpleGraph.FinGraph) (u z : Fin I.1) (t : ℕ) :
    (SimpleGraph.reachList I [] u.1 t).getD z.1 false = true ↔
      ∃ p : I.2.Walk u z, 1 ≤ p.length ∧ p.length ≤ t + 1 := by
  induction t generalizing z with
  | zero =>
    rw [SimpleGraph.reachList_def, Computability.iterUnary_zero]
    change ((List.range I.1).map fun w ↦
      SimpleGraph.finGraphAdjBit I u.1 w && !(([] : List Bool).getD w false)).getD z.1 false =
      true ↔ _
    rw [list_getD_map_range _ z.2, List.getD_nil, Bool.not_false, Bool.and_true,
      finGraphAdjBit_eq_true_iff I u.2 z.2]
    exact ⟨fun h ↦ ⟨h.toWalk, le_rfl, le_rfl⟩,
      fun ⟨p, _, hp2⟩ ↦ p.adj_of_length_eq_one (by omega)⟩
  | succ t ih =>
    rw [SimpleGraph.reachList_def, Computability.iterUnary_succ, ← SimpleGraph.reachList_def]
    have hstep : (SimpleGraph.reachStep ((((I, []), u.1), t),
        SimpleGraph.reachList I [] u.1 t)).getD z.1 false = true ↔
        (SimpleGraph.reachList I [] u.1 t).getD z.1 false = true ∨
          ∃ y : Fin I.1, (SimpleGraph.reachList I [] u.1 t).getD y.1 false = true ∧
            I.2.Adj y z := by
      change ((List.range I.1).map _).getD z.1 false = true ↔ _
      rw [list_getD_map_range _ z.2, List.getD_nil, Bool.not_false, Bool.true_and, Bool.or_eq_true,
        List.any_eq_true]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨y, hy, hand⟩
        rw [List.mem_range] at hy
        rw [Bool.and_eq_true, finGraphAdjBit_eq_true_iff I hy z.2] at hand
        exact ⟨⟨y, hy⟩, hand⟩
      · rintro ⟨y, hry, hadj⟩
        exact ⟨y.1, List.mem_range.mpr y.2, by
          rw [Bool.and_eq_true, finGraphAdjBit_eq_true_iff I y.2 z.2]
          exact ⟨hry, hadj⟩⟩
    rw [hstep, ih z]
    constructor
    · rintro (⟨p, hp1, hp2⟩ | ⟨y, hry, hyz⟩)
      · exact ⟨p, hp1, hp2.trans (Nat.le_succ _)⟩
      · obtain ⟨p, hp1, hp2⟩ := (ih y).mp hry
        exact ⟨p.concat hyz, by simp, by simp; omega⟩
    · rintro ⟨p, hp1, hp2⟩
      by_cases hle : p.length ≤ t + 1
      · exact Or.inl ⟨p, hp1, hle⟩
      · have hlen : p.length = t + 2 := by omega
        let y := p.getVert (t + 1)
        let q : I.2.Walk u y := p.take (t + 1)
        have hqlen : q.length = t + 1 := by simp [q, SimpleGraph.Walk.take_length, hlen]
        have hyz : I.2.Adj y z := by
          have h := p.adj_getVert_succ (i := t + 1) (by omega)
          simpa [y, show t + 1 + 1 = p.length from hlen.symm] using h
        exact Or.inr ⟨y, (ih y).mpr ⟨q, by omega, hqlen.le⟩, hyz⟩

/-- Distance specialization of `reachList_nil_getD_eq_true_iff`: for distinct vertices `u ≠ z`,
`(SimpleGraph.reachList I [] u.1 t).getD z.1 false = true` iff `z` is reachable from `u` in
distance at most `t + 1`. -/
theorem reachList_nil_getD_dist_iff (I : SimpleGraph.FinGraph) {u z : Fin I.1} (hne : u ≠ z)
    (t : ℕ) :
    (SimpleGraph.reachList I [] u.1 t).getD z.1 false = true ↔
      I.2.Reachable u z ∧ I.2.dist u z ≤ t + 1 := by
  rw [reachList_nil_getD_eq_true_iff]
  constructor
  · rintro ⟨p, -, hp2⟩; exact ⟨p.reachable, (I.2.dist_le p).trans hp2⟩
  · rintro ⟨hr, hdist⟩
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hpos : 1 ≤ p.length := by
      by_contra! hlt
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (Nat.lt_one_iff.mp hlt))
    exact ⟨p, hpos, hp.symm ▸ hdist⟩

/-- Full reachability characterization on `Fin I.1`: `I.2.Reachable u z` holds iff `u = z` or
`(SimpleGraph.reachList I [] u.1 I.1).getD z.1 false = true`. -/
theorem reachList_nil_reachable_iff (I : SimpleGraph.FinGraph) (u z : Fin I.1) :
    I.2.Reachable u z ↔ u = z ∨ (SimpleGraph.reachList I [] u.1 I.1).getD z.1 false = true := by
  by_cases huv : u = z
  · subst huv; simp
  · rw [reachList_nil_getD_dist_iff I huv I.1]
    constructor
    · intro hr
      refine Or.inr ⟨hr, ?_⟩
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have hle := List.Nodup.length_le_card (p.isPath_of_length_eq_dist hp).support_nodup
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
      omega
    · rintro (h | ⟨hr, -⟩)
      · exact absurd h huv
      · exact hr

end ReachListWalks

end Papers.arxiv_2404_17564
