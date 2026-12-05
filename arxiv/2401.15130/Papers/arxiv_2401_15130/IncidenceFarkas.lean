module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Charbit, Stéphan Thomassé,
   "Dichromatic Number and Cycle Inversions", arXiv:2401.15130,
   https://arxiv.org/abs/2401.15130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# Digraph Incidence Matrices, Cycle Flows, and Farkas Potential Duality

Formalization of the incidence-matrix proposition in Section 2 of Pierre Charbit and
Stéphan Thomassé, "Dichromatic Number and Cycle Inversions" (`arXiv:2401.15130`,
`main.tex`).

For a finite digraph `D` on vertex type `V` with arc set `Arc D := {a : V × V // D.Adj a.1 a.2}`,
the signed vertex–arc incidence matrix `incidenceMatrix D R : Matrix V (Arc D) R` has column `a`
equal to `e_{head} - e_{tail}` (entries `1` at `a.1.2`, `-1` at `a.1.1` when distinct). We prove
under standard Lean axioms the three-way equivalence (`proposition_cycle_ker_potential_tfae`)
between:
1. every directed circuit `C` of `D` has nonnegative total `p`-weight;
2. every nonnegative flow `c ≥ 0` in `ker (incidenceMatrix D ℝ)` satisfies `0 ≤ p ⬝ᵥ c`; and
3. there exists a vertex potential `z : V → ℝ` satisfying `(incidenceMatrix D ℝ)ᵀ *ᵥ z ≤ p`.

## Main declarations

- `Papers.arxiv_2401_15130.Arc`, `Papers.arxiv_2401_15130.incidenceMatrix`
- `Papers.arxiv_2401_15130.cycleArcList`, `Papers.arxiv_2401_15130.cycleArcFinset`,
  `Papers.arxiv_2401_15130.cycleIndicator`
- `Papers.arxiv_2401_15130.isDirectedCycle_dropLast_of_isCycle`,
  `Papers.arxiv_2401_15130.exists_isCycle_of_isDirectedCycle`
- `Papers.arxiv_2401_15130.proposition_cycle_ker_potential_tfae`,
  `Papers.arxiv_2401_15130.proposition_cycle_iff_potential`,
  `Papers.arxiv_2401_15130.proposition_arrowWalk_cycle_ker_potential_tfae`

## Source correspondence

- `main.tex` (`arXiv:2401.15130`):
  - Section 2 (`main.tex:101`): `incidenceMatrix`
  - Proposition (`main.tex:104-117`): `proposition_cycle_ker_potential_tfae`,
    `proposition_cycle_iff_ker`, `proposition_ker_iff_potential`, `proposition_cycle_iff_potential`,
    `proposition_arrowWalk_cycle_ker_potential_tfae`

## Formalization Notes

None for the incidence-matrix proposition.
-/

public section

namespace Papers.arxiv_2401_15130

open Finset Function Relation
open scoped Matrix

/-! ### Directed Arcs and Signed Incidence Matrix -/

section IncidenceMatrix

variable {V : Type*}

/-- The subtype of directed arcs `(u, v)` of a digraph `D` on `V`. -/
abbrev Arc (D : Digraph V) : Type _ := {a : V × V // D.Adj a.1 a.2}

/-- The signed vertex–arc incidence matrix of `D` over a ring `R`: column `a = (x, y)` has `-1`
at tail `x` and `1` at head `y` when `x ≠ y` (and `0` on a self-loop). -/
@[expose] noncomputable def incidenceMatrix (D : Digraph V) (R : Type*) [Ring R] :
    Matrix V (Arc D) R :=
  let _ := Classical.decEq V
  Matrix.of fun v a ↦ (if v = a.1.2 then 1 else 0) - (if v = a.1.1 then 1 else 0)

/-- Definitional unfolding of `incidenceMatrix`. -/
lemma incidenceMatrix_def (D : Digraph V) (R : Type*) [Ring R] :
    incidenceMatrix D R =
      let _ := Classical.decEq V
      Matrix.of fun v a ↦ (if v = a.1.2 then 1 else 0) - (if v = a.1.1 then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `incidenceMatrix D R`. -/
@[simp] theorem incidenceMatrix_apply (D : Digraph V) (R : Type*) [Ring R] [DecidableEq V]
    (v : V) (a : Arc D) :
    incidenceMatrix D R v a = (if v = a.1.2 then 1 else 0) - (if v = a.1.1 then 1 else 0) := by
  rw [incidenceMatrix_def, Matrix.of_apply]
  by_cases h2 : v = a.1.2 <;> by_cases h1 : v = a.1.1 <;> simp [h2, h1]

/-- Entry of `incidenceMatrix` at the tail of an asymmetric (non-loop) arc is `-1`. -/
theorem incidenceMatrix_apply_tail {D : Digraph V} {R : Type*} [Ring R] {a : Arc D}
    (hne : a.1.1 ≠ a.1.2) : incidenceMatrix D R a.1.1 a = -1 := by
  classical
  simp [hne]

/-- Entry of `incidenceMatrix` at the head of an asymmetric (non-loop) arc is `1`. -/
theorem incidenceMatrix_apply_head {D : Digraph V} {R : Type*} [Ring R] {a : Arc D}
    (hne : a.1.1 ≠ a.1.2) : incidenceMatrix D R a.1.2 a = 1 := by
  classical
  simp [hne.symm]

/-- Entry of `incidenceMatrix` at any vertex other than the endpoints of `a` is `0`. -/
theorem incidenceMatrix_apply_of_ne {D : Digraph V} {R : Type*} [Ring R] {v : V} {a : Arc D}
    (hv1 : v ≠ a.1.1) (hv2 : v ≠ a.1.2) : incidenceMatrix D R v a = 0 := by
  classical
  simp [hv1, hv2]

/-- Multiplying the transpose of `incidenceMatrix D R` by a vertex vector `z` yields the edge
potential differences `z a.1.2 - z a.1.1`. -/
@[simp] theorem transpose_mulVec_incidenceMatrix_apply [Fintype V] {D : Digraph V}
    {R : Type*} [CommRing R] (z : V → R) (a : Arc D) :
    ((incidenceMatrix D R)ᵀ *ᵥ z) a = z a.1.2 - z a.1.1 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix_apply,
    sub_mul, one_mul, zero_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Multiplying `incidenceMatrix D R` by an arc vector `c` computes incoming minus outgoing flow
at each vertex `v`. -/
theorem incidenceMatrix_mulVec_apply {D : Digraph V} [Fintype (Arc D)]
    {R : Type*} [CommRing R] (c : Arc D → R) (v : V) [DecidableEq V] :
    (incidenceMatrix D R *ᵥ c) v =
      (∑ a : Arc D, if v = a.1.2 then c a else 0) -
        (∑ a : Arc D, if v = a.1.1 then c a else 0) := by
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib]

end IncidenceMatrix

/-! ### Directed Cycle Arc Lists, Indicators, and ArrowWalk Bridge -/

section CycleArcs

variable {V : Type*}

/-- The ordered list of consecutive vertex pairs `(u, v)` around a cyclic vertex list `C`. -/
@[expose] def cycleArcList (C : List V) : List (V × V) := C.zip (C.rotate 1)

/-- Definitional unfolding of `cycleArcList`. -/
lemma cycleArcList_def (C : List V) : cycleArcList C = C.zip (C.rotate 1) := rfl

@[simp] theorem cycleArcList_nil : cycleArcList ([] : List V) = [] := rfl

@[simp] theorem cycleArcList_singleton (v : V) : cycleArcList [v] = [(v, v)] := by
  simp [cycleArcList_def]

@[simp] theorem cycleArcList_pair (u v : V) : cycleArcList [u, v] = [(u, v), (v, u)] := by
  simp [cycleArcList_def, List.rotate_cons_succ]

@[simp] theorem cycleArcList_triple (u v w : V) :
    cycleArcList [u, v, w] = [(u, v), (v, w), (w, u)] := by
  simp [cycleArcList_def, List.rotate_cons_succ]

/-- The length of `cycleArcList C` equals `C.length`. -/
@[simp] theorem length_cycleArcList (C : List V) : (cycleArcList C).length = C.length := by
  simp [cycleArcList_def]

/-- First projections of `cycleArcList C` recover `C`. -/
@[simp] theorem map_fst_cycleArcList (C : List V) :
    (cycleArcList C).map Prod.fst = C := by
  rw [cycleArcList_def, List.map_fst_zip]
  simp

/-- Second projections of `cycleArcList C` recover `C.rotate 1`. -/
@[simp] theorem map_snd_cycleArcList (C : List V) :
    (cycleArcList C).map Prod.snd = C.rotate 1 := by
  rw [cycleArcList_def, List.map_snd_zip]
  simp

/-- Every pair in `cycleArcList C` has its source vertex in `C`. -/
theorem fst_mem_of_mem_cycleArcList {C : List V} {e : V × V} (he : e ∈ cycleArcList C) :
    e.1 ∈ C := by
  rw [← map_fst_cycleArcList C]
  exact List.mem_map_of_mem he

/-- Every pair in `cycleArcList C` has its target vertex in `C`. -/
theorem snd_mem_of_mem_cycleArcList {C : List V} {e : V × V} (he : e ∈ cycleArcList C) :
    e.2 ∈ C := by
  rw [← List.mem_rotate (n := 1), ← map_snd_cycleArcList C]
  exact List.mem_map_of_mem he

/-- If `C` has no duplicate vertices, then `cycleArcList C` has no duplicate arcs. -/
theorem nodup_cycleArcList_of_nodup {C : List V} (hnd : C.Nodup) :
    (cycleArcList C).Nodup := by
  refine List.Nodup.of_map Prod.fst ?_
  rwa [map_fst_cycleArcList]

/-- Every pair in `cycleArcList C` is an arc of `D` whenever `D.IsDirectedCycle C`. -/
theorem adj_of_mem_cycleArcList {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {e : V × V} (he : e ∈ cycleArcList C) : D.Adj e.1 e.2 := by
  rw [cycleArcList_def] at he
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he
  have hlen : i < C.length := by
    rw [List.length_zip, List.length_rotate, min_self] at hi
    exact hi
  have hrot_len : i < (C.rotate 1).length := (List.length_rotate C 1).symm ▸ hlen
  have hi_zip : (C.zip (C.rotate 1))[i]'hi = (C[i]'hlen, (C.rotate 1)[i]'hrot_len) :=
    List.getElem_zip
  rw [hi_zip] at hi_eq
  rw [← hi_eq]
  rcases Nat.lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp hlen) with hlt | heq
  · have hrot : (C.rotate 1)[i]'hrot_len = C[i + 1]'hlt := by
      rw [List.getElem_rotate]
      have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlt
      simp [hmod]
    rw [hrot]
    exact List.isChain_iff_getElem.mp hC.isChain i hlt
  · have hlast : i = C.length - 1 := by omega
    have h0 : 0 < C.length := List.length_pos_of_ne_nil hC.ne_nil
    have hrot : (C.rotate 1)[i]'hrot_len = C[0]'h0 := by
      rw [List.getElem_rotate]
      have hmod : (i + 1) % C.length = 0 := by rw [heq, Nat.mod_self]
      simp [hmod]
    rw [hrot]
    have hgetLast : C[i]'hlen = C.getLast hC.ne_nil := by
      rw [List.getLast_eq_getElem]
      congr 1
    have hhead : C[0]'h0 = C.head hC.ne_nil := (List.head_eq_getElem_zero hC.ne_nil).symm
    rw [hgetLast, hhead]
    exact hC.adj_getLast_head

/-- Summing differences `f e.2 - f e.1` over `cycleArcList C` gives `0`. -/
theorem sum_sub_cycleArcList {R : Type*} [AddCommGroup R] (C : List V) (f : V → R) :
    ((cycleArcList C).map fun e ↦ f e.2 - f e.1).sum = 0 := by
  have hmap : ((cycleArcList C).map fun e ↦ f e.2 - f e.1) =
      List.zipWith (fun x y ↦ y - x) (C.map f) ((C.rotate 1).map f) := by
    rw [cycleArcList_def, List.zipWith_map]
    simp [List.zip_eq_zipWith]
  have hsum : ((cycleArcList C).map fun e ↦ f e.2 - f e.1).sum =
      ((C.rotate 1).map f).sum - (C.map f).sum := by
    have haux : ∀ (l₁ l₂ : List R), l₁.length = l₂.length →
        (List.zipWith (fun x y ↦ y - x) l₁ l₂).sum = l₂.sum - l₁.sum := by
      intro l₁ l₂
      induction l₁ generalizing l₂ with
      | nil =>
        intro hlen
        cases l₂ with
        | nil => simp
        | cons _ _ => simp at hlen
      | cons a l₁ ih =>
        intro hlen
        cases l₂ with
        | nil => simp at hlen
        | cons b l₂ =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.zipWith_cons_cons, List.sum_cons, ih l₂ hlen]
          abel
    rw [hmap]
    exact haux (C.map f) ((C.rotate 1).map f) (by simp)
  rw [hsum, ((List.rotate_perm C 1).map f).sum_eq, sub_self]

/-- The finset of arcs of `D` traversed by a vertex list `C`. -/
@[expose] noncomputable def cycleArcFinset (D : Digraph V) [Fintype (Arc D)] (C : List V) :
    Finset (Arc D) :=
  @Finset.filter (Arc D) (fun a ↦ a.1 ∈ cycleArcList C) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `cycleArcFinset`. -/
lemma cycleArcFinset_def (D : Digraph V) [Fintype (Arc D)] (C : List V) :
    cycleArcFinset D C =
      @Finset.filter (Arc D) (fun a : Arc D ↦ a.1 ∈ cycleArcList C)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `cycleArcFinset`. -/
@[simp] theorem mem_cycleArcFinset_iff {D : Digraph V} [Fintype (Arc D)] {C : List V}
    {a : Arc D} : a ∈ cycleArcFinset D C ↔ a.1 ∈ cycleArcList C := by
  rw [cycleArcFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ a)

/-- For a directed cycle `C` in `D`, summing any function over `cycleArcFinset D C` equals the
list sum over `cycleArcList C`. -/
theorem sum_cycleArcFinset_eq_list_sum {D : Digraph V} [Fintype (Arc D)] {C : List V}
    (hC : D.IsDirectedCycle C) {R : Type*} [AddCommMonoid R] (f : V × V → R) :
    (∑ a ∈ cycleArcFinset D C, f a.1) = ((cycleArcList C).map f).sum := by
  classical
  have hnd : (cycleArcList C).Nodup := nodup_cycleArcList_of_nodup hC.nodup
  have himg : (cycleArcFinset D C).image Subtype.val = (cycleArcList C).toFinset := by
    ext e
    simp only [Finset.mem_image, mem_cycleArcFinset_iff, List.mem_toFinset]
    exact ⟨fun ⟨a, ha, hae⟩ ↦ hae ▸ ha,
      fun he ↦ ⟨⟨e, adj_of_mem_cycleArcList hC he⟩, he, rfl⟩⟩
  rw [← Finset.sum_image (f := f) (g := (Subtype.val : Arc D → V × V))
    (fun a₁ _ a₂ _ h ↦ Subtype.ext h), himg, List.sum_toFinset _ hnd]

/-- The cardinality of `cycleArcFinset D C` for any directed cycle `C` equals `C.length`. -/
theorem card_cycleArcFinset_of_isDirectedCycle {D : Digraph V} [Fintype (Arc D)]
    {C : List V} (hC : D.IsDirectedCycle C) : (cycleArcFinset D C).card = C.length := by
  have hsum := sum_cycleArcFinset_eq_list_sum hC (fun _ ↦ (1 : ℕ))
  simpa using hsum

/-- The indicator vector on `Arc D` taking value `1` on arcs of `C` and `0` elsewhere. -/
@[expose] noncomputable def cycleIndicator (D : Digraph V) (C : List V) (a : Arc D) : ℝ :=
  let _ := Classical.decEq V
  if a.1 ∈ cycleArcList C then 1 else 0

/-- Definitional unfolding of `cycleIndicator`. -/
lemma cycleIndicator_def (D : Digraph V) (C : List V) (a : Arc D) :
    cycleIndicator D C a =
      let _ := Classical.decEq V
      if a.1 ∈ cycleArcList C then 1 else 0 :=
  rfl

/-- Evaluation of `cycleIndicator`. -/
@[simp] theorem cycleIndicator_apply [DecidableEq V] (D : Digraph V) (C : List V) (a : Arc D) :
    cycleIndicator D C a = if a.1 ∈ cycleArcList C then 1 else 0 := by
  rw [cycleIndicator_def]
  by_cases h : a.1 ∈ cycleArcList C <;> simp [h]

/-- Every entry of `cycleIndicator D C` is nonnegative. -/
theorem cycleIndicator_nonneg (D : Digraph V) (C : List V) : 0 ≤ cycleIndicator D C := by
  classical
  intro a
  simp only [Pi.zero_apply, cycleIndicator_apply]
  split_ifs <;> norm_num

/-- The dot product `p ⬝ᵥ cycleIndicator D C` equals `∑ a ∈ cycleArcFinset D C, p a`. -/
theorem dotProduct_cycleIndicator (D : Digraph V) [Fintype (Arc D)] (C : List V)
    (p : Arc D → ℝ) :
    p ⬝ᵥ cycleIndicator D C = ∑ a ∈ cycleArcFinset D C, p a := by
  classical
  rw [dotProduct, ← Finset.sum_add_sum_compl (cycleArcFinset D C)
    (fun a : Arc D ↦ p a * cycleIndicator D C a)]
  have h1 : (∑ a ∈ cycleArcFinset D C, p a * cycleIndicator D C a) =
      ∑ a ∈ cycleArcFinset D C, p a :=
    Finset.sum_congr rfl fun a ha ↦ by
      simp [cycleIndicator_apply, mem_cycleArcFinset_iff.mp ha]
  have h2 : (∑ a ∈ (cycleArcFinset D C)ᶜ, p a * cycleIndicator D C a) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      have hnot : a.1 ∉ cycleArcList C := by
        simpa [mem_cycleArcFinset_iff] using ha
      simp [cycleIndicator_apply, hnot]
  rw [h1, h2, add_zero]

/-- The indicator vector of any directed cycle lies in the kernel of `incidenceMatrix D ℝ`. -/
theorem incidenceMatrix_mulVec_cycleIndicator_eq_zero {D : Digraph V} [Fintype (Arc D)]
    {C : List V} (hC : D.IsDirectedCycle C) :
    incidenceMatrix D ℝ *ᵥ cycleIndicator D C = 0 := by
  classical
  ext v
  simp only [incidenceMatrix_mulVec_apply, Pi.zero_apply]
  have hsum_in : (∑ a : Arc D, if v = a.1.2 then cycleIndicator D C a else 0) =
      ∑ a ∈ cycleArcFinset D C, if v = a.1.2 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_sum_compl (cycleArcFinset D C)
      (fun a : Arc D ↦ if v = a.1.2 then cycleIndicator D C a else 0)]
    have h1 : (∑ a ∈ cycleArcFinset D C, if v = a.1.2 then cycleIndicator D C a else 0) =
        ∑ a ∈ cycleArcFinset D C, if v = a.1.2 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun a ha ↦ by
        simp [cycleIndicator_apply, mem_cycleArcFinset_iff.mp ha]
    have h2 : (∑ a ∈ (cycleArcFinset D C)ᶜ, if v = a.1.2 then cycleIndicator D C a else 0) =
        0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have hnot : a.1 ∉ cycleArcList C := by
          simpa [mem_cycleArcFinset_iff] using ha
        simp [cycleIndicator_apply, hnot]
    rw [h1, h2, add_zero]
  have hsum_out : (∑ a : Arc D, if v = a.1.1 then cycleIndicator D C a else 0) =
      ∑ a ∈ cycleArcFinset D C, if v = a.1.1 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_sum_compl (cycleArcFinset D C)
      (fun a : Arc D ↦ if v = a.1.1 then cycleIndicator D C a else 0)]
    have h1 : (∑ a ∈ cycleArcFinset D C, if v = a.1.1 then cycleIndicator D C a else 0) =
        ∑ a ∈ cycleArcFinset D C, if v = a.1.1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun a ha ↦ by
        simp [cycleIndicator_apply, mem_cycleArcFinset_iff.mp ha]
    have h2 : (∑ a ∈ (cycleArcFinset D C)ᶜ, if v = a.1.1 then cycleIndicator D C a else 0) =
        0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have hnot : a.1 ∉ cycleArcList C := by
          simpa [mem_cycleArcFinset_iff] using ha
        simp [cycleIndicator_apply, hnot]
    rw [h1, h2, add_zero]
  rw [hsum_in, hsum_out, ← Finset.sum_sub_distrib,
    sum_cycleArcFinset_eq_list_sum hC fun e ↦
      (if v = e.2 then (1 : ℝ) else 0) - (if v = e.1 then (1 : ℝ) else 0)]
  exact sum_sub_cycleArcList C fun x ↦ if v = x then (1 : ℝ) else 0

private lemma arrows_map_endpoints_arrowWalk {Q : V → V → Type*} {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk Q s t),
      p.arrows.map (fun a ↦ (a.1, a.2.1)) = p.vertices.dropLast.zip p.vertices.tail
  | _, @Quiver.Path.nil _ .(_) _ => by simp
  | _, @Quiver.Path.cons _ .(_) _ x y p e => by
    let p' : TauCeti.ArrowWalk Q s x := p
    have ih := arrows_map_endpoints_arrowWalk p'
    have hne : p'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨Q⟩ s x p'
    have hdrop : (p'.cons e).vertices.dropLast = p'.vertices := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_append_of_ne_nil
        (List.cons_ne_nil _ _)]
      simp
    have htail : (p'.cons e).vertices.tail = p'.vertices.tail ++ [y] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hne]
    have hlast : p'.vertices.dropLast ++ [x] = p'.vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s x p'
    have hlen : p'.vertices.dropLast.length = p'.vertices.tail.length := by
      have h1 := p'.vertices.length_dropLast
      have h2 := p'.vertices.length_tail
      omega
    have hrhs : p'.vertices.zip (p'.vertices.tail ++ [y]) =
        (p'.vertices.dropLast ++ [x]).zip (p'.vertices.tail ++ [y]) :=
      congrArg (fun l ↦ l.zip (p'.vertices.tail ++ [y])) hlast.symm
    change (p'.cons e).arrows.map (fun a ↦ (a.1, a.2.1)) =
      (p'.cons e).vertices.dropLast.zip (p'.cons e).vertices.tail
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, ih, hdrop, htail,
      hrhs, List.zip_append hlen]
    simp

/-- Every `TauCeti.ArrowWalk.IsCycle` determines a `Digraph.IsDirectedCycle` given by
`c.vertices.dropLast`. -/
theorem isDirectedCycle_dropLast_of_isCycle {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) :
    D.IsDirectedCycle c.vertices.dropLast := by
  cases c with
  | nil => simp [TauCeti.ArrowWalk.isCycle_def] at hc
  | @cons u _ p e =>
    let p' : TauCeti.ArrowWalk D.AdjHom v u := p
    have hc' : (p'.cons e).IsCycle := hc
    have hdrop : (p'.cons e).vertices.dropLast = p'.vertices := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_append_of_ne_nil
        (List.cons_ne_nil _ _)]
      simp
    change D.IsDirectedCycle (p'.cons e).vertices.dropLast
    rw [hdrop]
    have hne : p'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v u p'
    have hhead : p'.vertices = v :: p'.vertices.tail := by
      conv_lhs => rw [← List.cons_head_tail hne]
      rw [@Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ v u p' hne]
    have htail_nodup : (p'.vertices.tail ++ [v]).Nodup := by
      have h : (p'.cons e).vertices.tail.Nodup :=
        ((TauCeti.ArrowWalk.isCycle_def _).mp hc').2
      rwa [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.tail_append_of_ne_nil hne] at h
    have hnd_p : p'.vertices.Nodup := by
      rw [hhead, List.nodup_cons]
      have hsplit := List.nodup_append.mp htail_nodup
      exact ⟨fun hv ↦ hsplit.2.2 v hv v (List.mem_singleton_self v) rfl, hsplit.1⟩
    refine ⟨hne, hnd_p, D.isChain_vertices p', ?_⟩
    rw [@Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ v u p' hne,
      @Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ v u p' hne]
    exact e.down

/-- The endpoint pairs of `c.arrows` for any `TauCeti.ArrowWalk.IsCycle` coincide with
`cycleArcList c.vertices.dropLast`. -/
theorem arrows_map_eq_cycleArcList_dropLast {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) :
    c.arrows.map (fun a ↦ (a.1, a.2.1)) = cycleArcList c.vertices.dropLast := by
  cases c with
  | nil => simp [TauCeti.ArrowWalk.isCycle_def] at hc
  | @cons u _ p e =>
    let p' : TauCeti.ArrowWalk D.AdjHom v u := p
    have hdrop : (p'.cons e).vertices.dropLast = p'.vertices := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_append_of_ne_nil
        (List.cons_ne_nil _ _)]
      simp
    change (p'.cons e).arrows.map (fun a ↦ (a.1, a.2.1)) =
      cycleArcList (p'.cons e).vertices.dropLast
    rw [hdrop, TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
      arrows_map_endpoints_arrowWalk p', cycleArcList_def]
    have hne : p'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v u p'
    have hhead : p'.vertices = v :: p'.vertices.tail := by
      conv_lhs => rw [← List.cons_head_tail hne]
      rw [@Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ v u p' hne]
    have hrot : p'.vertices.rotate 1 = p'.vertices.tail ++ [v] := by
      conv_lhs => rw [hhead]
      simp [List.rotate_cons_succ]
    have hlast : p'.vertices.dropLast ++ [u] = p'.vertices :=
      @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ v u p'
    have hlen : p'.vertices.dropLast.length = p'.vertices.tail.length := by
      have h1 := p'.vertices.length_dropLast
      have h2 := p'.vertices.length_tail
      omega
    have hrhs : p'.vertices.zip (p'.vertices.tail ++ [v]) =
        (p'.vertices.dropLast ++ [u]).zip (p'.vertices.tail ++ [v]) :=
      congrArg (fun l ↦ l.zip (p'.vertices.tail ++ [v])) hlast.symm
    rw [hrot, hrhs, List.zip_append hlen]
    simp

/-- Every `Digraph.IsDirectedCycle C` arises as `c.vertices.dropLast` for a
`TauCeti.ArrowWalk.IsCycle` on `D.AdjHom`. -/
theorem exists_isCycle_of_isDirectedCycle {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v),
      c.IsCycle ∧ c.vertices.dropLast = C := by
  classical
  let v := C.head hC.ne_nil
  let u := C.getLast hC.ne_nil
  let l : {l : List V // l.IsChain D.Adj ∧ l.head? = some v ∧ l.getLast? = some u} :=
    ⟨C, hC.isChain, List.head?_eq_some_head hC.ne_nil, List.getLast?_eq_some_getLast hC.ne_nil⟩
  let p : TauCeti.ArrowWalk D.AdjHom v u := (D.arrowWalkEquiv v u).symm l
  have hp_verts : p.vertices = C := D.vertices_arrowWalkEquiv_symm_apply l
  have hp_path : p.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def, hp_verts]
    exact hC.nodup
  let c : TauCeti.ArrowWalk D.AdjHom v v := p.cons ⟨hC.adj_getLast_head⟩
  refine ⟨v, c, hp_path.isCycle_cons ⟨hC.adj_getLast_head⟩, ?_⟩
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
    List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
  simpa using hp_verts

end CycleArcs

/-! ### Cycle Decomposition of Nonnegative Kernel Flows and Farkas Equivalence -/

section Proposition

variable {V : Type*}

private lemma sum_incidenceMatrix_subset [DecidableEq V] {D : Digraph V} [Fintype (Arc D)]
    (R : Finset V) (c : Arc D → ℝ) :
    ∑ z ∈ R, (incidenceMatrix D ℝ *ᵥ c) z =
      ∑ a : Arc D, c a *
        ((if a.1.2 ∈ R then (1 : ℝ) else 0) - (if a.1.1 ∈ R then (1 : ℝ) else 0)) := by
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_mul, mul_comm]
  congr 1
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ x ∈ R, if x = a.1.2 then (1 : ℝ) else 0) = if a.1.2 ∈ R then 1 else 0 := by
    rw [Finset.sum_ite_eq']
  have h2 : (∑ x ∈ R, if x = a.1.1 then (1 : ℝ) else 0) = if a.1.1 ∈ R then 1 else 0 := by
    rw [Finset.sum_ite_eq']
  rw [h1, h2]

private lemma exists_directedCycle_of_pos_ker [Finite V] {D : Digraph V} [Fintype (Arc D)]
    {c : Arc D → ℝ} (hc0 : 0 ≤ c) (hker : incidenceMatrix D ℝ *ᵥ c = 0)
    {a₀ : Arc D} (ha₀ : 0 < c a₀) :
    ∃ C : List V, D.IsDirectedCycle C ∧ ∀ a ∈ cycleArcFinset D C, 0 < c a := by
  cases nonempty_fintype V
  classical
  let Dpos : Digraph V := ⟨fun x y ↦ ∃ h : D.Adj x y, 0 < c ⟨(x, y), h⟩⟩
  let R : Finset V := Finset.univ.filter fun z ↦ ReflTransGen Dpos.Adj a₀.1.2 z
  have ha2_mem : a₀.1.2 ∈ R := by
    simp [R, ReflTransGen.refl]
  have hno_out : ∀ a : Arc D, a.1.1 ∈ R → a.1.2 ∉ R → c a = 0 := by
    intro a hx hy
    by_contra hne
    have hpos : 0 < c a := lt_of_le_of_ne (hc0 a) (Ne.symm hne)
    apply hy
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2.tail ⟨a.2, hpos⟩⟩
  have hsum_zero : ∑ z ∈ R, (incidenceMatrix D ℝ *ᵥ c) z = 0 := by
    simp [hker]
  rw [sum_incidenceMatrix_subset R c] at hsum_zero
  have hterm_nonneg : ∀ a : Arc D, 0 ≤ c a *
      ((if a.1.2 ∈ R then (1 : ℝ) else 0) - (if a.1.1 ∈ R then (1 : ℝ) else 0)) := by
    intro a
    by_cases h1 : a.1.1 ∈ R <;> by_cases h2 : a.1.2 ∈ R
    · simp [h1, h2]
    · have hc0a : c a = 0 := hno_out a h1 h2
      simp [hc0a]
    · simp only [h1, h2, ↓reduceIte, sub_zero, mul_one]
      exact hc0 a
    · simp [h1, h2]
  have hsum_each := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hterm_nonneg a).mp hsum_zero
  have ha1_mem : a₀.1.1 ∈ R := by
    by_contra hnot
    have h0 := hsum_each a₀ (Finset.mem_univ a₀)
    simp only [hnot, ha2_mem, ↓reduceIte, sub_zero, mul_one] at h0
    linarith
  have hreach : ReflTransGen Dpos.Adj a₀.1.2 a₀.1.1 := (Finset.mem_filter.mp ha1_mem).2
  obtain ⟨q⟩ := Dpos.nonempty_arrowWalk_iff_reflTransGen.mpr hreach
  let q' : TauCeti.ArrowWalk Dpos.AdjHom a₀.1.2 a₀.1.2 := q.cons ⟨⟨a₀.2, ha₀⟩⟩
  obtain ⟨c', hc', -⟩ := q'.exists_isCycle_arrows_subset (Nat.succ_pos _)
  have hCpos_dir : Dpos.IsDirectedCycle c'.vertices.dropLast :=
    isDirectedCycle_dropLast_of_isCycle hc'
  refine ⟨c'.vertices.dropLast,
    Digraph.IsDirectedCycle.mono (D₁ := Dpos) (D₂ := D) (fun _ _ h ↦ h.1) hCpos_dir,
    fun a ha ↦ ?_⟩
  rw [mem_cycleArcFinset_iff] at ha
  have hadj : ∃ h : D.Adj a.1.1 a.1.2, 0 < c ⟨(a.1.1, a.1.2), h⟩ :=
    adj_of_mem_cycleArcList hCpos_dir ha
  exact hadj.2

private lemma nonneg_ker_incidenceMatrix_dotProduct_nonneg_aux [Finite V] {D : Digraph V}
    [Fintype (Arc D)] {p : Arc D → ℝ}
    (hp : ∀ C : List V, D.IsDirectedCycle C → 0 ≤ ∑ a ∈ cycleArcFinset D C, p a) :
    ∀ (n : ℕ) (c : Arc D → ℝ), (Finset.univ.filter fun a ↦ 0 < c a).card = n →
      0 ≤ c → incidenceMatrix D ℝ *ᵥ c = 0 → 0 ≤ p ⬝ᵥ c := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hn hc0 hker
    by_cases hzero : n = 0
    · subst hzero
      have hc_eq : c = 0 := by
        ext a
        have hnot : a ∉ Finset.univ.filter fun a ↦ 0 < c a := by
          rw [Finset.card_eq_zero.mp hn]
          simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hc0 a)
      simp [hc_eq]
    · have hne : (Finset.univ.filter fun a ↦ 0 < c a).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨a₀, ha₀⟩ := hne
      have ha₀_pos : 0 < c a₀ := (Finset.mem_filter.mp ha₀).2
      obtain ⟨C, hC, hCpos⟩ := exists_directedCycle_of_pos_ker hc0 hker ha₀_pos
      let S := cycleArcFinset D C
      have hSne : S.Nonempty := by
        have hcard : 0 < S.card := by
          rw [card_cycleArcFinset_of_isDirectedCycle hC]
          exact List.length_pos_of_ne_nil hC.ne_nil
        exact Finset.card_pos.mp hcard
      obtain ⟨a_min, ha_min_mem, ha_min_le⟩ := Finset.exists_min_image S c hSne
      let δ := c a_min
      have hδ_pos : 0 < δ := hCpos a_min ha_min_mem
      let c' : Arc D → ℝ := c - δ • cycleIndicator D C
      have hc'0 : 0 ≤ c' := by
        intro a
        simp only [c', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cycleIndicator_apply,
          Pi.zero_apply]
        split_ifs with haS
        · have hle : δ ≤ c a := ha_min_le a (mem_cycleArcFinset_iff.mpr haS)
          linarith
        · have hca : 0 ≤ c a := hc0 a
          linarith
      have hc'_ker : incidenceMatrix D ℝ *ᵥ c' = 0 := by
        simp only [c', Matrix.mulVec_sub, Matrix.mulVec_smul, hker,
          incidenceMatrix_mulVec_cycleIndicator_eq_zero hC, smul_zero, sub_zero]
      have hssub : (Finset.univ.filter fun a ↦ 0 < c' a) ⊂
          (Finset.univ.filter fun a ↦ 0 < c a) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a_min, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hδ_pos
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, c', Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, cycleIndicator_apply]
            have ha_min_list : a_min.1 ∈ cycleArcList C := mem_cycleArcFinset_iff.mp ha_min_mem
            simp [ha_min_list, δ]
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, c', Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, cycleIndicator_apply] at ha ⊢
          split_ifs at ha
          · linarith
          · linarith
      have hcard_lt : (Finset.univ.filter fun a ↦ 0 < c' a).card < n := by
        rw [← hn]
        exact Finset.card_lt_card hssub
      have hih : 0 ≤ p ⬝ᵥ c' := ih _ hcard_lt c' rfl hc'0 hc'_ker
      have hdot : p ⬝ᵥ c = p ⬝ᵥ c' + δ * (∑ a ∈ cycleArcFinset D C, p a) := by
        simp only [c', dotProduct_sub, dotProduct_smul, smul_eq_mul,
          dotProduct_cycleIndicator D C p]
        ring
      rw [hdot]
      exact add_nonneg hih (mul_nonneg hδ_pos.le (hp C hC))

/-- **Proposition (Charbit–Thomassé, Section 2), 3-way equivalence**: for a finite digraph `D` and
arc weight vector `p : Arc D → ℝ`, nonnegativity of `p` on every directed circuit, nonnegativity
of `p ⬝ᵥ c` on nonnegative flows `c` in `ker (incidenceMatrix D ℝ)`, and existence of a vertex
potential `z : V → ℝ` with `(incidenceMatrix D ℝ)ᵀ *ᵥ z ≤ p` are equivalent. -/
theorem proposition_cycle_ker_potential_tfae [Fintype V] (D : Digraph V) [Fintype (Arc D)]
    (p : Arc D → ℝ) :
    List.TFAE
      [∀ C : List V, D.IsDirectedCycle C → 0 ≤ ∑ a ∈ cycleArcFinset D C, p a,
       ∀ c : Arc D → ℝ, 0 ≤ c → incidenceMatrix D ℝ *ᵥ c = 0 → 0 ≤ p ⬝ᵥ c,
       ∃ z : V → ℝ, (incidenceMatrix D ℝ)ᵀ *ᵥ z ≤ p] := by
  classical
  tfae_have 1 → 2 := fun h1 c hc0 hker ↦
    nonneg_ker_incidenceMatrix_dotProduct_nonneg_aux h1 _ c rfl hc0 hker
  tfae_have 2 → 3 := by
    intro h2
    let M : Matrix V (Arc D) ℝ := incidenceMatrix D ℝ
    let B : Matrix (Arc D) (V ⊕ V) ℝ :=
      Matrix.of fun a x ↦ Sum.elim (fun v ↦ M v a) (fun v ↦ -M v a) x
    have hB_mulVec (w : V ⊕ V → ℝ) :
        B *ᵥ w = Mᵀ *ᵥ (fun v ↦ w (Sum.inl v) - w (Sum.inr v)) := by
      ext a
      simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.transpose_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_sub, Finset.sum_sub_distrib,
        neg_mul, Finset.sum_neg_distrib]
      ring
    have hBt_mulVec (c : Arc D → ℝ) :
        Bᵀ *ᵥ c = Sum.elim (M *ᵥ c) (-(M *ᵥ c)) := by
      ext x
      cases x with
      | inl v => simp [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      | inr v => simp [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_neg_distrib]
    have hdual : ∀ c : Arc D → ℝ, 0 ≤ c → 0 ≤ Bᵀ *ᵥ c → 0 ≤ p ⬝ᵥ c := by
      intro c hc0 hBc
      rw [hBt_mulVec] at hBc
      have hMc : M *ᵥ c = 0 := funext fun v ↦
        le_antisymm (neg_nonneg.mp (hBc (Sum.inr v))) (hBc (Sum.inl v))
      exact h2 c hc0 hMc
    obtain ⟨w, hw0, hBw⟩ := (B.exists_nonneg_mulVec_le_iff p).mpr hdual
    refine ⟨fun v ↦ w (Sum.inl v) - w (Sum.inr v), ?_⟩
    rwa [← hB_mulVec w]
  tfae_have 3 → 1 := by
    rintro ⟨z, hz⟩ C hC
    have hsum_le : ∑ a ∈ cycleArcFinset D C, ((incidenceMatrix D ℝ)ᵀ *ᵥ z) a ≤
        ∑ a ∈ cycleArcFinset D C, p a := Finset.sum_le_sum fun a _ ↦ hz a
    have hzero : ∑ a ∈ cycleArcFinset D C, ((incidenceMatrix D ℝ)ᵀ *ᵥ z) a = 0 := by
      simp_rw [transpose_mulVec_incidenceMatrix_apply]
      rw [sum_cycleArcFinset_eq_list_sum hC fun e ↦ z e.2 - z e.1]
      exact sum_sub_cycleArcList C z
    linarith
  tfae_finish

/-- Equivalence between conditions (1) and (2) of `proposition_cycle_ker_potential_tfae`. -/
theorem proposition_cycle_iff_ker [Finite V] (D : Digraph V) [Fintype (Arc D)] (p : Arc D → ℝ) :
    (∀ C : List V, D.IsDirectedCycle C → 0 ≤ ∑ a ∈ cycleArcFinset D C, p a) ↔
      (∀ c : Arc D → ℝ, 0 ≤ c → incidenceMatrix D ℝ *ᵥ c = 0 → 0 ≤ p ⬝ᵥ c) := by
  cases nonempty_fintype V
  exact (proposition_cycle_ker_potential_tfae D p).out 1 2

/-- Equivalence between conditions (2) and (3) of `proposition_cycle_ker_potential_tfae` (Farkas'
lemma for the incidence matrix). -/
theorem proposition_ker_iff_potential [Fintype V] (D : Digraph V) [Fintype (Arc D)]
    (p : Arc D → ℝ) :
    (∀ c : Arc D → ℝ, 0 ≤ c → incidenceMatrix D ℝ *ᵥ c = 0 → 0 ≤ p ⬝ᵥ c) ↔
      (∃ z : V → ℝ, (incidenceMatrix D ℝ)ᵀ *ᵥ z ≤ p) :=
  (proposition_cycle_ker_potential_tfae D p).out 2 3

/-- Equivalence between conditions (1) and (3) of `proposition_cycle_ker_potential_tfae`. -/
theorem proposition_cycle_iff_potential [Fintype V] (D : Digraph V) [Fintype (Arc D)]
    (p : Arc D → ℝ) :
    (∀ C : List V, D.IsDirectedCycle C → 0 ≤ ∑ a ∈ cycleArcFinset D C, p a) ↔
      (∃ z : V → ℝ, (incidenceMatrix D ℝ)ᵀ *ᵥ z ≤ p) :=
  (proposition_cycle_ker_potential_tfae D p).out 1 3

/-- `TauCeti.ArrowWalk.IsCycle` variant of `proposition_cycle_ker_potential_tfae`. -/
theorem proposition_arrowWalk_cycle_ker_potential_tfae [Fintype V] (D : Digraph V)
    [Fintype (Arc D)] (p : Arc D → ℝ) :
    List.TFAE
      [∀ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle →
          0 ≤ (c.arrows.map fun a ↦ p ⟨(a.1, a.2.1), a.2.2.down⟩).sum,
       ∀ c : Arc D → ℝ, 0 ≤ c → incidenceMatrix D ℝ *ᵥ c = 0 → 0 ≤ p ⬝ᵥ c,
       ∃ z : V → ℝ, (incidenceMatrix D ℝ)ᵀ *ᵥ z ≤ p] := by
  have h1 :
      (∀ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle →
          0 ≤ (c.arrows.map fun a ↦ p ⟨(a.1, a.2.1), a.2.2.down⟩).sum) ↔
        (∀ C : List V, D.IsDirectedCycle C → 0 ≤ ∑ a ∈ cycleArcFinset D C, p a) := by
    have hsum_eq : ∀ {v : V} {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle),
        (c.arrows.map fun a ↦ p ⟨(a.1, a.2.1), a.2.2.down⟩).sum =
          ∑ a ∈ cycleArcFinset D c.vertices.dropLast, p a := by
      intro v c hc
      classical
      have hC := isDirectedCycle_dropLast_of_isCycle hc
      have harc : (c.arrows.map fun a ↦ p ⟨(a.1, a.2.1), a.2.2.down⟩) =
          (cycleArcList c.vertices.dropLast).map (fun e ↦
            if h : D.Adj e.1 e.2 then p ⟨e, h⟩ else 0) := by
        have hmap := arrows_map_eq_cycleArcList_dropLast hc
        have hleft : (c.arrows.map fun a ↦ p ⟨(a.1, a.2.1), a.2.2.down⟩) =
            (c.arrows.map fun a ↦ (a.1, a.2.1)).map
              (fun e ↦ if h : D.Adj e.1 e.2 then p ⟨e, h⟩ else 0) := by
          rw [List.map_map]
          refine List.map_congr_left fun a _ ↦ ?_
          simp only [Function.comp_apply]
          split_ifs with h
          · rfl
          · exact absurd a.2.2.down h
        rw [hleft, hmap]
      rw [harc, ← sum_cycleArcFinset_eq_list_sum hC]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [a.2]
    constructor
    · intro h C hC
      obtain ⟨v, c, hc, rfl⟩ := exists_isCycle_of_isDirectedCycle hC
      rw [← hsum_eq hc]
      exact h v c hc
    · intro h v c hc
      rw [hsum_eq hc]
      exact h c.vertices.dropLast (isDirectedCycle_dropLast_of_isCycle hc)
  have ht := proposition_cycle_ker_potential_tfae D p
  tfae_have 1 ↔ 2 := h1.trans (ht.out 1 2)
  tfae_have 2 ↔ 3 := ht.out 2 3
  tfae_finish

end Proposition

/-! ### Non-Vacuity and Separation Witnesses on `Fin 3` -/

section Witnesses

/-- Positive witness on `Fin 3`: for `Digraph.cycTournamentFinThree` and unit arc weights `p = 1`,
all three equivalent conditions of `proposition_cycle_ker_potential_tfae` hold. -/
theorem exists_positive_witness_proposition_fin_three :
    (∀ C : List (Fin 3), Digraph.cycTournamentFinThree.IsDirectedCycle C →
      0 ≤ ∑ _ ∈ cycleArcFinset Digraph.cycTournamentFinThree C, (1 : ℝ)) ∧
      (∀ c : Arc Digraph.cycTournamentFinThree → ℝ, 0 ≤ c →
        incidenceMatrix Digraph.cycTournamentFinThree ℝ *ᵥ c = 0 →
        0 ≤ (fun _ : Arc Digraph.cycTournamentFinThree ↦ (1 : ℝ)) ⬝ᵥ c) ∧
      (∃ z : Fin 3 → ℝ, (incidenceMatrix Digraph.cycTournamentFinThree ℝ)ᵀ *ᵥ z ≤
        fun _ ↦ 1) := by
  refine ⟨fun C _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one, ?_, ?_⟩
  · exact (proposition_cycle_iff_ker Digraph.cycTournamentFinThree (fun _ ↦ 1)).mp
      fun C _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one
  · refine ⟨0, fun _ ↦ ?_⟩
    simp

/-- Negative separation witness on `Fin 3`: assigning weights `(1, 1, -3)` to the directed 3-cycle
`0 → 1 → 2 → 0` in `Digraph.cycTournamentFinThree` violates all three equivalent conditions of
`proposition_cycle_ker_potential_tfae`. -/
theorem exists_negative_witness_proposition_fin_three :
    let p : Arc Digraph.cycTournamentFinThree → ℝ := fun a ↦ if a.1 = (2, 0) then -3 else 1
    ¬ (∀ C : List (Fin 3), Digraph.cycTournamentFinThree.IsDirectedCycle C →
        0 ≤ ∑ a ∈ cycleArcFinset Digraph.cycTournamentFinThree C, p a) ∧
      ¬ (∀ c : Arc Digraph.cycTournamentFinThree → ℝ, 0 ≤ c →
        incidenceMatrix Digraph.cycTournamentFinThree ℝ *ᵥ c = 0 → 0 ≤ p ⬝ᵥ c) ∧
      ¬ (∃ z : Fin 3 → ℝ, (incidenceMatrix Digraph.cycTournamentFinThree ℝ)ᵀ *ᵥ z ≤ p) := by
  let D := Digraph.cycTournamentFinThree
  let p : Arc D → ℝ := fun a ↦ if a.1 = (2, 0) then -3 else 1
  have hC : D.IsDirectedCycle [0, 1, 2] := by
    refine ⟨by decide, by decide, ?_, by simp [D]⟩
    simp [D, List.isChain_cons_cons]
  have hneg : ∑ a ∈ cycleArcFinset D [0, 1, 2], p a < 0 := by
    have hsum : ∑ a ∈ cycleArcFinset D [0, 1, 2], p a =
        ∑ a ∈ cycleArcFinset D [0, 1, 2],
          (if a.1 = (2, 0) then (-3 : ℝ) else 1) := rfl
    rw [hsum, sum_cycleArcFinset_eq_list_sum hC
      (fun e : Fin 3 × Fin 3 ↦ if e = (2, 0) then (-3 : ℝ) else 1)]
    norm_num [cycleArcList_def]
  have hnot1 : ¬ ∀ C : List (Fin 3), D.IsDirectedCycle C →
      0 ≤ ∑ a ∈ cycleArcFinset D C, p a :=
    fun h ↦ not_lt_of_ge (h [0, 1, 2] hC) hneg
  refine ⟨hnot1, ?_, ?_⟩
  · rwa [← proposition_cycle_iff_ker D p]
  · rwa [← proposition_cycle_iff_potential D p]

end Witnesses

end Papers.arxiv_2401_15130
