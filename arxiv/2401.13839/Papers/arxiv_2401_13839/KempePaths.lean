module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2401_13839.Defs
import Mathlib.Tactic.Linarith

/-!
# Maximal Alternating Paths and Kempe Swaps

Executable, unit-cost-tracked (`Cslib.Algorithms.Lean.TimeM ℕ`) traversal and swapping of maximal
`(a, b)`-alternating paths in a partial `D`-edge-coloring (`main.tex:398, 525, 595-597`):

- `PartialEdgeColoring.colorNeighbor`: models the $O(1)$-lookup associative array `M_v[c]` mapping
  color `c ∈ π(v)` to the unique neighbor `u` with `π(vu) = c`.
- `PartialEdgeColoring.freeColorList`: canonical duplicate-free list of free colors at `v`
  depending solely on `π.usedColors v`.
- `traceAltPathM`: traces the unique maximal `(cUsed, cFree)`-alternating path starting at `x` in
  `|E(P)| + 1` steps, proved simple (`Nodup`), edge-alternating, and maximal at both endpoints.
- `swapAltPathM`: swaps `a ↔ b` along `P` in `|E(P)| + 1` steps, preserving validity and
  `coloredEdges`, leaving `usedColors` invariant outside the endpoints of `P`.
- Disjointness and uniqueness lemmas for maximal `(a, b)`-alternating paths used in both
  Sinnamon's expected-length bound (Lemma 10) and Chrobak–Nishizeki non-interaction (Lemma 11).
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib.Algorithms.Lean

section ColorLookup

variable {V : Type*} {G : SimpleGraph V} {D : ℕ}

/-- The unique neighbor `u` of `v` such that `π.color s(v, u) = some c`, or `none` if `c` is
free at `v`. Models the associative array `M_v[c]` of `main.tex:525`. -/
noncomputable def PartialEdgeColoring.colorNeighbor (π : PartialEdgeColoring G D) (v : V)
    (c : Fin D) : Option V :=
  let _ : Decidable (∃ u : V, G.Adj v u ∧ π.color s(v, u) = some c) := Classical.propDecidable _
  if h : ∃ u : V, G.Adj v u ∧ π.color s(v, u) = some c then some h.choose else none

/-- Characterization of `colorNeighbor π v c = some u`. -/
theorem PartialEdgeColoring.colorNeighbor_eq_some_iff (π : PartialEdgeColoring G D) {v u : V}
    {c : Fin D} : π.colorNeighbor v c = some u ↔ G.Adj v u ∧ π.color s(v, u) = some c := by
  classical
  unfold PartialEdgeColoring.colorNeighbor
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · rintro ⟨_, hcol⟩; exact π.eq_of_color_eq h.choose_spec.2 hcol
  · simp only [false_iff]
    exact fun hu ↦ h ⟨u, hu⟩

/-- Characterization of `colorNeighbor π v c = none`. -/
theorem PartialEdgeColoring.colorNeighbor_eq_none_iff [Fintype V] [DecidableRel G.Adj]
    (π : PartialEdgeColoring G D) {v : V} {c : Fin D} :
    π.colorNeighbor v c = none ↔ c ∈ π.freeColors v := by
  classical
  unfold PartialEdgeColoring.colorNeighbor
  split_ifs with h
  · simp only [false_iff, PartialEdgeColoring.mem_freeColors,
      PartialEdgeColoring.mem_usedColors, not_not]
    exact h
  · simp only [true_iff, PartialEdgeColoring.mem_freeColors, PartialEdgeColoring.mem_usedColors]
    exact h

/-- `colorNeighbor π x c` depends only on the colors of edges incident to `x`. -/
theorem PartialEdgeColoring.colorNeighbor_congr {π₁ π₂ : PartialEdgeColoring G D} {x : V}
    (h : ∀ z : V, G.Adj x z → π₁.color s(x, z) = π₂.color s(x, z)) (c : Fin D) :
    π₁.colorNeighbor x c = π₂.colorNeighbor x c := by
  cases h₁ : π₁.colorNeighbor x c with
  | none =>
    cases h₂ : π₂.colorNeighbor x c with
    | none => rfl
    | some u =>
      have hu := (π₂.colorNeighbor_eq_some_iff).mp h₂
      have h1u : π₁.colorNeighbor x c = some u :=
        (π₁.colorNeighbor_eq_some_iff).mpr ⟨hu.1, by rw [h u hu.1]; exact hu.2⟩
      rw [h₁] at h1u
      cases h1u
  | some u =>
    symm
    rw [PartialEdgeColoring.colorNeighbor_eq_some_iff]
    rw [PartialEdgeColoring.colorNeighbor_eq_some_iff] at h₁
    exact ⟨h₁.1, by rw [← h u h₁.1]; exact h₁.2⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- Canonical duplicate-free list of colors free at `v`, ordered by `Fin D`. -/
def PartialEdgeColoring.freeColorList (π : PartialEdgeColoring G D) (v : V) : List (Fin D) :=
  (List.finRange D).filter fun c ↦ decide (c ∈ π.freeColors v)

/-- `freeColorList π v` has no duplicates. -/
theorem PartialEdgeColoring.nodup_freeColorList (π : PartialEdgeColoring G D) (v : V) :
    (π.freeColorList v).Nodup :=
  (List.nodup_finRange D).filter _

/-- Membership characterization of `freeColorList`. -/
theorem PartialEdgeColoring.mem_freeColorList (π : PartialEdgeColoring G D) {v : V} {c : Fin D} :
    c ∈ π.freeColorList v ↔ c ∈ π.freeColors v := by
  simp [PartialEdgeColoring.freeColorList]

/-- `freeColorList π v` depends only on `π.usedColors v`. -/
theorem PartialEdgeColoring.freeColorList_congr {π₁ π₂ : PartialEdgeColoring G D} {v : V}
    (h : π₁.usedColors v = π₂.usedColors v) : π₁.freeColorList v = π₂.freeColorList v := by
  simp only [PartialEdgeColoring.freeColorList,
    PartialEdgeColoring.freeColors_eq_of_usedColors_eq h]

/-- `usedColors π x` depends only on the colors of edges incident to `x`. -/
theorem PartialEdgeColoring.usedColors_congr {π₁ π₂ : PartialEdgeColoring G D} {x : V}
    (h : ∀ z : V, G.Adj x z → π₁.color s(x, z) = π₂.color s(x, z)) :
    π₁.usedColors x = π₂.usedColors x := by
  ext c
  simp only [PartialEdgeColoring.mem_usedColors]
  constructor <;> rintro ⟨z, hxz, hcol⟩
  · exact ⟨z, hxz, by rw [← h z hxz]; exact hcol⟩
  · exact ⟨z, hxz, by rw [h z hxz]; exact hcol⟩

end ColorLookup

section PathEdges

variable {V : Type*}

/-- The list of edges along a vertex list `[v₀, v₁, ..., v_r]`. -/
def pathEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | u :: v :: rest => s(u, v) :: pathEdges (v :: rest)

/-- `pathEdges` of the empty list is empty. -/
@[simp]
theorem pathEdges_nil : pathEdges ([] : List V) = [] := by rfl

/-- `pathEdges` has length `l.length - 1`. -/
@[simp]
theorem length_pathEdges : ∀ l : List V, (pathEdges l).length = l.length - 1
  | [] => by rfl
  | [_] => by rfl
  | _ :: v :: rest => by
    simp only [pathEdges, List.length_cons]
    have ih := length_pathEdges (v :: rest)
    simp only [List.length_cons] at ih
    omega

/-- Indexing characterization of `pathEdges`. -/
theorem getElem_pathEdges : ∀ (l : List V) (i : ℕ) (hi : i < (pathEdges l).length),
    (pathEdges l)[i]'hi =
      s(l[i]'(by rw [length_pathEdges] at hi; omega),
        l[i + 1]'(by rw [length_pathEdges] at hi; omega))
  | [], i, hi => by simp [pathEdges] at hi
  | [_], i, hi => by simp [pathEdges] at hi
  | u :: v :: rest, 0, _ => by rfl
  | u :: v :: rest, i + 1, hi => by
    simp only [pathEdges, List.getElem_cons_succ]
    exact getElem_pathEdges (v :: rest) i (by simpa [pathEdges] using hi)

/-- Membership characterization of `pathEdges`. -/
theorem mem_pathEdges_iff (l : List V) (e : Sym2 V) :
    e ∈ pathEdges l ↔ ∃ (i : ℕ) (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by rw [length_pathEdges] at hi; omega, ?_⟩
    exact getElem_pathEdges l i hi
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by rw [length_pathEdges]; omega, ?_⟩
    exact getElem_pathEdges l i (by rw [length_pathEdges]; omega)

/-- Every vertex incident to an edge of `pathEdges l` belongs to `l`. -/
theorem mem_of_mem_pathEdges {l : List V} {e : Sym2 V} {v : V} (he : e ∈ pathEdges l)
    (hv : v ∈ e) : v ∈ l := by
  rw [mem_pathEdges_iff] at he
  obtain ⟨i, hi, rfl⟩ := he
  rw [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact List.getElem_mem (by omega)
  · exact List.getElem_mem hi

/-- If `l` is `Nodup`, then `pathEdges l` is `Nodup`. -/
theorem nodup_pathEdges {l : List V} (hnd : l.Nodup) : (pathEdges l).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [Fin.mk.injEq]
  dsimp only at heq
  rw [getElem_pathEdges, getElem_pathEdges, Sym2.eq_iff] at heq
  have hi' : i + 1 < l.length := by rw [length_pathEdges] at hi; omega
  have hj' : j + 1 < l.length := by rw [length_pathEdges] at hj; omega
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h1
    simpa using this
  · have h_ij1 : i = j + 1 := by
      have := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, hj'⟩) h1
      simpa using this
    have h_i1j : i + 1 = j := by
      have := hinj (a₁ := ⟨i + 1, hi'⟩) (a₂ := ⟨j, by omega⟩) h2
      simpa using this
    omega

end PathEdges

section AlternatingPaths

variable {V : Type*} {G : SimpleGraph V} {D : ℕ}

/-- Recursive fuel-bounded alternating path tracer using `colorNeighbor` (`M_v[c]`), charging
`1` tick per step. -/
noncomputable def traceAltPathAux (π : PartialEdgeColoring G D) (a b : Fin D) :
    ℕ → V → TimeM ℕ (List V)
  | 0, v => pure [v]
  | fuel + 1, v => do
    TimeM.tick 1
    match π.colorNeighbor v a with
    | none => pure [v]
    | some u =>
      let rest ← traceAltPathAux π b a fuel u
      pure (v :: rest)

/-- Trace the unique maximal `(cUsed, cFree)`-alternating path starting at `x` (where `cFree` is
free at `x`), using `|V|` fuel so that the trace always reaches the maximal endpoint. -/
noncomputable def traceAltPathM [Fintype V] (π : PartialEdgeColoring G D) (x : V)
    (cUsed cFree : Fin D) : TimeM ℕ (List V) :=
  traceAltPathAux π cUsed cFree (Fintype.card V) x

/-- Convenience pure projection of `traceAltPathM`. -/
noncomputable def altPath [Fintype V] (π : PartialEdgeColoring G D) (x : V) (cUsed cFree : Fin D) :
    List V :=
  (traceAltPathM π x cUsed cFree).ret

/-- `traceAltPathAux` always returns a nonempty list whose head is the starting vertex. -/
theorem traceAltPathAux_head (π : PartialEdgeColoring G D) (a b : Fin D) :
    ∀ (fuel : ℕ) (v : V),
      ∃ tail, (traceAltPathAux π a b fuel v).ret = v :: tail
  | 0, _ => ⟨[], by rfl⟩
  | fuel + 1, v => by
    unfold traceAltPathAux
    cases h : π.colorNeighbor v a with
    | none => exact ⟨[], by simp⟩
    | some u =>
      exact ⟨(traceAltPathAux π b a fuel u).ret, by simp [TimeM.ret_bind]⟩

/-- The time cost of `traceAltPathAux` is at most `(pathEdges ret).length + 1`, and equals
`(pathEdges ret).length + 1` whenever the last lookup returned `none` (or `0` at fuel `0`). -/
theorem traceAltPathAux_time_le (π : PartialEdgeColoring G D) :
    ∀ (fuel : ℕ) (a b : Fin D) (v : V),
      (traceAltPathAux π a b fuel v).time ≤
        (pathEdges (traceAltPathAux π a b fuel v).ret).length + 1
  | 0, _, _, _ => by simp [traceAltPathAux, TimeM.time_pure]
  | fuel + 1, a, b, v => by
    unfold traceAltPathAux
    cases h : π.colorNeighbor v a with
    | none =>
      simp [TimeM.time_tick, pathEdges]
    | some u =>
      have ih := traceAltPathAux_time_le π fuel b a u
      obtain ⟨tail, htail⟩ := traceAltPathAux_head π b a fuel u
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
        add_zero]
      rw [htail] at ih ⊢
      simp only [pathEdges, List.length_cons] at ih ⊢
      omega

/-- Every consecutive pair along `traceAltPathAux` is an edge of alternating color `a, b, ...`. -/
theorem traceAltPathAux_step_color (π : PartialEdgeColoring G D) :
    ∀ (fuel : ℕ) (a b : Fin D) (v : V) (i : ℕ)
      (hi : i + 1 < (traceAltPathAux π a b fuel v).ret.length),
      G.Adj ((traceAltPathAux π a b fuel v).ret[i]'(by omega))
        ((traceAltPathAux π a b fuel v).ret[i + 1]'hi) ∧
      π.color s((traceAltPathAux π a b fuel v).ret[i]'(by omega),
        (traceAltPathAux π a b fuel v).ret[i + 1]'hi) =
        some (if Even i then a else b)
  | 0, _, _, _, _, hi => by simp [traceAltPathAux, TimeM.ret_pure] at hi
  | fuel + 1, a, b, v, i, hi => by
    cases h : π.colorNeighbor v a with
    | none =>
      have heq : (traceAltPathAux π a b (fuel + 1) v).ret = [v] := by
        simp [traceAltPathAux, h]
      rw [heq] at hi
      simp at hi
    | some u =>
      have heq : (traceAltPathAux π a b (fuel + 1) v).ret =
          v :: (traceAltPathAux π b a fuel u).ret := by
        simp [traceAltPathAux, h, TimeM.ret_bind]
      have hgen : ∀ (L : List V), L = v :: (traceAltPathAux π b a fuel u).ret →
          ∀ (hL : i + 1 < L.length),
            G.Adj (L[i]'(by omega)) (L[i + 1]'hL) ∧
            π.color s(L[i]'(by omega), L[i + 1]'hL) = some (if Even i then a else b) := by
        rintro _ rfl hL
        obtain ⟨hvu, hcol⟩ := (π.colorNeighbor_eq_some_iff).mp h
        cases i with
        | zero =>
          obtain ⟨tail, htail⟩ := traceAltPathAux_head π b a fuel u
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, htail, Even.zero, ↓reduceIte]
          exact ⟨hvu, hcol⟩
        | succ j =>
          have hj : j + 1 < (traceAltPathAux π b a fuel u).ret.length := by
            simp only [List.length_cons] at hL; omega
          have ih := traceAltPathAux_step_color π fuel b a u j hj
          simp only [List.getElem_cons_succ]
          have hev : Even (j + 1) ↔ ¬ Even j := by
            rw [Nat.even_add_one]
          by_cases hj_even : Even j
          · have hne : ¬ Even (j + 1) := hev.not.mpr (not_not.mpr hj_even)
            simpa [hj_even, hne] using ih
          · have hne : Even (j + 1) := hev.mpr hj_even
            simpa [hj_even, hne] using ih
      exact hgen _ heq hi

variable [Fintype V] [DecidableRel G.Adj]

/-- Any list `l` of alternating `(a, b)`-colored edges starting with `b` free at `l[0]` and
`a ≠ b` has no repeated vertices (`l.Nodup`). -/
theorem nodup_of_alt_edges (π : PartialEdgeColoring G D) {a b : Fin D} (_hab : a ≠ b)
    (l : List V) (hne : l ≠ [])
    (hfree0 : b ∈ π.freeColors (l[0]'(List.length_pos_of_ne_nil hne)))
    (hstep : ∀ (i : ℕ) (hi : i + 1 < l.length),
      G.Adj (l[i]'(by omega)) (l[i + 1]'hi) ∧
      π.color s(l[i]'(by omega), l[i + 1]'hi) = some (if Even i then a else b)) :
    l.Nodup := by
  classical
  by_contra hnot
  have hex : ∃ j : ℕ, ∃ (hj : j < l.length), ∃ i : ℕ, ∃ hij : i < j,
      l[i]'(Nat.lt_trans hij hj) = l[j]'hj := by
    rw [List.nodup_iff_injective_getElem] at hnot
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne_ij⟩ := hnot
    rcases lt_or_gt_of_ne (fun h ↦ hne_ij (Fin.ext h)) with hlt | hgt
    · exact ⟨j, hj, i, hlt, heq⟩
    · exact ⟨i, hi, j, hgt, heq.symm⟩
  let j := Nat.find hex
  have hj_spec : ∃ (hj : j < l.length), ∃ i : ℕ, ∃ hij : i < j,
      l[i]'(Nat.lt_trans hij hj) = l[j]'hj :=
    Nat.find_spec hex
  obtain ⟨hj, i, hij, heq_ij⟩ := hj_spec
  have hmin : ∀ j' < j, ∀ (hj' : j' < l.length) (i' : ℕ) (hi' : i' < j'),
      l[i']'(Nat.lt_trans hi' hj') ≠ l[j']'hj' := by
    intro j' hj'lt hj' i' hi' h
    exact Nat.find_min hex hj'lt ⟨hj', i', hi', h⟩
  have hstep_prev := hstep (j - 1) (by omega)
  have hjm1 : j - 1 + 1 = j := by omega
  have hadj_prev : G.Adj (l[j - 1]'(by omega)) (l[j]'hj) := by
    have h := hstep_prev.1; simp only [hjm1] at h; exact h
  have hcol_prev : π.color s(l[j - 1]'(by omega), l[j]'hj) =
      some (if Even (j - 1) then a else b) := by
    have h := hstep_prev.2; simp only [hjm1] at h; exact h
  have hne_adj : j ≠ i + 1 := by
    intro h
    have hadj_i := (hstep i (by omega)).1
    have hli : l[i]'(by omega) = l[i + 1]'(by omega) := by
      simpa only [h] using heq_ij
    exact G.loopless.irrefl _ (hli ▸ hadj_i)
  have hij2 : i + 2 ≤ j := by omega
  cases i with
  | zero =>
    rw [← heq_ij, Sym2.eq_swap] at hcol_prev
    by_cases hev : Even (j - 1)
    · simp only [hev, ↓reduceIte] at hcol_prev
      have hcol0 := (hstep 0 (by omega)).2
      simp only [Even.zero, ↓reduceIte] at hcol0
      have h1 : l[j - 1]'(by omega) = l[1]'(by omega) := π.eq_of_color_eq hcol_prev hcol0
      by_cases hj2 : j = 2
      · rw [hj2] at hev
        simp at hev
      · exact hmin (j - 1) (by omega) (by omega) 1 (by omega) h1.symm
    · simp only [hev, ↓reduceIte] at hcol_prev
      rw [← heq_ij] at hadj_prev
      exact (π.mem_freeColors_iff_forall.mp hfree0) (l[j - 1]'(by omega)) hadj_prev.symm hcol_prev
  | succ i' =>
    have hprev_i := (hstep i' (by omega)).2
    have hnext_i := (hstep (i' + 1) (by omega)).2
    rw [← heq_ij, Sym2.eq_swap] at hcol_prev
    rw [Sym2.eq_swap] at hprev_i
    by_cases hsame : (if Even (j - 1) then a else b) = (if Even i' then a else b)
    · rw [hsame] at hcol_prev
      have h1 : l[j - 1]'(by omega) = l[i']'(by omega) := π.eq_of_color_eq hcol_prev hprev_i
      exact hmin (j - 1) (by omega) (by omega) i' (by omega) h1.symm
    · have hsame2 : (if Even (j - 1) then a else b) = (if Even (i' + 1) then a else b) := by
        by_cases hevj : Even (j - 1) <;> by_cases hevi : Even i' <;>
          simp [hevj, hevi, Nat.even_add_one] at hsame ⊢
      rw [hsame2] at hcol_prev
      have h1 : l[j - 1]'(by omega) = l[i' + 2]'(by omega) := π.eq_of_color_eq hcol_prev hnext_i
      by_cases hj_eq : j - 1 = i' + 2
      · have hev_eq : Even (i' + 2) ↔ Even i' := by simp [Nat.even_add_one]
        rw [hj_eq] at hsame
        by_cases hevi : Even i' <;> simp [hevi, hev_eq] at hsame
      · exact hmin (j - 1) (by omega) (by omega) (i' + 2) (by omega) h1.symm

/-- When `cUsed ≠ cFree` and `cFree ∈ π.freeColors x`, `traceAltPathM π x cUsed cFree` returns a
duplicate-free list of length at most `|V|`. -/
theorem nodup_altPath (π : PartialEdgeColoring G D) {x : V} {cUsed cFree : Fin D}
    (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x) :
    (altPath π x cUsed cFree).Nodup := by
  obtain ⟨tail, htail⟩ := traceAltPathAux_head π cUsed cFree (Fintype.card V) x
  have hne : altPath π x cUsed cFree ≠ [] := by
    unfold altPath traceAltPathM; rw [htail]; exact List.cons_ne_nil _ _
  refine nodup_of_alt_edges π hab (altPath π x cUsed cFree) hne ?_
    (traceAltPathAux_step_color π (Fintype.card V) cUsed cFree x)
  have h0 : (altPath π x cUsed cFree)[0]'(List.length_pos_of_ne_nil hne) = x := by
    simp [altPath, traceAltPathM, htail]
  rw [h0]
  exact hfree

omit [DecidableRel G.Adj] in
/-- `altPath π x cUsed cFree` starts at `x`. -/
theorem head_altPath (π : PartialEdgeColoring G D) (x : V) (cUsed cFree : Fin D) :
    ∃ tail, altPath π x cUsed cFree = x :: tail :=
  traceAltPathAux_head π cUsed cFree (Fintype.card V) x

omit [DecidableRel G.Adj] in
/-- `altPath π x cUsed cFree` is nonempty. -/
theorem altPath_ne_nil (π : PartialEdgeColoring G D) (x : V) (cUsed cFree : Fin D) :
    altPath π x cUsed cFree ≠ [] := by
  obtain ⟨_, h⟩ := head_altPath π x cUsed cFree
  rw [h]
  exact List.cons_ne_nil _ _

/-- The length of `altPath π x cUsed cFree` is at most `Fintype.card V`. -/
theorem length_altPath_le (π : PartialEdgeColoring G D) {x : V} {cUsed cFree : Fin D}
    (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x) :
    (altPath π x cUsed cFree).length ≤ Fintype.card V :=
  (nodup_altPath π hab hfree).length_le_card

/-- If `traceAltPathAux` finishes with strictly fewer vertices than `fuel + 1`, then the next
alternating color is free at its last vertex. -/
private theorem traceAltPathAux_last_free (π : PartialEdgeColoring G D) :
    ∀ (fuel : ℕ) (a b : Fin D) (v : V)
      (hlt : (traceAltPathAux π a b fuel v).ret.length ≤ fuel),
      (if Even ((traceAltPathAux π a b fuel v).ret.length - 1) then a else b) ∈
        π.freeColors ((traceAltPathAux π a b fuel v).ret.getLast
          (by obtain ⟨_, h⟩ :=
            traceAltPathAux_head π a b fuel v; rw [h]; exact List.cons_ne_nil _ _))
  | 0, a, b, v, hlt => by
    simp [traceAltPathAux, TimeM.ret_pure] at hlt
  | fuel + 1, a, b, v, hlt => by
    cases h : π.colorNeighbor v a with
    | none =>
      have heq : (traceAltPathAux π a b (fuel + 1) v).ret = [v] := by
        simp [traceAltPathAux, h]
      have hgen : ∀ (L : List V), L = [v] → ∀ (hne : L ≠ []),
          (if Even (L.length - 1) then a else b) ∈ π.freeColors (L.getLast hne) := by
        rintro _ rfl _
        simp only [List.length_singleton, Nat.sub_self, Even.zero, ↓reduceIte,
          List.getLast_singleton]
        exact (π.colorNeighbor_eq_none_iff).mp h
      exact hgen _ heq _
    | some u =>
      have heq : (traceAltPathAux π a b (fuel + 1) v).ret =
          v :: (traceAltPathAux π b a fuel u).ret := by
        simp [traceAltPathAux, h, TimeM.ret_bind]
      have hgen : ∀ (L : List V), L = v :: (traceAltPathAux π b a fuel u).ret →
          L.length ≤ fuel + 1 → ∀ (hne : L ≠ []),
          (if Even (L.length - 1) then a else b) ∈ π.freeColors (L.getLast hne) := by
        rintro _ rfl hL _
        simp only [List.length_cons] at hL ⊢
        have hne_u : (traceAltPathAux π b a fuel u).ret ≠ [] := by
          obtain ⟨_, ht⟩ := traceAltPathAux_head π b a fuel u
          rw [ht]
          exact List.cons_ne_nil _ _
        have hlen_u : (traceAltPathAux π b a fuel u).ret.length ≤ fuel := by omega
        have ih := traceAltPathAux_last_free π fuel b a u hlen_u
        rw [List.getLast_cons hne_u]
        have hpos : 1 ≤ (traceAltPathAux π b a fuel u).ret.length :=
          List.length_pos_of_ne_nil hne_u
        have hsub : (traceAltPathAux π b a fuel u).ret.length + 1 - 1 =
            ((traceAltPathAux π b a fuel u).ret.length - 1) + 1 := by omega
        simp only [hsub]
        by_cases hev : Even ((traceAltPathAux π b a fuel u).ret.length - 1)
        · have hne : ¬ Even ((traceAltPathAux π b a fuel u).ret.length - 1 + 1) := by
            rw [Nat.even_add_one]; exact not_not.mpr hev
          simpa [hev, hne] using ih
        · have hne : Even ((traceAltPathAux π b a fuel u).ret.length - 1 + 1) := by
            rw [Nat.even_add_one]; exact hev
          simpa [hev, hne] using ih
      exact hgen _ heq hlt _

/-- Maximality at the far endpoint `w` of `altPath π x cUsed cFree`: the next alternating color
is free at `w`. -/
theorem last_free_altPath (π : PartialEdgeColoring G D) {x : V} {cUsed cFree : Fin D}
    (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x) :
    (if Even ((altPath π x cUsed cFree).length - 1) then cUsed else cFree) ∈
      π.freeColors ((altPath π x cUsed cFree).getLast (altPath_ne_nil π x cUsed cFree)) :=
  traceAltPathAux_last_free π (Fintype.card V) cUsed cFree x (length_altPath_le π hab hfree)

omit [DecidableRel G.Adj] in
/-- Every edge of `altPath π x cUsed cFree` has color `cUsed` or `cFree` in alternating parity. -/
theorem altPath_step_color (π : PartialEdgeColoring G D) (x : V) (cUsed cFree : Fin D) (i : ℕ)
    (hi : i + 1 < (altPath π x cUsed cFree).length) :
    G.Adj ((altPath π x cUsed cFree)[i]'(by omega)) ((altPath π x cUsed cFree)[i + 1]'hi) ∧
    π.color s((altPath π x cUsed cFree)[i]'(by omega), (altPath π x cUsed cFree)[i + 1]'hi) =
      some (if Even i then cUsed else cFree) :=
  traceAltPathAux_step_color π (Fintype.card V) cUsed cFree x i hi

omit [DecidableRel G.Adj] in
/-- Time bound for `traceAltPathM`: at most `|E(P)| + 1` ticks (`O(|P| + 1)`). -/
theorem traceAltPathM_time_le (π : PartialEdgeColoring G D) (x : V) (cUsed cFree : Fin D) :
    (traceAltPathM π x cUsed cFree).time ≤ (pathEdges (altPath π x cUsed cFree)).length + 1 :=
  traceAltPathAux_time_le π (Fintype.card V) cUsed cFree x

/-- Every interior vertex of `altPath` uses both `cUsed` and `cFree`. -/
theorem altPath_interior_usedColors (π : PartialEdgeColoring G D) (x : V) (cUsed cFree : Fin D)
    {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < (altPath π x cUsed cFree).length) :
    cUsed ∈ π.usedColors ((altPath π x cUsed cFree)[i]'(by omega)) ∧
    cFree ∈ π.usedColors ((altPath π x cUsed cFree)[i]'(by omega)) := by
  have hprev := altPath_step_color π x cUsed cFree (i - 1) (by omega)
  have hnext := altPath_step_color π x cUsed cFree i hi1
  have him1 : i - 1 + 1 = i := by omega
  have h1 : G.Adj ((altPath π x cUsed cFree)[i]'(by omega))
      ((altPath π x cUsed cFree)[i - 1]'(by omega)) := by
    have h := hprev.1; simp only [him1] at h; exact h.symm
  have hc1 : π.color s((altPath π x cUsed cFree)[i]'(by omega),
      (altPath π x cUsed cFree)[i - 1]'(by omega)) =
      some (if Even (i - 1) then cUsed else cFree) := by
    rw [Sym2.eq_swap]
    have h := hprev.2; simp only [him1] at h; exact h
  by_cases hev : Even i
  · have hodd : ¬ Even (i - 1) := by
      have : Even (i - 1 + 1) := by simpa [him1] using hev
      rwa [Nat.even_add_one] at this
    simp only [hev, ↓reduceIte] at hnext
    simp only [hodd, ↓reduceIte] at hc1
    exact ⟨π.mem_usedColors.mpr ⟨_, hnext.1, hnext.2⟩, π.mem_usedColors.mpr ⟨_, h1, hc1⟩⟩
  · have hev1 : Even (i - 1) := by
      have : ¬ Even (i - 1 + 1) := by simpa [him1] using hev
      rwa [Nat.even_add_one, not_not] at this
    simp only [hev, ↓reduceIte] at hnext
    simp only [hev1, ↓reduceIte] at hc1
    exact ⟨π.mem_usedColors.mpr ⟨_, h1, hc1⟩, π.mem_usedColors.mpr ⟨_, hnext.1, hnext.2⟩⟩

/-- Every vertex of `altPath` that is not the starting vertex `x` and not the last vertex `w`
uses both `cUsed` and `cFree`. -/
theorem altPath_mem_usedColors_of_ne_endpoints (π : PartialEdgeColoring G D) {x v : V}
    {cUsed cFree : Fin D} (hv : v ∈ altPath π x cUsed cFree) (hvx : v ≠ x)
    (hvw : v ≠ (altPath π x cUsed cFree).getLast (altPath_ne_nil π x cUsed cFree)) :
    cUsed ∈ π.usedColors v ∧ cFree ∈ π.usedColors v := by
  rw [List.mem_iff_getElem] at hv
  obtain ⟨i, hi, rfl⟩ := hv
  have hi0 : 0 < i := by
    by_contra h0
    have hiz : i = 0 := by omega
    subst hiz
    obtain ⟨tail, htail⟩ := head_altPath π x cUsed cFree
    exact hvx (by simp [htail])
  have hi1 : i + 1 < (altPath π x cUsed cFree).length := by
    by_contra hge
    have hil : i = (altPath π x cUsed cFree).length - 1 := by omega
    apply hvw
    rw [List.getLast_eq_getElem]
    congr 1
  exact altPath_interior_usedColors π x cUsed cFree hi0 hi1

/-- If `cUsed ∈ π.usedColors x`, then `altPath π x cUsed cFree` has length at least `2`. -/
theorem two_le_length_altPath_of_mem_usedColors (π : PartialEdgeColoring G D) {x : V}
    {cUsed cFree : Fin D} (hused : cUsed ∈ π.usedColors x) :
    2 ≤ (altPath π x cUsed cFree).length := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  unfold altPath traceAltPathM
  rw [hk]
  unfold traceAltPathAux
  cases h : π.colorNeighbor x cUsed with
  | none =>
    have hf := (π.colorNeighbor_eq_none_iff).mp h
    exact absurd hused (π.mem_freeColors.mp hf)
  | some u =>
    obtain ⟨tail, htail⟩ := traceAltPathAux_head π cFree cUsed k u
    simp [TimeM.ret_bind, htail]

/-- Swap two colors `a` and `b` in an optional color. -/
def swapOptColor {D : ℕ} (a b : Fin D) : Option (Fin D) → Option (Fin D)
  | none => none
  | some c => if c = a then some b else if c = b then some a else some c

/-- `swapOptColor` preserves `isSome`. -/
@[simp]
theorem isSome_swapOptColor {D : ℕ} (a b : Fin D) (o : Option (Fin D)) :
    (swapOptColor a b o).isSome = o.isSome := by
  cases o with
  | none => rfl
  | some c => simp only [swapOptColor]; split_ifs <;> rfl

/-- Raw coloring function obtained by swapping `a` and `b` along `pathEdges P`. -/
def swapAltPathFn [DecidableEq V] (π : PartialEdgeColoring G D) (P : List V) (a b : Fin D)
    (e : Sym2 V) : Option (Fin D) :=
  if e ∈ pathEdges P then swapOptColor a b (π.color e) else π.color e

omit [DecidableRel G.Adj] in
/-- Every edge in `pathEdges (altPath π x cUsed cFree)` has color `some cUsed` or `some cFree`. -/
theorem color_mem_of_mem_pathEdges_altPath (π : PartialEdgeColoring G D) {x : V}
    {cUsed cFree : Fin D} {e : Sym2 V} (he : e ∈ pathEdges (altPath π x cUsed cFree)) :
    π.color e = some cUsed ∨ π.color e = some cFree := by
  rw [mem_pathEdges_iff] at he
  obtain ⟨i, hi, rfl⟩ := he
  have h := (altPath_step_color π x cUsed cFree i hi).2
  by_cases hev : Even i
  · exact Or.inl (by simpa [hev] using h)
  · exact Or.inr (by simpa [hev] using h)

/-- Auxiliary lemma: along `P = altPath π x cUsed cFree`, any vertex `v` is incident to edges of
`pathEdges P` in one of three exact configurations (outside `P`, interior to `P`, or endpoint). -/
private theorem swapAltPathFn_proper [DecidableEq V] (π : PartialEdgeColoring G D) {x : V}
    {cUsed cFree : Fin D} (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x) :
    ∀ ⦃e₁ e₂ : Sym2 V⦄ ⦃v : V⦄ ⦃c : Fin D⦄,
      e₁ ≠ e₂ → v ∈ e₁ → v ∈ e₂ →
      swapAltPathFn π (altPath π x cUsed cFree) cUsed cFree e₁ = some c →
      swapAltPathFn π (altPath π x cUsed cFree) cUsed cFree e₂ ≠ some c := by
  set P := altPath π x cUsed cFree with hP
  have hnd : P.Nodup := nodup_altPath π hab hfree
  have hne : P ≠ [] := altPath_ne_nil π x cUsed cFree
  have hstep : ∀ (i : ℕ) (hi : i + 1 < P.length),
      G.Adj (P[i]'(by omega)) (P[i + 1]'hi) ∧
      π.color s(P[i]'(by omega), P[i + 1]'hi) = some (if Even i then cUsed else cFree) :=
    altPath_step_color π x cUsed cFree
  have hlast_free : (if Even (P.length - 1) then cUsed else cFree) ∈
      π.freeColors (P.getLast hne) :=
    last_free_altPath π hab hfree
  intro e₁ e₂ v c hne_e hv₁ hv₂ h₁ h₂
  -- Helper: if `e ∈ pathEdges P`, its swapped color is `cUsed` or `cFree` and distinct from old.
  have hswap_in : ∀ e ∈ pathEdges P,
      (π.color e = some cUsed ∧ swapAltPathFn π P cUsed cFree e = some cFree) ∨
      (π.color e = some cFree ∧ swapAltPathFn π P cUsed cFree e = some cUsed) := by
    intro e he
    rcases color_mem_of_mem_pathEdges_altPath π he with hc | hc
    · exact Or.inl ⟨hc, by simp [swapAltPathFn, he, hc, swapOptColor]⟩
    · exact Or.inr ⟨hc, by simp [swapAltPathFn, he, hc, swapOptColor, hab.symm]⟩
  -- Helper: if `e ∈ pathEdges P` and `e' ∉ pathEdges P` both contain `v`, then `π.color e' ∉
  -- {cUsed, cFree}`.
  have hother_not_ab : ∀ e e' : Sym2 V, e ∈ pathEdges P → e' ∉ pathEdges P →
      v ∈ e → v ∈ e' → π.color e' ≠ some cUsed ∧ π.color e' ≠ some cFree := by
    intro e e' he he' hve hve'
    have hvp : v ∈ P := mem_of_mem_pathEdges he hve
    rw [List.mem_iff_getElem] at hvp
    obtain ⟨i, hi, rfl⟩ := hvp
    have hnot_c : ∀ col : Fin D, (col = cUsed ∨ col = cFree) → π.color e' ≠ some col := by
      intro col hcol hce'
      -- First handle whether `col` is already used on an edge of `pathEdges P` incident to `P[i]`.
      by_cases hi0 : 0 < i
      · have him1 : i - 1 + 1 = i := by omega
        by_cases hi1 : i + 1 < P.length
        · -- Interior vertex: both `cUsed` and `cFree` occur on edges of `pathEdges P` at `P[i]`.
          have hp := (hstep (i - 1) (by omega)).2
          have hn := (hstep i hi1).2
          have e_prev : s(P[i - 1]'(by omega), P[i]'hi) ∈ pathEdges P :=
            (mem_pathEdges_iff P _).mpr ⟨i - 1, by omega, by simp only [him1]⟩
          have e_next : s(P[i]'hi, P[i + 1]'hi1) ∈ pathEdges P :=
            (mem_pathEdges_iff P _).mpr ⟨i, hi1, rfl⟩
          have hp' : π.color s(P[i - 1]'(by omega), P[i]'hi) =
              some (if Even (i - 1) then cUsed else cFree) := by
            simp only [him1] at hp; exact hp
          have hne_prev : e' ≠ s(P[i - 1]'(by omega), P[i]'hi) := fun h ↦ he' (h ▸ e_prev)
          have hne_next : e' ≠ s(P[i]'hi, P[i + 1]'hi1) := fun h ↦ he' (h ▸ e_next)
          by_cases hevi : Even i
          · have hodd : ¬ Even (i - 1) := by
              have : Even (i - 1 + 1) := him1.symm ▸ hevi
              rwa [Nat.even_add_one] at this
            simp only [hevi, ↓reduceIte] at hn
            simp only [hodd, ↓reduceIte] at hp'
            rcases hcol with rfl | rfl
            · exact π.proper hne_next hve' (Sym2.mem_mk_left _ _) hce' hn
            · exact π.proper hne_prev hve' (Sym2.mem_mk_right _ _) hce' hp'
          · have hev1 : Even (i - 1) := by
              have : ¬ Even (i - 1 + 1) := him1.symm ▸ hevi
              rwa [Nat.even_add_one, not_not] at this
            simp only [hevi, ↓reduceIte] at hn
            simp only [hev1, ↓reduceIte] at hp'
            rcases hcol with rfl | rfl
            · exact π.proper hne_prev hve' (Sym2.mem_mk_right _ _) hce' hp'
            · exact π.proper hne_next hve' (Sym2.mem_mk_left _ _) hce' hn
        · -- Last vertex `i = P.length - 1 ≥ 1`: one color is on `e_prev`, the other is free!
          have hil : i = P.length - 1 := by omega
          have hp := (hstep (i - 1) (by omega)).2
          have e_prev : s(P[i - 1]'(by omega), P[i]'hi) ∈ pathEdges P :=
            (mem_pathEdges_iff P _).mpr ⟨i - 1, by omega, by simp only [him1]⟩
          have hp' : π.color s(P[i - 1]'(by omega), P[i]'hi) =
              some (if Even (i - 1) then cUsed else cFree) := by
            simp only [him1] at hp; exact hp
          have hne_prev : e' ≠ s(P[i - 1]'(by omega), P[i]'hi) := fun h ↦ he' (h ▸ e_prev)
          have hlf : (if Even i then cUsed else cFree) ∈ π.freeColors (P[i]'hi) := by
            rw [List.getLast_eq_getElem] at hlast_free
            simp only [← hil] at hlast_free
            exact hlast_free
          have hce'_adj : ∃ u, e' = s(P[i]'hi, u) ∧ G.Adj (P[i]'hi) u := by
            induction e' using Sym2.ind with
            | _ a₁ a₂ =>
              have hadj : G.Adj a₁ a₂ := π.adj_of_color_eq_some hce'
              rw [Sym2.mem_iff] at hve'
              rcases hve' with rfl | rfl
              · exact ⟨a₂, rfl, hadj⟩
              · exact ⟨a₁, Sym2.eq_swap, hadj.symm⟩
          obtain ⟨u, he'_eq, hadj_u⟩ := hce'_adj
          rw [he'_eq] at hce'
          by_cases hevi : Even i
          · have hodd : ¬ Even (i - 1) := by
              have : Even (i - 1 + 1) := him1.symm ▸ hevi
              rwa [Nat.even_add_one] at this
            simp only [hevi, ↓reduceIte] at hlf
            simp only [hodd, ↓reduceIte] at hp'
            rcases hcol with rfl | rfl
            · exact (π.mem_freeColors_iff_forall.mp hlf) u hadj_u hce'
            · rw [← he'_eq] at hce'
              exact π.proper hne_prev hve' (Sym2.mem_mk_right _ _) hce' hp'
          · have hev1 : Even (i - 1) := by
              have : ¬ Even (i - 1 + 1) := him1.symm ▸ hevi
              rwa [Nat.even_add_one, not_not] at this
            simp only [hevi, ↓reduceIte] at hlf
            simp only [hev1, ↓reduceIte] at hp'
            rcases hcol with rfl | rfl
            · rw [← he'_eq] at hce'
              exact π.proper hne_prev hve' (Sym2.mem_mk_right _ _) hce' hp'
            · exact (π.mem_freeColors_iff_forall.mp hlf) u hadj_u hce'
      · -- First vertex `i = 0`: `cFree` is free at `x`, and `cUsed` is on `s(P[0], P[1])`.
        have hiz : i = 0 := by omega
        subst hiz
        have hP0 : P[0]'hi = x := by
          obtain ⟨tail, htail⟩ := head_altPath π x cUsed cFree
          simp [P, htail]
        have hlen2 : 1 < P.length := by
          rw [mem_pathEdges_iff] at he
          obtain ⟨k, hk, _⟩ := he
          omega
        have hn := (hstep 0 hlen2).2
        simp only [Even.zero, ↓reduceIte] at hn
        have e_next : s(P[0]'hi, P[1]'hlen2) ∈ pathEdges P :=
          (mem_pathEdges_iff P _).mpr ⟨0, hlen2, rfl⟩
        have hne_next : e' ≠ s(P[0]'hi, P[1]'hlen2) := fun h ↦ he' (h ▸ e_next)
        rcases hcol with rfl | rfl
        · exact π.proper hne_next hve' (Sym2.mem_mk_left _ _) hce' hn
        · induction e' using Sym2.ind with
          | _ a₁ a₂ =>
            have hadj : G.Adj a₁ a₂ := π.adj_of_color_eq_some hce'
            rw [Sym2.mem_iff] at hve'
            rcases hve' with rfl | rfl
            · rw [hP0] at hadj hce'
              exact (π.mem_freeColors_iff_forall.mp hfree) a₂ hadj hce'
            · rw [hP0] at hadj hce'
              rw [Sym2.eq_swap] at hce'
              exact (π.mem_freeColors_iff_forall.mp hfree) a₁ hadj.symm hce'
    exact ⟨hnot_c cUsed (Or.inl rfl), hnot_c cFree (Or.inr rfl)⟩
  by_cases he₁ : e₁ ∈ pathEdges P <;> by_cases he₂ : e₂ ∈ pathEdges P
  · -- Both edges in `pathEdges P`: they had different original colors, so swapped colors differ.
    rcases hswap_in e₁ he₁ with ⟨h1o, h1n⟩ | ⟨h1o, h1n⟩ <;>
    rcases hswap_in e₂ he₂ with ⟨h2o, h2n⟩ | ⟨h2o, h2n⟩
    · exact π.proper hne_e hv₁ hv₂ h1o h2o
    · rw [h1n] at h₁; rw [h2n] at h₂
      exact hab ((Option.some.inj h₂).trans (Option.some.inj h₁).symm)
    · rw [h1n] at h₁; rw [h2n] at h₂
      exact hab ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    · exact π.proper hne_e hv₁ hv₂ h1o h2o
  · -- `e₁ ∈ pathEdges P`, `e₂ ∉ pathEdges P`
    simp only [swapAltPathFn, he₂, ↓reduceIte] at h₂
    have ⟨hnu, hnf⟩ := hother_not_ab e₁ e₂ he₁ he₂ hv₁ hv₂
    rcases hswap_in e₁ he₁ with ⟨_, h1n⟩ | ⟨_, h1n⟩
    · rw [h1n] at h₁; cases Option.some.inj h₁; exact hnf h₂
    · rw [h1n] at h₁; cases Option.some.inj h₁; exact hnu h₂
  · -- `e₁ ∉ pathEdges P`, `e₂ ∈ pathEdges P`
    simp only [swapAltPathFn, he₁, ↓reduceIte] at h₁
    have ⟨hnu, hnf⟩ := hother_not_ab e₂ e₁ he₂ he₁ hv₂ hv₁
    rcases hswap_in e₂ he₂ with ⟨_, h2n⟩ | ⟨_, h2n⟩
    · rw [h2n] at h₂; cases Option.some.inj h₂; exact hnf h₁
    · rw [h2n] at h₂; cases Option.some.inj h₂; exact hnu h₁
  · -- Neither in `pathEdges P`
    simp only [swapAltPathFn, he₁, he₂, ↓reduceIte] at h₁ h₂
    exact π.proper hne_e hv₁ hv₂ h₁ h₂

/-- Swap colors `cUsed` and `cFree` along `altPath π x cUsed cFree`, producing a valid
`PartialEdgeColoring G D`. -/
noncomputable def swapAltPath [DecidableEq V] (π : PartialEdgeColoring G D) {x : V}
    {cUsed cFree : Fin D} (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x) :
    PartialEdgeColoring G D where
  color := swapAltPathFn π (altPath π x cUsed cFree) cUsed cFree
  color_eq_none_of_notMem e he := by
    unfold swapAltPathFn
    rw [π.color_eq_none_of_notMem e he]
    split_ifs <;> rfl
  proper := swapAltPathFn_proper π hab hfree

/-- Time-tracked Kempe swap along `altPath π x cUsed cFree`, charging `1` tick per edge of `P`
plus `1` overhead tick (`O(|P| + 1)`). -/
noncomputable def swapAltPathM [DecidableEq V] (π : PartialEdgeColoring G D) {x : V}
    {cUsed cFree : Fin D} (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x) :
    TimeM ℕ (PartialEdgeColoring G D) := do
  TimeM.tick ((pathEdges (altPath π x cUsed cFree)).length + 1)
  pure (swapAltPath π hab hfree)

/-- `swapAltPathM` returns `swapAltPath` in `|E(P)| + 1` ticks. -/
theorem swapAltPathM_time [DecidableEq V] (π : PartialEdgeColoring G D) {x : V}
    {cUsed cFree : Fin D} (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x) :
    (swapAltPathM π hab hfree).time = (pathEdges (altPath π x cUsed cFree)).length + 1 := by
  simp [swapAltPathM, TimeM.time_tick]

/-- `swapAltPath` swaps `cUsed` to `cFree` on every `cUsed`-colored edge of `P`. -/
theorem color_swapAltPath_of_mem_cUsed [DecidableEq V] (π : PartialEdgeColoring G D) {x : V}
    {cUsed cFree : Fin D} (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x)
    {e : Sym2 V} (he : e ∈ pathEdges (altPath π x cUsed cFree)) (hc : π.color e = some cUsed) :
    (swapAltPath π hab hfree).color e = some cFree := by
  simp [swapAltPath, swapAltPathFn, he, hc, swapOptColor]

/-- `swapAltPath` preserves `coloredEdges`. -/
theorem coloredEdges_swapAltPath [DecidableEq V] (π : PartialEdgeColoring G D) {x : V}
    {cUsed cFree : Fin D} (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x) :
    (swapAltPath π hab hfree).coloredEdges = π.coloredEdges := by
  ext e
  simp only [PartialEdgeColoring.mem_coloredEdges, swapAltPath, swapAltPathFn]
  split_ifs <;> simp

/-- `swapAltPath` leaves every edge outside `pathEdges (altPath π x cUsed cFree)` unchanged. -/
theorem color_swapAltPath_of_notMem [DecidableEq V] (π : PartialEdgeColoring G D) {x : V}
    {cUsed cFree : Fin D} (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x)
    {e : Sym2 V} (he : e ∉ pathEdges (altPath π x cUsed cFree)) :
    (swapAltPath π hab hfree).color e = π.color e := by
  simp [swapAltPath, swapAltPathFn, he]

/-- `swapAltPath` does not change `usedColors` at any vertex other than `x` and the far endpoint
`w` of `altPath π x cUsed cFree`. -/
theorem usedColors_swapAltPath_of_ne_endpoints [DecidableEq V] (π : PartialEdgeColoring G D)
    {x v : V} {cUsed cFree : Fin D} (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x)
    (hvx : v ≠ x)
    (hvw : v ≠ (altPath π x cUsed cFree).getLast (altPath_ne_nil π x cUsed cFree)) :
    (swapAltPath π hab hfree).usedColors v = π.usedColors v := by
  set P := altPath π x cUsed cFree with hP
  by_cases hvp : v ∈ P
  · -- Interior vertex of `P`: both `cUsed` and `cFree` are used before AND after!
    have ⟨hu, hf⟩ := altPath_mem_usedColors_of_ne_endpoints π hvp hvx hvw
    rw [List.mem_iff_getElem] at hvp
    obtain ⟨i, hi, rfl⟩ := hvp
    have hi0 : 0 < i := by
      by_contra h0
      have hiz : i = 0 := by omega
      subst hiz
      obtain ⟨tail, htail⟩ := head_altPath π x cUsed cFree
      exact hvx (by simp [P, htail])
    have hi1 : i + 1 < P.length := by
      by_contra hge
      have hil : i = P.length - 1 := by omega
      apply hvw; rw [List.getLast_eq_getElem]; congr 1
    have him1 : i - 1 + 1 = i := by omega
    have hstep : ∀ (k : ℕ) (hk : k + 1 < P.length),
        G.Adj (P[k]'(by omega)) (P[k + 1]'hk) ∧
        π.color s(P[k]'(by omega), P[k + 1]'hk) = some (if Even k then cUsed else cFree) :=
      altPath_step_color π x cUsed cFree
    have hp := hstep (i - 1) (by omega)
    have hn := hstep i hi1
    have e_prev : s(P[i - 1]'(by omega), P[i]'hi) ∈ pathEdges P :=
      (mem_pathEdges_iff P _).mpr ⟨i - 1, by omega, by simp only [him1]⟩
    have e_next : s(P[i]'hi, P[i + 1]'hi1) ∈ pathEdges P :=
      (mem_pathEdges_iff P _).mpr ⟨i, hi1, rfl⟩
    ext col
    simp only [PartialEdgeColoring.mem_usedColors]
    constructor
    · rintro ⟨z, hvz, hcol⟩
      by_cases he : s(P[i]'hi, z) ∈ pathEdges P
      · simp only [swapAltPath, swapAltPathFn, ← hP, he, ↓reduceIte] at hcol
        rcases color_mem_of_mem_pathEdges_altPath π he with ho | ho
        · simp only [ho, swapOptColor, ↓reduceIte, Option.some.injEq] at hcol
          subst hcol; exact π.mem_usedColors.mp hf
        · simp only [ho, swapOptColor, hab.symm, ↓reduceIte, Option.some.injEq] at hcol
          subst hcol; exact π.mem_usedColors.mp hu
      · simp only [swapAltPath, swapAltPathFn, ← hP, he, ↓reduceIte] at hcol
        exact ⟨z, hvz, hcol⟩
    · rintro ⟨z, hvz, hcol⟩
      by_cases he : s(P[i]'hi, z) ∈ pathEdges P
      · -- `col ∈ {cUsed, cFree}`; the other incident path edge now carries `col`!
        have hp_adj : G.Adj (P[i]'hi) (P[i - 1]'(by omega)) := by
          have h := hp.1; simp only [him1] at h; exact h.symm
        have hp_col : π.color s(P[i]'hi, P[i - 1]'(by omega)) =
            some (if Even (i - 1) then cUsed else cFree) := by
          rw [Sym2.eq_swap]; have h := hp.2; simp only [him1] at h; exact h
        have hp_mem : s(P[i]'hi, P[i - 1]'(by omega)) ∈ pathEdges P := by
          rw [Sym2.eq_swap]; exact e_prev
        have hcol_ab : col = cUsed ∨ col = cFree := by
          rcases color_mem_of_mem_pathEdges_altPath π he with ho | ho
          · rw [ho] at hcol; exact Or.inl (Option.some.inj hcol).symm
          · rw [ho] at hcol; exact Or.inr (Option.some.inj hcol).symm
        by_cases hevi : Even i
        · have hodd : ¬ Even (i - 1) := by
            have : Even (i - 1 + 1) := him1.symm ▸ hevi
            rwa [Nat.even_add_one] at this
          simp only [hevi, ↓reduceIte] at hn
          simp only [hodd, ↓reduceIte] at hp_col
          rcases hcol_ab with rfl | rfl
          · exact ⟨P[i - 1]'(by omega), hp_adj, by
              simp [swapAltPath, swapAltPathFn, ← hP, hp_mem, hp_col, swapOptColor, hab.symm]⟩
          · exact ⟨P[i + 1]'hi1, hn.1, by
              simp [swapAltPath, swapAltPathFn, ← hP, e_next, hn.2, swapOptColor]⟩
        · have hev1 : Even (i - 1) := by
            have : ¬ Even (i - 1 + 1) := him1.symm ▸ hevi
            rwa [Nat.even_add_one, not_not] at this
          simp only [hevi, ↓reduceIte] at hn
          simp only [hev1, ↓reduceIte] at hp_col
          rcases hcol_ab with rfl | rfl
          · exact ⟨P[i + 1]'hi1, hn.1, by
              simp [swapAltPath, swapAltPathFn, ← hP, e_next, hn.2, swapOptColor, hab.symm]⟩
          · exact ⟨P[i - 1]'(by omega), hp_adj, by
              simp [swapAltPath, swapAltPathFn, ← hP, hp_mem, hp_col, swapOptColor]⟩
      · exact ⟨z, hvz, by simp [swapAltPath, swapAltPathFn, ← hP, he, hcol]⟩
  · -- `v ∉ P`: no incident edge is in `pathEdges P`.
    apply PartialEdgeColoring.usedColors_congr
    intro z _
    have hnot : s(v, z) ∉ pathEdges P :=
      fun he ↦ hvp (mem_of_mem_pathEdges he (Sym2.mem_mk_left v z))
    exact color_swapAltPath_of_notMem π hab hfree hnot

/-- After `swapAltPath`, `cUsed` is free at `x` (even when `P = [x]`, in which case `cUsed` was
already free at `x`). -/
theorem cUsed_mem_freeColors_swapAltPath [DecidableEq V] (π : PartialEdgeColoring G D) {x : V}
    {cUsed cFree : Fin D} (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x) :
    cUsed ∈ (swapAltPath π hab hfree).freeColors x := by
  set P := altPath π x cUsed cFree with hP
  rw [PartialEdgeColoring.mem_freeColors_iff_forall]
  intro z hxz hcol
  by_cases he : s(x, z) ∈ pathEdges P
  · simp only [swapAltPath, swapAltPathFn, ← hP, he, ↓reduceIte] at hcol
    rcases color_mem_of_mem_pathEdges_altPath π he with ho | ho
    · simp only [ho, swapOptColor, ↓reduceIte, Option.some.injEq] at hcol
      exact hab hcol.symm
    · exact (π.mem_freeColors_iff_forall.mp hfree) z hxz ho
  · simp only [swapAltPath, swapAltPathFn, ← hP, he, ↓reduceIte] at hcol
    have hlen2 : 2 ≤ P.length :=
      two_le_length_altPath_of_mem_usedColors π (π.mem_usedColors.mpr ⟨z, hxz, hcol⟩)
    have h0 : P[0]'(by omega) = x := by
      obtain ⟨tail, htail⟩ := head_altPath π x cUsed cFree
      simp [P, htail]
    have hstep0 : π.color s(P[0]'(by omega), P[1]'(by omega)) =
        some (if Even 0 then cUsed else cFree) :=
      (altPath_step_color π x cUsed cFree 0 (by rw [← hP]; omega)).2
    simp only [Even.zero, ↓reduceIte, h0] at hstep0
    have hz : z = P[1]'(by omega) := π.eq_of_color_eq hcol hstep0
    apply he
    rw [mem_pathEdges_iff]
    exact ⟨0, by omega, by rw [h0, hz]⟩

/-- After `swapAltPath` on a path of length `≥ 2` ending at `w` with `cUsed ∈ π.freeColors w`,
`cFree` becomes free at `w` and every other free color of `w` (distinct from `cUsed`) stays free. -/
theorem freeColors_swapAltPath_last_of_cUsed_free [DecidableEq V] (π : PartialEdgeColoring G D)
    {x : V} {cUsed cFree : Fin D} (hab : cUsed ≠ cFree) (hfree : cFree ∈ π.freeColors x)
    (hlen2 : 2 ≤ (altPath π x cUsed cFree).length)
    (hlast_cUsed : cUsed ∈ π.freeColors ((altPath π x cUsed cFree).getLast
      (altPath_ne_nil π x cUsed cFree))) :
    (swapAltPath π hab hfree).freeColors
        ((altPath π x cUsed cFree).getLast (altPath_ne_nil π x cUsed cFree)) =
      insert cFree ((π.freeColors
        ((altPath π x cUsed cFree).getLast (altPath_ne_nil π x cUsed cFree))).erase cUsed) := by
  set P := altPath π x cUsed cFree with hP
  set w := P.getLast (altPath_ne_nil π x cUsed cFree)
  have hnd : P.Nodup := nodup_altPath π hab hfree
  have hstep : ∀ (i : ℕ) (hi : i + 1 < P.length),
      G.Adj (P[i]'(by omega)) (P[i + 1]'hi) ∧
      π.color s(P[i]'(by omega), P[i + 1]'hi) = some (if Even i then cUsed else cFree) :=
    altPath_step_color π x cUsed cFree
  -- The last edge `eLast = s(P[L-2], w)` must have color `cFree` (since `cUsed` is free at `w`).
  have hlast_idx : P.length - 2 + 1 < P.length := by omega
  have hlast_eq : P[P.length - 2 + 1]'hlast_idx = w := by
    simp only [w, List.getLast_eq_getElem]
    congr 1; omega
  have heLast_mem : s(P[P.length - 2]'(by omega), w) ∈ pathEdges P := by
    rw [mem_pathEdges_iff]
    exact ⟨P.length - 2, hlast_idx, by rw [hlast_eq]⟩
  have heLast_step := hstep (P.length - 2) hlast_idx
  have heLast_adj : G.Adj w (P[P.length - 2]'(by omega)) := by
    have := heLast_step.1; rw [hlast_eq] at this; exact this.symm
  have heLast_col : π.color s(w, P[P.length - 2]'(by omega)) = some cFree := by
    have hc := heLast_step.2
    rw [hlast_eq, Sym2.eq_swap] at hc
    by_cases hev : Even (P.length - 2)
    · simp only [hev, ↓reduceIte] at hc
      exact False.elim ((π.mem_freeColors_iff_forall.mp hlast_cUsed) _ heLast_adj hc)
    · simpa [hev] using hc
  -- Any edge of `pathEdges P` incident to `w` equals `s(w, P[L-2])`.
  have huniq_edge : ∀ z : V, s(w, z) ∈ pathEdges P → z = P[P.length - 2]'(by omega) := by
    intro z hz
    rw [mem_pathEdges_iff] at hz
    obtain ⟨i, hi, heq⟩ := hz
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hw_idx : w = P[P.length - 1]'(by omega) := List.getLast_eq_getElem _
    rw [hw_idx, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : P.length - 1 = i := by
        have := hinj (a₁ := ⟨P.length - 1, by omega⟩) (a₂ := ⟨i, by omega⟩) h1
        simpa using this
      omega
    · have : P.length - 1 = i + 1 := by
        have := hinj (a₁ := ⟨P.length - 1, by omega⟩) (a₂ := ⟨i + 1, hi⟩) h1
        simpa using this
      have hi_eq : i = P.length - 2 := by omega
      subst h2
      congr 1
  ext col
  simp only [PartialEdgeColoring.mem_freeColors_iff_forall, Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hfree_after
    by_cases hcf : col = cFree
    · exact Or.inl hcf
    · refine Or.inr ⟨?_, fun u hwu hcol ↦ ?_⟩
      · intro hcu
        rw [hcu] at hfree_after
        have h1 : (swapAltPath π hab hfree).color s(w, P[P.length - 2]'(by omega)) =
          some cUsed := by
          have hm : s(w, P[P.length - 2]'(by omega)) ∈ pathEdges P := by
            rw [Sym2.eq_swap]; exact heLast_mem
          simp [swapAltPath, swapAltPathFn, ← hP, hm, heLast_col, swapOptColor, hab.symm]
        exact hfree_after _ heLast_adj h1
      · by_cases hu : s(w, u) ∈ pathEdges P
        · have hu_eq := huniq_edge u hu
          rw [hu_eq, heLast_col] at hcol
          exact hcf (Option.some.inj hcol).symm
        · exact hfree_after u hwu (by rw [color_swapAltPath_of_notMem π hab hfree hu]; exact hcol)
  · rintro (rfl | ⟨hne_u, hfree_before⟩)
    · intro u hwu hcol
      by_cases hu : s(w, u) ∈ pathEdges P
      · have hu_eq := huniq_edge u hu
        rw [hu_eq] at hcol hu
        simp only [swapAltPath, swapAltPathFn, ← hP, hu, ↓reduceIte, heLast_col, swapOptColor,
          hab.symm, Option.some.injEq] at hcol
        exact hab hcol
      · rw [color_swapAltPath_of_notMem π hab hfree hu] at hcol
        have hu_eq : u = P[P.length - 2]'(by omega) := π.eq_of_color_eq hcol heLast_col
        rw [hu_eq, Sym2.eq_swap] at hu
        exact hu heLast_mem
    · intro u hwu hcol
      by_cases hu : s(w, u) ∈ pathEdges P
      · have hu_eq := huniq_edge u hu
        rw [hu_eq] at hcol hu
        simp only [swapAltPath, swapAltPathFn, ← hP, hu, ↓reduceIte, heLast_col, swapOptColor,
          hab.symm, Option.some.injEq] at hcol
        exact hne_u hcol.symm
      · rw [color_swapAltPath_of_notMem π hab hfree hu] at hcol
        exact hfree_before u hwu hcol

/-- Reversing `altPath` from its far endpoint `w` produces the exact reversed list of vertices:
in particular, any two maximal `(a, b)`-alternating paths starting at `x₁` and `x₂` are
vertex-disjoint unless `x₂ = x₁` or `x₂` is the far endpoint of `altPath π x₁`. -/
theorem altPath_disjoint_of_ne_endpoints (π : PartialEdgeColoring G D) {a b : Fin D} (_hab : a ≠ b)
    {x₁ x₂ : V} {cUsed₁ cFree₁ cUsed₂ cFree₂ : Fin D}
    (ht₁ : ({cUsed₁, cFree₁} : Finset (Fin D)) = {a, b})
    (ht₂ : ({cUsed₂, cFree₂} : Finset (Fin D)) = {a, b})
    (hfree₁ : cFree₁ ∈ π.freeColors x₁) (hfree₂ : cFree₂ ∈ π.freeColors x₂)
    (hne₁ : cUsed₁ ≠ cFree₁) (_hne₂ : cUsed₂ ≠ cFree₂)
    (hx : x₂ ≠ x₁)
    (hw : x₂ ≠ (altPath π x₁ cUsed₁ cFree₁).getLast (altPath_ne_nil π x₁ cUsed₁ cFree₁)) :
    ∀ v ∈ altPath π x₁ cUsed₁ cFree₁, v ∉ altPath π x₂ cUsed₂ cFree₂ := by
  set P₁ := altPath π x₁ cUsed₁ cFree₁
  set P₂ := altPath π x₂ cUsed₂ cFree₂
  have hmem_ab₁ : cUsed₁ ∈ ({a, b} : Finset (Fin D)) ∧ cFree₁ ∈ ({a, b} : Finset (Fin D)) := by
    rw [← ht₁]; simp
  have hmem_ab₂ : cUsed₂ ∈ ({a, b} : Finset (Fin D)) ∧ cFree₂ ∈ ({a, b} : Finset (Fin D)) := by
    rw [← ht₂]; simp
  -- Show by induction on index `j` in `P₂` that `P₂[j] ∉ P₁`.
  intro v hv₁ hv₂
  rw [List.mem_iff_getElem] at hv₂
  obtain ⟨j, hj, rfl⟩ := hv₂
  revert hv₁
  induction j with
  | zero =>
    intro hv₁
    have hP20 : P₂[0]'hj = x₂ := by
      obtain ⟨tail, htail⟩ := head_altPath π x₂ cUsed₂ cFree₂
      simp [P₂, htail]
    rw [hP20] at hv₁
    have ⟨hu₁, hf₁⟩ := altPath_mem_usedColors_of_ne_endpoints π hv₁ hx hw
    have hcf₂_in : cFree₂ ∈ ({cUsed₁, cFree₁} : Finset (Fin D)) := by
      rw [ht₁]; exact hmem_ab₂.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcf₂_in
    rcases hcf₂_in with rfl | rfl
    · exact (π.mem_freeColors.mp hfree₂) hu₁
    · exact (π.mem_freeColors.mp hfree₂) hf₁
  | succ k ih =>
    intro hv₁
    have hk : k < P₂.length := by omega
    have hnot_k : P₂[k]'hk ∉ P₁ := ih hk
    -- Edge `s(P₂[k], P₂[k+1])` has color `col ∈ {a, b}`, and `P₂[k+1] ∈ P₁`.
    have hstep₂ : G.Adj (P₂[k]'hk) (P₂[k + 1]'hj) ∧
        π.color s(P₂[k]'hk, P₂[k + 1]'hj) = some (if Even k then cUsed₂ else cFree₂) :=
      altPath_step_color π x₂ cUsed₂ cFree₂ k hj
    set col := if Even k then cUsed₂ else cFree₂
    have hcol_in : col ∈ ({cUsed₁, cFree₁} : Finset (Fin D)) := by
      rw [ht₁]
      by_cases hev : Even k
      · simpa [col, hev] using hmem_ab₂.1
      · simpa [col, hev] using hmem_ab₂.2
    rw [List.mem_iff_getElem] at hv₁
    obtain ⟨i, hi, heq_v⟩ := hv₁
    have hstep₁ : ∀ (m : ℕ) (hm : m + 1 < P₁.length),
        G.Adj (P₁[m]'(by omega)) (P₁[m + 1]'hm) ∧
        π.color s(P₁[m]'(by omega), P₁[m + 1]'hm) = some (if Even m then cUsed₁ else cFree₁) :=
      altPath_step_color π x₁ cUsed₁ cFree₁
    have hcol_at_Pi : π.color s(P₁[i]'hi, P₂[k]'hk) = some col := by
      rw [heq_v, Sym2.eq_swap]; exact hstep₂.2
    have hadj_Pi : G.Adj (P₁[i]'hi) (P₂[k]'hk) := by
      rw [heq_v]; exact hstep₂.1.symm
    -- Show `P₂[k]` must equal `P₁[i - 1]` or `P₁[i + 1]`, contradicting `P₂[k] ∉ P₁`!
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcol_in
    by_cases hi0 : 0 < i
    · have him1 : i - 1 + 1 = i := by omega
      by_cases hi1 : i + 1 < P₁.length
      · have hp := (hstep₁ (i - 1) (by omega)).2
        have hn := (hstep₁ i hi1).2
        have hp' : π.color s(P₁[i]'hi, P₁[i - 1]'(by omega)) =
            some (if Even (i - 1) then cUsed₁ else cFree₁) := by
          rw [Sym2.eq_swap]; simp only [him1] at hp; exact hp
        by_cases hevi : Even i
        · have hodd : ¬ Even (i - 1) := by
            have : Even (i - 1 + 1) := him1.symm ▸ hevi
            rwa [Nat.even_add_one] at this
          simp only [hevi, ↓reduceIte] at hn
          simp only [hodd, ↓reduceIte] at hp'
          rcases hcol_in with rfl | rfl
          · exact hnot_k ((π.eq_of_color_eq hcol_at_Pi hn) ▸ List.getElem_mem hi1)
          · exact hnot_k ((π.eq_of_color_eq hcol_at_Pi hp') ▸ List.getElem_mem (by omega))
        · have hev1 : Even (i - 1) := by
            have : ¬ Even (i - 1 + 1) := him1.symm ▸ hevi
            rwa [Nat.even_add_one, not_not] at this
          simp only [hevi, ↓reduceIte] at hn
          simp only [hev1, ↓reduceIte] at hp'
          rcases hcol_in with rfl | rfl
          · exact hnot_k ((π.eq_of_color_eq hcol_at_Pi hp') ▸ List.getElem_mem (by omega))
          · exact hnot_k ((π.eq_of_color_eq hcol_at_Pi hn) ▸ List.getElem_mem hi1)
      · have hil : i = P₁.length - 1 := by omega
        have hp := (hstep₁ (i - 1) (by omega)).2
        have hp' : π.color s(P₁[i]'hi, P₁[i - 1]'(by omega)) =
            some (if Even (i - 1) then cUsed₁ else cFree₁) := by
          rw [Sym2.eq_swap]; simp only [him1] at hp; exact hp
        have hlf : (if Even i then cUsed₁ else cFree₁) ∈ π.freeColors (P₁[i]'hi) := by
          have hlast := last_free_altPath π hne₁ hfree₁
          rw [List.getLast_eq_getElem] at hlast
          have hlast' : (if Even (P₁.length - 1) then cUsed₁ else cFree₁) ∈
              π.freeColors (P₁[P₁.length - 1]'(by omega)) := hlast
          simp only [← hil] at hlast'
          exact hlast'
        by_cases hevi : Even i
        · have hodd : ¬ Even (i - 1) := by
            have : Even (i - 1 + 1) := him1.symm ▸ hevi
            rwa [Nat.even_add_one] at this
          simp only [hevi, ↓reduceIte] at hlf
          simp only [hodd, ↓reduceIte] at hp'
          rcases hcol_in with rfl | rfl
          · exact (π.mem_freeColors_iff_forall.mp hlf) _ hadj_Pi hcol_at_Pi
          · exact hnot_k ((π.eq_of_color_eq hcol_at_Pi hp') ▸ List.getElem_mem (by omega))
        · have hev1 : Even (i - 1) := by
            have : ¬ Even (i - 1 + 1) := him1.symm ▸ hevi
            rwa [Nat.even_add_one, not_not] at this
          simp only [hevi, ↓reduceIte] at hlf
          simp only [hev1, ↓reduceIte] at hp'
          rcases hcol_in with rfl | rfl
          · exact hnot_k ((π.eq_of_color_eq hcol_at_Pi hp') ▸ List.getElem_mem (by omega))
          · exact (π.mem_freeColors_iff_forall.mp hlf) _ hadj_Pi hcol_at_Pi
    · have hiz : i = 0 := by omega
      subst hiz
      have hP10 : P₁[0]'hi = x₁ := by
        obtain ⟨tail, htail⟩ := head_altPath π x₁ cUsed₁ cFree₁
        simp [P₁, htail]
      rcases hcol_in with rfl | rfl
      · have hlen2 : 2 ≤ P₁.length :=
          two_le_length_altPath_of_mem_usedColors π
            (π.mem_usedColors.mpr ⟨_, hP10 ▸ hadj_Pi, hP10 ▸ hcol_at_Pi⟩)
        have hn := (hstep₁ 0 (by omega)).2
        simp only [Even.zero, ↓reduceIte] at hn
        exact hnot_k ((π.eq_of_color_eq hcol_at_Pi hn) ▸ List.getElem_mem (by omega))
      · exact (π.mem_freeColors_iff_forall.mp hfree₁) _ (hP10 ▸ hadj_Pi) (hP10 ▸ hcol_at_Pi)

/-- If two maximal `(a, b)`-paths start at `x₁` and `x₂` with `x₂` equal to the far endpoint `w₁`
of `P₁` (and `2 ≤ P₁.length`), then `P₂ = P₁.reverse` (in particular, `pathEdges P₂` has the same
edge set as `pathEdges P₁`, and `P₂.length = P₁.length`). -/
theorem altPath_reverse_of_last (π : PartialEdgeColoring G D) {x₁ : V} {cUsed₁ cFree₁ : Fin D}
    (hne₁ : cUsed₁ ≠ cFree₁) (hfree₁ : cFree₁ ∈ π.freeColors x₁) :
    let P₁ := altPath π x₁ cUsed₁ cFree₁
    let w₁ := P₁.getLast (altPath_ne_nil π x₁ cUsed₁ cFree₁)
    let cFree₂ := if Even (P₁.length - 1) then cUsed₁ else cFree₁
    let cUsed₂ := if Even (P₁.length - 1) then cFree₁ else cUsed₁
    altPath π w₁ cUsed₂ cFree₂ = P₁.reverse := by
  intro P₁ w₁ cFree₂ cUsed₂
  have hfree₂ : cFree₂ ∈ π.freeColors w₁ := last_free_altPath π hne₁ hfree₁
  have hne₂ : cUsed₂ ≠ cFree₂ := by
    by_cases h : Even (P₁.length - 1) <;> simp [cUsed₂, cFree₂, h, hne₁, hne₁.symm]
  set P₂ := altPath π w₁ cUsed₂ cFree₂
  have hnd₁ : P₁.Nodup := nodup_altPath π hne₁ hfree₁
  have hnd₂ : P₂.Nodup := nodup_altPath π hne₂ hfree₂
  -- Show by induction on `k` that for `k < P₁.length`, `k < P₂.length ∧ P₂[k] = P₁[P₁.length - 1 -
  -- k]`.
  have hagree : ∀ k (hk : k < P₁.length),
      ∃ hk₂ : k < P₂.length, P₂[k]'hk₂ = P₁[P₁.length - 1 - k]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨List.length_pos_of_ne_nil (altPath_ne_nil π w₁ cUsed₂ cFree₂), ?_⟩
      obtain ⟨tail, htail⟩ := head_altPath π w₁ cUsed₂ cFree₂
      simp [P₂, htail, w₁, List.getLast_eq_getElem]
    | succ m ih =>
      intro hm
      obtain ⟨hm₂, hmeq⟩ := ih (by omega)
      -- Edge `s(P₁[L-1-m], P₁[L-2-m])` has color `if Even m then cUsed₂ else cFree₂`.
      have hidx : P₁.length - 2 - m + 1 < P₁.length := by omega
      have hstep₁ : G.Adj (P₁[P₁.length - 2 - m]'(by omega)) (P₁[P₁.length - 2 - m + 1]'hidx) ∧
          π.color s(P₁[P₁.length - 2 - m]'(by omega), P₁[P₁.length - 2 - m + 1]'hidx) =
            some (if Even (P₁.length - 2 - m) then cUsed₁ else cFree₁) :=
        altPath_step_color π x₁ cUsed₁ cFree₁ (P₁.length - 2 - m) hidx
      have hsub1 : P₁.length - 2 - m + 1 = P₁.length - 1 - m := by omega
      have hadj_m : G.Adj (P₂[m]'hm₂) (P₁[P₁.length - 2 - m]'(by omega)) := by
        rw [hmeq]
        have h := hstep₁.1; simp only [hsub1] at h; exact h.symm
      have hcol_m : π.color s(P₂[m]'hm₂, P₁[P₁.length - 2 - m]'(by omega)) =
          some (if Even m then cUsed₂ else cFree₂) := by
        rw [hmeq, Sym2.eq_swap]
        have hc := hstep₁.2
        have hpar : (if Even (P₁.length - 2 - m) then cUsed₁ else cFree₁) =
            (if Even m then cUsed₂ else cFree₂) := by
          have hsum : (P₁.length - 2 - m) + m + 1 = P₁.length - 1 := by omega
          by_cases hL : Even (P₁.length - 1) <;> by_cases hM : Even m
          · have hodd : ¬ Even (P₁.length - 2 - m) := by
              intro hev
              have : Even ((P₁.length - 2 - m) + m) := hev.add hM
              have : ¬ Even ((P₁.length - 2 - m) + m + 1) := by
                rwa [Nat.even_add_one, not_not]
              exact this (hsum.symm ▸ hL)
            simp [cUsed₂, cFree₂, hL, hM, hodd]
          · have hev : Even (P₁.length - 2 - m) := by
              by_contra hodd
              have h1 : Even ((P₁.length - 2 - m) + m) := by
                rw [Nat.even_add]; exact iff_of_false hodd hM
              have : ¬ Even ((P₁.length - 2 - m) + m + 1) := by
                rwa [Nat.even_add_one, not_not]
              exact this (hsum.symm ▸ hL)
            simp [cUsed₂, cFree₂, hL, hM, hev]
          · have hev : Even (P₁.length - 2 - m) := by
              by_contra hodd
              have h1 : ¬ Even ((P₁.length - 2 - m) + m) := by
                rw [Nat.even_add]; exact fun h ↦ hodd (h.mpr hM)
              have : Even ((P₁.length - 2 - m) + m + 1) := by rwa [Nat.even_add_one]
              exact hL (hsum ▸ this)
            simp [cUsed₂, cFree₂, hL, hM, hev]
          · have hodd : ¬ Even (P₁.length - 2 - m) := by
              intro hev
              have h1 : ¬ Even ((P₁.length - 2 - m) + m) := by
                rw [Nat.even_add]; exact fun h ↦ hM (h.mp hev)
              have : Even ((P₁.length - 2 - m) + m + 1) := by rwa [Nat.even_add_one]
              exact hL (hsum ▸ this)
            simp [cUsed₂, cFree₂, hL, hM, hodd]
        rw [← hpar]
        simp only [hsub1] at hc; exact hc
      -- Therefore `P₂` cannot terminate at index `m`!
      have hm1 : m + 1 < P₂.length := by
        by_contra hge
        have hml : m = P₂.length - 1 := by omega
        have hlf : (if Even (P₂.length - 1) then cUsed₂ else cFree₂) ∈
            π.freeColors (P₂.getLast (altPath_ne_nil π w₁ cUsed₂ cFree₂)) :=
          last_free_altPath π hne₂ hfree₂
        rw [List.getLast_eq_getElem] at hlf
        have hlf' : (if Even m then cUsed₂ else cFree₂) ∈ π.freeColors (P₂[m]'hm₂) := by
          simp only [← hml] at hlf; exact hlf
        exact (π.mem_freeColors_iff_forall.mp hlf') _ hadj_m hcol_m
      have hstep₂ : G.Adj (P₂[m]'hm₂) (P₂[m + 1]'hm1) ∧
          π.color s(P₂[m]'hm₂, P₂[m + 1]'hm1) = some (if Even m then cUsed₂ else cFree₂) :=
        altPath_step_color π w₁ cUsed₂ cFree₂ m hm1
      have hnext_eq : P₂[m + 1]'hm1 = P₁[P₁.length - 2 - m]'(by omega) :=
        π.eq_of_color_eq hstep₂.2 hcol_m
      have hsub2 : P₁.length - 2 - m = P₁.length - 1 - (m + 1) := by omega
      exact ⟨hm1, by simpa only [hsub2] using hnext_eq⟩
  -- Also `P₂.length = P₁.length`, because at index `L - 1`, `P₂[L - 1] = P₁[0] = x₁`, where
  -- `cFree₁` is free!
  have hlen_eq : P₂.length = P₁.length := by
    have hpos : 0 < P₁.length := List.length_pos_of_ne_nil (altPath_ne_nil π x₁ cUsed₁ cFree₁)
    obtain ⟨hL₂, hLeq⟩ := hagree (P₁.length - 1) (by omega)
    have hP2_last : P₂[P₁.length - 1]'hL₂ = x₁ := by
      rw [hLeq]
      obtain ⟨tail, htail⟩ := head_altPath π x₁ cUsed₁ cFree₁
      simp [P₁, htail]
    by_contra hne_len
    have hgt : P₁.length - 1 + 1 < P₂.length := by omega
    have hstep_end : G.Adj (P₂[P₁.length - 1]'hL₂) (P₂[P₁.length - 1 + 1]'hgt) ∧
        π.color s(P₂[P₁.length - 1]'hL₂, P₂[P₁.length - 1 + 1]'hgt) =
          some (if Even (P₁.length - 1) then cUsed₂ else cFree₂) :=
      altPath_step_color π w₁ cUsed₂ cFree₂ (P₁.length - 1) hgt
    have hpar_end : (if Even (P₁.length - 1) then cUsed₂ else cFree₂) = cFree₁ := by
      by_cases h : Even (P₁.length - 1) <;> simp [cUsed₂, cFree₂, h]
    rw [hP2_last, hpar_end] at hstep_end
    exact (π.mem_freeColors_iff_forall.mp hfree₁) _ hstep_end.1 hstep_end.2
  refine List.ext_getElem (by rw [List.length_reverse, hlen_eq]) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_reverse]
  obtain ⟨hi', heq⟩ := hagree i (by rw [← hlen_eq]; exact hi₁)
  exact heq

end AlternatingPaths

end Papers.arxiv_2401_13839
