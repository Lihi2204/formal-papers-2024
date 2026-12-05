module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Marin, "Counting Polyominoes in a Rectangle b x h", arXiv:2406.16413 (v1),
https://arxiv.org/abs/2406.16413v1, EPTCS 403 (2024), pp. 145-149, DOI: 10.4204/EPTCS.403.30.
Original paper copyright (c) 2024 Louis Marin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2406_16413.Transition

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

/-!
# Bijection Between Accepted Stacks of $\mathcal{A}_b$ and Inscribed Polyominoes (Theorem 1)

This module proves Marin's main theorem (Section 2, Theorem 1): for every width $b \in \mathbb{N}$
and every height $h \in \mathbb{N}$, the set of stacks of size $h$ of words in $\Sigma_b$
recognized by the automaton $\mathcal{A}_b$ is in exact bijection with the set of polyominoes
inscribed in a rectangle of size $b \times h$.

## Proof strategy

For any prefix stack $S$ of length $m$ of words in $\Sigma_b$, let $P(S) \subseteq \{0, \dots,
b - 1\} \times \{0, \dots, m - 1\}$ be the cell set `polyominoOfStack S`. We establish the exact
loop invariant on prefixes $S$ by induction on $m$ (appending one bottom row $u \in \Sigma_b$ at
a time):

`(polyominoDFA b).eval S = some q` if and only if every connected component of the induced grid
graph `polyominoGraph (polyominoOfStack S)` intersects the bottom row $y = 0$, and in that case:
1. $q.\mathrm{word}_i \neq 0$ iff $(i, 0) \in P(S)$;
2. for any two selected bottom-row cells $(i, 0), (j, 0) \in P(S)$, $q.\mathrm{word}_i =
   q.\mathrm{word}_j$ iff $(i, 0)$ and $(j, 0)$ lie in the same connected component of
   `polyominoGraph (polyominoOfStack S)`;
3. $q.\mathrm{touchedLeft} = \mathbf{T}$ iff $P(S)$ touches column $x = 0$, and
   $q.\mathrm{touchedRight} = \mathbf{T}$ iff $P(S)$ touches column $x = b - 1$.

When $m = h$, the accepting condition $q \in F_b$ (all nonzero labels of $q.\mathrm{word}$ are
equal to $1$, together with $q.\mathrm{touchedLeft} = q.\mathrm{touchedRight} = \mathbf{T}$) is
therefore equivalent to $P(S)$ being nonempty, connected (`IsPolyomino`), touching all four sides
of the $b \times h$ rectangle (`IsInscribedPolyomino b h (polyominoOfStack S)`), yielding the
explicit equivalence `acceptedStackEquivInscribedPolyomino`.

## Main declarations

- `PrefixInvariant`: the inductive invariant relating `polyominoDFA b` states
  to connected components and boundary-touching of `polyominoOfStack`.
- `eval_polyominoDFA_eq_some_implies_prefixInvariant`,
  `exists_eval_polyominoDFA_of_isPolyomino`: exact inductive characterization
  relating `(polyominoDFA b).eval S = some q` and `PrefixInvariant S q`.
- `mem_accepts_polyominoDFA_iff_isInscribedPolyomino`,
  `isInscribedPolyomino_figure1Stack`: a stack $S$ of length $h$ is recognized
  by $\mathcal{A}_b$ iff `polyominoOfStack S` is an inscribed polyomino in $b \times h$, together
  with the $5 \times 9$ benchmark instance.
- `acceptedStackEquivInscribedPolyomino`: explicit bijection
  `AcceptedStack b h ≃ InscribedPolyomino b h` for all $b, h \in \mathbb{N}$ (Theorem 1).
- `card_inscribedPolyomino_eq_card_acceptedStack`: cardinality corollary.

## Source correspondence

- `main.tex` (arXiv:2406.16413v1), Section 2, Theorem 1
  (lines 260–262): bijection between stacks of size $h$ recognized by $\mathcal{A}_b$ and
  polyominoes inscribed in a rectangle of size $b \times h$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16413

open Combinatorics.Grid

/-! ### Prefix Stack Cells Under Appending a Bottom Row -/

section AppendGeometry

/-- Appending a new bottom row $u \in \Sigma_b$ to a stack $S$ shifts every existing cell of
`polyominoOfStack S` up by $1$ in the $y$-coordinate and inserts the new cells $(c, 0)$ with
$u_c = \mathbf{T}$. -/
lemma mem_polyominoOfStack_append_singleton {b : ℕ} (S : List (PolyominoRow b))
    (u : PolyominoRow b) (z : ℤ × ℤ) :
    z ∈ polyominoOfStack (S ++ [u]) ↔
      (z.2 = 0 ∧ ∃ c : Fin b, u.1 c = true ∧ z.1 = (c.1 : ℤ)) ∨
      (0 < z.2 ∧ (z.1, z.2 - 1) ∈ polyominoOfStack S) := by
  rw [mem_polyominoOfStack, mem_polyominoOfStack]
  have hlen : (S ++ [u]).length = S.length + 1 := by simp
  constructor
  · rintro ⟨c, k, hrow, rfl⟩
    have hk_ub : k.1 < S.length + 1 := hlen ▸ k.2
    by_cases hlast : k.1 = S.length
    · left
      have hget : ((S ++ [u])[k.1]'k.2) = u := by
        rw [List.getElem_append_right (by omega)]
        simp [hlast]
      have hu : u.1 c = true := by
        change ((S ++ [u])[k.1]'k.2).1 c = true at hrow
        rwa [hget] at hrow
      refine ⟨by omega, c, hu, rfl⟩
    · right
      have hklt : k.1 < S.length := by omega
      have hget : ((S ++ [u])[k.1]'k.2) = S[k.1]'hklt :=
        List.getElem_append_left hklt
      have hS : (S[k.1]'hklt).1 c = true := by
        change ((S ++ [u])[k.1]'k.2).1 c = true at hrow
        rwa [hget] at hrow
      refine ⟨by omega, c, ⟨k.1, hklt⟩, hS, Prod.ext rfl (by dsimp; omega)⟩
  · rintro (⟨hz2, c, hu, hz1⟩ | ⟨hz2pos, c, k, hS, heq⟩)
    · have hSl : S.length < (S ++ [u]).length := by omega
      refine ⟨c, ⟨S.length, hSl⟩, ?_, Prod.ext hz1 (by dsimp; omega)⟩
      change ((S ++ [u])[S.length]'hSl).1 c = true
      rw [List.getElem_append_right le_rfl]
      simpa using hu
    · have hkl : k.1 < (S ++ [u]).length := by have := k.2; omega
      refine ⟨c, ⟨k.1, hkl⟩, ?_, ?_⟩
      · change ((S ++ [u])[k.1]'hkl).1 c = true
        rw [List.getElem_append_left k.2]
        exact hS
      · have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        exact Prod.ext h1 (by dsimp; have := k.2; omega)

/-- Every cell of `polyominoOfStack S` shifted up by $1$ lies in `polyominoOfStack (S ++ [u])`. -/
lemma shiftUp_mem_append_singleton {b : ℕ} {S : List (PolyominoRow b)} (u : PolyominoRow b)
    {z : ℤ × ℤ} (hz : z ∈ polyominoOfStack S) :
    (z.1, z.2 + 1) ∈ polyominoOfStack (S ++ [u]) := by
  have hzrect := mem_rectCells.mp (cellsOfRows_subset_rectCells (S.map Subtype.val) hz)
  rw [mem_polyominoOfStack_append_singleton]
  right
  exact ⟨by omega, by simpa using hz⟩

/-- Every selected column $c$ of $u$ gives a bottom-row cell $(c, 0)$ in
`polyominoOfStack (S ++ [u])`. -/
lemma bottomCell_mem_append_singleton {b : ℕ} (S : List (PolyominoRow b)) {u : PolyominoRow b}
    {c : Fin b} (hc : u.1 c = true) :
    ((c.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S ++ [u]) := by
  rw [mem_polyominoOfStack_append_singleton]
  exact Or.inl ⟨rfl, c, hc, rfl⟩

/-- Lifting a `polyominoGraph` reachability in `polyominoOfStack S` upward by $1$ into
`polyominoOfStack (S ++ [u])`. -/
lemma reachable_shiftUp_append_singleton {b : ℕ} {S : List (PolyominoRow b)} (u : PolyominoRow b)
    {a c : polyominoOfStack S}
    (h : (polyominoGraph (polyominoOfStack S)).Reachable a c) :
    (polyominoGraph (polyominoOfStack (S ++ [u]))).Reachable
      ⟨(a.1.1, a.1.2 + 1), shiftUp_mem_append_singleton u a.2⟩
      ⟨(c.1.1, c.1.2 + 1), shiftUp_mem_append_singleton u c.2⟩ := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hadj rest ih =>
    have hadj' : (polyominoGraph (polyominoOfStack (S ++ [u]))).Adj
        ⟨(x.1.1, x.1.2 + 1), shiftUp_mem_append_singleton u x.2⟩
        ⟨(y.1.1, y.1.2 + 1), shiftUp_mem_append_singleton u y.2⟩ := by
      rw [polyominoGraph_adj, gridGraphZ2_adj] at hadj ⊢
      dsimp only
      omega
    exact (SimpleGraph.Adj.reachable hadj').trans ih

private lemma reachable_congr_stack {b : ℕ} {S₁ S₂ : List (PolyominoRow b)} (hS : S₁ = S₂)
    {x y : ℤ × ℤ} (hx₁ : x ∈ polyominoOfStack S₁) (hy₁ : y ∈ polyominoOfStack S₁) :
    (polyominoGraph (polyominoOfStack S₁)).Reachable ⟨x, hx₁⟩ ⟨y, hy₁⟩ →
      (polyominoGraph (polyominoOfStack S₂)).Reachable ⟨x, hS ▸ hx₁⟩ ⟨y, hS ▸ hy₁⟩ := by
  subst hS
  exact id

end AppendGeometry

/-! ### The Inductive Loop Invariant on Prefixes -/

section LoopInvariant

/-- The inductive loop invariant relating a prefix stack $S \in \Sigma_b^*$ to an automaton state
$q \in Q_b$:
1. Every cell in $P(S) = \mathrm{polyominoOfStack}\,S$ can reach some bottom-row cell $(i, 0)$ in
   `polyominoGraph (polyominoOfStack S)` (no connected component has been lost above the bottom
   row).
2. A column $i \in \mathrm{Fin}\,b$ has $q.\mathrm{word}_i \neq 0$ iff $(i, 0) \in P(S)$.
3. For any two bottom-row cells $(i, 0), (j, 0) \in P(S)$, $q.\mathrm{word}_i = q.\mathrm{word}_j$
   iff $(i, 0)$ and $(j, 0)$ are in the same connected component of `polyominoGraph P(S)`.
4. $q.\mathrm{touchedLeft} = \mathbf{T}$ iff some cell of $P(S)$ has $x = 0$, and
   $q.\mathrm{touchedRight} = \mathbf{T}$ iff some cell of $P(S)$ has $x = b - 1$. -/
def PrefixInvariant {b : ℕ} (S : List (PolyominoRow b)) (q : AutomatonState b) : Prop :=
  (∀ z : polyominoOfStack S,
    ∃ (i : Fin b) (hi : ((i.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S),
      (polyominoGraph (polyominoOfStack S)).Reachable z ⟨((i.1 : ℤ), (0 : ℤ)), hi⟩) ∧
  (∀ i : Fin b, (q.word i).1 ≠ 0 ↔ ((i.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S) ∧
  (∀ (i j : Fin b) (hi : ((i.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S)
      (hj : ((j.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S),
    q.word i = q.word j ↔
      (polyominoGraph (polyominoOfStack S)).Reachable
        ⟨((i.1 : ℤ), (0 : ℤ)), hi⟩ ⟨((j.1 : ℤ), (0 : ℤ)), hj⟩) ∧
  (q.touchedLeft = true ↔ ∃ p ∈ polyominoOfStack S, p.1 = 0) ∧
  (q.touchedRight = true ↔ ∃ p ∈ polyominoOfStack S, p.1 = (b : ℤ) - 1)

/-- The empty stack satisfies `PrefixInvariant [] (AutomatonState.initial b)`. -/
lemma prefixInvariant_nil (b : ℕ) :
    PrefixInvariant ([] : List (PolyominoRow b)) (AutomatonState.initial b) := by
  have hemp : polyominoOfStack ([] : List (PolyominoRow b)) = ∅ := by
    ext z; simp [mem_polyominoOfStack]
  refine ⟨fun z ↦ ?_, fun i ↦ ?_, fun i _ hi _ ↦ ?_, ?_, ?_⟩
  · exact False.elim (Finset.notMem_empty z.1 (hemp ▸ z.2))
  · simp [hemp]
  · exact False.elim (Finset.notMem_empty _ (hemp ▸ hi))
  · simp [hemp]
  · simp [hemp]

/-- Under `PrefixInvariant S q`, `CanTransition q.word u.1` holds if and only if every cell of
`polyominoOfStack (S ++ [u])` can reach some bottom-row cell $(i, 0) \in
\mathrm{polyominoOfStack}\,(S ++ [u])$. -/
lemma canTransition_iff_all_reach_bottom {b : ℕ} {S : List (PolyominoRow b)}
    {q : AutomatonState b} (hinv : PrefixInvariant S q) (u : PolyominoRow b) :
    CanTransition q.word u.1 ↔
      ∀ z : polyominoOfStack (S ++ [u]),
        ∃ (i : Fin b) (hi : ((i.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S ++ [u])),
          (polyominoGraph (polyominoOfStack (S ++ [u]))).Reachable z
            ⟨((i.1 : ℤ), (0 : ℤ)), hi⟩ := by
  obtain ⟨hreachS, hsupp, hcomp, _, _⟩ := hinv
  constructor
  · intro hcan z
    rcases (mem_polyominoOfStack_append_singleton S u z.1).mp z.2 with
      ⟨hz2, c, huc, hz1⟩ | ⟨hz2pos, hzS⟩
    · have hzeq : z = ⟨((c.1 : ℤ), (0 : ℤ)), bottomCell_mem_append_singleton S huc⟩ :=
        Subtype.ext (Prod.ext hz1 hz2)
      exact ⟨c, bottomCell_mem_append_singleton S huc, hzeq ▸ SimpleGraph.Reachable.refl _⟩
    · obtain ⟨i, hiS, hri⟩ := hreachS ⟨(z.1.1, z.1.2 - 1), hzS⟩
      have hwi : (q.word i).1 ≠ 0 := (hsupp i).mpr hiS
      obtain ⟨j, hwj, huj⟩ := (canTransition_iff_forall_col.mp hcan) i hwi
      have hjS : ((j.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S :=
        (hsupp j).mp (by rw [hwj]; exact hwi)
      have hrij : (polyominoGraph (polyominoOfStack S)).Reachable
          ⟨((i.1 : ℤ), (0 : ℤ)), hiS⟩ ⟨((j.1 : ℤ), (0 : ℤ)), hjS⟩ :=
        (hcomp i j hiS hjS).mp hwj.symm
      have hz_to_j1 : (polyominoGraph (polyominoOfStack (S ++ [u]))).Reachable
          ⟨(z.1.1, z.1.2 - 1 + 1), shiftUp_mem_append_singleton u hzS⟩
          ⟨((j.1 : ℤ), (0 : ℤ) + 1), shiftUp_mem_append_singleton u hjS⟩ :=
        reachable_shiftUp_append_singleton u (hri.trans hrij)
      have hz_eq : (⟨(z.1.1, z.1.2 - 1 + 1), shiftUp_mem_append_singleton u hzS⟩ :
          polyominoOfStack (S ++ [u])) = z :=
        Subtype.ext (Prod.ext rfl (Int.sub_add_cancel z.1.2 1))
      have hadj_down : (polyominoGraph (polyominoOfStack (S ++ [u]))).Adj
          ⟨((j.1 : ℤ), (0 : ℤ) + 1), shiftUp_mem_append_singleton u hjS⟩
          ⟨((j.1 : ℤ), (0 : ℤ)), bottomCell_mem_append_singleton S huj⟩ := by
        rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp only; omega
      exact ⟨j, bottomCell_mem_append_singleton S huj,
        (hz_eq ▸ hz_to_j1).trans (SimpleGraph.Adj.reachable hadj_down)⟩
  · intro hall
    rw [canTransition_iff_forall_col]
    intro i hwi
    have hiS : ((i.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S := (hsupp i).mp hwi
    let ztop : polyominoOfStack (S ++ [u]) :=
      ⟨((i.1 : ℤ), (0 : ℤ) + 1), shiftUp_mem_append_singleton u hiS⟩
    obtain ⟨j₀, hj₀, hrz⟩ := hall ztop
    obtain ⟨w⟩ := hrz
    have hfirst_zero : ∀ {a c : polyominoOfStack (S ++ [u])}
        (wk : (polyominoGraph (polyominoOfStack (S ++ [u]))).Walk a c)
        (ha : 0 < a.1.2) (_ : c.1.2 = 0),
        ∃ (j : Fin b) (hjS : ((j.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S),
          u.1 j = true ∧
          (polyominoGraph (polyominoOfStack S)).Reachable
            ⟨(a.1.1, a.1.2 - 1), by
              rcases (mem_polyominoOfStack_append_singleton S u a.1).mp a.2 with ⟨h0, _⟩ | ⟨_, h⟩
              · omega
              · exact h⟩
            ⟨((j.1 : ℤ), (0 : ℤ)), hjS⟩ := by
      intro a c wk
      induction wk with
      | nil => intro ha hc; omega
      | @cons x y z hadj rest ih =>
        intro hx hz
        have hxS : (x.1.1, x.1.2 - 1) ∈ polyominoOfStack S := by
          rcases (mem_polyominoOfStack_append_singleton S u x.1).mp x.2 with ⟨h0, _⟩ | ⟨_, h⟩
          · omega
          · exact h
        by_cases hy0 : y.1.2 = 0
        · have hxy_coord : x.1.1 = y.1.1 ∧ x.1.2 = 1 := by
            rw [polyominoGraph_adj, gridGraphZ2_adj_iff] at hadj
            omega
          rcases (mem_polyominoOfStack_append_singleton S u y.1).mp y.2 with
            ⟨_, c', huc', hy1⟩ | ⟨hypos, _⟩
          · have hxe : (x.1.1, x.1.2 - 1) = ((c'.1 : ℤ), (0 : ℤ)) :=
              Prod.ext (by omega) (by omega)
            have hc'S : ((c'.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S := hxe ▸ hxS
            refine ⟨c', hc'S, huc', ?_⟩
            have hsubeq : (⟨(x.1.1, x.1.2 - 1), hxS⟩ : polyominoOfStack S) =
                ⟨((c'.1 : ℤ), (0 : ℤ)), hc'S⟩ := Subtype.ext hxe
            exact hsubeq ▸ SimpleGraph.Reachable.refl _
          · omega
        · have hypos : 0 < y.1.2 := by
            have hyrect := mem_rectCells.mp
              (cellsOfRows_subset_rectCells ((S ++ [u]).map Subtype.val) y.2)
            omega
          have hyS : (y.1.1, y.1.2 - 1) ∈ polyominoOfStack S := by
            rcases (mem_polyominoOfStack_append_singleton S u y.1).mp y.2 with ⟨h0, _⟩ | ⟨_, h⟩
            · omega
            · exact h
          obtain ⟨j, hjS, huj, hry⟩ := ih hypos hz
          have hadjS : (polyominoGraph (polyominoOfStack S)).Adj
              ⟨(x.1.1, x.1.2 - 1), hxS⟩ ⟨(y.1.1, y.1.2 - 1), hyS⟩ := by
            rw [polyominoGraph_adj, gridGraphZ2_adj] at hadj ⊢
            dsimp only; omega
          exact ⟨j, hjS, huj, (SimpleGraph.Adj.reachable hadjS).trans hry⟩
    obtain ⟨j, hjS, huj, hreach_ij⟩ := hfirst_zero w (by dsimp [ztop]; omega) rfl
    exact ⟨j, ((hcomp i j hiS hjS).mpr hreach_ij).symm, huj⟩

/-- Key equivalence for the inductive step: under `PrefixInvariant S q`, two bottom-row cells
$(i, 0), (j, 0) \in \mathrm{polyominoOfStack}\,(S ++ [u])$ are connected in
`polyominoGraph (polyominoOfStack (S ++ [u]))` if and only if `NextRowRel q.word u.1 i j`. -/
lemma nextRowRel_iff_reachable_append_singleton {b : ℕ} {S : List (PolyominoRow b)}
    {q : AutomatonState b} (hinv : PrefixInvariant S q) (u : PolyominoRow b)
    {i j : Fin b}
    (hi : ((i.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S ++ [u]))
    (hj : ((j.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S ++ [u])) :
    NextRowRel q.word u.1 i j ↔
      (polyominoGraph (polyominoOfStack (S ++ [u]))).Reachable
        ⟨((i.1 : ℤ), (0 : ℤ)), hi⟩ ⟨((j.1 : ℤ), (0 : ℤ)), hj⟩ := by
  obtain ⟨_, hsupp, hcomp, _, _⟩ := hinv
  have hui : u.1 i = true := by
    rcases (mem_polyominoOfStack_append_singleton S u ((i.1 : ℤ), (0 : ℤ))).mp hi with
      ⟨_, c, huc, hci⟩ | ⟨hpos, _⟩
    · have : c = i := Fin.ext (by omega); exact this ▸ huc
    · omega
  have huj : u.1 j = true := by
    rcases (mem_polyominoOfStack_append_singleton S u ((j.1 : ℤ), (0 : ℤ))).mp hj with
      ⟨_, c, huc, hcj⟩ | ⟨hpos, _⟩
    · have : c = j := Fin.ext (by omega); exact this ▸ huc
    · omega
  constructor
  · intro hrel
    have hstep_reach : ∀ {x y : Fin b}, NextRowStep q.word u.1 x y →
        ∀ (hx : ((x.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S ++ [u]))
          (hy : ((y.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S ++ [u])),
          (polyominoGraph (polyominoOfStack (S ++ [u]))).Reachable
            ⟨((x.1 : ℤ), (0 : ℤ)), hx⟩ ⟨((y.1 : ℤ), (0 : ℤ)), hy⟩ := by
      rintro x y ⟨hux, huy, h1 | h2 | h3⟩ hx hy
      · exact SimpleGraph.Adj.reachable (by rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega)
      · exact SimpleGraph.Adj.reachable (by rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega)
      · rcases (verticalWord_eq_iff hux huy).mp h3 with rfl | ⟨hwx, hweq⟩
        · exact SimpleGraph.Reachable.refl _
        · have hxS : ((x.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S := (hsupp x).mp hwx
          have hyS : ((y.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S := (hsupp y).mp (hweq ▸ hwx)
          have hxyS := (hcomp x y hxS hyS).mp hweq
          have hup : (polyominoGraph (polyominoOfStack (S ++ [u]))).Adj
              ⟨((x.1 : ℤ), (0 : ℤ)), hx⟩
              ⟨((x.1 : ℤ), (0 : ℤ) + 1), shiftUp_mem_append_singleton u hxS⟩ := by
            rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega
          have hdown : (polyominoGraph (polyominoOfStack (S ++ [u]))).Adj
              ⟨((y.1 : ℤ), (0 : ℤ) + 1), shiftUp_mem_append_singleton u hyS⟩
              ⟨((y.1 : ℤ), (0 : ℤ)), hy⟩ := by
            rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega
          exact (SimpleGraph.Adj.reachable hup).trans
            ((reachable_shiftUp_append_singleton u hxyS).trans (SimpleGraph.Adj.reachable hdown))
    clear hui huj
    induction hrel with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x y hix hxy ih =>
      have hx : ((x.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S ++ [u]) :=
        bottomCell_mem_append_singleton S hxy.1
      exact (ih hx).trans (hstep_reach hxy hx hj)
  · rintro ⟨w⟩
    suffices hwalk : ∀ (n : ℕ) {u_v w_v : polyominoOfStack (S ++ [u])}
        (wk : (polyominoGraph (polyominoOfStack (S ++ [u]))).Walk u_v w_v),
        wk.length ≤ n →
        ∀ {a c : Fin b},
          u_v.1 = ((a.1 : ℤ), (0 : ℤ)) →
          w_v.1 = ((c.1 : ℤ), (0 : ℤ)) →
          NextRowRel q.word u.1 a c by
      exact hwalk w.length w le_rfl rfl rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u_v w_v wk hlen a c hu_v hw_v
      have ha : ((a.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S ++ [u]) := hu_v ▸ u_v.2
      have hua : u.1 a = true := by
        rcases (mem_polyominoOfStack_append_singleton S u ((a.1 : ℤ), (0 : ℤ))).mp ha with
          ⟨_, c', huc', hca⟩ | ⟨hpos, _⟩
        · have : c' = a := Fin.ext (by omega); exact this ▸ huc'
        · omega
      cases wk with
      | nil =>
        have hac : a = c := Fin.ext (by
          have h1 := congrArg Prod.fst (hu_v.symm.trans hw_v)
          dsimp at h1; omega)
        subst hac
        exact NextRowRel.refl q.word u.1 a
      | @cons _ y _ hadj rest =>
        have hx1 : u_v.1.1 = (a.1 : ℤ) := congrArg Prod.fst hu_v
        have hx2 : u_v.1.2 = 0 := congrArg Prod.snd hu_v
        by_cases hy0 : y.1.2 = 0
        · rcases (mem_polyominoOfStack_append_singleton S u y.1).mp y.2 with
            ⟨_, d, hud, hyd⟩ | ⟨hpos, _⟩
          · have had : a.1 + 1 = d.1 ∨ d.1 + 1 = a.1 := by
              rw [polyominoGraph_adj, gridGraphZ2_adj_iff] at hadj
              omega
            have hstep : NextRowStep q.word u.1 a d :=
              ⟨hua, hud, had.elim Or.inl (fun h ↦ Or.inr (Or.inl h))⟩
            have hy_d : y.1 = ((d.1 : ℤ), (0 : ℤ)) := Prod.ext hyd hy0
            have hrest : NextRowRel q.word u.1 d c :=
              ih rest.length (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
                rest le_rfl hy_d hw_v
            exact Relation.ReflTransGen.head hstep hrest
          · omega
        · have hy_coord : y.1.1 = (a.1 : ℤ) ∧ y.1.2 = 1 := by
            rw [polyominoGraph_adj, gridGraphZ2_adj_iff] at hadj
            have hyrect := mem_rectCells.mp
              (cellsOfRows_subset_rectCells ((S ++ [u]).map Subtype.val) y.2)
            omega
          have hsplit_excursion : ∀ {v w_end : polyominoOfStack (S ++ [u])}
              (p : (polyominoGraph (polyominoOfStack (S ++ [u]))).Walk v w_end)
              (hv : 0 < v.1.2) (hw_end : w_end.1.2 = 0),
              ∃ (d : Fin b) (hdS : ((d.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S)
                (hd : ((d.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S ++ [u]))
                (p_tail : (polyominoGraph (polyominoOfStack (S ++ [u]))).Walk
                  ⟨((d.1 : ℤ), (0 : ℤ)), hd⟩ w_end),
                u.1 d = true ∧
                p_tail.length < p.length ∧
                (polyominoGraph (polyominoOfStack S)).Reachable
                  ⟨(v.1.1, v.1.2 - 1), by
                    rcases (mem_polyominoOfStack_append_singleton S u v.1).mp v.2 with
                      ⟨h0, _⟩ | ⟨_, h⟩
                    · omega
                    · exact h⟩
                  ⟨((d.1 : ℤ), (0 : ℤ)), hdS⟩ := by
            intro v w_end p
            induction p with
            | nil => intro hv hw_end; omega
            | @cons v₁ v₂ v₃ h12 prest ihp =>
              intro hv₁ hw₃
              have hv₁S : (v₁.1.1, v₁.1.2 - 1) ∈ polyominoOfStack S := by
                rcases (mem_polyominoOfStack_append_singleton S u v₁.1).mp v₁.2 with
                  ⟨h0, _⟩ | ⟨_, h⟩
                · omega
                · exact h
              by_cases hv₂0 : v₂.1.2 = 0
              · have hv₁₂ : v₁.1.1 = v₂.1.1 ∧ v₁.1.2 = 1 := by
                  rw [polyominoGraph_adj, gridGraphZ2_adj_iff] at h12
                  omega
                rcases (mem_polyominoOfStack_append_singleton S u v₂.1).mp v₂.2 with
                  ⟨_, d, hud, hv₂1⟩ | ⟨hpos, _⟩
                · have hve : (v₁.1.1, v₁.1.2 - 1) = ((d.1 : ℤ), (0 : ℤ)) :=
                    Prod.ext (by omega) (by omega)
                  have hdS : ((d.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S := hve ▸ hv₁S
                  have hd : ((d.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S ++ [u]) :=
                    bottomCell_mem_append_singleton S hud
                  have hv₂_eq : v₂ = ⟨((d.1 : ℤ), (0 : ℤ)), hd⟩ :=
                    Subtype.ext (Prod.ext hv₂1 hv₂0)
                  refine ⟨d, hdS, hd, prest.copy hv₂_eq rfl, hud, by simp, ?_⟩
                  have hsub : (⟨(v₁.1.1, v₁.1.2 - 1), hv₁S⟩ : polyominoOfStack S) =
                      ⟨((d.1 : ℤ), (0 : ℤ)), hdS⟩ := Subtype.ext hve
                  exact hsub ▸ SimpleGraph.Reachable.refl _
                · omega
              · have hv₂pos : 0 < v₂.1.2 := by
                  have hrect := mem_rectCells.mp
                    (cellsOfRows_subset_rectCells ((S ++ [u]).map Subtype.val) v₂.2)
                  omega
                have hv₂S : (v₂.1.1, v₂.1.2 - 1) ∈ polyominoOfStack S := by
                  rcases (mem_polyominoOfStack_append_singleton S u v₂.1).mp v₂.2 with
                    ⟨h0, _⟩ | ⟨_, h⟩
                  · omega
                  · exact h
                obtain ⟨d, hdS, hd, p_tail, hud, hplen, hrv₂⟩ := ihp hv₂pos hw₃
                have hadjS : (polyominoGraph (polyominoOfStack S)).Adj
                    ⟨(v₁.1.1, v₁.1.2 - 1), hv₁S⟩ ⟨(v₂.1.1, v₂.1.2 - 1), hv₂S⟩ := by
                  rw [polyominoGraph_adj, gridGraphZ2_adj] at h12 ⊢
                  dsimp only; omega
                exact ⟨d, hdS, hd, p_tail, hud, by simp; omega,
                  (SimpleGraph.Adj.reachable hadjS).trans hrv₂⟩
          obtain ⟨d, hdS, hd, p_tail, hud, hptail_len, hrad⟩ :=
            hsplit_excursion rest (by omega) (congrArg Prod.snd hw_v)
          have hyS : (y.1.1, y.1.2 - 1) ∈ polyominoOfStack S := by
            rcases (mem_polyominoOfStack_append_singleton S u y.1).mp y.2 with ⟨h0, _⟩ | ⟨_, h⟩
            · omega
            · exact h
          have hye : (y.1.1, y.1.2 - 1) = ((a.1 : ℤ), (0 : ℤ)) :=
            Prod.ext hy_coord.1 (by omega)
          have haS : ((a.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S := hye ▸ hyS
          have hsub_ya : (⟨(y.1.1, y.1.2 - 1), hyS⟩ : polyominoOfStack S) =
              ⟨((a.1 : ℤ), (0 : ℤ)), haS⟩ := Subtype.ext hye
          have hrad' : (polyominoGraph (polyominoOfStack S)).Reachable
              ⟨((a.1 : ℤ), (0 : ℤ)), haS⟩ ⟨((d.1 : ℤ), (0 : ℤ)), hdS⟩ :=
            hsub_ya ▸ hrad
          have hweq : q.word a = q.word d := (hcomp a d haS hdS).mpr hrad'
          have hwa : (q.word a).1 ≠ 0 := (hsupp a).mpr haS
          have hvert : verticalWord q.word u.1 a = verticalWord q.word u.1 d :=
            (verticalWord_eq_iff hua hud).mpr (Or.inr ⟨hwa, hweq⟩)
          have hstep : NextRowStep q.word u.1 a d := ⟨hua, hud, Or.inr (Or.inr hvert)⟩
          have htail : NextRowRel q.word u.1 d c :=
            ih p_tail.length (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
              p_tail le_rfl rfl hw_v
          exact Relation.ReflTransGen.head hstep htail

/-- **Inductive Preservation of `PrefixInvariant`**: if `PrefixInvariant S q` and
`transitionPartial q u = some q'`, then `PrefixInvariant (S ++ [u]) q'`. -/
lemma prefixInvariant_append_singleton {b : ℕ} {S : List (PolyominoRow b)}
    {q q' : AutomatonState b} {u : PolyominoRow b}
    (hinv : PrefixInvariant S q) (hstep : transitionPartial q u = some q') :
    PrefixInvariant (S ++ [u]) q' := by
  have hcan : CanTransition q.word u.1 :=
    transitionPartial_isSome_iff.mp (by rw [hstep]; rfl)
  have hq'_word : q'.word = nextRowWord q.word u.1 := by
    rw [transitionPartial_def, ite_eq_left hcan, Option.some.injEq] at hstep
    rw [← hstep]
  have hq'_left : q'.touchedLeft =
      (if h : 0 < b then q.touchedLeft || u.1 ⟨0, h⟩ else q.touchedLeft) := by
    rw [transitionPartial_def, ite_eq_left hcan, Option.some.injEq] at hstep
    rw [← hstep]
  have hq'_right : q'.touchedRight =
      (if h : 0 < b then q.touchedRight || u.1 ⟨b - 1, Nat.sub_lt h Nat.one_pos⟩
        else q.touchedRight) := by
    rw [transitionPartial_def, ite_eq_left hcan, Option.some.injEq] at hstep
    rw [← hstep]
  have ⟨_, _, _, hleft, hright⟩ := hinv
  refine ⟨(canTransition_iff_all_reach_bottom hinv u).mp hcan, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hq'_word, nextRowWord_val_ne_zero_iff, mem_polyominoOfStack_append_singleton]
    constructor
    · intro hui; exact Or.inl ⟨rfl, i, hui, rfl⟩
    · rintro (⟨_, c, huc, hci⟩ | ⟨hpos, _⟩)
      · have : c = i := Fin.ext (by omega); exact this ▸ huc
      · omega
  · intro i j hi hj
    have hui : u.1 i = true := by
      rcases (mem_polyominoOfStack_append_singleton S u _).mp hi with
        ⟨_, c, huc, hci⟩ | ⟨hpos, _⟩
      · have : c = i := Fin.ext (by omega); exact this ▸ huc
      · omega
    have huj : u.1 j = true := by
      rcases (mem_polyominoOfStack_append_singleton S u _).mp hj with
        ⟨_, c, huc, hcj⟩ | ⟨hpos, _⟩
      · have : c = j := Fin.ext (by omega); exact this ▸ huc
      · omega
    rw [hq'_word, nextRowWord_eq_iff_nextRowRel hui huj]
    exact nextRowRel_iff_reachable_append_singleton hinv u hi hj
  · rw [hq'_left]
    by_cases hb : 0 < b
    · rw [dite_eq_left hb, Bool.or_eq_true, hleft]
      constructor
      · rintro (⟨p, hpS, hp1⟩ | hu0)
        · exact ⟨(p.1, p.2 + 1), shiftUp_mem_append_singleton u hpS, hp1⟩
        · exact ⟨((0 : ℕ), 0), bottomCell_mem_append_singleton S hu0, rfl⟩
      · rintro ⟨p, hp, hp1⟩
        rcases (mem_polyominoOfStack_append_singleton S u p).mp hp with
          ⟨_, c, huc, hpc⟩ | ⟨_, hpS⟩
        · right
          have hc0 : c = ⟨0, hb⟩ := Fin.ext (by dsimp; omega)
          exact hc0 ▸ huc
        · left
          exact ⟨(p.1, p.2 - 1), hpS, hp1⟩
    · have hb0 : b = 0 := by omega
      subst hb0
      exfalso
      obtain ⟨c, _⟩ := rowWeight_pos_iff.mp u.2
      exact Fin.elim0 c
  · rw [hq'_right]
    by_cases hb : 0 < b
    · rw [dite_eq_left hb, Bool.or_eq_true, hright]
      constructor
      · rintro (⟨p, hpS, hp1⟩ | hub)
        · exact ⟨(p.1, p.2 + 1), shiftUp_mem_append_singleton u hpS, hp1⟩
        · exact ⟨(((b - 1 : ℕ) : ℤ), 0), bottomCell_mem_append_singleton S hub, by omega⟩
      · rintro ⟨p, hp, hp1⟩
        rcases (mem_polyominoOfStack_append_singleton S u p).mp hp with
          ⟨_, c, huc, hpc⟩ | ⟨_, hpS⟩
        · right
          have hcb : c = ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
          exact hcb ▸ huc
        · left
          exact ⟨(p.1, p.2 - 1), hpS, hp1⟩
    · have hb0 : b = 0 := by omega
      subst hb0
      exfalso
      obtain ⟨c, _⟩ := rowWeight_pos_iff.mp u.2
      exact Fin.elim0 c

/-- **Exact Characterization of `polyominoDFA b` Evaluation**:
for every stack $S \in \Sigma_b^*$, `(polyominoDFA b).eval S` is `some q` if and only if every
prefix $S.\mathrm{take}\,k$ ($k \le S.\mathrm{length}$) has the property that every connected
component of `polyominoOfStack (S.take k)` reaches its bottom row $y = 0$, and in that case
`PrefixInvariant S q` holds. -/
theorem eval_polyominoDFA_eq_some_implies_prefixInvariant {b : ℕ}
    {S : List (PolyominoRow b)} {q : AutomatonState b}
    (heval : (polyominoDFA b).eval S = some q) : PrefixInvariant S q := by
  induction S using List.reverseRecOn generalizing q with
  | nil =>
    simp only [DFA.eval_nil, polyominoDFA_start, Option.some.injEq] at heval
    subst heval
    exact prefixInvariant_nil b
  | append_singleton S u ih =>
    rw [DFA.eval_append_singleton, polyominoDFA_step] at heval
    cases hprev : (polyominoDFA b).eval S with
    | none =>
      rw [hprev, automatonStep_none] at heval
      cases heval
    | some q0 =>
      rw [hprev, automatonStep_some] at heval
      exact prefixInvariant_append_singleton (ih hprev) heval

/-- Conversely, if $P = \mathrm{polyominoOfStack}\,S$ is connected (`IsPolyomino`), then for every
prefix $S' = S.\mathrm{take}\,k$ of $S$, every cell of `polyominoOfStack S'` reaches the bottom row
of `polyominoOfStack S'`, and therefore `(polyominoDFA b).eval S` never hits `none`. -/
theorem exists_eval_polyominoDFA_of_isPolyomino {b : ℕ} {S : List (PolyominoRow b)}
    (hpoly : IsPolyomino (polyominoOfStack S)) :
    ∃ q : AutomatonState b, (polyominoDFA b).eval S = some q ∧ PrefixInvariant S q := by
  suffices htake : ∀ k ≤ S.length,
      ∃ q : AutomatonState b,
        (polyominoDFA b).eval (S.take k) = some q ∧ PrefixInvariant (S.take k) q by
    simpa [List.take_length] using htake S.length le_rfl
  intro k hk
  induction k with
  | zero =>
    exact ⟨AutomatonState.initial b, rfl, prefixInvariant_nil b⟩
  | succ k ih =>
    obtain ⟨q, hq_eval, hq_inv⟩ := ih (by omega)
    let u : PolyominoRow b := S[k]'(by omega)
    have htake_eq : S.take (k + 1) = S.take k ++ [u] := List.take_succ_eq_append_getElem (by omega)
    rw [htake_eq, DFA.eval_append_singleton, hq_eval, polyominoDFA_step, automatonStep_some]
    have hall : ∀ z : polyominoOfStack (S.take k ++ [u]),
        ∃ (i : Fin b) (hi : ((i.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S.take k ++ [u])),
          (polyominoGraph (polyominoOfStack (S.take k ++ [u]))).Reachable z
            ⟨((i.1 : ℤ), (0 : ℤ)), hi⟩ := by
      intro z
      by_cases hz0 : z.1.2 = 0
      · have hzrect := mem_rectCells.mp
          (cellsOfRows_subset_rectCells ((S.take k ++ [u]).map Subtype.val) z.2)
        let i : Fin b := ⟨z.1.1.toNat, by omega⟩
        have hieq : z.1 = ((i.1 : ℤ), (0 : ℤ)) := Prod.ext (by simp [i]; omega) hz0
        have hi : ((i.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S.take k ++ [u]) := hieq ▸ z.2
        have hzeq : z = ⟨((i.1 : ℤ), (0 : ℤ)), hi⟩ := Subtype.ext hieq
        exact ⟨i, hi, hzeq ▸ SimpleGraph.Reachable.refl _⟩
      · let d : ℕ := S.length - (k + 1)
        have hlift_iff : ∀ (p : ℤ × ℤ),
            p ∈ polyominoOfStack (S.take (k + 1)) ↔
              (p.1, p.2 + (d : ℤ)) ∈ polyominoOfStack S ∧ 0 ≤ p.2 := by
          intro p
          rw [mem_polyominoOfStack, mem_polyominoOfStack]
          have hlen_t : (S.take (k + 1)).length = k + 1 := List.length_take_of_le hk
          constructor
          · rintro ⟨c, j, hj, rfl⟩
            have hjlt : j.1 < k + 1 := by omega
            have hjS : j.1 < S.length := by omega
            have hget : ((S.take (k + 1))[j.1]'j.2) = S[j.1]'hjS := List.getElem_take
            have hrow : (S[j.1]'hjS).1 c = true := by
              change ((S.take (k + 1))[j.1]'j.2).1 c = true at hj
              rwa [hget] at hj
            exact ⟨⟨c, ⟨j.1, hjS⟩, hrow, Prod.ext rfl (by dsimp [d]; omega)⟩, by omega⟩
          · rintro ⟨⟨c, j, hj, heq⟩, hp2⟩
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            dsimp only at h1 h2
            have hjlt : j.1 < k + 1 := by dsimp [d] at h2; have := j.2; omega
            have hjt : j.1 < (S.take (k + 1)).length := by omega
            have hget : ((S.take (k + 1))[j.1]'hjt) = S[j.1]'j.2 := List.getElem_take
            refine ⟨c, ⟨j.1, hjt⟩, ?_, Prod.ext h1 (by dsimp [d] at h2 ⊢; omega)⟩
            change ((S.take (k + 1))[j.1]'hjt).1 c = true
            rw [hget]; exact hj
        have hz_mem_take : z.1 ∈ polyominoOfStack (S.take (k + 1)) := htake_eq.symm ▸ z.2
        have hz_in_S : (z.1.1, z.1.2 + (d : ℤ)) ∈ polyominoOfStack S :=
          ((hlift_iff z.1).mp hz_mem_take).1
        have hSpos : 0 < S.length := by omega
        obtain ⟨ct, hct⟩ := rowWeight_pos_iff.mp (S[S.length - 1]'(by omega)).2
        have ht_in_S : ((ct.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S :=
          mem_polyominoOfStack.mpr
            ⟨ct, ⟨S.length - 1, by omega⟩, hct, Prod.ext rfl (by dsimp; omega)⟩
        obtain ⟨wk⟩ := hpoly.connected.preconnected
          ⟨(z.1.1, z.1.2 + (d : ℤ)), hz_in_S⟩ ⟨((ct.1 : ℤ), (0 : ℤ)), ht_in_S⟩
        have hwalk_hit : ∀ {a e : polyominoOfStack S}
            (p : (polyominoGraph (polyominoOfStack S)).Walk a e)
            (ha : (d : ℤ) ≤ a.1.2) (_ : e.1.2 ≤ (d : ℤ)),
            ∃ (i : Fin b) (hi : ((i.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack (S.take (k + 1))),
              (polyominoGraph (polyominoOfStack (S.take (k + 1)))).Reachable
                ⟨(a.1.1, a.1.2 - (d : ℤ)), (hlift_iff _).mpr ⟨by simp, by omega⟩⟩
                ⟨((i.1 : ℤ), (0 : ℤ)), hi⟩ := by
          intro a e p
          induction p with
          | @nil a =>
            intro ha he
            have had : a.1.2 = (d : ℤ) := by omega
            have ha_take : (a.1.1, a.1.2 - (d : ℤ)) ∈ polyominoOfStack (S.take (k + 1)) :=
              (hlift_iff _).mpr ⟨by simp, by omega⟩
            have harect := mem_rectCells.mp
              (cellsOfRows_subset_rectCells ((S.take (k + 1)).map Subtype.val) ha_take)
            let i : Fin b := ⟨a.1.1.toNat, by omega⟩
            have hieq : (a.1.1, a.1.2 - (d : ℤ)) = ((i.1 : ℤ), (0 : ℤ)) :=
              Prod.ext (by simp [i]; omega) (by omega)
            refine ⟨i, hieq ▸ ha_take, ?_⟩
            have hsub : (⟨(a.1.1, a.1.2 - (d : ℤ)), ha_take⟩ :
                polyominoOfStack (S.take (k + 1))) = ⟨((i.1 : ℤ), (0 : ℤ)), hieq ▸ ha_take⟩ :=
              Subtype.ext hieq
            exact hsub ▸ SimpleGraph.Reachable.refl _
          | @cons v₁ v₂ v₃ h12 prest ihp =>
            intro hv₁ hv₃
            by_cases hv₁d : v₁.1.2 = (d : ℤ)
            · have hv₁_take : (v₁.1.1, v₁.1.2 - (d : ℤ)) ∈ polyominoOfStack (S.take (k + 1)) :=
                (hlift_iff _).mpr ⟨by simp, by omega⟩
              have hrect := mem_rectCells.mp
                (cellsOfRows_subset_rectCells ((S.take (k + 1)).map Subtype.val) hv₁_take)
              let i : Fin b := ⟨v₁.1.1.toNat, by omega⟩
              have hieq : (v₁.1.1, v₁.1.2 - (d : ℤ)) = ((i.1 : ℤ), (0 : ℤ)) :=
                Prod.ext (by simp [i]; omega) (by omega)
              refine ⟨i, hieq ▸ hv₁_take, ?_⟩
              have hsub : (⟨(v₁.1.1, v₁.1.2 - (d : ℤ)), hv₁_take⟩ :
                  polyominoOfStack (S.take (k + 1))) = ⟨((i.1 : ℤ), (0 : ℤ)), hieq ▸ hv₁_take⟩ :=
                Subtype.ext hieq
              exact hsub ▸ SimpleGraph.Reachable.refl _
            · have hv₂d : (d : ℤ) ≤ v₂.1.2 := by
                rw [polyominoGraph_adj, gridGraphZ2_adj_iff] at h12
                omega
              obtain ⟨i, hi, hreach2⟩ := ihp hv₂d hv₃
              have hadj_take : (polyominoGraph (polyominoOfStack (S.take (k + 1)))).Adj
                  ⟨(v₁.1.1, v₁.1.2 - (d : ℤ)),
                    (hlift_iff _).mpr ⟨by simp, by omega⟩⟩
                  ⟨(v₂.1.1, v₂.1.2 - (d : ℤ)),
                    (hlift_iff _).mpr ⟨by simp, by omega⟩⟩ := by
                rw [polyominoGraph_adj, gridGraphZ2_adj] at h12 ⊢
                dsimp only; omega
              exact ⟨i, hi, (SimpleGraph.Adj.reachable hadj_take).trans hreach2⟩
        have hzrect := mem_rectCells.mp
          (cellsOfRows_subset_rectCells ((S.take (k + 1)).map Subtype.val) hz_mem_take)
        obtain ⟨i, hi_take, hreach_z⟩ := hwalk_hit wk (by dsimp only; omega) (by dsimp only; omega)
        have hEq : (⟨(z.1.1, z.1.2 + (d : ℤ) - (d : ℤ)),
            (hlift_iff _).mpr ⟨by simp [hz_in_S], by omega⟩⟩ :
            polyominoOfStack (S.take (k + 1))) = ⟨z.1, hz_mem_take⟩ :=
          Subtype.ext (Prod.ext rfl (Int.add_sub_cancel z.1.2 (d : ℤ)))
        have hreach_z' : (polyominoGraph (polyominoOfStack (S.take (k + 1)))).Reachable
            ⟨z.1, hz_mem_take⟩ ⟨((i.1 : ℤ), (0 : ℤ)), hi_take⟩ :=
          hEq ▸ hreach_z
        exact ⟨i, htake_eq ▸ hi_take,
          reachable_congr_stack htake_eq hz_mem_take hi_take hreach_z'⟩
    have hcan : CanTransition q.word u.1 := (canTransition_iff_all_reach_bottom hq_inv u).mpr hall
    cases htr : transitionPartial q u with
    | none =>
      exfalso; exact (transitionPartial_eq_none_iff.mp htr) hcan
    | some q' =>
      exact ⟨q', rfl, prefixInvariant_append_singleton hq_inv htr⟩

end LoopInvariant

/-! ### Main Bijection Between Accepted Stacks and Inscribed Polyominoes -/

section MainBijection

/-- **Acceptance Characterization**: a stack $S \in \Sigma_b^*$ of length $h$ is recognized by
the automaton $\mathcal{A}_b$ if and only if `polyominoOfStack S` is a polyomino inscribed in
a rectangle of size $b \times h$. -/
theorem mem_accepts_polyominoDFA_iff_isInscribedPolyomino {b : ℕ}
    (S : List (PolyominoRow b)) :
    S ∈ (polyominoDFA b).accepts ↔ IsInscribedPolyomino b S.length (polyominoOfStack S) := by
  constructor
  · intro hacc
    rw [mem_accepts_polyominoDFA_iff] at hacc
    obtain ⟨q, hq_eval, hq_acc⟩ := hacc
    have hinv := eval_polyominoDFA_eq_some_implies_prefixInvariant hq_eval
    obtain ⟨hreach, hsupp, hcomp, hleft, hright⟩ := hinv
    obtain ⟨hle1, hlT, hrT⟩ := hq_acc
    have hSpos : 0 < S.length := by
      cases S with
      | nil =>
        simp only [DFA.eval_nil, polyominoDFA_start, Option.some.injEq] at hq_eval
        subst hq_eval
        exact absurd ⟨hle1, hlT, hrT⟩ (AutomatonState.not_isAccepting_initial b)
      | cons _ _ => exact Nat.succ_pos _
    have hsub : polyominoOfStack S ⊆ rectCells b S.length := by
      simpa [polyominoOfStack_def] using cellsOfRows_subset_rectCells (S.map Subtype.val)
    have hbot : ∃ p ∈ polyominoOfStack S, p.2 = 0 := by
      obtain ⟨c, hc⟩ := rowWeight_pos_iff.mp (S[S.length - 1]'(by omega)).2
      exact ⟨((c.1 : ℤ), (0 : ℤ)),
        mem_polyominoOfStack.mpr ⟨c, ⟨S.length - 1, by omega⟩, hc, Prod.ext rfl (by dsimp; omega)⟩,
        rfl⟩
    have htop : ∃ p ∈ polyominoOfStack S, p.2 = (S.length : ℤ) - 1 := by
      obtain ⟨c, hc⟩ := rowWeight_pos_iff.mp (S[0]'hSpos).2
      exact ⟨((c.1 : ℤ), ((S.length - 1 : ℕ) : ℤ)),
        mem_polyominoOfStack.mpr ⟨c, ⟨0, hSpos⟩, hc, Prod.ext rfl (by dsimp)⟩, by omega⟩
    have hne : (polyominoOfStack S).Nonempty := by
      obtain ⟨p, hp, _⟩ := hbot; exact ⟨p, hp⟩
    have hconn : (polyominoGraph (polyominoOfStack S)).Connected := by
      have : Nonempty (polyominoOfStack S) := hne.to_subtype
      refine SimpleGraph.Connected.mk fun u v ↦ ?_
      obtain ⟨i, hi, hru⟩ := hreach u
      obtain ⟨j, hj, hrv⟩ := hreach v
      have hwi_nz : (q.word i).1 ≠ 0 := (hsupp i).mpr hi
      have hwj_nz : (q.word j).1 ≠ 0 := (hsupp j).mpr hj
      have hwi_eq : (q.word i).1 = 1 := by have := hle1 i; omega
      have hwj_eq : (q.word j).1 = 1 := by have := hle1 j; omega
      have hrij : (polyominoGraph (polyominoOfStack S)).Reachable
          ⟨((i.1 : ℤ), (0 : ℤ)), hi⟩ ⟨((j.1 : ℤ), (0 : ℤ)), hj⟩ :=
        (hcomp i j hi hj).mp (Fin.ext (by omega))
      exact (hru.trans hrij).trans hrv.symm
    exact ⟨⟨hne, hconn⟩, hsub, hleft.mp hlT, hright.mp hrT, hbot, htop⟩
  · intro hins
    obtain ⟨q, hq_eval, hinv⟩ := exists_eval_polyominoDFA_of_isPolyomino hins.1
    obtain ⟨_, hsupp, hcomp, hleft, hright⟩ := hinv
    rw [mem_accepts_polyominoDFA_iff]
    refine ⟨q, hq_eval, ?_, hleft.mpr hins.2.2.1, hright.mpr hins.2.2.2.1⟩
    intro i
    by_cases h0 : (q.word i).1 = 0
    · omega
    · by_contra hgt
      have h1lt : 1 < (q.word i).1 := by omega
      obtain ⟨j, -, hwj1⟩ := q.canonical i 1 le_rfl h1lt
      have hi : ((i.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S := (hsupp i).mp h0
      have hj : ((j.1 : ℤ), (0 : ℤ)) ∈ polyominoOfStack S := (hsupp j).mp (by omega)
      have hreach : (polyominoGraph (polyominoOfStack S)).Reachable
          ⟨((i.1 : ℤ), (0 : ℤ)), hi⟩ ⟨((j.1 : ℤ), (0 : ℤ)), hj⟩ :=
        hins.1.connected.preconnected _ _
      have heq := (hcomp i j hi hj).mpr hreach
      have hval : (q.word i).1 = (q.word j).1 := congrArg Fin.val heq
      omega

/-- The $5 \times 9$ cell configuration encoded by `figure1Stack` is a genuine
non-convex polyomino inscribed in a $5 \times 9$ rectangle. -/
theorem isInscribedPolyomino_figure1Stack :
    IsInscribedPolyomino 5 9 (polyominoOfStack figure1Stack) := by
  have h := figure1_accepted
  have hins := (mem_accepts_polyominoDFA_iff_isInscribedPolyomino figure1Stack).mp h.2.1
  rwa [h.1] at hins

/-- For every width $b \in \mathbb{N}$ and height $h \in \mathbb{N}$, the set of stacks of size $h$
of words in $\Sigma_b$ recognized by $\mathcal{A}_b$ is in explicit bijection with the set of
polyominoes inscribed in a rectangle of size $b \times h$. -/
def acceptedStackEquivInscribedPolyomino (b h : ℕ) :
    AcceptedStack b h ≃ InscribedPolyomino b h where
  toFun s :=
    ⟨polyominoOfStack s.1, by
      have hins := (mem_accepts_polyominoDFA_iff_isInscribedPolyomino s.1).mp s.2.2
      rwa [s.2.1] at hins⟩
  invFun P :=
    ⟨stackOfPolyomino P,
      length_stackOfPolyomino P,
      (mem_accepts_polyominoDFA_iff_isInscribedPolyomino (stackOfPolyomino P)).mpr (by
        rw [length_stackOfPolyomino, polyominoOfStack_stackOfPolyomino]
        exact P.2)⟩
  left_inv s := by
    apply Subtype.ext
    apply polyominoOfStack_injective
    exact polyominoOfStack_stackOfPolyomino _
  right_inv P := by
    apply Subtype.ext
    exact polyominoOfStack_stackOfPolyomino P

/-- Evaluation of `acceptedStackEquivInscribedPolyomino`. -/
@[simp, grind =] lemma acceptedStackEquivInscribedPolyomino_apply {b h : ℕ}
    (s : AcceptedStack b h) :
    (acceptedStackEquivInscribedPolyomino b h s).1 = polyominoOfStack s.1 := rfl

/-- Inverse evaluation of `acceptedStackEquivInscribedPolyomino`. -/
@[simp, grind =] lemma acceptedStackEquivInscribedPolyomino_symm_apply {b h : ℕ}
    (P : InscribedPolyomino b h) :
    ((acceptedStackEquivInscribedPolyomino b h).symm P).1 = stackOfPolyomino P := rfl

/-- Finiteness of `AcceptedStack b h` via the canonical embedding into `Fin h → PolyominoRow b`. -/
instance instFintypeAcceptedStack (b h : ℕ) : Fintype (AcceptedStack b h) :=
  let e : AcceptedStack b h ≃
      { f : Fin h → PolyominoRow b // List.ofFn f ∈ (polyominoDFA b).accepts } :=
    { toFun := fun s ↦ ⟨fun k ↦ s.1[k.1]'(s.2.1.symm ▸ k.2), by
        have heq : List.ofFn (fun k : Fin h ↦ s.1[k.1]'(s.2.1.symm ▸ k.2)) = s.1 := by
          apply List.ext_getElem
          · simp [s.2.1]
          · intro k hk1 hk2; simp
        rw [heq]; exact s.2.2⟩
      invFun := fun f ↦ ⟨List.ofFn f.1, List.length_ofFn, f.2⟩
      left_inv := fun s ↦ Subtype.ext (by
        apply List.ext_getElem
        · simp [s.2.1]
        · intro k hk1 hk2; simp)
      right_inv := fun f ↦ Subtype.ext (by funext k; simp) }
  Fintype.ofEquiv _ e.symm

/-- Finiteness of `InscribedPolyomino b h` transported from `AcceptedStack b h`. -/
instance instFintypeInscribedPolyomino (b h : ℕ) : Fintype (InscribedPolyomino b h) :=
  Fintype.ofEquiv (AcceptedStack b h) (acceptedStackEquivInscribedPolyomino b h)

/-- For all $b, h \in \mathbb{N}$, the number of polyominoes inscribed in a $b \times h$ rectangle
equals the number of stacks of length $h$ recognized by $\mathcal{A}_b$. -/
theorem card_inscribedPolyomino_eq_card_acceptedStack (b h : ℕ) :
    Fintype.card (InscribedPolyomino b h) = Fintype.card (AcceptedStack b h) :=
  (Fintype.card_congr (acceptedStackEquivInscribedPolyomino b h)).symm

end MainBijection

end Papers.arxiv_2406_16413
