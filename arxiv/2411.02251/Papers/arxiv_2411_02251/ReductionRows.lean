module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02251.Reduction

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate Semantics of the $(c, r)$-Tree Reduction

Provides direct coordinate-level lookup lemmas for the four bands of `reducedRows c r φ`,
generic grid-graph contiguity helpers, and sharp bounds on `clauseSpec φ q`.

## Main definitions

- `Papers.arxiv_2411_02251.reducedRows`: the 4-band row list of `buildNonemptyReduced`.

## Main results

- `Papers.arxiv_2411_02251.buildNonemptyReduced_parkAt`: exact coordinate lookup.
- `Papers.arxiv_2411_02251.reducedRows_band0`, `reducedRows_band1`, `reducedRows_band2`,
  `reducedRows_band3`, `buildIFFGateRows_getD`: exact per-band row lookup lemmas.
- `Papers.arxiv_2411_02251.reducedRows_color_in_band`: band-disjointness of park indices.
- `Papers.arxiv_2411_02251.clauseSpec_bounds`: strict ordering and sharp upper bound
  `b2 + 1 < totalIFFBlocks φ` for every clause triple.
-/

public section

namespace Papers.arxiv_2411_02251

open Cslib.Logic.PL

/-! ### Generic Grid-Graph Contiguity Helpers -/

/-- Reachability along a horizontal interval of squares sharing park color `k`. -/
lemma reachable_horiz {m n : ℕ} (f : Square m n → Fin m) (k : Fin m)
    (i : Fin m) (j₁ j₂ : Fin n)
    (h : ∀ j : Fin n, min j₁.val j₂.val ≤ j.val → j.val ≤ max j₁.val j₂.val → f (i, j) = k) :
    ((gridGraph m n).induce {p | f p = k}).Reachable
      ⟨(i, j₁), h j₁ (Nat.min_le_left _ _) (Nat.le_max_left _ _)⟩
      ⟨(i, j₂), h j₂ (Nat.min_le_right _ _) (Nat.le_max_right _ _)⟩ := by
  have aux : ∀ (d : ℕ) (a b : Fin n) (hab : a.val + d = b.val)
      (hall : ∀ j : Fin n, a.val ≤ j.val → j.val ≤ b.val → f (i, j) = k),
      ((gridGraph m n).induce {p | f p = k}).Reachable
        ⟨(i, a), hall a (le_refl _) (by omega)⟩
        ⟨(i, b), hall b (by omega) (le_refl _)⟩ := by
    intro d
    induction d with
    | zero =>
      intro a b hab hall
      have : a = b := Fin.ext (by omega)
      subst this; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro a b hab hall
      let b' : Fin n := ⟨a.val + d, by have := b.isLt; omega⟩
      have hr1 := ih a b' rfl (fun j h1 h2 ↦ hall j h1 (by dsimp [b'] at h2; omega))
      have hadj : ((gridGraph m n).induce {p | f p = k}).Adj
          ⟨(i, b'), hall b' (by dsimp [b']; omega) (by dsimp [b']; omega)⟩
          ⟨(i, b), hall b (by omega) (le_refl _)⟩ := by
        rw [SimpleGraph.induce_adj, gridGraph_adj_iff, isOrthAdj_iff]
        exact Or.inl ⟨rfl, Or.inl (by dsimp [b']; omega)⟩
      exact hr1.trans hadj.reachable
  by_cases hle : j₁.val ≤ j₂.val
  · exact aux (j₂.val - j₁.val) j₁ j₂ (by omega) (fun j h1 h2 ↦ by
      apply h j <;> simp only [Nat.min_eq_left hle, Nat.max_eq_right hle] <;> omega)
  · have hle' : j₂.val ≤ j₁.val := by omega
    exact (aux (j₁.val - j₂.val) j₂ j₁ (by omega) (fun j h1 h2 ↦ by
      apply h j <;> simp only [Nat.min_eq_right hle', Nat.max_eq_left hle'] <;> omega)).symm

private lemma connected_of_reachable_root {m n : ℕ} (f : Square m n → Fin m) (k : Fin m)
    (root : {p : Square m n // f p = k})
    (hreach : ∀ x : {p : Square m n // f p = k},
      ((gridGraph m n).induce {p | f p = k}).Reachable root x) :
    ((gridGraph m n).induce {p | f p = k}).Connected :=
  have : Nonempty {p : Square m n // f p = k} := ⟨root⟩
  ⟨fun p q ↦ (hreach p).symm.trans (hreach q)⟩

/-- A park consisting of a nonempty horizontal interval `{(i0, j) | a ≤ j < b}` is connected. -/
lemma connected_of_horiz_interval {m n : ℕ} (f : Square m n → Fin m) (k : Fin m)
    (i0 : Fin m) (a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (hiff : ∀ p : Square m n, f p = k ↔ p.1 = i0 ∧ a ≤ p.2.val ∧ p.2.val < b) :
    ((gridGraph m n).induce {p | f p = k}).Connected := by
  let root : {p : Square m n // f p = k} :=
    ⟨(i0, ⟨a, by omega⟩), (hiff _).mpr ⟨rfl, le_refl _, hab⟩⟩
  refine connected_of_reachable_root f k root fun ⟨⟨i, j⟩, hx⟩ ↦ ?_
  obtain ⟨rfl, hja, hjb⟩ := (hiff _).mp hx
  dsimp only at hja hjb
  exact reachable_horiz f k i ⟨a, by omega⟩ j (fun j' h1 h2 ↦ (hiff _).mpr ⟨rfl, by
    dsimp only at h1 ⊢; simp only [Nat.min_eq_left hja] at h1; omega, by
    dsimp only at h2 ⊢; simp only [Nat.max_eq_right hja] at h2; omega⟩)

/-- A comb park lying in rows `{i0, i0 + 1}` whose row-`i0 + 1` squares form `[a, b)` and every
row-`i0` square has column in `[a, b)` is connected. -/
lemma connected_of_comb {m n : ℕ} (f : Square m n → Fin m) (k : Fin m)
    (i0 : ℕ) (hi0 : i0 + 1 < m) (a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (hbot : ∀ j : Fin n, f (⟨i0 + 1, hi0⟩, j) = k ↔ a ≤ j.val ∧ j.val < b)
    (htop : ∀ j : Fin n, f (⟨i0, by omega⟩, j) = k → a ≤ j.val ∧ j.val < b)
    (hother : ∀ p : Square m n, f p = k → p.1.val = i0 ∨ p.1.val = i0 + 1) :
    ((gridGraph m n).induce {p | f p = k}).Connected := by
  let root : {p : Square m n // f p = k} :=
    ⟨(⟨i0 + 1, hi0⟩, ⟨a, by omega⟩), (hbot _).mpr ⟨le_refl _, hab⟩⟩
  refine connected_of_reachable_root f k root fun ⟨⟨i, j⟩, hx⟩ ↦ ?_
  rcases hother _ hx with hi | hi
  · have hi_lt : i0 < m := by omega
    have hi_eq : i = ⟨i0, hi_lt⟩ := Fin.ext hi
    subst hi_eq
    obtain ⟨hja, hjb⟩ := htop j hx
    have hr1 : ((gridGraph m n).induce {p | f p = k}).Reachable root
        ⟨(⟨i0 + 1, hi0⟩, j), (hbot j).mpr ⟨hja, hjb⟩⟩ :=
      reachable_horiz f k ⟨i0 + 1, hi0⟩ ⟨a, by omega⟩ j (fun j' h1 h2 ↦ (hbot j').mpr ⟨by
        dsimp only at h1; simp only [Nat.min_eq_left hja] at h1; omega, by
        dsimp only at h2; simp only [Nat.max_eq_right hja] at h2; omega⟩)
    have hadj : ((gridGraph m n).induce {p | f p = k}).Adj
        ⟨(⟨i0 + 1, hi0⟩, j), (hbot j).mpr ⟨hja, hjb⟩⟩ ⟨(⟨i0, hi_lt⟩, j), hx⟩ := by
      rw [SimpleGraph.induce_adj, gridGraph_adj_iff, isOrthAdj_iff]
      exact Or.inr ⟨rfl, Or.inr rfl⟩
    exact hr1.trans hadj.reachable
  · have hi_eq : i = ⟨i0 + 1, hi0⟩ := Fin.ext hi
    subst hi_eq
    obtain ⟨hja, hjb⟩ := (hbot j).mp hx
    exact reachable_horiz f k ⟨i0 + 1, hi0⟩ ⟨a, by omega⟩ j (fun j' h1 h2 ↦ (hbot j').mpr ⟨by
      dsimp only at h1; simp only [Nat.min_eq_left hja] at h1; omega, by
      dsimp only at h2; simp only [Nat.max_eq_right hja] at h2; omega⟩)

/-- Top-comb variant: row `i0` forms `[a, b)` and every row-`i0 + 1` square lies in `[a, b)`. -/
lemma connected_of_comb_top {m n : ℕ} (f : Square m n → Fin m) (k : Fin m)
    (i0 : ℕ) (hi0 : i0 + 1 < m) (a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (htop : ∀ j : Fin n, f (⟨i0, by omega⟩, j) = k ↔ a ≤ j.val ∧ j.val < b)
    (hbot : ∀ j : Fin n, f (⟨i0 + 1, hi0⟩, j) = k → a ≤ j.val ∧ j.val < b)
    (hother : ∀ p : Square m n, f p = k → p.1.val = i0 ∨ p.1.val = i0 + 1) :
    ((gridGraph m n).induce {p | f p = k}).Connected := by
  let root : {p : Square m n // f p = k} :=
    ⟨(⟨i0, by omega⟩, ⟨a, by omega⟩), (htop _).mpr ⟨le_refl _, hab⟩⟩
  refine connected_of_reachable_root f k root fun ⟨⟨i, j⟩, hx⟩ ↦ ?_
  rcases hother _ hx with hi | hi
  · have hi_lt : i0 < m := by omega
    have hi_eq : i = ⟨i0, hi_lt⟩ := Fin.ext hi
    subst hi_eq
    obtain ⟨hja, hjb⟩ := (htop j).mp hx
    exact reachable_horiz f k ⟨i0, hi_lt⟩ ⟨a, by omega⟩ j (fun j' h1 h2 ↦ (htop j').mpr ⟨by
      dsimp only at h1; simp only [Nat.min_eq_left hja] at h1; omega, by
      dsimp only at h2; simp only [Nat.max_eq_right hja] at h2; omega⟩)
  · have hi_eq : i = ⟨i0 + 1, hi0⟩ := Fin.ext hi
    subst hi_eq
    obtain ⟨hja, hjb⟩ := hbot j hx
    have hr1 : ((gridGraph m n).induce {p | f p = k}).Reachable root
        ⟨(⟨i0, by omega⟩, j), (htop j).mpr ⟨hja, hjb⟩⟩ :=
      reachable_horiz f k ⟨i0, by omega⟩ ⟨a, by omega⟩ j (fun j' h1 h2 ↦ (htop j').mpr ⟨by
        dsimp only at h1; simp only [Nat.min_eq_left hja] at h1; omega, by
        dsimp only at h2; simp only [Nat.max_eq_right hja] at h2; omega⟩)
    have hadj : ((gridGraph m n).induce {p | f p = k}).Adj
        ⟨(⟨i0, by omega⟩, j), (htop j).mpr ⟨hja, hjb⟩⟩ ⟨(⟨i0 + 1, hi0⟩, j), hx⟩ := by
      rw [SimpleGraph.induce_adj, gridGraph_adj_iff, isOrthAdj_iff]
      exact Or.inr ⟨rfl, Or.inl rfl⟩
    exact hr1.trans hadj.reachable

/-- White-park contiguity helper: if row 0 is all color `k`, and every color-`k` square `(i, j)`
with `i > 0` connects horizontally along row `i` within color `k` to a square `(i, j')` whose
upper neighbor `(i - 1, j')` has color `k`, then park `k` is connected. -/
lemma connected_of_row_step {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f : Square m n → Fin m) (k : Fin m)
    (hrow0 : ∀ j : Fin n, f (⟨0, hm⟩, j) = k)
    (hstep : ∀ (i : Fin m) (hi : 0 < i.val) (j : Fin n), f (i, j) = k →
      ∃ j' : Fin n, f (⟨i.val - 1, by omega⟩, j') = k ∧
        ∀ j'' : Fin n, min j.val j'.val ≤ j''.val → j''.val ≤ max j.val j'.val →
          f (i, j'') = k) :
    ((gridGraph m n).induce {p | f p = k}).Connected := by
  let root : {p : Square m n // f p = k} := ⟨(⟨0, hm⟩, ⟨0, hn⟩), hrow0 _⟩
  have : Nonempty {p : Square m n // f p = k} := ⟨root⟩
  have hreach : ∀ (r : ℕ) (hr : r < m) (j : Fin n) (hfk : f (⟨r, hr⟩, j) = k),
      ((gridGraph m n).induce {p | f p = k}).Reachable root ⟨(⟨r, hr⟩, j), hfk⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr j hfk
      exact reachable_horiz f k ⟨0, hm⟩ ⟨0, hn⟩ j (fun j' _ _ ↦ hrow0 j')
    | succ r ih =>
      intro hr j hfk
      obtain ⟨j', hj'_up, hhoriz⟩ := hstep ⟨r + 1, hr⟩ (Nat.succ_pos r) j hfk
      have hr1 := ih (by omega) j' hj'_up
      have hadj : ((gridGraph m n).induce {p | f p = k}).Adj
          ⟨(⟨r, by omega⟩, j'), hj'_up⟩
          ⟨(⟨r + 1, hr⟩, j'), hhoriz j' (Nat.min_le_right _ _) (Nat.le_max_right _ _)⟩ := by
        rw [SimpleGraph.induce_adj, gridGraph_adj_iff, isOrthAdj_iff]
        exact Or.inr ⟨rfl, Or.inl rfl⟩
      have hr2 := reachable_horiz f k ⟨r + 1, hr⟩ j' j (fun j'' h1 h2 ↦
        hhoriz j'' (by rw [Nat.min_comm]; exact h1) (by rw [Nat.max_comm]; exact h2))
      exact (hr1.trans hadj.reachable).trans hr2
  exact ⟨fun ⟨⟨i, j⟩, hi⟩ ⟨⟨i', j'⟩, hi'⟩ ↦ (hreach i.val i.isLt j hi).symm.trans
    (hreach i'.val i'.isLt j' hi')⟩

/-! ### Uniform and Variable-Length List-Indexing Helpers -/

/-- Flatten-indexing lemma for uniform-width row lists. -/
lemma getD_flatten_uniform {L : List (List ℕ)} {C i j : ℕ}
    (hL : ∀ row ∈ L, row.length = C) (hi : i < L.length) (hj : j < C) :
    L.flatten.getD (i * C + j) 0 = (L.getD i []).getD j 0 := by
  induction L generalizing i with
  | nil => simp at hi
  | cons row rest ih =>
    have hrow : row.length = C := hL row (by simp)
    have hrest : ∀ r ∈ rest, r.length = C := fun r hr ↦ hL r (by simp [hr])
    cases i with
    | zero =>
      simp only [Nat.zero_mul, zero_add, List.flatten_cons]
      rw [List.getD_eq_getElem (row :: rest) [] (by simp), List.getElem_cons_zero]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hrow]; omega),
        List.getElem_append_left (by rw [hrow]; exact hj),
        List.getD_eq_getElem _ _ (by rw [hrow]; exact hj)]
    | succ i =>
      simp only [List.flatten_cons]
      rw [List.getD_eq_getElem (row :: rest) [] (by simpa using hi), List.getElem_cons_succ]
      have hlen_f : (row ++ rest.flatten).length = row.length + rest.flatten.length :=
        List.length_append
      have hlen_rest : rest.flatten.length = rest.length * C := by
        rw [List.length_flatten]
        have hm : rest.map List.length = List.replicate rest.length C := by
          apply List.ext_getElem (by simp)
          intro k hk _; simp only [List.getElem_map, List.getElem_replicate]
          exact hrest _ (List.getElem_mem (by simpa using hk))
        rw [hm, List.sum_replicate, smul_eq_mul]
      have hlt_rest : i * C + j < rest.flatten.length := by
        rw [hlen_rest]
        calc i * C + j < i * C + C := Nat.add_lt_add_left hj _
          _ = (i + 1) * C := by rw [Nat.succ_mul]
          _ ≤ rest.length * C := Nat.mul_le_mul_right _ (by simpa using hi)
      have hmul : (i + 1) * C = i * C + C := by ring
      rw [List.getD_eq_getElem _ _ (by rw [hlen_f, hrow]; omega),
        List.getElem_append_right (by rw [hrow]; omega)]
      simp only [hrow, show (i + 1) * C + j - C = i * C + j by omega]
      rw [← List.getD_eq_getElem _ _ hlt_rest, ih hrest (by simpa using hi)]
      rw [List.getD_eq_getElem rest [] (by simpa using hi)]

/-- Row-wise helper for `flatMap` of uniform-length blocks `f : ℕ → List α`. -/
lemma getD_flatMap_range_uniform {α : Type*} {N K a s : ℕ} (f : ℕ → List α)
    (hlen : ∀ q < N, (f q).length = K) (ha : a < N) (hs : s < K) (d : α) :
    ((List.range N).flatMap f).getD (a * K + s) d = (f a).getD s d := by
  induction N generalizing a with
  | zero => simp at ha
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hpre_len : ((List.range N).flatMap f).length = N * K := by
      rw [List.length_flatMap]
      have hm : (List.range N).map (fun q ↦ (f q).length) = List.replicate N K := by
        apply List.ext_getElem (by simp)
        intro k hk _; simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hlen k (by simp at hk; omega)
      rw [hm, List.sum_replicate, smul_eq_mul]
    by_cases hlt : a < N
    · have hidx : a * K + s < ((List.range N).flatMap f).length := by
        rw [hpre_len]
        calc a * K + s < a * K + K := Nat.add_lt_add_left hs _
          _ = (a + 1) * K := by rw [Nat.succ_mul]
          _ ≤ N * K := Nat.mul_le_mul_right _ hlt
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_left hidx, ← List.getD_eq_getElem _ _ hidx]
      exact ih (fun q hq ↦ hlen q (by omega)) hlt
    · have haN : a = N := by omega
      rw [haN]
      have htot : N * K + s < ((List.range N).flatMap f ++ f N).length := by
        rw [List.length_append, hpre_len, hlen N (by omega)]
        exact Nat.add_lt_add_left hs _
      rw [List.getD_eq_getElem _ _ htot,
        List.getElem_append_right (by rw [hpre_len]; omega)]
      simp only [hpre_len, show N * K + s - N * K = s by omega]
      rw [List.getD_eq_getElem _ _ (by rw [hlen N (by omega)]; exact hs)]

/-- Row-wise helper for `flatMap` over `l.zipIdx` with variable block lengths `len : α → ℕ`. -/
lemma getD_flatMap_zipIdx {α β : Type*} (l : List α) (g : α → ℕ → List β) (len : α → ℕ)
    (hlen : ∀ a ∈ l, ∀ idx, (g a idx).length = len a)
    (vi s : ℕ) (hvi : vi < l.length) (hs : s < len (l[vi])) (d : β) :
    ((l.zipIdx).flatMap fun p ↦ g p.1 p.2).getD (((l.take vi).map len).sum + s) d =
      (g (l[vi]) vi).getD s d := by
  suffices aux : ∀ (l : List α) (k vi s : ℕ) (hvi : vi < l.length),
      (∀ a ∈ l, ∀ idx, (g a idx).length = len a) → s < len (l[vi]) →
      ((l.zipIdx k).flatMap fun p ↦ g p.1 p.2).getD (((l.take vi).map len).sum + s) d =
        (g (l[vi]) (k + vi)).getD s d by
    simpa using aux l 0 vi s hvi hlen hs
  intro l'
  induction l' with
  | nil => intro _ _ _ hvi; simp at hvi
  | cons a rest ih =>
    intro k vi s hvi hall hs
    rw [List.zipIdx_cons, List.flatMap_cons]
    have ha_len : (g a k).length = len a := hall a (by simp) k
    cases vi with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add,
        List.getElem_cons_zero, add_zero] at hs ⊢
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, ha_len]; omega),
        List.getElem_append_left (by rw [ha_len]; exact hs),
        List.getD_eq_getElem _ _ (by rw [ha_len]; exact hs)]
    | succ vi =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ] at hs ⊢
      have hsub : (len a + ((rest.take vi).map len).sum) + s =
          len a + (((rest.take vi).map len).sum + s) := by omega
      have hrest_len : (((rest.take vi).map len).sum + s) <
          ((rest.zipIdx (k + 1)).flatMap fun p ↦ g p.1 p.2).length := by
        have hlen_rest : ((rest.zipIdx (k + 1)).flatMap fun p ↦ g p.1 p.2).length =
            (rest.map len).sum := by
          rw [List.length_flatMap]
          congr 1
          have aux2 : ∀ (r : List α) (j : ℕ), (∀ x ∈ r, ∀ idx, (g x idx).length = len x) →
              (r.zipIdx j).map (fun p ↦ (g p.1 p.2).length) = r.map len := by
            intro r; induction r with
            | nil => intro _ _; rfl
            | cons x xs ih2 =>
              intro j hx; simp [List.zipIdx_cons, hx x (by simp) j,
                ih2 (j + 1) (fun y hy ↦ hx y (by simp [hy]))]
          exact aux2 rest (k + 1) (fun y hy ↦ hall y (by simp [hy]))
        rw [hlen_rest]
        have hsplit : rest = rest.take (vi + 1) ++ rest.drop (vi + 1) :=
          (List.take_append_drop _ _).symm
        have htake1 : rest.take (vi + 1) = rest.take vi ++ [rest[vi]'(by simpa using hvi)] :=
          List.take_succ_eq_append_getElem (by simpa using hvi)
        conv_rhs => rw [hsplit, List.map_append, List.sum_append, htake1, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton]
        omega
      rw [hsub, List.getD_eq_getElem _ _ (by rw [List.length_append, ha_len]; omega),
        List.getElem_append_right (by rw [ha_len]; omega)]
      simp only [ha_len, show len a + (((rest.take vi).map len).sum + s) - len a =
        ((rest.take vi).map len).sum + s by omega]
      rw [← List.getD_eq_getElem _ _ hrest_len,
        ih (k + 1) vi s (by simpa using hvi) (fun y hy ↦ hall y (by simp [hy])) hs,
        show k + 1 + vi = k + (vi + 1) by omega]

/-- Inverse indexing for variable-length `flatMap`: any `idx < (l.map len).sum` decomposes as
`((l.take vi).map len).sum + s` for some `vi < l.length` and `s < len l[vi]`. -/
lemma exists_flatMap_idx {α : Type*} (l : List α) (len : α → ℕ) (idx : ℕ)
    (hidx : idx < (l.map len).sum) :
    ∃ (vi : ℕ) (hvi : vi < l.length) (s : ℕ), s < len (l[vi]) ∧
      idx = ((l.take vi).map len).sum + s := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons] at hidx
    by_cases hlt : idx < len a
    · exact ⟨0, Nat.succ_pos _, idx, hlt, by simp⟩
    · obtain ⟨vi, hvi, s, hs, hidx_eq⟩ := ih (idx - len a) (by omega)
      refine ⟨vi + 1, Nat.succ_lt_succ hvi, s, hs, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega

/-! ### Direct Coordinate Characterization of `buildNonemptyReduced` -/

/-- Row-wise coordinate evaluation of `buildNonemptyReduced c r φ`. -/
@[expose] def reducedRows (c r : ℕ) (φ : CNF ℕ) : List (List ℕ) :=
  let N := φ.length
  let M := (varList φ).length
  let cIFF := 2 * r * (3 * N + 2 * M)
  let c0 := cIFF + 6 * r * N
  let C := 4 * r * (3 * N + M + 1)
  let cols := List.range C
  let band0 : List (List ℕ) :=
    (List.range (4 * c)).map fun i ↦
      if decide (i = 0) then cols.map (fun _ ↦ 0)
      else cols.map (fun j ↦ if decide (c0 ≤ j) then i else 0)
  let band1 : List (List ℕ) :=
    (List.range N).flatMap fun q ↦
      buildORGateRows r C cIFF (4 * c + 9 * q) q (clauseSpec φ q)
  let band2 : List (List ℕ) :=
    (List.range (c - 1)).flatMap fun d ↦
      (List.range N).flatMap fun q ↦
        buildGrayFillerRows r C cIFF (4 * c + 9 * N + 6 * (d * N + q)) q
  let band3 : List (List ℕ) :=
    ((varList φ).zipIdx).flatMap fun p ↦
      buildIFFGateRows c r C (gateBlockStart φ p.2) (varCount φ p.1) (iffBaseRow c φ p.2)
  band0 ++ band1 ++ band2 ++ band3

/-- Direct `(i, j)`-coordinate park lookup for `buildNonemptyReduced c r φ`. -/
lemma buildNonemptyReduced_parkAt {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length)
    (i j : ℕ) (hi : i < (buildNonemptyReduced c r φ).rows)
    (hj : j < (buildNonemptyReduced c r φ).cols) :
    (buildNonemptyReduced c r φ).colors.getD (i * (buildNonemptyReduced c r φ).cols + j) 0 =
      ((reducedRows c r φ).getD i []).getD j 0 := by
  have hwf : (buildNonemptyReduced c r φ).IsWellFormed := by
    have hsyn : exact3SyntaxCheck φ = true := by
      simpa [exact3SyntaxCheck_eq, List.all_eq_true] using h3
    have hemp : φ.isEmpty = false := by
      cases φ with
      | nil => simp at hN
      | cons _ _ => rfl
    have hred := reduceExactThreeSAT_isWellFormed hc hr φ
    simpa [reduceExactThreeSAT_eq, hsyn, hemp] using hred
  have heach : ∀ row ∈ reducedRows c r φ, row.length = (buildNonemptyReduced c r φ).cols := by
    intro row hrow
    simp only [reducedRows, buildNonemptyReduced_eq, List.mem_append, List.mem_map,
      List.mem_flatMap] at hrow ⊢
    rcases hrow with (((⟨i', _, rfl⟩ | ⟨q, _, hq⟩) | ⟨d, _, q, _, hq⟩) | ⟨p, _, hp⟩)
    · split_ifs <;> simp
    · exact (length_buildORGateRows ..).2 row hq
    · exact (length_buildGrayFillerRows ..).2 row hq
    · exact (length_buildIFFGateRows ..).2 row hp
  have hlen : (reducedRows c r φ).length = (buildNonemptyReduced c r φ).rows := by
    have hflat_len := hwf.2.2.1
    change (reducedRows c r φ).flatten.length = _ at hflat_len
    have htot : (reducedRows c r φ).flatten.length =
        (reducedRows c r φ).length * (buildNonemptyReduced c r φ).cols := by
      rw [List.length_flatten]
      have hm : (reducedRows c r φ).map List.length =
          List.replicate (reducedRows c r φ).length (buildNonemptyReduced c r φ).cols := by
        apply List.ext_getElem (by simp)
        intro k hk _; simp only [List.getElem_map, List.getElem_replicate]
        exact heach _ (List.getElem_mem (by simpa using hk))
      rw [hm, List.sum_replicate, smul_eq_mul]
    rw [htot] at hflat_len
    exact Nat.eq_of_mul_eq_mul_right hwf.2.1 hflat_len
  exact getD_flatten_uniform heach (hlen ▸ hi) hj

/-! ### Exact Per-Band Row Lookup Lemmas -/

private lemma band0_length (c r : ℕ) (φ : CNF ℕ) :
    ((List.range (4 * c)).map fun i ↦
      if decide (i =
        0) then (List.range (4 * r * (3 * φ.length + (varList φ).length + 1))).map (fun _ ↦ 0)
      else (List.range (4 * r * (3 * φ.length + (varList φ).length + 1))).map fun j ↦
        if decide (2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length ≤ j)
        then i else 0).length = 4 * c := by simp

private lemma band1_length (c r : ℕ) (φ : CNF ℕ) :
    ((List.range φ.length).flatMap fun q ↦
      buildORGateRows r (4 * r * (3 * φ.length + (varList φ).length + 1))
        (2 * r * (3 * φ.length + 2 * (varList φ).length)) (4 * c + 9 * q) q
        (clauseSpec φ q)).length = 9 * φ.length := by
  simp only [List.length_flatMap, (length_buildORGateRows ..).1, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul]; ring

private lemma band2_length (c r : ℕ) (φ : CNF ℕ) :
    ((List.range (c - 1)).flatMap fun d ↦
      (List.range φ.length).flatMap fun q ↦
        buildGrayFillerRows r (4 * r * (3 * φ.length + (varList φ).length + 1))
          (2 * r * (3 * φ.length + 2 * (varList φ).length))
          (4 * c + 9 * φ.length + 6 * (d * φ.length + q)) q).length =
      6 * (c - 1) * φ.length := by
  simp only [List.length_flatMap, (length_buildGrayFillerRows ..).1, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul]; ring

lemma reducedRows_band0 {c r : ℕ} (φ : CNF ℕ) {i : ℕ} (hi : i < 4 * c) :
    (reducedRows c r φ).getD i [] =
      let C := 4 * r * (3 * φ.length + (varList φ).length + 1)
      let c0 := 2 * r * (3 * φ.length + 2 * (varList φ).length) + 6 * r * φ.length
      if decide (i = 0) then (List.range C).map (fun _ ↦ 0)
      else (List.range C).map (fun j ↦ if decide (c0 ≤ j) then i else 0) := by
  unfold reducedRows
  rw [List.append_assoc, List.append_assoc]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, band0_length]; omega),
    List.getElem_append_left (by rw [band0_length]; exact hi)]
  simp [List.getElem_map, List.getElem_range]

lemma reducedRows_band1 {c r : ℕ} (φ : CNF ℕ) {q s : ℕ} (hq : q < φ.length) (hs : s < 9) :
    (reducedRows c r φ).getD (4 * c + 9 * q + s) [] =
      (buildORGateRows r (4 * r * (3 * φ.length + (varList φ).length + 1))
        (2 * r * (3 * φ.length + 2 * (varList φ).length)) (4 * c + 9 * q) q
        (clauseSpec φ q)).getD s [] := by
  unfold reducedRows
  rw [List.append_assoc, List.append_assoc]
  have h1 : 4 * c + 9 * q + s < 4 * c + 9 * φ.length := by omega
  rw [List.getD_eq_getElem _ _ (by
      rw [List.length_append, band0_length, List.length_append, band1_length]; omega),
    List.getElem_append_right (by rw [band0_length]; omega),
    List.getElem_append_left (by rw [band0_length, band1_length]; omega)]
  simp only [band0_length, show 4 * c + 9 * q + s - 4 * c = q * 9 + s by omega]
  rw [← List.getD_eq_getElem _ _ (by rw [band1_length]; omega)]
  exact getD_flatMap_range_uniform _ (fun _ _ ↦ (length_buildORGateRows ..).1) hq hs []

lemma reducedRows_band2 {c r : ℕ} (φ : CNF ℕ) {d q s : ℕ}
    (hd : d < c - 1) (hq : q < φ.length) (hs : s < 6) :
    (reducedRows c r φ).getD (4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s) [] =
      (buildGrayFillerRows r (4 * r * (3 * φ.length + (varList φ).length + 1))
        (2 * r * (3 * φ.length + 2 * (varList φ).length))
        (4 * c + 9 * φ.length + 6 * (d * φ.length + q)) q).getD s [] := by
  unfold reducedRows
  have hdq : d * φ.length + q < (c - 1) * φ.length := by
    calc d * φ.length + q < d * φ.length + φ.length := Nat.add_lt_add_left hq _
      _ = (d + 1) * φ.length := by rw [Nat.succ_mul]
      _ ≤ (c - 1) * φ.length := Nat.mul_le_mul_right _ hd
  have h1 : 6 * (d * φ.length + q) + s < 6 * (c - 1) * φ.length := by
    have : 6 * (d * φ.length + q) + 6 ≤ 6 * ((c - 1) * φ.length) := by omega
    linarith
  have hsub_dq : d * (6 * φ.length) + (q * 6 + s) = 6 * (d * φ.length + q) + s := by ring
  rw [List.getD_eq_getElem _ _ (by
      rw [List.length_append, List.length_append, List.length_append,
        band0_length, band1_length, band2_length]; omega),
    List.getElem_append_left (by
      rw [List.length_append, List.length_append, band0_length, band1_length, band2_length]
      omega),
    List.getElem_append_right (by
      rw [List.length_append, band0_length, band1_length]; omega)]
  simp only [List.length_append, band0_length, band1_length,
    show 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s - (4 * c + 9 * φ.length) =
      d * (6 * φ.length) + (q * 6 + s) by ring_nf; omega]
  rw [← List.getD_eq_getElem _ _ (by rw [band2_length, hsub_dq]; exact h1)]
  rw [getD_flatMap_range_uniform (K := 6 * φ.length) _
    (fun _ _ ↦ by
      simp only [List.length_flatMap, (length_buildGrayFillerRows ..).1, List.map_const',
        List.sum_replicate, List.length_range, smul_eq_mul]; ring) hd (by omega)]
  exact getD_flatMap_range_uniform _ (fun _ _ ↦ (length_buildGrayFillerRows ..).1) hq hs []

lemma reducedRows_band3 {c r : ℕ} (φ : CNF ℕ) {vi s : ℕ}
    (hvi : vi < (varList φ).length)
    (hs : s < iffGateRowCount c (varCount φ ((varList φ)[vi]))) :
    (reducedRows c r φ).getD (iffBaseRow c φ vi + s) [] =
      (buildIFFGateRows c r (4 * r * (3 * φ.length + (varList φ).length + 1))
        (gateBlockStart φ vi) (varCount φ ((varList φ)[vi])) (iffBaseRow c φ vi)).getD s [] := by
  unfold reducedRows
  have hpre : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ iffBaseRow c φ vi := by
    simp only [iffBaseRow_eq]; omega
  have hsub : iffBaseRow c φ vi + s - (4 * c + 9 * φ.length + 6 * (c - 1) * φ.length) =
      (((varList φ).take vi).map fun v ↦ iffGateRowCount c (varCount φ v)).sum + s := by
    simp only [iffBaseRow_eq]; omega
  have hlen_b3 : (((varList φ).zipIdx).flatMap fun p ↦
      buildIFFGateRows c r (4 * r * (3 * φ.length + (varList φ).length + 1))
        (gateBlockStart φ p.2) (varCount φ p.1) (iffBaseRow c φ p.2)).length =
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    rw [List.length_flatMap]
    simp only [(length_buildIFFGateRows ..).1]
    have aux : ∀ (l : List ℕ) (k : ℕ),
        (l.zipIdx k).map (fun p ↦ iffGateRowCount c (varCount φ p.1)) =
        l.map fun v ↦ iffGateRowCount c (varCount φ v) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a l ih => intro k; simp [List.zipIdx_cons, ih]
    rw [aux]
  have hlt_b3 : (((varList φ).take vi).map fun v ↦ iffGateRowCount c (varCount φ v)).sum + s <
      ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
    have hsplit : varList φ = (varList φ).take (vi + 1) ++ (varList φ).drop (vi + 1) :=
      (List.take_append_drop _ _).symm
    have htake1 : (varList φ).take (vi + 1) = (varList φ).take vi ++ [(varList φ)[vi]] :=
      List.take_succ_eq_append_getElem hvi
    conv_rhs => rw [hsplit, List.map_append, List.sum_append, htake1, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    omega
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_append, List.length_append,
      band0_length, band1_length, band2_length, hlen_b3]; omega),
    List.getElem_append_right (by rw [List.length_append, List.length_append, band0_length,
      band1_length, band2_length]; omega)]
  simp only [List.length_append, band0_length, band1_length, band2_length, hsub]
  rw [← List.getD_eq_getElem _ _ (by rw [hlen_b3]; exact hlt_b3)]
  exact getD_flatMap_zipIdx (varList φ)
    (fun v idx ↦ buildIFFGateRows c r (4 * r * (3 * φ.length + (varList φ).length + 1))
      (gateBlockStart φ idx) (varCount φ v) (iffBaseRow c φ idx))
    (fun v ↦ iffGateRowCount c (varCount φ v))
    (fun _ _ _ ↦ (length_buildIFFGateRows ..).1) vi s hvi hs []

/-- Exact lookup of row `s'` inside `buildIFFGateRows`. -/
lemma buildIFFGateRows_getD {c r C bs a baseIFF s' : ℕ}
    (hs' : s' < iffGateRowCount c a) :
    let gcol := 2 * r * bs
    (buildIFFGateRows c r C bs a baseIFF).getD s' [] =
      if s' = 0 then (List.range C).map (fun j ↦ if decide (j = gcol + (2 * r - 1)) then baseIFF
        else if decide (gcol + 2 * r * (a + 1) ≤ j ∧ j < gcol + 2 * r * (a + 2))
        then baseIFF + 1 else 0)
      else if s' = 1 then (List.range C).map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r)
        then baseIFF
        else if decide (j = gcol + 2 * r * (a + 2) - 1) then baseIFF + 1 else 0)
      else if s' < a + 2 then
        (List.range C).map (fun j ↦ if decide (gcol + 2 * r * (s' - 1) ≤ j ∧ j < gcol + 2 * r * s')
          then baseIFF + s' else 0)
      else if s' = a + 2 then
        (List.range C).map (fun j ↦ if decide (gcol + 2 * r * (a + 1) ≤ j ∧
          j < gcol + 2 * r * (a + 2))
          then baseIFF + a + 2 else 0)
      else if s' = a + 3 then
        (List.range C).map (fun j ↦ if decide (gcol ≤ j ∧ j < gcol + (2 * r - 1))
          then baseIFF + a + 3 else 0)
      else
        let d := (s' - (a + 4)) / (2 * (a + 2))
        let u := (s' - (a + 4)) % (2 * (a + 2))
        let b0 := baseIFF + (a + 4) + d * (2 * (a + 2))
        if u < a + 1 then
          (List.range C).map (fun j ↦ if decide (gcol + 2 * r * (u + 1) + 1 ≤ j ∧
            j < gcol + 2 * r * (u + 2))
            then b0 + u else 0)
        else if u < 2 * a + 3 then
          let t := u - (a + 1)
          (List.range C).map (fun j ↦ if decide (gcol + 2 * r * t ≤ j ∧
            j < gcol + 2 * r * t + (2 * r - 1))
            then b0 + (a + 1) + t else 0)
        else
          (List.range C).map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r)
            then b0 + 2 * a + 3 else 0) := by
  rw [buildIFFGateRows_eq]
  dsimp only
  set gcol := 2 * r * bs
  set cols := List.range C
  set core : List (List ℕ) :=
    [ cols.map (fun j ↦ if decide (j = gcol + (2 * r - 1)) then baseIFF
        else if decide (gcol + 2 * r * (a + 1) ≤ j ∧ j < gcol + 2 * r * (a + 2))
        then baseIFF + 1 else 0),
      cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r) then baseIFF
        else if decide (j = gcol + 2 * r * (a + 2) - 1) then baseIFF + 1 else 0) ] ++
    ((List.range a).map fun t ↦
      cols.map (fun j ↦ if decide (gcol + 2 * r * (t + 1) ≤ j ∧ j < gcol + 2 * r * (t + 2))
        then baseIFF + 2 + t else 0)) ++
    [ cols.map (fun j ↦ if decide (gcol + 2 * r * (a + 1) ≤ j ∧ j < gcol + 2 * r * (a + 2))
        then baseIFF + a + 2 else 0),
      cols.map (fun j ↦ if decide (gcol ≤ j ∧ j < gcol + (2 * r - 1))
        then baseIFF + a + 3 else 0) ]
  set fillers : List (List ℕ) :=
    (List.range (c - 1)).flatMap fun d ↦
      let b0 := baseIFF + (a + 4) + d * (2 * (a + 2))
      ((List.range (a + 1)).map fun t ↦
        cols.map (fun j ↦ if decide (gcol + 2 * r * (t + 1) + 1 ≤ j ∧ j < gcol + 2 * r * (t + 2))
          then b0 + t else 0)) ++
      ((List.range (a + 2)).map fun t ↦
        cols.map (fun j ↦ if decide (gcol + 2 * r * t ≤ j ∧ j < gcol + 2 * r * t + (2 * r - 1))
          then b0 + (a + 1) + t else 0)) ++
      [ cols.map (fun j ↦ if decide (gcol + 1 ≤ j ∧ j < gcol + 2 * r)
          then b0 + 2 * a + 3 else 0) ]
  have hcore_len : core.length = a + 4 := by simp [core]
  have hfill_len : fillers.length = (c - 1) * (2 * (a + 2)) := by
    simp only [fillers, List.length_flatMap, List.length_append, List.length_map,
      List.length_range, List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      smul_eq_mul]
    ring_nf
  have htot_len : (core ++ fillers).length = iffGateRowCount c a := by
    rw [List.length_append, hcore_len, hfill_len]; rfl
  by_cases h0' : s' = 0
  · subst h0'
    rw [List.getD_eq_getElem _ _ (by rw [htot_len]; exact hs'),
      List.getElem_append_left (by rw [hcore_len]; omega)]
    dsimp only [core]; simp
  · by_cases h1' : s' = 1
    · subst h1'
      rw [List.getD_eq_getElem _ _ (by rw [htot_len]; exact hs'),
        List.getElem_append_left (by rw [hcore_len]; omega)]
      dsimp only [core]; simp
    · by_cases hv' : s' < a + 2
      · simp only [h0', h1', hv', ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by rw [htot_len]; exact hs'),
          List.getElem_append_left (by rw [hcore_len]; omega)]
        dsimp only [core]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil, List.getElem_map, List.getElem_range]
        congr 1; funext j
        simp [show s' - 2 + 1 = s' - 1 by omega, show s' - 2 + 2 = s' by omega,
          show baseIFF + 2 + (s' - 2) = baseIFF + s' by omega]
      · by_cases hp' : s' = a + 2
        · subst hp'; simp only [h0', h1', hv', ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by rw [htot_len]; exact hs'),
            List.getElem_append_left (by rw [hcore_len]; omega)]
          dsimp only [core]
          rw [List.getElem_append_right (by simp)]
          simp
        · by_cases hbl' : s' = a + 3
          · subst hbl'; simp only [h0', h1', hv', hp', ↓reduceIte]
            rw [List.getD_eq_getElem _ _ (by rw [htot_len]; exact hs'),
              List.getElem_append_left (by rw [hcore_len]; omega)]
            dsimp only [core]
            rw [List.getElem_append_right (by simp)]
            simp
          · simp only [h0', h1', hv', hp', hbl', ↓reduceIte]
            rw [List.getD_eq_getElem _ _ (by rw [htot_len]; exact hs'),
              List.getElem_append_right (by rw [hcore_len]; omega)]
            simp only [hcore_len]
            set rem := s' - (a + 4)
            set K := 2 * (a + 2)
            set d := rem / K; set u := rem % K
            have hd : d < c - 1 := by
              simp only [iffGateRowCount_eq] at hs'
              have hrem_lt : rem < K * (c - 1) := by dsimp only [rem, K]; rw [Nat.mul_comm]; omega
              exact Nat.div_lt_of_lt_mul hrem_lt
            have hu : u < K := Nat.mod_lt _ (by omega)
            have hrem : s' - (a + 4) = d * K + u := by
              have hdm := Nat.div_add_mod rem K
              change K * d + u = rem at hdm
              rw [Nat.mul_comm] at hdm; dsimp only [rem] at hdm; omega
            rw [← List.getD_eq_getElem fillers [] (by
                rw [hfill_len]; simp only [iffGateRowCount_eq] at hs'; dsimp only [K]; omega), hrem]
            dsimp only [fillers]
            rw [getD_flatMap_range_uniform (K := K) _ (fun _ _ ↦ by simp; omega) hd hu]
            by_cases hu1 : u < a + 1
            · simp only [hu1, ↓reduceIte]
              rw [List.getD_eq_getElem _ _ (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega)]
              simp [K]
            · by_cases hu2 : u < 2 * a + 3
              · simp only [hu1, hu2, ↓reduceIte]
                rw [List.getD_eq_getElem _ _ (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp [K]
              · have hu_eq : u = 2 * a + 3 := by omega
                simp only [hu1, hu2, ↓reduceIte]
                rw [List.getD_eq_getElem _ _ (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp [K, hu_eq, show 2 * a + 3 - (a + 1 + (a + 2)) = 0 by omega]

/-- Band-disjointness of park indices in `buildNonemptyReduced`. -/
lemma reducedRows_color_in_band {c r : ℕ} (hc : 0 < c) (hr : 0 < r) {φ : CNF ℕ}
    (h3 : ∀ cl ∈ φ, cl.length = 3) (hN : 0 < φ.length)
    {i j k : ℕ} (hi : i < 4 * c * (3 * φ.length + (varList φ).length + 1))
    (hj : j < 4 * r * (3 * φ.length + (varList φ).length + 1))
    (hk : ((reducedRows c r φ).getD i []).getD j 0 = k) (hk0 : k ≠ 0) :
    (k < 4 * c → i = k) ∧
    (∀ q < φ.length, 4 * c + 9 * q ≤ k → k < 4 * c + 9 * q + 9 →
      4 * c + 9 * q ≤ i ∧ i < 4 * c + 9 * q + 9) ∧
    (∀ d < c - 1, ∀ q < φ.length, ∀ s < 6,
      k = 4 * c + 9 * φ.length + 6 * (d * φ.length + q) + s → i = k) ∧
    (∀ (vi : ℕ) (hvi : vi < (varList φ).length),
      iffBaseRow c φ vi ≤ k →
      k < iffBaseRow c φ vi + iffGateRowCount c (varCount φ ((varList φ)[vi])) →
      iffBaseRow c φ vi ≤ i ∧
      i < iffBaseRow c φ vi + iffGateRowCount c (varCount φ ((varList φ)[vi]))) := by
  set N := φ.length; set M := (varList φ).length
  set C := 4 * r * (3 * N + M + 1)
  have hi_range :
      (i < 4 * c ∧ (k = i)) ∨
      (∃ q < N, ∃ s < 9, i = 4 * c + 9 * q + s ∧ 4 * c + 9 * q ≤ k ∧ k < 4 * c + 9 * q + 9) ∨
      (∃ d < c - 1, ∃ q < N, ∃ s < 6,
        i = 4 * c + 9 * N + 6 * (d * N + q) + s ∧ k = i) ∨
      (∃ (vi : ℕ) (hvi : vi < M) (s : ℕ),
        s < iffGateRowCount c (varCount φ ((varList φ)[vi])) ∧
        i = iffBaseRow c φ vi + s ∧
        iffBaseRow c φ vi ≤ k ∧
        k < iffBaseRow c φ vi + iffGateRowCount c (varCount φ ((varList φ)[vi]))) := by
    by_cases h0 : i < 4 * c
    · left
      refine ⟨h0, ?_⟩
      rw [reducedRows_band0 φ h0] at hk
      dsimp only at hk
      by_cases hi0 : i = 0
      · simp [hi0] at hk; exact absurd hk.symm hk0
      · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte] at hk
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hj),
          List.getElem_map, List.getElem_range] at hk
        split_ifs at hk
        · exact hk.symm
        · exact absurd hk.symm hk0
    · by_cases h1 : i < 4 * c + 9 * N
      · right; left
        let q := (i - 4 * c) / 9; let s := (i - 4 * c) % 9
        have hq : q < N := by omega
        have hs : s < 9 := by omega
        have hi_eq : i = 4 * c + 9 * q + s := by omega
        refine ⟨q, hq, s, hs, hi_eq, ?_⟩
        rw [hi_eq, reducedRows_band1 φ hq hs] at hk
        set row := (buildORGateRows r C (2 * r * (3 * N + 2 * M)) (4 * c + 9 * q) q
          (clauseSpec φ q)).getD s []
        have hrow_mem : row ∈
            buildORGateRows r C (2 * r * (3 * N + 2 * M)) (4 * c + 9 * q) q (clauseSpec φ q) := by
          dsimp only [row]
          rw [List.getD_eq_getElem _ _ (by rw [(length_buildORGateRows ..).1]; exact hs)]
          exact List.getElem_mem _
        have hmem : k ∈ row := by
          have hlen_s : row.length = C := (length_buildORGateRows ..).2 _ hrow_mem
          rw [← hk, List.getD_eq_getElem _ _ (by rw [hlen_s]; exact hj)]
          exact List.getElem_mem _
        simp only [buildORGateRows_eq, List.mem_cons, List.not_mem_nil, or_false] at hrow_mem
        rcases hrow_mem with heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
          (rw [heq] at hmem; simp only [List.mem_map, List.mem_range] at hmem;
           rcases hmem with ⟨_, _, rfl⟩; split_ifs at hk0 ⊢ <;> omega)
      · by_cases h2 : i < 4 * c + 9 * N + 6 * (c - 1) * N
        · right; right; left
          let t := i - (4 * c + 9 * N)
          let dq := t / 6; let s := t % 6
          have hdq : dq < (c - 1) * N := by
            have ht : t < 6 * ((c - 1) * N) := by rw [← Nat.mul_assoc]; omega
            omega
          let d := dq / N; let q := dq % N
          have hd : d < c - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hq : q < N := Nat.mod_lt _ hN
          have hs : s < 6 := by omega
          have hi_eq : i = 4 * c + 9 * N + 6 * (d * N + q) + s := by
            have h1' : d * N + q = dq := by rw [Nat.mul_comm]; exact Nat.div_add_mod dq N
            omega
          refine ⟨d, hd, q, hq, s, hs, hi_eq, ?_⟩
          rw [hi_eq, reducedRows_band2 φ hd hq hs] at hk
          have hj' : j < 4 * r * (3 * φ.length + (varList φ).length + 1) := hj
          dsimp only [N] at hi_eq
          have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
          rcases hs_cases with hs0 | hs1 | hs2 | hs3 | hs4 | hs5
          · rw [hs0] at hk hi_eq; simp [buildGrayFillerRows_eq, hj'] at hk
            split_ifs at hk <;> omega
          · rw [hs1] at hk hi_eq; simp [buildGrayFillerRows_eq, hj'] at hk
            split_ifs at hk <;> omega
          · rw [hs2] at hk hi_eq; simp [buildGrayFillerRows_eq, hj'] at hk
            split_ifs at hk <;> omega
          · rw [hs3] at hk hi_eq; simp [buildGrayFillerRows_eq, hj'] at hk
            split_ifs at hk <;> omega
          · rw [hs4] at hk hi_eq; simp [buildGrayFillerRows_eq, hj'] at hk
            split_ifs at hk <;> omega
          · rw [hs5] at hk hi_eq; simp [buildGrayFillerRows_eq, hj'] at hk
            split_ifs at hk <;> omega
        · right; right; right
          have hsum_iff := sum_iffGateRowCount hc h3
          have hidx_lt : i - (4 * c + 9 * N + 6 * (c - 1) * N) <
              ((varList φ).map fun v ↦ iffGateRowCount c (varCount φ v)).sum := by
            rw [hsum_iff]; dsimp only [N, M] at hi h2 ⊢
            have hge : 4 * c + 9 * φ.length + 6 * (c - 1) * φ.length ≤ i := Nat.le_of_not_lt h2
            have hc1 : 1 ≤ c := hc; zify [hc1, hge] at hi ⊢; linarith
          obtain ⟨vi, hvi, s, hs, hdec⟩ :=
            exists_flatMap_idx (varList φ) (fun v ↦ iffGateRowCount c (varCount φ v)) _ hidx_lt
          have hi_eq : i = iffBaseRow c φ vi + s := by
            dsimp only [N] at h2 hdec ⊢; simp only [iffBaseRow_eq] at h2 hdec ⊢; omega
          refine ⟨vi, hvi, s, hs, hi_eq, ?_⟩
          rw [hi_eq, reducedRows_band3 φ hvi hs] at hk
          set row := (buildIFFGateRows c r C (gateBlockStart φ vi)
            (varCount φ ((varList φ)[vi])) (iffBaseRow c φ vi)).getD s []
          have hrow_mem : row ∈
              buildIFFGateRows c r C (gateBlockStart φ vi) (varCount φ ((varList φ)[vi]))
                (iffBaseRow c φ vi) := by
            dsimp only [row]
            rw [List.getD_eq_getElem _ _ (by rw [(length_buildIFFGateRows ..).1]; exact hs)]
            exact List.getElem_mem _
          have hmem : k ∈ row := by
            have hlen_s : row.length = C := (length_buildIFFGateRows ..).2 _ hrow_mem
            rw [← hk, List.getD_eq_getElem _ _ (by rw [hlen_s]; exact hj)]
            exact List.getElem_mem _
          set a := varCount φ ((varList φ)[vi])
          have ha_pos : 0 < a := varCount_pos_of_mem (List.getElem_mem hvi)
          simp only [buildIFFGateRows_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_map, List.mem_flatMap, List.mem_range] at hrow_mem
          rcases hrow_mem with (((heq | heq) | ⟨t, ht, heq⟩) | (heq | heq)) |
              ⟨d, hd, ((⟨t, ht, heq⟩ | ⟨t, ht, heq⟩) | heq)⟩
          · rw [heq] at hmem; simp only [List.mem_map, List.mem_range] at hmem
            rcases hmem with ⟨_, _, rfl⟩
            split_ifs at hk0 ⊢ <;> simp only [iffGateRowCount_eq] <;> omega
          · rw [heq] at hmem; simp only [List.mem_map, List.mem_range] at hmem
            rcases hmem with ⟨_, _, rfl⟩
            split_ifs at hk0 ⊢ <;> simp only [iffGateRowCount_eq] <;> omega
          · rw [← heq] at hmem; simp only [List.mem_map, List.mem_range] at hmem
            rcases hmem with ⟨_, _, rfl⟩
            split_ifs at hk0 ⊢ <;> simp only [iffGateRowCount_eq] <;> omega
          · rw [heq] at hmem; simp only [List.mem_map, List.mem_range] at hmem
            rcases hmem with ⟨_, _, rfl⟩
            split_ifs at hk0 ⊢ <;> simp only [iffGateRowCount_eq] <;> omega
          · rw [heq] at hmem; simp only [List.mem_map, List.mem_range] at hmem
            rcases hmem with ⟨_, _, rfl⟩
            split_ifs at hk0 ⊢ <;> simp only [iffGateRowCount_eq] <;> omega
          · rw [← heq] at hmem; simp only [List.mem_map, List.mem_range] at hmem
            rcases hmem with ⟨_, _, rfl⟩
            have hdm : d * (2 * (a + 2)) + t < (c - 1) * (2 * (a + 2)) := by
              calc d * (2 * (a + 2)) + t < d * (2 * (a + 2)) + 2 * (a + 2) := by omega
                _ = (d + 1) * (2 * (a + 2)) := by ring
                _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ hd
            split_ifs at hk0 ⊢ <;> simp only [iffGateRowCount_eq] <;> omega
          · rw [← heq] at hmem; simp only [List.mem_map, List.mem_range] at hmem
            rcases hmem with ⟨_, _, rfl⟩
            have hdm : d * (2 * (a + 2)) + (a + 1) + t < (c - 1) * (2 * (a + 2)) := by
              calc d * (2 * (a + 2)) + (a + 1) + t < d * (2 * (a + 2)) + 2 * (a + 2) := by omega
                _ = (d + 1) * (2 * (a + 2)) := by ring
                _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ hd
            split_ifs at hk0 ⊢ <;> simp only [iffGateRowCount_eq] <;> omega
          · rw [heq] at hmem; simp only [List.mem_map, List.mem_range] at hmem
            rcases hmem with ⟨_, _, rfl⟩
            have hdm : d * (2 * (a + 2)) + 2 * a + 3 < (c - 1) * (2 * (a + 2)) := by
              calc d * (2 * (a + 2)) + 2 * a + 3 < d * (2 * (a + 2)) + 2 * (a + 2) := by omega
                _ = (d + 1) * (2 * (a + 2)) := by ring
                _ ≤ (c - 1) * (2 * (a + 2)) := Nat.mul_le_mul_right _ hd
            split_ifs at hk0 ⊢ <;> simp only [iffGateRowCount_eq] <;> omega
  have hiff_disj : ∀ (v₁ v₂ : ℕ) (hv₁ : v₁ < M) (hv₂ : v₂ < M), v₁ < v₂ →
      iffBaseRow c φ v₁ + iffGateRowCount c (varCount φ ((varList φ)[v₁])) ≤
        iffBaseRow c φ v₂ := by
    intro v₁ v₂ hv₁ hv₂ hlt
    simp only [iffBaseRow_eq]
    have htake : (varList φ).take (v₁ + 1) = (varList φ).take v₁ ++ [(varList φ)[v₁]] :=
      List.take_succ_eq_append_getElem hv₁
    have hpre : (varList φ).take (v₁ + 1) <+: (varList φ).take v₂ :=
      List.take_prefix_take_left (by omega : v₁ + 1 ≤ v₂)
    rcases hpre with ⟨rest, hrest⟩
    rw [← hrest, htake, List.map_append, List.sum_append, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    omega
  have hiff_ge (vi : ℕ) : 4 * c + 9 * N + 6 * (c - 1) * N ≤ iffBaseRow c φ vi := by
    dsimp only [N]; simp only [iffBaseRow_eq]; omega
  have hgf_lt : ∀ d < c - 1, ∀ q < N, ∀ s < 6, 6 * (d * N + q) + s < 6 * (c - 1) * N := by
    intro d hd q hq s hs
    have hdq : d * N + q < (c - 1) * N := by
      calc d * N + q < d * N + N := Nat.add_lt_add_left hq _
        _ = (d + 1) * N := by rw [Nat.succ_mul]
        _ ≤ (c - 1) * N := Nat.mul_le_mul_right _ hd
    have : 6 * (d * N + q) + 6 ≤ 6 * ((c - 1) * N) := by omega
    linarith
  refine ⟨fun hk4c ↦ ?_, fun q hq hk1 hk2 ↦ ?_, fun d hd q hq s hs hkeq ↦ ?_,
    fun vi hvi hk1 hk2 ↦ ?_⟩
  · rcases hi_range with ⟨_, rfl⟩ | ⟨q, _, _, _, _, h1, _⟩ | ⟨d, _, q, _, s, _, _, rfl⟩ |
        ⟨vi, _, _, _, _, h1, _⟩
    · rfl
    · omega
    · omega
    · have := hiff_ge vi; omega
  · rcases hi_range with ⟨_, rfl⟩ | ⟨q', hq', s', hs', rfl, h1, h2⟩ | ⟨d, _, q', _, s', _, _, rfl⟩ |
        ⟨vi, _, _, _, _, h1, _⟩
    · omega
    · have : q' = q := by omega
      subst this; omega
    · omega
    · have := hiff_ge vi; omega
  · rcases hi_range with ⟨_, rfl⟩ | ⟨q', _, _, _, _, h1, h2⟩ | ⟨d', _, q', _, s', _, rfl, rfl⟩ |
        ⟨vi, _, _, _, _, h1, _⟩
    · omega
    · omega
    · rfl
    · have := hiff_ge vi; have := hgf_lt d hd q hq s hs; omega
  · rcases hi_range with ⟨_, rfl⟩ | ⟨q', _, _, _, _, h1, h2⟩ |
        ⟨d', hd', q', hq', s', hs', _, rfl⟩ | ⟨vi', hvi', s', hs', rfl, h1, h2⟩
    · have := hiff_ge vi; omega
    · have := hiff_ge vi; omega
    · have := hiff_ge vi; have := hgf_lt d' hd' q' hq' s' hs'; omega
    · by_cases heq : vi' = vi
      · subst heq; omega
      · rcases lt_or_gt_of_ne heq with hlt | hlt
        · have := hiff_disj vi' vi hvi' hvi hlt; omega
        · have := hiff_disj vi vi' hvi hvi' hlt; omega

/-- Sharp bounds on `clauseSpec`: `1 ≤ b0 < b1 < b2` and `b2 + 1 < totalIFFBlocks φ`
(every occurrence block lies strictly before the rightmost block of the last IFF gate). -/
lemma clauseSpec_bounds {φ : CNF ℕ} (h3 : ∀ cl ∈ φ, cl.length = 3) {q : ℕ} (hq : q < φ.length) :
    let spec := clauseSpec φ q
    1 ≤ spec.1.1 ∧ spec.1.1 < spec.2.1.1 ∧ spec.2.1.1 < spec.2.2.1 ∧
      spec.2.2.1 + 1 < totalIFFBlocks φ := by
  have hocc_lt (t : ℕ) (ht : t < 3) : 1 ≤ occBlock φ q t ∧
    occBlock φ q t + 1 < totalIFFBlocks φ := by
    rw [occBlock_eq]
    have hidx : 3 * q + t < φ.vars.length := by rw [length_vars_of_exact3 h3]; omega
    have hv_eq : φ.vars[3 * q + t] = ((φ.getD q []).getD t (0, false)).1 := by
      rw [List.getD_eq_getElem _ _ hq]; exact vars_getElem_of_exact3 h3 hq ht
    have hv_mem : ((φ.getD q []).getD t (0, false)).1 ∈ varList φ :=
      mem_firstVars_iff.mpr (hv_eq ▸ List.getElem_mem hidx)
    have hvi : (varList φ).idxOf ((φ.getD q []).getD t (0, false)).1 < (varList φ).length :=
      List.idxOf_lt_length_iff.mpr hv_mem
    have hget_vi : (varList φ)[(varList φ).idxOf ((φ.getD q []).getD t (0, false)).1]'hvi =
        ((φ.getD q []).getD t (0, false)).1 := List.getElem_idxOf hvi
    have hk : (φ.vars.take (3 * q + t)).count ((φ.getD q []).getD t (0, false)).1 <
        varCount φ ((φ.getD q []).getD t (0, false)).1 := by
      rw [varCount_eq]
      conv_rhs => rw [← List.take_append_drop (3 * q + t) φ.vars, List.count_append]
      have hpos : 0 < (φ.vars.drop (3 * q + t)).count ((φ.getD q []).getD t (0, false)).1 := by
        rw [List.count_pos_iff, List.mem_iff_getElem]
        exact ⟨0, by simp [hidx], by simp [hv_eq]⟩
      omega
    have hle := gateBlockStart_add_le hvi
    rw [hget_vi] at hle
    dsimp only
    omega
  have hd01 : occBlock φ q 0 ≠ occBlock φ q 1 := fun h ↦
    by have := (occBlock_injective h3 hq (by omega) hq (by omega) h).2; omega
  have hd02 : occBlock φ q 0 ≠ occBlock φ q 2 := fun h ↦
    by have := (occBlock_injective h3 hq (by omega) hq (by omega) h).2; omega
  have hd12 : occBlock φ q 1 ≠ occBlock φ q 2 := fun h ↦
    by have := (occBlock_injective h3 hq (by omega) hq (by omega) h).2; omega
  have hb0 := hocc_lt 0 (by omega)
  have hb1 := hocc_lt 1 (by omega)
  have hb2 := hocc_lt 2 (by omega)
  simp only [clauseSpec_eq, sortTriple_eq]
  split_ifs at * <;> dsimp only at * <;> omega

/-- Contiguity of the fixed `2 × 2` unsatisfiable puzzle `unsatParksInstance`. -/
lemma unsatParksInstance_isContiguous {c r : ℕ} :
    (unsatParksInstance.toPuzzle c r
      (by refine ⟨by decide, by decide, by decide, ?_⟩; intro k hk
          simp [unsatParksInstance] at hk; dsimp [unsatParksInstance]; omega)).IsContiguous := by
  let π := unsatParksInstance.toPuzzle c r
    (by refine ⟨by decide, by decide, by decide, ?_⟩; intro k hk
        simp [unsatParksInstance_eq] at hk; simp only [unsatParksInstance_eq]; omega)
  rw [ParksPuzzle.isContiguous_iff]
  intro k
  have hpark : ∀ (i : Fin π.rows) (j : Fin π.cols), (π.parkOf (i, j)).val = i.val := by
    intro i j
    change ([0, 0, 1, 1] : List ℕ).getD (i.val * 2 + j.val) 0 = i.val
    have hi : i.val < 2 := i.isLt; have hj : j.val < 2 := j.isLt
    interval_cases i.val <;> interval_cases j.val <;> rfl
  refine connected_of_horiz_interval π.parkOf k k 0 2 (by decide) (le_refl _) fun ⟨i, j⟩ ↦ ?_
  refine ⟨fun h ↦ ⟨Fin.ext ((hpark i j).symm.trans (congrArg Fin.val h)), Nat.zero_le _, j.isLt⟩,
    fun ⟨h, _, _⟩ ↦ Fin.ext ((hpark i j).trans (congrArg Fin.val h))⟩

/-- Contiguity of the horizontal-stripe `4c × 4r` puzzle `emptySatParksInstance c r`. -/
lemma emptySatParksInstance_isContiguous {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    ((emptySatParksInstance c r).toPuzzle c r (by
      refine ⟨by dsimp [emptySatParksInstance]; omega, by dsimp [emptySatParksInstance]; omega,
        ?_, ?_⟩
      · simp [emptySatParksInstance, List.length_flatMap]
      · intro k hk
        simp only [emptySatParksInstance, List.mem_flatMap, List.mem_range, List.mem_map] at hk
        rcases hk with ⟨i, hi, _, _, rfl⟩; exact hi)).IsContiguous := by
  let π := (emptySatParksInstance c r).toPuzzle c r (by
    refine ⟨by simp only [emptySatParksInstance_eq]; omega,
      by simp only [emptySatParksInstance_eq]; omega,
      ?_, ?_⟩
    · simp [emptySatParksInstance_eq, List.length_flatMap]
    · intro k hk
      simp only [emptySatParksInstance_eq, List.mem_flatMap, List.mem_range, List.mem_map] at hk
      rcases hk with ⟨i, hi, _, _, rfl⟩; exact hi)
  rw [ParksPuzzle.isContiguous_iff]
  intro k
  refine connected_of_horiz_interval π.parkOf k k 0 (4 * r) (by omega) (le_refl _)
    fun ⟨i, j⟩ ↦ ?_
  have hget : ((emptySatParksInstance c r).colors).getD (i.val * (4 * r) + j.val) 0 = i.val := by
    change ((List.range (4 * c)).flatMap fun i' ↦ (List.range (4 * r)).map fun _ ↦ i').getD
      (i.val * (4 * r) + j.val) 0 = i.val
    have hi' : i.val < 4 * c := i.isLt
    have hj' : j.val < 4 * r := j.isLt
    rw [getD_flatMap_range_uniform (K := 4 * r) _ (fun _ _ ↦ by simp) hi' hj']
    rw [List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_map]
  have hpark : (π.parkOf (i, j)).val = i.val := by
    change ((emptySatParksInstance c r).colors).getD (i.val * (4 * r) + j.val) 0 = i.val
    exact hget
  refine ⟨fun h ↦ ⟨Fin.ext (hpark.symm.trans (congrArg Fin.val h)), Nat.zero_le _, j.isLt⟩,
    fun ⟨h, _, _⟩ ↦ Fin.ext (hpark.trans (congrArg Fin.val h))⟩

end Papers.arxiv_2411_02251
