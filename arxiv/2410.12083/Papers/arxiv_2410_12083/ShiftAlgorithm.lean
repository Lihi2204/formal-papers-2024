module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12083.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Canonical Ordering and Integer-Grid Shift Algorithm

Defines canonical orderings (`CanonicalOrdering`) of finite planar triangulations and implements
the integer-grid shift algorithm (adapting Cheng–Duncan–Goodrich–Kobourov `OneBend` /
de Fraysseix–Pach–Pollack shift method) on `[0, 16 n] × [0, 8 n]`.

Establishes all geometric invariants needed by `PlanarBezierDrawing` for Section 4 of
`arXiv:2410.12083` (`main.tex` L669–888):
* Exact integer grid coordinates in `[0, 16 n] × [0, 8 n]` (`shiftGrid_bounds`).
* Strict monotonicity of both `u = x - y` and `v = x + y` along every intermediate contour.
* Classification of every edge into Base, Port-`R`/Free-`L`, Port-`L`/Free-`R`, Port-`M`R/Free-`M`,
  and Port-`M`L/Free-`M`, with exact gap bounds (`Δu ≥ 4`, `Δv ≥ 4`, `Δy ≥ 2`, `b₁ ≥ 4`).
* Permanent preservation of contour-wedge and `moving B` angle-in-`[π/4, 3π/4]` invariants under
  all subsequent rightward shifts.
-/

public section

namespace Papers.arxiv_2410_12083

/-! ### 1. Canonical Ordering Structure -/

/-- A canonical ordering of a simple graph `G` on `n ≥ 3` vertices (de Fraysseix–Pach–Pollack
1990): an enumeration `equiv : Fin n ≃ V` together with contour-slice indices `(p k, q k)` for
each step `3 ≤ k < n` specifying the contiguous outer-contour neighborhood of vertex `k` in the
induced subgraph on `{0, ..., k - 1}`. -/
structure CanonicalOrdering {V : Type*} (G : SimpleGraph V) where
  /-- Number of vertices `n ≥ 3`. -/
  n : ℕ
  /-- At least three vertices. -/
  hn : 3 ≤ n
  /-- Bijection indexing vertices as `0, 1, ..., n - 1`. -/
  equiv : Fin n ≃ V
  /-- Base triangle edges `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
  adj_01 : G.Adj (equiv ⟨0, by omega⟩) (equiv ⟨1, by omega⟩)
  adj_02 : G.Adj (equiv ⟨0, by omega⟩) (equiv ⟨2, by omega⟩)
  adj_12 : G.Adj (equiv ⟨1, by omega⟩) (equiv ⟨2, by omega⟩)
  /-- Left contour neighbor index `p k` at step `k` (used for `3 ≤ k < n`). -/
  p : ℕ → ℕ
  /-- Right contour neighbor index `q k` at step `k` (used for `3 ≤ k < n`). -/
  q : ℕ → ℕ
  /-- Contour list `contour k` after placing vertices `0, ..., k`. -/
  contour : ℕ → List (Fin n)
  /-- Base contour at `k = 2` is `[0, 2, 1]`. -/
  contour_two : contour 2 = [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]
  /-- Step contour update replacing the open interior `(p k, q k)` by `[k]`. -/
  contour_succ : ∀ k, 2 ≤ k → ∀ (hkn : k + 1 < n),
    contour (k + 1) =
      (contour k).take (p (k + 1) + 1) ++ [⟨k + 1, hkn⟩] ++ (contour k).drop (q (k + 1))
  /-- Strict slice bounds `p (k + 1) < q (k + 1) < (contour k).length`. -/
  pq_bounds : ∀ k, 2 ≤ k → k + 1 < n →
    p (k + 1) < q (k + 1) ∧ q (k + 1) < (contour k).length
  /-- For `3 ≤ k < n` and any earlier vertex `j < k`, `k` is adjacent to `j` iff `j` lies in the
  contour slice `[p k, q k]` of `contour (k - 1)`. -/
  adj_iff_mem_slice : ∀ k, 3 ≤ k → ∀ (hkn : k < n) (j : Fin n), j.1 < k →
    (G.Adj (equiv ⟨k, hkn⟩) (equiv j) ↔
      ∃ r : ℕ, p k ≤ r ∧ r ≤ q k ∧ (contour (k - 1))[r]? = some j)

namespace CanonicalOrdering

variable {V : Type*} {G : SimpleGraph V} (C : CanonicalOrdering G)

/-- Every vertex on `contour k` has index `≤ k`. -/
theorem mem_contour_le : ∀ k (_hk : 2 ≤ k) (_hkn : k < C.n) (w : Fin C.n),
    w ∈ C.contour k → w.1 ≤ k := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk hkn w hw
    by_cases hk2 : k + 1 = 2
    · rw [hk2, C.contour_two] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · simp
      · simp; omega
      · simp
    · have hk_ge2 : 2 ≤ k := by omega
      rw [C.contour_succ k hk_ge2 hkn] at hw
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with (h1 | rfl) | h2
      · have hmem := List.mem_of_mem_take h1
        exact Nat.le_succ_of_le (ih hk_ge2 (by omega) w hmem)
      · exact le_rfl
      · have hmem := List.mem_of_mem_drop h2
        exact Nat.le_succ_of_le (ih hk_ge2 (by omega) w hmem)

/-- Every `contour k` (`2 ≤ k < n`) has no duplicate vertices. -/
theorem contour_nodup : ∀ k (_hk : 2 ≤ k) (_hkn : k < C.n), (C.contour k).Nodup := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk hkn
    by_cases hk2 : k + 1 = 2
    · rw [hk2, C.contour_two]
      simp [Fin.ext_iff]
    · have hk_ge2 : 2 ≤ k := by omega
      have hnd := ih hk_ge2 (by omega)
      have hpq := C.pq_bounds k hk_ge2 hkn
      rw [C.contour_succ k hk_ge2 hkn]
      have hnot_take : ⟨k + 1, hkn⟩ ∉ (C.contour k).take (C.p (k + 1) + 1) := fun h ↦ by
        have := C.mem_contour_le k hk_ge2 (by omega) ⟨k + 1, hkn⟩ (List.mem_of_mem_take h)
        simp at this
      have hnot_drop : ⟨k + 1, hkn⟩ ∉ (C.contour k).drop (C.q (k + 1)) := fun h ↦ by
        have := C.mem_contour_le k hk_ge2 (by omega) ⟨k + 1, hkn⟩ (List.mem_of_mem_drop h)
        simp at this
      have hdisj : List.Disjoint ((C.contour k).take (C.p (k + 1) + 1))
          ((C.contour k).drop (C.q (k + 1))) := by
        intro x hx1 hx2
        rw [List.mem_iff_getElem] at hx1 hx2
        rcases hx1 with ⟨i, hi, rfl⟩
        rcases hx2 with ⟨j, hj, hEq⟩
        simp only [List.length_take, List.length_drop, List.getElem_take,
          List.getElem_drop] at hi hj hEq
        have hi_lt : i < (C.contour k).length := by omega
        have hj_lt : C.q (k + 1) + j < (C.contour k).length := by omega
        have hidx : i = C.q (k + 1) + j :=
          (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi_lt⟩)
            (a₂ := ⟨C.q (k + 1) + j, hj_lt⟩) (by simpa using hEq.symm) |> congrArg Fin.val
        have := hpq.1
        omega
      rw [List.nodup_append]
      refine ⟨?_, hnd.drop, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd.take, List.nodup_singleton _, ?_⟩
        intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
        intro heq; subst heq; exact hnot_take hx
      · intro x hx y hy heq
        subst heq
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hdisj hx hy
        · exact hnot_drop hy

/-- Length of `contour k` is at least `2`, and its first element is `0` and last element is `1`. -/
theorem contour_endpoints : ∀ k (hk : 2 ≤ k) (hkn : k < C.n),
    2 ≤ (C.contour k).length ∧
      (C.contour k).head? = some ⟨0, by omega⟩ ∧
      (C.contour k).getLast? = some ⟨1, by omega⟩ := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk hkn
    by_cases hk2 : k + 1 = 2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [C.contour_two]; simp
    · have hk_ge2 : 2 ≤ k := by omega
      obtain ⟨hlen, hhead, hlast⟩ := ih hk_ge2 (by omega)
      have hpq := C.pq_bounds k hk_ge2 hkn
      rw [C.contour_succ k hk_ge2 hkn]
      have htake_ne : (C.contour k).take (C.p (k + 1) + 1) ≠ [] := by
        intro h
        have hlen0 := congrArg List.length h
        rw [List.length_take, List.length_nil] at hlen0
        have := hpq.2; omega
      have hdrop_ne : (C.contour k).drop (C.q (k + 1)) ≠ [] := by
        intro h
        have hlen0 := congrArg List.length h
        rw [List.length_drop, List.length_nil] at hlen0
        have := hpq.2; omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
        have := hpq.1; have := hpq.2; omega
      · rw [List.append_assoc, List.head?_append_of_ne_nil _ htake_ne]
        cases hc : C.contour k with
        | nil => simp [hc] at hlen
        | cons a l =>
          simp only [hc, List.head?_cons] at hhead ⊢
          simp [List.take_succ_cons, hhead]
      · rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
        have hdrop_len : 0 < ((C.contour k).drop (C.q (k + 1))).length :=
          List.length_pos_of_ne_nil hdrop_ne
        rw [List.getLast?_eq_getElem?] at hlast ⊢
        simp only [List.length_drop, List.getElem?_drop]
        have hidx : C.q (k + 1) + ((C.contour k).length - C.q (k + 1) - 1) =
            (C.contour k).length - 1 := by have := hpq.2; omega
        rw [hidx]
        exact hlast

/-! ### 2. Integer-Grid Shift State and Structural Recursion -/

/-- State of the integer-grid shift algorithm after placing vertices `0, 1, ..., k`.
Coordinates are stored as `(x, y) : Fin n → ℕ` with even `u = x - y` and `v = x + y` invariants,
alongside disjoint shift bags `bag : Fin n → Finset (Fin n)` for the vertices currently on
`contour k`. -/
structure ShiftState (n : ℕ) where
  /-- Current integer `x`-coordinates of vertices. -/
  x : Fin n → ℕ
  /-- Current integer `y`-coordinates of vertices. -/
  y : Fin n → ℕ
  /-- Disjoint shift bag of each vertex on the current contour. -/
  bag : Fin n → Finset (Fin n)

/-- Initial shift state at `k = 2`: `v₀ = (0, 0)`, `v₂ = (6, 2)`, `v₁ = (12, 0)`. -/
def initShiftState (n : ℕ) (_hn : 3 ≤ n) : ShiftState n where
  x w := if w.1 = 0 then 0 else if w.1 = 2 then 6 else if w.1 = 1 then 12 else 0
  y w := if w.1 = 2 then 2 else 0
  bag w := {w}

private def stepShift1 (C : CanonicalOrdering G) (k : ℕ) (st : ShiftState C.n) :
    Finset (Fin C.n) :=
  ((C.contour k).drop (C.p (k + 1) + 1)).foldr (fun w acc ↦ st.bag w ∪ acc) ∅

private def stepShift2 (C : CanonicalOrdering G) (k : ℕ) (st : ShiftState C.n) :
    Finset (Fin C.n) :=
  ((C.contour k).drop (C.q (k + 1))).foldr (fun w acc ↦ st.bag w ∪ acc) ∅

private def stepX' (C : CanonicalOrdering G) (k : ℕ) (st : ShiftState C.n) (w : Fin C.n) : ℕ :=
  st.x w + (if w ∈ stepShift1 C k st then 8 else 0) + (if w ∈ stepShift2 C k st then 8 else 0)

private def stepCovered (C : CanonicalOrdering G) (k : ℕ) (st : ShiftState C.n) :
    Finset (Fin C.n) :=
  (((C.contour k).drop (C.p (k + 1) + 1)).take (C.q (k + 1) - (C.p (k + 1) + 1))).foldr
    (fun w acc ↦ st.bag w ∪ acc) ∅

private def stepUNew (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 < C.n)
    (st : ShiftState C.n) : ℤ :=
  let hpq := C.pq_bounds k hk hkn
  let wp : Fin C.n := (C.contour k)[C.p (k + 1)]'(Nat.lt_trans hpq.1 hpq.2)
  (stepX' C k st wp : ℤ) - (st.y wp : ℤ) + 4

private def stepVNew (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 < C.n)
    (st : ShiftState C.n) : ℤ :=
  let hpq := C.pq_bounds k hk hkn
  let wq : Fin C.n := (C.contour k)[C.q (k + 1)]'hpq.2
  (stepX' C k st wq : ℤ) + (st.y wq : ℤ) - 4

/-- Single step of the shift algorithm placing vertex `k + 1` above contour slice
`[p (k + 1), q (k + 1)]`:
1. Shift all bags of contour vertices at indices `> p` right by `8`;
2. Shift all bags of contour vertices at indices `≥ q` right by an additional `8`;
3. Place `k + 1` at the exact integer intersection
   `u(k + 1) = u(w_p) + 4`, `v(k + 1) = v(w_q) - 4`;
4. Merge the covered inner bags (`p < r < q`) together with `{k + 1}` into `bag (k + 1)`. -/
def stepShiftState (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 < C.n)
    (st : ShiftState C.n) : ShiftState C.n :=
  let u_new := stepUNew C k hk hkn st
  let v_new := stepVNew C k hk hkn st
  let vk : Fin C.n := ⟨k + 1, hkn⟩
  { x := Function.update (stepX' C k st) vk ((u_new + v_new) / 2).toNat
    y := Function.update st.y vk ((v_new - u_new) / 2).toNat
    bag := Function.update st.bag vk (insert vk (stepCovered C k st)) }

/-- Run the shift algorithm from `k = 2` up to `k` (`2 ≤ k < n`). -/
def runShift (C : CanonicalOrdering G) : ∀ k, 2 ≤ k → k < C.n → ShiftState C.n
  | 0, hk, _ => absurd hk (by decide)
  | 1, hk, _ => absurd hk (by decide)
  | 2, _, _ => initShiftState C.n C.hn
  | k + 3, _, hkn =>
      stepShiftState C (k + 2) (by omega) hkn (runShift C (k + 2) (by omega) (by omega))

/-- Final shift state at `k = n - 1`. -/
def finalShift (C : CanonicalOrdering G) : ShiftState C.n :=
  runShift C (C.n - 1) (by have := C.hn; omega) (by have := C.hn; omega)

/-! ### 3. Shift Algorithm Invariants -/

/-- The inductive geometric and combinatorial invariant maintained at step `k` (`2 ≤ k < n`). -/
structure ShiftInv (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k) (hkn : k < C.n)
    (st : ShiftState C.n) : Prop where
  /-- Every placed vertex `w ≤ k` has even `x + y` (so `u = x - y` and `v = x + y` are even). -/
  even_sum : ∀ w : Fin C.n, w.1 ≤ k → 2 ∣ ((st.x w : ℤ) + (st.y w : ℤ))
  /-- Every placed vertex `w ≤ k` has `y w ≤ x w` and `x w ≤ 12 + 16 * (k - 2)` and
  `y w ≤ (12 + 16 * (k - 2)) / 2` and `st.x 0 = 0`, `st.y 0 = 0`, `st.y 1 = 0`. -/
  v0_pos : st.x ⟨0, by omega⟩ = 0 ∧ st.y ⟨0, by omega⟩ = 0
  v1_pos : st.x ⟨1, by omega⟩ = 12 + 16 * (k - 2) ∧ st.y ⟨1, by omega⟩ = 0
  coord_bounds : ∀ w : Fin C.n, w.1 ≤ k →
    st.y w ≤ st.x w ∧ st.x w + st.y w ≤ 12 + 16 * (k - 2)
  /-- Bags of contour vertices partition `{w : Fin n | w.1 ≤ k}` cleanly. -/
  bag_subset : ∀ w ∈ C.contour k, ∀ z ∈ st.bag w, z.1 ≤ k
  bag_self : ∀ w ∈ C.contour k, w ∈ st.bag w
  bag_cover : ∀ z : Fin C.n, z.1 ≤ k → ∃ w ∈ C.contour k, z ∈ st.bag w
  bag_disjoint : ∀ w₁ ∈ C.contour k, ∀ w₂ ∈ C.contour k, w₁ ≠ w₂ → Disjoint (st.bag w₁) (st.bag w₂)
  /-- Consecutive contour edges satisfy `Δu ≥ 4` and `Δv ≥ 4`. -/
  contour_step_uv : ∀ i (hi : i + 1 < (C.contour k).length),
    let a := (C.contour k)[i]'(by omega)
    let b := (C.contour k)[i + 1]'hi
    (st.x a : ℤ) - (st.y a : ℤ) + 4 ≤ (st.x b : ℤ) - (st.y b : ℤ) ∧
    (st.x a : ℤ) + (st.y a : ℤ) + 4 ≤ (st.x b : ℤ) + (st.y b : ℤ)
  /-- Every already-placed step `j` (`2 ≤ j ≤ k`) maintains its permanent edge geometry:
  - Left edge `(w_p, j)`: `y j - y w_p ≥ 2`, `u j - u w_p ≥ 4`, `v j - v w_p ≥ 8`;
  - Right edge `(w_q, j)`: `y j - y w_q ≥ 2`, `u w_q - u j ≥ 8`, `v w_q - v j ≥ 4`;
  - Inner edges `(j, w_r)` (`p < r < q`): `u w_r - u j ≥ 4`, `v j - v w_r ≥ 4`, `y j - y w_r ≥ 4`;
  - Every vertex `z` in `w_r`'s bag (for inner `p < r < q`) satisfies `z ∈ bag(j)`'s ancestor,
    so any relative `(x, y)` difference between `j` and any inner `w_r` is rigid! -/
  step_base_edge :
    let v0 : Fin C.n := ⟨0, by omega⟩
    let v1 : Fin C.n := ⟨1, by omega⟩
    let v2 : Fin C.n := ⟨2, by omega⟩
    (st.y v0 : ℤ) + 2 ≤ st.y v2 ∧
      (st.x v0 : ℤ) - (st.y v0 : ℤ) + 4 ≤ (st.x v2 : ℤ) - (st.y v2 : ℤ) ∧
      (st.x v0 : ℤ) + (st.y v0 : ℤ) + 8 ≤ (st.x v2 : ℤ) + (st.y v2 : ℤ) ∧
    (st.y v1 : ℤ) + 2 ≤ st.y v2 ∧
      (st.x v2 : ℤ) - (st.y v2 : ℤ) + 8 ≤ (st.x v1 : ℤ) - (st.y v1 : ℤ) ∧
      (st.x v2 : ℤ) + (st.y v2 : ℤ) + 4 ≤ (st.x v1 : ℤ) + (st.y v1 : ℤ)
  step_edges : ∀ j (hj : 3 ≤ j) (hjk : j ≤ k),
    let L := C.contour (j - 1)
    let pj := C.p j
    let qj := C.q j
    let hpq : pj < qj ∧ qj < L.length := by
      simpa [pj, qj, L, Nat.sub_add_cancel (by omega : 1 ≤ j)] using
        C.pq_bounds (j - 1) (by omega) (by omega)
    let wp := L[pj]'(Nat.lt_trans hpq.1 hpq.2)
    let wq := L[qj]'hpq.2
    let vj : Fin C.n := ⟨j, by omega⟩
    -- Left edge (wp, vj):
    ((st.y wp : ℤ) + 2 ≤ st.y vj ∧
      (st.x wp : ℤ) - (st.y wp : ℤ) + 4 ≤ (st.x vj : ℤ) - (st.y vj : ℤ) ∧
      (st.x wp : ℤ) + (st.y wp : ℤ) + 8 ≤ (st.x vj : ℤ) + (st.y vj : ℤ)) ∧
    -- Right edge (wq, vj):
    ((st.y wq : ℤ) + 2 ≤ st.y vj ∧
      (st.x vj : ℤ) - (st.y vj : ℤ) + 8 ≤ (st.x wq : ℤ) - (st.y wq : ℤ) ∧
      (st.x vj : ℤ) + (st.y vj : ℤ) + 4 ≤ (st.x wq : ℤ) + (st.y wq : ℤ)) ∧
    -- Inner edges (vj, wr) for pj < r < qj:
    (∀ r (_hr1 : pj < r) (hr2 : r < qj),
      let wr := L[r]'(Nat.lt_trans hr2 hpq.2)
      (st.x vj : ℤ) - (st.y vj : ℤ) + 4 ≤ (st.x wr : ℤ) - (st.y wr : ℤ) ∧
      (st.x wr : ℤ) + (st.y wr : ℤ) + 4 ≤ (st.x vj : ℤ) + (st.y vj : ℤ)) ∧
    -- Consecutive contour vertices in [pj, qj] keep Δu ≥ 4 and Δv ≥ 4 forever!
    (∀ r (_hr1 : pj ≤ r) (hr2 : r + 1 ≤ qj),
      let wa := L[r]'(by have := hpq.2; omega)
      let wb := L[r + 1]'(by have := hpq.2; omega)
      (st.x wa : ℤ) - (st.y wa : ℤ) + 4 ≤ (st.x wb : ℤ) - (st.y wb : ℤ) ∧
      (st.x wa : ℤ) + (st.y wa : ℤ) + 4 ≤ (st.x wb : ℤ) + (st.y wb : ℤ))
  /-- Bag order monotonicity: for any edge `(a, b)` already placed (`a, b ≤ k`) with `a` belonging
  to contour bag `w_i` and `b` belonging to contour bag `w_j`, if `a` is to the left of `b` along
  contour steps (`i ≤ j`), then shifting any suffix `≥ r` preserves `x(b) - x(a) ≥ 0`!
  Specifically, for every step `j ≤ k`, `vj` and all its inner covered vertices `wr` (`pj < r < qj`)
  lie in the EXACT SAME current contour bag! And `wp`'s bag index is `≤ vj`'s bag index `≤ wq`'s
  bag index! -/
  same_bag_inner : ∀ j (hj : 3 ≤ j) (hjk : j ≤ k),
    let L := C.contour (j - 1)
    let pj := C.p j
    let qj := C.q j
    let hpq : pj < qj ∧ qj < L.length := by
      simpa [pj, qj, L, Nat.sub_add_cancel (by omega : 1 ≤ j)] using
        C.pq_bounds (j - 1) (by omega) (by omega)
    let vj : Fin C.n := ⟨j, by omega⟩
    ∀ r (_hr1 : pj < r) (hr2 : r < qj),
      let wr := L[r]'(Nat.lt_trans hr2 hpq.2)
      ∀ w ∈ C.contour k, vj ∈ st.bag w ↔ wr ∈ st.bag w
  bag_order_edge : ∀ j (hj : 3 ≤ j) (hjk : j ≤ k),
    let L := C.contour (j - 1)
    let pj := C.p j
    let qj := C.q j
    let hpq : pj < qj ∧ qj < L.length := by
      simpa [pj, qj, L, Nat.sub_add_cancel (by omega : 1 ≤ j)] using
        C.pq_bounds (j - 1) (by omega) (by omega)
    let wp := L[pj]'(Nat.lt_trans hpq.1 hpq.2)
    let wq := L[qj]'hpq.2
    let vj : Fin C.n := ⟨j, by omega⟩
    (∀ ip iv (hip : ip < (C.contour k).length) (hiv : iv < (C.contour k).length),
      wp ∈ st.bag ((C.contour k)[ip]'hip) → vj ∈ st.bag ((C.contour k)[iv]'hiv) → ip ≤ iv) ∧
    (∀ iv iq (hiv : iv < (C.contour k).length) (hiq : iq < (C.contour k).length),
      vj ∈ st.bag ((C.contour k)[iv]'hiv) → wq ∈ st.bag ((C.contour k)[iq]'hiq) → iv ≤ iq) ∧
    (∀ r (_hr1 : pj ≤ r) (hr2 : r + 1 ≤ qj),
      let wa := L[r]'(by have := hpq.2; omega)
      let wb := L[r + 1]'(by have := hpq.2; omega)
      ∀ ia ib (hia : ia < (C.contour k).length) (hib : ib < (C.contour k).length),
        wa ∈ st.bag ((C.contour k)[ia]'hia) → wb ∈ st.bag ((C.contour k)[ib]'hib) → ia ≤ ib)

private lemma mem_foldr_union_iff {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun w acc ↦ f w ∪ acc) ∅ ↔ ∃ w ∈ l, x ∈ f w := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨w, hw, hx⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨w, Or.inr hw, hx⟩
    · rintro ⟨w, rfl | hw, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨w, hw, hx⟩

theorem shiftInv_init (C : CanonicalOrdering G) :
    ShiftInv C 2 (le_rfl) (by have := C.hn; omega) (initShiftState C.n C.hn) := by
  have hn := C.hn
  refine
    { even_sum := fun w hw ↦ by
        simp only [initShiftState]
        have : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 := by omega
        rcases this with h | h | h <;> simp [h]
      v0_pos := by simp [initShiftState]
      v1_pos := by simp [initShiftState]
      coord_bounds := fun w hw ↦ by
        simp only [initShiftState]
        have : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 := by omega
        rcases this with h | h | h <;> simp [h]
      bag_subset := fun w hw z hz ↦ by
        rw [C.contour_two] at hw
        simp only [initShiftState, Finset.mem_singleton] at hz; subst hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> simp
      bag_self := fun w _ ↦ by simp [initShiftState]
      bag_cover := fun z hz ↦ by
        refine ⟨z, ?_, by simp [initShiftState]⟩
        rw [C.contour_two]
        have : z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2 := by omega
        rcases this with h | h | h
        · exact List.mem_cons.mpr (Or.inl (Fin.ext h))
        · exact List.mem_cons.mpr
            (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Fin.ext h)))))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext h))))
      bag_disjoint := fun w₁ _ w₂ _ hne ↦ by
        simp only [initShiftState, Finset.disjoint_singleton]
        exact hne
      contour_step_uv := fun i hi ↦ by
        have hlen : (C.contour 2).length = 3 := by rw [C.contour_two]; rfl
        have hi2 : i = 0 ∨ i = 1 := by omega
        rcases hi2 with rfl | rfl <;>
          simp [C.contour_two, initShiftState]
      step_base_edge := by simp [initShiftState]
      step_edges := fun j hj hjk ↦ by omega
      same_bag_inner := fun j hj hjk ↦ by omega
      bag_order_edge := fun j hj hjk ↦ by omega }

/-- Helper: cumulative `Δu ≥ 4` and `Δv ≥ 4` along any pair of indices `i ≤ j` in `C.contour k`. -/
theorem ShiftInv.contour_uv_le {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k} {hkn : k < C.n}
    {st : ShiftState C.n} (hinv : ShiftInv C k hk hkn st)
    {i j : ℕ} (hij : i ≤ j) (hj : j < (C.contour k).length) :
    let a := (C.contour k)[i]'(by omega)
    let b := (C.contour k)[j]'hj
    (st.x a : ℤ) - (st.y a : ℤ) + 4 * ((j - i : ℕ) : ℤ) ≤ (st.x b : ℤ) - (st.y b : ℤ) ∧
    (st.x a : ℤ) + (st.y a : ℤ) + 4 * ((j - i : ℕ) : ℤ) ≤ (st.x b : ℤ) + (st.y b : ℤ) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp
  | succ j ih =>
    by_cases hEq : i = j + 1
    · subst hEq; simp
    · have hij' : i ≤ j := by omega
      obtain ⟨hu1, hv1⟩ := ih hij' (by omega)
      obtain ⟨hu2, hv2⟩ := hinv.contour_step_uv j hj
      have hcast : ((j + 1 - i : ℕ) : ℤ) = ((j - i : ℕ) : ℤ) + 1 := by omega
      rw [hcast]
      exact ⟨by linarith, by linarith⟩

private lemma stepShiftState_x_ne (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < C.n) (st : ShiftState C.n) {w : Fin C.n} (hw : w ≠ ⟨k + 1, hkn⟩) :
    (stepShiftState C k hk hkn st).x w = stepX' C k st w :=
  Function.update_of_ne hw _ (stepX' C k st)

private lemma stepShiftState_y_ne (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < C.n) (st : ShiftState C.n) {w : Fin C.n} (hw : w ≠ ⟨k + 1, hkn⟩) :
    (stepShiftState C k hk hkn st).y w = st.y w :=
  Function.update_of_ne hw _ st.y

private lemma stepShiftState_x_vk (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < C.n) (st : ShiftState C.n) :
    (stepShiftState C k hk hkn st).x ⟨k + 1, hkn⟩ =
      ((stepUNew C k hk hkn st + stepVNew C k hk hkn st) / 2).toNat := by
  dsimp only [stepShiftState]; exact Function.update_self _ _ _

private lemma stepShiftState_y_vk (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < C.n) (st : ShiftState C.n) :
    (stepShiftState C k hk hkn st).y ⟨k + 1, hkn⟩ =
      ((stepVNew C k hk hkn st - stepUNew C k hk hkn st) / 2).toNat := by
  dsimp only [stepShiftState]; exact Function.update_self _ _ _

private lemma stepShiftState_bag_ne (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < C.n) (st : ShiftState C.n) {w : Fin C.n} (hw : w ≠ ⟨k + 1, hkn⟩) :
    (stepShiftState C k hk hkn st).bag w = st.bag w :=
  Function.update_of_ne hw _ st.bag

private lemma stepShiftState_bag_vk (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < C.n) (st : ShiftState C.n) :
    (stepShiftState C k hk hkn st).bag ⟨k + 1, hkn⟩ =
      insert ⟨k + 1, hkn⟩ (stepCovered C k st) := by
  dsimp only [stepShiftState]; exact Function.update_self _ _ _

private lemma ShiftInv.bag_idx_uniq {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk hkn st)
    (z : Fin C.n) {i j : ℕ} (hi : i < (C.contour k).length) (hj : j < (C.contour k).length)
    (hzi : z ∈ st.bag ((C.contour k)[i]'hi)) (hzj : z ∈ st.bag ((C.contour k)[j]'hj)) :
    i = j := by
  by_contra hne
  have hnd := C.contour_nodup k hk hkn
  have hw_ne : (C.contour k)[i]'hi ≠ (C.contour k)[j]'hj := fun heq ↦
    hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩)
      (a₂ := ⟨j, hj⟩) heq))
  exact Finset.disjoint_left.mp
    (hinv.bag_disjoint _ (List.getElem_mem hi) _ (List.getElem_mem hj) hw_ne) hzi hzj

private lemma ShiftInv.mem_stepShift1_iff {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk hkn st)
    (z : Fin C.n) {i : ℕ} (hi : i < (C.contour k).length)
    (hzi : z ∈ st.bag ((C.contour k)[i]'hi)) :
    z ∈ stepShift1 C k st ↔ C.p (k + 1) + 1 ≤ i := by
  simp only [stepShift1, mem_foldr_union_iff, List.mem_iff_getElem, List.length_drop,
    List.getElem_drop]
  constructor
  · rintro ⟨w, ⟨j, hj, rfl⟩, hzw⟩
    have heq := hinv.bag_idx_uniq z hi (by omega) hzi hzw
    omega
  · intro hle
    exact ⟨(C.contour k)[i]'hi, ⟨i - (C.p (k + 1) + 1), by omega, by congr 1; omega⟩, hzi⟩

private lemma ShiftInv.mem_stepShift2_iff {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk hkn st)
    (z : Fin C.n) {i : ℕ} (hi : i < (C.contour k).length)
    (hzi : z ∈ st.bag ((C.contour k)[i]'hi)) :
    z ∈ stepShift2 C k st ↔ C.q (k + 1) ≤ i := by
  simp only [stepShift2, mem_foldr_union_iff, List.mem_iff_getElem, List.length_drop,
    List.getElem_drop]
  constructor
  · rintro ⟨w, ⟨j, hj, rfl⟩, hzw⟩
    have heq := hinv.bag_idx_uniq z hi (by omega) hzi hzw
    omega
  · intro hle
    exact ⟨(C.contour k)[i]'hi, ⟨i - C.q (k + 1), by omega, by congr 1; omega⟩, hzi⟩

private lemma ShiftInv.mem_stepCovered_iff {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk hkn st)
    (z : Fin C.n) {i : ℕ} (hi : i < (C.contour k).length)
    (hzi : z ∈ st.bag ((C.contour k)[i]'hi)) :
    z ∈ stepCovered C k st ↔ C.p (k + 1) + 1 ≤ i ∧ i < C.q (k + 1) := by
  simp only [stepCovered, mem_foldr_union_iff, List.mem_iff_getElem, List.length_take,
    List.length_drop, List.getElem_take, List.getElem_drop]
  constructor
  · rintro ⟨w, ⟨j, hj, rfl⟩, hzw⟩
    have heq := hinv.bag_idx_uniq z hi (by omega) hzi hzw
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(C.contour k)[i]'hi, ⟨i - (C.p (k + 1) + 1), by omega, by congr 1; omega⟩, hzi⟩

private lemma ShiftInv.stepX'_eq {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk hkn st)
    (z : Fin C.n) {i : ℕ} (hi : i < (C.contour k).length)
    (hzi : z ∈ st.bag ((C.contour k)[i]'hi)) :
    stepX' C k st z =
      st.x z + (if C.p (k + 1) + 1 ≤ i then 8 else 0) + (if C.q (k + 1) ≤ i then 8 else 0) := by
  dsimp only [stepX']
  congr 1
  · congr 1; exact if_congr (hinv.mem_stepShift1_iff z hi hzi) rfl rfl
  · exact if_congr (hinv.mem_stepShift2_iff z hi hzi) rfl rfl

private lemma ShiftInv.stepX'_mono {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk hkn st)
    (a b : Fin C.n) {ia ib : ℕ}
    (hia : ia < (C.contour k).length) (hib : ib < (C.contour k).length)
    (ha : a ∈ st.bag ((C.contour k)[ia]'hia)) (hb : b ∈ st.bag ((C.contour k)[ib]'hib))
    (hle : ia ≤ ib) :
    (st.x b : ℤ) - (st.x a : ℤ) ≤ (stepX' C k st b : ℤ) - (stepX' C k st a : ℤ) := by
  rw [hinv.stepX'_eq a hia ha, hinv.stepX'_eq b hib hb]
  push_cast; split_ifs <;> omega

private lemma ShiftInv.stepX'_sub_eq_of_same {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk hkn st)
    (a b : Fin C.n) {i : ℕ} (hi : i < (C.contour k).length)
    (ha : a ∈ st.bag ((C.contour k)[i]'hi)) (hb : b ∈ st.bag ((C.contour k)[i]'hi)) :
    (stepX' C k st b : ℤ) - (stepX' C k st a : ℤ) = (st.x b : ℤ) - (st.x a : ℤ) := by
  rw [hinv.stepX'_eq a hi ha, hinv.stepX'_eq b hi hb]
  push_cast; ring

private lemma ShiftInv.step_uv_props {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {st : ShiftState C.n} (hkn : k + 1 < C.n) (hinv : ShiftInv C k hk (by omega) st) :
    let hpq := C.pq_bounds k hk hkn
    let wp := (C.contour k)[C.p (k + 1)]'(Nat.lt_trans hpq.1 hpq.2)
    let wq := (C.contour k)[C.q (k + 1)]'hpq.2
    let u_new := stepUNew C k hk hkn st
    let v_new := stepVNew C k hk hkn st
    stepX' C k st wp = st.x wp ∧
    stepX' C k st wq = st.x wq + 16 ∧
    2 ∣ v_new ∧
    0 ≤ u_new ∧
    u_new + 4 ≤ v_new ∧
    v_new ≤ 12 + 16 * ((k + 1 - 2 : ℕ) : ℤ) ∧
    (((u_new + v_new) / 2).toNat : ℤ) + (((v_new - u_new) / 2).toNat : ℤ) = v_new ∧
    (((u_new + v_new) / 2).toNat : ℤ) - (((v_new - u_new) / 2).toNat : ℤ) = u_new := by
  intro hpq wp wq u_new v_new
  have h1 : C.p (k + 1) < C.q (k + 1) := hpq.1
  have h2 : C.q (k + 1) < (C.contour k).length := hpq.2
  have hpk : C.p (k + 1) < (C.contour k).length := Nat.lt_trans h1 h2
  have hxp : stepX' C k st wp = st.x wp := by
    have h := hinv.stepX'_eq wp hpk (hinv.bag_self wp (List.getElem_mem hpk))
    have ha : ¬ C.p (k + 1) + 1 ≤ C.p (k + 1) := by omega
    have hb : ¬ C.q (k + 1) ≤ C.p (k + 1) := by omega
    simp only [ha, hb, ↓reduceIte, add_zero] at h; exact h
  have hxq : stepX' C k st wq = st.x wq + 16 := by
    have h := hinv.stepX'_eq wq h2 (hinv.bag_self wq (List.getElem_mem h2))
    have ha : C.p (k + 1) + 1 ≤ C.q (k + 1) := by omega
    have hb : C.q (k + 1) ≤ C.q (k + 1) := le_rfl
    simp only [ha, hb, ↓reduceIte] at h; omega
  obtain ⟨hupq, hvpq⟩ := hinv.contour_uv_le (Nat.le_of_lt h1) h2
  have hqmp : (1 : ℤ) ≤ ((C.q (k + 1) - C.p (k + 1) : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ C.q (k + 1) - C.p (k + 1) by omega)
  have hupq' : (st.x wp : ℤ) - (st.y wp : ℤ) + 4 ≤ (st.x wq : ℤ) - (st.y wq : ℤ) := by linarith
  have hvpq' : (st.x wp : ℤ) + (st.y wp : ℤ) + 4 ≤ (st.x wq : ℤ) + (st.y wq : ℤ) := by linarith
  have heven_p : 2 ∣ ((st.x wp : ℤ) + (st.y wp : ℤ)) :=
    hinv.even_sum wp (C.mem_contour_le k hk (by omega) wp (List.getElem_mem hpk))
  have heven_q : 2 ∣ ((st.x wq : ℤ) + (st.y wq : ℤ)) :=
    hinv.even_sum wq (C.mem_contour_le k hk (by omega) wq (List.getElem_mem h2))
  have hu_eq : u_new = (st.x wp : ℤ) - (st.y wp : ℤ) + 4 := by
    dsimp only [u_new, stepUNew]; rw [hxp]
  have hv_eq : v_new = (st.x wq : ℤ) + (st.y wq : ℤ) + 12 := by
    dsimp only [v_new, stepVNew]; rw [hxq]; push_cast; ring
  have heven_u : 2 ∣ u_new := by
    rw [hu_eq]; rcases heven_p with ⟨m, hm⟩; exact ⟨m - st.y wp + 2, by linarith⟩
  have heven_v : 2 ∣ v_new := by
    rw [hv_eq]; rcases heven_q with ⟨m, hm⟩; exact ⟨m + 6, by linarith⟩
  have hwp_bd := hinv.coord_bounds wp (C.mem_contour_le k hk (by omega) wp (List.getElem_mem hpk))
  have hwq_bd := hinv.coord_bounds wq (C.mem_contour_le k hk (by omega) wq (List.getElem_mem h2))
  have hu0 : 0 ≤ u_new := by rw [hu_eq]; omega
  have huv : u_new + 4 ≤ v_new := by rw [hu_eq, hv_eq]; linarith
  have hvbd : v_new ≤ 12 + 16 * ((k + 1 - 2 : ℕ) : ℤ) := by
    rw [hv_eq]
    have : (st.x wq : ℤ) + (st.y wq : ℤ) ≤ 12 + 16 * ((k - 2 : ℕ) : ℤ) := by
      exact_mod_cast hwq_bd.2
    have hsub : ((k + 1 - 2 : ℕ) : ℤ) = ((k - 2 : ℕ) : ℤ) + 1 := by omega
    linarith
  have hx_cast : (((u_new + v_new) / 2).toNat : ℤ) = (u_new + v_new) / 2 :=
    Int.toNat_of_nonneg (by omega)
  have hy_cast : (((v_new - u_new) / 2).toNat : ℤ) = (v_new - u_new) / 2 :=
    Int.toNat_of_nonneg (by omega)
  rcases heven_u with ⟨a, ha⟩; rcases heven_v with ⟨b, hb⟩
  refine ⟨hxp, hxq, ⟨b, hb⟩, hu0, huv, hvbd, ?_, ?_⟩
  · rw [hx_cast, hy_cast]; omega
  · rw [hx_cast, hy_cast]; omega

private lemma contour_succ_len (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < C.n) :
    (C.contour (k + 1)).length =
      (C.p (k + 1) + 1) + 1 + ((C.contour k).length - C.q (k + 1)) := by
  have hpq := C.pq_bounds k hk hkn
  rw [C.contour_succ k hk hkn]
  simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
  have := hpq.1; have := hpq.2; omega

private lemma contour_succ_left (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < C.n) (i : ℕ) (hi : i ≤ C.p (k + 1)) :
    let hpq := C.pq_bounds k hk hkn
    (C.contour (k + 1))[i]'(by rw [contour_succ_len C k hk hkn]; omega) =
      (C.contour k)[i]'(by have := hpq.1; have := hpq.2; omega) := by
  have hpq := C.pq_bounds k hk hkn
  have hlen : C.p (k + 1) + 1 ≤ (C.contour k).length := by have := hpq.1; have := hpq.2; omega
  simp only [C.contour_succ k hk hkn, List.append_assoc]
  rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]

private lemma contour_succ_mid (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < C.n) :
    (C.contour (k + 1))[C.p (k + 1) + 1]'(by rw [contour_succ_len C k hk hkn]; omega) =
      ⟨k + 1, hkn⟩ := by
  have hpq := C.pq_bounds k hk hkn
  have hlen : C.p (k + 1) + 1 ≤ (C.contour k).length := by have := hpq.1; have := hpq.2; omega
  simp only [C.contour_succ k hk hkn]
  rw [List.getElem_append_left (by simp [List.length_take, Nat.min_eq_left hlen]),
    List.getElem_append_right (by simp [List.length_take, Nat.min_eq_left hlen])]
  simp [Nat.min_eq_left hlen]

private lemma contour_succ_right (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < C.n) (j : ℕ) (hj : C.q (k + 1) + j < (C.contour k).length) :
    (C.contour (k + 1))[C.p (k + 1) + 2 + j]'(by rw [contour_succ_len C k hk hkn]; omega) =
      (C.contour k)[C.q (k + 1) + j]'hj := by
  have hpq := C.pq_bounds k hk hkn
  have hlen : C.p (k + 1) + 1 ≤ (C.contour k).length := by have := hpq.1; have := hpq.2; omega
  simp only [C.contour_succ k hk hkn]
  rw [List.getElem_append_right (by simp [List.length_take, Nat.min_eq_left hlen]),
    List.getElem_drop]
  congr 1
  simp [List.length_take, Nat.min_eq_left hlen]

private def stepMapIdx (pk qk i : ℕ) : ℕ :=
  if i ≤ pk then i else if i < qk then pk + 1 else pk + 2 + (i - qk)

private lemma stepMapIdx_lt (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 < C.n)
    {i : ℕ} (hi : i < (C.contour k).length) :
    stepMapIdx (C.p (k + 1)) (C.q (k + 1)) i < (C.contour (k + 1)).length := by
  rw [contour_succ_len C k hk hkn]
  have hpq := C.pq_bounds k hk hkn
  have := hpq.1; have := hpq.2
  dsimp only [stepMapIdx]; split_ifs <;> omega

private lemma stepMapIdx_mono {pk qk i j : ℕ} (hij : i ≤ j) :
    stepMapIdx pk qk i ≤ stepMapIdx pk qk j := by
  dsimp only [stepMapIdx]; split_ifs <;> omega

private lemma ShiftInv.mem_new_bag_of_old {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k + 1 < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk (by omega) st)
    (z : Fin C.n) {i : ℕ} (hi : i < (C.contour k).length)
    (hzi : z ∈ st.bag ((C.contour k)[i]'hi)) :
    z ∈ (stepShiftState C k hk hkn st).bag
      ((C.contour (k + 1))[stepMapIdx (C.p (k + 1)) (C.q (k + 1)) i]'(stepMapIdx_lt C k hk hkn hi))
    := by
  have hpq := C.pq_bounds k hk hkn
  have := hpq.1; have := hpq.2
  dsimp only [stepMapIdx]
  split_ifs with h1 h2
  · rw [contour_succ_left C k hk hkn i h1]
    have hne : (C.contour k)[i]'hi ≠ ⟨k + 1, hkn⟩ := fun h ↦ by
      have hm := C.mem_contour_le k hk (by omega) _ (List.getElem_mem hi)
      rw [h] at hm; simp at hm
    rw [stepShiftState_bag_ne C k hk hkn st hne]; exact hzi
  · rw [contour_succ_mid C k hk hkn, stepShiftState_bag_vk C k hk hkn st]
    exact Finset.mem_insert_of_mem ((hinv.mem_stepCovered_iff z hi hzi).mpr ⟨by omega, h2⟩)
  · have h3 : C.q (k + 1) + (i - C.q (k + 1)) = i := by omega
    have hj : C.q (k + 1) + (i - C.q (k + 1)) < (C.contour k).length := by omega
    rw [contour_succ_right C k hk hkn (i - C.q (k + 1)) hj]
    have hne : (C.contour k)[C.q (k + 1) + (i - C.q (k + 1))]'hj ≠ ⟨k + 1, hkn⟩ := fun h ↦ by
      have hm := C.mem_contour_le k hk (by omega) _ (List.getElem_mem hj)
      rw [h] at hm; simp at hm
    rw [stepShiftState_bag_ne C k hk hkn st hne]
    simpa [h3] using hzi

private lemma ShiftInv.new_bag_disjoint {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k + 1 < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk (by omega) st) :
    ∀ w₁ ∈ C.contour (k + 1), ∀ w₂ ∈ C.contour (k + 1), w₁ ≠ w₂ →
      Disjoint ((stepShiftState C k hk hkn st).bag w₁) ((stepShiftState C k hk hkn st).bag w₂) := by
  have hpq := C.pq_bounds k hk hkn
  have h1 : C.p (k + 1) < C.q (k + 1) := hpq.1
  have h2 : C.q (k + 1) < (C.contour k).length := hpq.2
  have hmem : ∀ w ∈ C.contour (k + 1), (w = ⟨k + 1, hkn⟩) ∨
      (w ∈ C.contour k ∧ w ≠ ⟨k + 1, hkn⟩ ∧
        ∃ i, ∃ hi : i < (C.contour k).length, (C.contour k)[i]'hi = w ∧
          (i ≤ C.p (k + 1) ∨ C.q (k + 1) ≤ i)) := by
    intro w hw
    rw [C.contour_succ k hk hkn] at hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (ha | rfl) | hb
    · right
      rw [List.mem_iff_getElem] at ha
      rcases ha with ⟨i, hi, rfl⟩
      simp only [List.length_take, List.getElem_take] at hi ⊢
      have hiL : i < (C.contour k).length := by omega
      refine ⟨List.getElem_mem hiL, fun heq ↦ ?_, i, hiL, rfl, Or.inl (by omega)⟩
      have hm := C.mem_contour_le k hk (by omega) _ (List.getElem_mem hiL)
      rw [heq] at hm; simp at hm
    · exact Or.inl rfl
    · right
      rw [List.mem_iff_getElem] at hb
      rcases hb with ⟨j, hj, rfl⟩
      simp only [List.length_drop, List.getElem_drop] at hj ⊢
      have hjL : C.q (k + 1) + j < (C.contour k).length := by omega
      refine ⟨List.getElem_mem hjL, fun heq ↦ ?_, C.q (k + 1) + j, hjL, rfl, Or.inr (by omega)⟩
      have hm := C.mem_contour_le k hk (by omega) _ (List.getElem_mem hjL)
      rw [heq] at hm; simp at hm
  intro w₁ hw₁ w₂ hw₂ hne
  rcases hmem w₁ hw₁ with rfl | ⟨hw1L, hw1ne, i₁, hi₁, rfl, hor₁⟩ <;>
    rcases hmem w₂ hw₂ with rfl | ⟨hw2L, hw2ne, i₂, hi₂, rfl, hor₂⟩
  · exact absurd rfl hne
  · rw [stepShiftState_bag_vk, stepShiftState_bag_ne C k hk hkn st hw2ne, Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_insert] at hz1
    rcases hz1 with rfl | hcov
    · have hm := hinv.bag_subset _ hw2L _ hz2; simp at hm
    · have hrange := (hinv.mem_stepCovered_iff z hi₂ hz2).mp hcov; omega
  · rw [stepShiftState_bag_vk, stepShiftState_bag_ne C k hk hkn st hw1ne, Finset.disjoint_right]
    intro z hz2 hz1
    simp only [Finset.mem_insert] at hz2
    rcases hz2 with rfl | hcov
    · have hm := hinv.bag_subset _ hw1L _ hz1; simp at hm
    · have hrange := (hinv.mem_stepCovered_iff z hi₁ hz1).mp hcov; omega
  · rw [stepShiftState_bag_ne C k hk hkn st hw1ne, stepShiftState_bag_ne C k hk hkn st hw2ne]
    exact hinv.bag_disjoint _ hw1L _ hw2L hne

private lemma ShiftInv.new_idx_uniq {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k + 1 < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk (by omega) st)
    (z : Fin C.n) {i j : ℕ}
    (hi : i < (C.contour (k + 1)).length) (hj : j < (C.contour (k + 1)).length)
    (hzi : z ∈ (stepShiftState C k hk hkn st).bag ((C.contour (k + 1))[i]'hi))
    (hzj : z ∈ (stepShiftState C k hk hkn st).bag ((C.contour (k + 1))[j]'hj)) :
    i = j := by
  by_contra hne
  have hnd' := C.contour_nodup (k + 1) (by omega) hkn
  have hw_ne : (C.contour (k + 1))[i]'hi ≠ (C.contour (k + 1))[j]'hj := fun heq ↦
    hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd') (a₁ := ⟨i, hi⟩)
      (a₂ := ⟨j, hj⟩) heq))
  exact Finset.disjoint_left.mp
    (hinv.new_bag_disjoint _ (List.getElem_mem hi) _ (List.getElem_mem hj) hw_ne) hzi hzj

private lemma ShiftInv.step_contour_uv {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {st : ShiftState C.n} (hkn : k + 1 < C.n) (hinv : ShiftInv C k hk (by omega) st)
    (i : ℕ) (hi : i + 1 < (C.contour (k + 1)).length) :
    let st' := stepShiftState C k hk hkn st
    let a := (C.contour (k + 1))[i]'(by omega)
    let b := (C.contour (k + 1))[i + 1]'hi
    (st'.x a : ℤ) - (st'.y a : ℤ) + 4 ≤ (st'.x b : ℤ) - (st'.y b : ℤ) ∧
    (st'.x a : ℤ) + (st'.y a : ℤ) + 4 ≤ (st'.x b : ℤ) + (st'.y b : ℤ) := by
  have hpq := C.pq_bounds k hk hkn
  have hpk_lt_qk : C.p (k + 1) < C.q (k + 1) := hpq.1
  have hqk_lt : C.q (k + 1) < (C.contour k).length := hpq.2
  have hL'_len := contour_succ_len C k hk hkn
  obtain ⟨hxp, hxq, _, _, _, _, hadd, hsub⟩ := hinv.step_uv_props hkn
  obtain ⟨hupq, hvpq⟩ := hinv.contour_uv_le (Nat.le_of_lt hpk_lt_qk) hqk_lt
  have hqmp : (1 : ℤ) ≤ ((C.q (k + 1) - C.p (k + 1) : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ C.q (k + 1) - C.p (k + 1) by omega)
  have hne_old : ∀ r (hr : r < (C.contour k).length), (C.contour k)[r]'hr ≠ ⟨k + 1, hkn⟩ := by
    intro r hr h
    have hm := C.mem_contour_le k hk (by omega) _ (List.getElem_mem hr)
    rw [h] at hm; simp at hm
  by_cases h1 : i + 1 ≤ C.p (k + 1)
  · dsimp only
    rw [contour_succ_left C k hk hkn i (by omega), contour_succ_left C k hk hkn (i + 1) h1]
    rw [stepShiftState_x_ne _ _ _ _ _ (hne_old i (by omega)),
      stepShiftState_y_ne _ _ _ _ _ (hne_old i (by omega)),
      stepShiftState_x_ne _ _ _ _ _ (hne_old (i + 1) (by omega)),
      stepShiftState_y_ne _ _ _ _ _ (hne_old (i + 1) (by omega))]
    have hi1_lt : i + 1 < (C.contour k).length := by omega
    have hi_lt : i < (C.contour k).length := by omega
    have hm := hinv.stepX'_mono ((C.contour k)[i]'hi_lt) ((C.contour k)[i + 1]'hi1_lt) hi_lt hi1_lt
      (hinv.bag_self _ (List.getElem_mem hi_lt)) (hinv.bag_self _ (List.getElem_mem hi1_lt))
      (by omega)
    obtain ⟨hu, hv⟩ := hinv.contour_step_uv i (by omega)
    exact ⟨by linarith, by linarith⟩
  · by_cases h2 : i = C.p (k + 1)
    · subst h2; dsimp only
      rw [contour_succ_left C k hk hkn _ le_rfl, contour_succ_mid C k hk hkn]
      rw [stepShiftState_x_ne _ _ _ _ _ (hne_old _ (by omega)),
        stepShiftState_y_ne _ _ _ _ _ (hne_old _ (by omega)),
        stepShiftState_x_vk, stepShiftState_y_vk, hadd, hsub]
      dsimp only [stepUNew, stepVNew]; rw [hxp, hxq]; push_cast
      exact ⟨by linarith, by linarith⟩
    · by_cases h3 : i = C.p (k + 1) + 1
      · subst h3; dsimp only
        have hR : (C.contour (k + 1))[C.p (k + 1) + 1 + 1]'hi =
            (C.contour k)[C.q (k + 1)]'hqk_lt := by
          simpa using contour_succ_right C k hk hkn 0 (by omega)
        rw [contour_succ_mid C k hk hkn, hR]
        rw [stepShiftState_x_vk, stepShiftState_y_vk,
          stepShiftState_x_ne _ _ _ _ _ (hne_old _ hqk_lt),
          stepShiftState_y_ne _ _ _ _ _ (hne_old _ hqk_lt), hadd, hsub]
        dsimp only [stepUNew, stepVNew]; rw [hxp, hxq]; push_cast
        exact ⟨by linarith, by linarith⟩
      · set j := i - (C.p (k + 1) + 2)
        have hj1 : C.q (k + 1) + j < (C.contour k).length := by omega
        have hj2 : C.q (k + 1) + j + 1 < (C.contour k).length := by omega
        have hL1 : (C.contour (k + 1))[i]'(by omega) = (C.contour k)[C.q (k + 1) + j]'hj1 := by
          have := contour_succ_right C k hk hkn j hj1
          have hi_eq : C.p (k + 1) + 2 + j = i := by omega
          simpa [hi_eq] using this
        have hL2 : (C.contour (k + 1))[i + 1]'hi = (C.contour k)[C.q (k + 1) + j + 1]'hj2 := by
          have := contour_succ_right C k hk hkn (j + 1) (by omega)
          have hi1 : C.p (k + 1) + 2 + (j + 1) = i + 1 := by omega
          have hq1 : C.q (k + 1) + (j + 1) = C.q (k + 1) + j + 1 := by omega
          simpa [hi1, hq1] using this
        dsimp only; rw [hL1, hL2]
        rw [stepShiftState_x_ne _ _ _ _ _ (hne_old _ hj1),
          stepShiftState_y_ne _ _ _ _ _ (hne_old _ hj1),
          stepShiftState_x_ne _ _ _ _ _ (hne_old _ hj2),
          stepShiftState_y_ne _ _ _ _ _ (hne_old _ hj2)]
        have hm := hinv.stepX'_mono _ _ hj1 hj2
          (hinv.bag_self _ (List.getElem_mem hj1)) (hinv.bag_self _ (List.getElem_mem hj2))
          (by omega)
        obtain ⟨hu, hv⟩ := hinv.contour_step_uv (C.q (k + 1) + j) hj2
        exact ⟨by linarith, by linarith⟩

private lemma ShiftInv.step_edges_new {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {st : ShiftState C.n} (hkn : k + 1 < C.n) (hinv : ShiftInv C k hk (by omega) st) :
    let st' := stepShiftState C k hk hkn st
    let hpq := C.pq_bounds k hk hkn
    let wp := (C.contour k)[C.p (k + 1)]'(Nat.lt_trans hpq.1 hpq.2)
    let wq := (C.contour k)[C.q (k + 1)]'hpq.2
    let vk : Fin C.n := ⟨k + 1, hkn⟩
    ((st'.y wp : ℤ) + 2 ≤ st'.y vk ∧
      (st'.x wp : ℤ) - (st'.y wp : ℤ) + 4 ≤ (st'.x vk : ℤ) - (st'.y vk : ℤ) ∧
      (st'.x wp : ℤ) + (st'.y wp : ℤ) + 8 ≤ (st'.x vk : ℤ) + (st'.y vk : ℤ)) ∧
    ((st'.y wq : ℤ) + 2 ≤ st'.y vk ∧
      (st'.x vk : ℤ) - (st'.y vk : ℤ) + 8 ≤ (st'.x wq : ℤ) - (st'.y wq : ℤ) ∧
      (st'.x vk : ℤ) + (st'.y vk : ℤ) + 4 ≤ (st'.x wq : ℤ) + (st'.y wq : ℤ)) ∧
    (∀ r (_hr1 : C.p (k + 1) < r) (hr2 : r < C.q (k + 1)),
      let wr := (C.contour k)[r]'(Nat.lt_trans hr2 hpq.2)
      (st'.x vk : ℤ) - (st'.y vk : ℤ) + 4 ≤ (st'.x wr : ℤ) - (st'.y wr : ℤ) ∧
      (st'.x wr : ℤ) + (st'.y wr : ℤ) + 4 ≤ (st'.x vk : ℤ) + (st'.y vk : ℤ)) ∧
    (∀ r (_hr1 : C.p (k + 1) ≤ r) (hr2 : r + 1 ≤ C.q (k + 1)),
      let wa := (C.contour k)[r]'(by have := hpq.2; omega)
      let wb := (C.contour k)[r + 1]'(by have := hpq.2; omega)
      (st'.x wa : ℤ) - (st'.y wa : ℤ) + 4 ≤ (st'.x wb : ℤ) - (st'.y wb : ℤ) ∧
      (st'.x wa : ℤ) + (st'.y wa : ℤ) + 4 ≤ (st'.x wb : ℤ) + (st'.y wb : ℤ)) := by
  have hpq := C.pq_bounds k hk hkn
  have h1 : C.p (k + 1) < C.q (k + 1) := hpq.1
  have h2 : C.q (k + 1) < (C.contour k).length := hpq.2
  have hpk : C.p (k + 1) < (C.contour k).length := Nat.lt_trans h1 h2
  obtain ⟨hxp, hxq, _, _, _, _, hadd, hsub⟩ := hinv.step_uv_props hkn
  obtain ⟨hupq, hvpq⟩ := hinv.contour_uv_le (Nat.le_of_lt h1) h2
  have hqmp : (1 : ℤ) ≤ ((C.q (k + 1) - C.p (k + 1) : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ C.q (k + 1) - C.p (k + 1) by omega)
  have hne_old : ∀ r (hr : r < (C.contour k).length), (C.contour k)[r]'hr ≠ ⟨k + 1, hkn⟩ := by
    intro r hr h
    have hm := C.mem_contour_le k hk (by omega) _ (List.getElem_mem hr)
    rw [h] at hm; simp at hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stepShiftState_x_ne _ _ _ _ _ (hne_old _ hpk),
      stepShiftState_y_ne _ _ _ _ _ (hne_old _ hpk),
      stepShiftState_x_vk, stepShiftState_y_vk, hadd, hsub]
    have hy : 2 * ((((stepVNew C k hk hkn st - stepUNew C k hk hkn st) / 2).toNat : ℤ)) =
        stepVNew C k hk hkn st - stepUNew C k hk hkn st := by linarith
    dsimp only [stepUNew, stepVNew] at hy ⊢
    rw [hxp, hxq] at hy ⊢; push_cast at hy ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [stepShiftState_x_ne _ _ _ _ _ (hne_old _ h2),
      stepShiftState_y_ne _ _ _ _ _ (hne_old _ h2),
      stepShiftState_x_vk, stepShiftState_y_vk, hadd, hsub]
    have hy : 2 * ((((stepVNew C k hk hkn st - stepUNew C k hk hkn st) / 2).toNat : ℤ)) =
        stepVNew C k hk hkn st - stepUNew C k hk hkn st := by linarith
    dsimp only [stepUNew, stepVNew] at hy ⊢
    rw [hxp, hxq] at hy ⊢; push_cast at hy ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro r hr1 hr2
    have hwr : r < (C.contour k).length := Nat.lt_trans hr2 h2
    dsimp only
    rw [stepShiftState_x_vk, stepShiftState_y_vk,
      stepShiftState_x_ne _ _ _ _ _ (hne_old r hwr),
      stepShiftState_y_ne _ _ _ _ _ (hne_old r hwr), hadd, hsub]
    have hxr := hinv.stepX'_eq _ hwr (hinv.bag_self _ (List.getElem_mem hwr))
    have ha : C.p (k + 1) + 1 ≤ r := by omega
    have hb : ¬ C.q (k + 1) ≤ r := by omega
    simp only [ha, hb, ↓reduceIte, add_zero] at hxr
    obtain ⟨hu_pr, _⟩ := hinv.contour_uv_le (by omega : C.p (k + 1) ≤ r) hwr
    obtain ⟨_, hv_rq⟩ := hinv.contour_uv_le (by omega : r ≤ C.q (k + 1)) h2
    have hrp1 : (1 : ℤ) ≤ ((r - C.p (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast (show 1 ≤ r - C.p (k + 1) by omega)
    have hqr1 : (1 : ℤ) ≤ ((C.q (k + 1) - r : ℕ) : ℤ) := by
      exact_mod_cast (show 1 ≤ C.q (k + 1) - r by omega)
    dsimp only [stepUNew, stepVNew]; rw [hxp, hxq, hxr]; push_cast
    exact ⟨by linarith, by linarith⟩
  · intro r hr1 hr2
    have ha : r < (C.contour k).length := by omega
    have hb : r + 1 < (C.contour k).length := by omega
    dsimp only
    rw [stepShiftState_x_ne _ _ _ _ _ (hne_old r ha),
      stepShiftState_y_ne _ _ _ _ _ (hne_old r ha),
      stepShiftState_x_ne _ _ _ _ _ (hne_old (r + 1) hb),
      stepShiftState_y_ne _ _ _ _ _ (hne_old (r + 1) hb)]
    have hm := hinv.stepX'_mono _ _ ha hb
      (hinv.bag_self _ (List.getElem_mem ha)) (hinv.bag_self _ (List.getElem_mem hb)) (by omega)
    obtain ⟨hu, hv⟩ := hinv.contour_step_uv r hb
    exact ⟨by linarith, by linarith⟩

private lemma ShiftInv.step_edges_old {C : CanonicalOrdering G} {k : ℕ} {hk : 2 ≤ k}
    {hkn : k + 1 < C.n} {st : ShiftState C.n} (hinv : ShiftInv C k hk (by omega) st)
    (j : ℕ) (hj : 3 ≤ j) (hjk : j ≤ k) :
    let st' := stepShiftState C k hk hkn st
    let L := C.contour (j - 1)
    let pj := C.p j
    let qj := C.q j
    let hpq : pj < qj ∧ qj < L.length := by
      simpa [pj, qj, L, Nat.sub_add_cancel (by omega : 1 ≤ j)] using
        C.pq_bounds (j - 1) (by omega) (by omega)
    let wp := L[pj]'(Nat.lt_trans hpq.1 hpq.2)
    let wq := L[qj]'hpq.2
    let vj : Fin C.n := ⟨j, by omega⟩
    ((st'.y wp : ℤ) + 2 ≤ st'.y vj ∧
      (st'.x wp : ℤ) - (st'.y wp : ℤ) + 4 ≤ (st'.x vj : ℤ) - (st'.y vj : ℤ) ∧
      (st'.x wp : ℤ) + (st'.y wp : ℤ) + 8 ≤ (st'.x vj : ℤ) + (st'.y vj : ℤ)) ∧
    ((st'.y wq : ℤ) + 2 ≤ st'.y vj ∧
      (st'.x vj : ℤ) - (st'.y vj : ℤ) + 8 ≤ (st'.x wq : ℤ) - (st'.y wq : ℤ) ∧
      (st'.x vj : ℤ) + (st'.y vj : ℤ) + 4 ≤ (st'.x wq : ℤ) + (st'.y wq : ℤ)) ∧
    (∀ r (_hr1 : pj < r) (hr2 : r < qj),
      let wr := L[r]'(Nat.lt_trans hr2 hpq.2)
      (st'.x vj : ℤ) - (st'.y vj : ℤ) + 4 ≤ (st'.x wr : ℤ) - (st'.y wr : ℤ) ∧
      (st'.x wr : ℤ) + (st'.y wr : ℤ) + 4 ≤ (st'.x vj : ℤ) + (st'.y vj : ℤ)) ∧
    (∀ r (_hr1 : pj ≤ r) (hr2 : r + 1 ≤ qj),
      let wa := L[r]'(by have := hpq.2; omega)
      let wb := L[r + 1]'(by have := hpq.2; omega)
      (st'.x wa : ℤ) - (st'.y wa : ℤ) + 4 ≤ (st'.x wb : ℤ) - (st'.y wb : ℤ) ∧
      (st'.x wa : ℤ) + (st'.y wa : ℤ) + 4 ≤ (st'.x wb : ℤ) + (st'.y wb : ℤ)) := by
  intro st' L pj qj hpq wp wq vj
  obtain ⟨⟨hl1, hl2, hl3⟩, ⟨hr1, hr2, hr3⟩, hinn, hcon⟩ := hinv.step_edges j hj hjk
  obtain ⟨hord_l, hord_r, hord_c⟩ := hinv.bag_order_edge j hj hjk
  have hsame := hinv.same_bag_inner j hj hjk
  have hne_of_le : ∀ w : Fin C.n, w.1 ≤ k → w ≠ ⟨k + 1, hkn⟩ := fun w hw h ↦ by
    rw [h] at hw; simp at hw
  have hwp_le : wp.1 ≤ k := by
    have := C.mem_contour_le (j - 1) (by omega) (by omega) wp (List.getElem_mem _); omega
  have hwq_le : wq.1 ≤ k := by
    have := C.mem_contour_le (j - 1) (by omega) (by omega) wq (List.getElem_mem _); omega
  obtain ⟨w_p, hw_pL, hwp_bag⟩ := hinv.bag_cover wp hwp_le
  obtain ⟨w_v, hw_vL, hwv_bag⟩ := hinv.bag_cover vj hjk
  obtain ⟨w_q, hw_qL, hwq_bag⟩ := hinv.bag_cover wq hwq_le
  rw [List.mem_iff_getElem] at hw_pL hw_vL hw_qL
  rcases hw_pL with ⟨ip, hip, rfl⟩
  rcases hw_vL with ⟨iv, hiv, rfl⟩
  rcases hw_qL with ⟨iq, hiq, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [st']
    rw [stepShiftState_x_ne _ _ _ _ _ (hne_of_le _ hwp_le),
      stepShiftState_y_ne _ _ _ _ _ (hne_of_le _ hwp_le),
      stepShiftState_x_ne _ _ _ _ _ (hne_of_le _ hjk),
      stepShiftState_y_ne _ _ _ _ _ (hne_of_le _ hjk)]
    have hm := hinv.stepX'_mono wp vj hip hiv hwp_bag hwv_bag (hord_l ip iv hip hiv hwp_bag hwv_bag)
    exact ⟨hl1, by linarith, by linarith⟩
  · dsimp only [st']
    rw [stepShiftState_x_ne _ _ _ _ _ (hne_of_le _ hwq_le),
      stepShiftState_y_ne _ _ _ _ _ (hne_of_le _ hwq_le),
      stepShiftState_x_ne _ _ _ _ _ (hne_of_le _ hjk),
      stepShiftState_y_ne _ _ _ _ _ (hne_of_le _ hjk)]
    have hm := hinv.stepX'_mono vj wq hiv hiq hwv_bag hwq_bag (hord_r iv iq hiv hiq hwv_bag hwq_bag)
    exact ⟨hr1, by linarith, by linarith⟩
  · intro r hr_lo hr_hi
    have hr_lt : r < L.length := Nat.lt_trans hr_hi hpq.2
    have hwr_le : (L[r]'hr_lt).1 ≤ k := by
      have := C.mem_contour_le (j - 1) (by omega) (by omega) _ (List.getElem_mem hr_lt); omega
    dsimp only [st']
    rw [stepShiftState_x_ne _ _ _ _ _ (hne_of_le _ hjk),
      stepShiftState_y_ne _ _ _ _ _ (hne_of_le _ hjk),
      stepShiftState_x_ne _ _ _ _ _ (hne_of_le _ hwr_le),
      stepShiftState_y_ne _ _ _ _ _ (hne_of_le _ hwr_le)]
    have hwr_bag : L[r]'hr_lt ∈ st.bag ((C.contour k)[iv]'hiv) :=
      (hsame r hr_lo hr_hi _ (List.getElem_mem hiv)).mp hwv_bag
    have heq_x := hinv.stepX'_sub_eq_of_same vj (L[r]'hr_lt) hiv hwv_bag hwr_bag
    obtain ⟨hiu, hiv'⟩ := hinn r hr_lo hr_hi
    exact ⟨by linarith, by linarith⟩
  · intro r hr_lo hr_hi
    have ha_lt : r < L.length := by have := hpq.2; omega
    have hb_lt : r + 1 < L.length := by have := hpq.2; omega
    have hwa_le : (L[r]'ha_lt).1 ≤ k := by
      have := C.mem_contour_le (j - 1) (by omega) (by omega) _ (List.getElem_mem ha_lt); omega
    have hwb_le : (L[r + 1]'hb_lt).1 ≤ k := by
      have := C.mem_contour_le (j - 1) (by omega) (by omega) _ (List.getElem_mem hb_lt); omega
    dsimp only [st']
    rw [stepShiftState_x_ne _ _ _ _ _ (hne_of_le _ hwa_le),
      stepShiftState_y_ne _ _ _ _ _ (hne_of_le _ hwa_le),
      stepShiftState_x_ne _ _ _ _ _ (hne_of_le _ hwb_le),
      stepShiftState_y_ne _ _ _ _ _ (hne_of_le _ hwb_le)]
    obtain ⟨w_a, hw_aL, hwa_bag⟩ := hinv.bag_cover (L[r]'ha_lt) hwa_le
    obtain ⟨w_b, hw_bL, hwb_bag⟩ := hinv.bag_cover (L[r + 1]'hb_lt) hwb_le
    rw [List.mem_iff_getElem] at hw_aL hw_bL
    rcases hw_aL with ⟨ia, hia, rfl⟩
    rcases hw_bL with ⟨ib, hib, rfl⟩
    have hm := hinv.stepX'_mono (L[r]'ha_lt) (L[r + 1]'hb_lt) hia hib hwa_bag hwb_bag
      (hord_c r hr_lo hr_hi ia ib hia hib hwa_bag hwb_bag)
    obtain ⟨hcu, hcv⟩ := hcon r hr_lo hr_hi
    exact ⟨by linarith, by linarith⟩

/-- One induction step of the shift algorithm preserves `ShiftInv`. -/
theorem shiftInv_step (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 < C.n)
    {st : ShiftState C.n} (hinv : ShiftInv C k hk (by omega) st) :
    ShiftInv C (k + 1) (by omega) hkn (stepShiftState C k hk hkn st) := by
  classical
  have hpq := C.pq_bounds k hk hkn
  have hpk_lt_qk : C.p (k + 1) < C.q (k + 1) := hpq.1
  have hqk_lt : C.q (k + 1) < (C.contour k).length := hpq.2
  have hpk_lt : C.p (k + 1) < (C.contour k).length := Nat.lt_trans hpk_lt_qk hqk_lt
  have hL_end := C.contour_endpoints k hk (by omega)
  have hL_ge2 : 2 ≤ (C.contour k).length := hL_end.1
  obtain ⟨_, _, heven_v, hu0, huv, hvbd, hadd, hsub⟩ := hinv.step_uv_props hkn
  have hL0 : (C.contour k)[0]'(by omega) = ⟨0, by omega⟩ := by
    have h := hL_end.2.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hLlast : (C.contour k)[(C.contour k).length - 1]'(by omega) = ⟨1, by omega⟩ := by
    have h := hL_end.2.2
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hv0_ne : (⟨0, by omega⟩ : Fin C.n) ≠ ⟨k + 1, hkn⟩ := by simp [Fin.ext_iff]
  have hv1_ne : (⟨1, by omega⟩ : Fin C.n) ≠ ⟨k + 1, hkn⟩ := by simp [Fin.ext_iff]; omega
  refine
    { even_sum := fun w hw ↦ by
        by_cases hwk : w = ⟨k + 1, hkn⟩
        · subst hwk; rw [stepShiftState_x_vk, stepShiftState_y_vk, hadd]; exact heven_v
        · have hwk_le : w.1 ≤ k := by
            have : w.1 ≠ k + 1 := fun h ↦ hwk (Fin.ext h); omega
          rw [stepShiftState_x_ne _ _ _ _ _ hwk, stepShiftState_y_ne _ _ _ _ _ hwk]
          rcases hinv.even_sum w hwk_le with ⟨m, hm⟩
          dsimp only [stepX']
          split_ifs <;> [exact ⟨m + 8, by push_cast; linarith⟩;
            exact ⟨m + 4, by push_cast; linarith⟩;
            exact ⟨m + 4, by push_cast; linarith⟩;
            exact ⟨m, by push_cast; linarith⟩]
      v0_pos := by
        rw [stepShiftState_x_ne _ _ _ _ _ hv0_ne, stepShiftState_y_ne _ _ _ _ _ hv0_ne]
        have h0_mem : (⟨0, by omega⟩ : Fin C.n) ∈ st.bag ((C.contour k)[0]'(by omega)) := by
          rw [hL0]; exact hinv.bag_self _ (hL0 ▸ List.getElem_mem (by omega))
        have h0x := hinv.stepX'_eq ⟨0, by omega⟩ (by omega) h0_mem
        have ha : ¬ C.p (k + 1) + 1 ≤ 0 := by omega
        have hb : ¬ C.q (k + 1) ≤ 0 := by omega
        simp only [ha, hb, ↓reduceIte, add_zero] at h0x
        exact ⟨by rw [h0x, hinv.v0_pos.1], hinv.v0_pos.2⟩
      v1_pos := by
        rw [stepShiftState_x_ne _ _ _ _ _ hv1_ne, stepShiftState_y_ne _ _ _ _ _ hv1_ne]
        have h1_mem : (⟨1, by omega⟩ : Fin C.n) ∈
            st.bag ((C.contour k)[(C.contour k).length - 1]'(by omega)) := by
          rw [hLlast]; exact hinv.bag_self _ (hLlast ▸ List.getElem_mem (by omega))
        have h1x := hinv.stepX'_eq ⟨1, by omega⟩ (by omega) h1_mem
        have ha : C.p (k + 1) + 1 ≤ (C.contour k).length - 1 := by omega
        have hb : C.q (k + 1) ≤ (C.contour k).length - 1 := by omega
        simp only [ha, hb, ↓reduceIte] at h1x
        exact ⟨by rw [h1x, hinv.v1_pos.1]; omega, hinv.v1_pos.2⟩
      coord_bounds := fun w hw ↦ by
        by_cases hwk : w = ⟨k + 1, hkn⟩
        · subst hwk; rw [stepShiftState_x_vk, stepShiftState_y_vk]; omega
        · have hwk_le : w.1 ≤ k := by
            have : w.1 ≠ k + 1 := fun h ↦ hwk (Fin.ext h); omega
          rw [stepShiftState_x_ne _ _ _ _ _ hwk, stepShiftState_y_ne _ _ _ _ _ hwk]
          have hbd := hinv.coord_bounds w hwk_le
          dsimp only [stepX']; split_ifs <;> omega
      bag_subset := fun w hw z hz ↦ by
        by_cases hwk : w = ⟨k + 1, hkn⟩
        · subst hwk; rw [stepShiftState_bag_vk] at hz
          simp only [Finset.mem_insert] at hz
          rcases hz with rfl | hcov
          · exact le_rfl
          · rw [stepCovered, mem_foldr_union_iff] at hcov
            rcases hcov with ⟨w₀, hw₀, hzw₀⟩
            exact Nat.le_succ_of_le (hinv.bag_subset w₀
              (List.mem_of_mem_drop (List.mem_of_mem_take hw₀)) z hzw₀)
        · rw [stepShiftState_bag_ne _ _ _ _ _ hwk] at hz
          rw [C.contour_succ k hk hkn] at hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with (h1 | h2) | h3
          · exact Nat.le_succ_of_le (hinv.bag_subset w (List.mem_of_mem_take h1) z hz)
          · exact absurd h2 hwk
          · exact Nat.le_succ_of_le (hinv.bag_subset w (List.mem_of_mem_drop h3) z hz)
      bag_self := fun w hw ↦ by
        by_cases hwk : w = ⟨k + 1, hkn⟩
        · subst hwk; rw [stepShiftState_bag_vk]; exact Finset.mem_insert_self _ _
        · rw [stepShiftState_bag_ne _ _ _ _ _ hwk]
          rw [C.contour_succ k hk hkn] at hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with (h1 | h2) | h3
          · exact hinv.bag_self w (List.mem_of_mem_take h1)
          · exact absurd h2 hwk
          · exact hinv.bag_self w (List.mem_of_mem_drop h3)
      bag_cover := fun z hz ↦ by
        by_cases hzk : z = ⟨k + 1, hkn⟩
        · subst hzk
          refine ⟨⟨k + 1, hkn⟩, ?_, by rw [stepShiftState_bag_vk]; exact Finset.mem_insert_self _ _⟩
          rw [C.contour_succ k hk hkn]; simp
        · have hz_le : z.1 ≤ k := by
            have : z.1 ≠ k + 1 := fun h ↦ hzk (Fin.ext h); omega
          obtain ⟨w, hwL, hzw⟩ := hinv.bag_cover z hz_le
          rw [List.mem_iff_getElem] at hwL
          rcases hwL with ⟨i, hi, rfl⟩
          exact ⟨_, List.getElem_mem (stepMapIdx_lt C k hk hkn hi),
            hinv.mem_new_bag_of_old z hi hzw⟩
      bag_disjoint := hinv.new_bag_disjoint
      contour_step_uv := hinv.step_contour_uv hkn
      step_base_edge := by
        have hv2_ne : (⟨2, by omega⟩ : Fin C.n) ≠ ⟨k + 1, hkn⟩ := by simp [Fin.ext_iff]; omega
        dsimp only
        rw [stepShiftState_x_ne _ _ _ _ _ hv0_ne, stepShiftState_y_ne _ _ _ _ _ hv0_ne,
          stepShiftState_x_ne _ _ _ _ _ hv1_ne, stepShiftState_y_ne _ _ _ _ _ hv1_ne,
          stepShiftState_x_ne _ _ _ _ _ hv2_ne, stepShiftState_y_ne _ _ _ _ _ hv2_ne]
        obtain ⟨w2, hw2L, h2bag⟩ := hinv.bag_cover ⟨2, by omega⟩ (by omega)
        rw [List.mem_iff_getElem] at hw2L
        rcases hw2L with ⟨i2, hi2, rfl⟩
        have h0_mem : (⟨0, by omega⟩ : Fin C.n) ∈ st.bag ((C.contour k)[0]'(by omega)) := by
          rw [hL0]; exact hinv.bag_self _ (hL0 ▸ List.getElem_mem (by omega))
        have h1_mem : (⟨1, by omega⟩ : Fin C.n) ∈
            st.bag ((C.contour k)[(C.contour k).length - 1]'(by omega)) := by
          rw [hLlast]; exact hinv.bag_self _ (hLlast ▸ List.getElem_mem (by omega))
        have hm02 := hinv.stepX'_mono ⟨0, by omega⟩ ⟨2, by omega⟩ (by omega) hi2 h0_mem h2bag
          (Nat.zero_le _)
        have hm21 := hinv.stepX'_mono ⟨2, by omega⟩ ⟨1, by omega⟩ hi2 (by omega) h2bag h1_mem
          (by omega)
        obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hinv.step_base_edge
        exact ⟨hb1, by linarith, by linarith, hb4, by linarith, by linarith⟩
      step_edges := fun j hj hjk ↦ by
        by_cases hjeq : j = k + 1
        · subst hjeq; exact hinv.step_edges_new hkn
        · exact hinv.step_edges_old j hj (by omega)
      same_bag_inner := fun j hj hjk ↦ by
        by_cases hjeq : j = k + 1
        · subst hjeq
          dsimp only
          intro r hr1 hr2 w hw'
          have hwr_lt : r < (C.contour k).length := Nat.lt_trans hr2 hqk_lt
          have hwr_in : (C.contour k)[r]'hwr_lt ∈ (stepShiftState C k hk hkn st).bag ⟨k + 1, hkn⟩
              := by
            rw [stepShiftState_bag_vk]
            exact Finset.mem_insert_of_mem
              ((hinv.mem_stepCovered_iff _ hwr_lt (hinv.bag_self _ (List.getElem_mem hwr_lt))).mpr
                ⟨by omega, hr2⟩)
          have hvk_in : ⟨k + 1, hkn⟩ ∈ (stepShiftState C k hk hkn st).bag ⟨k + 1, hkn⟩ := by
            rw [stepShiftState_bag_vk]; exact Finset.mem_insert_self _ _
          have hvk_L' : ⟨k + 1, hkn⟩ ∈ C.contour (k + 1) := by rw [C.contour_succ k hk hkn]; simp
          constructor <;> intro hmem
          · have hweq : w = ⟨k + 1, hkn⟩ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hinv.new_bag_disjoint w hw' _ hvk_L' hne) hmem hvk_in
            subst hweq; exact hwr_in
          · have hweq : w = ⟨k + 1, hkn⟩ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hinv.new_bag_disjoint w hw' _ hvk_L' hne) hmem hwr_in
            subst hweq; exact hvk_in
        · have hjk' : j ≤ k := by omega
          dsimp only
          intro r hr1 hr2 w hw'
          have hpqj := C.pq_bounds (j - 1) (by omega) (by omega)
          have hr_lt : r < (C.contour (j - 1)).length := by
            have := hpqj.2; simp [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this; omega
          obtain ⟨w_old, hw_oldL, hv_old⟩ := hinv.bag_cover ⟨j, by omega⟩ hjk'
          have hwr_old : (C.contour (j - 1))[r]'hr_lt ∈ st.bag w_old :=
            (hinv.same_bag_inner j hj hjk' r hr1 hr2 w_old hw_oldL).mp hv_old
          rw [List.mem_iff_getElem] at hw_oldL
          rcases hw_oldL with ⟨i, hi, rfl⟩
          set w_new := (C.contour (k + 1))[stepMapIdx (C.p (k + 1)) (C.q (k + 1)) i]'(
            stepMapIdx_lt C k hk hkn hi)
          have hv_new : ⟨j, by omega⟩ ∈ (stepShiftState C k hk hkn st).bag w_new :=
            hinv.mem_new_bag_of_old _ hi hv_old
          have hwr_new : (C.contour (j - 1))[r]'hr_lt ∈ (stepShiftState C k hk hkn st).bag w_new :=
            hinv.mem_new_bag_of_old _ hi hwr_old
          have hw_newL' : w_new ∈ C.contour (k + 1) := List.getElem_mem _
          constructor <;> intro hmem
          · have hweq : w = w_new := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (hinv.new_bag_disjoint w hw' _ hw_newL' hne) hmem hv_new
            subst hweq; exact hwr_new
          · have hweq : w = w_new := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (hinv.new_bag_disjoint w hw' _ hw_newL' hne) hmem hwr_new
            subst hweq; exact hv_new
      bag_order_edge := fun j hj hjk ↦ by
        have hL'_len := contour_succ_len C k hk hkn
        by_cases hjeq : j = k + 1
        · subst hjeq
          have hwp_in : (C.contour k)[C.p (k + 1)]'hpk_lt ∈
              (stepShiftState C k hk hkn st).bag ((C.contour (k + 1))[C.p (k + 1)]'(by omega))
              := by
            have := hinv.mem_new_bag_of_old (hkn := hkn) _ hpk_lt
              (hinv.bag_self _ (List.getElem_mem hpk_lt))
            simpa [stepMapIdx] using this
          have hvk_in : ⟨k + 1, hkn⟩ ∈
              (stepShiftState C k hk hkn st).bag ((C.contour (k + 1))[C.p (k + 1) + 1]'(by omega))
              := by
            rw [contour_succ_mid C k hk hkn, stepShiftState_bag_vk]
            exact Finset.mem_insert_self _ _
          have hwq_in : (C.contour k)[C.q (k + 1)]'hqk_lt ∈
              (stepShiftState C k hk hkn st).bag ((C.contour (k + 1))[C.p (k + 1) + 2]'(by omega))
              := by
            have := hinv.mem_new_bag_of_old (hkn := hkn) _ hqk_lt
              (hinv.bag_self _ (List.getElem_mem hqk_lt))
            have ha : ¬ C.q (k + 1) ≤ C.p (k + 1) := by omega
            have hb : ¬ C.q (k + 1) < C.q (k + 1) := lt_irrefl _
            simpa [stepMapIdx, ha, hb] using this
          refine ⟨fun ip iv hip hiv hp hv ↦ ?_, fun iv iq hiv hiq hv hq ↦ ?_,
            fun r _ hr2 ia ib hia hib ha hb ↦ ?_⟩
          · have h1 := hinv.new_idx_uniq _ hip (by omega) hp hwp_in
            have h2 := hinv.new_idx_uniq _ hiv (by omega) hv hvk_in
            omega
          · have h1 := hinv.new_idx_uniq _ hiv (by omega) hv hvk_in
            have h2 := hinv.new_idx_uniq _ hiq (by omega) hq hwq_in
            omega
          · have ha_lt : r < (C.contour k).length := by omega
            have hb_lt : r + 1 < (C.contour k).length := by omega
            have h1 := hinv.new_idx_uniq _ hia (stepMapIdx_lt C k hk hkn ha_lt) ha
              (hinv.mem_new_bag_of_old (hkn := hkn) _ ha_lt
                (hinv.bag_self _ (List.getElem_mem ha_lt)))
            have h2 := hinv.new_idx_uniq _ hib (stepMapIdx_lt C k hk hkn hb_lt) hb
              (hinv.mem_new_bag_of_old (hkn := hkn) _ hb_lt
                (hinv.bag_self _ (List.getElem_mem hb_lt)))
            rw [h1, h2]; exact stepMapIdx_mono (by omega)
        · have hjk' : j ≤ k := by omega
          obtain ⟨hord_l, hord_r, hord_c⟩ := hinv.bag_order_edge j hj hjk'
          have hlift : ∀ (a b : Fin C.n), a.1 ≤ k → b.1 ≤ k →
              (∀ ia ib (hia : ia < (C.contour k).length) (hib : ib < (C.contour k).length),
                a ∈ st.bag ((C.contour k)[ia]'hia) → b ∈ st.bag ((C.contour k)[ib]'hib) → ia ≤ ib) →
              ∀ ia' ib' (hia' : ia' < (C.contour (k + 1)).length)
                (hib' : ib' < (C.contour (k + 1)).length),
                a ∈ (stepShiftState C k hk hkn st).bag ((C.contour (k + 1))[ia']'hia') →
                b ∈ (stepShiftState C k hk hkn st).bag ((C.contour (k + 1))[ib']'hib') →
                ia' ≤ ib' := by
            intro a b ha_le hb_le hold ia' ib' hia' hib' ha' hb'
            obtain ⟨wa, hwaL, ha_old⟩ := hinv.bag_cover a ha_le
            obtain ⟨wb, hwbL, hb_old⟩ := hinv.bag_cover b hb_le
            rw [List.mem_iff_getElem] at hwaL hwbL
            rcases hwaL with ⟨ia, hia, rfl⟩
            rcases hwbL with ⟨ib, hib, rfl⟩
            have h1 := hinv.new_idx_uniq a hia' (stepMapIdx_lt C k hk hkn hia) ha'
              (hinv.mem_new_bag_of_old a hia ha_old)
            have h2 := hinv.new_idx_uniq b hib' (stepMapIdx_lt C k hk hkn hib) hb'
              (hinv.mem_new_bag_of_old b hib hb_old)
            rw [h1, h2]; exact stepMapIdx_mono (hold ia ib hia hib ha_old hb_old)
          refine ⟨hlift _ _ ?_ hjk' hord_l, hlift _ _ hjk' ?_ hord_r, fun r hr1 hr2 ↦
            hlift _ _ ?_ ?_ (hord_c r hr1 hr2)⟩
          · exact Nat.le_trans
              (C.mem_contour_le (j - 1) (by omega) (by omega) _ (List.getElem_mem _)) (by omega)
          · exact Nat.le_trans
              (C.mem_contour_le (j - 1) (by omega) (by omega) _ (List.getElem_mem _)) (by omega)
          · exact Nat.le_trans
              (C.mem_contour_le (j - 1) (by omega) (by omega) _ (List.getElem_mem _)) (by omega)
          · exact Nat.le_trans
              (C.mem_contour_le (j - 1) (by omega) (by omega) _ (List.getElem_mem _)) (by omega) }

theorem shiftInv_runShift (C : CanonicalOrdering G) (k : ℕ) (hk : 2 ≤ k) (hkn : k < C.n) :
    ShiftInv C k hk hkn (runShift C k hk hkn) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k + 1 = 2
    · have hk1 : k = 1 := by omega
      subst hk1; exact shiftInv_init C
    · have hk_ge2 : 2 ≤ k := by omega
      -- Unfold runShift at k + 1 = (k - 2) + 3
      cases k with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ m' =>
          exact shiftInv_step C (m' + 2) (by omega) hkn (ih (by omega) (by omega))

/-- Main invariant theorem for the final shift-algorithm layout `C.finalShift`. -/
theorem shiftInv_final (C : CanonicalOrdering G) :
    ShiftInv C (C.n - 1) (by have := C.hn; omega) (by have := C.hn; omega) C.finalShift :=
  shiftInv_runShift C (C.n - 1) (by have := C.hn; omega) (by have := C.hn; omega)

/-- The final integer grid fits strictly inside `[0, 16 * n] × [0, 8 * n]`. -/
theorem finalShift_grid_bounds (C : CanonicalOrdering G) (w : Fin C.n) :
    C.finalShift.x w ≤ 16 * C.n ∧ C.finalShift.y w ≤ 8 * C.n := by
  have hinv := shiftInv_final C
  have hbd := hinv.coord_bounds w (by omega)
  have hle : 12 + 16 * (C.n - 1 - 2) ≤ 16 * C.n := by
    have := C.hn; omega
  exact ⟨by omega, by omega⟩

end CanonicalOrdering

end Papers.arxiv_2410_12083
