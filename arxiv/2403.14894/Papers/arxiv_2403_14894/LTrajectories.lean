module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu, "On
   the trajectories of a particle in a translation invariant involutive field",
   arXiv:2403.14894, https://arxiv.org/abs/2403.14894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2403_14894.Orbits

import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parabolic $L$-Trajectories and the Lattice Partition

This module formalizes the complete classification of $L$-orbits $\mathscr{P}_L(a, b)$ and the
induced parabolic partition of $\mathbb{Z} \times \mathbb{Z}$ from Cristian Cobeli and Alexandru
Zaharescu, *On the trajectories of a particle in a translation invariant involutive field*
(`TrajectoriesArXiv.tex`, `arXiv:2403.14894`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_14894.vertexL`, `Papers.arxiv_2403_14894.two_mul_vertexL`,
  `Papers.arxiv_2403_14894.vertexL_lOp1`, `Papers.arxiv_2403_14894.vertexL_lOp2`:
  the parabolic vertex coordinate $m = \frac{1}{2}(x + y - (x - y)^2)$ and its invariance along
  $L$-orbits.
- `Papers.arxiv_2403_14894.exists_diag_evalWord_length`,
  `Papers.arxiv_2403_14894.exists_diag_mem_orbitL`,
  `Papers.arxiv_2403_14894.diag_mem_orbitL_of_least`:
  coordinate-difference $|x - y|$ descent to the diagonal, moving-away monotonicity, and the
  lower-bound minimality argument.
- `Papers.arxiv_2403_14894.tri`, `Papers.arxiv_2403_14894.lOp1_tri_pair`,
  `Papers.arxiv_2403_14894.lOp2_tri_pair`:
  triangular numbers $T_k = k(k+1)/2$, ladder steps, and both alternating ladders from $(0, 0)$.
- `Papers.arxiv_2403_14894.theoremMain_one`, `Papers.arxiv_2403_14894.theoremMain_two`,
  `Papers.arxiv_2403_14894.theoremMain_three`, `Papers.arxiv_2403_14894.theoremMain_four`,
  `Papers.arxiv_2403_14894.theoremMain_five`, `Papers.arxiv_2403_14894.theoremMain_partition`,
  `Papers.arxiv_2403_14894.isPartition_range_orbitL`:
  complete description of $\mathscr{P}_L(a, b)$ as diagonal translates of the parabola
  $\mathscr{P}_L(0, 0)$ and the resulting partition $\mathbb{Z}^2 = \bigcup_{m \in \mathbb{Z}}
  \mathscr{P}_L(m, m)$.

## Source correspondence

* `TrajectoriesArXiv.tex` (`arXiv:2403.14894`):
  * `\label{TheoremMain}` (1)–(5): `theoremMain_one`, `theoremMain_two`, `theoremMain_three`,
    `theoremMain_four`, `theoremMain_five`, `mem_orbitL_zero_iff`, `mem_orbitL_zero_iff_parabola`,
    `orbitL_eq_parabola`, `repIntL_zero_eq`.
  * `\eqref{eqPartition}`: `theoremMain_partition_iUnion`,
    `theoremMain_partition_pairwiseDisjoint`, `theoremMain_partition`,
    `isPartition_range_orbitL_diag`, `isPartition_range_orbitL`.
  * `\label{subsectionTM1}`: `diag_mem_orbitL_of_least`, `orbitL_eq_diagTrans_orbitL_zero`.
  * `\label{subsectionTM2}`, `\eqref{eqabs}`: `lOp1_fst_sub_snd`, `lOp2_fst_sub_snd`,
    `lOp1_natAbs_sub_of_lt`, `lOp2_natAbs_sub_of_lt`, `lOp2_away_of_gt`, `lOp1_away_of_lt`,
    `exists_diag_evalWord_length`, `exists_diag_mem_orbitL`.
  * `\label{subsectionTM3}`: `tri`, `lOp1_tri_pair`, `lOp2_tri_pair`, `lAltIter_zero_odd`,
    `lAltIter_zero_even`, `lAltIter_rev_zero_odd`, `lAltIter_rev_zero_even`.
  * `\label{subsectionTM4}`, `\eqref{eqm1}`, `\eqref{eqm2}`: `vertexL`, `two_mul_vertexL`,
    `diagTrans_tri_eq_of_lt`, `diagTrans_tri_eq_of_gt`.

## Formalization notes

Two Section 4 discrepancies in `TrajectoriesArXiv.tex` are documented with counterexamples in
`Papers/arxiv_2403_14894/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2403_14894/Errata.lean`:
- Figure `\label{Figure17parabolas}` caption (`TrajectoriesArXiv.tex:1368`) writes
  `x + y + 2m = (x - y)^2` instead of `x + y - 2m = (x - y)^2` (repaired in `orbitL_eq_parabola`;
  witnessed by `errata_section4_parabola_sign`).
- Section 4.4 (`TrajectoriesArXiv.tex:1482-1483`) writes the intermediate vertex expression
  `a - (b - 1)(b - a - 1)/2` instead of `a - (b - a)(b - a - 1)/2`, while the final formula
  `m = (a + b - (a - b)^2)/2` is unaffected (proved in `two_mul_vertexL_apply` and
  `theoremMain_five`; witnessed by `errata_section4_vertex_numerator`).
-/

public section

namespace Papers.arxiv_2403_14894

open PaperLib

section ParabolaVertex

/-- For all integers `a` and `b`, `a + b - (a - b) ^ 2` is even. -/
theorem two_dvd_parabola_invariant (a b : ℤ) : 2 ∣ a + b - (a - b) ^ 2 := by
  have hdvd : 2 ∣ (a - b) * (1 - (a - b)) := by
    rcases Int.even_or_odd (a - b) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (1 - (k + k)), ?_⟩
      rw [hk]
      ring
    · refine ⟨(2 * k + 1) * (-k), ?_⟩
      rw [hk]
      ring
  have heq : a + b - (a - b) ^ 2 = (a - b) * (1 - (a - b)) + 2 * b := by ring
  rw [heq]
  exact dvd_add hdvd (dvd_mul_right 2 b)

/-- The parabolic vertex coordinate $m = \frac{1}{2}(x + y - (x - y)^2)$ associated with a
lattice point `(x, y)`. -/
@[expose] def vertexL (p : ℤ × ℤ) : ℤ :=
  (p.1 + p.2 - (p.1 - p.2) ^ 2) / 2

/-- Defining formula for `vertexL`. -/
theorem vertexL_def (p : ℤ × ℤ) : vertexL p = (p.1 + p.2 - (p.1 - p.2) ^ 2) / 2 := rfl

/-- Coordinate form of `vertexL`. -/
theorem vertexL_apply (x y : ℤ) : vertexL (x, y) = (x + y - (x - y) ^ 2) / 2 := rfl

/-- Twice the parabolic vertex coordinate equals $x + y - (x - y)^2$. -/
theorem two_mul_vertexL (p : ℤ × ℤ) : 2 * vertexL p = p.1 + p.2 - (p.1 - p.2) ^ 2 := by
  rw [vertexL_def, Int.mul_ediv_cancel' (two_dvd_parabola_invariant p.1 p.2)]

/-- Coordinate form of `two_mul_vertexL`. -/
theorem two_mul_vertexL_apply (x y : ℤ) : 2 * vertexL (x, y) = x + y - (x - y) ^ 2 :=
  two_mul_vertexL (x, y)

/-- On the diagonal, `vertexL (m, m) = m`. -/
@[simp, grind =]
theorem vertexL_diag (m : ℤ) : vertexL (m, m) = m := by
  have h := two_mul_vertexL (m, m)
  dsimp at h
  linarith

/-- At the origin, `vertexL (0, 0) = 0`. -/
theorem vertexL_zero : vertexL (0, 0) = 0 :=
  vertexL_diag 0

/-- Diagonal translation shifts `vertexL` by the translation step `h`. -/
@[simp, grind =]
theorem vertexL_diagTrans (h : ℤ) (p : ℤ × ℤ) : vertexL (diagTrans h p) = vertexL p + h := by
  have h1 := two_mul_vertexL (diagTrans h p)
  have h2 := two_mul_vertexL p
  simp only [diagTrans_fst, diagTrans_snd] at h1
  linarith

/-- Swapping coordinates preserves `vertexL`. -/
theorem vertexL_swap (p : ℤ × ℤ) : vertexL p.swap = vertexL p := by
  have h1 := two_mul_vertexL p.swap
  have h2 := two_mul_vertexL p
  simp only [Prod.fst_swap, Prod.snd_swap] at h1
  linarith

private lemma int_mul_add_one_nonneg (d : ℤ) : 0 ≤ d * (d + 1) := by
  rcases le_or_gt d (-1) with hd | hd
  · have hd0 : d ≤ 0 := by omega
    have hd1 : d + 1 ≤ 0 := by omega
    nlinarith
  · have hd0 : 0 ≤ d := by omega
    have hd1 : 0 ≤ d + 1 := by omega
    nlinarith

/-- For every lattice point `p`, `vertexL p` is bounded above by the first coordinate `p.1`. -/
theorem vertexL_le_fst (p : ℤ × ℤ) : vertexL p ≤ p.1 := by
  have h2 := two_mul_vertexL p
  have hfac : 2 * p.1 - (p.1 + p.2 - (p.1 - p.2) ^ 2) = (p.1 - p.2) * (p.1 - p.2 + 1) := by ring
  have hnn := int_mul_add_one_nonneg (p.1 - p.2)
  linarith

/-- For every lattice point `p`, `vertexL p` is bounded above by the second coordinate `p.2`. -/
theorem vertexL_le_snd (p : ℤ × ℤ) : vertexL p ≤ p.2 := by
  rw [← vertexL_swap p]
  exact vertexL_le_fst p.swap

/-- For every lattice point `p`, `vertexL p` is at most `min p.1 p.2`. -/
theorem vertexL_le_min (p : ℤ × ℤ) : vertexL p ≤ min p.1 p.2 :=
  le_min (vertexL_le_fst p) (vertexL_le_snd p)

/-- The first generator `lOp1` preserves `vertexL`. -/
@[simp, grind =]
theorem vertexL_lOp1 (p : ℤ × ℤ) : vertexL (lOp1 p) = vertexL p := by
  have h1 := two_mul_vertexL (lOp1 p)
  have h2 := two_mul_vertexL p
  simp only [lOp1_fst, lOp1_snd] at h1
  linarith

/-- The second generator `lOp2` preserves `vertexL`. -/
@[simp, grind =]
theorem vertexL_lOp2 (p : ℤ × ℤ) : vertexL (lOp2 p) = vertexL p := by
  have h1 := two_mul_vertexL (lOp2 p)
  have h2 := two_mul_vertexL p
  simp only [lOp2_fst, lOp2_snd] at h1
  linarith

/-- Word evaluation in `lOp1` and `lOp2` preserves `vertexL`. -/
theorem vertexL_evalWord (w : List Bool) (p : ℤ × ℤ) :
    vertexL (evalWord lOp1 lOp2 w p) = vertexL p := by
  induction w generalizing p with
  | nil => simp
  | cons b w ih =>
    rw [evalWord_cons, ih]
    cases b <;> simp

/-- Every point in `orbitL p` has the same `vertexL` invariant as `p`. -/
theorem vertexL_eq_of_mem_orbitL {p q : ℤ × ℤ} (hq : q ∈ orbitL p) : vertexL q = vertexL p := by
  rcases hq with ⟨w, rfl⟩
  exact vertexL_evalWord w p

/-- Any diagonal point `(m, m)` in `orbitL p` must satisfy `m = vertexL p`. -/
theorem vertexL_eq_of_diag_mem_orbitL {p : ℤ × ℤ} {m : ℤ} (hm : (m, m) ∈ orbitL p) :
    m = vertexL p := by
  simpa using vertexL_eq_of_mem_orbitL hm

end ParabolaVertex

section DescentAndMin

/-- Coordinate difference after applying `lOp1`. -/
theorem lOp1_fst_sub_snd (x y : ℤ) :
    (lOp1 (x, y)).1 - (lOp1 (x, y)).2 = -((x - y) - 1) := by
  simp only [lOp1_apply]
  ring

/-- Coordinate difference after applying `lOp2`. -/
theorem lOp2_fst_sub_snd (x y : ℤ) :
    (lOp2 (x, y)).1 - (lOp2 (x, y)).2 = -((x - y) + 1) := by
  simp only [lOp2_apply]
  ring

/-- Coordinate-difference magnitude after applying `lOp1`. -/
theorem lOp1_natAbs_sub (x y : ℤ) :
    ((lOp1 (x, y)).1 - (lOp1 (x, y)).2).natAbs = ((x - y) - 1).natAbs := by
  rw [lOp1_fst_sub_snd, Int.natAbs_neg]

/-- Coordinate-difference magnitude after applying `lOp2`. -/
theorem lOp2_natAbs_sub (x y : ℤ) :
    ((lOp2 (x, y)).1 - (lOp2 (x, y)).2).natAbs = ((x - y) + 1).natAbs := by
  rw [lOp2_fst_sub_snd, Int.natAbs_neg]

/-- When `y < x`, `lOp1 (x, y)` decreases `|x - y|` by `1`. -/
theorem lOp1_natAbs_sub_of_lt {x y : ℤ} (h : y < x) :
    ((lOp1 (x, y)).1 - (lOp1 (x, y)).2).natAbs = (x - y).natAbs - 1 := by
  rw [lOp1_natAbs_sub]
  omega

/-- When `x < y`, `lOp2 (x, y)` decreases `|x - y|` by `1`. -/
theorem lOp2_natAbs_sub_of_lt {x y : ℤ} (h : x < y) :
    ((lOp2 (x, y)).1 - (lOp2 (x, y)).2).natAbs = (x - y).natAbs - 1 := by
  rw [lOp2_natAbs_sub]
  omega

/-- When `y < x`, `lOp2 (x, y)` moves the coordinates apart and strictly increases `min` and
`max`. -/
theorem lOp2_away_of_gt {x y : ℤ} (h : y < x) :
    ((lOp2 (x, y)).1 - (lOp2 (x, y)).2).natAbs = (x - y).natAbs + 1 ∧
      min (lOp2 (x, y)).1 (lOp2 (x, y)).2 = x ∧
      min x y < min (lOp2 (x, y)).1 (lOp2 (x, y)).2 ∧
      max x y < max (lOp2 (x, y)).1 (lOp2 (x, y)).2 := by
  rw [lOp2_natAbs_sub]
  simp only [lOp2_apply]
  omega

/-- When `x < y`, `lOp1 (x, y)` moves the coordinates apart and strictly increases `min` and
`max`. -/
theorem lOp1_away_of_lt {x y : ℤ} (h : x < y) :
    ((lOp1 (x, y)).1 - (lOp1 (x, y)).2).natAbs = (x - y).natAbs + 1 ∧
      min (lOp1 (x, y)).1 (lOp1 (x, y)).2 = y ∧
      min x y < min (lOp1 (x, y)).1 (lOp1 (x, y)).2 ∧
      max x y < max (lOp1 (x, y)).1 (lOp1 (x, y)).2 := by
  rw [lOp1_natAbs_sub]
  simp only [lOp1_apply]
  omega

/-- Moving away with `lOp2` when `y ≤ x` does not decrease `min`. -/
theorem min_le_min_lOp2_of_le {x y : ℤ} (h : y ≤ x) :
    min x y ≤ min (lOp2 (x, y)).1 (lOp2 (x, y)).2 := by
  simp only [lOp2_apply]
  omega

/-- Moving away with `lOp1` when `x ≤ y` does not decrease `min`. -/
theorem min_le_min_lOp1_of_le {x y : ℤ} (h : x ≤ y) :
    min x y ≤ min (lOp1 (x, y)).1 (lOp1 (x, y)).2 := by
  simp only [lOp1_apply]
  omega

/-- Iteratively reducing the coordinate gap `s = |a - b|` reaches a diagonal point `(m, m)` in
exactly `s` steps. -/
theorem exists_diag_evalWord_length (a b : ℤ) :
    ∃ m : ℤ, ∃ w : List Bool, w.length = (a - b).natAbs ∧ evalWord lOp1 lOp2 w (a, b) = (m, m) := by
  suffices h : ∀ s : ℕ, ∀ a b : ℤ, (a - b).natAbs = s →
      ∃ m : ℤ, ∃ w : List Bool, w.length = s ∧ evalWord lOp1 lOp2 w (a, b) = (m, m) from
    h (a - b).natAbs a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs
    cases s with
    | zero =>
      have hab : a = b := by omega
      subst hab
      exact ⟨a, [], rfl, rfl⟩
    | succ s' =>
      have hne : a ≠ b := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgap : ((lOp2 (a, b)).1 - (lOp2 (a, b)).2).natAbs = s' := by
          rw [lOp2_natAbs_sub_of_lt hlt, hs]
          omega
        rcases ih s' (Nat.lt_succ_self s') (lOp2 (a, b)).1 (lOp2 (a, b)).2 hgap with
          ⟨m, w, hwlen, hweval⟩
        refine ⟨m, false :: w, by simp [hwlen], ?_⟩
        rw [evalWord_cons]
        simpa using hweval
      · have hgap : ((lOp1 (a, b)).1 - (lOp1 (a, b)).2).natAbs = s' := by
          rw [lOp1_natAbs_sub_of_lt hgt, hs]
          omega
        rcases ih s' (Nat.lt_succ_self s') (lOp1 (a, b)).1 (lOp1 (a, b)).2 hgap with
          ⟨m, w, hwlen, hweval⟩
        refine ⟨m, true :: w, by simp [hwlen], ?_⟩
        rw [evalWord_cons]
        simpa using hweval

/-- Every $L$-orbit contains a diagonal point `(m, m)`. -/
theorem exists_diag_mem_orbitL (a b : ℤ) : ∃ m : ℤ, (m, m) ∈ orbitL (a, b) := by
  rcases exists_diag_evalWord_length a b with ⟨m, w, _, hw⟩
  exact ⟨m, w, hw⟩

/-- The diagonal point `(vertexL p, vertexL p)` lies in `orbitL p`. -/
theorem diag_vertexL_mem_orbitL (p : ℤ × ℤ) : (vertexL p, vertexL p) ∈ orbitL p := by
  rcases exists_diag_mem_orbitL p.1 p.2 with ⟨m, hm⟩
  have hmv : m = vertexL p := vertexL_eq_of_diag_mem_orbitL hm
  simpa [hmv] using hm

/-- If `m` is represented in `orbitL p` and bounds all coordinates of `orbitL p` from below, then
`(m, m) ∈ orbitL p` (the direct `L''(m, u)` / `L'(u, m)` lower-bound argument). -/
theorem diag_mem_orbitL_of_least {p : ℤ × ℤ} {m : ℤ} (hm : m ∈ repIntL p)
    (hlb : ∀ q ∈ orbitL p, m ≤ q.1 ∧ m ≤ q.2) : (m, m) ∈ orbitL p := by
  rw [mem_repIntL_iff] at hm
  rcases hm with ⟨⟨x, y⟩, hxy, hmEq | hmEq⟩
  · subst hmEq
    have hstep : lOp2 (m, y) ∈ orbitL p := lOp2_mem_orbitL hxy
    have hbound1 := hlb (m, y) hxy
    have hbound2 := hlb (lOp2 (m, y)) hstep
    simp only [lOp2_apply] at hbound2
    have hy : y = m ∨ y = m + 1 := by omega
    rcases hy with rfl | rfl
    · exact hxy
    · have heq : lOp2 (m, m + 1) = (m, m) := by
        simp only [lOp2_apply]
        exact Prod.ext rfl (by ring)
      rwa [heq] at hstep
  · subst hmEq
    have hstep : lOp1 (x, m) ∈ orbitL p := lOp1_mem_orbitL hxy
    have hbound1 := hlb (x, m) hxy
    have hbound2 := hlb (lOp1 (x, m)) hstep
    simp only [lOp1_apply] at hbound2
    have hx : x = m ∨ x = m + 1 := by omega
    rcases hx with rfl | rfl
    · exact hxy
    · have heq : lOp1 (m + 1, m) = (m, m) := by
        simp only [lOp1_apply]
        exact Prod.ext (by ring) rfl
      rwa [heq] at hstep

/-- `vertexL p` is represented as a coordinate in `orbitL p`. -/
theorem vertexL_mem_repIntL (p : ℤ × ℤ) : vertexL p ∈ repIntL p :=
  ⟨(vertexL p, vertexL p), diag_vertexL_mem_orbitL p, Or.inl rfl⟩

/-- `vertexL p` bounds every coordinate of every point in `orbitL p` from below. -/
theorem vertexL_le_of_mem_orbitL {p q : ℤ × ℤ} (hq : q ∈ orbitL p) :
    vertexL p ≤ q.1 ∧ vertexL p ≤ q.2 := by
  have hv : vertexL p = vertexL q := (vertexL_eq_of_mem_orbitL hq).symm
  rw [hv]
  exact ⟨vertexL_le_fst q, vertexL_le_snd q⟩

/-- `vertexL p` is a lower bound for all integers in `repIntL p`. -/
theorem vertexL_le_of_mem_repIntL {p : ℤ × ℤ} {r : ℤ} (hr : r ∈ repIntL p) : vertexL p ≤ r := by
  rw [mem_repIntL_iff] at hr
  rcases hr with ⟨q, hq, rfl | rfl⟩
  · exact (vertexL_le_of_mem_orbitL hq).1
  · exact (vertexL_le_of_mem_orbitL hq).2

/-- A diagonal point `(m, m)` lies in `orbitL p` if and only if `m = vertexL p`. -/
theorem diag_mem_orbitL_iff (p : ℤ × ℤ) (m : ℤ) : (m, m) ∈ orbitL p ↔ m = vertexL p :=
  ⟨vertexL_eq_of_diag_mem_orbitL, fun h ↦ h ▸ diag_vertexL_mem_orbitL p⟩

end DescentAndMin

section TriangularLadder

/-- The $k$-th triangular number $T_k = k(k + 1)/2$ as an integer, defined via
`Nat.polygonalNumber 3 k`. -/
@[expose] def tri (k : ℕ) : ℤ :=
  (Nat.polygonalNumber 3 k : ℤ)

/-- Defining formula for `tri`. -/
theorem tri_def (k : ℕ) : tri k = (Nat.polygonalNumber 3 k : ℤ) := rfl

/-- `tri k` agrees with the generalized triangular number `Nat.genPolygonal 3 k`. -/
theorem tri_eq_genPolygonal (k : ℕ) : tri k = Nat.genPolygonal 3 k :=
  PaperLib.Nat.coe_polygonalNumber (by decide : 2 ≤ 3) k

/-- Twice the $k$-th triangular number equals $k(k + 1)$. -/
theorem two_mul_tri (k : ℕ) : 2 * tri k = (k : ℤ) * ((k : ℤ) + 1) := by
  rw [tri_eq_genPolygonal, PaperLib.Nat.two_mul_genPolygonal]
  push_cast
  ring

/-- Closed form `tri k = k * (k + 1) / 2` over `ℤ`. -/
theorem tri_eq_div (k : ℕ) : tri k = (k : ℤ) * ((k : ℤ) + 1) / 2 := by
  rw [tri_eq_genPolygonal, PaperLib.Nat.genPolygonal_three_eq]

/-- Closed form `tri k = ((k * (k + 1) / 2 : ℕ) : ℤ)`. -/
theorem tri_eq_nat_div (k : ℕ) : tri k = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
  rw [tri_def, PaperLib.Nat.polygonalNumber_three_left]

/-- Evaluation `tri 0 = 0`. -/
@[simp, grind =]
theorem tri_zero : tri 0 = 0 := by
  simp [tri_def]

/-- Evaluation `tri 1 = 1`. -/
@[simp, grind =]
theorem tri_one : tri 1 = 1 := by
  simp [tri_def]

/-- Evaluation `tri 2 = 3`. -/
theorem tri_two : tri 2 = 3 := by
  have h := two_mul_tri 2
  norm_num at h
  linarith

/-- Step recurrence `tri (k + 1) = tri k + k + 1`. -/
theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + (k : ℤ) + 1 := by
  have h1 := two_mul_tri (k + 1)
  have h2 := two_mul_tri k
  push_cast at h1
  linarith

/-- Every triangular number is nonnegative. -/
theorem tri_nonneg (k : ℕ) : 0 ≤ tri k := by
  rw [tri_eq_genPolygonal]
  exact PaperLib.Nat.genPolygonal_nonneg (by decide : 3 ≤ 3) k

/-- The sequence `tri : ℕ → ℤ` is strictly increasing. -/
theorem tri_strictMono : StrictMono tri := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [tri_succ]
  omega

/-- The sequence `tri : ℕ → ℤ` is injective. -/
theorem tri_injective : Function.Injective tri :=
  tri_strictMono.injective

/-- Upward ladder step `L'(T_k, T_{k+1}) = (T_{k+2}, T_{k+1})`. -/
theorem lOp1_tri_pair (k : ℕ) : lOp1 (tri k, tri (k + 1)) = (tri (k + 2), tri (k + 1)) := by
  rw [lOp1_apply]
  refine Prod.ext ?_ rfl
  have h0 := two_mul_tri k
  have h1 := two_mul_tri (k + 1)
  have h2 := two_mul_tri (k + 2)
  push_cast at h1 h2
  nlinarith

/-- Upward ladder step `L''(T_{k+1}, T_k) = (T_{k+1}, T_{k+2})`. -/
theorem lOp2_tri_pair (k : ℕ) : lOp2 (tri (k + 1), tri k) = (tri (k + 1), tri (k + 2)) := by
  rw [lOp2_apply]
  refine Prod.ext rfl ?_
  have h0 := two_mul_tri k
  have h1 := two_mul_tri (k + 1)
  have h2 := two_mul_tri (k + 2)
  push_cast at h1 h2
  nlinarith

/-- Downward ladder step `L'(T_{k+2}, T_{k+1}) = (T_k, T_{k+1})`. -/
theorem lOp1_tri_pair_down (k : ℕ) : lOp1 (tri (k + 2), tri (k + 1)) = (tri k, tri (k + 1)) := by
  rw [← lOp1_tri_pair k, lOp1_lOp1]

/-- Downward ladder step `L''(T_{k+1}, T_{k+2}) = (T_{k+1}, T_k)`. -/
theorem lOp2_tri_pair_down (k : ℕ) : lOp2 (tri (k + 1), tri (k + 2)) = (tri (k + 1), tri k) := by
  rw [← lOp2_tri_pair k, lOp2_lOp2]

/-- Coordinate swap conjugates `lOp1` into `lOp2`. -/
theorem lOp1_swap (p : ℤ × ℤ) : lOp1 p.swap = (lOp2 p).swap := by
  rcases p with ⟨x, y⟩
  simp only [Prod.swap_prod_mk, lOp1_apply, lOp2_apply]
  exact Prod.ext (by ring) rfl

/-- Coordinate swap conjugates `lOp2` into `lOp1`. -/
theorem lOp2_swap (p : ℤ × ℤ) : lOp2 p.swap = (lOp1 p).swap := by
  rcases p with ⟨x, y⟩
  simp only [Prod.swap_prod_mk, lOp1_apply, lOp2_apply]
  exact Prod.ext rfl (by ring)

/-- Coordinate swap reverses the roles of `lOp1` and `lOp2` in alternating iteration. -/
theorem altIter_lOp2_lOp1_swap (n : ℕ) (p : ℤ × ℤ) :
    altIter lOp2 lOp1 n p.swap = (altIter lOp1 lOp2 n p).swap := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altIter_succ, altIter_succ, ih]
    split_ifs
    · exact lOp2_swap _
    · exact lOp1_swap _

/-- Alternating iterates starting with `lOp2` remain inside `orbitL p`. -/
theorem altIter_lOp2_lOp1_mem_orbitL (n : ℕ) (p : ℤ × ℤ) :
    altIter lOp2 lOp1 n p ∈ orbitL p := by
  induction n with
  | zero => exact self_mem_orbitL p
  | succ n ih =>
    rw [altIter_succ]
    split_ifs
    · exact lOp2_mem_orbitL ih
    · exact lOp1_mem_orbitL ih

private lemma odd_add_one_ediv_two (k : ℕ) : (((2 * k + 1 : ℕ) : ℤ) + 1) / 2 = (k : ℤ) + 1 := by
  omega

private lemma odd_ediv_two (k : ℕ) : ((2 * k + 1 : ℕ) : ℤ) / 2 = (k : ℤ) := by
  omega

private lemma even_succ_add_one_ediv_two (k : ℕ) :
    (((2 * k + 2 : ℕ) : ℤ) + 1) / 2 = (k : ℤ) + 1 := by
  omega

private lemma even_succ_ediv_two (k : ℕ) : ((2 * k + 2 : ℕ) : ℤ) / 2 = (k : ℤ) + 1 := by
  omega

/-- Odd-step alternating iterate from `(0, 0)` starting with `L'`. -/
theorem lAltIter_zero_odd (k : ℕ) :
    altIter lOp1 lOp2 (2 * k + 1) (0, 0) = (tri (2 * k + 1), tri (2 * k)) := by
  have h := lAltIter_zero_right 0 (2 * k + 1)
  rw [odd_add_one_ediv_two, odd_ediv_two] at h
  have h1 : 2 * ((k : ℤ) + 1) - 1 = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, ← tri_eq_genPolygonal, ← tri_eq_genPolygonal] at h
  simpa using h

/-- Positive even-step alternating iterate from `(0, 0)` starting with `L'`. -/
theorem lAltIter_zero_even (k : ℕ) :
    altIter lOp1 lOp2 (2 * k + 2) (0, 0) = (tri (2 * k + 1), tri (2 * k + 2)) := by
  have h := lAltIter_zero_right 0 (2 * k + 2)
  rw [even_succ_add_one_ediv_two, even_succ_ediv_two] at h
  have h1 : 2 * ((k : ℤ) + 1) - 1 = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : 2 * ((k : ℤ) + 1) = ((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, ← tri_eq_genPolygonal, ← tri_eq_genPolygonal] at h
  simpa using h

/-- Odd-step alternating iterate from `(0, 0)` starting with `L''`. -/
theorem lAltIter_rev_zero_odd (k : ℕ) :
    altIter lOp2 lOp1 (2 * k + 1) (0, 0) = (tri (2 * k), tri (2 * k + 1)) := by
  have h := altIter_lOp2_lOp1_swap (2 * k + 1) (0, 0)
  rw [lAltIter_zero_odd] at h
  simpa using h

/-- Positive even-step alternating iterate from `(0, 0)` starting with `L''`. -/
theorem lAltIter_rev_zero_even (k : ℕ) :
    altIter lOp2 lOp1 (2 * k + 2) (0, 0) = (tri (2 * k + 2), tri (2 * k + 1)) := by
  have h := altIter_lOp2_lOp1_swap (2 * k + 2) (0, 0)
  rw [lAltIter_zero_even] at h
  simpa using h

/-- Every consecutive triangular pair `(tri k, tri (k + 1))` lies in `orbitL (0, 0)`. -/
theorem tri_pair_mem_orbitL_zero (k : ℕ) : (tri k, tri (k + 1)) ∈ orbitL (0, 0) := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · have heq := lAltIter_rev_zero_odd r
    rw [← heq]
    exact altIter_lOp2_lOp1_mem_orbitL _ _
  · have heq := lAltIter_zero_even r
    have hsucc : 2 * r + 1 + 1 = 2 * r + 2 := by omega
    rw [hsucc, ← heq]
    exact altIter_mem_orbitL _ _

/-- Every reversed consecutive triangular pair `(tri (k + 1), tri k)` lies in `orbitL (0, 0)`. -/
theorem tri_pair_symm_mem_orbitL_zero (k : ℕ) : (tri (k + 1), tri k) ∈ orbitL (0, 0) := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · have heq := lAltIter_zero_odd r
    rw [← heq]
    exact altIter_mem_orbitL _ _
  · have heq := lAltIter_rev_zero_even r
    have hsucc : 2 * r + 1 + 1 = 2 * r + 2 := by omega
    rw [hsucc, ← heq]
    exact altIter_lOp2_lOp1_mem_orbitL _ _

/-- Every pair `(tri k, tri (k + 1))` lies on the parabola $x + y = (x - y)^2$. -/
theorem tri_pair_parabola (k : ℕ) : tri k + tri (k + 1) = (tri k - tri (k + 1)) ^ 2 := by
  have h0 := two_mul_tri k
  have h1 := two_mul_tri (k + 1)
  have hdiff : tri (k + 1) - tri k = (k : ℤ) + 1 := by
    rw [tri_succ]
    ring
  nlinarith

/-- Every pair `(tri (k + 1), tri k)` lies on the parabola $x + y = (x - y)^2$. -/
theorem tri_pair_symm_parabola (k : ℕ) : tri (k + 1) + tri k = (tri (k + 1) - tri k) ^ 2 := by
  have h := tri_pair_parabola k
  nlinarith

/-- Any lattice point on the parabola $x + y = (x - y)^2$ is either `(0, 0)` or a consecutive
triangular pair `(tri k, tri (k + 1))` or `(tri (k + 1), tri k)`. -/
theorem eq_tri_pair_of_parabola {x y : ℤ} (h : x + y = (x - y) ^ 2) :
    (x, y) = (0, 0) ∨ ∃ k : ℕ, (x, y) = (tri k, tri (k + 1)) ∨ (x, y) = (tri (k + 1), tri k) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · right
    set k : ℕ := (y - x - 1).toNat
    have hk : (k : ℤ) = y - x - 1 := Int.toNat_of_nonneg (by omega)
    refine ⟨k, Or.inl ?_⟩
    have hx : x = tri k := by
      have h2 := two_mul_tri k
      rw [hk] at h2
      nlinarith
    have hy : y = tri (k + 1) := by
      rw [tri_succ, hk, ← hx]
      ring
    exact Prod.ext hx hy
  · left
    have hx0 : 2 * x = 0 := by nlinarith
    exact Prod.ext (by omega) (by omega)
  · right
    set k : ℕ := (x - y - 1).toNat
    have hk : (k : ℤ) = x - y - 1 := Int.toNat_of_nonneg (by omega)
    refine ⟨k, Or.inr ?_⟩
    have hy : y = tri k := by
      have h2 := two_mul_tri k
      rw [hk] at h2
      nlinarith
    have hx : x = tri (k + 1) := by
      rw [tri_succ, hk, ← hy]
      ring
    exact Prod.ext hx hy

/-- Explicit characterization of `orbitL (0, 0)` in terms of consecutive triangular numbers. -/
theorem mem_orbitL_zero_iff (p : ℤ × ℤ) :
    p ∈ orbitL (0, 0) ↔
      p = (0, 0) ∨ ∃ k : ℕ, p = (tri k, tri (k + 1)) ∨ p = (tri (k + 1), tri k) := by
  constructor
  · rintro ⟨w, rfl⟩
    change evalWord lOp1 lOp2 w (0, 0) ∈
      {q : ℤ × ℤ | q = (0, 0) ∨ ∃ k : ℕ, q = (tri k, tri (k + 1)) ∨ q = (tri (k + 1), tri k)}
    have hstep : ∀ q : ℤ × ℤ,
        (q = (0, 0) ∨ ∃ k : ℕ, q = (tri k, tri (k + 1)) ∨ q = (tri (k + 1), tri k)) →
        (lOp1 q = (0, 0) ∨ ∃ k : ℕ, lOp1 q = (tri k, tri (k + 1)) ∨
          lOp1 q = (tri (k + 1), tri k)) ∧
        (lOp2 q = (0, 0) ∨ ∃ k : ℕ, lOp2 q = (tri k, tri (k + 1)) ∨
          lOp2 q = (tri (k + 1), tri k)) := by
      intro q hq
      rcases hq with rfl | ⟨k, rfl | rfl⟩
      · constructor
        · right
          exact ⟨0, Or.inr (by simp [lOp1_apply])⟩
        · right
          exact ⟨0, Or.inl (by simp [lOp2_apply])⟩
      · constructor
        · right
          exact ⟨k + 1, Or.inr (lOp1_tri_pair k)⟩
        · cases k with
          | zero =>
            left
            simp [lOp2_apply]
          | succ k' =>
            right
            exact ⟨k', Or.inr (lOp2_tri_pair_down k')⟩
      · constructor
        · cases k with
          | zero =>
            left
            simp [lOp1_apply]
          | succ k' =>
            right
            exact ⟨k', Or.inl (lOp1_tri_pair_down k')⟩
        · right
          exact ⟨k + 1, Or.inl (lOp2_tri_pair k)⟩
    have hinv : ∀ (w : List Bool) (q : ℤ × ℤ),
        (q = (0, 0) ∨ ∃ k : ℕ, q = (tri k, tri (k + 1)) ∨ q = (tri (k + 1), tri k)) →
        (evalWord lOp1 lOp2 w q = (0, 0) ∨
          ∃ k : ℕ, evalWord lOp1 lOp2 w q = (tri k, tri (k + 1)) ∨
            evalWord lOp1 lOp2 w q = (tri (k + 1), tri k)) := by
      intro w
      induction w with
      | nil => intro q hq; exact hq
      | cons b w ih =>
        intro q hq
        rw [evalWord_cons]
        apply ih
        cases b
        · exact (hstep q hq).2
        · exact (hstep q hq).1
    exact hinv w (0, 0) (Or.inl rfl)
  · rintro (rfl | ⟨k, rfl | rfl⟩)
    · exact self_mem_orbitL (0, 0)
    · exact tri_pair_mem_orbitL_zero k
    · exact tri_pair_symm_mem_orbitL_zero k

/-- Characterization of `orbitL (0, 0)` as the set of lattice points lying on the parabola
$x + y = (x - y)^2$. -/
theorem mem_orbitL_zero_iff_parabola (p : ℤ × ℤ) :
    p ∈ orbitL (0, 0) ↔ p.1 + p.2 = (p.1 - p.2) ^ 2 := by
  rw [mem_orbitL_zero_iff]
  constructor
  · rintro (rfl | ⟨k, rfl | rfl⟩)
    · norm_num
    · exact tri_pair_parabola k
    · exact tri_pair_symm_parabola k
  · intro h
    exact eq_tri_pair_of_parabola h

/-- Every $L$-orbit `orbitL p` is the diagonal translate of `orbitL (0, 0)` by `vertexL p`. -/
theorem orbitL_eq_diagTrans_orbitL_zero (p : ℤ × ℤ) :
    orbitL p = diagTrans (vertexL p) '' orbitL (0, 0) := by
  have hdiag : (vertexL p, vertexL p) ∈ orbitL p := diag_vertexL_mem_orbitL p
  have heq : orbitL p = orbitL (vertexL p, vertexL p) := (orbitL_eq_of_mem hdiag).symm
  rw [heq, show (vertexL p, vertexL p) = diagTrans (vertexL p) (0, 0) by simp, orbitL_diagTrans]

/-- Characterization of `orbitL p` as the parabola $x + y - 2 \cdot \mathrm{vertexL}(p) =
(x - y)^2$. -/
theorem orbitL_eq_parabola (p : ℤ × ℤ) :
    orbitL p = {q : ℤ × ℤ | q.1 + q.2 - 2 * vertexL p = (q.1 - q.2) ^ 2} := by
  ext q
  constructor
  · intro hq
    have hv := vertexL_eq_of_mem_orbitL hq
    have h2 := two_mul_vertexL q
    change q.1 + q.2 - 2 * vertexL p = (q.1 - q.2) ^ 2
    linarith
  · intro hq
    change q.1 + q.2 - 2 * vertexL p = (q.1 - q.2) ^ 2 at hq
    have h2 := two_mul_vertexL q
    have hv : vertexL q = vertexL p := by linarith
    have hdiagq : (vertexL p, vertexL p) ∈ orbitL q := hv ▸ diag_vertexL_mem_orbitL q
    have hdiagp : (vertexL p, vertexL p) ∈ orbitL p := diag_vertexL_mem_orbitL p
    exact orbitL_trans hdiagp (orbitL_symm hdiagq)

/-- Every point `p` with `p.1 < p.2` satisfies `p = diagTrans (vertexL p) (tri k, tri (k + 1))`
for `k = (p.2 - p.1 - 1).toNat`. -/
theorem diagTrans_tri_eq_of_lt {a b : ℤ} (h : a < b) :
    (a, b) = diagTrans (vertexL (a, b)) (tri (b - a - 1).toNat, tri ((b - a - 1).toNat + 1)) := by
  set k : ℕ := (b - a - 1).toNat
  have hk : (k : ℤ) = b - a - 1 := Int.toNat_of_nonneg (by omega)
  have h2v := two_mul_vertexL_apply a b
  have h2t := two_mul_tri k
  rw [hk] at h2t
  rw [diagTrans_apply]
  refine Prod.ext ?_ ?_
  · linarith
  · rw [tri_succ, hk]
    linarith

/-- Every point `p` with `p.2 < p.1` satisfies `p = diagTrans (vertexL p) (tri (k + 1), tri k)`
for `k = (p.1 - p.2 - 1).toNat`. -/
theorem diagTrans_tri_eq_of_gt {a b : ℤ} (h : b < a) :
    (a, b) = diagTrans (vertexL (a, b)) (tri ((a - b - 1).toNat + 1), tri (a - b - 1).toNat) := by
  set k : ℕ := (a - b - 1).toNat
  have hk : (k : ℤ) = a - b - 1 := Int.toNat_of_nonneg (by omega)
  have h2v := two_mul_vertexL_apply a b
  have h2t := two_mul_tri k
  rw [hk] at h2t
  rw [diagTrans_apply]
  refine Prod.ext ?_ ?_
  · rw [tri_succ, hk]
    linarith
  · linarith

/-- The set of represented integers in `orbitL (0, 0)` is exactly the set of triangular numbers
`{T_k : k ≥ 0}`. -/
theorem repIntL_zero_eq : repIntL (0, 0) = Set.range tri := by
  ext r
  rw [mem_repIntL_iff, Set.mem_range]
  constructor
  · rintro ⟨q, hq, rfl | rfl⟩
    · rcases (mem_orbitL_zero_iff q).mp hq with rfl | ⟨k, rfl | rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨k, rfl⟩
      · exact ⟨k + 1, rfl⟩
    · rcases (mem_orbitL_zero_iff q).mp hq with rfl | ⟨k, rfl | rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨k + 1, rfl⟩
      · exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(tri k, tri (k + 1)), tri_pair_mem_orbitL_zero k, Or.inl rfl⟩

end TriangularLadder

section TheoremMainStatements

/-- Each `orbitL (a, b)` has a unique diagonal first element `(m, m)` with `m ≤ min x y` for every
`(x, y) ∈ orbitL (a, b)`. -/
theorem theoremMain_one (a b : ℤ) :
    ∃! m : ℤ, (m, m) ∈ orbitL (a, b) ∧ ∀ p ∈ orbitL (a, b), m ≤ min p.1 p.2 := by
  refine ⟨vertexL (a, b), ⟨diag_vertexL_mem_orbitL (a, b), ?_⟩, ?_⟩
  · intro p hp
    have hle := vertexL_le_of_mem_orbitL hp
    exact le_min hle.1 hle.2
  · rintro m ⟨hm, _⟩
    exact vertexL_eq_of_diag_mem_orbitL hm

/-- Every nonzero point in `orbitL (0, 0)` is `(tri k, tri (k + 1))` or `(tri (k + 1), tri k)`
for some `k : ℕ`, and conversely. -/
theorem theoremMain_two (p : ℤ × ℤ) :
    (p ∈ orbitL (0, 0) ∧ p ≠ (0, 0)) ↔
      ∃ k : ℕ, p = (tri k, tri (k + 1)) ∨ p = (tri (k + 1), tri k) := by
  rw [mem_orbitL_zero_iff]
  constructor
  · rintro ⟨rfl | h, hne⟩
    · exact absurd rfl hne
    · exact h
  · rintro ⟨k, rfl | rfl⟩
    · refine ⟨Or.inr ⟨k, Or.inl rfl⟩, ?_⟩
      intro h0
      have h1 : tri (k + 1) = 0 := congrArg Prod.snd h0
      have hgt : tri 0 < tri (k + 1) := tri_strictMono (Nat.succ_pos k)
      rw [tri_zero] at hgt
      omega
    · refine ⟨Or.inr ⟨k, Or.inr rfl⟩, ?_⟩
      intro h0
      have h1 : tri (k + 1) = 0 := congrArg Prod.fst h0
      have hgt : tri 0 < tri (k + 1) := tri_strictMono (Nat.succ_pos k)
      rw [tri_zero] at hgt
      omega

/-- Every point `(x, y) ∈ orbitL (0, 0)` lies on the parabola $x + y = (x - y)^2$. -/
theorem theoremMain_three (p : ℤ × ℤ) (hp : p ∈ orbitL (0, 0)) :
    p.1 + p.2 = (p.1 - p.2) ^ 2 :=
  (mem_orbitL_zero_iff_parabola p).mp hp

/-- Every `orbitL (a, b)` is a diagonal translate of `orbitL (0, 0)`. -/
theorem theoremMain_four (a b : ℤ) :
    ∃ m : ℤ, orbitL (a, b) = diagTrans m '' orbitL (0, 0) :=
  ⟨vertexL (a, b), orbitL_eq_diagTrans_orbitL_zero (a, b)⟩

/-- Every lattice point `(a, b)` lies in `orbitL (m, m)` where $m = \frac{1}{2}(a + b - (a - b)^2)$
is the unique diagonal vertex of `orbitL (a, b)`. -/
theorem theoremMain_five (a b : ℤ) :
    orbitL (a, b) = orbitL (vertexL (a, b), vertexL (a, b)) ∧
      2 * vertexL (a, b) = a + b - (a - b) ^ 2 :=
  ⟨(orbitL_eq_of_mem (diag_vertexL_mem_orbitL (a, b))).symm, two_mul_vertexL_apply a b⟩

/-- The diagonal parabolas `orbitL (m, m)` (`m : ℤ`) cover $\mathbb{Z} \times \mathbb{Z}$. -/
theorem theoremMain_partition_iUnion :
    (⋃ m : ℤ, orbitL (m, m)) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨vertexL p, orbitL_symm (diag_vertexL_mem_orbitL p)⟩

/-- Distinct diagonal vertices generate disjoint $L$-orbits. -/
theorem theoremMain_partition_pairwiseDisjoint :
    Pairwise (fun m₁ m₂ : ℤ ↦ Disjoint (orbitL (m₁, m₁)) (orbitL (m₂, m₂))) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have h1 := vertexL_eq_of_mem_orbitL hp₁
  have h2 := vertexL_eq_of_mem_orbitL hp₂
  simp only [vertexL_diag] at h1 h2
  exact hne (h1.symm.trans h2)

/-- The diagonal parabolas `orbitL (m, m)` (`m ∈ ℤ`) form a `Setoid.IsPartition` of
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem isPartition_range_orbitL_diag :
    Setoid.IsPartition (Set.range (fun m : ℤ ↦ orbitL (m, m))) := by
  constructor
  · rintro ⟨m, hm⟩
    dsimp only at hm
    have hmem : (m, m) ∈ orbitL (m, m) := self_mem_orbitL (m, m)
    rw [hm] at hmem
    exact hmem
  · intro p
    refine ⟨orbitL (vertexL p, vertexL p), ⟨⟨vertexL p, rfl⟩,
      orbitL_symm (diag_vertexL_mem_orbitL p)⟩, ?_⟩
    rintro S ⟨⟨m, rfl⟩, hpm⟩
    have hv := vertexL_eq_of_mem_orbitL hpm
    simp only [vertexL_diag] at hv
    rw [hv]

/-- The range of `orbitL` equals the range of `fun m : ℤ ↦ orbitL (m, m)`. -/
theorem range_orbitL_eq_range_diag :
    Set.range orbitL = Set.range (fun m : ℤ ↦ orbitL (m, m)) := by
  ext S
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨vertexL p, (orbitL_eq_of_mem (diag_vertexL_mem_orbitL p))⟩
  · rintro ⟨m, rfl⟩
    exact ⟨(m, m), rfl⟩

/-- The family of all `orbitL p` forms a `Setoid.IsPartition` of $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isPartition_range_orbitL : Setoid.IsPartition (Set.range orbitL) := by
  rw [range_orbitL_eq_range_diag]
  exact isPartition_range_orbitL_diag

/-- Summary statement of the parabolic lattice partition: the union of `orbitL (m, m)` over
`m : ℤ` is `Set.univ` and distinct diagonal parabolas are pairwise disjoint. -/
theorem theoremMain_partition :
    (⋃ m : ℤ, orbitL (m, m)) = Set.univ ∧
      Pairwise (fun m₁ m₂ : ℤ ↦ Disjoint (orbitL (m₁, m₁)) (orbitL (m₂, m₂))) :=
  ⟨theoremMain_partition_iUnion, theoremMain_partition_pairwiseDisjoint⟩

end TheoremMainStatements

end Papers.arxiv_2403_14894
