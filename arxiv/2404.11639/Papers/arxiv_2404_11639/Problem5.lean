module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 49th Annual
   United States of America Mathematical Olympiad", arXiv:2404.11639 (v1),
   https://arxiv.org/abs/2404.11639v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Number of Overdetermined Subsets

A finite set $S \subset \mathbb{R}^2$ of points in the coordinate plane is *overdetermined*
(`IsOverdetermined S`) if $|S| \ge 2$ and there exists a nonzero polynomial $P \in \mathbb{R}[X]$
of degree at most $|S| - 2$ such that $P(x) = y$ for every $(x, y) \in S$. Following Béla Bajnok's
report on the 49th Annual United States of America Mathematical Olympiad (`arXiv:2404.11639v1`,
Problem 5), this module proves under standard Lean axioms that for every integer $n \ge 2$, the
largest number of overdetermined subsets of a non-overdetermined $n$-element set in $\mathbb{R}^2$
is $2^{n-1} - n$.

The proof follows both halves of Bajnok's solution:

* **Extremal construction**: for $n \ge 2$, the set
  $A_n = \{(1, 2)\} \cup \{(2, 1), (3, 1), \dots, (n, 1)\}$ (`extremalSet n`) has cardinality $n$,
  unique interpolating polynomial
  $f_{A_n}(X) = 1 + \frac{1}{(n - 1)!} \prod_{k = 2}^n (k - X)$ (`extremalPoly n`) of degree
  $n - 1$, and is therefore not overdetermined; its overdetermined subsets are precisely the
  subsets of $\{(2, 1), \dots, (n, 1)\}$ of size at least $2$, of which there are
  $\sum_{m = 2}^{n - 1} \binom{n - 1}{m} = 2^{n - 1} - n$.
* **Stronger threshold induction**: writing $N_m(A)$ (`overdeterminedSubsetCountOfCard A m`) for
  the number of overdetermined $m$-element subsets of $A$, an induction on $n = |A| \ge m + 1$
  with fixed $m \ge 2$ shows that whenever $N_m(A) > \binom{n - 1}{m}$, every subset $B \subseteq A$
  with $|B| \ge m$ (and in particular $A$ itself) is overdetermined. Summing over
  $2 \le m \le n - 1$ yields the sharp bound $2^{n - 1} - n$.

## Main declarations

* `Papers.arxiv_2404_11639.IsOverdetermined`: predicate for an overdetermined finite point set in
  $\mathbb{R}^2$, with `isOverdetermined_def`, `isOverdetermined_iff`,
  `isOverdetermined_iff_degree`, and `isOverdetermined_iff_degree_lt`.
* `Papers.arxiv_2404_11639.interpolatingPoly`: Lagrange interpolating polynomial
  `Lagrange.interpolate S Prod.fst Prod.snd` on $S \subset \mathbb{R}^2$, with evaluation, degree
  bound, and uniqueness (`existsUnique_interpolatingPoly`).
* `Papers.arxiv_2404_11639.zeroOrdinatesPair`,
  `Papers.arxiv_2404_11639.interpolatingPoly_zeroOrdinatesPair`,
  `Papers.arxiv_2404_11639.not_isOverdetermined_zeroOrdinatesPair`,
  `Papers.arxiv_2404_11639.isOverdetermined_iff_interpolatingPoly`: boundary witness for the
  zero-polynomial case and the repaired interpolating-polynomial equivalence.
* `Papers.arxiv_2404_11639.overdeterminedSubsets`,
  `Papers.arxiv_2404_11639.overdeterminedSubsetCount`,
  `Papers.arxiv_2404_11639.overdeterminedSubsetsOfCard`,
  `Papers.arxiv_2404_11639.overdeterminedSubsetCountOfCard`: counts of overdetermined subsets and
  $m$-subsets.
* `Papers.arxiv_2404_11639.extremalSet`, `Papers.arxiv_2404_11639.extremalPoly`,
  `Papers.arxiv_2404_11639.interpolatingPoly_extremalSet`,
  `Papers.arxiv_2404_11639.not_isOverdetermined_extremalSet`,
  `Papers.arxiv_2404_11639.sum_Icc_choose_eq_two_pow_sub`,
  `Papers.arxiv_2404_11639.overdeterminedSubsetCount_extremalSet`: extremal family and identity.
* `Papers.arxiv_2404_11639.forall_subset_isOverdetermined_of_choose_lt`,
  `Papers.arxiv_2404_11639.isOverdetermined_of_choose_lt`,
  `Papers.arxiv_2404_11639.overdeterminedSubsetCount_le_of_not_isOverdetermined`,
  `Papers.arxiv_2404_11639.isOverdetermined_of_two_pow_sub_lt`,
  `Papers.arxiv_2404_11639.isGreatest_overdeterminedSubsetCount`: threshold theorem and extremal
  maximum $2^{n - 1} - n$.

## Source correspondence

* Problem statement: `USAMO2020toMathMag.tex`, line 181
  (`arXiv:2404.11639v1`, Problem 5) — `IsOverdetermined`, `overdeterminedSubsetCount`,
  `isGreatest_overdeterminedSubsetCount`.
* Interpolating polynomial characterization: line 185 — `interpolatingPoly`,
  `existsUnique_interpolatingPoly`, `not_exists_poly_of_not_injOn_fst`,
  `isOverdetermined_iff_interpolatingPoly`.
* Construction and binomial identity `\label{USAMO 5 identity}`: lines 187–190 — `extremalSet`,
  `extremalPoly`, `interpolatingPoly_extremalSet`, `not_isOverdetermined_extremalSet`,
  `sum_Icc_choose_eq_two_pow_sub`, `overdeterminedSubsetCount_extremalSet`.
* Threshold theorem and induction on $n$: lines 192–202 —
  `forall_subset_isOverdetermined_of_choose_lt`, `isOverdetermined_of_choose_lt`,
  `isOverdetermined_of_two_pow_sub_lt`, `overdeterminedSubsetCount_le_of_not_isOverdetermined`.

## Formalization Notes

* Line 185 of `USAMO2020toMathMag.tex` (`arXiv:2404.11639v1`)
  characterizes overdetermined sets by saying that $S$ is overdetermined if and only if $|S| \ge 2$
  and its interpolating polynomial $f_S$ has degree at most $|S| - 2$, omitting the requirement
  $f_S \ne 0$ from the definition in line 181. When all points of $S$ lie on the $x$-axis, as for
  `zeroOrdinatesPair` $= \{(1, 0), (2, 0)\}$, we have $|S| = 2$, distinct $x$-coordinates, and
  $f_S = 0$ (whose degree is $\bot \le 0$ and `natDegree` is $0 \le |S| - 2$), yet no nonzero
  polynomial of degree $0$ vanishes at both $1$ and $2$, so `¬ IsOverdetermined zeroOrdinatesPair`.
  Adding `interpolatingPoly S ≠ 0` gives the sharp equivalence
  `isOverdetermined_iff_interpolatingPoly`. The remainder of the proof in lines 187–202 is
  unaffected because every overdetermined subset constructed or invoked there carries a nonzero
  interpolating polynomial.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2404_11639

/-! ### Overdetermined Sets and Interpolating Polynomials -/

/-- A finite set `S` of points in the coordinate plane is *overdetermined* if `2 ≤ S.card` and
there exists a nonzero polynomial `P : ℝ[X]` of degree at most `S.card - 2` passing through every
point `(x, y) ∈ S`. -/
def IsOverdetermined (S : Finset (ℝ × ℝ)) : Prop :=
  2 ≤ S.card ∧ ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree ≤ S.card - 2 ∧
    ∀ p ∈ S, P.eval p.1 = p.2

/-- Definitional unfolding of `IsOverdetermined`. -/
theorem isOverdetermined_def (S : Finset (ℝ × ℝ)) :
    IsOverdetermined S =
      (2 ≤ S.card ∧ ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree ≤ S.card - 2 ∧
        ∀ p ∈ S, P.eval p.1 = p.2) := by
  rfl

/-- Characterization of `IsOverdetermined` by cardinality and existence of a nonzero low-degree
interpolating polynomial. -/
@[simp, grind =]
theorem isOverdetermined_iff {S : Finset (ℝ × ℝ)} :
    IsOverdetermined S ↔
      2 ≤ S.card ∧ ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree ≤ S.card - 2 ∧
        ∀ p ∈ S, P.eval p.1 = p.2 := by
  rfl

/-- Characterization of `IsOverdetermined` using `Polynomial.degree ≤ S.card - 2`. -/
theorem isOverdetermined_iff_degree {S : Finset (ℝ × ℝ)} :
    IsOverdetermined S ↔
      2 ≤ S.card ∧ ∃ P : ℝ[X], P ≠ 0 ∧ P.degree ≤ ((S.card - 2 : ℕ) : WithBot ℕ) ∧
        ∀ p ∈ S, P.eval p.1 = p.2 := by
  simp only [isOverdetermined_iff]
  constructor
  · rintro ⟨hcard, P, hPne, hdeg, heval⟩
    exact ⟨hcard, P, hPne, Polynomial.degree_le_of_natDegree_le hdeg, heval⟩
  · rintro ⟨hcard, P, hPne, hdeg, heval⟩
    exact ⟨hcard, P, hPne, Polynomial.natDegree_le_of_degree_le hdeg, heval⟩

/-- Characterization of `IsOverdetermined` using strict bound `Polynomial.degree < S.card - 1`. -/
theorem isOverdetermined_iff_degree_lt {S : Finset (ℝ × ℝ)} :
    IsOverdetermined S ↔
      2 ≤ S.card ∧ ∃ P : ℝ[X], P ≠ 0 ∧ P.degree < ((S.card - 1 : ℕ) : WithBot ℕ) ∧
        ∀ p ∈ S, P.eval p.1 = p.2 := by
  simp only [isOverdetermined_iff]
  constructor
  · rintro ⟨hcard, P, hPne, hdeg, heval⟩
    refine ⟨hcard, P, hPne, ?_, heval⟩
    rw [Polynomial.degree_eq_natDegree hPne, Nat.cast_lt]
    omega
  · rintro ⟨hcard, P, hPne, hdeg, heval⟩
    refine ⟨hcard, P, hPne, ?_, heval⟩
    rw [Polynomial.degree_eq_natDegree hPne, Nat.cast_lt] at hdeg
    omega

/-- The empty set is not overdetermined. -/
theorem not_isOverdetermined_empty : ¬ IsOverdetermined ∅ := by
  simp

/-- A singleton set is not overdetermined. -/
theorem not_isOverdetermined_singleton (p : ℝ × ℝ) : ¬ IsOverdetermined {p} := by
  simp

/-- Every overdetermined set has at least two elements. -/
theorem IsOverdetermined.two_le_card {S : Finset (ℝ × ℝ)} (h : IsOverdetermined S) :
    2 ≤ S.card :=
  h.1

/-- Any finite set of points interpolated by a polynomial has pairwise distinct `x`-coordinates. -/
theorem injOn_fst_of_forall_eval_eq {S : Finset (ℝ × ℝ)} {P : ℝ[X]}
    (hP : ∀ p ∈ S, P.eval p.1 = p.2) : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := by
  intro p hp q hq hpq
  have hp2 : P.eval p.1 = p.2 := hP p (Finset.mem_coe.mp hp)
  have hq2 : P.eval q.1 = q.2 := hP q (Finset.mem_coe.mp hq)
  ext
  · exact hpq
  · rw [← hp2, ← hq2, hpq]

/-- An overdetermined set has pairwise distinct `x`-coordinates. -/
theorem IsOverdetermined.injOn_fst {S : Finset (ℝ × ℝ)} (h : IsOverdetermined S) :
    Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := by
  rcases h with ⟨_, P, _, _, heval⟩
  exact injOn_fst_of_forall_eval_eq heval

/-- Sets containing distinct points with the same `x`-coordinate admit no interpolating polynomial
of any degree. -/
theorem not_exists_poly_of_not_injOn_fst {S : Finset (ℝ × ℝ)}
    (h : ¬ Set.InjOn Prod.fst (S : Set (ℝ × ℝ))) :
    ¬ ∃ P : ℝ[X], ∀ p ∈ S, P.eval p.1 = p.2 := by
  rintro ⟨P, hP⟩
  exact h (injOn_fst_of_forall_eval_eq hP)

/-- The canonical Lagrange interpolating polynomial on `S` with nodes `Prod.fst` and values
`Prod.snd`. -/
noncomputable def interpolatingPoly (S : Finset (ℝ × ℝ)) : ℝ[X] := by
  classical
  exact Lagrange.interpolate S Prod.fst Prod.snd

/-- Compatibility of `interpolatingPoly` with any `DecidableEq` instance on `ℝ × ℝ`. -/
theorem interpolatingPoly_eq_lagrange [dec : DecidableEq (ℝ × ℝ)] (S : Finset (ℝ × ℝ)) :
    interpolatingPoly S = Lagrange.interpolate S Prod.fst Prod.snd := by
  have h : ∀ d₁ d₂ : DecidableEq (ℝ × ℝ),
      @Lagrange.interpolate ℝ _ (ℝ × ℝ) d₁ S Prod.fst Prod.snd =
        @Lagrange.interpolate ℝ _ (ℝ × ℝ) d₂ S Prod.fst Prod.snd := by
    intro d₁ d₂
    rw [Subsingleton.elim d₁ d₂]
  exact h _ dec

/-- The interpolating polynomial of the empty set is `0`. -/
@[simp, grind =]
theorem interpolatingPoly_empty : interpolatingPoly ∅ = 0 := by
  classical
  rw [interpolatingPoly_eq_lagrange, Lagrange.interpolate_empty]

/-- The interpolating polynomial of a singleton `{(x, y)}` is the constant `C y`. -/
@[simp, grind =]
theorem interpolatingPoly_singleton (p : ℝ × ℝ) :
    interpolatingPoly {p} = Polynomial.C p.2 := by
  classical
  rw [interpolatingPoly_eq_lagrange, Lagrange.interpolate_singleton]

/-- When the `x`-coordinates of `S` are pairwise distinct, `interpolatingPoly S` takes value `y`
at `x` for every `(x, y) ∈ S`. -/
theorem eval_interpolatingPoly {S : Finset (ℝ × ℝ)}
    (hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ))) {p : ℝ × ℝ} (hp : p ∈ S) :
    (interpolatingPoly S).eval p.1 = p.2 := by
  classical
  rw [interpolatingPoly_eq_lagrange]
  exact Lagrange.eval_interpolate_at_node Prod.snd hinj hp

/-- When the `x`-coordinates of `S` are pairwise distinct, `interpolatingPoly S` has degree
strictly less than `S.card`. -/
theorem degree_interpolatingPoly_lt {S : Finset (ℝ × ℝ)}
    (hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ))) :
    (interpolatingPoly S).degree < S.card := by
  classical
  rw [interpolatingPoly_eq_lagrange]
  exact Lagrange.degree_interpolate_lt Prod.snd hinj

/-- When the `x`-coordinates of `S` are pairwise distinct, `(interpolatingPoly S).natDegree` is at
most `S.card - 1`. -/
theorem natDegree_interpolatingPoly_le {S : Finset (ℝ × ℝ)}
    (hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ))) :
    (interpolatingPoly S).natDegree ≤ S.card - 1 := by
  by_cases h0 : interpolatingPoly S = 0
  · simp [h0]
  · have hdeg := degree_interpolatingPoly_lt hinj
    rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hdeg
    omega

/-- Uniqueness of the interpolating polynomial among polynomials of degree strictly less than
`S.card`. -/
theorem eq_interpolatingPoly {S : Finset (ℝ × ℝ)}
    (hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ))) {P : ℝ[X]}
    (hdeg : P.degree < S.card) (heval : ∀ p ∈ S, P.eval p.1 = p.2) :
    P = interpolatingPoly S := by
  classical
  rw [interpolatingPoly_eq_lagrange]
  exact Lagrange.eq_interpolate_of_eval_eq Prod.snd hinj hdeg heval

/-- Uniqueness of the interpolating polynomial for nonempty `S` among polynomials with
`natDegree ≤ S.card - 1`. -/
theorem eq_interpolatingPoly_of_natDegree_le {S : Finset (ℝ × ℝ)} (hne : S.Nonempty)
    (hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ))) {P : ℝ[X]}
    (hdeg : P.natDegree ≤ S.card - 1) (heval : ∀ p ∈ S, P.eval p.1 = p.2) :
    P = interpolatingPoly S := by
  refine eq_interpolatingPoly hinj ?_ heval
  by_cases hP : P = 0
  · rw [hP, Polynomial.degree_zero, Nat.cast_withBot]
    exact WithBot.bot_lt_coe S.card
  · rw [Polynomial.degree_eq_natDegree hP, Nat.cast_lt]
    have hpos : 0 < S.card := hne.card_pos
    omega

/-- Existence and uniqueness of the interpolating polynomial of degree at most `S.card - 1` for
every nonempty finite set `S` with distinct `x`-coordinates. -/
theorem existsUnique_interpolatingPoly {S : Finset (ℝ × ℝ)} (hne : S.Nonempty)
    (hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ))) :
    ∃! P : ℝ[X], P.natDegree ≤ S.card - 1 ∧ ∀ p ∈ S, P.eval p.1 = p.2 :=
  ⟨interpolatingPoly S,
    ⟨natDegree_interpolatingPoly_le hinj, fun _ hp ↦ eval_interpolatingPoly hinj hp⟩,
    fun _ ⟨hdeg, heval⟩ ↦ eq_interpolatingPoly_of_natDegree_le hne hinj hdeg heval⟩

/-! ### Boundary Counterexample and Repaired Interpolating-Polynomial Characterization -/

/-- The two-point set `{(1, 0), (2, 0)}` on the `x`-axis, whose interpolating polynomial is `0` of
degree `⊥ ≤ 0`, showing that `interpolatingPoly S ≠ 0` is required to characterize
`IsOverdetermined S`. -/
noncomputable def zeroOrdinatesPair : Finset (ℝ × ℝ) := {(1, 0), (2, 0)}

/-- `zeroOrdinatesPair` has cardinality `2`. -/
theorem card_zeroOrdinatesPair : zeroOrdinatesPair.card = 2 := by
  have hne : ((1 : ℝ), (0 : ℝ)) ≠ ((2 : ℝ), (0 : ℝ)) := by norm_num
  rw [zeroOrdinatesPair, Finset.card_pair hne]

/-- The points of `zeroOrdinatesPair` have distinct `x`-coordinates. -/
theorem injOn_fst_zeroOrdinatesPair :
    Set.InjOn Prod.fst (zeroOrdinatesPair : Set (ℝ × ℝ)) := by
  intro p hp q hq hpq
  simp only [zeroOrdinatesPair, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · rfl
  · norm_num at hpq
  · norm_num at hpq
  · rfl

/-- The interpolating polynomial of `zeroOrdinatesPair` is `0`. -/
theorem interpolatingPoly_zeroOrdinatesPair :
    interpolatingPoly zeroOrdinatesPair = 0 := by
  symm
  refine eq_interpolatingPoly injOn_fst_zeroOrdinatesPair ?_ ?_
  · rw [Polynomial.degree_zero, card_zeroOrdinatesPair, Nat.cast_withBot]
    exact WithBot.bot_lt_coe 2
  · intro p hp
    simp only [zeroOrdinatesPair, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp

/-- `zeroOrdinatesPair` satisfies the degree bound `(interpolatingPoly S).natDegree ≤ S.card - 2`
even though it is not overdetermined. -/
theorem natDegree_interpolatingPoly_zeroOrdinatesPair :
    (interpolatingPoly zeroOrdinatesPair).natDegree ≤ zeroOrdinatesPair.card - 2 := by
  simp [interpolatingPoly_zeroOrdinatesPair, card_zeroOrdinatesPair]

/-- `zeroOrdinatesPair` is not overdetermined, because no nonzero constant polynomial vanishes at
both `1` and `2`. -/
theorem not_isOverdetermined_zeroOrdinatesPair : ¬ IsOverdetermined zeroOrdinatesPair := by
  rintro ⟨_, P, hPne, hdeg, heval⟩
  have hlt : P.degree < (zeroOrdinatesPair.card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hPne, card_zeroOrdinatesPair, Nat.cast_lt]
    rw [card_zeroOrdinatesPair] at hdeg
    omega
  have hP0 := eq_interpolatingPoly injOn_fst_zeroOrdinatesPair hlt heval
  rw [interpolatingPoly_zeroOrdinatesPair] at hP0
  exact hPne hP0

/-- Sharp repaired characterization of `IsOverdetermined`: `S` is overdetermined if and only if
`2 ≤ S.card`, its `x`-coordinates are distinct, `interpolatingPoly S ≠ 0`, and
`(interpolatingPoly S).natDegree ≤ S.card - 2`. -/
theorem isOverdetermined_iff_interpolatingPoly (S : Finset (ℝ × ℝ)) :
    IsOverdetermined S ↔
      2 ≤ S.card ∧ Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) ∧
        interpolatingPoly S ≠ 0 ∧ (interpolatingPoly S).natDegree ≤ S.card - 2 := by
  constructor
  · intro h
    rcases h with ⟨hcard, P, hPne, hdeg, heval⟩
    have hinj := injOn_fst_of_forall_eval_eq heval
    have hlt : P.degree < S.card := by
      rw [Polynomial.degree_eq_natDegree hPne, Nat.cast_lt]
      omega
    have hPeq : P = interpolatingPoly S := eq_interpolatingPoly hinj hlt heval
    exact ⟨hcard, hinj, hPeq ▸ hPne, hPeq ▸ hdeg⟩
  · rintro ⟨hcard, hinj, hne, hdeg⟩
    exact ⟨hcard, interpolatingPoly S, hne, hdeg, fun _ hp ↦ eval_interpolatingPoly hinj hp⟩

/-- Conditional characterization of `IsOverdetermined` when the `x`-coordinates of `S` are
already known to be pairwise distinct. -/
theorem isOverdetermined_iff_interpolatingPoly_of_injOn {S : Finset (ℝ × ℝ)}
    (hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ))) :
    IsOverdetermined S ↔
      2 ≤ S.card ∧ interpolatingPoly S ≠ 0 ∧ (interpolatingPoly S).natDegree ≤ S.card - 2 := by
  rw [isOverdetermined_iff_interpolatingPoly]
  exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ ↦ ⟨h1, hinj, h3, h4⟩⟩

/-! ### Counting Overdetermined Subsets -/

/-- The finite set of all overdetermined subsets of `A`. -/
noncomputable def overdeterminedSubsets (A : Finset (ℝ × ℝ)) : Finset (Finset (ℝ × ℝ)) := by
  classical
  exact A.powerset.filter IsOverdetermined

/-- Compatibility of `overdeterminedSubsets` with any `DecidablePred IsOverdetermined`. -/
theorem overdeterminedSubsets_eq_filter {_ : DecidablePred IsOverdetermined} (A : Finset (ℝ × ℝ)) :
    overdeterminedSubsets A = A.powerset.filter IsOverdetermined := by
  classical
  ext B
  simp only [overdeterminedSubsets, Finset.mem_filter]

/-- Membership characterization for `overdeterminedSubsets`. -/
@[simp, grind =]
theorem mem_overdeterminedSubsets_iff {A B : Finset (ℝ × ℝ)} :
    B ∈ overdeterminedSubsets A ↔ B ⊆ A ∧ IsOverdetermined B := by
  classical
  simp only [overdeterminedSubsets, Finset.mem_filter, Finset.mem_powerset]

/-- The number of overdetermined subsets of a finite point set `A`. -/
noncomputable def overdeterminedSubsetCount (A : Finset (ℝ × ℝ)) : ℕ :=
  (overdeterminedSubsets A).card

/-- Definitional unfolding of `overdeterminedSubsetCount`. -/
theorem overdeterminedSubsetCount_def (A : Finset (ℝ × ℝ)) :
    overdeterminedSubsetCount A = (overdeterminedSubsets A).card := by
  rfl

/-- Filter-cardinality expression for `overdeterminedSubsetCount`. -/
theorem overdeterminedSubsetCount_eq_card_filter {_ : DecidablePred IsOverdetermined}
    (A : Finset (ℝ × ℝ)) :
    overdeterminedSubsetCount A = (A.powerset.filter IsOverdetermined).card := by
  rw [overdeterminedSubsetCount_def, overdeterminedSubsets_eq_filter]

/-- The finite set of all overdetermined `m`-element subsets of `A`. -/
noncomputable def overdeterminedSubsetsOfCard (A : Finset (ℝ × ℝ)) (m : ℕ) :
    Finset (Finset (ℝ × ℝ)) := by
  classical
  exact (A.powersetCard m).filter IsOverdetermined

/-- Membership characterization for `overdeterminedSubsetsOfCard`. -/
@[simp, grind =]
theorem mem_overdeterminedSubsetsOfCard_iff {A B : Finset (ℝ × ℝ)} {m : ℕ} :
    B ∈ overdeterminedSubsetsOfCard A m ↔ B ⊆ A ∧ B.card = m ∧ IsOverdetermined B := by
  classical
  simp only [overdeterminedSubsetsOfCard, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- The number of overdetermined `m`-element subsets of `A`. -/
noncomputable def overdeterminedSubsetCountOfCard (A : Finset (ℝ × ℝ)) (m : ℕ) : ℕ :=
  (overdeterminedSubsetsOfCard A m).card

/-- Definitional unfolding of `overdeterminedSubsetCountOfCard`. -/
theorem overdeterminedSubsetCountOfCard_def (A : Finset (ℝ × ℝ)) (m : ℕ) :
    overdeterminedSubsetCountOfCard A m = (overdeterminedSubsetsOfCard A m).card := by
  rfl

/-- Decomposition of `overdeterminedSubsetCount A` by subset cardinality `m ∈ [2, A.card]`. -/
theorem overdeterminedSubsetCount_eq_sum_Icc (A : Finset (ℝ × ℝ)) :
    overdeterminedSubsetCount A =
      ∑ m ∈ Finset.Icc 2 A.card, overdeterminedSubsetCountOfCard A m := by
  have hbi :
      overdeterminedSubsets A =
        (Finset.Icc 2 A.card).biUnion (overdeterminedSubsetsOfCard A) := by
    ext B
    simp only [mem_overdeterminedSubsets_iff, Finset.mem_biUnion, Finset.mem_Icc,
      mem_overdeterminedSubsetsOfCard_iff]
    constructor
    · rintro ⟨hBA, hB⟩
      exact ⟨B.card, ⟨hB.two_le_card, Finset.card_le_card hBA⟩, hBA, rfl, hB⟩
    · rintro ⟨_, _, hBA, _, hB⟩
      exact ⟨hBA, hB⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.Icc 2 A.card : Set ℕ) (overdeterminedSubsetsOfCard A) := by
    intro m₁ _ m₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    rw [mem_overdeterminedSubsetsOfCard_iff] at hB₁ hB₂
    exact hne (hB₁.2.1.symm.trans hB₂.2.1)
  rw [overdeterminedSubsetCount_def, hbi, Finset.card_biUnion hdisj]
  rfl

/-- If `A` is not overdetermined, it has `0` overdetermined subsets of cardinality `A.card`. -/
theorem overdeterminedSubsetCountOfCard_self_of_not_isOverdetermined {A : Finset (ℝ × ℝ)}
    (hnot : ¬ IsOverdetermined A) : overdeterminedSubsetCountOfCard A A.card = 0 := by
  rw [overdeterminedSubsetCountOfCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro B hB
  rw [mem_overdeterminedSubsetsOfCard_iff] at hB
  have hBA : B = A := Finset.eq_of_subset_of_card_le hB.1 (le_of_eq hB.2.1.symm)
  exact hnot (hBA ▸ hB.2.2)

/-! ### Extremal Construction and Binomial Identity -/

/-- The `(n - 1)`-point horizontal segment `{(2, 1), (3, 1), ..., (n, 1)}` inside the extremal
construction. -/
noncomputable def extremalBase (n : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.Icc 2 n).image fun k : ℕ ↦ ((k : ℝ), (1 : ℝ))

/-- The non-overdetermined `n`-point configuration `{(1, 2)} ∪ {(2, 1), ..., (n, 1)}`. -/
noncomputable def extremalSet (n : ℕ) : Finset (ℝ × ℝ) :=
  insert (1, 2) (extremalBase n)

/-- The explicit interpolating polynomial of `extremalSet n`:
`1 + ((n - 1)! : ℝ)⁻¹ • ∏ k ∈ Finset.Icc 2 n, (Polynomial.C (k : ℝ) - Polynomial.X)`. -/
noncomputable def extremalPoly (n : ℕ) : ℝ[X] :=
  1 + ((Nat.factorial (n - 1) : ℝ)⁻¹) •
    ∏ k ∈ Finset.Icc 2 n, (Polynomial.C (k : ℝ) - Polynomial.X)

private lemma one_two_notMem_extremalBase (n : ℕ) :
    ((1 : ℝ), (2 : ℝ)) ∉ extremalBase n := by
  simp only [extremalBase, Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
  intro k _ hk
  have h2 : (1 : ℝ) = 2 := congrArg Prod.fst hk |> fun _ ↦ congrArg Prod.snd hk
  norm_num at h2

private lemma inj_nat_pair :
    Function.Injective fun k : ℕ ↦ ((k : ℝ), (1 : ℝ)) := by
  intro k₁ k₂ h
  exact Nat.cast_injective (congrArg Prod.fst h)

/-- For `2 ≤ n`, `extremalBase n` has cardinality `n - 1`. -/
theorem card_extremalBase {n : ℕ} (hn : 2 ≤ n) : (extremalBase n).card = n - 1 := by
  rw [extremalBase, Finset.card_image_of_injective _ inj_nat_pair, Nat.card_Icc]
  omega

/-- For `2 ≤ n`, `extremalSet n` has cardinality `n`. -/
theorem card_extremalSet {n : ℕ} (hn : 2 ≤ n) : (extremalSet n).card = n := by
  rw [extremalSet, Finset.card_insert_of_notMem (one_two_notMem_extremalBase n),
    card_extremalBase hn]
  omega

/-- The points of `extremalSet n` have pairwise distinct `x`-coordinates. -/
theorem injOn_fst_extremalSet (n : ℕ) :
    Set.InjOn Prod.fst (extremalSet n : Set (ℝ × ℝ)) := by
  intro p hp q hq hpq
  simp only [extremalSet, extremalBase, Finset.coe_insert, Finset.coe_image, Finset.coe_Icc,
    Set.mem_insert_iff, Set.mem_image, Set.mem_Icc] at hp hq
  rcases hp with rfl | ⟨k₁, hk₁, rfl⟩ <;> rcases hq with rfl | ⟨k₂, hk₂, rfl⟩
  · rfl
  · have hlt : (1 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 1 < k₂)
    linarith
  · have hlt : (1 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 1 < k₁)
    linarith
  · have hk : k₁ = k₂ := Nat.cast_injective hpq
    rw [hk]

private lemma prod_Icc_two_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ∏ k ∈ Finset.Icc 2 n, ((k : ℝ) - 1) = (Nat.factorial (n - 1) : ℝ) := by
  have hprod :
      ∏ k ∈ Finset.Icc 2 n, (k - 1) = ∏ j ∈ Finset.Icc 1 (n - 1), j := by
    refine Finset.prod_bij (fun k _ ↦ k - 1) ?hi ?hinj ?hsurj ?heq
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have hfact : ∏ j ∈ Finset.Icc 1 (n - 1), j = Nat.factorial (n - 1) := by
    have hIco : Finset.Icc 1 (n - 1) = Finset.Ico 1 ((n - 1) + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIco, Finset.prod_Ico_id_eq_factorial]
  have hcast :
      ∏ k ∈ Finset.Icc 2 n, ((k : ℝ) - 1) = ((∏ k ∈ Finset.Icc 2 n, (k - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := by
      simp only [Finset.mem_Icc] at hk
      omega
    rw [Nat.cast_sub hk1, Nat.cast_one]
  rw [hcast, hprod, hfact]

/-- `extremalPoly n` evaluates to `2` at `x = 1` when `2 ≤ n`. -/
theorem eval_extremalPoly_one {n : ℕ} (hn : 2 ≤ n) : (extremalPoly n).eval 1 = 2 := by
  rw [extremalPoly, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_smul,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]
  rw [prod_Icc_two_sub_one hn, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  norm_num

/-- `extremalPoly n` evaluates to `1` at `x = k` for every `k ∈ Finset.Icc 2 n`. -/
theorem eval_extremalPoly_of_mem_Icc {n k : ℕ} (hk : k ∈ Finset.Icc 2 n) :
    (extremalPoly n).eval (k : ℝ) = 1 := by
  rw [extremalPoly, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_smul,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]
  rw [Finset.prod_eq_zero hk (sub_self (k : ℝ)), mul_zero, add_zero]

private lemma prod_Icc_C_sub_X_eq (n : ℕ) :
    ∏ k ∈ Finset.Icc 2 n, (Polynomial.C (k : ℝ) - Polynomial.X) =
      ((-1 : ℝ) ^ (Finset.Icc 2 n).card) •
        ∏ k ∈ Finset.Icc 2 n, (Polynomial.X - Polynomial.C (k : ℝ)) := by
  have hneg :
      (∏ k ∈ Finset.Icc 2 n, (Polynomial.C (k : ℝ) - Polynomial.X)) =
        ∏ k ∈ Finset.Icc 2 n, -(Polynomial.X - Polynomial.C (k : ℝ)) := by
    refine Finset.prod_congr rfl fun k _ ↦ by ring
  rw [hneg, Finset.prod_neg, Polynomial.smul_eq_C_mul]
  simp

/-- For `2 ≤ n`, `extremalPoly n` has `natDegree = n - 1`. -/
theorem natDegree_extremalPoly {n : ℕ} (hn : 2 ≤ n) : (extremalPoly n).natDegree = n - 1 := by
  let P₀ : ℝ[X] := ∏ k ∈ Finset.Icc 2 n, (Polynomial.X - Polynomial.C (k : ℝ))
  have hP₀_deg : P₀.natDegree = n - 1 := by
    dsimp only [P₀]
    rw [Polynomial.natDegree_prod_of_monic (Finset.Icc 2 n)
      (fun k : ℕ ↦ Polynomial.X - Polynomial.C (k : ℝ))
      fun k _ ↦ Polynomial.monic_X_sub_C (k : ℝ)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
    omega
  let c : ℝ := ((Nat.factorial (n - 1) : ℝ)⁻¹) * (-1 : ℝ) ^ (Finset.Icc 2 n).card
  have hc : c ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ?_
    exact pow_ne_zero _ (by norm_num)
  have heq : extremalPoly n = 1 + Polynomial.C c * P₀ := by
    rw [extremalPoly, prod_Icc_C_sub_X_eq, smul_smul, Polynomial.smul_eq_C_mul]
  have hdeg_right : (Polynomial.C c * P₀).natDegree = n - 1 := by
    rw [Polynomial.natDegree_C_mul hc, hP₀_deg]
  have hdeg_lt : (1 : ℝ[X]).natDegree < (Polynomial.C c * P₀).natDegree := by
    rw [Polynomial.natDegree_one, hdeg_right]
    omega
  rw [heq, Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_lt, hdeg_right]

/-- For `2 ≤ n`, `extremalPoly n` is nonzero. -/
theorem extremalPoly_ne_zero {n : ℕ} (hn : 2 ≤ n) : extremalPoly n ≠ 0 := by
  intro h0
  have hdeg := natDegree_extremalPoly hn
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

/-- For `2 ≤ n`, `extremalPoly n` is the Lagrange interpolating polynomial of `extremalSet n`. -/
theorem interpolatingPoly_extremalSet {n : ℕ} (hn : 2 ≤ n) :
    interpolatingPoly (extremalSet n) = extremalPoly n := by
  symm
  refine eq_interpolatingPoly (injOn_fst_extremalSet n) ?_ ?_
  · rw [Polynomial.degree_eq_natDegree (extremalPoly_ne_zero hn), natDegree_extremalPoly hn,
      card_extremalSet hn, Nat.cast_lt]
    omega
  · intro p hp
    simp only [extremalSet, extremalBase, Finset.mem_insert, Finset.mem_image,
      Finset.mem_Icc] at hp
    rcases hp with rfl | ⟨k, hk, rfl⟩
    · exact eval_extremalPoly_one hn
    · exact eval_extremalPoly_of_mem_Icc (Finset.mem_Icc.mpr hk)

/-- For `2 ≤ n`, `extremalSet n` is not overdetermined. -/
theorem not_isOverdetermined_extremalSet {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsOverdetermined (extremalSet n) := by
  rw [isOverdetermined_iff_interpolatingPoly_of_injOn (injOn_fst_extremalSet n)]
  rintro ⟨_, _, hdeg⟩
  rw [interpolatingPoly_extremalSet hn, natDegree_extremalPoly hn, card_extremalSet hn] at hdeg
  omega

/-- A subset `B ⊆ extremalSet n` is overdetermined if and only if `(1, 2) ∉ B` and `2 ≤ B.card`. -/
theorem isOverdetermined_subset_extremalSet_iff {n : ℕ}
    {B : Finset (ℝ × ℝ)} (hB : B ⊆ extremalSet n) :
    IsOverdetermined B ↔ ((1 : ℝ), (2 : ℝ)) ∉ B ∧ 2 ≤ B.card := by
  constructor
  · intro hBod
    refine ⟨?_, hBod.two_le_card⟩
    intro hmem
    rcases hBod with ⟨hBcard, P, _, hdeg, heval⟩
    let B' := B.erase ((1 : ℝ), (2 : ℝ))
    have hB'_sub : B' ⊆ extremalBase n := by
      intro p hp
      have hp' := Finset.mem_erase.mp hp
      have hp_ext := hB hp'.2
      rw [extremalSet, Finset.mem_insert] at hp_ext
      exact hp_ext.resolve_left hp'.1
    have hB'_card : B'.card = B.card - 1 := Finset.card_erase_of_mem hmem
    have hB'_inj : Set.InjOn Prod.fst (B' : Set (ℝ × ℝ)) :=
      (injOn_fst_extremalSet n).mono
        (Finset.coe_subset.mpr ((Finset.erase_subset _ _).trans hB))
    have hP_sub : P - 1 = 0 := by
      by_contra hne
      have hdeg_lt : (P - 1).degree < B'.card := by
        have hnat : (P - 1).natDegree ≤ P.natDegree := by
          simpa using Polynomial.natDegree_sub_le P 1
        rw [Polynomial.degree_eq_natDegree hne, hB'_card, Nat.cast_lt]
        omega
      refine hne (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero B' hB'_inj hdeg_lt ?_)
      intro p hp
      have hp_ext := hB'_sub hp
      simp only [extremalBase, Finset.mem_image] at hp_ext
      rcases hp_ext with ⟨k, _, rfl⟩
      have hpB : ((k : ℝ), (1 : ℝ)) ∈ B := Finset.mem_of_mem_erase hp
      simp [heval _ hpB]
    have hP1 : P = 1 := sub_eq_zero.mp hP_sub
    have h12 := heval ((1 : ℝ), (2 : ℝ)) hmem
    rw [hP1, Polynomial.eval_one] at h12
    norm_num at h12
  · rintro ⟨hnot, hcard⟩
    have hB_base : B ⊆ extremalBase n := by
      intro p hp
      have hp_ext := hB hp
      rw [extremalSet, Finset.mem_insert] at hp_ext
      exact hp_ext.resolve_left (fun hpeq ↦ hnot (hpeq ▸ hp))
    refine ⟨hcard, 1, one_ne_zero, by simp, fun p hp ↦ ?_⟩
    have hp_base := hB_base hp
    simp only [extremalBase, Finset.mem_image] at hp_base
    rcases hp_base with ⟨k, _, rfl⟩
    simp

/-- For `2 ≤ n`, we have `n ≤ 2 ^ (n - 1)`. -/
theorem le_two_pow_pred {n : ℕ} (hn : 2 ≤ n) : n ≤ 2 ^ (n - 1) := by
  have hsum : ∑ m ∈ Finset.range ((n - 1) + 1), Nat.choose (n - 1) m = 2 ^ (n - 1) :=
    Nat.sum_range_choose (n - 1)
  have h01 : Finset.range 2 ⊆ Finset.range ((n - 1) + 1) := by
    intro m hm
    rw [Finset.mem_range] at hm ⊢
    omega
  have hle := Finset.sum_le_sum_of_subset (f := fun m ↦ Nat.choose (n - 1) m) h01
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_one_right,
    hsum] at hle
  omega

/-- Binomial tail identity: `∑ m ∈ Finset.Icc 2 (n - 1), Nat.choose (n - 1) m = 2 ^ (n - 1) - n`
for every `n ≥ 2`. -/
theorem sum_Icc_choose_eq_two_pow_sub {n : ℕ} (hn : 2 ≤ n) :
    ∑ m ∈ Finset.Icc 2 (n - 1), Nat.choose (n - 1) m = 2 ^ (n - 1) - n := by
  have hsum : ∑ m ∈ Finset.range ((n - 1) + 1), Nat.choose (n - 1) m = 2 ^ (n - 1) :=
    Nat.sum_range_choose (n - 1)
  have hpart :
      Finset.range ((n - 1) + 1) = Finset.range 2 ∪ Finset.Icc 2 (n - 1) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range 2) (Finset.Icc 2 (n - 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_range] at hm1
    rw [Finset.mem_Icc] at hm2
    omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.choose_zero_right, Nat.choose_one_right] at hsum
  omega

private lemma sum_Icc_two_eq_add_top (f : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ m ∈ Finset.Icc 2 n, f m = (∑ m ∈ Finset.Icc 2 (n - 1), f m) + f n := by
  have hIcc : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n ∉ Finset.Icc 2 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnot, add_comm]

/-- For `2 ≤ n`, `extremalSet n` has exactly `2 ^ (n - 1) - n` overdetermined subsets. -/
theorem overdeterminedSubsetCount_extremalSet {n : ℕ} (hn : 2 ≤ n) :
    overdeterminedSubsetCount (extremalSet n) = 2 ^ (n - 1) - n := by
  rw [overdeterminedSubsetCount_eq_sum_Icc, card_extremalSet hn,
    sum_Icc_two_eq_add_top _ hn]
  have htop := overdeterminedSubsetCountOfCard_self_of_not_isOverdetermined
    (not_isOverdetermined_extremalSet hn)
  rw [card_extremalSet hn] at htop
  rw [htop, add_zero, ← sum_Icc_choose_eq_two_pow_sub hn]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have heq : overdeterminedSubsetsOfCard (extremalSet n) m = (extremalBase n).powersetCard m := by
    ext B
    simp only [mem_overdeterminedSubsetsOfCard_iff, Finset.mem_powersetCard]
    rw [Finset.mem_Icc] at hm
    constructor
    · rintro ⟨hBsub, hBcard, hBod⟩
      have hnot := ((isOverdetermined_subset_extremalSet_iff hBsub).mp hBod).1
      refine ⟨fun p hp ↦ ?_, hBcard⟩
      have hp_ext := hBsub hp
      rw [extremalSet, Finset.mem_insert] at hp_ext
      exact hp_ext.resolve_left (fun hpeq ↦ hnot (hpeq ▸ hp))
    · rintro ⟨hBbase, hBcard⟩
      have hBsub : B ⊆ extremalSet n := hBbase.trans (Finset.subset_insert _ _)
      have hnot : ((1 : ℝ), (2 : ℝ)) ∉ B :=
        fun hmem ↦ one_two_notMem_extremalBase n (hBbase hmem)
      exact ⟨hBsub, hBcard, (isOverdetermined_subset_extremalSet_iff hBsub).mpr ⟨hnot, by omega⟩⟩
  rw [overdeterminedSubsetCountOfCard_def, heq, Finset.card_powersetCard, card_extremalBase hn]

/-! ### Stronger Threshold Induction and Extremality -/

private lemma base_case_forall_subset_isOverdetermined
    {m : ℕ} (hm : 2 ≤ m) {A : Finset (ℝ × ℝ)} (hA : A.card = m + 1)
    (hN : 1 < overdeterminedSubsetCountOfCard A m) :
    ∀ B ⊆ A, m ≤ B.card → IsOverdetermined B := by
  rw [overdeterminedSubsetCountOfCard_def, Finset.one_lt_card_iff] at hN
  rcases hN with ⟨S₁, S₂, hS₁, hS₂, hne⟩
  rw [mem_overdeterminedSubsetsOfCard_iff] at hS₁ hS₂
  rcases hS₁ with ⟨hS₁sub, hS₁card, hS₁od⟩
  rcases hS₂ with ⟨hS₂sub, hS₂card, hS₂od⟩
  have hU_sub : S₁ ∪ S₂ ⊆ A := Finset.union_subset hS₁sub hS₂sub
  have hU_gt : m < (S₁ ∪ S₂).card := by
    by_contra hle
    have hsub : S₂ ⊆ S₁ := by
      have heq : S₁ = S₁ ∪ S₂ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      rw [heq]
      exact Finset.subset_union_right
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hU_le : (S₁ ∪ S₂).card ≤ A.card := Finset.card_le_card hU_sub
  have hU_eq : S₁ ∪ S₂ = A :=
    Finset.eq_of_subset_of_card_le hU_sub (by omega)
  have hI_card : (S₁ ∩ S₂).card = m - 1 := by
    have hci := Finset.card_union_add_card_inter S₁ S₂
    rw [hU_eq, hA, hS₁card, hS₂card] at hci
    omega
  rcases hS₁od with ⟨_, f₁, hf₁ne, hf₁deg, hf₁eval⟩
  rcases hS₂od with ⟨_, f₂, hf₂ne, hf₂deg, hf₂eval⟩
  have hinj_inter : Set.InjOn Prod.fst ((S₁ ∩ S₂ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
    (injOn_fst_of_forall_eval_eq hf₁eval).mono
      (Finset.coe_subset.mpr Finset.inter_subset_left)
  have hf₁lt : f₁.degree < ((S₁ ∩ S₂).card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hf₁ne, hI_card, Nat.cast_lt]
    omega
  have hf₂lt : f₂.degree < ((S₁ ∩ S₂).card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hf₂ne, hI_card, Nat.cast_lt]
    omega
  have hf_eq : f₁ = f₂ :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq (S₁ ∩ S₂) hinj_inter hf₁lt hf₂lt fun p hp ↦ by
      rw [Finset.mem_inter] at hp
      rw [hf₁eval p hp.1, hf₂eval p hp.2]
  have hf₁A : ∀ p ∈ A, f₁.eval p.1 = p.2 := by
    intro p hp
    rw [← hU_eq, Finset.mem_union] at hp
    rcases hp with hp₁ | hp₂
    · exact hf₁eval p hp₁
    · rw [hf_eq]
      exact hf₂eval p hp₂
  intro B hBsub hBcard
  refine ⟨by omega, f₁, hf₁ne, by omega, fun p hp ↦ hf₁A p (hBsub hp)⟩

private lemma sum_overdeterminedSubsetCountOfCard_erase
    (A : Finset (ℝ × ℝ)) (m : ℕ) :
    ∑ P ∈ A, overdeterminedSubsetCountOfCard (A.erase P) m =
      (A.card - m) * overdeterminedSubsetCountOfCard A m := by
  classical
  have heq : ∀ P : ℝ × ℝ,
      overdeterminedSubsetsOfCard (A.erase P) m =
        (overdeterminedSubsetsOfCard A m).filter fun S ↦ P ∉ S := by
    intro P
    ext S
    simp only [mem_overdeterminedSubsetsOfCard_iff, Finset.mem_filter, Finset.subset_erase]
    tauto
  calc
    ∑ P ∈ A, overdeterminedSubsetCountOfCard (A.erase P) m
        = ∑ P ∈ A, ((overdeterminedSubsetsOfCard A m).filter fun S ↦ P ∉ S).card := by
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [overdeterminedSubsetCountOfCard_def, heq P]
    _ = ∑ P ∈ A, ∑ S ∈ overdeterminedSubsetsOfCard A m, if P ∉ S then 1 else 0 := by
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Finset.card_filter]
    _ = ∑ S ∈ overdeterminedSubsetsOfCard A m, ∑ P ∈ A, if P ∉ S then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ _ ∈ overdeterminedSubsetsOfCard A m, (A.card - m) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [mem_overdeterminedSubsetsOfCard_iff] at hS
      rw [← Finset.card_filter, Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hS.1,
        hS.2.1]
    _ = (A.card - m) * overdeterminedSubsetCountOfCard A m := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm, overdeterminedSubsetCountOfCard_def]

private lemma mul_choose_lt_mul_choose {m k : ℕ} (hm : 2 ≤ m) (hmk : m + 1 ≤ k) :
    (k + 1) * Nat.choose (k - 1) m < (k + 1 - m) * Nat.choose k m := by
  let r := k - 1
  have hk : k = r + 1 := by omega
  have hr1 : k - 1 = r := rfl
  have hmr : m ≤ r := by omega
  have hmul : (r + 1) * Nat.choose r m = (r + 1 - m) * Nat.choose (r + 1) m := by
    have hsucc := Nat.add_one_mul_choose_eq r (r - m)
    have hrm : r - m + 1 = r + 1 - m := by omega
    rw [hrm, Nat.choose_symm hmr, Nat.choose_symm (by omega : m ≤ r + 1)] at hsucc
    linarith [hsucc]
  have hpascal : Nat.choose r m < Nat.choose (r + 1) m := by
    have hm1 : m = (m - 1) + 1 := by omega
    have hle := Nat.choose_succ_succ r (m - 1)
    simp only [Nat.succ_eq_add_one, ← hm1] at hle
    have hpos : 0 < Nat.choose r (m - 1) := Nat.choose_pos (by omega)
    omega
  have hsub : r + 2 - m = (r + 1 - m) + 1 := by omega
  rw [hr1, hk, hsub]
  calc
    (r + 1 + 1) * Nat.choose r m = (r + 1) * Nat.choose r m + Nat.choose r m := by ring
    _ = (r + 1 - m) * Nat.choose (r + 1) m + Nat.choose r m := by rw [hmul]
    _ < (r + 1 - m) * Nat.choose (r + 1) m + Nat.choose (r + 1) m := by omega
    _ = (r + 1 - m + 1) * Nat.choose (r + 1) m := by ring

private lemma forall_subset_isOverdetermined_of_choose_lt_aux
    {m : ℕ} (hm : 2 ≤ m) :
    ∀ {n : ℕ}, m + 1 ≤ n →
      ∀ {A : Finset (ℝ × ℝ)}, A.card = n →
        Nat.choose (n - 1) m < overdeterminedSubsetCountOfCard A m →
        ∀ B ⊆ A, m ≤ B.card → IsOverdetermined B := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro A hA hN B hBsub hBcard
    rw [Nat.add_sub_cancel, Nat.choose_self] at hN
    exact base_case_forall_subset_isOverdetermined hm hA hN B hBsub hBcard
  | succ k hmk ih =>
    intro A hA hN
    have hdouble := sum_overdeterminedSubsetCountOfCard_erase A m
    rw [hA] at hdouble
    have hlt_sum :
        (k + 1) * Nat.choose (k - 1) m <
          ∑ P ∈ A, overdeterminedSubsetCountOfCard (A.erase P) m := by
      have h1 := mul_choose_lt_mul_choose hm hmk
      have hpos : 0 < k + 1 - m := by omega
      have hN' : Nat.choose k m < overdeterminedSubsetCountOfCard A m := by simpa using hN
      have h2 := Nat.mul_lt_mul_of_pos_left hN' hpos
      omega
    have hexP : ∃ P ∈ A, Nat.choose (k - 1) m < overdeterminedSubsetCountOfCard (A.erase P) m := by
      by_contra hno
      push Not at hno
      have hsum_le :
          ∑ P ∈ A, overdeterminedSubsetCountOfCard (A.erase P) m ≤
            (k + 1) * Nat.choose (k - 1) m := by
        calc
          ∑ P ∈ A, overdeterminedSubsetCountOfCard (A.erase P) m
              ≤ ∑ _ ∈ A, Nat.choose (k - 1) m := Finset.sum_le_sum hno
          _ = (k + 1) * Nat.choose (k - 1) m := by rw [Finset.sum_const, hA, smul_eq_mul]
      omega
    rcases hexP with ⟨P, hPA, hPN⟩
    have hPcard : (A.erase P).card = k := by
      rw [Finset.card_erase_of_mem hPA, hA, Nat.add_sub_cancel]
    have hP_all : ∀ B ⊆ A.erase P, m ≤ B.card → IsOverdetermined B :=
      ih hPcard hPN
    have hexS :
        ∃ S ∈ overdeterminedSubsetsOfCard A m, S ∉ (A.erase P).powersetCard m := by
      by_contra hsub_all
      push Not at hsub_all
      have hle :
          overdeterminedSubsetCountOfCard A m ≤ ((A.erase P).powersetCard m).card := by
        rw [overdeterminedSubsetCountOfCard_def]
        exact Finset.card_le_card hsub_all
      rw [Finset.card_powersetCard, hPcard] at hle
      simp only [Nat.add_sub_cancel] at hN
      omega
    rcases hexS with ⟨S, hSmem, hSnot⟩
    rw [mem_overdeterminedSubsetsOfCard_iff] at hSmem
    rcases hSmem with ⟨hSA, hScard, hSod⟩
    have hPS : P ∈ S := by
      by_contra hPnot
      exact hSnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_erase.mpr ⟨hSA, hPnot⟩, hScard⟩)
    have hdiff_pos : 0 < (A \ S).card := by
      rw [Finset.card_sdiff_of_subset hSA, hA, hScard]
      omega
    rcases Finset.card_pos.mp hdiff_pos with ⟨Q, hQdiff⟩
    rw [Finset.mem_sdiff] at hQdiff
    rcases hQdiff with ⟨hQA, hQS⟩
    have hQP : Q ≠ P := fun h ↦ hQS (h ▸ hPS)
    have hQcard : (A.erase Q).card = k := by
      rw [Finset.card_erase_of_mem hQA, hA, Nat.add_sub_cancel]
    have hPQ_card : ((A.erase P).erase Q).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hQP, hQA⟩), hPcard]
    have hQN : Nat.choose (k - 1) m < overdeterminedSubsetCountOfCard (A.erase Q) m := by
      have hsub_ins :
          insert S (((A.erase P).erase Q).powersetCard m) ⊆
            overdeterminedSubsetsOfCard (A.erase Q) m := by
        intro T hT
        rw [Finset.mem_insert, Finset.mem_powersetCard] at hT
        rw [mem_overdeterminedSubsetsOfCard_iff]
        rcases hT with rfl | ⟨hTsub, hTcard⟩
        · exact ⟨Finset.subset_erase.mpr ⟨hSA, hQS⟩, hScard, hSod⟩
        · have hTP : T ⊆ A.erase P := hTsub.trans (Finset.erase_subset _ _)
          have hTQ : T ⊆ A.erase Q := by
            intro x hx
            have hx' := Finset.mem_erase.mp (hTsub hx)
            exact Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_of_mem_erase hx'.2⟩
          exact ⟨hTQ, hTcard, hP_all T hTP (by omega)⟩
      have hS_not_PQ : S ∉ ((A.erase P).erase Q).powersetCard m := by
        intro hmem
        rw [Finset.mem_powersetCard] at hmem
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hmem.1 hPS))).1 rfl
      have hcard_le := Finset.card_le_card hsub_ins
      rw [Finset.card_insert_of_notMem hS_not_PQ, Finset.card_powersetCard, hPQ_card,
        ← overdeterminedSubsetCountOfCard_def] at hcard_le
      omega
    have hQ_all : ∀ B ⊆ A.erase Q, m ≤ B.card → IsOverdetermined B :=
      ih hQcard hQN
    have hA_od : IsOverdetermined A := by
      have hPQ_erase_ne : A.erase P ≠ A.erase Q := by
        intro heq
        have hQ_in : Q ∈ A.erase P := Finset.mem_erase.mpr ⟨hQP, hQA⟩
        rw [heq] at hQ_in
        exact (Finset.mem_erase.mp hQ_in).1 rfl
      have h2 : 1 < overdeterminedSubsetCountOfCard A k := by
        have hsub2 : {A.erase P, A.erase Q} ⊆ overdeterminedSubsetsOfCard A k := by
          intro T hT
          rw [Finset.mem_insert, Finset.mem_singleton] at hT
          rw [mem_overdeterminedSubsetsOfCard_iff]
          rcases hT with rfl | rfl
          · exact ⟨Finset.erase_subset _ _, hPcard, hP_all _ Finset.Subset.rfl (by omega)⟩
          · exact ⟨Finset.erase_subset _ _, hQcard, hQ_all _ Finset.Subset.rfl (by omega)⟩
        have hcard2 := Finset.card_le_card hsub2
        rw [Finset.card_pair hPQ_erase_ne, ← overdeterminedSubsetCountOfCard_def] at hcard2
        omega
      exact base_case_forall_subset_isOverdetermined (by omega : 2 ≤ k) hA h2 A Finset.Subset.rfl
        (by omega)
    intro B hBsub hBcard
    by_cases hBfull : B.card = k + 1
    · have hBA : B = A := Finset.eq_of_subset_of_card_le hBsub (by omega)
      exact hBA ▸ hA_od
    · have hBdiff_pos : 0 < (A \ B).card := by
        have hBle := Finset.card_le_card hBsub
        rw [Finset.card_sdiff_of_subset hBsub, hA]
        omega
      rcases Finset.card_pos.mp hBdiff_pos with ⟨R, hRdiff⟩
      rw [Finset.mem_sdiff] at hRdiff
      rcases hRdiff with ⟨hRA, hRB⟩
      have hBR : B ⊆ A.erase R := Finset.subset_erase.mpr ⟨hBsub, hRB⟩
      by_cases hRP : R = P
      · exact hP_all B (hRP ▸ hBR) hBcard
      · by_cases hRQ : R = Q
        · exact hQ_all B (hRQ ▸ hBR) hBcard
        · have hRcard : (A.erase R).card = k := by
            rw [Finset.card_erase_of_mem hRA, hA, Nat.add_sub_cancel]
          have hPR_card : ((A.erase P).erase R).card = k - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hRP, hRA⟩), hPcard]
          have hQRP_card : (((A.erase Q).erase R).erase P).card = k - 2 := by
            have hQR_card : ((A.erase Q).erase R).card = k - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hRQ, hRA⟩), hQcard]
            have hP_in : P ∈ (A.erase Q).erase R :=
              Finset.mem_erase.mpr ⟨Ne.symm hRP, Finset.mem_erase.mpr ⟨hQP.symm, hPA⟩⟩
            rw [Finset.card_erase_of_mem hP_in, hQR_card]
            omega
          obtain ⟨U₀, hU₀_sub, hU₀_card⟩ :=
            Finset.exists_subset_card_eq (by omega : m - 1 ≤ (((A.erase Q).erase R).erase P).card)
          let U : Finset (ℝ × ℝ) := insert P U₀
          have hPU₀ : P ∉ U₀ := fun h ↦ (Finset.mem_erase.mp (hU₀_sub h)).1 rfl
          have hU_card : U.card = m := by
            rw [Finset.card_insert_of_notMem hPU₀, hU₀_card]
            omega
          have hU_QR : U ⊆ (A.erase Q).erase R := by
            refine Finset.insert_subset_iff.mpr ⟨?_, hU₀_sub.trans (Finset.erase_subset _ _)⟩
            exact Finset.mem_erase.mpr ⟨Ne.symm hRP, Finset.mem_erase.mpr ⟨hQP.symm, hPA⟩⟩
          have hU_Q : U ⊆ A.erase Q := hU_QR.trans (Finset.erase_subset _ _)
          have hU_R : U ⊆ A.erase R := by
            intro x hx
            have hx' := Finset.mem_erase.mp (hU_QR hx)
            exact Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_of_mem_erase hx'.2⟩
          have hU_od : IsOverdetermined U := hQ_all U hU_Q (by omega)
          have hRN : Nat.choose (k - 1) m < overdeterminedSubsetCountOfCard (A.erase R) m := by
            have hsub_ins :
                insert U (((A.erase P).erase R).powersetCard m) ⊆
                  overdeterminedSubsetsOfCard (A.erase R) m := by
              intro T hT
              rw [Finset.mem_insert, Finset.mem_powersetCard] at hT
              rw [mem_overdeterminedSubsetsOfCard_iff]
              rcases hT with rfl | ⟨hTsub, hTcard⟩
              · exact ⟨hU_R, hU_card, hU_od⟩
              · have hTP : T ⊆ A.erase P := hTsub.trans (Finset.erase_subset _ _)
                have hTR : T ⊆ A.erase R := by
                  intro x hx
                  have hx' := Finset.mem_erase.mp (hTsub hx)
                  exact Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_of_mem_erase hx'.2⟩
                exact ⟨hTR, hTcard, hP_all T hTP (by omega)⟩
            have hU_not_PR : U ∉ ((A.erase P).erase R).powersetCard m := by
              intro hmem
              rw [Finset.mem_powersetCard] at hmem
              have hP_in_U : P ∈ U := Finset.mem_insert_self P U₀
              exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hmem.1 hP_in_U))).1 rfl
            have hcard_le := Finset.card_le_card hsub_ins
            rw [Finset.card_insert_of_notMem hU_not_PR, Finset.card_powersetCard, hPR_card,
              ← overdeterminedSubsetCountOfCard_def] at hcard_le
            omega
          exact ih hRcard hRN B hBR hBcard

/-- Stronger threshold theorem: if `2 ≤ m < A.card` and `A` has strictly more than
`Nat.choose (A.card - 1) m` overdetermined `m`-element subsets, then every subset of `A` of
cardinality at least `m` is overdetermined. -/
theorem forall_subset_isOverdetermined_of_choose_lt
    {m : ℕ} (hm : 2 ≤ m) {A : Finset (ℝ × ℝ)} (hmA : m < A.card)
    (hN : Nat.choose (A.card - 1) m < overdeterminedSubsetCountOfCard A m) :
    ∀ B ⊆ A, m ≤ B.card → IsOverdetermined B :=
  forall_subset_isOverdetermined_of_choose_lt_aux hm (by omega : m + 1 ≤ A.card) rfl hN

/-- Corollary of the threshold theorem: if `2 ≤ m < A.card` and
`Nat.choose (A.card - 1) m < overdeterminedSubsetCountOfCard A m`, then `A` itself is
overdetermined. -/
theorem isOverdetermined_of_choose_lt
    {m : ℕ} (hm : 2 ≤ m) {A : Finset (ℝ × ℝ)} (hmA : m < A.card)
    (hN : Nat.choose (A.card - 1) m < overdeterminedSubsetCountOfCard A m) :
    IsOverdetermined A :=
  forall_subset_isOverdetermined_of_choose_lt hm hmA hN A Finset.Subset.rfl (le_of_lt hmA)

/-- Upper bound: any non-overdetermined set `A` with `2 ≤ A.card` has at most
`2 ^ (A.card - 1) - A.card` overdetermined subsets. -/
theorem overdeterminedSubsetCount_le_of_not_isOverdetermined {A : Finset (ℝ × ℝ)}
    (hA : 2 ≤ A.card) (hnot : ¬ IsOverdetermined A) :
    overdeterminedSubsetCount A ≤ 2 ^ (A.card - 1) - A.card := by
  rw [overdeterminedSubsetCount_eq_sum_Icc, sum_Icc_two_eq_add_top _ hA,
    overdeterminedSubsetCountOfCard_self_of_not_isOverdetermined hnot, add_zero,
    ← sum_Icc_choose_eq_two_pow_sub hA]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  by_contra hlt
  push Not at hlt
  exact hnot (isOverdetermined_of_choose_lt hm.1 (by omega) hlt)

/-- Contrapositive form of the sharp threshold: if `2 ≤ A.card` and `A` has strictly more than
`2 ^ (A.card - 1) - A.card` overdetermined subsets, then `A` is overdetermined. -/
theorem isOverdetermined_of_two_pow_sub_lt {A : Finset (ℝ × ℝ)} (hA : 2 ≤ A.card)
    (hcount : 2 ^ (A.card - 1) - A.card < overdeterminedSubsetCount A) :
    IsOverdetermined A := by
  by_contra hnot
  have hle := overdeterminedSubsetCount_le_of_not_isOverdetermined hA hnot
  omega

/-- Main theorem: for every integer `n ≥ 2`, the largest number of overdetermined subsets among all
non-overdetermined `n`-element sets of points in the coordinate plane is `2 ^ (n - 1) - n`. -/
theorem isGreatest_overdeterminedSubsetCount {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest
      {k : ℕ | ∃ A : Finset (ℝ × ℝ), A.card = n ∧ ¬ IsOverdetermined A ∧
        overdeterminedSubsetCount A = k}
      (2 ^ (n - 1) - n) := by
  refine ⟨⟨extremalSet n, card_extremalSet hn, not_isOverdetermined_extremalSet hn,
    overdeterminedSubsetCount_extremalSet hn⟩, ?_⟩
  rintro k ⟨A, hAcard, hAnot, rfl⟩
  rw [← hAcard]
  exact overdeterminedSubsetCount_le_of_not_isOverdetermined (hAcard ▸ hn) hAnot

end Papers.arxiv_2404_11639
