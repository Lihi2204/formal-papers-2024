module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 50th Annual USA
   Mathematical Olympiad", arXiv:2406.09518 (v1), https://arxiv.org/abs/2406.09518. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Problem 3: Clearing L-Trominoes on an `n × n` Board

This module formalizes Problem 3 (proposed by Shaunak Kishore and Alex Zhai) and the accompanying
two-variable polynomial non-vanishing lemma from Bela Bajnok's *Report on the 50th Annual USA
Mathematical Olympiad* (`arXiv:2406.09518v1`).

## Main Results

- `twoVar_poly_exists_eval_ne_zero` and `twoVar_real_poly_exists_eval_ne_zero`: the two-variable
  Combinatorial Nullstellensatz lemma over an integral domain and its specialization to `ℝ`.
- `canClearInNonzeroMoves_of_three_dvd`: sufficiency of `3 ∣ n` via the four-step cage clearing
  construction on `(n / 3)^2` `3 × 3` cages.
- `three_dvd_of_canClearInNonzeroMoves`: necessity of `3 ∣ n` via the algebraic polynomial method
  evaluated at nontrivial `n`-th roots of unity in `ℂ`.
- `usamo2021_problem3`: complete characterization `CanClearInNonzeroMoves n ↔ 3 ∣ n` for `n ≥ 2`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09518

open Finset MvPolynomial

/-! ### Section 1: Two-Variable Polynomial Non-Vanishing Lemma -/

private noncomputable def twoVarPoly {R : Type*} [CommRing R]
    (n₁ n₂ : ℕ) (d : ℕ → ℕ → R) : MvPolynomial (Fin 2) R :=
  ∑ i ∈ range (n₁ + 1), ∑ j ∈ range (n₂ + 1), C (d i j) * X 0 ^ i * X 1 ^ j

private noncomputable def twoVarMonom (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

private lemma twoVarMonom_zero (i j : ℕ) : twoVarMonom i j 0 = i := by
  simp [twoVarMonom]

private lemma twoVarMonom_one (i j : ℕ) : twoVarMonom i j 1 = j := by
  simp [twoVarMonom]

private lemma twoVarMonom_degree (i j : ℕ) : (twoVarMonom i j).degree = i + j := by
  rw [Finsupp.degree_apply, twoVarMonom]
  have hsub : (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j).support ⊆
      {0, 1} := by
    intro x hx
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hx
    fin_cases x <;> simp
  rw [Finset.sum_subset hsub (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx)]
  simp

private lemma twoVarMonom_inj {i₁ j₁ i₂ j₂ : ℕ}
    (h : twoVarMonom i₁ j₁ = twoVarMonom i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨?_, ?_⟩
  · simpa [twoVarMonom_zero] using DFunLike.congr_fun h 0
  · simpa [twoVarMonom_one] using DFunLike.congr_fun h 1

private lemma term_eq_monomial {R : Type*} [CommRing R] (c : R) (i j : ℕ) :
    C c * (X (0 : Fin 2)) ^ i * (X (1 : Fin 2)) ^ j =
      monomial (twoVarMonom i j) c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one,
    monomial_mul_monomial, mul_one]
  rfl

private lemma coeff_twoVarPoly {R : Type*} [CommRing R]
    (n₁ n₂ : ℕ) (d : ℕ → ℕ → R) {a b : ℕ} (ha : a ≤ n₁) (hb : b ≤ n₂) :
    (twoVarPoly n₁ n₂ d).coeff (twoVarMonom a b) = d a b := by
  classical
  unfold twoVarPoly
  simp only [coeff_sum, term_eq_monomial, coeff_monomial]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hjb (twoVarMonom_inj h).2))
    · intro hb'
      exact False.elim (hb' (Finset.mem_range.mpr (Nat.lt_succ_of_le hb)))
  · intro i _ hia
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hia (twoVarMonom_inj h).1))
  · intro ha'
    exact False.elim (ha' (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))

private lemma totalDegree_finset_sum_le {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial (Fin 2) R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i ↦ (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact le_trans (totalDegree_add _ _) (max_le (le_max_left _ _) (le_trans ih (le_max_right _ _)))

private lemma totalDegree_twoVarPoly_le {R : Type*} [CommRing R]
    (n₁ n₂ : ℕ) (d : ℕ → ℕ → R) :
    (twoVarPoly n₁ n₂ d).totalDegree ≤ n₁ + n₂ := by
  unfold twoVarPoly
  refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le ?_)
  intro i hi
  refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le ?_)
  intro j hj
  rw [term_eq_monomial]
  refine le_trans (totalDegree_monomial_le _ _) ?_
  change (twoVarMonom i j).degree ≤ n₁ + n₂
  rw [twoVarMonom_degree]
  exact Nat.add_le_add (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma eval_twoVarPoly {R : Type*} [CommRing R]
    (n₁ n₂ : ℕ) (d : ℕ → ℕ → R) (a₁ a₂ : R) :
    eval ![a₁, a₂] (twoVarPoly n₁ n₂ d) =
      ∑ i ∈ range (n₁ + 1), ∑ j ∈ range (n₂ + 1), d i j * a₁ ^ i * a₂ ^ j := by
  unfold twoVarPoly
  simp [map_sum]

/-- Two-variable polynomial non-vanishing lemma (Combinatorial Nullstellensatz in two variables):
if `d n₁ n₂ ≠ 0` and `A₁, A₂` are finite subsets of an integral domain `R` with `n₁ < A₁.card` and
`n₂ < A₂.card`, then there exist `a₁ ∈ A₁` and `a₂ ∈ A₂` at which the bivariate polynomial
`∑ i ≤ n₁, ∑ j ≤ n₂, d i j * x ^ i * y ^ j` does not vanish. -/
theorem twoVar_poly_exists_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (n₁ n₂ : ℕ) (d : ℕ → ℕ → R) (hd : d n₁ n₂ ≠ 0)
    (A₁ A₂ : Finset R) (hA₁ : n₁ < A₁.card) (hA₂ : n₂ < A₂.card) :
    ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂,
      ∑ i ∈ range (n₁ + 1), ∑ j ∈ range (n₂ + 1), d i j * a₁ ^ i * a₂ ^ j ≠ 0 := by
  let f := twoVarPoly n₁ n₂ d
  let t := twoVarMonom n₁ n₂
  have ht : f.coeff t ≠ 0 := by
    rw [coeff_twoVarPoly n₁ n₂ d le_rfl le_rfl]
    exact hd
  have ht' : f.totalDegree = t.degree := by
    apply le_antisymm
    · rw [twoVarMonom_degree]
      exact totalDegree_twoVarPoly_le n₁ n₂ d
    · exact le_totalDegree (mem_support_iff.mpr ht)
  let S : Fin 2 → Finset R := fun idx ↦ if idx = 0 then A₁ else A₂
  have htS : ∀ idx : Fin 2, t idx < (S idx).card := by
    intro idx
    fin_cases idx
    · simpa [t, S, twoVarMonom_zero] using hA₁
    · simpa [t, S, twoVarMonom_one] using hA₂
  obtain ⟨s, hsS, hne⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero f t ht ht' S htS
  refine ⟨s 0, ?_, s 1, ?_, ?_⟩
  · simpa [S] using hsS 0
  · simpa [S] using hsS 1
  · have hvec : ![s 0, s 1] = s := by
      ext idx
      fin_cases idx <;> rfl
    rw [← eval_twoVarPoly, hvec]
    exact hne

/-- Specialization of `twoVar_poly_exists_eval_ne_zero` to polynomials over `ℝ`. -/
theorem twoVar_real_poly_exists_eval_ne_zero
    (n₁ n₂ : ℕ) (d : ℕ → ℕ → ℝ) (hd : d n₁ n₂ ≠ 0)
    (A₁ A₂ : Finset ℝ) (hA₁ : n₁ < A₁.card) (hA₂ : n₂ < A₂.card) :
    ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂,
      ∑ i ∈ range (n₁ + 1), ∑ j ∈ range (n₂ + 1), d i j * a₁ ^ i * a₂ ^ j ≠ 0 :=
  twoVar_poly_exists_eval_ne_zero n₁ n₂ d hd A₁ A₂ hA₁ hA₂

/-! ### Section 2: Board States, Legal Moves, and Reachability -/

/-- A state of an `n × n` board, represented as the finite set of cells occupied by stones.
The first coordinate indexes columns from the left and the second indexes rows from the bottom. -/
abbrev Board (n : ℕ) := Finset (Fin n × Fin n)

/-- The three cells of an L-shaped tromino with lower-left corner `(i, j)`. -/
def trominoCells {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) : Board n :=
  {(⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩),
   (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩),
   (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩)}

/-- The three legal operations on an `n × n` board: placing an unrotated L-tromino, clearing a
full column, or clearing a full row. -/
inductive Move (n : ℕ) : Type
  | placeTromino (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n)
  | clearCol (i : Fin n)
  | clearRow (j : Fin n)
  deriving DecidableEq

/-- Precondition for a move `m` to be legal on board `B`. -/
def Move.Valid {n : ℕ} (B : Board n) : Move n → Prop
  | .placeTromino i j hi hj =>
      (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∉ B ∧
      (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ∉ B ∧
      (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩) ∉ B
  | .clearCol i => ∀ j : Fin n, (i, j) ∈ B
  | .clearRow j => ∀ i : Fin n, (i, j) ∈ B

/-- Effect of applying a move `m` to board `B`. -/
def Move.apply {n : ℕ} (B : Board n) : Move n → Board n
  | .placeTromino i j hi hj => B ∪ trominoCells i j hi hj
  | .clearCol i => B.filter (fun c ↦ c.1 ≠ i)
  | .clearRow j => B.filter (fun c ↦ c.2 ≠ j)

/-- A valid finite sequence of moves transforming `B₁` into `B₂`. -/
inductive ValidMoves {n : ℕ} : Board n → List (Move n) → Board n → Prop
  | nil (B : Board n) : ValidMoves B [] B
  | cons {B₁ B₂ B₃ : Board n} {m : Move n} {ms : List (Move n)}
      (hvalid : m.Valid B₁) (happ : m.apply B₁ = B₂) (hrest : ValidMoves B₂ ms B₃) :
      ValidMoves B₁ (m :: ms) B₃

private lemma ValidMoves.append {n : ℕ} {B₁ B₂ B₃ : Board n} {ms₁ ms₂ : List (Move n)}
    (h₁ : ValidMoves B₁ ms₁ B₂) (h₂ : ValidMoves B₂ ms₂ B₃) :
    ValidMoves B₁ (ms₁ ++ ms₂) B₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hv ha _ ih => exact .cons hv ha (ih h₂)

/-- Predicate asserting that starting from the empty `n × n` board, there exists a nonempty
sequence of valid moves after which the board has no stones. -/
def CanClearInNonzeroMoves (n : ℕ) : Prop :=
  ∃ ms : List (Move n), ms ≠ [] ∧ ValidMoves ∅ ms ∅

/-! ### Section 3: Sufficiency When `3 ∣ n` -/

private def cageList (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap (fun p ↦ (List.finRange k).map (fun q ↦ (p, q)))

private lemma nodup_cageList (k : ℕ) : (cageList k).Nodup := by
  unfold cageList
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro p _
    exact (List.nodup_finRange k).map (fun q₁ q₂ h ↦ (Prod.mk.inj h).2)
  · exact (List.nodup_finRange k).pairwise_of_forall_ne (fun p₁ _ p₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨q₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨q₂, _, h⟩
      exact hne (Prod.mk.inj h).1.symm)

private lemma mem_cageList {k : ℕ} (pq : Fin k × Fin k) : pq ∈ cageList k := by
  unfold cageList
  rw [List.mem_flatMap]
  exact ⟨pq.1, List.mem_finRange _, List.mem_map.mpr ⟨pq.2, List.mem_finRange _, rfl⟩⟩

private lemma cageList_ne_nil {k : ℕ} (hk : 1 ≤ k) : cageList k ≠ [] := by
  intro h
  have hmem := mem_cageList (⟨0, hk⟩, ⟨0, hk⟩)
  rw [h] at hmem
  cases hmem

private def stage1Local (r : ℕ × ℕ) : Prop :=
  r = (0, 0) ∨ r = (1, 0) ∨ r = (0, 1) ∨ r = (1, 1) ∨ r = (2, 1) ∨ r = (1, 2)

private instance : DecidablePred stage1Local := fun r ↦ by
  unfold stage1Local
  infer_instance

private def stage2Local (r : ℕ × ℕ) : Prop :=
  r = (0, 0) ∨ r = (0, 1) ∨ r = (2, 1)

private instance : DecidablePred stage2Local := fun r ↦ by
  unfold stage2Local
  infer_instance

private def stage3Local (r : ℕ × ℕ) : Prop :=
  r.2 ≠ 2

private instance : DecidablePred stage3Local := fun r ↦ by
  unfold stage3Local
  infer_instance

private lemma stage1_moves {k n : ℕ} (hn : n = 3 * k) :
    ∃ ms : List (Move n),
      (k = 0 ∨ ms ≠ []) ∧
      ValidMoves ∅ ms (Finset.univ.filter fun c : Fin n × Fin n ↦
        stage1Local (c.1.val % 3, c.2.val % 3)) := by
  subst hn
  have hstep : ∀ L : List (Fin k × Fin k), L.Nodup →
      ∃ ms : List (Move (3 * k)),
        (L = [] ∨ ms ≠ []) ∧
        ValidMoves ∅ ms (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
          (∃ pq ∈ L, c.1.val / 3 = pq.1.val ∧ c.2.val / 3 = pq.2.val) ∧
          stage1Local (c.1.val % 3, c.2.val % 3)) := by
    intro L hnd
    induction L with
    | nil =>
      have hemp : (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
          (∃ pq ∈ ([] : List (Fin k × Fin k)), c.1.val / 3 = pq.1.val ∧ c.2.val / 3 = pq.2.val) ∧
          stage1Local (c.1.val % 3, c.2.val % 3)) = ∅ := by
        ext ⟨cx, cy⟩
        simp
      refine ⟨[], Or.inl rfl, ?_⟩
      rw [hemp]
      exact ValidMoves.nil ∅
    | cons pq L ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ms₀, _, hvalid₀⟩ := ih hnd.2
      obtain ⟨p, q⟩ := pq
      have hp1 : 3 * p.val + 1 < 3 * k := by omega
      have hp2 : 3 * p.val + 2 < 3 * k := by omega
      have hq1 : 3 * q.val + 1 < 3 * k := by omega
      have hq2 : 3 * q.val + 2 < 3 * k := by omega
      let m₁ : Move (3 * k) := Move.placeTromino (3 * p.val) (3 * q.val) hp1 hq1
      let m₂ : Move (3 * k) := Move.placeTromino (3 * p.val + 1) (3 * q.val + 1) hp2 hq2
      let B_L : Board (3 * k) := Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
        (∃ pq' ∈ L, c.1.val / 3 = pq'.1.val ∧ c.2.val / 3 = pq'.2.val) ∧
        stage1Local (c.1.val % 3, c.2.val % 3)
      have hm₁ : m₁.Valid B_L := by
        dsimp [m₁, Move.Valid, B_L]
        refine ⟨?_, ?_, ?_⟩ <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        · intro ⟨⟨p', q'⟩, hpq', h1, h2⟩ _
          have : (p', q') = (p, q) :=
            Prod.ext (Fin.ext (by dsimp only at *; omega)) (Fin.ext (by dsimp only at *; omega))
          exact hnd.1 (this ▸ hpq')
        · intro ⟨⟨p', q'⟩, hpq', h1, h2⟩ _
          have : (p', q') = (p, q) :=
            Prod.ext (Fin.ext (by dsimp only at *; omega)) (Fin.ext (by dsimp only at *; omega))
          exact hnd.1 (this ▸ hpq')
        · intro ⟨⟨p', q'⟩, hpq', h1, h2⟩ _
          have : (p', q') = (p, q) :=
            Prod.ext (Fin.ext (by dsimp only at *; omega)) (Fin.ext (by dsimp only at *; omega))
          exact hnd.1 (this ▸ hpq')
      have hm₂ : m₂.Valid (m₁.apply B_L) := by
        dsimp [m₂, m₁, Move.Valid, Move.apply, trominoCells, B_L]
        refine ⟨?_, ?_, ?_⟩ <;>
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, Prod.mk.injEq,
            Fin.ext_iff]
        · refine ⟨?_, by omega⟩
          intro ⟨⟨p', q'⟩, hpq', h1, h2⟩ _
          have : (p', q') = (p, q) :=
            Prod.ext (Fin.ext (by dsimp only at *; omega)) (Fin.ext (by dsimp only at *; omega))
          exact hnd.1 (this ▸ hpq')
        · refine ⟨?_, by omega⟩
          intro ⟨⟨p', q'⟩, hpq', h1, h2⟩ _
          have : (p', q') = (p, q) :=
            Prod.ext (Fin.ext (by dsimp only at *; omega)) (Fin.ext (by dsimp only at *; omega))
          exact hnd.1 (this ▸ hpq')
        · refine ⟨?_, by omega⟩
          intro ⟨⟨p', q'⟩, hpq', h1, h2⟩ _
          have : (p', q') = (p, q) :=
            Prod.ext (Fin.ext (by dsimp only at *; omega)) (Fin.ext (by dsimp only at *; omega))
          exact hnd.1 (this ▸ hpq')
      have happ : m₂.apply (m₁.apply B_L) =
          Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
            (∃ pq' ∈ (p, q) :: L, c.1.val / 3 = pq'.1.val ∧ c.2.val / 3 = pq'.2.val) ∧
            stage1Local (c.1.val % 3, c.2.val % 3) := by
        ext ⟨cx, cy⟩
        have hcx := cx.isLt
        have hcy := cy.isLt
        simp only [m₂, m₁, Move.apply, trominoCells, B_L, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
          exists_eq_or_imp]
        unfold stage1Local
        simp only [Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro ((hc | hc | hc | hc) | (hc | hc | hc))
          · exact ⟨Or.inr hc.1, hc.2⟩
          · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
          · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
          · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
          · exact ⟨Or.inl ⟨by omega, by omega⟩,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩
          · exact ⟨Or.inl ⟨by omega, by omega⟩,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))⟩
          · exact ⟨Or.inl ⟨by omega, by omega⟩,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩
        · rintro ⟨⟨h1, h2⟩ | hL, hloc⟩
          · rcases hloc with h | h | h | h | h | h
            · exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
          · exact Or.inl (Or.inl ⟨hL, hloc⟩)
      refine ⟨ms₀ ++ [m₁, m₂], Or.inr (by simp), ?_⟩
      exact hvalid₀.append (.cons hm₁ rfl (.cons hm₂ happ (.nil _)))
  obtain ⟨ms, hne, hv⟩ := hstep (cageList k) (nodup_cageList k)
  have hfinal : (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
      (∃ pq ∈ cageList k, c.1.val / 3 = pq.1.val ∧ c.2.val / 3 = pq.2.val) ∧
      stage1Local (c.1.val % 3, c.2.val % 3)) =
      Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
        stage1Local (c.1.val % 3, c.2.val % 3) := by
    ext ⟨cx, cy⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro _
    exact ⟨⟨⟨cx.val / 3, by omega⟩, ⟨cy.val / 3, by omega⟩⟩, mem_cageList _, rfl, rfl⟩
  rw [hfinal] at hv
  refine ⟨ms, ?_, hv⟩
  by_cases hk : k = 0
  · exact Or.inl hk
  · right
    rcases hne with h | h
    · exact False.elim (cageList_ne_nil (Nat.one_le_iff_ne_zero.mpr hk) h)
    · exact h

private lemma exists_nil_validMoves_of_filter_eq {n : ℕ}
    {P Q : Fin n × Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ cx cy : Fin n, P (cx, cy) ↔ Q (cx, cy)) :
    ∃ ms : List (Move n),
      ValidMoves (Finset.univ.filter P) ms (Finset.univ.filter Q) := by
  have heq : Finset.univ.filter Q = Finset.univ.filter P := by
    ext ⟨cx, cy⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
  exact ⟨[], heq ▸ ValidMoves.nil _⟩

private lemma stage2_moves {k n : ℕ} (hn : n = 3 * k) :
    ∃ ms : List (Move n),
      ValidMoves
        (Finset.univ.filter fun c : Fin n × Fin n ↦ stage1Local (c.1.val % 3, c.2.val % 3))
        ms
        (Finset.univ.filter fun c : Fin n × Fin n ↦ stage2Local (c.1.val % 3, c.2.val % 3)) := by
  subst hn
  have hstep : ∀ L : List (Fin k), L.Nodup →
      ∃ ms : List (Move (3 * k)),
        ValidMoves
          (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
            stage1Local (c.1.val % 3, c.2.val % 3))
          ms
          (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
            if c.1.val / 3 ∈ L.map Fin.val then stage2Local (c.1.val % 3, c.2.val % 3)
            else stage1Local (c.1.val % 3, c.2.val % 3)) := by
    intro L hnd
    induction L with
    | nil => exact exists_nil_validMoves_of_filter_eq (fun cx cy ↦ by simp)
    | cons p L ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ms₀, hvalid₀⟩ := ih hnd.2
      let B_L : Board (3 * k) := Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
        if c.1.val / 3 ∈ L.map Fin.val then stage2Local (c.1.val % 3, c.2.val % 3)
        else stage1Local (c.1.val % 3, c.2.val % 3)
      let colIdx : Fin (3 * k) := ⟨3 * p.val + 1, by omega⟩
      let m : Move (3 * k) := Move.clearCol colIdx
      have hp_not_mem : (3 * p.val + 1) / 3 ∉ L.map Fin.val := by
        rw [List.mem_map]
        rintro ⟨p', hp', hval⟩
        have : p' = p := Fin.ext (by omega)
        exact hnd.1 (this ▸ hp')
      have hm : m.Valid B_L := by
        intro j
        simp only [B_L, colIdx, Finset.mem_filter, Finset.mem_univ, true_and, hp_not_mem,
          ↓reduceIte]
        unfold stage1Local
        have hmod : (3 * p.val + 1) % 3 = 1 := by omega
        have hj : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
        rcases hj with hj | hj | hj <;> simp [hmod, hj]
      have happ : m.apply B_L =
          Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
            if c.1.val / 3 ∈ (p :: L).map Fin.val then stage2Local (c.1.val % 3, c.2.val % 3)
            else stage1Local (c.1.val % 3, c.2.val % 3) := by
        ext ⟨cx, cy⟩
        have hcx := cx.isLt
        simp only [m, Move.apply, B_L, colIdx, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff, List.map_cons, List.mem_cons]
        by_cases hp : cx.val / 3 = p.val
        · have hp_not_list : p.val ∉ List.map Fin.val L := by
            intro hmem
            rcases List.mem_map.mp hmem with ⟨p', hp', hval⟩
            exact hnd.1 ((Fin.ext hval : p' = p) ▸ hp')
          simp only [hp, true_or, ↓reduceIte]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp_not_list h))]
          unfold stage1Local stage2Local
          simp only [Prod.mk.injEq]
          omega
        · have hne : cx.val ≠ 3 * p.val + 1 := by omega
          simp only [hp, false_or, hne, not_false_eq_true, and_true]
      refine ⟨ms₀ ++ [m], hvalid₀.append (.cons hm happ (.nil _))⟩
  obtain ⟨ms, hv⟩ := hstep (List.finRange k) (List.nodup_finRange k)
  have hfinal : (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
      if c.1.val / 3 ∈ (List.finRange k).map Fin.val then stage2Local (c.1.val % 3, c.2.val % 3)
      else stage1Local (c.1.val % 3, c.2.val % 3)) =
      Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
        stage2Local (c.1.val % 3, c.2.val % 3) := by
    ext ⟨cx, cy⟩
    have hmem : cx.val / 3 ∈ (List.finRange k).map Fin.val :=
      List.mem_map.mpr ⟨⟨cx.val / 3, by omega⟩, List.mem_finRange _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, ↓reduceIte]
  rw [hfinal] at hv
  exact ⟨ms, hv⟩

private lemma stage3_moves {k n : ℕ} (hn : n = 3 * k) :
    ∃ ms : List (Move n),
      ValidMoves
        (Finset.univ.filter fun c : Fin n × Fin n ↦ stage2Local (c.1.val % 3, c.2.val % 3))
        ms
        (Finset.univ.filter fun c : Fin n × Fin n ↦ stage3Local (c.1.val % 3, c.2.val % 3)) := by
  subst hn
  have hstep : ∀ L : List (Fin k × Fin k), L.Nodup →
      ∃ ms : List (Move (3 * k)),
        ValidMoves
          (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
            stage2Local (c.1.val % 3, c.2.val % 3))
          ms
          (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
            if (⟨c.1.val / 3, by omega⟩, ⟨c.2.val / 3, by omega⟩) ∈ L then
              stage3Local (c.1.val % 3, c.2.val % 3)
            else stage2Local (c.1.val % 3, c.2.val % 3)) := by
    intro L hnd
    induction L with
    | nil => exact exists_nil_validMoves_of_filter_eq (fun cx cy ↦ by simp)
    | cons pq L ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ms₀, hvalid₀⟩ := ih hnd.2
      obtain ⟨p, q⟩ := pq
      have hp2 : 3 * p.val + 2 < 3 * k := by omega
      have hq1 : 3 * q.val + 1 < 3 * k := by omega
      let m : Move (3 * k) := Move.placeTromino (3 * p.val + 1) (3 * q.val) hp2 hq1
      let B_L : Board (3 * k) := Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
        if (⟨c.1.val / 3, by omega⟩, ⟨c.2.val / 3, by omega⟩) ∈ L then
          stage3Local (c.1.val % 3, c.2.val % 3)
        else stage2Local (c.1.val % 3, c.2.val % 3)
      have hm : m.Valid B_L := by
        dsimp [m, Move.Valid]
        refine ⟨?_, ?_, ?_⟩ <;>
          simp only [B_L, Finset.mem_filter, Finset.mem_univ, true_and]
        · have hcage : (⟨(3 * p.val + 1) / 3, by omega⟩, ⟨(3 * q.val) / 3, by omega⟩) =
              (p, q) := Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
          rw [hcage, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnd.1 h))]
          unfold stage2Local
          simp only [Prod.mk.injEq]
          omega
        · have hcage : (⟨(3 * p.val + 1 + 1) / 3, by omega⟩, ⟨(3 * q.val) / 3, by omega⟩) =
              (p, q) := Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
          rw [hcage, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnd.1 h))]
          unfold stage2Local
          simp only [Prod.mk.injEq]
          omega
        · have hcage : (⟨(3 * p.val + 1) / 3, by omega⟩, ⟨(3 * q.val + 1) / 3, by omega⟩) =
              (p, q) := Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
          rw [hcage, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnd.1 h))]
          unfold stage2Local
          simp only [Prod.mk.injEq]
          omega
      have happ : m.apply B_L =
          Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
            if (⟨c.1.val / 3, by omega⟩, ⟨c.2.val / 3, by omega⟩) ∈ (p, q) :: L then
              stage3Local (c.1.val % 3, c.2.val % 3)
            else stage2Local (c.1.val % 3, c.2.val % 3) := by
        ext ⟨cx, cy⟩
        have hcx := cx.isLt
        have hcy := cy.isLt
        simp only [m, Move.apply, trominoCells, B_L, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          Fin.ext_iff, List.mem_cons]
        by_cases hcage : cx.val / 3 = p.val ∧ cy.val / 3 = q.val
        · simp only [hcage, and_self, true_or, ↓reduceIte]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnd.1 h))]
          unfold stage2Local stage3Local
          dsimp only
          simp only [Prod.mk.injEq]
          omega
        · simp only [hcage, false_or]
          have hnotTrom : ¬((cx.val = 3 * p.val + 1 ∧ cy.val = 3 * q.val) ∨
              (cx.val = 3 * p.val + 1 + 1 ∧ cy.val = 3 * q.val) ∨
              (cx.val = 3 * p.val + 1 ∧ cy.val = 3 * q.val + 1)) := by omega
          simp only [hnotTrom, or_false]
      refine ⟨ms₀ ++ [m], hvalid₀.append (.cons hm happ (.nil _))⟩
  obtain ⟨ms, hv⟩ := hstep (cageList k) (nodup_cageList k)
  have hfinal : (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
      if (⟨c.1.val / 3, by omega⟩, ⟨c.2.val / 3, by omega⟩) ∈ cageList k then
        stage3Local (c.1.val % 3, c.2.val % 3)
      else stage2Local (c.1.val % 3, c.2.val % 3)) =
      Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
        stage3Local (c.1.val % 3, c.2.val % 3) := by
    ext ⟨cx, cy⟩
    simp [mem_cageList]
  rw [hfinal] at hv
  exact ⟨ms, hv⟩

private lemma stage4_moves {k n : ℕ} (hn : n = 3 * k) :
    ∃ ms : List (Move n),
      ValidMoves
        (Finset.univ.filter fun c : Fin n × Fin n ↦ stage3Local (c.1.val % 3, c.2.val % 3))
        ms ∅ := by
  subst hn
  have hstep : ∀ L : List (Fin k), L.Nodup →
      ∃ ms : List (Move (3 * k)),
        ValidMoves
          (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
            stage3Local (c.1.val % 3, c.2.val % 3))
          ms
          (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
            c.2.val / 3 ∉ L.map Fin.val ∧ stage3Local (c.1.val % 3, c.2.val % 3)) := by
    intro L hnd
    induction L with
    | nil => exact exists_nil_validMoves_of_filter_eq (fun cx cy ↦ by simp)
    | cons q L ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ms₀, hvalid₀⟩ := ih hnd.2
      let B_L : Board (3 * k) := Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
        c.2.val / 3 ∉ L.map Fin.val ∧ stage3Local (c.1.val % 3, c.2.val % 3)
      let row₀ : Fin (3 * k) := ⟨3 * q.val, by omega⟩
      let row₁ : Fin (3 * k) := ⟨3 * q.val + 1, by omega⟩
      let m₁ : Move (3 * k) := Move.clearRow row₀
      let m₂ : Move (3 * k) := Move.clearRow row₁
      have hq0_not_mem : (3 * q.val) / 3 ∉ L.map Fin.val := by
        rw [List.mem_map]
        rintro ⟨q', hq', hval⟩
        exact hnd.1 ((Fin.ext (by omega) : q' = q) ▸ hq')
      have hq1_not_mem : (3 * q.val + 1) / 3 ∉ L.map Fin.val := by
        rw [List.mem_map]
        rintro ⟨q', hq', hval⟩
        exact hnd.1 ((Fin.ext (by omega) : q' = q) ▸ hq')
      have hm₁ : m₁.Valid B_L := by
        intro i
        simp only [B_L, row₀, Finset.mem_filter, Finset.mem_univ, true_and, hq0_not_mem,
          not_false_eq_true]
        unfold stage3Local
        dsimp only
        omega
      have hm₂ : m₂.Valid (m₁.apply B_L) := by
        intro i
        simp only [m₁, Move.apply, B_L, row₀, row₁, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff, hq1_not_mem, not_false_eq_true]
        unfold stage3Local
        dsimp only
        omega
      have happ : m₂.apply (m₁.apply B_L) =
          Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
            c.2.val / 3 ∉ (q :: L).map Fin.val ∧ stage3Local (c.1.val % 3, c.2.val % 3) := by
        ext ⟨cx, cy⟩
        have hcy := cy.isLt
        simp only [m₂, m₁, Move.apply, B_L, row₀, row₁, Finset.mem_filter, Finset.mem_univ,
          true_and, ne_eq, Fin.ext_iff, List.map_cons, List.mem_cons, not_or]
        unfold stage3Local
        by_cases hmem : cy.val / 3 ∈ L.map Fin.val
        · simp only [hmem, not_true_eq_false, false_and, and_false]
        · simp only [hmem, not_false_eq_true, true_and]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            exact ⟨⟨by omega, trivial⟩, h1⟩
          · rintro ⟨⟨h1, _⟩, h2⟩
            refine ⟨⟨h2, fun heq ↦ h1 (by rw [heq]; exact Nat.mul_div_cancel_left _ (by omega))⟩,
              fun heq ↦ h1 (by rw [heq]; omega)⟩
      refine ⟨ms₀ ++ [m₁, m₂], hvalid₀.append (.cons hm₁ rfl (.cons hm₂ happ (.nil _)))⟩
  obtain ⟨ms, hv⟩ := hstep (List.finRange k) (List.nodup_finRange k)
  have hfinal : (Finset.univ.filter fun c : Fin (3 * k) × Fin (3 * k) ↦
      c.2.val / 3 ∉ (List.finRange k).map Fin.val ∧
        stage3Local (c.1.val % 3, c.2.val % 3)) = ∅ := by
    ext ⟨cx, cy⟩
    have hmem : cy.val / 3 ∈ (List.finRange k).map Fin.val :=
      List.mem_map.mpr ⟨⟨cy.val / 3, by omega⟩, List.mem_finRange _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, not_true_eq_false, false_and,
      Finset.notMem_empty]
  rw [hfinal] at hv
  exact ⟨ms, hv⟩

/-- If `n ≥ 2` and `3 ∣ n`, then the `n × n` board can be cleared in a nonzero number of valid
moves using the four-step cage procedure on `(n / 3)^2` `3 × 3` cages. -/
theorem canClearInNonzeroMoves_of_three_dvd {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ∣ n) :
    CanClearInNonzeroMoves n := by
  obtain ⟨k, rfl⟩ := h3
  have hk : k ≠ 0 := by omega
  obtain ⟨ms₁, hne₁, hv₁⟩ := stage1_moves (k := k) rfl
  obtain ⟨ms₂, hv₂⟩ := stage2_moves (k := k) rfl
  obtain ⟨ms₃, hv₃⟩ := stage3_moves (k := k) rfl
  obtain ⟨ms₄, hv₄⟩ := stage4_moves (k := k) rfl
  refine ⟨ms₁ ++ ms₂ ++ ms₃ ++ ms₄, ?_, ?_⟩
  · intro hnil
    have h₁ : ms₁ = [] := by
      simp only [List.append_eq_nil_iff] at hnil
      exact hnil.1.1.1
    rcases hne₁ with h | h
    · exact hk h
    · exact h h₁
  · exact ((hv₁.append hv₂).append hv₃).append hv₄

/-! ### Section 4: Necessity via the Polynomial Method -/

/-- The complex polynomial `∑_{(i,j) ∈ B} x^i y^j` encoding a board state `B : Board n`. -/
noncomputable def boardPoly {n : ℕ} (B : Board n) : MvPolynomial (Fin 2) ℂ :=
  ∑ c ∈ B, (X 0 : MvPolynomial (Fin 2) ℂ) ^ c.1.val * X 1 ^ c.2.val

private lemma boardPoly_empty (n : ℕ) : boardPoly (∅ : Board n) = 0 := by
  simp [boardPoly]

private lemma boardPoly_placeTromino {n : ℕ} {B : Board n}
    {i j : ℕ} {hi : i + 1 < n} {hj : j + 1 < n}
    (hv : (Move.placeTromino i j hi hj).Valid B) :
    boardPoly ((Move.placeTromino i j hi hj).apply B) =
      boardPoly B + (X 0 : MvPolynomial (Fin 2) ℂ) ^ i * X 1 ^ j * (1 + X 0 + X 1) := by
  have hdisj : Disjoint B (trominoCells i j hi hj) := by
    rw [Finset.disjoint_right]
    intro c hc
    dsimp [trominoCells] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2
  have h12 : (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ≠
      ((⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) : Fin n × Fin n) := by
    simp [Fin.ext_iff]
  have h13 : (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ≠
      ((⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩) : Fin n × Fin n) := by
    simp [Fin.ext_iff]
  have h23 : (⟨i + 1, hi⟩, ⟨j, Nat.lt_of_succ_lt hj⟩) ≠
      ((⟨i, Nat.lt_of_succ_lt hi⟩, ⟨j + 1, hj⟩) : Fin n × Fin n) := by
    simp [Fin.ext_iff]
  simp only [Move.apply]
  unfold boardPoly
  rw [Finset.sum_union hdisj]
  unfold trominoCells
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [pow_succ]
    ring
  · simp [h23]
  · simp [h12, h13]

private lemma boardPoly_clearCol {n : ℕ} {B : Board n} {i : Fin n}
    (hv : (Move.clearCol i).Valid B) :
    boardPoly ((Move.clearCol i).apply B) =
      boardPoly B - (X 0 : MvPolynomial (Fin 2) ℂ) ^ i.val * ∑ j ∈ range n, X 1 ^ j := by
  have hpart : B.filter (fun c ↦ c.1 ≠ i) ∪ B.filter (fun c ↦ c.1 = i) = B := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, ne_eq]
    by_cases h : c.1 = i <;> simp [h]
  have hdisj : Disjoint (B.filter (fun c ↦ c.1 ≠ i)) (B.filter (fun c ↦ c.1 = i)) := by
    rw [Finset.disjoint_filter]
    intro c _ hne heq
    exact hne heq
  have hcol : B.filter (fun c ↦ c.1 = i) = Finset.univ.image (fun j : Fin n ↦ (i, j)) := by
    ext ⟨i', j'⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨j', rfl, rfl⟩
    · rintro ⟨j, rfl, rfl⟩
      exact ⟨hv j, rfl⟩
  have hinj : Set.InjOn (fun j : Fin n ↦ (i, j)) (Finset.univ : Finset (Fin n)) :=
    fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  have hsum : boardPoly B = boardPoly ((Move.clearCol i).apply B) +
      (X 0 : MvPolynomial (Fin 2) ℂ) ^ i.val * ∑ j ∈ range n, X 1 ^ j := by
    simp only [Move.apply]
    unfold boardPoly
    conv_lhs => rw [← hpart]
    rw [Finset.sum_union hdisj, hcol, Finset.sum_image hinj]
    dsimp only
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  exact eq_sub_of_add_eq (Eq.symm hsum)

private lemma boardPoly_clearRow {n : ℕ} {B : Board n} {j : Fin n}
    (hv : (Move.clearRow j).Valid B) :
    boardPoly ((Move.clearRow j).apply B) =
      boardPoly B - (X 1 : MvPolynomial (Fin 2) ℂ) ^ j.val * ∑ i ∈ range n, X 0 ^ i := by
  have hpart : B.filter (fun c ↦ c.2 ≠ j) ∪ B.filter (fun c ↦ c.2 = j) = B := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, ne_eq]
    by_cases h : c.2 = j <;> simp [h]
  have hdisj : Disjoint (B.filter (fun c ↦ c.2 ≠ j)) (B.filter (fun c ↦ c.2 = j)) := by
    rw [Finset.disjoint_filter]
    intro c _ hne heq
    exact hne heq
  have hrow : B.filter (fun c ↦ c.2 = j) = Finset.univ.image (fun i : Fin n ↦ (i, j)) := by
    ext ⟨i', j'⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨i', rfl, rfl⟩
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨hv i, rfl⟩
  have hinj : Set.InjOn (fun i : Fin n ↦ (i, j)) (Finset.univ : Finset (Fin n)) :=
    fun _ _ _ _ h ↦ (Prod.mk.inj h).1
  have hsum : boardPoly B = boardPoly ((Move.clearRow j).apply B) +
      (X 1 : MvPolynomial (Fin 2) ℂ) ^ j.val * ∑ i ∈ range n, X 0 ^ i := by
    simp only [Move.apply]
    unfold boardPoly
    conv_lhs => rw [← hpart]
    rw [Finset.sum_union hdisj, hrow, Finset.sum_image hinj]
    dsimp only
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range, mul_comm]
  exact eq_sub_of_add_eq (Eq.symm hsum)

private def trominoCount {n : ℕ} : List (Move n) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | .placeTromino i' j' _ _ :: ms, i, j =>
      (if i' = i ∧ j' = j then 1 else 0) + trominoCount ms i j
  | _ :: ms, i, j => trominoCount ms i j

private def colClearCount {n : ℕ} : List (Move n) → Fin n → ℕ
  | [], _ => 0
  | .clearCol i' :: ms, i => (if i' = i then 1 else 0) + colClearCount ms i
  | _ :: ms, i => colClearCount ms i

private def rowClearCount {n : ℕ} : List (Move n) → Fin n → ℕ
  | [], _ => 0
  | .clearRow j' :: ms, j => (if j' = j then 1 else 0) + rowClearCount ms j
  | _ :: ms, j => rowClearCount ms j

private noncomputable def polyP (n : ℕ) (ms : List (Move n)) : MvPolynomial (Fin 2) ℂ :=
  ∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1),
    C (trominoCount ms i j : ℂ) * X 0 ^ i * X 1 ^ j

private noncomputable def polyQ (n : ℕ) (ms : List (Move n)) : MvPolynomial (Fin 2) ℂ :=
  ∑ i : Fin n, C (colClearCount ms i : ℂ) * X 0 ^ i.val

private noncomputable def polyR (n : ℕ) (ms : List (Move n)) : MvPolynomial (Fin 2) ℂ :=
  ∑ j : Fin n, C (rowClearCount ms j : ℂ) * X 1 ^ j.val

private lemma polyP_cons_placeTromino {n : ℕ} (ms : List (Move n))
    (i₀ j₀ : ℕ) (hi₀ : i₀ + 1 < n) (hj₀ : j₀ + 1 < n) :
    polyP n (.placeTromino i₀ j₀ hi₀ hj₀ :: ms) =
      polyP n ms + (X 0 : MvPolynomial (Fin 2) ℂ) ^ i₀ * X 1 ^ j₀ := by
  unfold polyP
  have hi₀' : i₀ ∈ range (n - 1) := Finset.mem_range.mpr (by omega)
  have hj₀' : j₀ ∈ range (n - 1) := Finset.mem_range.mpr (by omega)
  simp only [trominoCount, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, map_add,
    add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hjb
      simp [hjb.symm]
    · intro hb'
      exact False.elim (hb' hj₀')
  · intro i _ hia
    apply Finset.sum_eq_zero
    intro j _
    simp [hia.symm]
  · intro ha'
    exact False.elim (ha' hi₀')

private lemma polyQ_cons_clearCol {n : ℕ} (ms : List (Move n)) (i₀ : Fin n) :
    polyQ n (.clearCol i₀ :: ms) =
      polyQ n ms + (X 0 : MvPolynomial (Fin 2) ℂ) ^ i₀.val := by
  unfold polyQ
  simp only [colClearCount, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, map_add,
    add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hia
    simp [hia.symm]
  · intro ha'
    exact False.elim (ha' (Finset.mem_univ i₀))

private lemma polyR_cons_clearRow {n : ℕ} (ms : List (Move n)) (j₀ : Fin n) :
    polyR n (.clearRow j₀ :: ms) =
      polyR n ms + (X 1 : MvPolynomial (Fin 2) ℂ) ^ j₀.val := by
  unfold polyR
  simp only [rowClearCount, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, map_add,
    add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hjb
    simp [hjb.symm]
  · intro hb'
    exact False.elim (hb' (Finset.mem_univ j₀))

private lemma boardPoly_telescoping {n : ℕ} {B₁ B₂ : Board n} {ms : List (Move n)}
    (hv : ValidMoves B₁ ms B₂) :
    boardPoly B₂ - boardPoly B₁ =
      polyP n ms * (1 + X 0 + X 1)
      - polyQ n ms * (∑ j ∈ range n, X 1 ^ j)
      - polyR n ms * (∑ i ∈ range n, X 0 ^ i) := by
  induction hv with
  | nil B =>
    have hP : polyP n [] = 0 := by simp [polyP, trominoCount]
    have hQ : polyQ n [] = 0 := by simp [polyQ, colClearCount]
    have hR : polyR n [] = 0 := by simp [polyR, rowClearCount]
    rw [hP, hQ, hR]
    ring
  | @cons B₁ B₂ B₃ m ms hvalid happ _ ih =>
    subst happ
    cases m with
    | placeTromino i j hi hj =>
      have hstep := boardPoly_placeTromino hvalid
      have hP := polyP_cons_placeTromino ms i j hi hj
      have hQ : polyQ n (.placeTromino i j hi hj :: ms) = polyQ n ms := rfl
      have hR : polyR n (.placeTromino i j hi hj :: ms) = polyR n ms := rfl
      rw [hP, hQ, hR]
      linear_combination ih + hstep
    | clearCol i =>
      have hstep := boardPoly_clearCol hvalid
      have hP : polyP n (.clearCol i :: ms) = polyP n ms := rfl
      have hQ := polyQ_cons_clearCol ms i
      have hR : polyR n (.clearCol i :: ms) = polyR n ms := rfl
      rw [hP, hQ, hR]
      linear_combination ih + hstep
    | clearRow j =>
      have hstep := boardPoly_clearRow hvalid
      have hP : polyP n (.clearRow j :: ms) = polyP n ms := rfl
      have hQ : polyQ n (.clearRow j :: ms) = polyQ n ms := rfl
      have hR := polyR_cons_clearRow ms j
      rw [hP, hQ, hR]
      linear_combination ih + hstep

private noncomputable def rootOfUnity (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

private noncomputable def nontrivialRootsOfUnity (n : ℕ) : Finset ℂ :=
  (Finset.Ico 1 n).image (rootOfUnity n)

private lemma rootOfUnity_pow_n {n k : ℕ} (hn : 0 < n) :
    (rootOfUnity n k) ^ n = 1 := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      (k : ℕ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]
  rw [harg]
  exact Complex.exp_nat_mul_two_pi_mul_I k

private lemma rootOfUnity_ne_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    rootOfUnity n k ≠ 1 := by
  unfold rootOfUnity
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck : (k : ℂ) = (m : ℂ) * (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    have hmul := congrArg (fun z ↦ z * (n : ℂ)) hm
    rw [div_mul_cancel₀ _ hn0] at hmul
    linear_combination hmul
  have hzk : (k : ℤ) = m * (n : ℤ) := by
    exact_mod_cast hck
  have hpos : (0 : ℤ) < m * (n : ℤ) := by omega
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m ≤ 0 := by omega
    have : m * (n : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (by omega)
    omega
  have : (n : ℤ) ≤ m * (n : ℤ) := by nlinarith
  omega

private lemma rootOfUnity_injOn (n : ℕ) :
    Set.InjOn (rootOfUnity n) (Finset.Ico 1 n) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.coe_Ico, Set.mem_Ico] at hk₁ hk₂
  unfold rootOfUnity at heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨m, hm⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck : (k₁ : ℂ) = (k₂ : ℂ) + (m : ℂ) * (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    have hmul := congrArg (fun z ↦ z * (n : ℂ)) hm
    rw [add_mul, div_mul_cancel₀ _ hn0, div_mul_cancel₀ _ hn0] at hmul
    linear_combination hmul
  have hzk : (k₁ : ℤ) = (k₂ : ℤ) + m * (n : ℤ) := by
    exact_mod_cast hck
  have hk₁_ge : (1 : ℤ) ≤ (k₁ : ℤ) := by exact_mod_cast hk₁.1
  have hk₁_lt : (k₁ : ℤ) < (n : ℤ) := by exact_mod_cast hk₁.2
  have hk₂_ge : (1 : ℤ) ≤ (k₂ : ℤ) := by exact_mod_cast hk₂.1
  have hk₂_lt : (k₂ : ℤ) < (n : ℤ) := by exact_mod_cast hk₂.2
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have : m ≤ -1 := by omega
      have hmul_le : m * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
      linarith
    · have : 1 ≤ m := by omega
      have hmul_ge : (n : ℤ) ≤ m * (n : ℤ) := by nlinarith
      linarith
  rw [hm0, zero_mul, add_zero] at hzk
  exact_mod_cast hzk

private lemma card_nontrivialRootsOfUnity (n : ℕ) :
    (nontrivialRootsOfUnity n).card = n - 1 := by
  unfold nontrivialRootsOfUnity
  rw [Finset.card_image_of_injOn (rootOfUnity_injOn n), Nat.card_Ico]

private lemma mem_nontrivialRootsOfUnity_props {n : ℕ} {ζ : ℂ}
    (hζ : ζ ∈ nontrivialRootsOfUnity n) :
    ζ ^ n = 1 ∧ ζ ≠ 1 ∧ (∑ j ∈ range n, ζ ^ j = 0) ∧ Complex.normSq ζ = 1 := by
  unfold nontrivialRootsOfUnity at hζ
  rcases Finset.mem_image.mp hζ with ⟨k, hk, rfl⟩
  rw [Finset.mem_Ico] at hk
  have hn : 0 < n := by omega
  have hpow : (rootOfUnity n k) ^ n = 1 := rootOfUnity_pow_n hn
  have hne : rootOfUnity n k ≠ 1 := rootOfUnity_ne_one hk.1 hk.2
  have hgeom : ∑ j ∈ range n, (rootOfUnity n k) ^ j = 0 := by
    have hmul := geom_sum_mul (rootOfUnity n k) n
    rw [hpow, sub_self, mul_eq_zero] at hmul
    rcases hmul with h | h
    · exact h
    · exact False.elim (hne (sub_eq_zero.mp h))
  have hnorm : Complex.normSq (rootOfUnity n k) = 1 := by
    unfold rootOfUnity
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  exact ⟨hpow, hne, hgeom, hnorm⟩

private lemma complex_cube_eq_one_of_sum_eq_zero {a₁ a₂ : ℂ}
    (hsum : 1 + a₁ + a₂ = 0) (hn₁ : Complex.normSq a₁ = 1) (hn₂ : Complex.normSq a₂ = 1) :
    a₁ ^ 3 = 1 := by
  have ha₂ : a₂ = -1 - a₁ := by linear_combination hsum
  rw [ha₂] at hn₂
  rw [Complex.normSq_apply] at hn₁ hn₂
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.sub_im, Complex.neg_im,
    Complex.one_im] at hn₂
  have hre : a₁.re = -1 / 2 := by linarith
  have him : a₁.im ^ 2 = 3 / 4 := by
    rw [hre] at hn₁
    nlinarith
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
    calc
      ((a₁.re * a₁.re - a₁.im * a₁.im) * a₁.re - (a₁.re * a₁.im + a₁.im * a₁.re) * a₁.im)
        = a₁.re ^ 3 - 3 * a₁.re * a₁.im ^ 2 := by ring
      _ = (-1 / 2) ^ 3 - 3 * (-1 / 2) * (3 / 4) := by rw [hre, him]
      _ = 1 := by ring
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
    calc
      ((a₁.re * a₁.re - a₁.im * a₁.im) * a₁.im + (a₁.re * a₁.im + a₁.im * a₁.re) * a₁.re)
        = a₁.im * (3 * a₁.re ^ 2 - a₁.im ^ 2) := by ring
      _ = a₁.im * (3 * (-1 / 2) ^ 2 - 3 / 4) := by rw [hre, him]
      _ = 0 := by ring

/-- If `n ≥ 2` and the `n × n` board can be cleared in a nonzero number of valid moves, then
`3 ∣ n`. -/
theorem three_dvd_of_canClearInNonzeroMoves {n : ℕ} (hn : 2 ≤ n)
    (hclear : CanClearInNonzeroMoves n) : 3 ∣ n := by
  rcases hclear with ⟨ms, hne, hv⟩
  have htele := boardPoly_telescoping hv
  rw [boardPoly_empty, sub_self] at htele
  -- First move must place a tromino, so `polyP n ms` has at least one nonzero coefficient.
  cases ms with
  | nil => exact False.elim (hne rfl)
  | cons m ms' =>
    cases hv with
    | cons hvalid _ _ =>
      have hex : ∃ p ∈ range (n - 1) ×ˢ range (n - 1), trominoCount (m :: ms') p.1 p.2 ≠ 0 := by
        cases m with
        | placeTromino i j hi hj =>
          refine ⟨(i, j), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
          simp [trominoCount]
        | clearCol i =>
          exact False.elim (Finset.notMem_empty _ (hvalid ⟨0, by omega⟩))
        | clearRow j =>
          exact False.elim (Finset.notMem_empty _ (hvalid ⟨0, by omega⟩))
      let active := (range (n - 1) ×ˢ range (n - 1)).filter
        (fun p ↦ trominoCount (m :: ms') p.1 p.2 ≠ 0)
      have hactive : active.Nonempty := by
        rcases hex with ⟨p, hp, hcnt⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hcnt⟩⟩
      let M := active.sup (fun p ↦ p.1 + p.2)
      obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_mem_eq_sup active hactive (fun p ↦ p.1 + p.2)
      have hp₀_prod := (Finset.mem_filter.mp hp₀_mem).1
      have hp₀_cnt := (Finset.mem_filter.mp hp₀_mem).2
      have hp₀_lt1 : p₀.1 < n - 1 := Finset.mem_range.mp (Finset.mem_product.mp hp₀_prod).1
      have hp₀_lt2 : p₀.2 < n - 1 := Finset.mem_range.mp (Finset.mem_product.mp hp₀_prod).2
      let P := polyP n (m :: ms')
      let t := twoVarMonom p₀.1 p₀.2
      have hPeq : P = twoVarPoly (n - 1 - 1) (n - 1 - 1)
          (fun i j ↦ (trominoCount (m :: ms') i j : ℂ)) := by
        dsimp [P]
        unfold polyP twoVarPoly
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n - 1)]
      have ht : P.coeff t ≠ 0 := by
        rw [hPeq]
        dsimp [t]
        rw [coeff_twoVarPoly (n - 1 - 1) (n - 1 - 1)
          (fun i j ↦ (trominoCount (m :: ms') i j : ℂ)) (by omega) (by omega)]
        exact Nat.cast_ne_zero.mpr hp₀_cnt
      have ht' : P.totalDegree = t.degree := by
        apply le_antisymm
        · dsimp [P, polyP]
          refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le ?_)
          intro i hi
          refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le ?_)
          intro j hj
          by_cases hzero : trominoCount (m :: ms') i j = 0
          · simp [hzero]
          · rw [term_eq_monomial]
            refine le_trans (totalDegree_monomial_le _ _) ?_
            change (twoVarMonom i j).degree ≤ t.degree
            rw [twoVarMonom_degree, twoVarMonom_degree, ← hp₀_max]
            have hmem_act : (i, j) ∈ active :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hzero⟩
            exact Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hmem_act
        · exact le_totalDegree (mem_support_iff.mpr ht)
      let A := nontrivialRootsOfUnity n
      have hcard : A.card = n - 1 := card_nontrivialRootsOfUnity n
      let S : Fin 2 → Finset ℂ := fun _ ↦ A
      have htS : ∀ idx : Fin 2, t idx < (S idx).card := by
        intro idx
        fin_cases idx
        · dsimp [t, S]
          rw [twoVarMonom_zero, hcard]
          omega
        · dsimp [t, S]
          rw [twoVarMonom_one, hcard]
          omega
      obtain ⟨s, hsS, hPne⟩ :=
        MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero P t ht ht' S htS
      have hs0 : s 0 ∈ A := hsS 0
      have hs1 : s 1 ∈ A := hsS 1
      obtain ⟨hs0_pow, hs0_ne, hs0_geom, hs0_norm⟩ := mem_nontrivialRootsOfUnity_props hs0
      obtain ⟨_, _, hs1_geom, hs1_norm⟩ := mem_nontrivialRootsOfUnity_props hs1
      have heval := congrArg (eval s) htele
      simp only [map_zero, map_sub, map_mul, map_add, map_one, map_sum, map_pow, eval_X] at heval
      rw [hs0_geom, hs1_geom, mul_zero, mul_zero, sub_zero, sub_zero, eq_comm, mul_eq_zero] at heval
      have hsum : 1 + s 0 + s 1 = 0 := by
        rcases heval with h | h
        · exact False.elim (hPne h)
        · exact h
      have hcube : s 0 ^ 3 = 1 := complex_cube_eq_one_of_sum_eq_zero hsum hs0_norm hs1_norm
      have hmod_pow : s 0 ^ (n % 3) = 1 := by
        have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
        have h1 : (s 0 ^ 3) ^ (n / 3) * s 0 ^ (n % 3) = 1 := by
          rw [← pow_mul, ← pow_add, hdiv, hs0_pow]
        rw [hcube, one_pow, one_mul] at h1
        exact h1
      have hmod_cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      have hmod0 : n % 3 = 0 := by
        rcases hmod_cases with hmod | hmod | hmod
        · exact hmod
        · rw [hmod, pow_one] at hmod_pow
          exact False.elim (hs0_ne hmod_pow)
        · rw [hmod] at hmod_pow
          have hs0_eq : s 0 = 1 := by
            calc
              s 0 = 1 * s 0 := (one_mul _).symm
              _ = s 0 ^ 2 * s 0 := by rw [hmod_pow]
              _ = s 0 ^ 3 := by ring
              _ = 1 := hcube
          exact False.elim (hs0_ne hs0_eq)
      exact Nat.dvd_of_mod_eq_zero hmod0

/-! ### Section 5: Main Characterization (USAMO 2021 Problem 3) -/

/-- **USAMO 2021, Problem 3** (proposed by Shaunak Kishore and Alex Zhai):
for an integer `n ≥ 2`, starting from an empty `n × n` board, it is possible to reach an empty
board after a nonzero number of legal L-tromino placements and full-row/full-column removals if
and only if `3 ∣ n`. -/
theorem usamo2021_problem3 {n : ℕ} (hn : 2 ≤ n) :
    CanClearInNonzeroMoves n ↔ 3 ∣ n :=
  ⟨three_dvd_of_canClearInNonzeroMoves hn, canClearInNonzeroMoves_of_three_dvd hn⟩

end Papers.arxiv_2406_09518
