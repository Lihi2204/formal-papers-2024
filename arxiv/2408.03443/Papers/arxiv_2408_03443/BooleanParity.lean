module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel L. Freed, "Combinatorial
   Nullstellensatz Techniques", arXiv:2408.03443 (v1), https://arxiv.org/abs/2408.03443v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2408_03443.Exclusion

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.Finite.Basic

/-!
# Boolean-Cube Parity Corollaries, Reduced Polynomials, and Nonzero Multiplicity

This module formalizes Section 2 ("General Corollaries of Exclusion Polynomials", lines 171–187)
of Daniel L. Freed's preprint *Combinatorial Nullstellensatz Techniques* (`arXiv:2408.03443v1`)
under standard Lean axioms.

Using the Boolean-cube point-exclusion polynomial `(-1)^{|c|+1} ∏ i, ((1 - c_i) - x_i)` and
Lasoń's Generalized Combinatorial Nullstellensatz over `ZMod p`, we establish parity congruences
modulo `p` for subsets of `{0, 1}^n` defined by polynomial non-vanishing or common vanishing,
analyze the statement discrepancy in Theorem 7 for `p > 2` together with its sharp repairs, and
prove Theorem 8 on reduced polynomials over `ZMod p` with a unique nonzero value.

## Main declarations

- `Papers.arxiv_2408_03443.boolCube`, `Papers.arxiv_2408_03443.boolCube_def`,
  `Papers.arxiv_2408_03443.mem_boolCube_iff`: the Boolean cube `{0, 1}^n` in `Fin n → F`.
- `Papers.arxiv_2408_03443.onesCount`, `Papers.arxiv_2408_03443.onesCount_def`: Hamming weight
  (number of coordinates equal to `1`) of a tuple in `Fin n → F`.
- `Papers.arxiv_2408_03443.boolEvenSubsets`, `Papers.arxiv_2408_03443.boolEvenSubsets_def`,
  `Papers.arxiv_2408_03443.mem_boolEvenSubsets_iff`,
  `Papers.arxiv_2408_03443.boolOddSubsets`, `Papers.arxiv_2408_03443.boolOddSubsets_def`,
  `Papers.arxiv_2408_03443.mem_boolOddSubsets_iff`: even-weight and odd-weight slices of
  `boolCube n F` satisfying a predicate `P`.
- `Papers.arxiv_2408_03443.indicatorVec`, `Papers.arxiv_2408_03443.indicatorVec_def`,
  `Papers.arxiv_2408_03443.indicatorVec_apply`,
  `Papers.arxiv_2408_03443.onesCount_indicatorVec`,
  `Papers.arxiv_2408_03443.indicatorVec_mem_boolCube`: `{0, 1}`-valued indicator vectors of
  finite subsets.
- `Papers.arxiv_2408_03443.boolExclusionPoly`,
  `Papers.arxiv_2408_03443.boolExclusionPoly_def`,
  `Papers.arxiv_2408_03443.eval_boolExclusionPoly_self`,
  `Papers.arxiv_2408_03443.eval_boolExclusionPoly_of_ne`,
  `Papers.arxiv_2408_03443.coeff_boolExclusionPoly_top`,
  `Papers.arxiv_2408_03443.le_one_of_mem_boolExclusionPoly_support`: Boolean-cube exclusion
  polynomial, its evaluations on `{0, 1}^n`, top multilinear coefficient, and degree bound `≤ 1`
  in each variable.
- `Papers.arxiv_2408_03443.card_boolEvenSubsets_eq_card_boolOddSubsets_of_indicator`,
  `Papers.arxiv_2408_03443.theorem6_ne_zero`, `Papers.arxiv_2408_03443.theorem6_eq_zero`,
  `Papers.arxiv_2408_03443.theorem6_corollary_common_roots`,
  `Papers.arxiv_2408_03443.theorem6_corollary_subsets`: Theorem 6 and its two corollaries on
  equality modulo `p` of even and odd Boolean-cube solutions.
- `Papers.arxiv_2408_03443.erratum_theorem7_counterexample`,
  `Papers.arxiv_2408_03443.theorem7_zmod_two`, `Papers.arxiv_2408_03443.boolReduce`,
  `Papers.arxiv_2408_03443.boolReduce_def`,
  `Papers.arxiv_2408_03443.eval_boolReduce_of_mem_boolCube`,
  `Papers.arxiv_2408_03443.le_one_of_mem_boolReduce_support`,
  `Papers.arxiv_2408_03443.theorem7_repaired_boolReduce`,
  `Papers.arxiv_2408_03443.theorem7_repaired_sum`: counterexample to Theorem 7 for `p = 3`,
  validity for `p = 2`, and sharp repairs for all primes `p`.
- `Papers.arxiv_2408_03443.IsReducedModPrime`, `Papers.arxiv_2408_03443.isReducedModPrime_def`,
  `Papers.arxiv_2408_03443.isReducedModPrime_iff`,
  `Papers.arxiv_2408_03443.theorem8_multiple_nonzero`,
  `Papers.arxiv_2408_03443.theorem8_unique_nonzero_coeff`: Theorem 8 on multiple nonzero values
  and top-monomial coefficients of reduced polynomials over `ZMod p`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.03443v1`), Section 2
("General Corollaries of Exclusion Polynomials", lines 171–187):
- Theorem 6 (lines 173–174): `boolExclusionPoly`,
  `card_boolEvenSubsets_eq_card_boolOddSubsets_of_indicator`, `theorem6_ne_zero`,
  `theorem6_eq_zero`.
- First Corollary to Theorem 6 (line 175): `theorem6_corollary_common_roots`.
- Second Corollary to Theorem 6 (line 176): `theorem6_corollary_subsets`.
- Theorem 7 (lines 178–182): `erratum_theorem7_counterexample`, `theorem7_zmod_two`,
  `boolReduce`, `theorem7_repaired_boolReduce`, `theorem7_repaired_sum`.
- Theorem 8 (lines 183–187): `IsReducedModPrime`, `theorem8_multiple_nonzero`,
  `theorem8_unique_nonzero_coeff`.

## Formalization Notes

- **Section 2, Theorem 7 (`main.tex`, lines 178–182,
  `arXiv:2408.03443v1`)**: The statement reduces the degrees of terms of `f ^ (p - 1)` modulo
  `p - 1` (yielding exponents in `{0, 1, ..., p - 1}`) and equates `|S_e| - |S_o|` modulo `p` to
  `(-1) ^ n * d`, where `d` is the coefficient of `∏ i, x_i` in the reduced polynomial `g`.
  For `p > 2`, however, `g` may still contain higher-degree monomials `∏ i, x_i ^ u_i` with
  `u_i ≥ 1` for all `i` (such as `x_0 ^ 2` when `p = 3` and `n = 1`), which agree with
  `∏ i, x_i` on `{0, 1}^n` and contribute to the top multilinear coefficient upon Boolean-cube
  reduction. Specifically, for `p = 3`, `n = 1`, and `f = X 0`, the reduced polynomial
  `g = X 0 ^ 2` has `d = 0` at `X 0`, whereas `|S_e| = 0` and `|S_o| = 1`, so
  `|S_e| - |S_o| = 2 ≠ 0` in `ZMod 3` (`erratum_theorem7_counterexample`). The formula holds
  for `p = 2` (`theorem7_zmod_two`), and holds for all primes `p` either after further reducing
  exponents to `{0, 1}` via `boolReduce` (`theorem7_repaired_boolReduce`) or by summing
  `g.coeff u` over all `u ∈ g.support` with `∀ i, 1 ≤ u i` (`theorem7_repaired_sum`).
-/

@[expose] public section

namespace Papers.arxiv_2408_03443

/-! ### Boolean cube `{0, 1}^n`, indicator vectors, and exclusion polynomial -/

/-- The Boolean cube `{0, 1}^n` of `n`-tuples over `F`. -/
def boolCube (n : ℕ) (F : Type*) [Zero F] [One F] [DecidableEq F] : Finset (Fin n → F) :=
  Fintype.piFinset fun _ ↦ ({0, 1} : Finset F)

/-- Definitional unfolding of `boolCube`. -/
lemma boolCube_def (n : ℕ) (F : Type*) [Zero F] [One F] [DecidableEq F] :
    boolCube n F = Fintype.piFinset fun _ ↦ ({0, 1} : Finset F) :=
  rfl

/-- Membership in `boolCube n F` characterizes tuples with entries in `{0, 1}`. -/
@[simp]
lemma mem_boolCube_iff {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F] {x : Fin n → F} :
    x ∈ boolCube n F ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  simp [boolCube_def, Fintype.mem_piFinset]

/-- The number of coordinates of `x : Fin n → F` equal to `1`. -/
def onesCount {n : ℕ} {F : Type*} [One F] [DecidableEq F] (x : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = 1).card

/-- Definitional unfolding of `onesCount`. -/
lemma onesCount_def {n : ℕ} {F : Type*} [One F] [DecidableEq F] (x : Fin n → F) :
    onesCount x = (Finset.univ.filter fun i ↦ x i = 1).card :=
  rfl

/-- Elements of `boolCube n F` satisfying `P` with an even number of `1`s. -/
def boolEvenSubsets {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    (P : (Fin n → F) → Prop) [DecidablePred P] : Finset (Fin n → F) :=
  (boolCube n F).filter fun x ↦ P x ∧ Even (onesCount x)

/-- Definitional unfolding of `boolEvenSubsets`. -/
lemma boolEvenSubsets_def {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    (P : (Fin n → F) → Prop) [DecidablePred P] :
    boolEvenSubsets P = (boolCube n F).filter fun x ↦ P x ∧ Even (onesCount x) :=
  rfl

/-- Membership in `boolEvenSubsets P`. -/
@[simp]
lemma mem_boolEvenSubsets_iff {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    {P : (Fin n → F) → Prop} [DecidablePred P] {x : Fin n → F} :
    x ∈ boolEvenSubsets P ↔ x ∈ boolCube n F ∧ P x ∧ Even (onesCount x) := by
  simp [boolEvenSubsets_def]

/-- Elements of `boolCube n F` satisfying `P` with an odd number of `1`s. -/
def boolOddSubsets {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    (P : (Fin n → F) → Prop) [DecidablePred P] : Finset (Fin n → F) :=
  (boolCube n F).filter fun x ↦ P x ∧ Odd (onesCount x)

/-- Definitional unfolding of `boolOddSubsets`. -/
lemma boolOddSubsets_def {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    (P : (Fin n → F) → Prop) [DecidablePred P] :
    boolOddSubsets P = (boolCube n F).filter fun x ↦ P x ∧ Odd (onesCount x) :=
  rfl

/-- Membership in `boolOddSubsets P`. -/
@[simp]
lemma mem_boolOddSubsets_iff {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    {P : (Fin n → F) → Prop} [DecidablePred P] {x : Fin n → F} :
    x ∈ boolOddSubsets P ↔ x ∈ boolCube n F ∧ P x ∧ Odd (onesCount x) := by
  simp [boolOddSubsets_def]

private lemma boolEvenSubsets_congr {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    {P Q : (Fin n → F) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ boolCube n F, (P x ↔ Q x)) :
    boolEvenSubsets P = boolEvenSubsets Q := by
  ext x
  simp only [mem_boolEvenSubsets_iff]
  constructor <;> rintro ⟨hx, hp, hev⟩
  · exact ⟨hx, (h x hx).mp hp, hev⟩
  · exact ⟨hx, (h x hx).mpr hp, hev⟩

private lemma boolOddSubsets_congr {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    {P Q : (Fin n → F) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ boolCube n F, (P x ↔ Q x)) :
    boolOddSubsets P = boolOddSubsets Q := by
  ext x
  simp only [mem_boolOddSubsets_iff]
  constructor <;> rintro ⟨hx, hp, hodd⟩
  · exact ⟨hx, (h x hx).mp hp, hodd⟩
  · exact ⟨hx, (h x hx).mpr hp, hodd⟩

/-- The `{0, 1}`-valued indicator vector of a finite subset `S : Finset α`. -/
def indicatorVec {α : Type*} [DecidableEq α] (F : Type*) [Zero F] [One F]
    (S : Finset α) : α → F :=
  fun a ↦ if a ∈ S then 1 else 0

/-- Definitional unfolding of `indicatorVec`. -/
lemma indicatorVec_def {α : Type*} [DecidableEq α] (F : Type*) [Zero F] [One F]
    (S : Finset α) :
    indicatorVec F S = fun a ↦ if a ∈ S then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `indicatorVec F S`. -/
@[simp]
lemma indicatorVec_apply {α : Type*} [DecidableEq α] (F : Type*) [Zero F] [One F]
    (S : Finset α) (a : α) :
    indicatorVec F S a = if a ∈ S then 1 else 0 :=
  rfl

/-- When `(1 : F) ≠ 0`, the number of `1`s in `indicatorVec F S` equals `S.card`. -/
lemma onesCount_indicatorVec {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    (S : Finset (Fin n)) (h1 : (1 : F) ≠ 0) :
    onesCount (indicatorVec F S) = S.card := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ indicatorVec F S i = 1) = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [indicatorVec_apply, hi, h1.symm]
  rw [onesCount_def, hfilt]

private lemma coeff_add_apply {n : ℕ} {F : Type*} [CommSemiring F]
    (f g : MvPolynomial (Fin n) F) (m : Fin n →₀ ℕ) :
    (f + g).coeff m = f.coeff m + g.coeff m := by
  rw [← MvPolynomial.coeffAddMonoidHom_apply, map_add,
    MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply]

/-- Every indicator vector `indicatorVec F S` lies in `boolCube n F`. -/
lemma indicatorVec_mem_boolCube {n : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    (S : Finset (Fin n)) :
    indicatorVec F S ∈ boolCube n F := by
  rw [mem_boolCube_iff]
  intro i
  rw [indicatorVec_apply]
  split_ifs <;> simp

/-- Boolean-cube point-exclusion polynomial `(-1)^{|c|+1} ∏ i, ((1 - c_i) - x_i)` taking
value `-1` at `c ∈ {0, 1}^n` and `0` at every other point `x ∈ {0, 1}^n`. -/
noncomputable def boolExclusionPoly {n : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (c : Fin n → F) : MvPolynomial (Fin n) F :=
  MvPolynomial.C ((-1 : F) ^ (onesCount c + 1)) *
    ∏ i : Fin n, (MvPolynomial.C (1 - c i) - MvPolynomial.X i)

/-- Definitional unfolding of `boolExclusionPoly`. -/
lemma boolExclusionPoly_def {n : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (c : Fin n → F) :
    boolExclusionPoly c =
      MvPolynomial.C ((-1 : F) ^ (onesCount c + 1)) *
        ∏ i : Fin n, (MvPolynomial.C (1 - c i) - MvPolynomial.X i) :=
  rfl

private lemma prod_bool_self_sub {n : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    {c : Fin n → F} (hc : c ∈ boolCube n F) (J : Finset (Fin n)) :
    ∏ i ∈ J, ((1 - c i) - c i) = (-1 : F) ^ (J.filter fun i ↦ c i = 1).card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert k J' hk ih =>
    rw [Finset.prod_insert hk, Finset.filter_insert, ih]
    split_ifs with hck
    · have hk_not : k ∉ J'.filter (fun i ↦ c i = 1) := fun h ↦ hk (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hk_not, hck]
      ring
    · have hck0 : c k = 0 := by
        rcases mem_boolCube_iff.mp hc k with h0 | h1
        · exact h0
        · exact (hck h1).elim
      rw [hck0]
      ring

/-- Evaluating `boolExclusionPoly c` at `c ∈ boolCube n F` yields `-1`. -/
lemma eval_boolExclusionPoly_self {n : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (c : Fin n → F) (hc : c ∈ boolCube n F) :
    MvPolynomial.eval c (boolExclusionPoly c) = -1 := by
  rw [boolExclusionPoly_def]
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_sub, MvPolynomial.eval_X]
  rw [prod_bool_self_sub hc Finset.univ, ← onesCount_def c, ← pow_add]
  have hexp : onesCount c + 1 + onesCount c = 2 * onesCount c + 1 := by omega
  rw [hexp, pow_succ, pow_mul]
  simp

/-- Evaluating `boolExclusionPoly c` at any `x ∈ boolCube n F` with `x ≠ c` yields `0`. -/
lemma eval_boolExclusionPoly_of_ne {n : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (c : Fin n → F) (hc : c ∈ boolCube n F) {x : Fin n → F} (hx : x ∈ boolCube n F)
    (hxc : x ≠ c) :
    MvPolynomial.eval x (boolExclusionPoly c) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxc
  rw [boolExclusionPoly_def]
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_sub, MvPolynomial.eval_X]
  have hzero : (1 - c i) - x i = 0 := by
    rcases mem_boolCube_iff.mp hc i with hc0 | hc1 <;>
      rcases mem_boolCube_iff.mp hx i with hx0 | hx1
    · exact (hi (hx0.trans hc0.symm)).elim
    · rw [hc0, hx1]
      ring
    · rw [hc1, hx0]
      ring
    · exact (hi (hx1.trans hc1.symm)).elim
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]

private lemma linear_bool_factor_props {n : ℕ} {F : Type*} [CommRing F]
    (a : F) (j : Fin n) :
    (∀ m : Fin n →₀ ℕ,
      (MvPolynomial.C a - MvPolynomial.X j).coeff m ≠ 0 →
        (∀ i ≠ j, m i = 0) ∧ m j ≤ 1) ∧
    (MvPolynomial.C a - MvPolynomial.X j).coeff (Finsupp.single j 1) = -1 := by
  classical
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · rw [← MvPolynomial.coeffAddMonoidHom_apply, map_sub] at hm
    simp only [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C,
      MvPolynomial.coeff_X] at hm
    split_ifs at hm with h0 h1 h1
    · subst h0
      simp
    · subst h0
      simp
    · subst h1
      refine ⟨fun i hij ↦ Finsupp.single_eq_of_ne hij, ?_⟩
      simp
    · exact (hm (sub_self 0)).elim
  · rw [← MvPolynomial.coeffAddMonoidHom_apply, map_sub]
    simp only [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C,
      MvPolynomial.coeff_X]
    have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single j 1 := by
      intro h
      have hj := congrArg (fun g : Fin n →₀ ℕ ↦ g j) h
      simp at hj
    simp [hne]

private lemma prod_finset_bool_factor_props {n : ℕ} {F : Type*} [CommRing F]
    (c : Fin n → F) (J : Finset (Fin n)) :
    (∀ m : Fin n →₀ ℕ,
      (∏ j ∈ J, (MvPolynomial.C (1 - c j) - MvPolynomial.X j)).coeff m ≠ 0 →
        (∀ i ∉ J, m i = 0) ∧ (∀ i ∈ J, m i ≤ 1)) ∧
    (∏ j ∈ J, (MvPolynomial.C (1 - c j) - MvPolynomial.X j)).coeff
      (∑ j ∈ J, Finsupp.single j 1) = (-1 : F) ^ J.card := by
  classical
  let Q : Fin n → MvPolynomial (Fin n) F := fun j ↦ MvPolynomial.C (1 - c j) - MvPolynomial.X j
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun m hm ↦ ?_, by simp⟩
    rw [Finset.prod_empty, MvPolynomial.coeff_one] at hm
    split_ifs at hm with hm0
    · subst hm0
      simp
    · exact (hm rfl).elim
  | @insert k J' hk ih =>
    obtain ⟨ih_supp, ih_coeff⟩ := ih
    rw [Finset.prod_insert hk, Finset.sum_insert hk, Finset.card_insert_of_notMem hk]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [MvPolynomial.coeff_mul] at hm
      obtain ⟨xy, hxy_mem, hxy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have hxy_eq : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy_mem
      have hk_supp := (linear_bool_factor_props (1 - c k) k).1 xy.1 (left_ne_zero_of_mul hxy_ne)
      have hJ_supp := ih_supp xy.2 (right_ne_zero_of_mul hxy_ne)
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [Finset.mem_insert, not_or] at hi
        rw [← hxy_eq, Finsupp.add_apply, hk_supp.1 i hi.1, hJ_supp.1 i hi.2, add_zero]
      · rw [← hxy_eq, Finsupp.add_apply]
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · rw [hJ_supp.1 i hk, add_zero]
          exact hk_supp.2
        · have hik : i ≠ k := fun h ↦ hk (h ▸ hi')
          rw [hk_supp.1 i hik, zero_add]
          exact hJ_supp.2 i hi'
    · rw [MvPolynomial.coeff_mul]
      let target : Fin n →₀ ℕ := Finsupp.single k 1 + ∑ j ∈ J', Finsupp.single j 1
      have hsingle : ∀ xy ∈ Finset.antidiagonal target,
          xy ≠ (Finsupp.single k 1, ∑ j ∈ J', Finsupp.single j 1) →
            (Q k).coeff xy.1 * (∏ j ∈ J', Q j).coeff xy.2 = 0 := by
        intro xy hxy hne
        by_contra hmul
        have hk_supp := (linear_bool_factor_props (1 - c k) k).1 xy.1 (left_ne_zero_of_mul hmul)
        have hJ_supp := ih_supp xy.2 (right_ne_zero_of_mul hmul)
        have hxy_eq : xy.1 + xy.2 = target := Finset.mem_antidiagonal.mp hxy
        have hsum_k : (∑ j ∈ J', Finsupp.single j 1) k = 0 := by
          rw [Finset.sum_apply']
          exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (fun h ↦ hk (h ▸ hj))
        have h1 : xy.1 = Finsupp.single k 1 := by
          ext i
          by_cases hik : i = k
          · rw [hik, Finsupp.single_eq_same]
            have hsum := congrArg (fun g : Fin n →₀ ℕ ↦ g k) hxy_eq
            simp only [target, Finsupp.add_apply, Finsupp.single_eq_same, hsum_k, add_zero,
              hJ_supp.1 k hk] at hsum
            exact hsum
          · rw [hk_supp.1 i hik, Finsupp.single_eq_of_ne hik]
        have h2 : xy.2 = ∑ j ∈ J', Finsupp.single j 1 := by
          ext i
          by_cases hik : i = k
          · rw [hik, hJ_supp.1 k hk, hsum_k]
          · have hsum := congrArg (fun g : Fin n →₀ ℕ ↦ g i) hxy_eq
            simp only [target, Finsupp.add_apply, hk_supp.1 i hik, zero_add] at hsum
            rwa [Finsupp.single_eq_of_ne hik, zero_add] at hsum
        exact hne (Prod.ext h1 h2)
      have hmem : (Finsupp.single k 1, ∑ j ∈ J', Finsupp.single j 1) ∈
          Finset.antidiagonal target :=
        Finset.mem_antidiagonal.mpr rfl
      rw [Finset.sum_eq_single _ hsingle (fun h ↦ (h hmem).elim),
        (linear_bool_factor_props (1 - c k) k).2, ih_coeff, pow_succ']

/-- Coefficient of the multilinear monomial `∏ i, x_i` in `boolExclusionPoly c`. -/
lemma coeff_boolExclusionPoly_top {n : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (c : Fin n → F) :
    (boolExclusionPoly c).coeff (monomialOfTuple fun _ ↦ 1) =
      (-1 : F) ^ (onesCount c + 1 + n) := by
  have hsum : (∑ j : Fin n, Finsupp.single j 1) = monomialOfTuple (fun _ ↦ 1) := by
    ext i
    simp [monomialOfTuple_def, Finset.sum_apply', Finsupp.single_apply]
  have hprod := (prod_finset_bool_factor_props c (Finset.univ : Finset (Fin n))).2
  rw [hsum, Finset.card_univ, Fintype.card_fin] at hprod
  rw [boolExclusionPoly_def, MvPolynomial.coeff_C_mul, hprod, ← pow_add]

/-- Every monomial in the support of `boolExclusionPoly c` has exponent `≤ 1` in each variable. -/
lemma le_one_of_mem_boolExclusionPoly_support {n : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (c : Fin n → F) {m : Fin n →₀ ℕ} (hm : m ∈ (boolExclusionPoly c).support) (i : Fin n) :
    m i ≤ 1 := by
  rw [MvPolynomial.mem_support_iff, boolExclusionPoly_def, MvPolynomial.coeff_C_mul] at hm
  exact (prod_finset_bool_factor_props c Finset.univ).1 m (right_ne_zero_of_mul hm)
    |>.2 i (Finset.mem_univ i)

/-! ### Theorem 6 and its two corollaries -/

private lemma diff_card_bool_indicator {p : ℕ} [Fact p.Prime] {n : ℕ}
    (G : MvPolynomial (Fin n) (ZMod p))
    (hG_top : ∀ m ∈ G.support, (∀ i, 1 ≤ m i) → m = monomialOfTuple fun _ ↦ 1)
    (hG_val : ∀ x ∈ boolCube n (ZMod p),
      MvPolynomial.eval x G = 0 ∨ MvPolynomial.eval x G = 1) :
    ((boolEvenSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card : ZMod p) -
      (boolOddSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card =
      (-1 : ZMod p) ^ n * G.coeff (monomialOfTuple fun _ ↦ 1) := by
  classical
  let S : Finset (Fin n → ZMod p) :=
    (boolCube n (ZMod p)).filter fun x ↦ MvPolynomial.eval x G = 1
  let H : MvPolynomial (Fin n) (ZMod p) := G + ∑ c ∈ S, boolExclusionPoly c
  let oneTup : Fin n → ℕ := fun _ ↦ 1
  have hH_zero : ∀ x ∈ boolCube n (ZMod p), MvPolynomial.eval x H = 0 := by
    intro x hx
    simp only [H, map_add, map_sum]
    by_cases hxS : x ∈ S
    · have hxG : MvPolynomial.eval x G = 1 := (Finset.mem_filter.mp hxS).2
      have hsum : ∑ c ∈ S, MvPolynomial.eval x (boolExclusionPoly c) = -1 := by
        rw [Finset.sum_eq_single x]
        · exact eval_boolExclusionPoly_self x hx
        · intro c hc hcx
          exact eval_boolExclusionPoly_of_ne c (Finset.mem_filter.mp hc).1 hx hcx.symm
        · intro hnx
          exact (hnx hxS).elim
      rw [hxG, hsum, add_neg_cancel]
    · have hxG : MvPolynomial.eval x G = 0 := by
        rcases hG_val x hx with h0 | h1
        · exact h0
        · exact (hxS (Finset.mem_filter.mpr ⟨hx, h1⟩)).elim
      have hsum : ∑ c ∈ S, MvPolynomial.eval x (boolExclusionPoly c) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hxc : x ≠ c := fun h ↦ hxS (h ▸ hc)
        exact eval_boolExclusionPoly_of_ne c (Finset.mem_filter.mp hc).1 hx hxc
      rw [hxG, hsum, add_zero]
  have hH_coeff : H.coeff (monomialOfTuple oneTup) = 0 := by
    by_contra hne
    have hmax : IsMaximalInSupp H oneTup := by
      rw [isMaximalInSupp_iff]
      refine ⟨hne, fun b hb hleb ↦ ?_⟩
      dsimp only [H] at hb
      rw [coeff_add_apply, MvPolynomial.coeff_sum] at hb
      by_cases hGb : G.coeff (monomialOfTuple b) ≠ 0
      · have hmem : monomialOfTuple b ∈ G.support := MvPolynomial.mem_support_iff.mpr hGb
        have h1 : ∀ i, 1 ≤ (monomialOfTuple b) i := fun i ↦ by
          simpa [monomialOfTuple_apply, oneTup] using hleb i
        have heq := hG_top (monomialOfTuple b) hmem h1
        ext i
        have hi := congrArg (fun g : Fin n →₀ ℕ ↦ g i) heq
        simpa [monomialOfTuple_apply, oneTup] using hi
      · push Not at hGb
        rw [hGb, zero_add] at hb
        obtain ⟨c, _, hc_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
        have hmem : monomialOfTuple b ∈ (boolExclusionPoly c).support :=
          MvPolynomial.mem_support_iff.mpr hc_ne
        ext i
        have hle := le_one_of_mem_boolExclusionPoly_support c hmem i
        simp only [monomialOfTuple_apply] at hle
        have hge : 1 ≤ b i := hleb i
        change b i = 1
        omega
    obtain ⟨x, hxA, hxH⟩ := generalized_combinatorial_nullstellensatz H oneTup hmax
      (fun _ ↦ ({0, 1} : Finset (ZMod p))) (fun i ↦ by
        simp [oneTup, Finset.card_pair (zero_ne_one : (0 : ZMod p) ≠ 1)])
    have hx_cube : x ∈ boolCube n (ZMod p) := by
      rw [mem_boolCube_iff]
      intro i
      simpa using hxA i
    exact hxH (hH_zero x hx_cube)
  have hsum_top : ∑ c ∈ S, (boolExclusionPoly c).coeff (monomialOfTuple oneTup) =
      -((-1 : ZMod p) ^ n *
        (((boolEvenSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card : ZMod p) -
          (boolOddSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card)) := by
    have hcoeff_each : ∀ c ∈ S,
        (boolExclusionPoly c).coeff (monomialOfTuple oneTup) =
          (-1 : ZMod p) ^ (onesCount c + 1 + n) :=
      fun c _ ↦ coeff_boolExclusionPoly_top c
    rw [Finset.sum_congr rfl hcoeff_each,
      ← Finset.sum_filter_add_sum_filter_not S (fun c ↦ Even (onesCount c))]
    have hfilt_ev : S.filter (fun c ↦ Even (onesCount c)) =
        boolEvenSubsets (fun x ↦ MvPolynomial.eval x G = 1) := by
      ext c
      simp only [S, boolEvenSubsets_def, Finset.mem_filter]
      tauto
    have hfilt_odd : S.filter (fun c ↦ ¬ Even (onesCount c)) =
        boolOddSubsets (fun x ↦ MvPolynomial.eval x G = 1) := by
      ext c
      simp only [S, boolOddSubsets_def, Finset.mem_filter, Nat.not_even_iff_odd]
      tauto
    have hsum_ev : ∑ c ∈ S.filter (fun c ↦ Even (onesCount c)),
          (-1 : ZMod p) ^ (onesCount c + 1 + n) =
        ((boolEvenSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card : ZMod p) *
          (-((-1 : ZMod p) ^ n)) := by
      rw [hfilt_ev]
      have hterm : ∀ c ∈ boolEvenSubsets (fun x ↦ MvPolynomial.eval x G = 1),
          (-1 : ZMod p) ^ (onesCount c + 1 + n) = -((-1 : ZMod p) ^ n) := by
        intro c hc
        have hev : Even (onesCount c) := (mem_boolEvenSubsets_iff.mp hc).2.2
        rw [pow_add, pow_add, pow_one, hev.neg_one_pow]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hsum_odd : ∑ c ∈ S.filter (fun c ↦ ¬ Even (onesCount c)),
          (-1 : ZMod p) ^ (onesCount c + 1 + n) =
        ((boolOddSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card : ZMod p) *
          ((-1 : ZMod p) ^ n) := by
      rw [hfilt_odd]
      have hterm : ∀ c ∈ boolOddSubsets (fun x ↦ MvPolynomial.eval x G = 1),
          (-1 : ZMod p) ^ (onesCount c + 1 + n) = (-1 : ZMod p) ^ n := by
        intro c hc
        have hodd : Odd (onesCount c) := (mem_boolOddSubsets_iff.mp hc).2.2
        rw [pow_add, pow_add, pow_one, hodd.neg_one_pow]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ev, hsum_odd]
    ring
  dsimp only [H] at hH_coeff
  rw [coeff_add_apply, MvPolynomial.coeff_sum, hsum_top] at hH_coeff
  have hrel : (-1 : ZMod p) ^ n *
      (((boolEvenSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card : ZMod p) -
        (boolOddSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card) =
      G.coeff (monomialOfTuple oneTup) := by
    linear_combination -hH_coeff
  have hsq : (-1 : ZMod p) ^ n * (-1 : ZMod p) ^ n = 1 := by
    rw [← mul_pow]
    simp
  calc
    ((boolEvenSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card : ZMod p) -
        (boolOddSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card
      = ((-1 : ZMod p) ^ n * (-1 : ZMod p) ^ n) *
          (((boolEvenSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card : ZMod p) -
            (boolOddSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card) := by
          rw [hsq, one_mul]
    _ = (-1 : ZMod p) ^ n *
          ((-1 : ZMod p) ^ n *
            (((boolEvenSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card : ZMod p) -
              (boolOddSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card)) := by
          ring
    _ = (-1 : ZMod p) ^ n * G.coeff (monomialOfTuple oneTup) := by
          rw [hrel]

/-- Master parity lemma on `{0, 1}^n`: if `G : MvPolynomial (Fin n) (ZMod p)` takes values in
`{0, 1}` on `boolCube n (ZMod p)` and no monomial in `G.support` contains all variables, then
the numbers of even-weight and odd-weight Boolean points where `G` evaluates to `1` are equal
modulo `p`. -/
lemma card_boolEvenSubsets_eq_card_boolOddSubsets_of_indicator {p : ℕ} [Fact p.Prime] {n : ℕ}
    (G : MvPolynomial (Fin n) (ZMod p))
    (hval : ∀ x ∈ boolCube n (ZMod p),
      MvPolynomial.eval x G = 0 ∨ MvPolynomial.eval x G = 1)
    (hsupp : ∀ m ∈ G.support, ∃ i, m i = 0) :
    ((boolEvenSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card : ZMod p) =
      (boolOddSubsets (fun x ↦ MvPolynomial.eval x G = 1)).card := by
  have hG_top : ∀ m ∈ G.support, (∀ i, 1 ≤ m i) → m = monomialOfTuple fun _ ↦ 1 := by
    intro m hm hall
    obtain ⟨i, hi⟩ := hsupp m hm
    have h1 := hall i
    omega
  have hG_coeff : G.coeff (monomialOfTuple fun _ ↦ 1) = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := hsupp _ (MvPolynomial.mem_support_iff.mpr hne)
    simp [monomialOfTuple_apply] at hi
  have hdiff := diff_card_bool_indicator G hG_top hval
  rw [hG_coeff, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma eval_pow_prime_sub_one_cases {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (a = 0 ∧ a ^ (p - 1) = 0) ∨ (a ≠ 0 ∧ a ^ (p - 1) = 1) := by
  by_cases ha : a = 0
  · refine Or.inl ⟨ha, ?_⟩
    have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
    rw [ha, zero_pow hp.ne']
  · exact Or.inr ⟨ha, ZMod.pow_card_sub_one_eq_one ha⟩

private lemma eval_pow_prime_sub_one_or {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    a ^ (p - 1) = 0 ∨ a ^ (p - 1) = 1 := by
  rcases eval_pow_prime_sub_one_cases a with ⟨_, h0⟩ | ⟨_, h1⟩
  · exact Or.inl h0
  · exact Or.inr h1

private lemma eval_pow_prime_sub_one_eq_one_iff {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    a ^ (p - 1) = 1 ↔ a ≠ 0 := by
  rcases eval_pow_prime_sub_one_cases a with ⟨h0, hpow⟩ | ⟨h1, hpow⟩
  · rw [hpow, h0]
    simp
  · rw [hpow]
    simp [h1]

/-- **Theorem 6 (non-vanishing form)**: if `f : MvPolynomial (Fin n) (ZMod p)` has no monomial in
the support of `f ^ (p - 1)` divisible by `∏ i, x_i`, then the number of even-weight points in
`{0, 1}^n` where `f ≠ 0` equals the number of odd-weight points in `{0, 1}^n` where `f ≠ 0`
modulo `p`. -/
theorem theorem6_ne_zero {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ZMod p))
    (hsupp : ∀ m ∈ (f ^ (p - 1)).support, ∃ i, m i = 0) :
    ((boolEvenSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card : ZMod p) =
      (boolOddSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card := by
  let G : MvPolynomial (Fin n) (ZMod p) := f ^ (p - 1)
  have hval : ∀ x ∈ boolCube n (ZMod p),
      MvPolynomial.eval x G = 0 ∨ MvPolynomial.eval x G = 1 := by
    intro x _
    simp only [G, map_pow]
    exact eval_pow_prime_sub_one_or (MvPolynomial.eval x f)
  have hiff : ∀ x ∈ boolCube n (ZMod p),
      (MvPolynomial.eval x f ≠ 0 ↔ MvPolynomial.eval x G = 1) := by
    intro x _
    simp only [G, map_pow]
    exact (eval_pow_prime_sub_one_eq_one_iff (MvPolynomial.eval x f)).symm
  rw [boolEvenSubsets_congr hiff, boolOddSubsets_congr hiff]
  exact card_boolEvenSubsets_eq_card_boolOddSubsets_of_indicator G hval hsupp

/-- **Theorem 6 (vanishing form)**: for `0 < n`, if `f : MvPolynomial (Fin n) (ZMod p)` has no
monomial in the support of `f ^ (p - 1)` divisible by `∏ i, x_i`, then the number of even-weight
roots of `f` in `{0, 1}^n` equals the number of odd-weight roots of `f` in `{0, 1}^n` modulo `p`. -/
theorem theorem6_eq_zero {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n)
    (f : MvPolynomial (Fin n) (ZMod p))
    (hsupp : ∀ m ∈ (f ^ (p - 1)).support, ∃ i, m i = 0) :
    ((boolEvenSubsets (fun x ↦ MvPolynomial.eval x f = 0)).card : ZMod p) =
      (boolOddSubsets (fun x ↦ MvPolynomial.eval x f = 0)).card := by
  let G : MvPolynomial (Fin n) (ZMod p) := 1 - f ^ (p - 1)
  have hval : ∀ x ∈ boolCube n (ZMod p),
      MvPolynomial.eval x G = 0 ∨ MvPolynomial.eval x G = 1 := by
    intro x _
    simp only [G, map_sub, map_one, map_pow]
    rcases eval_pow_prime_sub_one_or (MvPolynomial.eval x f) with h0 | h1
    · exact Or.inr (by rw [h0, sub_zero])
    · exact Or.inl (by rw [h1, sub_self])
  have hG_supp : ∀ m ∈ G.support, ∃ i, m i = 0 := by
    intro m hm
    by_cases hm0 : m = 0
    · refine ⟨⟨0, hn⟩, ?_⟩
      simp [hm0]
    · rw [MvPolynomial.mem_support_iff] at hm
      have h1 : (1 : MvPolynomial (Fin n) (ZMod p)).coeff m = 0 := by
        rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hm0)]
      have hm' : (f ^ (p - 1)).coeff m ≠ 0 := by
        intro hzero
        apply hm
        simp [G, h1, hzero]
      exact hsupp m (MvPolynomial.mem_support_iff.mpr hm')
  have hiff : ∀ x ∈ boolCube n (ZMod p),
      (MvPolynomial.eval x f = 0 ↔ MvPolynomial.eval x G = 1) := by
    intro x _
    simp only [G, map_sub, map_one, map_pow]
    rcases eval_pow_prime_sub_one_cases (MvPolynomial.eval x f) with ⟨h0, hpow⟩ | ⟨h1, hpow⟩
    · rw [hpow, h0]
      simp
    · rw [hpow]
      simp [h1]
  rw [boolEvenSubsets_congr hiff, boolOddSubsets_congr hiff]
  exact card_boolEvenSubsets_eq_card_boolOddSubsets_of_indicator G hval hG_supp

/-- **First Corollary to Theorem 6**: if `∏ i, (1 - f i ^ (p - 1))` has no monomial in its
support divisible by `∏ j, x_j`, then the numbers of even-weight and odd-weight common roots of
`f` in `{0, 1}^n` are equal modulo `p`. -/
theorem theorem6_corollary_common_roots {p : ℕ} [Fact p.Prime] {k n : ℕ}
    (f : Fin k → MvPolynomial (Fin n) (ZMod p))
    (hsupp : ∀ m ∈ (∏ i, (1 - f i ^ (p - 1))).support, ∃ j, m j = 0) :
    ((boolEvenSubsets (fun x ↦ ∀ i, MvPolynomial.eval x (f i) = 0)).card : ZMod p) =
      (boolOddSubsets (fun x ↦ ∀ i, MvPolynomial.eval x (f i) = 0)).card := by
  classical
  let G : MvPolynomial (Fin n) (ZMod p) := commonRootIndicator f
  have hG_eq : G = ∏ i, (1 - f i ^ (p - 1)) := by
    dsimp only [G]
    rw [commonRootIndicator_def, ZMod.card]
  have hval : ∀ x ∈ boolCube n (ZMod p),
      MvPolynomial.eval x G = 0 ∨ MvPolynomial.eval x G = 1 := by
    intro x _
    rw [eval_commonRootIndicator]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hiff : ∀ x ∈ boolCube n (ZMod p),
      ((∀ i, MvPolynomial.eval x (f i) = 0) ↔ MvPolynomial.eval x G = 1) := by
    intro x _
    rw [eval_commonRootIndicator]
    split_ifs with hall
    · simp [hall]
    · simp [hall]
  rw [boolEvenSubsets_congr hiff, boolOddSubsets_congr hiff]
  exact card_boolEvenSubsets_eq_card_boolOddSubsets_of_indicator G hval (hG_eq ▸ hsupp)

private lemma card_subsets_parity_equiv {p : ℕ} [Fact p.Prime] {A : Type*} [Fintype A]
    [DecidableEq A] {k : ℕ} (f : Fin k → MvPolynomial A (ZMod p))
    (P_par : ℕ → Prop) [DecidablePred P_par] :
    (Finset.univ.filter fun S : Finset A ↦
      P_par S.card ∧ ∀ i, MvPolynomial.eval (indicatorVec (ZMod p) S) (f i) = 0).card =
    ((boolCube (Fintype.card A) (ZMod p)).filter fun x ↦
      (∀ i, MvPolynomial.eval x (MvPolynomial.rename (Fintype.equivFin A) (f i)) = 0) ∧
        P_par (onesCount x)).card := by
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let f' : Fin k → MvPolynomial (Fin (Fintype.card A)) (ZMod p) :=
    fun i ↦ MvPolynomial.rename e (f i)
  let φ : Finset A → (Fin (Fintype.card A) → ZMod p) :=
    fun S ↦ indicatorVec (ZMod p) (S.map e.toEmbedding)
  have hφ_comp : ∀ S : Finset A, φ S ∘ e = indicatorVec (ZMod p) S := by
    intro S
    ext a
    simp [φ, indicatorVec_apply]
  have hφ_eval : ∀ (S : Finset A) (i : Fin k),
      MvPolynomial.eval (φ S) (f' i) = MvPolynomial.eval (indicatorVec (ZMod p) S) (f i) := by
    intro S i
    rw [MvPolynomial.eval_rename, hφ_comp S]
  have hφ_ones : ∀ S : Finset A, onesCount (φ S) = S.card := by
    intro S
    rw [onesCount_indicatorVec _ one_ne_zero, Finset.card_map]
  refine Finset.card_bij (fun S _ ↦ φ S) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    refine ⟨indicatorVec_mem_boolCube _, ?_, ?_⟩
    · intro i
      rw [hφ_eval S i]
      exact hS.2 i
    · rw [hφ_ones S]
      exact hS.1
  · intro S₁ _ S₂ _ h12
    ext a
    have ha := congrFun h12 (e a)
    simp only [φ, indicatorVec_apply, Finset.mem_map, Equiv.coe_toEmbedding,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at ha
    split_ifs at ha with h1 h2 h2
    · exact iff_of_true h1 h2
    · exact (one_ne_zero ha).elim
    · exact (one_ne_zero ha.symm).elim
    · exact iff_of_false h1 h2
  · intro x hx
    simp only [Finset.mem_filter] at hx
    let T : Finset (Fin (Fintype.card A)) := Finset.univ.filter fun j ↦ x j = 1
    let S : Finset A := T.map e.symm.toEmbedding
    have hS_map : S.map e.toEmbedding = T := by
      ext j
      simp [S]
    have hφS : φ S = x := by
      ext j
      simp only [φ, hS_map, indicatorVec_apply, T, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hxj
      · exact hxj.symm
      · rcases mem_boolCube_iff.mp hx.1 j with hx0 | hx1
        · exact hx0.symm
        · exact (hxj hx1).elim
    refine ⟨S, ?_, hφS⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · have hcard : S.card = onesCount x := by
        rw [← hφ_ones S, hφS]
      rw [hcard]
      exact hx.2.2
    · intro i
      rw [← hφ_eval S i, hφS]
      exact hx.2.1 i

/-- **Second Corollary to Theorem 6**: for a finite set `A` and polynomials
`f_1, ..., f_k ∈ ZMod p[A]` with `(p - 1) * ∑ i, (f i).totalDegree < Fintype.card A`, the
number of even subsets `S ⊆ A` whose indicator vector is a common root of `f` equals the number
of odd such subsets modulo `p`. -/
theorem theorem6_corollary_subsets {p : ℕ} [Fact p.Prime] {A : Type*} [Fintype A]
    [DecidableEq A] {k : ℕ} (f : Fin k → MvPolynomial A (ZMod p))
    (hdeg : (p - 1) * ∑ i, (f i).totalDegree < Fintype.card A) :
    ((Finset.univ.filter fun S : Finset A ↦
        Even S.card ∧
          ∀ i, MvPolynomial.eval (indicatorVec (ZMod p) S) (f i) = 0).card : ZMod p) =
      ((Finset.univ.filter fun S : Finset A ↦
        Odd S.card ∧
          ∀ i, MvPolynomial.eval (indicatorVec (ZMod p) S) (f i) = 0).card : ZMod p) := by
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let f' : Fin k → MvPolynomial (Fin (Fintype.card A)) (ZMod p) :=
    fun i ↦ MvPolynomial.rename e (f i)
  have hsupp : ∀ m ∈ (∏ i, (1 - f' i ^ (p - 1))).support, ∃ j, m j = 0 := by
    intro m hm
    have hG_eq : (∏ i, (1 - f' i ^ (p - 1))) = commonRootIndicator f' := by
      rw [commonRootIndicator_def, ZMod.card]
    have hdeg_le : (∏ i, (1 - f' i ^ (p - 1))).totalDegree < Fintype.card A := by
      rw [hG_eq]
      calc
        (commonRootIndicator f').totalDegree
          ≤ (Fintype.card (ZMod p) - 1) * ∑ i, (f' i).totalDegree :=
            totalDegree_commonRootIndicator_le f'
        _ ≤ (p - 1) * ∑ i, (f i).totalDegree := by
            rw [ZMod.card]
            exact Nat.mul_le_mul_left (p - 1)
              (Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_rename_le e (f i))
        _ < Fintype.card A := hdeg
    have hm_deg : m.degree < Fintype.card A :=
      lt_of_le_of_lt (MvPolynomial.le_totalDegree hm) hdeg_le
    by_contra hall
    push Not at hall
    have hsum : Fintype.card A ≤ ∑ j : Fin (Fintype.card A), m j := by
      calc
        Fintype.card A = ∑ _j : Fin (Fintype.card A), 1 := by simp
        _ ≤ ∑ j : Fin (Fintype.card A), m j :=
          Finset.sum_le_sum fun j _ ↦ Nat.one_le_iff_ne_zero.mpr (hall j)
    have hdeg_eq : m.degree = ∑ j : Fin (Fintype.card A), m j := by
      rw [Finsupp.degree_eq_sum]
    omega
  rw [card_subsets_parity_equiv f Even, card_subsets_parity_equiv f Odd]
  exact theorem6_corollary_common_roots f' hsupp

/-! ### Theorem 7 erratum counterexample and repairs -/

/-- **Erratum counterexample to Theorem 7 (`p = 3`, `n = 1`)**: for `f = X 0` over `ZMod 3`,
`g = f ^ (3 - 1) = X 0 ^ 2` is reduced (`∀ u ∈ g.support, ∀ i, u i < 3`) and has coefficient
`d = 0` at `X 0`, yet `|S_e| = 0` and `|S_o| = 1`, so `|S_e| - |S_o| ≠ (-1) ^ 1 * d` in `ZMod 3`. -/
theorem erratum_theorem7_counterexample :
    let f : MvPolynomial (Fin 1) (ZMod 3) := MvPolynomial.X 0
    let g : MvPolynomial (Fin 1) (ZMod 3) := f ^ (3 - 1)
    let d : ZMod 3 := g.coeff (monomialOfTuple fun _ ↦ 1)
    (∀ u ∈ g.support, ∀ i, u i < 3) ∧
      d = 0 ∧
      (boolEvenSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card = 0 ∧
      (boolOddSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card = 1 ∧
      ((boolEvenSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card : ZMod 3) -
        (boolOddSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card ≠ (-1 : ZMod 3) ^ 1 * d := by
  dsimp only
  let f : MvPolynomial (Fin 1) (ZMod 3) := MvPolynomial.X 0
  let g : MvPolynomial (Fin 1) (ZMod 3) := f ^ (3 - 1)
  have hg_mon : g = MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
    change (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 3)) ^ 2 = _
    rw [MvPolynomial.X_pow_eq_monomial]
  have hd : g.coeff (monomialOfTuple fun _ ↦ 1) = 0 := by
    rw [hg_mon, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single (0 : Fin 1) 2 ≠ monomialOfTuple (fun _ ↦ 1) := by
      intro h
      have h0 := congrArg (fun u : Fin 1 →₀ ℕ ↦ u 0) h
      simp [monomialOfTuple_apply] at h0
    exact ite_eq_right hne
  have hev : boolEvenSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0) = ∅ := by
    ext x
    simp only [mem_boolEvenSubsets_iff, Finset.notMem_empty, iff_false, not_and]
    intro hx hfx
    rcases mem_boolCube_iff.mp hx 0 with h0 | h1
    · exfalso
      apply hfx
      simp [f, h0]
    · have hones : onesCount x = 1 := by
        have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ x i = 1) = Finset.univ := by
          ext i
          fin_cases i
          simp [h1]
        rw [onesCount_def, hfilt]
        simp
      rw [hones]
      decide
  have hodd : boolOddSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0) = {fun _ ↦ 1} := by
    ext x
    simp only [mem_boolOddSubsets_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hfx, _⟩
      ext i
      fin_cases i
      rcases mem_boolCube_iff.mp hx 0 with h0 | h1
      · exfalso
        apply hfx
        simp [f, h0]
      · exact h1
    · rintro rfl
      have hones : onesCount (fun _ : Fin 1 ↦ (1 : ZMod 3)) = 1 := by
        have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ (1 : ZMod 3) = 1) = Finset.univ := by
          ext i
          simp
        rw [onesCount_def, hfilt]
        simp
      refine ⟨mem_boolCube_iff.mpr fun _ ↦ Or.inr rfl, ?_, ?_⟩
      · simp [f]
      · rw [hones]
        decide
  refine ⟨?_, hd, ?_, ?_, ?_⟩
  · intro u hu i
    change u ∈ g.support at hu
    rw [hg_mon, MvPolynomial.support_monomial] at hu
    split_ifs at hu with h1
    · exact (Finset.notMem_empty u hu).elim
    · rw [Finset.mem_singleton] at hu
      subst hu
      fin_cases i
      simp
  · rw [hev, Finset.card_empty]
  · rw [hodd, Finset.card_singleton]
  · rw [hev, hodd, hd]
    decide

/-- **Theorem 7 over `ZMod 2`**: when `p = 2`, a reduced polynomial `g` (`u i < 2` for all
`u ∈ g.support` and `i`) agreeing with `f ^ (2 - 1)` satisfies
`|S_e| - |S_o| = (-1) ^ n * g.coeff (monomialOfTuple fun _ ↦ 1)` in `ZMod 2`. -/
theorem theorem7_zmod_two {n : ℕ}
    (f : MvPolynomial (Fin n) (ZMod 2)) (g : MvPolynomial (Fin n) (ZMod 2))
    (hg_red : ∀ u ∈ g.support, ∀ i, u i < 2)
    (hg_eval : ∀ x : Fin n → ZMod 2, MvPolynomial.eval x g = MvPolynomial.eval x (f ^ (2 - 1))) :
    ((boolEvenSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card : ZMod 2) -
      (boolOddSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card =
      (-1 : ZMod 2) ^ n * g.coeff (monomialOfTuple fun _ ↦ 1) := by
  have hg_top : ∀ m ∈ g.support, (∀ i, 1 ≤ m i) → m = monomialOfTuple fun _ ↦ 1 := by
    intro m hm hall
    ext i
    have hlt := hg_red m hm i
    have hge := hall i
    simp only [monomialOfTuple_apply]
    omega
  have hg_val : ∀ x ∈ boolCube n (ZMod 2),
      MvPolynomial.eval x g = 0 ∨ MvPolynomial.eval x g = 1 := by
    intro x _
    generalize MvPolynomial.eval x g = y
    fin_cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hiff : ∀ x ∈ boolCube n (ZMod 2),
      (MvPolynomial.eval x f ≠ 0 ↔ MvPolynomial.eval x g = 1) := by
    intro x _
    rw [hg_eval x]
    simp only [Nat.reduceSubDiff, pow_one]
    generalize MvPolynomial.eval x f = y
    fin_cases y
    · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (one_ne_zero h.symm).elim⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩
  rw [boolEvenSubsets_congr hiff, boolOddSubsets_congr hiff]
  exact diff_card_bool_indicator g hg_top hg_val

/-- Boolean-cube multilinear reduction `x_i ^ k ↦ x_i ^ min k 1` of a multivariate polynomial. -/
noncomputable def boolReduce {n : ℕ} {F : Type*} [CommSemiring F]
    (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ m ∈ f.support, MvPolynomial.monomial (monomialOfTuple fun i ↦ min (m i) 1) (f.coeff m)

/-- Definitional unfolding of `boolReduce`. -/
lemma boolReduce_def {n : ℕ} {F : Type*} [CommSemiring F] (f : MvPolynomial (Fin n) F) :
    boolReduce f =
      ∑ m ∈ f.support, MvPolynomial.monomial (monomialOfTuple fun i ↦ min (m i) 1) (f.coeff m) :=
  rfl

/-- `boolReduce f` has the same evaluation as `f` at every point of `boolCube n F`. -/
lemma eval_boolReduce_of_mem_boolCube {n : ℕ} {F : Type*} [CommSemiring F] [DecidableEq F]
    (f : MvPolynomial (Fin n) F) {x : Fin n → F} (hx : x ∈ boolCube n F) :
    MvPolynomial.eval x (boolReduce f) = MvPolynomial.eval x f := by
  rw [boolReduce_def, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [MvPolynomial.eval_monomial]
  congr 1
  simp only [Finsupp.prod_pow, monomialOfTuple_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases mem_boolCube_iff.mp hx i with hx0 | hx1
  · rw [hx0]
    by_cases hm0 : m i = 0
    · simp [hm0]
    · have hmin : min (m i) 1 = 1 := Nat.min_eq_right (Nat.one_le_iff_ne_zero.mpr hm0)
      rw [hmin, pow_one, zero_pow hm0]
  · rw [hx1, one_pow, one_pow]

/-- Every monomial in `(boolReduce f).support` has exponent `≤ 1` in each variable. -/
lemma le_one_of_mem_boolReduce_support {n : ℕ} {F : Type*} [CommSemiring F]
    (f : MvPolynomial (Fin n) F) {u : Fin n →₀ ℕ} (hu : u ∈ (boolReduce f).support)
    (i : Fin n) :
    u i ≤ 1 := by
  classical
  rw [MvPolynomial.mem_support_iff, boolReduce_def, MvPolynomial.coeff_sum] at hu
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [MvPolynomial.coeff_monomial] at hm
  split_ifs at hm with heq
  · rw [← heq, monomialOfTuple_apply]
    exact Nat.min_le_right (m i) 1
  · exact (hm rfl).elim

private lemma coeff_boolReduce_top {n : ℕ} {F : Type*} [CommSemiring F]
    (f : MvPolynomial (Fin n) F) :
    (boolReduce f).coeff (monomialOfTuple fun _ ↦ 1) =
      ∑ u ∈ f.support with (∀ i, 1 ≤ u i), f.coeff u := by
  classical
  rw [boolReduce_def, MvPolynomial.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  have hiff : (monomialOfTuple fun i ↦ min (u i) 1) = (monomialOfTuple fun _ ↦ 1) ↔
      ∀ i, 1 ≤ u i := by
    constructor
    · intro heq i
      have hi := congrArg (fun g : Fin n →₀ ℕ ↦ g i) heq
      simp only [monomialOfTuple_apply] at hi
      omega
    · intro hall
      ext i
      simp only [monomialOfTuple_apply]
      exact Nat.min_eq_right (hall i)
  by_cases h : ∀ i, 1 ≤ u i
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- **Theorem 7 (repaired via full-support coefficient sum)**: for any prime `p` and any
polynomial `g` agreeing with `f ^ (p - 1)` on `boolCube n (ZMod p)`,
`|S_e| - |S_o| = (-1) ^ n * ∑ u ∈ g.support with (∀ i, 1 ≤ u i), g.coeff u` in `ZMod p`. -/
theorem theorem7_repaired_sum {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ZMod p)) (g : MvPolynomial (Fin n) (ZMod p))
    (hg_eval : ∀ x ∈ boolCube n (ZMod p),
      MvPolynomial.eval x g = MvPolynomial.eval x (f ^ (p - 1))) :
    ((boolEvenSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card : ZMod p) -
      (boolOddSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card =
      (-1 : ZMod p) ^ n * ∑ u ∈ g.support with (∀ i, 1 ≤ u i), g.coeff u := by
  let G : MvPolynomial (Fin n) (ZMod p) := boolReduce g
  have hG_top : ∀ m ∈ G.support, (∀ i, 1 ≤ m i) → m = monomialOfTuple fun _ ↦ 1 := by
    intro m hm hall
    ext i
    have hle := le_one_of_mem_boolReduce_support g hm i
    have hge := hall i
    simp only [monomialOfTuple_apply]
    omega
  have hG_val : ∀ x ∈ boolCube n (ZMod p),
      MvPolynomial.eval x G = 0 ∨ MvPolynomial.eval x G = 1 := by
    intro x hx
    simp only [G, eval_boolReduce_of_mem_boolCube g hx, hg_eval x hx, map_pow]
    exact eval_pow_prime_sub_one_or (MvPolynomial.eval x f)
  have hiff : ∀ x ∈ boolCube n (ZMod p),
      (MvPolynomial.eval x f ≠ 0 ↔ MvPolynomial.eval x G = 1) := by
    intro x hx
    simp only [G, eval_boolReduce_of_mem_boolCube g hx, hg_eval x hx, map_pow]
    exact (eval_pow_prime_sub_one_eq_one_iff (MvPolynomial.eval x f)).symm
  rw [boolEvenSubsets_congr hiff, boolOddSubsets_congr hiff, ← coeff_boolReduce_top g]
  exact diff_card_bool_indicator G hG_top hG_val

/-- **Theorem 7 (repaired via `boolReduce`)**: for any prime `p` and
`f : MvPolynomial (Fin n) (ZMod p)`,
`|S_e| - |S_o| = (-1) ^ n * (boolReduce (f ^ (p - 1))).coeff (monomialOfTuple fun _ ↦ 1)`
in `ZMod p`. -/
theorem theorem7_repaired_boolReduce {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ZMod p)) :
    ((boolEvenSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card : ZMod p) -
      (boolOddSubsets (fun x ↦ MvPolynomial.eval x f ≠ 0)).card =
      (-1 : ZMod p) ^ n * (boolReduce (f ^ (p - 1))).coeff (monomialOfTuple fun _ ↦ 1) := by
  rw [theorem7_repaired_sum f (f ^ (p - 1)) (fun _ _ ↦ rfl), coeff_boolReduce_top]

/-! ### Theorem 8: Reduced polynomials and nonzero values -/

/-- A polynomial `f : MvPolynomial (Fin n) (ZMod p)` is reduced modulo `p` if every exponent in
its support is strictly less than `p`. -/
def IsReducedModPrime {n : ℕ} (p : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ m ∈ f.support, ∀ i, m i < p

/-- Definitional unfolding of `IsReducedModPrime`. -/
lemma isReducedModPrime_def {n : ℕ} (p : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) :
    IsReducedModPrime p f ↔ ∀ m ∈ f.support, ∀ i, m i < p :=
  Iff.rfl

/-- Characterization of `IsReducedModPrime`. -/
@[simp]
lemma isReducedModPrime_iff {n : ℕ} (p : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) :
    IsReducedModPrime p f ↔ ∀ m ∈ f.support, ∀ i, m i < p :=
  Iff.rfl

private lemma eq_of_le_of_degree_le {n : ℕ} {b top : Fin n → ℕ}
    (hleb : top ≤ b) (hdeg : (monomialOfTuple b).degree ≤ ∑ i, top i) :
    b = top := by
  rw [degree_monomialOfTuple] at hdeg
  have hsum_eq : ∑ i : Fin n, b i = ∑ i : Fin n, top i :=
    le_antisymm hdeg (Finset.sum_le_sum fun i _ ↦ hleb i)
  have hbi := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hleb i)).mp hsum_eq.symm
  ext i
  exact (hbi i (Finset.mem_univ i)).symm

private lemma exists_eval_ne_zero_of_isReducedModPrime {p : ℕ} [Fact p.Prime] {n : ℕ}
    {f : MvPolynomial (Fin n) (ZMod p)} (hf_red : IsReducedModPrime p f) (hf_ne : f ≠ 0) :
    ∃ c : Fin n → ZMod p, MvPolynomial.eval c f ≠ 0 := by
  obtain ⟨m₀, hm₀, hmax_deg⟩ :=
    Finset.exists_max_image f.support (fun m : Fin n →₀ ℕ ↦ m.degree)
      (MvPolynomial.support_nonempty.mpr hf_ne)
  let a : Fin n → ℕ := fun i ↦ m₀ i
  have ha_mon : monomialOfTuple a = m₀ := by
    ext i
    simp [a, monomialOfTuple_apply]
  have ha_max : IsMaximalInSupp f a := by
    rw [isMaximalInSupp_iff, ha_mon]
    refine ⟨MvPolynomial.mem_support_iff.mp hm₀, fun b hb hle ↦ ?_⟩
    have hmem_b : monomialOfTuple b ∈ f.support := MvPolynomial.mem_support_iff.mpr hb
    have hdeg_le : (monomialOfTuple b).degree ≤ m₀.degree := hmax_deg (monomialOfTuple b) hmem_b
    have hle_mon : m₀ ≤ monomialOfTuple b := fun i ↦ by
      simpa [a, monomialOfTuple_apply] using hle i
    have hsplit : m₀ + (monomialOfTuple b - m₀) = monomialOfTuple b := add_tsub_cancel_of_le hle_mon
    have hdeg_sum : m₀.degree + (monomialOfTuple b - m₀).degree = (monomialOfTuple b).degree := by
      rw [← map_add, hsplit]
    have hsub_zero : monomialOfTuple b - m₀ = 0 :=
      (Finsupp.degree_eq_zero_iff _).mp (by omega)
    have heq : monomialOfTuple b = m₀ := by
      rw [← hsplit, hsub_zero, add_zero]
    ext i
    have hi := congrArg (fun g : Fin n →₀ ℕ ↦ g i) heq
    simpa [a, monomialOfTuple_apply] using hi
  obtain ⟨c, _, hc⟩ := generalized_combinatorial_nullstellensatz f a ha_max
    (fun _ ↦ Finset.univ) (fun i ↦ by
      rw [Finset.card_univ, ZMod.card]
      exact hf_red m₀ hm₀ i)
  exact ⟨c, hc⟩

private lemma exists_eval_ne_zero_of_isMaximalInSupp_top {p : ℕ} [Fact p.Prime] {n : ℕ}
    (H : MvPolynomial (Fin n) (ZMod p)) (hmax : IsMaximalInSupp H (fun _ ↦ p - 1)) :
    ∃ x : Fin n → ZMod p, MvPolynomial.eval x H ≠ 0 := by
  obtain ⟨x, _, hx⟩ := generalized_combinatorial_nullstellensatz H (fun _ ↦ p - 1) hmax
    (fun _ ↦ Finset.univ) (fun _ ↦ by
      rw [Finset.card_univ, ZMod.card]
      have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      omega)
  exact ⟨x, hx⟩

/-- **Theorem 8 (multiple nonzero values)**: if `f : MvPolynomial (Fin n) (ZMod p)` is nonzero,
reduced (`m i < p` for all `m ∈ f.support` and `i`), and has no monomial in its support
dominating `∏ i, x_i ^ (p - 1)`, then `f` takes nonzero values at two distinct points of
`Fin n → ZMod p`. -/
theorem theorem8_multiple_nonzero {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ZMod p)) (hf_red : IsReducedModPrime p f) (hf_ne : f ≠ 0)
    (hno_top : ¬ ∃ m ∈ f.support, (monomialOfTuple fun _ ↦ p - 1) ≤ m) :
    ∃ c₁ c₂ : Fin n → ZMod p, c₁ ≠ c₂ ∧
      MvPolynomial.eval c₁ f ≠ 0 ∧ MvPolynomial.eval c₂ f ≠ 0 := by
  obtain ⟨c₁, hc₁⟩ := exists_eval_ne_zero_of_isReducedModPrime hf_red hf_ne
  let d : ZMod p := MvPolynomial.eval c₁ f
  let top : Fin n → ℕ := fun _ ↦ p - 1
  let H : MvPolynomial (Fin n) (ZMod p) := f + pointExclusionPoly c₁ d
  have hf_top : f.coeff (monomialOfTuple top) = 0 := by
    by_contra hne
    exact hno_top ⟨monomialOfTuple top, MvPolynomial.mem_support_iff.mpr hne, le_rfl⟩
  have hmax : IsMaximalInSupp H top := by
    rw [isMaximalInSupp_iff]
    refine ⟨?_, fun b hb hleb ↦ ?_⟩
    · dsimp only [H]
      rw [coeff_add_apply, hf_top, zero_add]
      have htop_eq : (monomialOfTuple top : Fin n →₀ ℕ) =
          monomialOfTuple (fun _ ↦ Fintype.card (ZMod p) - 1) := by
        simp [top, ZMod.card]
      rw [htop_eq, coeff_pointExclusionPoly_top]
      exact mul_ne_zero (neg_ne_zero.mpr hc₁) (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    · dsimp only [H] at hb
      rw [coeff_add_apply] at hb
      by_cases hfb : f.coeff (monomialOfTuple b) ≠ 0
      · exfalso
        refine hno_top ⟨monomialOfTuple b, MvPolynomial.mem_support_iff.mpr hfb, fun i ↦ ?_⟩
        simpa [top, monomialOfTuple_apply] using hleb i
      · push Not at hfb
        rw [hfb, zero_add] at hb
        have hmem := MvPolynomial.mem_support_iff.mpr hb
        have hdeg_le : (monomialOfTuple b).degree ≤ ∑ i, top i := by
          calc
            (monomialOfTuple b).degree
              ≤ (pointExclusionPoly c₁ d).totalDegree := MvPolynomial.le_totalDegree hmem
            _ ≤ n * (Fintype.card (ZMod p) - 1) := totalDegree_pointExclusionPoly_le c₁ d
            _ = ∑ i, top i := by simp [top, ZMod.card]
        exact eq_of_le_of_degree_le hleb hdeg_le
  obtain ⟨c₂, hc₂⟩ := exists_eval_ne_zero_of_isMaximalInSupp_top H hmax
  have hc12 : c₁ ≠ c₂ := by
    rintro rfl
    apply hc₂
    simp [H, d]
  have hc₂_f : MvPolynomial.eval c₂ f ≠ 0 := by
    intro hzero
    apply hc₂
    simp [H, hzero, eval_pointExclusionPoly_of_ne c₁ d hc12.symm]
  exact ⟨c₁, c₂, hc12, hc₁, hc₂_f⟩

/-- **Theorem 8 (unique nonzero value coefficient)**: if `f : MvPolynomial (Fin n) (ZMod p)` is
reduced, evaluates to `d ≠ 0` at `c`, and vanishes at every `c' ≠ c`, then the coefficient of
`∏ i, x_i ^ (p - 1)` in `f` equals `(-1) ^ n * d`. -/
theorem theorem8_unique_nonzero_coeff {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : MvPolynomial (Fin n) (ZMod p)) (hf_red : IsReducedModPrime p f)
    (c : Fin n → ZMod p) (d : ZMod p) (hd : d ≠ 0) (hc : MvPolynomial.eval c f = d)
    (huniq : ∀ c' : Fin n → ZMod p, c' ≠ c → MvPolynomial.eval c' f = 0) :
    f.coeff (monomialOfTuple fun _ ↦ p - 1) = (-1 : ZMod p) ^ n * d := by
  let f₁ : MvPolynomial (Fin n) (ZMod p) := MvPolynomial.C d⁻¹ * f
  have hf₁_red : IsReducedModPrime p f₁ := by
    intro m hm i
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    exact hf_red m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)) i
  have hf₁_c : MvPolynomial.eval c f₁ = 1 := by
    simp [f₁, hc, inv_mul_cancel₀ hd]
  have hf₁_uniq : ∀ c' : Fin n → ZMod p, c' ≠ c → MvPolynomial.eval c' f₁ = 0 := by
    intro c' hc'
    simp [f₁, huniq c' hc']
  let top : Fin n → ℕ := fun _ ↦ p - 1
  let H : MvPolynomial (Fin n) (ZMod p) := f₁ + pointExclusionPoly c 1
  have hH_zero : ∀ x : Fin n → ZMod p, MvPolynomial.eval x H = 0 := by
    intro x
    simp only [H, map_add]
    by_cases hxc : x = c
    · subst hxc
      rw [hf₁_c, eval_pointExclusionPoly_self, add_neg_cancel]
    · rw [hf₁_uniq x hxc, eval_pointExclusionPoly_of_ne c 1 hxc, add_zero]
  have hf₁_deg : f₁.totalDegree ≤ n * (p - 1) := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    calc
      ∑ i : Fin n, m i ≤ ∑ _i : Fin n, (p - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlt := hf₁_red m hm i
        omega
      _ = n * (p - 1) := by simp
  have hH_deg : H.totalDegree ≤ n * (p - 1) := by
    calc
      H.totalDegree ≤ max f₁.totalDegree (pointExclusionPoly c 1).totalDegree :=
        MvPolynomial.totalDegree_add f₁ (pointExclusionPoly c 1)
      _ ≤ n * (p - 1) := max_le hf₁_deg (by
        have hle := totalDegree_pointExclusionPoly_le c 1
        rwa [ZMod.card] at hle)
  have hH_coeff : H.coeff (monomialOfTuple top) = 0 := by
    by_contra hne
    have hmax : IsMaximalInSupp H top := by
      rw [isMaximalInSupp_iff]
      refine ⟨hne, fun b hb hleb ↦ ?_⟩
      have hmem := MvPolynomial.mem_support_iff.mpr hb
      have hdeg_le : (monomialOfTuple b).degree ≤ ∑ i, top i := by
        calc
          (monomialOfTuple b).degree ≤ H.totalDegree := MvPolynomial.le_totalDegree hmem
          _ ≤ n * (p - 1) := hH_deg
          _ = ∑ i, top i := by simp [top]
      exact eq_of_le_of_degree_le hleb hdeg_le
    obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_isMaximalInSupp_top H hmax
    exact hx (hH_zero x)
  have hpe_top : (pointExclusionPoly c 1).coeff (monomialOfTuple top) =
      -1 * (-1 : ZMod p) ^ n := by
    have htop_eq : (monomialOfTuple top : Fin n →₀ ℕ) =
        monomialOfTuple (fun _ ↦ Fintype.card (ZMod p) - 1) := by
      simp [top, ZMod.card]
    rw [htop_eq, coeff_pointExclusionPoly_top]
  dsimp only [H] at hH_coeff
  rw [coeff_add_apply, hpe_top] at hH_coeff
  have hf₁_coeff : f₁.coeff (monomialOfTuple top) = (-1 : ZMod p) ^ n := by
    linear_combination hH_coeff
  have hf_eq : f = MvPolynomial.C d * f₁ := by
    simp [f₁, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd]
  rw [hf_eq, MvPolynomial.coeff_C_mul, hf₁_coeff, mul_comm]

end Papers.arxiv_2408_03443
