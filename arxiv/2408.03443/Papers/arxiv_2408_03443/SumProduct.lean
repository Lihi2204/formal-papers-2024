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

public import PaperLib.Combinatorics.LasonNullstellensatz
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic

/-!
# Sum-Product Avoidance via Exclusion Polynomials

This module formalizes Section 1.2 ("A Different Approach", lines 226–243) of Daniel L. Freed's
preprint *Combinatorial Nullstellensatz Techniques* (`arXiv:2408.03443v1`) in Lean with standard
axioms.

Starting from `f(x, y) = x * y - (x + y)` over an arbitrary field `F`, Alon's Combinatorial
Nullstellensatz shows that any two subsets `A, B ⊆ F` of size at least `2` contain `a ∈ A` and
`b ∈ B` with `a + b ≠ a * b`. Specializing to `A = B = {a, b}` yields a three-case sum-product
disjunction for distinct field elements and the corollary that `a^2 = 2a` and `b^2 = 2b` with
`a ≠ b` implies `a + b ≠ a * b`.

Over a prime finite field `ZMod p`, adding the coordinate-axis exclusion polynomial
`g(x, y) = x(x^{p-1} - y^{p-1}) + y(y^{p-1} - x^{p-1})` and the additive-inverse exclusion
polynomial `h(x, y) = (1 - (x + y)^{p-1}) x^2` produces a degree-`(p + 1)` polynomial
`f + g + h` whose nonzero values on `(ZMod p)^2` are precisely the pairs `(a, b)` with `a ≠ 0`,
`b ≠ 0`, `a + b ≠ 0`, and `a + b ≠ a * b`. Extracting the monomial `x^{p-k+1} y^k` with nonzero
coefficient `-Nat.choose (p - 1) k` gives restricted sum-product avoidance for subsets of sizes
`p - k + 2` and `k + 1`.

## Main declarations

- `Papers.arxiv_2408_03443.sumProdDiffPoly`,
  `Papers.arxiv_2408_03443.sumProdDiffPoly_def`,
  `Papers.arxiv_2408_03443.eval_sumProdDiffPoly`:
  the bivariate polynomial `x * y - (x + y)` over a commutative ring and its evaluation formula.
- `Papers.arxiv_2408_03443.exists_add_ne_mul_of_card_ge_two`:
  sum-product avoidance for subsets `A, B ⊆ F` of cardinality at least `2` over any field `F`.
- `Papers.arxiv_2408_03443.exists_add_ne_mul_pair_or_sq`:
  for distinct `a, b : F`, at least one of `a + a ≠ a * a`, `a + b ≠ a * b`, or `b + b ≠ b * b`
  holds.
- `Papers.arxiv_2408_03443.add_ne_mul_of_sq_eq_two_mul`:
  if `a ≠ b`, `a ^ 2 = 2 * a`, and `b ^ 2 = 2 * b`, then `a + b ≠ a * b`.
- `Papers.arxiv_2408_03443.zeroAxisExclusionPoly`,
  `Papers.arxiv_2408_03443.zeroAxisExclusionPoly_def`,
  `Papers.arxiv_2408_03443.eval_zeroAxisExclusionPoly`:
  the axis-exclusion polynomial `x(x^{p-1} - y^{p-1}) + y(y^{p-1} - x^{p-1})` over `ZMod p`.
- `Papers.arxiv_2408_03443.addInvExclusionPoly`,
  `Papers.arxiv_2408_03443.addInvExclusionPoly_def`,
  `Papers.arxiv_2408_03443.eval_addInvExclusionPoly`:
  the additive-inverse exclusion polynomial `(1 - (x + y)^{p-1}) x^2` over `ZMod p`.
- `Papers.arxiv_2408_03443.restrictedSumProdPoly`,
  `Papers.arxiv_2408_03443.restrictedSumProdPoly_def`,
  `Papers.arxiv_2408_03443.eval_restrictedSumProdPoly`:
  the combined exclusion polynomial `f + g + h` over `ZMod p`.
- `Papers.arxiv_2408_03443.eval_restrictedSumProdPoly_ne_zero_iff`:
  exact equivalence between non-vanishing of `restrictedSumProdPoly p` at `![a, b]` and
  `a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 ∧ a + b ≠ a * b`.
- `Papers.arxiv_2408_03443.coeff_restrictedSumProdPoly_binomial`,
  `Papers.arxiv_2408_03443.totalDegree_restrictedSumProdPoly`,
  `Papers.arxiv_2408_03443.neg_choose_sub_one_ne_zero`:
  binomial coefficient formula, total degree `p + 1`, and non-vanishing modulo `p`.
- `Papers.arxiv_2408_03443.exists_add_ne_mul_restricted_zmod`,
  `Papers.arxiv_2408_03443.exists_add_ne_mul_restricted_zmod_of_card_eq`:
  restricted sum-product avoidance over `ZMod p` for subsets of sizes `≥ p - k + 2` and `≥ k + 1`
  (and the exact-cardinality specialization).
- `Papers.arxiv_2408_03443.restricted_sum_product_zmod_five_witness`:
  concrete non-vacuity witness on `ZMod 5` with `k = 2`, `A = Finset.univ`, and `B = {1, 2, 3}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.03443v1`), Section 1.2
("A Different Approach", lines 226–243):
- Lines 227–228 (`f(x, y) = xy - (x + y)` and two subsets of size `2`):
  `sumProdDiffPoly`, `sumProdDiffPoly_def`, `eval_sumProdDiffPoly`,
  `exists_add_ne_mul_of_card_ge_two`.
- Lines 229–231 (same-subset corollary and `a^2 = 2a, b^2 = 2b` identity):
  `exists_add_ne_mul_pair_or_sq`, `add_ne_mul_of_sq_eq_two_mul`.
- Lines 232–240 (exclusion polynomials `g(x, y)` and `h(x, y)` and vanishing analysis):
  `zeroAxisExclusionPoly`, `addInvExclusionPoly`, `restrictedSumProdPoly`, and
  `eval_restrictedSumProdPoly_ne_zero_iff`.
- Lines 240–242 (leading monomial `x^{p-k+1} y^k` with coefficient `-choose(p-1, k)` and CNSS):
  `coeff_restrictedSumProdPoly_binomial`, `totalDegree_restrictedSumProdPoly`,
  `neg_choose_sub_one_ne_zero`, `exists_add_ne_mul_restricted_zmod`,
  `exists_add_ne_mul_restricted_zmod_of_card_eq`, and `restricted_sum_product_zmod_five_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_03443

/-! ### Sum-product avoidance over an arbitrary field -/

/-- The bivariate polynomial `f(x, y) = x * y - (x + y)` over a commutative ring `F`, whose zeros
are pairs `(a, b)` satisfying `a + b = a * b`. -/
noncomputable def sumProdDiffPoly (F : Type*) [CommRing F] : MvPolynomial (Fin 2) F :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 0 + MvPolynomial.X 1)

/-- Definitional unfolding of `sumProdDiffPoly`. -/
lemma sumProdDiffPoly_def (F : Type*) [CommRing F] :
    sumProdDiffPoly F =
      MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 0 + MvPolynomial.X 1) :=
  rfl

/-- Evaluation of `sumProdDiffPoly F` at `v : Fin 2 → F`. -/
@[simp]
lemma eval_sumProdDiffPoly {F : Type*} [CommRing F] (v : Fin 2 → F) :
    MvPolynomial.eval v (sumProdDiffPoly F) = v 0 * v 1 - (v 0 + v 1) := by
  simp [sumProdDiffPoly]

private lemma totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)

private lemma totalDegree_sub_le {σ R : Type*} [CommRing R] (f g : MvPolynomial σ R) :
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  rw [MvPolynomial.totalDegree_neg]

private lemma coeff_sumProdDiffPoly {F : Type*} [CommRing F] (u : Fin 2 →₀ ℕ) :
    (sumProdDiffPoly F).coeff u =
      (if Finsupp.single 0 1 + Finsupp.single 1 1 = u then 1 else 0) -
        ((if Finsupp.single 0 1 = u then 1 else 0) +
          (if Finsupp.single 1 1 = u then 1 else 0)) := by
  have hxy : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) F) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [MvPolynomial.X]
  have hx : (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
    rw [MvPolynomial.X]
  have hy : (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) =
      MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X]
  rw [sumProdDiffPoly_def, hxy, hx, hy]
  simp

private lemma totalDegree_sumProdDiffPoly_le (F : Type*) [CommRing F] :
    (sumProdDiffPoly F).totalDegree ≤ 2 := by
  rw [sumProdDiffPoly_def]
  refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h0 := totalDegree_X_le_one (R := F) (0 : Fin 2)
    have h1 := totalDegree_X_le_one (R := F) (1 : Fin 2)
    omega
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_X_le_one (0 : Fin 2)) (by omega)
    · exact le_trans (totalDegree_X_le_one (1 : Fin 2)) (by omega)

/-- **Sum-Product Avoidance over an Arbitrary Field** (`main.tex` Section 1.2):
given any two finite subsets `A, B ⊆ F` of size at least `2`, there exist `a ∈ A` and `b ∈ B`
such that `a + b ≠ a * b`. -/
theorem exists_add_ne_mul_of_card_ge_two {F : Type*} [Field F] {A B : Finset F}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    ∃ a ∈ A, ∃ b ∈ B, a + b ≠ a * b := by
  let t : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hne0 : Finsupp.single (0 : Fin 2) 1 ≠ t := by
    intro h
    have h1 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) h
    simp [t] at h1
  have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ t := by
    intro h
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) h
    simp [t] at h0
  have ht_coeff : (sumProdDiffPoly F).coeff t ≠ 0 := by
    rw [coeff_sumProdDiffPoly, ite_eq_left rfl, ite_eq_right hne0, ite_eq_right hne1]
    simp
  have ht_deg : t.degree = 2 := by
    simp [t]
  have hdeg : (sumProdDiffPoly F).totalDegree = t.degree := by
    apply le_antisymm
    · rw [ht_deg]
      exact totalDegree_sumProdDiffPoly_le F
    · exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ht_coeff)
  have htS : ∀ i : Fin 2, t i < (![A, B] i).card := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [show t 0 = 1 by simp [t]]
      exact Nat.lt_of_succ_le hA
    · rw [show t 1 = 1 by simp [t]]
      exact Nat.lt_of_succ_le hB
  obtain ⟨x, hx, hfx⟩ :=
    MvPolynomial.exists_eval_ne_zero_of_totalDegree_eq ht_coeff hdeg ![A, B] htS
  refine ⟨x 0, ?_, x 1, ?_, ?_⟩
  · simpa using hx 0
  · simpa using hx 1
  · rw [eval_sumProdDiffPoly, sub_ne_zero] at hfx
    exact hfx.symm

/-- Taking `A = B = {a, b}` in `exists_add_ne_mul_of_card_ge_two` shows that for any distinct
`a, b : F`, at least one of `(a, a)`, `(a, b)`, or `(b, b)` has sum unequal to product. -/
theorem exists_add_ne_mul_pair_or_sq {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    a + a ≠ a * a ∨ a + b ≠ a * b ∨ b + b ≠ b * b := by
  classical
  have hcard : 2 ≤ ({a, b} : Finset F).card := by
    rw [Finset.card_pair hab]
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_add_ne_mul_of_card_ge_two hcard hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl hxy
  · exact Or.inr (Or.inl hxy)
  · refine Or.inr (Or.inl ?_)
    simpa [add_comm, mul_comm] using hxy
  · exact Or.inr (Or.inr hxy)

/-- If `a, b : F` are distinct and satisfy `a ^ 2 = 2 * a` and `b ^ 2 = 2 * b`, then
`a + b ≠ a * b`. -/
theorem add_ne_mul_of_sq_eq_two_mul {F : Type*} [Field F] {a b : F} (hab : a ≠ b)
    (ha : a ^ 2 = 2 * a) (hb : b ^ 2 = 2 * b) :
    a + b ≠ a * b := by
  rcases exists_add_ne_mul_pair_or_sq hab with h | h | h
  · exfalso
    apply h
    rw [← two_mul, ← sq, ha]
  · exact h
  · exfalso
    apply h
    rw [← two_mul, ← sq, hb]

/-! ### Restricted sum-product avoidance over `ZMod p` -/

/-- The coordinate-axis exclusion polynomial
`g(x, y) = x(x^{p-1} - y^{p-1}) + y(y^{p-1} - x^{p-1})` over `ZMod p`. -/
noncomputable def zeroAxisExclusionPoly (p : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.X 0 * (MvPolynomial.X 0 ^ (p - 1) - MvPolynomial.X 1 ^ (p - 1)) +
    MvPolynomial.X 1 * (MvPolynomial.X 1 ^ (p - 1) - MvPolynomial.X 0 ^ (p - 1))

/-- Definitional unfolding of `zeroAxisExclusionPoly`. -/
lemma zeroAxisExclusionPoly_def (p : ℕ) :
    zeroAxisExclusionPoly p =
      MvPolynomial.X 0 * (MvPolynomial.X 0 ^ (p - 1) - MvPolynomial.X 1 ^ (p - 1)) +
        MvPolynomial.X 1 * (MvPolynomial.X 1 ^ (p - 1) - MvPolynomial.X 0 ^ (p - 1)) :=
  rfl

/-- Evaluation of `zeroAxisExclusionPoly p` at `v : Fin 2 → ZMod p`. -/
@[simp]
lemma eval_zeroAxisExclusionPoly (p : ℕ) (v : Fin 2 → ZMod p) :
    MvPolynomial.eval v (zeroAxisExclusionPoly p) =
      v 0 * (v 0 ^ (p - 1) - v 1 ^ (p - 1)) +
        v 1 * (v 1 ^ (p - 1) - v 0 ^ (p - 1)) := by
  simp [zeroAxisExclusionPoly]

/-- The additive-inverse exclusion polynomial `h(x, y) = (1 - (x + y)^{p-1}) x^2` over `ZMod p`. -/
noncomputable def addInvExclusionPoly (p : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  (1 - (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (p - 1)) * MvPolynomial.X 0 ^ 2

/-- Definitional unfolding of `addInvExclusionPoly`. -/
lemma addInvExclusionPoly_def (p : ℕ) :
    addInvExclusionPoly p =
      (1 - (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (p - 1)) * MvPolynomial.X 0 ^ 2 :=
  rfl

/-- Evaluation of `addInvExclusionPoly p` at `v : Fin 2 → ZMod p`. -/
@[simp]
lemma eval_addInvExclusionPoly (p : ℕ) (v : Fin 2 → ZMod p) :
    MvPolynomial.eval v (addInvExclusionPoly p) =
      (1 - (v 0 + v 1) ^ (p - 1)) * v 0 ^ 2 := by
  simp [addInvExclusionPoly]

/-- The combined exclusion polynomial `f + g + h` over `ZMod p`, vanishing on coordinate axes,
additive-inverse pairs, and solutions to `a + b = a * b`. -/
noncomputable def restrictedSumProdPoly (p : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  sumProdDiffPoly (ZMod p) + zeroAxisExclusionPoly p + addInvExclusionPoly p

/-- Definitional unfolding of `restrictedSumProdPoly`. -/
lemma restrictedSumProdPoly_def (p : ℕ) :
    restrictedSumProdPoly p =
      sumProdDiffPoly (ZMod p) + zeroAxisExclusionPoly p + addInvExclusionPoly p :=
  rfl

/-- Evaluation of `restrictedSumProdPoly p` at `v : Fin 2 → ZMod p`. -/
@[simp]
lemma eval_restrictedSumProdPoly (p : ℕ) (v : Fin 2 → ZMod p) :
    MvPolynomial.eval v (restrictedSumProdPoly p) =
      (v 0 * v 1 - (v 0 + v 1)) +
        (v 0 * (v 0 ^ (p - 1) - v 1 ^ (p - 1)) + v 1 * (v 1 ^ (p - 1) - v 0 ^ (p - 1))) +
        (1 - (v 0 + v 1) ^ (p - 1)) * v 0 ^ 2 := by
  simp [restrictedSumProdPoly]

private lemma eval_zeroAxisExclusionPoly_of_ne_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    MvPolynomial.eval ![a, b] (zeroAxisExclusionPoly p) = 0 := by
  simp [ZMod.pow_card_sub_one_eq_one ha, ZMod.pow_card_sub_one_eq_one hb]

private lemma eval_zeroAxisExclusionPoly_right_zero {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    MvPolynomial.eval ![a, 0] (zeroAxisExclusionPoly p) = a := by
  have hp : p.Prime := Fact.out
  by_cases ha : a = 0
  · simp [ha]
  · have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
    simp [ZMod.pow_card_sub_one_eq_one ha, zero_pow hp1]

private lemma eval_zeroAxisExclusionPoly_left_zero {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    MvPolynomial.eval ![0, b] (zeroAxisExclusionPoly p) = b := by
  have hp : p.Prime := Fact.out
  by_cases hb : b = 0
  · simp [hb]
  · have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
    simp [ZMod.pow_card_sub_one_eq_one hb, zero_pow hp1]

private lemma eval_addInvExclusionPoly_of_add_ne_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hab : a + b ≠ 0) :
    MvPolynomial.eval ![a, b] (addInvExclusionPoly p) = 0 := by
  simp [ZMod.pow_card_sub_one_eq_one hab]

private lemma eval_addInvExclusionPoly_of_add_eq_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hab : a + b = 0) :
    MvPolynomial.eval ![a, b] (addInvExclusionPoly p) = a ^ 2 := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  simp [hab, zero_pow hp1]

/-- Exact vanishing characterization of `restrictedSumProdPoly p` over `ZMod p`:
`MvPolynomial.eval ![a, b] (restrictedSumProdPoly p) ≠ 0` if and only if `a ≠ 0`, `b ≠ 0`,
`a + b ≠ 0`, and `a + b ≠ a * b`. -/
lemma eval_restrictedSumProdPoly_ne_zero_iff {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    MvPolynomial.eval ![a, b] (restrictedSumProdPoly p) ≠ 0 ↔
      a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 ∧ a + b ≠ a * b := by
  have heval : MvPolynomial.eval ![a, b] (restrictedSumProdPoly p) =
      MvPolynomial.eval ![a, b] (sumProdDiffPoly (ZMod p)) +
        MvPolynomial.eval ![a, b] (zeroAxisExclusionPoly p) +
        MvPolynomial.eval ![a, b] (addInvExclusionPoly p) := by
    rw [restrictedSumProdPoly_def, map_add, map_add]
  by_cases ha : a = 0
  · subst ha
    have hf : MvPolynomial.eval ![0, b] (sumProdDiffPoly (ZMod p)) = -b := by simp
    have hg : MvPolynomial.eval ![0, b] (zeroAxisExclusionPoly p) = b :=
      eval_zeroAxisExclusionPoly_left_zero b
    have hh : MvPolynomial.eval ![0, b] (addInvExclusionPoly p) = 0 := by
      by_cases hb : b = 0
      · subst hb
        have h00 : (0 : ZMod p) + 0 = 0 := add_zero 0
        simp [eval_addInvExclusionPoly_of_add_eq_zero (p := p) h00]
      · have h0b : (0 : ZMod p) + b ≠ 0 := by simpa using hb
        exact eval_addInvExclusionPoly_of_add_ne_zero h0b
    rw [heval, hf, hg, hh]
    simp
  · by_cases hb : b = 0
    · subst hb
      have hf : MvPolynomial.eval ![a, 0] (sumProdDiffPoly (ZMod p)) = -a := by simp
      have hg : MvPolynomial.eval ![a, 0] (zeroAxisExclusionPoly p) = a :=
        eval_zeroAxisExclusionPoly_right_zero a
      have ha0 : a + (0 : ZMod p) ≠ 0 := by simpa using ha
      have hh : MvPolynomial.eval ![a, 0] (addInvExclusionPoly p) = 0 :=
        eval_addInvExclusionPoly_of_add_ne_zero ha0
      rw [heval, hf, hg, hh]
      simp
    · by_cases hab : a + b = 0
      · have hb_eq : b = -a := eq_neg_of_add_eq_zero_right hab
        have hf : MvPolynomial.eval ![a, b] (sumProdDiffPoly (ZMod p)) = -a ^ 2 := by
          simp only [eval_sumProdDiffPoly, Matrix.cons_val_zero, Matrix.cons_val_one, hb_eq]
          ring
        have hg : MvPolynomial.eval ![a, b] (zeroAxisExclusionPoly p) = 0 :=
          eval_zeroAxisExclusionPoly_of_ne_zero ha hb
        have hh : MvPolynomial.eval ![a, b] (addInvExclusionPoly p) = a ^ 2 :=
          eval_addInvExclusionPoly_of_add_eq_zero hab
        rw [heval, hf, hg, hh]
        simp [hab]
      · have hf : MvPolynomial.eval ![a, b] (sumProdDiffPoly (ZMod p)) = a * b - (a + b) := by
          simp
        have hg : MvPolynomial.eval ![a, b] (zeroAxisExclusionPoly p) = 0 :=
          eval_zeroAxisExclusionPoly_of_ne_zero ha hb
        have hh : MvPolynomial.eval ![a, b] (addInvExclusionPoly p) = 0 :=
          eval_addInvExclusionPoly_of_add_ne_zero hab
        rw [heval, hf, hg, hh, add_zero, add_zero, sub_ne_zero]
        refine ⟨fun h ↦ ⟨ha, hb, hab, h.symm⟩, fun h ↦ h.2.2.2.symm⟩

private lemma totalDegree_zeroAxisExclusionPoly_le (p : ℕ) [Fact p.Prime] :
    (zeroAxisExclusionPoly p).totalDegree ≤ p := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.pos
  have hp0 : (MvPolynomial.X (0 : Fin 2) ^ (p - 1) :
      MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ p - 1 := by
    rw [MvPolynomial.totalDegree_X_pow]
  have hp1_deg : (MvPolynomial.X (1 : Fin 2) ^ (p - 1) :
      MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ p - 1 := by
    rw [MvPolynomial.totalDegree_X_pow]
  rw [zeroAxisExclusionPoly_def]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_X]
    have hsub : (MvPolynomial.X (0 : Fin 2) ^ (p - 1) -
        MvPolynomial.X (1 : Fin 2) ^ (p - 1) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤
        p - 1 :=
      le_trans (totalDegree_sub_le _ _) (max_le hp0 hp1_deg)
    omega
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_X]
    have hsub : (MvPolynomial.X (1 : Fin 2) ^ (p - 1) -
        MvPolynomial.X (0 : Fin 2) ^ (p - 1) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤
        p - 1 :=
      le_trans (totalDegree_sub_le _ _) (max_le hp1_deg hp0)
    omega

private lemma totalDegree_low_le (p : ℕ) [Fact p.Prime] :
    (sumProdDiffPoly (ZMod p) + zeroAxisExclusionPoly p + MvPolynomial.X 0 ^ 2).totalDegree ≤
      p := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : (sumProdDiffPoly (ZMod p)).totalDegree ≤ 2 := totalDegree_sumProdDiffPoly_le (ZMod p)
  have h2 : (zeroAxisExclusionPoly p).totalDegree ≤ p := totalDegree_zeroAxisExclusionPoly_le p
  have h3 : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 2 := by
    rw [MvPolynomial.totalDegree_X_pow]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by omega))
  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) h2)

private lemma restrictedSumProdPoly_eq_low_sub_high (p : ℕ) :
    restrictedSumProdPoly p =
      (sumProdDiffPoly (ZMod p) + zeroAxisExclusionPoly p + MvPolynomial.X 0 ^ 2) -
        MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (p - 1) := by
  rw [restrictedSumProdPoly_def, addInvExclusionPoly_def]
  ring

private lemma high_eq_sum_monomial (p : ℕ) [Fact p.Prime] :
    (MvPolynomial.X 0 ^ 2 *
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (p - 1)) =
      ∑ m ∈ Finset.range p,
        MvPolynomial.monomial (Finsupp.single 0 (m + 2) + Finsupp.single 1 (p - 1 - m))
          (Nat.choose (p - 1) m : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  rw [add_pow, hp1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcast : ((Nat.choose (p - 1) m : ℕ) : MvPolynomial (Fin 2) (ZMod p)) =
      MvPolynomial.C (Nat.choose (p - 1) m : ZMod p) := by
    rw [← map_natCast MvPolynomial.C]
  have hmul : (MvPolynomial.X 0 ^ 2 *
      (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ (p - 1 - m) *
        ((Nat.choose (p - 1) m : ℕ) : MvPolynomial (Fin 2) (ZMod p)))) =
      MvPolynomial.C (Nat.choose (p - 1) m : ZMod p) *
        (MvPolynomial.X 0 ^ (m + 2) * MvPolynomial.X 1 ^ (p - 1 - m)) := by
    rw [hcast, pow_add]
    ring
  rw [hmul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]

/-- Coefficient of the binomial monomial `x^{p - k + 1} y^k` in `restrictedSumProdPoly p` for
`k < p`. -/
lemma coeff_restrictedSumProdPoly_binomial {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    (restrictedSumProdPoly p).coeff (Finsupp.single 0 (p - k + 1) + Finsupp.single 1 k) =
      -(Nat.choose (p - 1) k : ZMod p) := by
  let t : Fin 2 →₀ ℕ := Finsupp.single 0 (p - k + 1) + Finsupp.single 1 k
  have ht_deg : t.degree = p + 1 := by
    simp only [t, map_add, Finsupp.degree_single]
    omega
  have hlow_zero :
      (sumProdDiffPoly (ZMod p) + zeroAxisExclusionPoly p + MvPolynomial.X 0 ^ 2).coeff t = 0 := by
    by_contra hne
    have hle : t.degree ≤
        (sumProdDiffPoly (ZMod p) + zeroAxisExclusionPoly p + MvPolynomial.X 0 ^ 2).totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    have hdeg := totalDegree_low_le p
    omega
  have hhigh_coeff :
      (MvPolynomial.X 0 ^ 2 *
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (p - 1)).coeff t =
        (Nat.choose (p - 1) k : ZMod p) := by
    rw [high_eq_sum_monomial p, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    have hiff : ∀ m ∈ Finset.range p,
        (Finsupp.single (0 : Fin 2) (m + 2) + Finsupp.single 1 (p - 1 - m) = t) ↔
          m = p - 1 - k := by
      intro m hm
      rw [Finset.mem_range] at hm
      constructor
      · intro heq
        have h1 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) heq
        simp only [t, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
        have h01 : (Finsupp.single (0 : Fin 2) (m + 2)) 1 = 0 :=
          Finsupp.single_eq_of_ne (by decide)
        have h01' : (Finsupp.single (0 : Fin 2) (p - k + 1)) 1 = 0 :=
          Finsupp.single_eq_of_ne (by decide)
        rw [h01, h01', zero_add, zero_add] at h1
        omega
      · intro rfl
        have h1 : p - 1 - k + 2 = p - k + 1 := by omega
        have h2 : p - 1 - (p - 1 - k) = k := by omega
        simp only [t, h1, h2]
    rw [Finset.sum_congr rfl fun m hm ↦ if_congr (hiff m hm) rfl rfl]
    rw [Finset.sum_ite_eq' (Finset.range p) (p - 1 - k)]
    rw [ite_eq_left (Finset.mem_range.mpr (by omega)), Nat.choose_symm (by omega)]
  rw [restrictedSumProdPoly_eq_low_sub_high p, MvPolynomial.coeff_sub, hlow_zero, hhigh_coeff,
    zero_sub]

/-- Total degree of `restrictedSumProdPoly p` is `p + 1` for every prime `p`. -/
lemma totalDegree_restrictedSumProdPoly {p : ℕ} [Fact p.Prime] :
    (restrictedSumProdPoly p).totalDegree = p + 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.pos
  apply le_antisymm
  · rw [restrictedSumProdPoly_eq_low_sub_high p]
    refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_low_le p) (by omega)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hsq : (MvPolynomial.X (0 : Fin 2) ^ 2 :
          MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 2 := by
        rw [MvPolynomial.totalDegree_X_pow]
      have hpow : ((MvPolynomial.X 0 + MvPolynomial.X 1 :
          MvPolynomial (Fin 2) (ZMod p)) ^ (p - 1)).totalDegree ≤ p - 1 := by
        refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
        have hadd : (MvPolynomial.X 0 + MvPolynomial.X 1 :
            MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · rw [MvPolynomial.totalDegree_X]
          · rw [MvPolynomial.totalDegree_X]
        exact le_trans (Nat.mul_le_mul_left (p - 1) hadd) (by omega)
      omega
  · let t0 : Fin 2 →₀ ℕ := Finsupp.single 0 (p - 0 + 1) + Finsupp.single 1 0
    have hc : (restrictedSumProdPoly p).coeff t0 ≠ 0 := by
      rw [coeff_restrictedSumProdPoly_binomial hp.pos]
      simp
    have hle : t0.degree ≤ (restrictedSumProdPoly p).totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
    have hdeg : t0.degree = p + 1 := by
      simp only [t0, map_add, Finsupp.degree_single]
      omega
    omega

/-- For prime `p` and `k < p`, the binomial coefficient `-(Nat.choose (p - 1) k : ZMod p)` is
nonzero in `ZMod p`. -/
lemma neg_choose_sub_one_ne_zero {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    -(Nat.choose (p - 1) k : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hmul : Nat.choose (p - 1) k * k.factorial * (p - 1 - k).factorial = (p - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hfac : p ∣ (p - 1).factorial := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle : p ≤ p - 1 := (Nat.Prime.dvd_factorial hp).mp hfac
  have hp0 : 0 < p := hp.pos
  omega

/-- **Restricted Sum-Product Avoidance over `ZMod p`** (`main.tex` Section 1.2):
for prime `p`, `1 ≤ k < p`, and subsets `A, B ⊆ ZMod p` with `p - k + 2 ≤ A.card` and
`k + 1 ≤ B.card`, there exist `a ∈ A` and `b ∈ B` such that `a ≠ 0`, `b ≠ 0`, `a + b ≠ 0`, and
`a + b ≠ a * b`. -/
theorem exists_add_ne_mul_restricted_zmod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k)
    (hkp : k < p) {A B : Finset (ZMod p)} (hA : p - k + 2 ≤ A.card) (hB : k + 1 ≤ B.card) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 ∧ a + b ≠ a * b := by
  let t : Fin 2 →₀ ℕ := Finsupp.single 0 (p - k + 1) + Finsupp.single 1 k
  have ht_coeff : (restrictedSumProdPoly p).coeff t ≠ 0 := by
    rw [coeff_restrictedSumProdPoly_binomial hkp]
    exact neg_choose_sub_one_ne_zero hkp
  have hdeg : (restrictedSumProdPoly p).totalDegree = t.degree := by
    rw [totalDegree_restrictedSumProdPoly]
    simp only [t, map_add, Finsupp.degree_single]
    omega
  have ht0 : t 0 = p - (k - 1) := by
    simp only [t, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    have h10 : (Finsupp.single (1 : Fin 2) k) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
    rw [h10, add_zero]
    omega
  have htS : ∀ i : Fin 2, t i < (![A, B] i).card := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · change t 0 < A.card
      omega
    · rw [show t 1 = k by simp [t]]
      exact Nat.lt_of_succ_le hB
  obtain ⟨x, hx, hfx⟩ :=
    MvPolynomial.exists_eval_ne_zero_of_totalDegree_eq ht_coeff hdeg ![A, B] htS
  have hx_eq : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hx_eq, eval_restrictedSumProdPoly_ne_zero_iff] at hfx
  refine ⟨x 0, ?_, x 1, ?_, hfx⟩
  · simpa using hx 0
  · simpa using hx 1

/-- Exact-cardinality specialization of `exists_add_ne_mul_restricted_zmod` (`main.tex`
Section 1.2): for prime `p`, `1 ≤ k < p`, and subsets `A, B ⊆ ZMod p` with `A.card = p - k + 2`
and `B.card = k + 1`, there exist `a ∈ A` and `b ∈ B` with `a ≠ 0`, `b ≠ 0`, `a + b ≠ 0`, and
`a + b ≠ a * b`. -/
theorem exists_add_ne_mul_restricted_zmod_of_card_eq {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < p) {A B : Finset (ZMod p)}
    (hA : A.card = p - k + 2) (hB : B.card = k + 1) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 ∧ a + b ≠ a * b :=
  exists_add_ne_mul_restricted_zmod hk1 hkp hA.ge hB.ge

/-- Concrete non-vacuity witness on `ZMod 5` with `k = 2`: `A = Finset.univ`
(`card = 5 = 5 - 2 + 2`) and `B = {1, 2, 3}` (`card = 3 = 2 + 1`) are genuinely inhabited in
`ZMod 5` and yield a restricted sum-product avoidance pair. -/
theorem restricted_sum_product_zmod_five_witness :
    (Finset.univ : Finset (ZMod 5)).card = 5 - 2 + 2 ∧
      ({1, 2, 3} : Finset (ZMod 5)).card = 2 + 1 ∧
      ∃ a ∈ (Finset.univ : Finset (ZMod 5)), ∃ b ∈ ({1, 2, 3} : Finset (ZMod 5)),
        a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 ∧ a + b ≠ a * b := by
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hA : (Finset.univ : Finset (ZMod 5)).card = 5 - 2 + 2 := by decide
  have h12 : (1 : ZMod 5) ≠ 2 := fun h ↦ nomatch h
  have h13 : (1 : ZMod 5) ≠ 3 := fun h ↦ nomatch h
  have h23 : (2 : ZMod 5) ≠ 3 := fun h ↦ nomatch h
  have hB : ({1, 2, 3} : Finset (ZMod 5)).card = 2 + 1 := by
    simp [h12, h13, h23]
  exact ⟨hA, hB, exists_add_ne_mul_restricted_zmod_of_card_eq (p := 5) (k := 2)
    (by omega) (by omega) hA hB⟩

end Papers.arxiv_2408_03443
