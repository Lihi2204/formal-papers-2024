module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel L. Freed, "Combinatorial
   Nullstellensatz Techniques", arXiv:2408.03443 (v2), https://arxiv.org/abs/2408.03443v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03443.Exclusion

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic

/-!
# Degree-Threshold Chevalley–Warning and Fermat–Lagrange Reduction

This module formalizes the remaining results of Section 1.1 of Daniel L. Freed's preprint
*Combinatorial Nullstellensatz Techniques* (`arXiv:2408.03443v2`), proved in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2408_03443.commonRootFinset`,
  `Papers.arxiv_2408_03443.commonRootFinset_def`,
  `Papers.arxiv_2408_03443.mem_commonRootFinset_iff`: finite set of common roots of a
  polynomial family over a finite commutative semiring.
- `Papers.arxiv_2408_03443.sum_eval_eq_neg_one_pow_mul_coeff`: finite-field evaluation sum
  identity for polynomials of total degree at most `n * (|F| - 1)`.
- `Papers.arxiv_2408_03443.erratum_theorem4_counterexample`,
  `Papers.arxiv_2408_03443.erratum_theorem4_counterexample_main_branch`: counterexamples over
  `ZMod 3` to both branches of the boundary-degree statement in Section 1.1.
- `Papers.arxiv_2408_03443.theorem4_zmod_two`: verification that the boundary-degree statement
  holds verbatim over `ZMod 2`.
- `Papers.arxiv_2408_03443.theorem4_repaired_indicator`,
  `Papers.arxiv_2408_03443.theorem4_repaired`: sharp repaired boundary-degree root-count
  formulas over an arbitrary finite field.
- `Papers.arxiv_2408_03443.reduceExp`, `Papers.arxiv_2408_03443.reduceExp_def`,
  `Papers.arxiv_2408_03443.reduceExp_zero`, `Papers.arxiv_2408_03443.reduceExp_of_ne_zero`,
  `Papers.arxiv_2408_03443.reduceExp_lt`, `Papers.arxiv_2408_03443.reduceExp_eq_self_of_lt`:
  positive-preserving exponent reduction modulo `q - 1`.
- `Papers.arxiv_2408_03443.fermatReduce`, `Papers.arxiv_2408_03443.fermatReduce_def`,
  `Papers.arxiv_2408_03443.eval_fermatReduce`,
  `Papers.arxiv_2408_03443.lt_card_of_mem_fermatReduce_support`,
  `Papers.arxiv_2408_03443.degreeOf_fermatReduce_lt`,
  `Papers.arxiv_2408_03443.eq_fermatReduce_of_eval_eq`: Fermat–Lagrange polynomial reduction
  and uniqueness among reduced polynomials with the same evaluation map.
- `Papers.arxiv_2408_03443.theorem5_of_reduced`, `Papers.arxiv_2408_03443.theorem5`,
  `Papers.arxiv_2408_03443.theorem5_zmod_three_witness`: root-count congruence modulo `p` via
  the reduced common-root indicator polynomial, together with a concrete `ZMod 3` witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.03443v2`), Section 1.1:
- Boundary-degree theorem (Theorem 4, lines 147–165): `erratum_theorem4_counterexample`,
  `erratum_theorem4_counterexample_main_branch`, `theorem4_zmod_two`,
  `theorem4_repaired_indicator`, `theorem4_repaired`.
- Higher-degree reduction theorem (Theorem 5, lines 167–170): `reduceExp`, `fermatReduce`,
  `theorem5_of_reduced`, `theorem5`.

## Formalization Notes

- **Section 1.1, Theorem 4 (lines 147–165, `arXiv:2408.03443v2`)**: The statement asserts that
  for nonzero polynomials `P₁, ..., P_m` over a finite field `F` of order `q = p^k` with
  `∑ i, deg(P_i) ≤ n`, the common-root count modulo `p` is `(-1)^(n+m)` when every `P_i` is
  non-constant and `∏ i, P_i` has a nonzero `∏ j, x_j` term, and `0 (mod p)` otherwise.
  When `q > 2`, the top-degree part of `∏ i, (1 - P_i^(q - 1))` is instead
  `(-1)^m (∏ i, P_i)^(q - 1)`, so the relevant coefficient is that of `∏ j, x_j^(q - 1)` in
  `(∏ i, P_i)^(q - 1)`, and the coefficient value itself scales `(-1)^(n+m)` in `F`. Over
  `ZMod 3` (`n = m = 2`), `P = (x₀ - x₁, x₀ + x₁)` has `P₀ P₁ = x₀² - x₁²` (zero `x₀ x₁`
  coefficient) but `1 ≢ 0 (mod 3)` common root (`erratum_theorem4_counterexample`), while
  `P = (x₀ + x₁, x₀ + x₁)` has `P₀ P₁ = x₀² + 2 x₀ x₁ + x₁²` (nonzero `x₀ x₁` coefficient)
  but `3 ≡ 0 ≢ 1 (mod 3)` common roots (`erratum_theorem4_counterexample_main_branch`). Over
  `ZMod 2`, `q - 1 = 1` and `-1 = 1`, so the original statement holds (`theorem4_zmod_two`);
  over general finite fields, `theorem4_repaired` gives the sharp formula.
-/

@[expose] public section

namespace Papers.arxiv_2408_03443

/-! ### Common-root finset and finite-field evaluation sum -/

/-- The finite set of common roots `x : Fin n → F` of a polynomial family
`P : Fin m → MvPolynomial (Fin n) F`. -/
noncomputable def commonRootFinset {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) F) : Finset (Fin n → F) :=
  Finset.univ.filter fun x ↦ ∀ i, MvPolynomial.eval x (P i) = 0

/-- Definitional unfolding of `commonRootFinset`. -/
lemma commonRootFinset_def {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) F) :
    commonRootFinset P = Finset.univ.filter fun x ↦ ∀ i, MvPolynomial.eval x (P i) = 0 :=
  rfl

/-- Membership in `commonRootFinset P` characterizes common zeros of `P`. -/
@[simp]
lemma mem_commonRootFinset_iff {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {m n : ℕ} {P : Fin m → MvPolynomial (Fin n) F} {x : Fin n → F} :
    x ∈ commonRootFinset P ↔ ∀ i, MvPolynomial.eval x (P i) = 0 := by
  simp [commonRootFinset_def]

/-- Over a finite field `F`, the cardinality of `commonRootFinset P` cast to `F` equals the sum
of `MvPolynomial.eval x (commonRootIndicator P)` over all `x : Fin n → F`. -/
lemma card_commonRootFinset_cast {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) F) :
    ((commonRootFinset P).card : F) =
      ∑ x : Fin n → F, MvPolynomial.eval x (commonRootIndicator P) := by
  rw [commonRootFinset_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eval_commonRootIndicator]
  split_ifs <;> simp

/-- **Finite-Field Evaluation Sum Identity**: for any multivariate polynomial
`H : MvPolynomial (Fin n) F` over a finite field `F` with `H.totalDegree ≤ n * (|F| - 1)`, the
sum of `MvPolynomial.eval x H` over `x : Fin n → F` equals `(-1) ^ n` times the coefficient of
`∏ j, x_j ^ (|F| - 1)` in `H`. -/
theorem sum_eval_eq_neg_one_pow_mul_coeff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (H : MvPolynomial (Fin n) F) (hdeg : H.totalDegree ≤ n * (Fintype.card F - 1)) :
    ∑ x : Fin n → F, MvPolynomial.eval x H =
      (-1 : F) ^ n * H.coeff (monomialOfTuple fun _ ↦ Fintype.card F - 1) := by
  classical
  let qSub : ℕ := Fintype.card F - 1
  have hqSub : 0 < qSub := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hsum_top : ∑ a : F, a ^ qSub = (-1 : F) := by
    have h1 : ∑ _a : F, (1 : F) = 0 := by simp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))] at h1 ⊢
    rw [zero_pow hqSub.ne', zero_add]
    have herase : ∑ a ∈ Finset.univ.erase (0 : F), a ^ qSub =
        ∑ _a ∈ Finset.univ.erase (0 : F), (1 : F) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      exact FiniteField.pow_card_sub_one_eq_one a (Finset.ne_of_mem_erase ha)
    rw [herase]
    calc
      ∑ _a ∈ Finset.univ.erase (0 : F), (1 : F)
        = ((1 : F) + ∑ _a ∈ Finset.univ.erase (0 : F), (1 : F)) - 1 := by ring
      _ = 0 - 1 := by rw [h1]
      _ = -1 := zero_sub 1
  have heval_sum : ∑ x : Fin n → F, MvPolynomial.eval x H =
      ∑ d ∈ H.support, H.coeff d * ∏ i : Fin n, ∑ a : F, a ^ d i := by
    simp_rw [MvPolynomial.eval_eq']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.mul_sum, Fintype.prod_sum]
  let top : Fin n →₀ ℕ := monomialOfTuple fun _ ↦ qSub
  rw [heval_sum, Finset.sum_eq_single (M := F) top]
  · have htop_prod : ∏ i : Fin n, ∑ a : F, a ^ top i = (-1 : F) ^ n := by
      have hcoord : ∀ i : Fin n, ∑ a : F, a ^ top i = (-1 : F) := fun i ↦ by
        simp [top, hsum_top]
      simp [hcoord]
    rw [htop_prod, mul_comm]
  · intro d hd hne
    have hex : ∃ i : Fin n, d i < qSub := by
      by_contra! hge
      have hne_coord : ∃ i₀ : Fin n, d i₀ ≠ qSub := by
        by_contra! hall
        apply hne
        ext i
        simpa [top] using hall i
      obtain ⟨i₀, hi₀⟩ := hne_coord
      have hlt : qSub < d i₀ := lt_of_le_of_ne (hge i₀) hi₀.symm
      have hsum_lt : ∑ _i : Fin n, qSub < ∑ i : Fin n, d i :=
        Finset.sum_lt_sum (fun i _ ↦ hge i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
      have hd_le : d.sum (fun _ e ↦ e) ≤ H.totalDegree := MvPolynomial.le_totalDegree hd
      have hd_sum : d.sum (fun _ e ↦ e) = ∑ i : Fin n, d i :=
        Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)
      rw [hd_sum] at hd_le
      have hconst : ∑ _i : Fin n, qSub = n * (Fintype.card F - 1) := by
        simp only [qSub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    obtain ⟨i, hi⟩ := hex
    have hzero : ∑ a : F, a ^ d i = 0 := FiniteField.sum_pow_lt_card_sub_one F (d i) hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
  · intro hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

/-! ### Boundary-degree errata and repaired formulas -/

private lemma totalDegree_linear_finTwo {F : Type*} [CommRing F] [Nontrivial F]
    (a b : F) (ha : a ≠ 0) :
    (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) F).totalDegree = 1 := by
  let f : MvPolynomial (Fin 2) F :=
    MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1
  apply le_antisymm
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
  · have hne10 : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      intro h
      have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) h
      simp at h0
    have hcoeff : f.coeff (Finsupp.single 0 1) = a := by
      rw [show f = MvPolynomial.monomial (Finsupp.single 0 1) a +
          MvPolynomial.monomial (Finsupp.single 1 1) b by
        simp only [f, MvPolynomial.C_mul_X_eq_monomial]]
      rw [← MvPolynomial.coeffAddMonoidHom_apply, map_add, MvPolynomial.coeffAddMonoidHom_apply,
        MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, ite_eq_left rfl, ite_eq_right hne10, add_zero]
    have hmem : Finsupp.single 0 1 ∈ f.support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff.symm ▸ ha)
    have hle := MvPolynomial.le_totalDegree hmem
    simpa using hle

private lemma coeff_X_pow_two_top_finTwo {F : Type*} [CommRing F] (j : Fin 2) :
    (MvPolynomial.X j ^ 2 : MvPolynomial (Fin 2) F).coeff (monomialOfTuple fun _ ↦ 1) = 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  refine ite_eq_right fun h ↦ ?_
  have hj := congrArg (fun g : Fin 2 →₀ ℕ ↦ g j) h
  simp at hj

private lemma zmod3_fin2_sub_add_roots :
    ∀ x : Fin 2 → ZMod 3, (x 0 - x 1 = 0 ∧ x 0 + x 1 = 0) ↔ x = 0 := by
  decide

private lemma zmod3_fin2_add_roots :
    ∀ x : Fin 2 → ZMod 3,
      (x 0 + x 1 = 0 ∧ x 0 + x 1 = 0) ↔ x = ![0, 0] ∨ x = ![1, 2] ∨ x = ![2, 1] := by
  decide

private lemma zmod3_fin2_triple_card :
    ({![(0 : ZMod 3), 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ZMod 3)).card = 3 := by
  decide

/-- **Counterexample to the "otherwise" branch of the boundary-degree statement**: over `ZMod 3`,
`P = (x₀ - x₁, x₀ + x₁)` consists of two non-constant polynomials of degree `1` whose product
`x₀² - x₁²` has zero `x₀ x₁` coefficient, yet `P` has `1` common root `(0, 0)`, not `0 (mod 3)`. -/
theorem erratum_theorem4_counterexample :
    let P : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) :=
      ![MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]
    (∀ i, P i ≠ 0) ∧ (∀ i, 0 < (P i).totalDegree) ∧ (∑ i, (P i).totalDegree ≤ 2) ∧
      (∏ i, P i).coeff (monomialOfTuple fun _ ↦ 1) = 0 ∧
      (commonRootFinset P).card = 1 ∧ ¬ (3 ∣ (commonRootFinset P).card) := by
  intro P
  have h0_eq :
      P 0 = MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C (-1) * MvPolynomial.X 1 := by
    simp [P, sub_eq_add_neg]
  have h1_eq :
      P 1 = MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C 1 * MvPolynomial.X 1 := by
    simp [P]
  have hdeg0 : (P 0).totalDegree = 1 := by
    rw [h0_eq]
    exact totalDegree_linear_finTwo (1 : ZMod 3) (-1) one_ne_zero
  have hdeg1 : (P 1).totalDegree = 1 := by
    rw [h1_eq]
    exact totalDegree_linear_finTwo (1 : ZMod 3) 1 one_ne_zero
  have hdeg_all : ∀ i : Fin 2, (P i).totalDegree = 1 := fun i ↦ by
    fin_cases i
    · exact hdeg0
    · exact hdeg1
  have hne : ∀ i, P i ≠ 0 := fun i hi ↦ by
    have hd := hdeg_all i
    rw [hi, MvPolynomial.totalDegree_zero] at hd
    exact Nat.zero_ne_one hd
  have hpos : ∀ i, 0 < (P i).totalDegree := fun i ↦ by
    rw [hdeg_all i]
    exact Nat.zero_lt_one
  have hsum : ∑ i, (P i).totalDegree ≤ 2 := by
    simp [hdeg_all]
  have hcoeff : (∏ i, P i).coeff (monomialOfTuple fun _ ↦ 1) = 0 := by
    rw [Fin.prod_univ_two]
    have hprod : P 0 * P 1 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := by
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hprod, ← MvPolynomial.coeffAddMonoidHom_apply, map_sub,
      MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply,
      coeff_X_pow_two_top_finTwo 0, coeff_X_pow_two_top_finTwo 1, sub_zero]
  have hroots : commonRootFinset P = {(0 : Fin 2 → ZMod 3)} := by
    ext x
    simp only [mem_commonRootFinset_iff, Fin.forall_fin_two, P, Matrix.cons_val_zero,
      Matrix.cons_val_one, MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_X,
      Finset.mem_singleton]
    exact zmod3_fin2_sub_add_roots x
  have hcard : (commonRootFinset P).card = 1 := by
    rw [hroots, Finset.card_singleton]
  refine ⟨hne, hpos, hsum, hcoeff, hcard, ?_⟩
  rw [hcard]
  decide

/-- **Counterexample to the main branch of the boundary-degree statement**: over `ZMod 3`,
`P = (x₀ + x₁, x₀ + x₁)` consists of two non-constant polynomials of degree `1` whose product
`x₀² + 2 x₀ x₁ + x₁²` has nonzero `x₀ x₁` coefficient `2`, yet `P` has `3` common roots, which
is `0 ≢ 1 (mod 3)`. -/
theorem erratum_theorem4_counterexample_main_branch :
    let P : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) :=
      ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]
    (∀ i, P i ≠ 0) ∧ (∀ i, 0 < (P i).totalDegree) ∧ (∑ i, (P i).totalDegree ≤ 2) ∧
      (∏ i, P i).coeff (monomialOfTuple fun _ ↦ 1) ≠ 0 ∧
      (commonRootFinset P).card = 3 ∧ ((commonRootFinset P).card : ZMod 3) ≠ 1 := by
  intro P
  have hi_eq : ∀ i : Fin 2,
      P i = MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C 1 * MvPolynomial.X 1 := fun i ↦ by
    fin_cases i <;> simp [P]
  have hdeg_all : ∀ i : Fin 2, (P i).totalDegree = 1 := fun i ↦ by
    rw [hi_eq i]
    exact totalDegree_linear_finTwo (1 : ZMod 3) 1 one_ne_zero
  have hne : ∀ i, P i ≠ 0 := fun i hi ↦ by
    have hd := hdeg_all i
    rw [hi, MvPolynomial.totalDegree_zero] at hd
    exact Nat.zero_ne_one hd
  have hpos : ∀ i, 0 < (P i).totalDegree := fun i ↦ by
    rw [hdeg_all i]
    exact Nat.zero_lt_one
  have hsum : ∑ i, (P i).totalDegree ≤ 2 := by
    simp [hdeg_all]
  have hcoeff : (∏ i, P i).coeff (monomialOfTuple fun _ ↦ 1) ≠ 0 := by
    rw [Fin.prod_univ_two]
    have hprod : P 0 * P 1 =
        MvPolynomial.X 0 ^ 2 + MvPolynomial.C 2 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.X 1 ^ 2 := by
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat]
      ring
    have hxy : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3)).coeff
        (monomialOfTuple fun _ ↦ 1) = 1 := by
      have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 3)) =
          MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
        simpa using (MvPolynomial.C_mul_X_eq_monomial (s := (0 : Fin 2)) (a := (1 : ZMod 3)))
      have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3)) =
          MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
        simpa using (MvPolynomial.C_mul_X_eq_monomial (s := (1 : Fin 2)) (a := (1 : ZMod 3)))
      have hsingle : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 =
          monomialOfTuple fun _ ↦ 1 := by
        ext i
        fin_cases i <;> simp
      rw [hx0, hx1, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
        ite_eq_left hsingle]
    rw [hprod, ← MvPolynomial.coeffAddMonoidHom_apply, map_add, map_add,
      MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.coeffAddMonoidHom_apply, coeff_X_pow_two_top_finTwo 0,
      MvPolynomial.coeff_C_mul, hxy, coeff_X_pow_two_top_finTwo 1]
    decide
  have hroots : commonRootFinset P =
      ({![(0 : ZMod 3), 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ZMod 3)) := by
    ext x
    simp only [mem_commonRootFinset_iff, Fin.forall_fin_two, P, Matrix.cons_val_zero,
      Matrix.cons_val_one, MvPolynomial.eval_add, MvPolynomial.eval_X, Finset.mem_insert,
      Finset.mem_singleton]
    exact zmod3_fin2_add_roots x
  have hcard : (commonRootFinset P).card = 3 := by
    rw [hroots]
    exact zmod3_fin2_triple_card
  refine ⟨hne, hpos, hsum, hcoeff, hcard, ?_⟩
  rw [hcard]
  decide

/-- **Repaired boundary-degree identity via the indicator polynomial**: for any finite field `F`
and family `P : Fin m → MvPolynomial (Fin n) F` with `∑ i, (P i).totalDegree ≤ n`, the
common-root count in `F` equals `(-1) ^ n` times the coefficient of `∏ j, x_j ^ (|F| - 1)` in
`commonRootIndicator P`. -/
theorem theorem4_repaired_indicator {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) F) (hdeg : ∑ i, (P i).totalDegree ≤ n) :
    ((commonRootFinset P).card : F) =
      (-1 : F) ^ n *
        (commonRootIndicator P).coeff (monomialOfTuple fun _ ↦ Fintype.card F - 1) := by
  have hind_deg : (commonRootIndicator P).totalDegree ≤ n * (Fintype.card F - 1) := by
    calc
      (commonRootIndicator P).totalDegree
        ≤ (Fintype.card F - 1) * ∑ i, (P i).totalDegree := totalDegree_commonRootIndicator_le P
      _ ≤ (Fintype.card F - 1) * n := Nat.mul_le_mul_left _ hdeg
      _ = n * (Fintype.card F - 1) := mul_comm _ _
  rw [card_commonRootFinset_cast]
  exact sum_eval_eq_neg_one_pow_mul_coeff (commonRootIndicator P) hind_deg

/-- **Repaired boundary-degree Chevalley–Warning theorem**: over a finite field `F` of
characteristic `p` and for nonzero polynomials `P : Fin m → MvPolynomial (Fin n) F` with
`∑ i, (P i).totalDegree ≤ n`:
- if every `P i` has positive total degree and `∑ i, (P i).totalDegree = n`, then
  `((commonRootFinset P).card : F)` equals
  `(-1) ^ (n + m) * ((∏ i, P i) ^ (|F| - 1)).coeff (∏ j, x_j ^ (|F| - 1))`;
- otherwise (`(∃ i, (P i).totalDegree = 0) ∨ ∑ i, (P i).totalDegree < n`), `p` divides
  `(commonRootFinset P).card`. -/
theorem theorem4_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p]
    {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) F) (hP_ne : ∀ i, P i ≠ 0)
    (hdeg : ∑ i, (P i).totalDegree ≤ n) :
    ((∀ i, 0 < (P i).totalDegree) → ∑ i, (P i).totalDegree = n →
      ((commonRootFinset P).card : F) =
        (-1 : F) ^ (n + m) *
          ((∏ i, P i) ^ (Fintype.card F - 1)).coeff
            (monomialOfTuple fun _ ↦ Fintype.card F - 1)) ∧
    (((∃ i, (P i).totalDegree = 0) ∨ ∑ i, (P i).totalDegree < n) →
      p ∣ (commonRootFinset P).card) := by
  constructor
  · intro hpos heq
    let qSub : ℕ := Fintype.card F - 1
    have hqSub : 0 < qSub := Nat.sub_pos_of_lt Fintype.one_lt_card
    have htop_coeff :
        (commonRootIndicator P).coeff (monomialOfTuple fun _ ↦ qSub) =
          (-1 : F) ^ m * ((∏ i, P i) ^ qSub).coeff (monomialOfTuple fun _ ↦ qSub) := by
      rw [commonRootIndicator_def]
      have hprod : ∏ i : Fin m, (1 - P i ^ qSub) =
          ∑ t ∈ Finset.univ.powerset, ∏ i ∈ t, (- P i ^ qSub) := by
        simp_rw [sub_eq_add_neg]
        exact Finset.prod_one_add Finset.univ
      rw [hprod, MvPolynomial.coeff_sum,
        Finset.sum_eq_single (M := F) (Finset.univ : Finset (Fin m))]
      · have huniv : ∏ i ∈ Finset.univ, (- P i ^ qSub) =
            MvPolynomial.C ((-1 : F) ^ m) * (∏ i : Fin m, P i) ^ qSub := by
          have hneg : ∀ i : Fin m, - P i ^ qSub = (-1 : MvPolynomial (Fin n) F) * P i ^ qSub :=
            fun i ↦ neg_eq_neg_one_mul _
          simp_rw [hneg]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Finset.prod_pow, map_pow, map_neg, map_one]
        rw [huniv, MvPolynomial.coeff_C_mul]
      · intro t _ ht
        have hex : ∃ i₀ : Fin m, i₀ ∉ t := by
          by_contra! hall
          apply ht
          ext i
          simp [hall i]
        obtain ⟨i₀, hi₀⟩ := hex
        have hdeg_lt : (∏ i ∈ t, (- P i ^ qSub)).totalDegree < n * qSub := by
          calc
            (∏ i ∈ t, (- P i ^ qSub)).totalDegree
              ≤ ∑ i ∈ t, (- P i ^ qSub).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
            _ = ∑ i ∈ t, (P i ^ qSub).totalDegree := by
                simp_rw [MvPolynomial.totalDegree_neg]
            _ ≤ ∑ i ∈ t, qSub * (P i).totalDegree :=
                Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
            _ = qSub * ∑ i ∈ t, (P i).totalDegree := (Finset.mul_sum _ _ _).symm
            _ < qSub * ∑ i ∈ (Finset.univ : Finset (Fin m)), (P i).totalDegree := by
                refine Nat.mul_lt_mul_of_pos_left ?_ hqSub
                rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin m))
                  (fun i ↦ (P i).totalDegree) (Finset.mem_univ i₀)]
                have hsub : ∑ i ∈ t, (P i).totalDegree ≤
                    ∑ i ∈ Finset.univ.erase i₀, (P i).totalDegree := by
                  refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
                  exact Finset.mem_erase.mpr ⟨fun h ↦ hi₀ (h ▸ hi), Finset.mem_univ i⟩
                have hi₀_pos : 0 < (P i₀).totalDegree := hpos i₀
                omega
            _ = n * qSub := by rw [heq, mul_comm]
        apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        have hmon_deg : (∑ i ∈ (monomialOfTuple fun _ : Fin n ↦ qSub).support,
            (monomialOfTuple fun _ : Fin n ↦ qSub) i) = n * qSub := by
          change (monomialOfTuple fun _ : Fin n ↦ qSub).degree = n * qSub
          rw [degree_monomialOfTuple]
          simp
        rw [hmon_deg]
        exact hdeg_lt
      · intro hnot
        exact (hnot (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim
    rw [theorem4_repaired_indicator P hdeg, htop_coeff, ← mul_assoc, ← pow_add]
  · rintro (⟨i, hi⟩ | hlt)
    · have hempty : commonRootFinset P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxi : MvPolynomial.eval x (P i) = 0 := (mem_commonRootFinset_iff.mp hx) i
        have hC : P i = MvPolynomial.C (P i).constantCoeff :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hi
        have hc_ne : (P i).constantCoeff ≠ 0 := fun hc ↦ by
          apply hP_ne i
          rw [hC, hc, map_zero]
        rw [hC, MvPolynomial.eval_C] at hxi
        exact hc_ne hxi
      rw [hempty, Finset.card_empty]
      exact dvd_zero p
    · rw [commonRootFinset_def]
      exact warning_theorem_finiteField p P hlt

/-- **Boundary-degree theorem over `ZMod 2`**: over `ZMod 2`, the original boundary-degree
dichotomy holds verbatim because `|ZMod 2| - 1 = 1` and `-1 = 1`. -/
theorem theorem4_zmod_two {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) (ZMod 2))
    (hP_ne : ∀ i, P i ≠ 0) (hdeg : ∑ i, (P i).totalDegree ≤ n) :
    (((∀ i, 0 < (P i).totalDegree) ∧
        (∏ i, P i).coeff (monomialOfTuple fun _ ↦ 1) ≠ 0) →
      ((commonRootFinset P).card : ZMod 2) = 1) ∧
    (¬ ((∀ i, 0 < (P i).totalDegree) ∧
        (∏ i, P i).coeff (monomialOfTuple fun _ ↦ 1) ≠ 0) →
      ((commonRootFinset P).card : ZMod 2) = 0) := by
  have hrep := theorem4_repaired 2 P hP_ne hdeg
  have hq : Fintype.card (ZMod 2) - 1 = 1 := by decide
  constructor
  · rintro ⟨hpos, hcoeff⟩
    have heq : ∑ i, (P i).totalDegree = n := by
      apply le_antisymm hdeg
      have hmem : monomialOfTuple (fun _ : Fin n ↦ 1) ∈ (∏ i, P i).support :=
        MvPolynomial.mem_support_iff.mpr hcoeff
      have hle : ((monomialOfTuple fun _ : Fin n ↦ 1).sum fun _ e ↦ e) ≤ (∏ i, P i).totalDegree :=
        MvPolynomial.le_totalDegree hmem
      have hmon : ((monomialOfTuple fun _ : Fin n ↦ 1).sum fun _ e ↦ e) = n := by
        change (monomialOfTuple fun _ : Fin n ↦ 1).degree = n
        rw [degree_monomialOfTuple]
        simp
      rw [hmon] at hle
      exact le_trans hle (MvPolynomial.totalDegree_finsetProd Finset.univ P)
    have hmain := hrep.1 hpos heq
    have hpow : ((∏ i, P i) ^ (Fintype.card (ZMod 2) - 1)).coeff
        (monomialOfTuple fun _ ↦ Fintype.card (ZMod 2) - 1) =
        (∏ i, P i).coeff (monomialOfTuple fun _ ↦ 1) := by
      simp
    rw [hpow] at hmain
    have hneg_one : (-1 : ZMod 2) = 1 := by decide
    have hc_one : (∏ i, P i).coeff (monomialOfTuple fun _ ↦ 1) = 1 := by
      generalize h : (∏ i, P i).coeff (monomialOfTuple fun _ ↦ 1) = c at hcoeff ⊢
      fin_cases c
      · exact (hcoeff rfl).elim
      · rfl
    rw [hmain, hneg_one, one_pow, hc_one, one_mul]
  · intro hnot
    by_cases hcond : (∀ i, 0 < (P i).totalDegree) ∧ ∑ i, (P i).totalDegree = n
    · obtain ⟨hpos, heq⟩ := hcond
      have hcoeff0 : (∏ i, P i).coeff (monomialOfTuple fun _ ↦ 1) = 0 := by
        by_contra hne
        exact hnot ⟨hpos, hne⟩
      have hmain := hrep.1 hpos heq
      have hpow : ((∏ i, P i) ^ (Fintype.card (ZMod 2) - 1)).coeff
          (monomialOfTuple fun _ ↦ Fintype.card (ZMod 2) - 1) = 0 := by
        simpa [hq] using hcoeff0
      rw [hmain, hpow, mul_zero]
    · have hor : (∃ i, (P i).totalDegree = 0) ∨ ∑ i, (P i).totalDegree < n := by
        by_cases hpos : ∀ i, 0 < (P i).totalDegree
        · right
          have hne : ∑ i, (P i).totalDegree ≠ n := fun heq ↦ hcond ⟨hpos, heq⟩
          exact lt_of_le_of_ne hdeg hne
        · left
          push Not at hpos
          obtain ⟨i, hi⟩ := hpos
          exact ⟨i, Nat.eq_zero_of_le_zero hi⟩
      exact (ZMod.natCast_eq_zero_iff (commonRootFinset P).card 2).mpr (hrep.2 hor)

/-! ### Fermat–Lagrange polynomial reduction and higher-degree root counting -/

/-- Exponent reduction modulo `q - 1` preserving `0` and mapping every positive integer `e` into
`{1, ..., q - 1}` via `(e - 1) % (q - 1) + 1`. -/
def reduceExp (q e : ℕ) : ℕ :=
  if e = 0 then 0 else (e - 1) % (q - 1) + 1

/-- Definitional unfolding of `reduceExp`. -/
lemma reduceExp_def (q e : ℕ) :
    reduceExp q e = if e = 0 then 0 else (e - 1) % (q - 1) + 1 :=
  rfl

/-- `reduceExp q 0` evaluates to `0`. -/
@[simp]
lemma reduceExp_zero (q : ℕ) : reduceExp q 0 = 0 :=
  rfl

/-- For `e ≠ 0`, `reduceExp q e` equals `(e - 1) % (q - 1) + 1`. -/
@[simp]
lemma reduceExp_of_ne_zero (q : ℕ) {e : ℕ} (he : e ≠ 0) :
    reduceExp q e = (e - 1) % (q - 1) + 1 :=
  ite_eq_right he

/-- For `1 < q`, `reduceExp q e` is strictly less than `q`. -/
@[simp]
lemma reduceExp_lt {q : ℕ} (hq : 1 < q) (e : ℕ) : reduceExp q e < q := by
  by_cases he : e = 0
  · subst he
    simp [Nat.zero_lt_of_lt hq]
  · rw [reduceExp_of_ne_zero q he]
    have hmod : (e - 1) % (q - 1) < q - 1 := Nat.mod_lt (e - 1) (Nat.sub_pos_of_lt hq)
    omega

/-- Any exponent `e < q` is fixed by `reduceExp q`. -/
@[simp]
lemma reduceExp_eq_self_of_lt {q e : ℕ} (he : e < q) : reduceExp q e = e := by
  by_cases he0 : e = 0
  · subst he0
    rfl
  · rw [reduceExp_of_ne_zero q he0, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Raising an element `x` of a finite field `F` to `reduceExp (Fintype.card F) e` agrees with
`x ^ e`. -/
lemma pow_reduceExp {F : Type*} [Field F] [Fintype F] (x : F) (e : ℕ) :
    x ^ reduceExp (Fintype.card F) e = x ^ e := by
  by_cases he : e = 0
  · subst he
    simp
  · rw [reduceExp_of_ne_zero _ he]
    by_cases hx : x = 0
    · subst hx
      rw [zero_pow (Nat.succ_ne_zero _), zero_pow he]
    · have hq : 1 < Fintype.card F := Fintype.one_lt_card
      have hdecomp : (Fintype.card F - 1) * ((e - 1) / (Fintype.card F - 1)) +
          ((e - 1) % (Fintype.card F - 1) + 1) = e := by
        have hdiv := Nat.div_add_mod (e - 1) (Fintype.card F - 1)
        omega
      calc
        x ^ ((e - 1) % (Fintype.card F - 1) + 1)
          = 1 ^ ((e - 1) / (Fintype.card F - 1)) * x ^ ((e - 1) % (Fintype.card F - 1) + 1) := by
            rw [one_pow, one_mul]
        _ = (x ^ (Fintype.card F - 1)) ^ ((e - 1) / (Fintype.card F - 1)) *
              x ^ ((e - 1) % (Fintype.card F - 1) + 1) := by
            rw [FiniteField.pow_card_sub_one_eq_one x hx]
        _ = x ^ ((Fintype.card F - 1) * ((e - 1) / (Fintype.card F - 1)) +
              ((e - 1) % (Fintype.card F - 1) + 1)) := by
            rw [← pow_mul, ← pow_add]
        _ = x ^ e := by rw [hdecomp]

/-- The Fermat–Lagrange reduction of `f : MvPolynomial (Fin n) F` over a finite field `F`,
obtained by reducing each positive variable exponent modulo `|F| - 1` into `{1, ..., |F| - 1}`. -/
noncomputable def fermatReduce {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ m ∈ f.support,
    MvPolynomial.monomial (monomialOfTuple fun i ↦ reduceExp (Fintype.card F) (m i)) (f.coeff m)

/-- Definitional unfolding of `fermatReduce`. -/
lemma fermatReduce_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) :
    fermatReduce f =
      ∑ m ∈ f.support,
        MvPolynomial.monomial
          (monomialOfTuple fun i ↦ reduceExp (Fintype.card F) (m i)) (f.coeff m) :=
  rfl

/-- Evaluating `fermatReduce f` at any point `x : Fin n → F` agrees with `MvPolynomial.eval x f`. -/
@[simp]
lemma eval_fermatReduce {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (x : Fin n → F) :
    MvPolynomial.eval x (fermatReduce f) = MvPolynomial.eval x f := by
  rw [fermatReduce_def, map_sum]
  conv_rhs => rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [monomialOfTuple_apply, pow_reduceExp]

/-- Every monomial exponent `u` in the support of `fermatReduce f` satisfies `u i < Fintype.card F`
for each variable `i`. -/
lemma lt_card_of_mem_fermatReduce_support {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) {u : Fin n →₀ ℕ} (hu : u ∈ (fermatReduce f).support)
    (i : Fin n) :
    u i < Fintype.card F := by
  classical
  rw [MvPolynomial.mem_support_iff, fermatReduce_def, MvPolynomial.coeff_sum] at hu
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [MvPolynomial.coeff_monomial] at hm
  split_ifs at hm with hmu
  · rw [← hmu, monomialOfTuple_apply]
    exact reduceExp_lt Fintype.one_lt_card (m i)
  · exact (hm rfl).elim

/-- The individual variable degree `(fermatReduce f).degreeOf i` is strictly less than
`Fintype.card F`. -/
lemma degreeOf_fermatReduce_lt {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (i : Fin n) :
    (fermatReduce f).degreeOf i < Fintype.card F :=
  (MvPolynomial.degreeOf_lt_iff Fintype.card_pos).mpr fun _ hu ↦
    lt_card_of_mem_fermatReduce_support f hu i

private lemma totalDegree_le_of_support_lt_card {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (g : MvPolynomial (Fin n) F) (hg : ∀ u ∈ g.support, ∀ i, u i < Fintype.card F) :
    g.totalDegree ≤ n * (Fintype.card F - 1) := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun u hu ↦ ?_
  rw [Finsupp.sum_fintype u (fun _ e ↦ e) (fun _ ↦ rfl)]
  calc
    ∑ i : Fin n, u i ≤ ∑ _i : Fin n, (Fintype.card F - 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlt := hg u hu i
      omega
    _ = n * (Fintype.card F - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Uniqueness of reduced polynomials**: if `g : MvPolynomial (Fin n) F` has degree strictly less
than `Fintype.card F` in every variable and induces the same evaluation function on `Fin n → F`
as `f`, then `g = fermatReduce f`. -/
lemma eq_fermatReduce_of_eval_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f g : MvPolynomial (Fin n) F)
    (hg_red : ∀ u ∈ g.support, ∀ i, u i < Fintype.card F)
    (heval : ∀ x : Fin n → F, MvPolynomial.eval x g = MvPolynomial.eval x f) :
    g = fermatReduce f := by
  classical
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (g - fermatReduce f) (fun _ ↦ Finset.univ)
  · intro i
    rw [Finset.card_univ, MvPolynomial.degreeOf_lt_iff Fintype.card_pos]
    intro u hu
    rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin n) g (fermatReduce f) hu) with
      hug | huf
    · exact hg_red u hug i
    · exact lt_card_of_mem_fermatReduce_support f huf i
  · intro x _
    rw [map_sub, eval_fermatReduce, heval x, sub_self]

/-- **Root-count congruence from any reduced indicator**: for any polynomial family
`P : Fin m → MvPolynomial (Fin n) (ZMod p)` and any reduced polynomial `g` (`u i < p` on its
support) whose evaluation map agrees with `commonRootIndicator P`, the common-root count modulo
`p` equals `(-1) ^ n` times the coefficient of `∏ j, x_j ^ (p - 1)` in `g`. -/
theorem theorem5_of_reduced {p : ℕ} [Fact p.Prime] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) (ZMod p)) (g : MvPolynomial (Fin n) (ZMod p))
    (hg_red : ∀ u ∈ g.support, ∀ i, u i < p)
    (hg_eval : ∀ x : Fin n → ZMod p,
      MvPolynomial.eval x g = MvPolynomial.eval x (commonRootIndicator P)) :
    ((commonRootFinset P).card : ZMod p) =
      (-1 : ZMod p) ^ n * g.coeff (monomialOfTuple fun _ ↦ p - 1) := by
  have hg_red' : ∀ u ∈ g.support, ∀ i, u i < Fintype.card (ZMod p) := by
    simpa [ZMod.card] using hg_red
  have hg_deg : g.totalDegree ≤ n * (Fintype.card (ZMod p) - 1) :=
    totalDegree_le_of_support_lt_card g hg_red'
  rw [card_commonRootFinset_cast]
  have hsum_eq : ∑ x : Fin n → ZMod p, MvPolynomial.eval x (commonRootIndicator P) =
      ∑ x : Fin n → ZMod p, MvPolynomial.eval x g :=
    Finset.sum_congr rfl fun x _ ↦ (hg_eval x).symm
  rw [hsum_eq, sum_eval_eq_neg_one_pow_mul_coeff g hg_deg]
  simp [ZMod.card]

/-- **Higher-degree root-count congruence via Fermat–Lagrange reduction**: for a family
`P : Fin m → MvPolynomial (Fin n) (ZMod p)` with `n < ∑ i, (P i).totalDegree`, the number of
common roots modulo `p` equals `(-1) ^ n` times the coefficient of `∏ j, x_j ^ (p - 1)` in
`fermatReduce (commonRootIndicator P)`. -/
theorem theorem5 {p : ℕ} [Fact p.Prime] {m n : ℕ}
    (P : Fin m → MvPolynomial (Fin n) (ZMod p))
    (hdeg : n < ∑ i, (P i).totalDegree) :
    ((commonRootFinset P).card : ZMod p) =
      (-1 : ZMod p) ^ n *
        (fermatReduce (commonRootIndicator P)).coeff (monomialOfTuple fun _ ↦ p - 1) := by
  by_cases hm : m = 0
  · subst hm
    simp at hdeg
  · refine theorem5_of_reduced P (fermatReduce (commonRootIndicator P))
      (fun u hu i ↦ ?_) (fun x ↦ eval_fermatReduce (commonRootIndicator P) x)
    simpa [ZMod.card] using
      lt_card_of_mem_fermatReduce_support (commonRootIndicator P) hu i

private lemma zmod3_fin1_roots :
    ∀ x : Fin 1 → ZMod 3, x 0 ^ 2 - 1 = 0 ↔ x = ![1] ∨ x = ![2] := by
  decide

private lemma zmod3_fin1_pair_card :
    ({![(1 : ZMod 3)], ![2]} : Finset (Fin 1 → ZMod 3)).card = 2 := by
  decide

/-- Concrete non-vacuity witness over `ZMod 3` (`n = 1`, `m = 1`): `P = ![x₀² - 1]` satisfies
`1 < ∑ i, (P i).totalDegree = 2` and has `2` common roots (`1` and `2`), matching
`(-1) ^ 1 * (fermatReduce (commonRootIndicator P)).coeff x₀² = (-1) * 1 = 2` in `ZMod 3`. -/
theorem theorem5_zmod_three_witness :
    let P : Fin 1 → MvPolynomial (Fin 1) (ZMod 3) := ![MvPolynomial.X 0 ^ 2 - 1]
    1 < ∑ i, (P i).totalDegree ∧ (commonRootFinset P).card = 2 ∧
      ((commonRootFinset P).card : ZMod 3) =
        (-1 : ZMod 3) ^ 1 *
          (fermatReduce (commonRootIndicator P)).coeff (monomialOfTuple fun _ ↦ 3 - 1) := by
  intro P
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdeg0 : (P 0).totalDegree = 2 := by
    apply le_antisymm
    · calc
        (P 0).totalDegree
          ≤ max (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 3)).totalDegree
              (1 : MvPolynomial (Fin 1) (ZMod 3)).totalDegree := MvPolynomial.totalDegree_sub _ _
        _ ≤ 2 := by
            simp only [MvPolynomial.totalDegree_one, zero_le, max_eq_left]
            exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)
    · have hne02 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := by
        intro h
        have h0 := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h
        simp at h0
      have hcoeff : (P 0).coeff (Finsupp.single 0 2) = 1 := by
        rw [show P 0 = MvPolynomial.X 0 ^ 2 - 1 by rfl, ← MvPolynomial.coeffAddMonoidHom_apply,
          map_sub, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl,
          MvPolynomial.coeff_one, ite_eq_right hne02, sub_zero]
      have hmem : Finsupp.single 0 2 ∈ (P 0).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      simpa using MvPolynomial.le_totalDegree hmem
  have hdeg : 1 < ∑ i, (P i).totalDegree := by
    simp [hdeg0]
  have hroots : commonRootFinset P =
      ({![(1 : ZMod 3)], ![2]} : Finset (Fin 1 → ZMod 3)) := by
    ext x
    simp only [mem_commonRootFinset_iff, Fin.forall_fin_one, P, Matrix.cons_val_zero,
      MvPolynomial.eval_sub, MvPolynomial.eval_pow, MvPolynomial.eval_X, map_one,
      Finset.mem_insert, Finset.mem_singleton]
    exact zmod3_fin1_roots x
  have hcard : (commonRootFinset P).card = 2 := by
    rw [hroots]
    exact zmod3_fin1_pair_card
  exact ⟨hdeg, hcard, theorem5 P hdeg⟩

end Papers.arxiv_2408_03443
