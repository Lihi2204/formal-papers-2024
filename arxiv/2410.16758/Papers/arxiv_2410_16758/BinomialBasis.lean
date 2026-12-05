module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avichai Cohen, Shaul Zemel, "Polynomial
   expressions for the dimensions of the representations of symmetric groups and restricted
   standard Young tableaux", arXiv:2410.16758, https://arxiv.org/abs/2410.16758, DOI:
   https://doi.org/10.1016/j.ejc.2025.104242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Polynomial.IntValued

import Mathlib.Algebra.Polynomial.Roots

/-!
# The Binomial Basis for Rational Polynomials (`arXiv:2410.16758`, Section 1)

This module formalizes Section 1 (`\label{BinPol}`) of Avichai Cohen and Shaul Zemel,
*Polynomial Expressions for the Dimensions of the Representations of Symmetric Groups and
Restricted Standard Young Tableaux* (`arXiv:2410.16758`, `main.tex`),
under standard Lean axioms, reusing the canonical binomial polynomials `Ring.choose (X : ℚ[X]) h`,
the `ℚ`-basis `TauCeti.binomialPolynomialBasis ℚ` of `ℚ[X]`, and the `ℤ`-subalgebra
`Polynomial.intValued ℤ ℚ` (equipped with its free `ℤ`-basis `Polynomial.intValuedIntBasis ℚ`)
from `TauCeti` and `PaperLib`.

We provide the explicit falling-product and point-evaluation formulas for
`Ring.choose (X : ℚ[X]) h`, the reflection functional equation under `X ↦ h - 1 - X`, the finite
`ℚ`-basis `binomialPolynomialDegreeLEBasis k` of `Polynomial.degreeLE ℚ k` together with unique
finite expansions up to degree `k`, integer-valuedness of binomial polynomials on `ℤ`, integrality
of binomial expansion coefficients from eventual integer values at large arguments (both in
`Filter.atTop` form and with explicit `ℤ` and `ℕ` thresholds, yielding membership in
`Polynomial.intValued ℤ ℚ`), and the equivalence between vanishing of the initial binomial
coefficients `a_0, …, a_t` and vanishing at the initial natural numbers `0, …, t`.

## Main declarations

* `ringChoose_X_rat_eq_inv_factorial_mul_prod`: explicit product formula
  `Ring.choose (X : ℚ[X]) h = C (h!⁻¹) * ∏ i ∈ Finset.range h, (X - C i)`.
* `eval_ringChoose_X_rat` and `eval_natCast_ringChoose_X_rat`: evaluation of
  `Ring.choose (X : ℚ[X]) h` at rational arguments and natural numbers.
* `comp_sub_X_ringChoose_X_rat` and `eval_sub_ringChoose_X_rat`: reflection functional equation
  `p_h(h - 1 - X) = (-1)^h p_h(X)`.
* `degree_ringChoose_X_rat`, `natDegree_ringChoose_X_rat`, and `binomialPolynomialBasis_rat_eq`:
  degree and basis alignment for `Ring.choose (X : ℚ[X]) h`.
* `linearIndependent_ringChoose_X_rat_fin`, `span_ringChoose_X_rat_fin_eq_degreeLE`, and
  `binomialPolynomialDegreeLEBasis`: the first `k + 1` binomial polynomials as a `ℚ`-basis of
  `Polynomial.degreeLE ℚ k`.
* `eq_sum_range_binomialPolynomialBasis_repr_of_degree_le`,
  `eq_binomialPolynomialBasis_repr_of_eq_sum`, and `eq_of_sum_smul_ringChoose_X_rat_eq`: unique
  finite expansion of rational polynomials of degree at most `k` in the binomial basis.
* `eval_intCast_ringChoose_X_mem_range` and `sum_smul_ringChoose_X_rat_mem_intValued`:
  integer-valuedness of binomial polynomials and their `ℤ`-linear combinations.
* `comp_X_add_one_sub_ringChoose_X_rat_succ`, `mem_range_intCast_of_eventually_eval_mem`,
  `mem_range_intCast_of_exists_int_forall_ge_eval_mem`,
  `mem_range_intCast_of_exists_nat_forall_ge_eval_mem`, and
  `mem_intValued_int_rat_of_exists_nat_forall_ge_eval_mem`: polynomial forward-difference identity,
  integrality of binomial coefficients, and membership in `Polynomial.intValued ℤ ℚ` from integer
  values at large integers.
* `forall_le_eq_zero_iff_forall_eval_natCast_eq_zero` and
  `forall_le_binomialPolynomialBasis_repr_eq_zero_iff`: initial binomial coefficients `a_0, …, a_t`
  vanish if and only if the polynomial vanishes on `0, …, t`.

## Source correspondence

* `main.tex`, Section 1 (`\label{BinPol}`, lines 125–165):
  * Binomial polynomial definition, degree, and bounded-degree basis (lines 131–132, 142):
    `ringChoose_X_rat_eq_inv_factorial_mul_prod`, `eval_ringChoose_X_rat`,
    `degree_ringChoose_X_rat`, `natDegree_ringChoose_X_rat`, `binomialPolynomialBasis_rat_eq`,
    `linearIndependent_ringChoose_X_rat_fin`, `span_ringChoose_X_rat_fin_eq_degreeLE`,
    `binomialPolynomialDegreeLEBasis`, `eq_sum_range_binomialPolynomialBasis_repr_of_degree_le`,
    `eq_binomialPolynomialBasis_repr_of_eq_sum`, `eq_of_sum_smul_ringChoose_X_rat_eq`.
  * `\label{intval}` and proof (lines 134–142):
    `eval_natCast_ringChoose_X_rat`, `comp_sub_X_ringChoose_X_rat`, `eval_sub_ringChoose_X_rat`,
    `eval_intCast_ringChoose_X_mem_range`, `sum_smul_ringChoose_X_rat_mem_intValued`.
  * `\label{coeffsinZ}` and proof (lines 143–151):
    `comp_X_add_one_sub_ringChoose_X_rat_succ`, `mem_range_intCast_of_eventually_eval_mem`,
    `mem_range_intCast_of_exists_int_forall_ge_eval_mem`,
    `mem_range_intCast_of_exists_nat_forall_ge_eval_mem`,
    `mem_intValued_int_rat_of_exists_nat_forall_ge_eval_mem`.
  * `\label{vancoeffs}` (lines 154–164):
    `forall_le_eq_zero_iff_forall_eval_natCast_eq_zero`,
    `forall_le_binomialPolynomialBasis_repr_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2410_16758

open Polynomial
open scoped BigOperators Polynomial

/-! ### Explicit product formula, evaluation, and reflection of binomial polynomials -/

private lemma descPochhammer_rat_eq_prod (h : ℕ) :
    descPochhammer ℚ h = ∏ i ∈ Finset.range h, (X - C (i : ℚ)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [descPochhammer_succ_right, ih, Finset.prod_range_succ, C_eq_natCast]

private lemma moduleNNRat_eq_module :
    (TauCeti.moduleNNRat : Module ℚ≥0 ℚ[X]) = (inferInstance : Module ℚ≥0 ℚ[X]) :=
  Subsingleton.elim _ _

/-- The `h`-th rational binomial polynomial `Ring.choose (X : ℚ[X]) h` equals `(h!)⁻¹` times the
falling product `∏ i ∈ Finset.range h, (X - C (i : ℚ))`. -/
theorem ringChoose_X_rat_eq_inv_factorial_mul_prod (h : ℕ) :
    Ring.choose (X : ℚ[X]) h =
      C ((h.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range h, (X - C (i : ℚ)) := by
  have hfac := TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer ℚ h
  rw [moduleNNRat_eq_module, smul_eq_C_mul, descPochhammer_rat_eq_prod] at hfac
  have hne : (h.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  calc
    Ring.choose (X : ℚ[X]) h
        = C ((h.factorial : ℚ)⁻¹) * (C (h.factorial : ℚ) * Ring.choose (X : ℚ[X]) h) := by
          rw [← mul_assoc, ← C.map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    _ = C ((h.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range h, (X - C (i : ℚ)) := by
          rw [hfac]

/-- Evaluating the `h`-th rational binomial polynomial at `x : ℚ` gives
`(∏ i ∈ Finset.range h, (x - i)) / h!`. -/
theorem eval_ringChoose_X_rat (h : ℕ) (x : ℚ) :
    (Ring.choose (X : ℚ[X]) h).eval x =
      (∏ i ∈ Finset.range h, (x - (i : ℚ))) / (h.factorial : ℚ) := by
  rw [ringChoose_X_rat_eq_inv_factorial_mul_prod, eval_mul, eval_C, eval_prod, inv_mul_eq_div]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [eval_sub, eval_X, eval_C]

/-- Evaluating the `h`-th rational binomial polynomial at a natural number `(n : ℚ)` yields the
binomial coefficient `(n.choose h : ℚ)`. -/
@[scoped simp]
theorem eval_natCast_ringChoose_X_rat (h n : ℕ) :
    (Ring.choose (X : ℚ[X]) h).eval (n : ℚ) = (n.choose h : ℚ) := by
  have hmap := Ring.map_choose (evalRingHom (n : ℚ)) (X : ℚ[X]) h
  simpa only [coe_evalRingHom, eval_X, Ring.choose_natCast] using hmap

/-- The `h`-th rational binomial polynomial satisfies the reflection identity
`p_h(h - 1 - X) = (-1)^h p_h(X)`. -/
theorem comp_sub_X_ringChoose_X_rat (h : ℕ) :
    (Ring.choose (X : ℚ[X]) h).comp (C ((h : ℚ) - 1) - X) =
      (-1) ^ h * Ring.choose (X : ℚ[X]) h := by
  rw [ringChoose_X_rat_eq_inv_factorial_mul_prod, mul_comp, C_comp, prod_comp]
  have hrefl :
      (∏ i ∈ Finset.range h, (X - C (i : ℚ)).comp (C ((h : ℚ) - 1) - X)) =
        ∏ i ∈ Finset.range h, ((-1 : ℚ[X]) * (X - C (i : ℚ))) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hlt : i < h := Finset.mem_range.mp hi
    have hcast : ((h - 1 - i : ℕ) : ℚ) = (h : ℚ) - 1 - (i : ℚ) := by
      have hle1 : 1 ≤ h := Nat.one_le_of_lt hlt
      have hle2 : i ≤ h - 1 := Nat.le_sub_one_of_lt hlt
      rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_one]
    simp only [sub_comp, X_comp, C_comp, hcast, C_sub]
    ring
  rw [hrefl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← mul_assoc,
    mul_comm (C ((h.factorial : ℚ)⁻¹)) ((-1 : ℚ[X]) ^ h), mul_assoc]

/-- Pointwise reflection formula
`(Ring.choose (X : ℚ[X]) h).eval x = (-1)^h (Ring.choose (X : ℚ[X]) h).eval (h - 1 - x)`
for `x : ℚ`. -/
theorem eval_sub_ringChoose_X_rat (h : ℕ) (x : ℚ) :
    (Ring.choose (X : ℚ[X]) h).eval x =
      (-1) ^ h * (Ring.choose (X : ℚ[X]) h).eval ((h : ℚ) - 1 - x) := by
  have hcomp := congrArg (eval ((h : ℚ) - 1 - x)) (comp_sub_X_ringChoose_X_rat h)
  simp only [eval_comp, eval_sub, eval_C, eval_X, sub_sub_cancel, eval_mul, eval_pow,
    eval_neg, eval_one] at hcomp
  exact hcomp

/-! ### Degree, bounded-degree basis, and unique finite expansion -/

/-- The `h`-th rational binomial polynomial `Ring.choose (X : ℚ[X]) h` has degree `h`. -/
@[scoped simp]
theorem degree_ringChoose_X_rat (h : ℕ) :
    (Ring.choose (X : ℚ[X]) h).degree = h := by
  rw [ringChoose_X_rat_eq_inv_factorial_mul_prod,
    degree_mul, degree_C (inv_ne_zero (Nat.cast_ne_zero.mpr h.factorial_ne_zero)), zero_add]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.prod_range_succ, degree_mul, ih, degree_X_sub_C, Nat.cast_add, Nat.cast_one]

/-- The `h`-th rational binomial polynomial `Ring.choose (X : ℚ[X]) h` has natural degree `h`. -/
@[scoped simp]
theorem natDegree_ringChoose_X_rat (h : ℕ) :
    (Ring.choose (X : ℚ[X]) h).natDegree = h :=
  natDegree_eq_of_degree_eq_some (degree_ringChoose_X_rat h)

private lemma eq_of_forall_ge_eval_natCast_eq {p q : ℚ[X]} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  by_contra hpq
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  let f : ℕ → ℚ := fun n ↦ ((N + n : ℕ) : ℚ)
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have : N + a = N + b := Nat.cast_injective hab
    omega
  let s : Finset ℚ := (Finset.range ((p - q).natDegree + 1)).image f
  have hsub : s ⊆ (p - q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.IsRoot, Polynomial.eval_sub, h (N + n) (Nat.le_add_right N n), sub_self]
  have hcard : s.card ≤ (p - q).natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p - q)))
  rw [Finset.card_image_of_injective _ hfinj, Finset.card_range] at hcard
  omega

/-- The `h`-th basis vector of `TauCeti.binomialPolynomialBasis ℚ` equals `Ring.choose (X : ℚ[X]) h`
with respect to the canonical `BinomialRing ℚ[X]` structure. -/
theorem binomialPolynomialBasis_rat_eq (h : ℕ) :
    TauCeti.binomialPolynomialBasis ℚ h = Ring.choose (X : ℚ[X]) h := by
  refine eq_of_forall_ge_eval_natCast_eq (N := 0) fun n _ ↦ ?_
  have hbasis := congrArg (eval (n : ℚ)) (TauCeti.binomialPolynomialBasis_apply ℚ h)
  rw [moduleNNRat_eq_module] at hbasis
  rw [← coe_evalRingHom, Ring.map_choose, coe_evalRingHom, eval_X, Ring.choose_natCast] at hbasis
  exact hbasis.trans (eval_natCast_ringChoose_X_rat h n).symm

/-- The first `k + 1` rational binomial polynomials `i ↦ Ring.choose (X : ℚ[X]) i.val` are
`ℚ`-linearly independent in `ℚ[X]`. -/
theorem linearIndependent_ringChoose_X_rat_fin (k : ℕ) :
    LinearIndependent ℚ (fun i : Fin (k + 1) ↦ Ring.choose (X : ℚ[X]) i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hgi
  have hne : (Finset.univ.filter fun j : Fin (k + 1) ↦ g j ≠ 0).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩⟩
  let m : Fin (k + 1) :=
    (Finset.univ.filter fun j : Fin (k + 1) ↦ g j ≠ 0).max' hne
  have hgm : g m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hle : ∀ j : Fin (k + 1), g j ≠ 0 → j ≤ m :=
    fun j hj ↦ Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hsum_eq : g m • Ring.choose (X : ℚ[X]) m.val =
      - ∑ j ∈ Finset.univ.erase m, g j • Ring.choose (X : ℚ[X]) j.val := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)] at hg
    exact eq_neg_of_add_eq_zero_left hg
  have hdeg_lhs : (g m • Ring.choose (X : ℚ[X]) m.val).degree = m.val := by
    rw [smul_eq_C_mul, degree_C_mul hgm, degree_ringChoose_X_rat]
  have hdeg_rhs :
      (- ∑ j ∈ Finset.univ.erase m, g j • Ring.choose (X : ℚ[X]) j.val).degree <
        (m.val : WithBot ℕ) := by
    rw [degree_neg]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_
    intro j hj
    by_cases hgj : g j = 0
    · rw [hgj, zero_smul, degree_zero]
      exact WithBot.bot_lt_coe m.val
    · have hjlt : j.val < m.val :=
        lt_of_le_of_ne (hle j hgj) (Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1)
      rw [smul_eq_C_mul, degree_C_mul hgj, degree_ringChoose_X_rat]
      exact WithBot.coe_lt_coe.mpr hjlt
  rw [hsum_eq] at hdeg_lhs
  exact lt_irrefl _ (hdeg_lhs ▸ hdeg_rhs)

/-- The `ℚ`-linear span of the first `k + 1` binomial polynomials equals `Polynomial.degreeLE ℚ k`.
-/
theorem span_ringChoose_X_rat_fin_eq_degreeLE (k : ℕ) :
    Submodule.span ℚ (Set.range fun i : Fin (k + 1) ↦ Ring.choose (X : ℚ[X]) i.val) =
      degreeLE ℚ k := by
  rw [← TauCeti.span_binomialPolynomialBasis_image_Iic_eq_degreeLE ℚ k]
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, Nat.le_of_lt_succ i.isLt, binomialPolynomialBasis_rat_eq i.val⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, Nat.lt_succ_of_le hh⟩, (binomialPolynomialBasis_rat_eq h).symm⟩

/-- The first `k + 1` binomial polynomials `Ring.choose (X : ℚ[X]) 0, …, Ring.choose (X : ℚ[X]) k`
form a `ℚ`-basis of `Polynomial.degreeLE ℚ k`. -/
noncomputable def binomialPolynomialDegreeLEBasis (k : ℕ) :
    Module.Basis (Fin (k + 1)) ℚ (degreeLE ℚ k) :=
  (Module.Basis.span (linearIndependent_ringChoose_X_rat_fin k)).map
    (LinearEquiv.ofEq _ _ (span_ringChoose_X_rat_fin_eq_degreeLE k))

/-- Definitional unfolding of `binomialPolynomialDegreeLEBasis`. -/
theorem binomialPolynomialDegreeLEBasis_def (k : ℕ) :
    binomialPolynomialDegreeLEBasis k =
      (Module.Basis.span (linearIndependent_ringChoose_X_rat_fin k)).map
        (LinearEquiv.ofEq _ _ (span_ringChoose_X_rat_fin_eq_degreeLE k)) := by
  rfl

/-- Coercing the `i`-th basis element of `binomialPolynomialDegreeLEBasis k` to `ℚ[X]` yields
`Ring.choose (X : ℚ[X]) i.val`. -/
@[scoped simp]
theorem coe_binomialPolynomialDegreeLEBasis_apply (k : ℕ) (i : Fin (k + 1)) :
    (binomialPolynomialDegreeLEBasis k i : ℚ[X]) = Ring.choose (X : ℚ[X]) i.val := by
  simp [binomialPolynomialDegreeLEBasis]

/-- Every rational polynomial `p : ℚ[X]` of degree at most `k` expands in the binomial basis as
`∑ h ∈ Finset.range (k + 1), ((TauCeti.binomialPolynomialBasis ℚ).repr p h) • Ring.choose X h`. -/
theorem eq_sum_range_binomialPolynomialBasis_repr_of_degree_le {k : ℕ} {p : ℚ[X]}
    (hp : p.degree ≤ k) :
    p = ∑ h ∈ Finset.range (k + 1),
      ((TauCeti.binomialPolynomialBasis ℚ).repr p h) • Ring.choose (X : ℚ[X]) h := by
  classical
  have hmem : p ∈ degreeLE ℚ k := mem_degreeLE.mpr hp
  rw [← TauCeti.span_binomialPolynomialBasis_image_Iic_eq_degreeLE ℚ k,
    (TauCeti.binomialPolynomialBasis ℚ).mem_span_image] at hmem
  conv_lhs => rw [← (TauCeti.binomialPolynomialBasis ℚ).linearCombination_repr p]
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ (s := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [binomialPolynomialBasis_rat_eq]
  · intro h hh
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hmem hh))
  · intro h _
    exact zero_smul ℚ _

/-- Uniqueness of coefficients in the finite binomial expansion: if
`p = ∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h`, then for every `h ≤ k` the
coefficient `a h` equals `(TauCeti.binomialPolynomialBasis ℚ).repr p h`. -/
theorem eq_binomialPolynomialBasis_repr_of_eq_sum {k : ℕ} {p : ℚ[X]} {a : ℕ → ℚ}
    (hp : p = ∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h)
    {h : ℕ} (hh : h ≤ k) :
    a h = (TauCeti.binomialPolynomialBasis ℚ).repr p h := by
  change a h = Finsupp.lapply (R := ℚ) h ((TauCeti.binomialPolynomialBasis ℚ).repr p)
  rw [hp, map_sum, map_sum]
  simp_rw [← binomialPolynomialBasis_rat_eq, map_smul, Module.Basis.repr_self,
    Finsupp.lapply_apply, smul_eq_mul]
  rw [Finset.sum_eq_single h]
  · rw [Finsupp.single_eq_same, mul_one]
  · intro j _ hjh
    rw [Finsupp.single_eq_of_ne hjh.symm, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hh)) hnot

/-- Two finite binomial expansions up to degree `k` are equal only when all their coefficients for
`h ≤ k` coincide. -/
theorem eq_of_sum_smul_ringChoose_X_rat_eq {k : ℕ} {a b : ℕ → ℚ}
    (hab : ∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h =
      ∑ h ∈ Finset.range (k + 1), b h • Ring.choose (X : ℚ[X]) h)
    {h : ℕ} (hh : h ≤ k) :
    a h = b h :=
  (eq_binomialPolynomialBasis_repr_of_eq_sum rfl hh).trans
    (eq_binomialPolynomialBasis_repr_of_eq_sum hab hh).symm

/-! ### Integer-valuedness and integrality of binomial expansion coefficients -/

/-- Evaluating the `h`-th rational binomial polynomial `Ring.choose (X : ℚ[X]) h` at any integer
`(n : ℚ)` yields an integer in `Set.range (Int.cast : ℤ → ℚ)`. -/
theorem eval_intCast_ringChoose_X_mem_range (h : ℕ) (n : ℤ) :
    (Ring.choose (X : ℚ[X]) h).eval (n : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) :=
  ⟨Ring.choose n h, (eval_intCast_ringChoose_X ℚ h n).symm⟩

/-- Any finite binomial expansion `∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h` whose
coefficients `a h` for `h ≤ k` lie in `Set.range (Int.cast : ℤ → ℚ)` belongs to
`Polynomial.intValued ℤ ℚ`. -/
theorem sum_smul_ringChoose_X_rat_mem_intValued {k : ℕ} {a : ℕ → ℚ}
    (ha : ∀ h ≤ k, a h ∈ Set.range (Int.cast : ℤ → ℚ)) :
    (∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h) ∈ Polynomial.intValued ℤ ℚ := by
  refine Subalgebra.sum_mem (intValued ℤ ℚ) fun h hh ↦ ?_
  obtain ⟨z, hz⟩ := ha h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))
  rw [← hz, Int.cast_smul_eq_zsmul]
  exact (intValued ℤ ℚ).toSubmodule.smul_mem z (ringChoose_X_mem_intValued_int ℚ h)

/-- Polynomial Pascal identity: shifting `Ring.choose (X : ℚ[X]) (h + 1)` by `1` and subtracting
`Ring.choose (X : ℚ[X]) (h + 1)` recovers `Ring.choose (X : ℚ[X]) h`. -/
theorem comp_X_add_one_sub_ringChoose_X_rat_succ (h : ℕ) :
    (Ring.choose (X : ℚ[X]) (h + 1)).comp (X + 1) - Ring.choose (X : ℚ[X]) (h + 1) =
      Ring.choose (X : ℚ[X]) h := by
  rw [← stepFwdDiff_one_apply, stepFwdDiff_one_ringChoose_X_succ]

/-- If `p = ∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h` takes integer values at all
natural numbers `n ≥ N` for some `N : ℕ`, then `a h` is an integer for every `h ≤ k`. -/
theorem mem_range_intCast_of_exists_nat_forall_ge_eval_mem {k : ℕ} {a : ℕ → ℚ}
    (hint : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h).eval (n : ℚ) ∈
        Set.range (Int.cast : ℤ → ℚ))
    {h : ℕ} (hh : h ≤ k) :
    a h ∈ Set.range (Int.cast : ℤ → ℚ) := by
  induction k generalizing a h with
  | zero =>
    obtain ⟨N, hN⟩ := hint
    have h0 : h = 0 := Nat.le_zero.mp hh
    subst h0
    simpa [Ring.choose_zero_right] using hN N le_rfl
  | succ k ih =>
    obtain ⟨N, hN⟩ := hint
    let p : ℚ[X] := ∑ i ∈ Finset.range (k + 2), a i • Ring.choose (X : ℚ[X]) i
    have hdiff : stepFwdDiff ℚ 1 p =
        ∑ i ∈ Finset.range (k + 1), a (i + 1) • Ring.choose (X : ℚ[X]) i := by
      simp only [p, map_sum, map_smul]
      rw [Finset.sum_range_succ', stepFwdDiff_one_ringChoose_X_zero, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [stepFwdDiff_one_ringChoose_X_succ]
    have hdiff_int : ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
        (∑ i ∈ Finset.range (k + 1), a (i + 1) • Ring.choose (X : ℚ[X]) i).eval (n : ℚ) ∈
          Set.range (Int.cast : ℤ → ℚ) := by
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [← hdiff, stepFwdDiff_one_apply, eval_sub, eval_comp, eval_add, eval_X, eval_one,
        show (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) by push_cast; rfl]
      obtain ⟨z₁, hz₁⟩ := hN (n + 1) (Nat.le_succ_of_le hn)
      obtain ⟨z₂, hz₂⟩ := hN n hn
      exact ⟨z₁ - z₂, by rw [Int.cast_sub, hz₁, hz₂]⟩
    have ha_succ : ∀ i ≤ k, a (i + 1) ∈ Set.range (Int.cast : ℤ → ℚ) :=
      fun i hi ↦ ih hdiff_int hi
    cases h with
    | succ i =>
      exact ha_succ i (Nat.le_of_succ_le_succ hh)
    | zero =>
      have hpN : p.eval (N : ℚ) =
          a 0 + ∑ i ∈ Finset.range (k + 1),
            a (i + 1) * (Ring.choose (X : ℚ[X]) (i + 1)).eval (N : ℚ) := by
        simp only [p, eval_finsetSum, eval_smul, smul_eq_mul]
        rw [Finset.sum_range_succ', Ring.choose_zero_right, eval_one, mul_one, add_comm]
      have hrest :
          (∑ i ∈ Finset.range (k + 1),
            a (i + 1) * (Ring.choose (X : ℚ[X]) (i + 1)).eval (N : ℚ)) ∈
              (Int.castRingHom ℚ).range := by
        refine Subring.sum_mem _ fun i hi ↦ Subring.mul_mem _ ?_ ?_
        · exact ha_succ i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        · exact ⟨N.choose (i + 1), by simp⟩
      obtain ⟨z₀, hz₀⟩ := hN N le_rfl
      obtain ⟨z₁, hz₁⟩ := hrest
      have hz₀' : (z₀ : ℚ) = p.eval (N : ℚ) := hz₀
      have hz₁' : (z₁ : ℚ) = ∑ i ∈ Finset.range (k + 1),
          a (i + 1) * (Ring.choose (X : ℚ[X]) (i + 1)).eval (N : ℚ) := hz₁
      refine ⟨z₀ - z₁, ?_⟩
      rw [Int.cast_sub, hz₀', hz₁', hpN]
      ring

/-- If `p = ∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h` takes integer values at all
integers `n ≥ N` for some `N : ℤ`, then `a h` is an integer for every `h ≤ k`. -/
theorem mem_range_intCast_of_exists_int_forall_ge_eval_mem {k : ℕ} {a : ℕ → ℚ}
    (hint : ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      (∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h).eval (n : ℚ) ∈
        Set.range (Int.cast : ℤ → ℚ))
    {h : ℕ} (hh : h ≤ k) :
    a h ∈ Set.range (Int.cast : ℤ → ℚ) := by
  obtain ⟨N, hN⟩ := hint
  refine mem_range_intCast_of_exists_nat_forall_ge_eval_mem ⟨N.toNat, fun n hn ↦ ?_⟩ hh
  have hle : N ≤ (n : ℤ) := (Int.self_le_toNat N).trans (Nat.cast_le.mpr hn)
  simpa only [Int.cast_natCast] using hN (n : ℤ) hle

/-- If `p = ∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h` eventually takes integer
values along `Filter.atTop` on `ℤ`, then `a h` is an integer for every `h ≤ k`. -/
theorem mem_range_intCast_of_eventually_eval_mem {k : ℕ} {a : ℕ → ℚ}
    (hint : ∀ᶠ n : ℤ in Filter.atTop,
      (∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h).eval (n : ℚ) ∈
        Set.range (Int.cast : ℤ → ℚ))
    {h : ℕ} (hh : h ≤ k) :
    a h ∈ Set.range (Int.cast : ℤ → ℚ) :=
  mem_range_intCast_of_exists_int_forall_ge_eval_mem (Filter.eventually_atTop.mp hint) hh

/-- Any rational polynomial `p : ℚ[X]` taking integer values at all natural numbers `n ≥ N` for
some `N : ℕ` belongs to `Polynomial.intValued ℤ ℚ`. -/
theorem mem_intValued_int_rat_of_exists_nat_forall_ge_eval_mem {p : ℚ[X]}
    (hint : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.eval (n : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ)) :
    p ∈ Polynomial.intValued ℤ ℚ := by
  have hp := eq_sum_range_binomialPolynomialBasis_repr_of_degree_le (k := p.natDegree)
    degree_le_natDegree
  rw [hp] at hint ⊢
  exact sum_smul_ringChoose_X_rat_mem_intValued fun h hh ↦
    mem_range_intCast_of_exists_nat_forall_ge_eval_mem hint hh

/-! ### Vanishing of initial binomial coefficients vs. vanishing on initial natural numbers -/

/-- For a binomial expansion `p = ∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h` and
`t ≤ k`, the coefficients `a h` vanish for all `h ≤ t` if and only if `p.eval (m : ℚ) = 0` for all
`m ≤ t`. -/
theorem forall_le_eq_zero_iff_forall_eval_natCast_eq_zero {k t : ℕ} (a : ℕ → ℚ) (ht : t ≤ k) :
    (∀ h ≤ t, a h = 0) ↔
      ∀ m ≤ t, (∑ h ∈ Finset.range (k + 1), a h • Ring.choose (X : ℚ[X]) h).eval (m : ℚ) = 0 := by
  constructor
  · intro ha m hm
    rw [eval_finsetSum]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [eval_smul, smul_eq_mul, eval_natCast_ringChoose_X_rat]
    rcases le_or_gt h t with hle | hgt
    · rw [ha h hle, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hm hgt), Nat.cast_zero, mul_zero]
  · induction t with
    | zero =>
      intro hm h hh
      have h0 : h = 0 := Nat.le_zero.mp hh
      subst h0
      have hm0 := hm 0 le_rfl
      rw [eval_finsetSum, Finset.sum_eq_single 0] at hm0
      · simpa using hm0
      · intro j _ hj0
        rw [eval_smul, smul_eq_mul, eval_natCast_ringChoose_X_rat,
          Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0), Nat.cast_zero, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
    | succ t ih =>
      intro hm
      have ha_le : ∀ h ≤ t, a h = 0 :=
        ih (Nat.le_of_succ_le ht) fun m hm' ↦ hm m (Nat.le_succ_of_le hm')
      have hmt := hm (t + 1) le_rfl
      rw [eval_finsetSum, Finset.sum_eq_single (t + 1)] at hmt
      · rw [eval_smul, smul_eq_mul, eval_natCast_ringChoose_X_rat, Nat.choose_self, Nat.cast_one,
          mul_one] at hmt
        intro h hh
        rcases lt_or_eq_of_le hh with hlt | rfl
        · exact ha_le h (Nat.lt_succ_iff.mp hlt)
        · exact hmt
      · intro j _ hjt
        rw [eval_smul, smul_eq_mul, eval_natCast_ringChoose_X_rat]
        rcases lt_or_gt_of_ne hjt with hlt | hgt
        · rw [ha_le j (Nat.lt_succ_iff.mp hlt), zero_mul]
        · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)) hnot

/-- For any rational polynomial `p : ℚ[X]` and `t : ℕ`, the binomial basis coordinates
`(TauCeti.binomialPolynomialBasis ℚ).repr p h` vanish for all `h ≤ t` if and only if
`p.eval (m : ℚ) = 0` for all `m ≤ t`. -/
theorem forall_le_binomialPolynomialBasis_repr_eq_zero_iff (p : ℚ[X]) (t : ℕ) :
    (∀ h ≤ t, (TauCeti.binomialPolynomialBasis ℚ).repr p h = 0) ↔
      ∀ m ≤ t, p.eval (m : ℚ) = 0 := by
  have hdeg : p.degree ≤ (max p.natDegree t : ℕ) :=
    degree_le_natDegree.trans (Nat.cast_le.mpr (le_max_left p.natDegree t))
  have hp := eq_sum_range_binomialPolynomialBasis_repr_of_degree_le hdeg
  have hiff := forall_le_eq_zero_iff_forall_eval_natCast_eq_zero
    ((TauCeti.binomialPolynomialBasis ℚ).repr p) (le_max_right p.natDegree t)
  rw [← hp] at hiff
  exact hiff

end Papers.arxiv_2410_16758
