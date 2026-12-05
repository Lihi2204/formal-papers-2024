module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.PermutationPolynomial.CompositionalInverse
public import Papers.arxiv_2407_12688.CubicClasses

import Mathlib.GroupTheory.OrderOfElement

/-!
# Compositional Inverses and Explicit Cubic Adjugate Tables

This module formalizes Section 4.1 (Proposition 4.1, the explicit cubic compositional inverse
formula, and Table 1) of Sartaj Ul Hasan and Ramandeep Kaur, *Some new classes of permutation
polynomials and their compositional inverses* (`arXiv:2407.12688`,
`main.tex`, lines 556–615):

1. **Local-method compositional inverses on `GaloisField p (n * m)`
   (`exists_pos_localMethodInvExp_galoisField`,
   `isCompositionalInverse_localMethodInvPoly_galoisField`)**: specialization of Wu–Yuan's
   compositional inverse theorem and exponent existence to `GaloisField p (n * m)` over
   `baseField p m (n * m)`, together with a concrete counterexample
   (`exists_counterexample_prop41_common_scalar`) showing that replacing per-coordinate factors
   $a_i^{-q s_i}$ with a single common scalar $a^{-q s_i}$ fails to invert `permPolyF5 2 1 3 a`
   over `GaloisField 2 3`.
2. **Closed-form cubic adjugates and explicit compositional inverse (`cubicAdjD1`,
   `cubicAdjD1_eq_adjugate`, `cubicAdjD2LastRow`, `cubicAdjD2LastRow_eq_adjugate`,
   `cubicExplicitInvPoly`, `cubicExplicitInvPoly_eq_localMethodInvPoly`,
   `isCompositionalInverse_cubicExplicitInvPoly`)**: explicit formulas for the $3 \times 3$
   adjugate of $D_1$ and the last row of $\mathrm{adj}(D_2)$, identification with
   `FiniteField.localMethodInvPoly` via Cramer's rule, and the resulting cubic inverse theorem.
3. **Explicit adjugate entries for $f_1, \dots, f_6$, Table 1 verification, and counterexamples
   (`cubicAdjD1_f1`–`cubicAdjD1_f6`, `cubicAdjD2LastRow_f1`–`cubicAdjD2LastRow_f6`,
   `exists_counterexample_table1_col1`, `exists_counterexample_table1_column_shift`,
   `isCompositionalInverse_permPolyF1`–`isCompositionalInverse_permPolyF6`)**: exact evaluation
   of all 12 adjugate entries for each class $f_1, \dots, f_6$, proving that Table 1 columns
   $2, 3, 4, 5, 6$ correspond to $f_5, f_6, f_2, f_3, f_4$ respectively (with concrete
   counterexamples to the unshifted column assignment over `GaloisField 5 3` and to the two
   misprinted entries $a_{31}, a_{32}$ in column 1 over `GaloisField 2 3`), and exporting the
   explicit compositional inverse theorems for all six classes.

## Main declarations

* `Papers.arxiv_2407_12688.exists_pos_localMethodInvExp_galoisField`,
  `Papers.arxiv_2407_12688.isCompositionalInverse_localMethodInvPoly_galoisField`,
  `Papers.arxiv_2407_12688.commonScalarLocalMethodInvPoly`,
  `Papers.arxiv_2407_12688.exists_counterexample_prop41_common_scalar`.
* `Papers.arxiv_2407_12688.cubicAdjD1`, `Papers.arxiv_2407_12688.cubicAdjD1_eq_adjugate`,
  `Papers.arxiv_2407_12688.cubicAdjD1_of_mem_cubicUnitCircle`,
  `Papers.arxiv_2407_12688.cubicAdjD2LastRow`,
  `Papers.arxiv_2407_12688.cubicAdjD2LastRow_eq_adjugate`,
  `Papers.arxiv_2407_12688.cubicExplicitInvPoly`,
  `Papers.arxiv_2407_12688.cubicExplicitInvPoly_eq_localMethodInvPoly`,
  `Papers.arxiv_2407_12688.isCompositionalInverse_cubicExplicitInvPoly`.
* `Papers.arxiv_2407_12688.cubicAdjD1_f1`–`Papers.arxiv_2407_12688.cubicAdjD1_f6`,
  `Papers.arxiv_2407_12688.cubicAdjD2LastRow_f1`–
  `Papers.arxiv_2407_12688.cubicAdjD2LastRow_f6`,
  `Papers.arxiv_2407_12688.exists_counterexample_table1_col1`,
  `Papers.arxiv_2407_12688.exists_counterexample_table1_column_shift`,
  `Papers.arxiv_2407_12688.isCompositionalInverse_permPolyF1`–
  `Papers.arxiv_2407_12688.isCompositionalInverse_permPolyF6`.

## Source correspondence

* `main.tex` (`\label{S41}`, lines 556–615):
  * Proposition 4.1 (`\label{L41}`, lines 563–569):
    `exists_pos_localMethodInvExp_galoisField`,
    `isCompositionalInverse_localMethodInvPoly_galoisField`,
    `commonScalarLocalMethodInvPoly`, `exists_counterexample_prop41_common_scalar`.
  * Cubic explicit inverse display (lines 571–577): `cubicAdjD1`, `cubicAdjD1_eq_adjugate`,
    `cubicAdjD2LastRow`, `cubicAdjD2LastRow_eq_adjugate`, `cubicExplicitInvPoly`,
    `cubicExplicitInvPoly_eq_localMethodInvPoly`, `isCompositionalInverse_cubicExplicitInvPoly`,
    `isCompositionalInverse_permPolyF1`–`isCompositionalInverse_permPolyF6`.
  * Table 1 (`\label{T1}`, lines 581–614): `cubicAdjD1_f1`–`cubicAdjD1_f6`,
    `cubicAdjD2LastRow_f1`–`cubicAdjD2LastRow_f6`, `exists_counterexample_table1_col1`,
    `exists_counterexample_table1_column_shift`.

## Formalization Notes

* Proposition 4.1 and the cubic inverse display (`main.tex` lines 568, 574) omit the coordinate
  subscript $i$ on $a_i^{-q s_i}$ (`exists_counterexample_prop41_common_scalar`).
* Table 1 (`main.tex` lines 587–612) shifts columns $2, 3, 4, 5, 6$ to $f_5, f_6, f_2, f_3, f_4$
  (`exists_counterexample_table1_column_shift`) and misprints entries $a_{31}, a_{32}$ in column 1
  (`exists_counterexample_table1_col1`).
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

/-! ### 1. Local-Method Compositional Inverse on `GaloisField p (n * m)` -/

section LocalMethodInverseGaloisField

/-- For a prime $p$, $0 < m$, and positive exponents $\mathrm{exps}_i > 0$ whose product is
coprime to $p^m - 1$, there exist positive integers $r_i, t_i > 0$ satisfying
$\mathrm{exps}_i r_i \equiv 1 + t_i (p^m - 1) \pmod{(p^m)^n - 1}$ for every $i \in \mathrm{Fin}\,n$.
-/
theorem exists_pos_localMethodInvExp_galoisField {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    {exps : Fin n → ℕ} (hexps : ∀ i : Fin n, 0 < exps i)
    (hcop : (∏ i : Fin n, exps i).Coprime (p ^ m - 1)) :
    ∃ r t : Fin n → ℕ, ∀ i : Fin n,
      0 < r i ∧ 0 < t i ∧ exps i * r i ≡ 1 + t i * (p ^ m - 1) [MOD (p ^ m) ^ n - 1] := by
  have hq : 1 < p ^ m := one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne'
  have hcop_i : ∀ i : Fin n, (exps i).Coprime (p ^ m - 1) := fun i ↦
    (Nat.coprime_prod_left_iff.mp hcop) i (Finset.mem_univ i)
  choose r t hr ht hmod using fun i : Fin n ↦
    FiniteField.exists_pos_localMethodInvExp n hq (hexps i) (hcop_i i)
  exact ⟨r, t, fun i ↦ ⟨hr i, ht i, hmod i⟩⟩

/-- **Wu–Yuan compositional inverse on `GaloisField p (n * m)`**: for $0 < m$, $1 < n$, norm-one
twist parameters $a_i \in \mu_{\sum_{k = 0}^{n - 1} (p^m)^k}$, weights $u_i$, and positive
exponents $\mathrm{exps}_i > 0$, if `FiniteField.localMethodPoly (p ^ m) n a u exps` is a
permutation polynomial and $r_i > 0$, $t_i \in \mathbb{N}$ satisfy
$\mathrm{exps}_i r_i \equiv 1 + t_i (p^m - 1) \pmod{(p^m)^n - 1}$, then
`FiniteField.localMethodInvPoly (p ^ m) n a u exps r t` is its compositional inverse. -/
theorem isCompositionalInverse_localMethodInvPoly_galoisField {p m n : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hn : 1 < n)
    {a u : Fin n → GaloisField p (n * m)} {exps r t : Fin n → ℕ}
    (ha : ∀ i : Fin n,
      a i ∈ unitCircle (GaloisField p (n * m)) (∑ k ∈ Finset.range n, (p ^ m) ^ k))
    (hexps : ∀ i : Fin n, 0 < exps i)
    (hf : (FiniteField.localMethodPoly (p ^ m) n a u exps).IsPermutation)
    (hrt : ∀ i : Fin n,
      0 < r i ∧ exps i * r i ≡ 1 + t i * (p ^ m - 1) [MOD (p ^ m) ^ n - 1]) :
    FiniteField.IsCompositionalInverse
      (FiniteField.localMethodPoly (p ^ m) n a u exps)
      (FiniteField.localMethodInvPoly (p ^ m) n a u exps r t) := by
  have hnm : 0 < n * m := Nat.mul_pos (zero_lt_one.trans hn) hm
  have hdvd : m ∣ n * m := dvd_mul_left m n
  have hcard : Nat.card (baseField p m (n * m)) = p ^ m := natCard_baseField hnm hdvd
  have hdim : Module.finrank (baseField p m (n * m)) (GaloisField p (n * m)) = n := by
    rw [finrank_baseField hm hnm hdvd, Nat.mul_div_cancel n hm]
  intro x
  exact FiniteField.eval_localMethodInvPoly_eval_of_eq hcard hdim hn
    (fun i ↦ mem_unitCircle.mp (ha i)) hexps hf hrt x

/-- Variant of `FiniteField.localMethodInvPoly` using a single common scalar $a_0^{-q t_i}$ in
every summand rather than the per-coordinate twist factor $a_i^{-q t_i}$. -/
noncomputable def commonScalarLocalMethodInvPoly {E : Type*} [Field E] (q n : ℕ) [NeZero n]
    (a₀ : E) (a u : Fin n → E) (exps r t : Fin n → ℕ) : E[X] :=
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  let D1inv := (FiniteField.localMethodD1 q n a u exps)⁻¹
  let D2inv := (FiniteField.localMethodD2 q n a)⁻¹
  ∑ i : Fin n,
    C (D2inv lastIdx i * (a₀⁻¹) ^ (q * t i)) *
      (∑ j : Fin n, C (D1inv i j) * X ^ (q ^ (j : ℕ))) ^ (r i)

/-- Definitional unfolding of `commonScalarLocalMethodInvPoly`. -/
theorem commonScalarLocalMethodInvPoly_def {E : Type*} [Field E] (q n : ℕ) [NeZero n]
    (a₀ : E) (a u : Fin n → E) (exps r t : Fin n → ℕ) :
    commonScalarLocalMethodInvPoly q n a₀ a u exps r t =
      let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
      let D1inv := (FiniteField.localMethodD1 q n a u exps)⁻¹
      let D2inv := (FiniteField.localMethodD2 q n a)⁻¹
      ∑ i : Fin n,
        C (D2inv lastIdx i * (a₀⁻¹) ^ (q * t i)) *
          (∑ j : Fin n, C (D1inv i j) * X ^ (q ^ (j : ℕ))) ^ (r i) := by
  rfl

/-- Evaluating `commonScalarLocalMethodInvPoly` at $x \in E$. -/
@[simp, grind =]
theorem eval_commonScalarLocalMethodInvPoly {E : Type*} [Field E] (q n : ℕ) [NeZero n]
    (a₀ : E) (a u : Fin n → E) (exps r t : Fin n → ℕ) (x : E) :
    (commonScalarLocalMethodInvPoly q n a₀ a u exps r t).eval x =
      ∑ i : Fin n,
        ((FiniteField.localMethodD2 q n a)⁻¹ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ i *
          (a₀⁻¹) ^ (q * t i)) *
          (∑ j : Fin n, (FiniteField.localMethodD1 q n a u exps)⁻¹ i j * x ^ (q ^ (j : ℕ))) ^
            (r i) := by
  rw [commonScalarLocalMethodInvPoly_def, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_X_pow]

private lemma galoisField_two_three_cubic_helpers {a : GaloisField 2 (3 * 1)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * 1)) ((2 ^ 1) ^ 2 + 2 ^ 1 + 1)) (ha1 : a ≠ 1) :
    a ^ 7 = 1 ∧ 1 + a + a ^ 2 + a ^ 3 + a ^ 4 + a ^ 5 + a ^ 6 = 0 ∧
      (FiniteField.localMethodD1 (2 ^ 1) 3 ![a, a ^ 2, 1] 1 ![1, 1, 3]).det = a ∧
      (FiniteField.localMethodD2 (2 ^ 1) 3 ![a, a ^ 2, 1]).det = a ^ 6 ∧
      (permPolyF5 2 1 3 a).IsPermutation := by
  have h2 : (2 : GaloisField 2 (3 * 1)) = 0 := CharP.cast_eq_zero _ 2
  have ha7 : a ^ 7 = 1 := by simpa using mem_unitCircle.mp ha
  have hsum : 1 + a + a ^ 2 + a ^ 3 + a ^ 4 + a ^ 5 + a ^ 6 = 0 := by
    have hmul : (a - 1) * (1 + a + a ^ 2 + a ^ 3 + a ^ 4 + a ^ 5 + a ^ 6) = 0 := by
      linear_combination ha7
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha1)
  have hdet1 : (FiniteField.localMethodD1 (2 ^ 1) 3 ![a, a ^ 2, 1] 1 ![1, 1, 3]).det = a := by
    rw [det_cubicD1]; norm_num
    linear_combination (a ^ 7 - a ^ 5 - a ^ 3 + 1) * ha7 + hsum -
      (a ^ 5 + a ^ 3 + a ^ 2 + a) * h2
  have hdet2 : (FiniteField.localMethodD2 (2 ^ 1) 3 ![a, a ^ 2, 1]).det = a ^ 6 := by
    rw [det_cubicD2]; norm_num
    linear_combination (a ^ 4 - a ^ 3 - 1) * ha7 + hsum - (a ^ 6 + a ^ 3 + a + 1) * h2
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have hperm : (permPolyF5 2 1 3 a).IsPermutation := by
    rw [permPolyF5_eq_localMethodPoly (by decide : 0 < 1),
      isPermutation_cubicLocalMethod_iff (by decide : 0 < 1) (by decide : 0 < 3) ha
        (pow_mem_unitCircle ha 2)]
    exact ⟨by decide, hdet1.symm ▸ ha0, hdet2.symm ▸ pow_ne_zero 6 ha0⟩
  exact ⟨ha7, hsum, hdet1, hdet2, hperm⟩

/-- Concrete counterexample over `GaloisField 2 3` ($q = 2$, $n = 3$, $s = 3$) showing that
replacing the per-coordinate twist factors $a_i^{-q t_i}$ in the local-method inverse formula with
a single common scalar $a^{-q t_i}$ fails to produce a compositional inverse of `permPolyF5 2 1 3 a`
even for positive exponents $r, t$ satisfying every modular congruence. -/
theorem exists_counterexample_prop41_common_scalar :
    ∃ (a : GaloisField 2 (3 * 1)) (r t : Fin 3 → ℕ),
      a ∈ unitCircle (GaloisField 2 (3 * 1)) ((2 ^ 1) ^ 2 + 2 ^ 1 + 1) ∧ a ≠ 1 ∧
      (permPolyF5 2 1 3 a).IsPermutation ∧
      (∀ i : Fin 3, 0 < r i ∧ 0 < t i ∧
        (![1, 1, 3] : Fin 3 → ℕ) i * r i ≡ 1 + t i * (2 ^ 1 - 1) [MOD (2 ^ 1) ^ 3 - 1]) ∧
      ¬ FiniteField.IsCompositionalInverse (permPolyF5 2 1 3 a)
        (commonScalarLocalMethodInvPoly (2 ^ 1) 3 a ![a, a ^ 2, 1] 1 ![1, 1, 3] r t) := by
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 (by decide : 0 < 1)
  obtain ⟨ha7, hsum, hdet1, _, hperm⟩ := galoisField_two_three_cubic_helpers ha ha1
  have h2 : (2 : GaloisField 2 (3 * 1)) = 0 := CharP.cast_eq_zero _ 2
  have hsq_add : ∀ u v : GaloisField 2 (3 * 1), (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ by
    linear_combination u * v * h2
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  let r : Fin 3 → ℕ := ![2, 2, 3]
  let t : Fin 3 → ℕ := ![1, 1, 1]
  have hrt : ∀ i : Fin 3, 0 < r i ∧ 0 < t i ∧
      (![1, 1, 3] : Fin 3 → ℕ) i * r i ≡ 1 + t i * (2 ^ 1 - 1) [MOD (2 ^ 1) ^ 3 - 1] := by
    intro i; fin_cases i <;> decide
  refine ⟨a, r, t, ha, ha1, hperm, hrt, fun hinv ↦ ?_⟩
  let x : GaloisField 2 (3 * 1) := a ^ 3 + a ^ 2
  have hx0 : x ≠ 0 := by
    intro hx
    have hfac : a ^ 2 * (a - 1) = 0 := by linear_combination hx - a ^ 2 * h2
    exact ha1 (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 ha0)))
  have hx2 : x ^ 2 = a ^ 6 + a ^ 4 := by
    change (a ^ 3 + a ^ 2) ^ 2 = a ^ 6 + a ^ 4
    rw [hsq_add]; ring
  have hx4 : x ^ 4 = a ^ 5 + a := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (a ^ 6 + a ^ 4) ^ 2 := by rw [hx2]
      _ = (a ^ 6) ^ 2 + (a ^ 4) ^ 2 := hsq_add _ _
      _ = a ^ 5 + a := by linear_combination (a ^ 5 + a) * ha7
  have hfx : (permPolyF5 2 1 3 a).eval x = 1 := by
    have htr : (relTracePoly (GaloisField 2 (3 * 1)) 2 1 (3 * 1)).eval x = 1 := by
      rw [relTracePoly_three_mul _ 2 (by decide : 0 < 1)]
      simp only [eval_add, eval_X, eval_pow]
      norm_num
      rw [hx2, hx4]
      dsimp only [x]
      linear_combination hsum - h2
    have ha8 : a ^ 8 = a := by
      calc a ^ 8 = a ^ 7 * a := by ring
        _ = 1 * a := by rw [ha7]
        _ = a := one_mul a
    have ha12 : a ^ 12 = a ^ 5 := by
      calc a ^ 12 = a ^ 7 * a ^ 5 := by ring
        _ = 1 * a ^ 5 := by rw [ha7]
        _ = a ^ 5 := one_mul _
    have ha13 : a ^ 13 = a ^ 6 := by
      calc a ^ 13 = a ^ 7 * a ^ 6 := by ring
        _ = 1 * a ^ 6 := by rw [ha7]
        _ = a ^ 6 := one_mul _
    have h2mul : ∀ z : GaloisField 2 (3 * 1), 2 * z = 0 := fun z ↦ by
      rw [h2, zero_mul]
    rw [eval_permPolyF5, htr, one_pow, eval_linPartF5]
    norm_num
    rw [hx2, hx4]
    dsimp only [x]
    have hid :
        2 * (a ^ 5 + a) + (a + a ^ 2) * (a ^ 6 + a ^ 4) + (a ^ 5 + a ^ 10) * (a ^ 3 + a ^ 2) =
          2 * a ^ 5 + 2 * a + 2 * a ^ 7 + 2 * a ^ 8 + a ^ 5 + a ^ 6 + a ^ 12 + a ^ 13 := by
      ring
    rw [hid, ha7, ha8, ha12, ha13]
    have hid2 :
        2 * a ^ 5 + 2 * a + 2 * 1 + 2 * a + a ^ 5 + a ^ 6 + a ^ 5 + a ^ 6 =
          2 * (a ^ 5 + 2 * a + 1 + a ^ 5 + a ^ 6) := by
      ring
    have hlhs : 2 * a ^ 5 + 2 * a + 2 * 1 + 2 * a + a ^ 5 + a ^ 6 + a ^ 5 + a ^ 6 = 0 := by
      rw [hid2, h2mul]
    rw [hlhs]
  let D1 := FiniteField.localMethodD1 (2 ^ 1) 3 ![a, a ^ 2, 1] 1 ![1, 1, 3]
  have hD1_mul : D1.mulVec ![0, 0, 1] = fun _ : Fin 3 ↦ (1 : GaloisField 2 (3 * 1)) := by
    ext j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [D1, FiniteField.localMethodD1_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Pi.one_apply, ite_self, one_pow, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add, mul_one]
  have hD1_unit : IsUnit D1.det := isUnit_iff_ne_zero.mpr (hdet1.symm ▸ ha0)
  have hD1inv_one : D1⁻¹.mulVec (fun _ : Fin 3 ↦ (1 : GaloisField 2 (3 * 1))) = ![0, 0, 1] := by
    rw [← hD1_mul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD1_unit, Matrix.one_mulVec]
  have hinner : ∀ i : Fin 3,
      ∑ j : Fin 3, D1⁻¹ i j = (![0, 0, 1] : Fin 3 → GaloisField 2 (3 * 1)) i := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hD1inv_one i
  have htrue :
      (FiniteField.localMethodInvPoly (2 ^ 1) 3 ![a, a ^ 2, 1] 1 ![1, 1, 3] r t).eval 1 = x := by
    have hcomp := isCompositionalInverse_localMethodInvPoly_galoisField (p := 2) (m := 1) (n := 3)
      (by decide : 0 < 1) (by decide : 1 < 3)
      (a := ![a, a ^ 2, 1]) (u := 1) (exps := ![1, 1, 3])
      (fun i ↦ by
        have hsum3 : ∑ k ∈ Finset.range 3, (2 ^ 1) ^ k = (2 ^ 1) ^ 2 + 2 ^ 1 + 1 := by decide
        rw [hsum3]; fin_cases i
        · exact ha
        · exact pow_mem_unitCircle ha 2
        · exact one_mem_unitCircle _)
      (fun i ↦ by fin_cases i <;> decide)
      (by rwa [← permPolyF5_eq_localMethodPoly (by decide : 0 < 1)])
      (fun i ↦ ⟨(hrt i).1, (hrt i).2.2⟩)
    simpa only [← permPolyF5_eq_localMethodPoly (by decide : 0 < 1), hfx] using hcomp x
  have hD2inv : (FiniteField.localMethodD2 (2 ^ 1) 3 ![a, a ^ 2, 1])⁻¹ 2 2 = x := by
    rw [FiniteField.eval_localMethodInvPoly, Fin.sum_univ_three] at htrue
    simp only [one_pow, mul_one] at htrue
    change ((FiniteField.localMethodD2 (2 ^ 1) 3 ![a, a ^ 2, 1])⁻¹ 2 0 * (a⁻¹) ^ 2) *
        (∑ j : Fin 3, D1⁻¹ 0 j) ^ 2 +
      ((FiniteField.localMethodD2 (2 ^ 1) 3 ![a, a ^ 2, 1])⁻¹ 2 1 * ((a ^ 2)⁻¹) ^ 2) *
        (∑ j : Fin 3, D1⁻¹ 1 j) ^ 2 +
      ((FiniteField.localMethodD2 (2 ^ 1) 3 ![a, a ^ 2, 1])⁻¹ 2 2 * (1⁻¹) ^ 2) *
        (∑ j : Fin 3, D1⁻¹ 2 j) ^ 3 = x at htrue
    simpa only [hinner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, inv_one, one_pow, mul_one, zero_pow two_ne_zero,
      mul_zero, zero_add] using htrue
  have hbad := hinv x
  rw [hfx, eval_commonScalarLocalMethodInvPoly, Fin.sum_univ_three] at hbad
  simp only [one_pow, mul_one] at hbad
  change ((FiniteField.localMethodD2 (2 ^ 1) 3 ![a, a ^ 2, 1])⁻¹ 2 0 * (a⁻¹) ^ 2) *
      (∑ j : Fin 3, D1⁻¹ 0 j) ^ 2 +
    ((FiniteField.localMethodD2 (2 ^ 1) 3 ![a, a ^ 2, 1])⁻¹ 2 1 * (a⁻¹) ^ 2) *
      (∑ j : Fin 3, D1⁻¹ 1 j) ^ 2 +
    ((FiniteField.localMethodD2 (2 ^ 1) 3 ![a, a ^ 2, 1])⁻¹ 2 2 * (a⁻¹) ^ 2) *
      (∑ j : Fin 3, D1⁻¹ 2 j) ^ 3 = x at hbad
  simp only [hinner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, zero_pow two_ne_zero, mul_zero, zero_add, one_pow,
    mul_one, hD2inv] at hbad
  have hinv_sq : (a⁻¹) ^ 2 = 1 := mul_left_cancel₀ hx0 (by simpa using hbad)
  have ha2 : a ^ 2 = 1 := by rwa [inv_pow, inv_eq_one] at hinv_sq
  have ha_eq : a = 1 := by
    have h8a : a ^ 8 = a := by calc a ^ 8 = a ^ 7 * a := by ring
      _ = a := by rw [ha7, one_mul]
    have h81 : a ^ 8 = 1 := by calc a ^ 8 = (a ^ 2) ^ 4 := by ring
      _ = 1 := by rw [ha2, one_pow]
    exact h8a.symm.trans h81
  exact ha1 ha_eq

end LocalMethodInverseGaloisField

/-! ### 2. General Cubic Adjugate and Explicit Compositional Inverse -/

section CubicExplicitInverse

/-- Closed-form $3 \times 3$ adjugate matrix of `cubicD1 q a b` over any commutative ring $R$. -/
def cubicAdjD1 {R : Type*} [CommRing R] (q : ℕ) (a b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![b ^ q - b ^ (q + q ^ 2), b ^ (q + q ^ 2) - 1, 1 - b ^ q;
     a ^ (q + q ^ 2) - a ^ q, 1 - a ^ (q + q ^ 2), a ^ q - 1;
     a ^ q * b ^ (q + q ^ 2) - b ^ q * a ^ (q + q ^ 2),
       a ^ (q + q ^ 2) - b ^ (q + q ^ 2), b ^ q - a ^ q]

/-- Definitional unfolding of `cubicAdjD1`. -/
theorem cubicAdjD1_def {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    cubicAdjD1 q a b =
      !![b ^ q - b ^ (q + q ^ 2), b ^ (q + q ^ 2) - 1, 1 - b ^ q;
         a ^ (q + q ^ 2) - a ^ q, 1 - a ^ (q + q ^ 2), a ^ q - 1;
         a ^ q * b ^ (q + q ^ 2) - b ^ q * a ^ (q + q ^ 2),
           a ^ (q + q ^ 2) - b ^ (q + q ^ 2), b ^ q - a ^ q] := by
  rfl

/-- `cubicAdjD1 q a b` equals the matrix adjugate `(cubicD1 q a b).adjugate`. -/
theorem cubicAdjD1_eq_adjugate {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    cubicAdjD1 q a b = (cubicD1 q a b).adjugate := by
  have hIcc0 : (Finset.Icc 1 0 : Finset ℕ) = ∅ := rfl
  have hIcc1 : ∑ j ∈ Finset.Icc 1 1, q ^ j = q := by simp
  have hIcc2 : ∑ j ∈ Finset.Icc 1 2, q ^ j = q + q ^ 2 := by
    rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one]
  ext i j
  rw [cubicAdjD1_def, Matrix.adjugate_apply]
  fin_cases i <;> fin_cases j <;>
    · rw [Matrix.det_fin_three]
      simp only [Matrix.updateRow_apply, cubicD1_apply, hIcc0, hIcc1, hIcc2, Fin.isValue,
        Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.tail_cons,
        Matrix.vecHead, Pi.single_eq_same, Pi.single_eq_of_ne, Finset.sum_empty, pow_zero,
        one_pow, mul_one, one_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
        Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.mod_succ, Nat.zero_mod, ↓reduceIte, ne_eq,
        not_false_eq_true, one_ne_zero, zero_ne_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      ring

/-- Over a field $E$, when $a, b \in \mu_{q^2 + q + 1}$, `cubicAdjD1 q a b` simplifies using
$a^{q + q^2} = a^{-1}$ and $b^{q + q^2} = b^{-1}$. -/
theorem cubicAdjD1_of_mem_cubicUnitCircle {E : Type*} [Field E] {q : ℕ} {a b : E}
    (ha : a ∈ unitCircle E (q ^ 2 + q + 1)) (hb : b ∈ unitCircle E (q ^ 2 + q + 1)) :
    cubicAdjD1 q a b =
      !![b ^ q - b⁻¹, b⁻¹ - 1, 1 - b ^ q;
         a⁻¹ - a ^ q, 1 - a⁻¹, a ^ q - 1;
         a ^ q * b⁻¹ - b ^ q * a⁻¹, a⁻¹ - b⁻¹, b ^ q - a ^ q] := by
  rw [cubicAdjD1_def, ← inv_eq_pow_add_sq ha, ← inv_eq_pow_add_sq hb]

/-- Closed-form last row $(d_{31}, d_{32}, d_{33}) = (1 - b, a - 1, b - a)$ of the adjugate of the
cubic second structure matrix `FiniteField.localMethodD2 q 3 ![a, b, 1]`. -/
def cubicAdjD2LastRow {R : Type*} [Ring R] (a b : R) : Fin 3 → R :=
  ![1 - b, a - 1, b - a]

/-- Definitional unfolding of `cubicAdjD2LastRow`. -/
theorem cubicAdjD2LastRow_def {R : Type*} [Ring R] (a b : R) :
    cubicAdjD2LastRow a b = ![1 - b, a - 1, b - a] := by
  rfl

/-- `cubicAdjD2LastRow a b` equals row $2$ of `(FiniteField.localMethodD2 q 3 ![a, b, 1]).adjugate`.
-/
theorem cubicAdjD2LastRow_eq_adjugate {R : Type*} [CommRing R] (q : ℕ) (a b : R) (j : Fin 3) :
    cubicAdjD2LastRow a b j = (FiniteField.localMethodD2 q 3 ![a, b, 1]).adjugate 2 j := by
  rw [cubicAdjD2LastRow_def, Matrix.adjugate_apply]
  fin_cases j <;>
    · rw [Matrix.det_fin_three]
      simp only [Matrix.updateRow_apply, FiniteField.localMethodD2_apply, Fin.isValue,
        Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, FiniteField.localTraceCoeff_zero,
        FiniteField.localTraceCoeff_one, FiniteField.localTraceCoeff_three_two,
        Nat.succ_eq_add_one, Nat.reduceAdd, Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.mod_succ,
        Nat.zero_mod, Pi.single_eq_same, Pi.single_eq_of_ne, ↓reduceIte, ne_eq,
        not_false_eq_true, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      ring

/-- Explicit cubic compositional inverse polynomial expressed in terms of the closed-form adjugate
entries `cubicAdjD1`, `cubicAdjD2LastRow`, determinants $\det D_1, \det D_2$, and per-coordinate
twist factors $a_i^{-q t_i}$ for $(a_0, a_1, a_2) = (a, b, 1)$. -/
noncomputable def cubicExplicitInvPoly {E : Type*} [Field E] (q : ℕ) (a b : E)
    (r t : Fin 3 → ℕ) : E[X] :=
  let detD1 := (cubicD1 q a b).det
  let detD2 := (FiniteField.localMethodD2 q 3 ![a, b, 1]).det
  ∑ i : Fin 3,
    C ((cubicAdjD2LastRow a b i / detD2) * ((![a, b, 1] i)⁻¹) ^ (q * t i)) *
      (∑ j : Fin 3, C (cubicAdjD1 q a b i j / detD1) * X ^ (q ^ (j : ℕ))) ^ (r i)

/-- Definitional unfolding of `cubicExplicitInvPoly`. -/
theorem cubicExplicitInvPoly_def {E : Type*} [Field E] (q : ℕ) (a b : E) (r t : Fin 3 → ℕ) :
    cubicExplicitInvPoly q a b r t =
      let detD1 := (cubicD1 q a b).det
      let detD2 := (FiniteField.localMethodD2 q 3 ![a, b, 1]).det
      ∑ i : Fin 3,
        C ((cubicAdjD2LastRow a b i / detD2) * ((![a, b, 1] i)⁻¹) ^ (q * t i)) *
          (∑ j : Fin 3, C (cubicAdjD1 q a b i j / detD1) * X ^ (q ^ (j : ℕ))) ^ (r i) := by
  rfl

/-- Evaluating `cubicExplicitInvPoly q a b r t` at $x \in E$. -/
@[simp, grind =]
theorem eval_cubicExplicitInvPoly {E : Type*} [Field E] (q : ℕ) (a b : E)
    (r t : Fin 3 → ℕ) (x : E) :
    (cubicExplicitInvPoly q a b r t).eval x =
      ∑ i : Fin 3,
        ((cubicAdjD2LastRow a b i / (FiniteField.localMethodD2 q 3 ![a, b, 1]).det) *
          ((![a, b, 1] i)⁻¹) ^ (q * t i)) *
          (∑ j : Fin 3,
            (cubicAdjD1 q a b i j / (cubicD1 q a b).det) * x ^ (q ^ (j : ℕ))) ^ (r i) := by
  rw [cubicExplicitInvPoly_def, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_X_pow]

/-- Over any field $E$, `cubicExplicitInvPoly q a b r t` coincides identically with
`FiniteField.localMethodInvPoly q 3 ![a, b, 1] 1 ![1, 1, s] r t`. -/
theorem cubicExplicitInvPoly_eq_localMethodInvPoly {E : Type*} [Field E] (q s : ℕ) (a b : E)
    (r t : Fin 3 → ℕ) :
    cubicExplicitInvPoly q a b r t =
      FiniteField.localMethodInvPoly q 3 ![a, b, 1] 1 ![1, 1, s] r t := by
  rw [cubicExplicitInvPoly_def, FiniteField.localMethodInvPoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hD2 : (FiniteField.localMethodD2 q 3 ![a, b, 1])⁻¹
        ⟨3 - 1, Nat.sub_lt (NeZero.pos 3) zero_lt_one⟩ i =
      cubicAdjD2LastRow a b i / (FiniteField.localMethodD2 q 3 ![a, b, 1]).det := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      cubicAdjD2LastRow_eq_adjugate q a b i, div_eq_inv_mul]
    rfl
  have hD1 : ∀ j : Fin 3, (FiniteField.localMethodD1 q 3 ![a, b, 1] 1 ![1, 1, s])⁻¹ i j =
      cubicAdjD1 q a b i j / (cubicD1 q a b).det := fun j ↦ by
    rw [localMethodD1_cubic_eq, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv', cubicAdjD1_eq_adjugate, div_eq_inv_mul]
  rw [hD2]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hD1 j]

/-- **Explicit cubic compositional inverse theorem**: for $0 < m$, $0 < s$, and
$a, b \in \mu_{q^2 + q + 1} \subseteq \mathbb{F}_{q^3}$ ($q = p^m$), whenever the cubic
local-method polynomial is a permutation polynomial and $r, t : \mathrm{Fin}\,3 \to \mathbb{N}$
satisfy $r_i > 0$ and $m_i r_i \equiv 1 + t_i (q - 1) \pmod{q^3 - 1}$ for $(m_0, m_1, m_2) =
(1, 1, s)$, `cubicExplicitInvPoly (p ^ m) a b r t` is its compositional inverse. -/
theorem isCompositionalInverse_cubicExplicitInvPoly {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) {a b : GaloisField p (3 * m)} {r t : Fin 3 → ℕ}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation)
    (hrt : ∀ i : Fin 3, 0 < r i ∧
      (![1, 1, s] : Fin 3 → ℕ) i * r i ≡ 1 + t i * (p ^ m - 1) [MOD (p ^ m) ^ 3 - 1]) :
    FiniteField.IsCompositionalInverse
      (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      (cubicExplicitInvPoly (p ^ m) a b r t) := by
  have hsum : ∑ k ∈ Finset.range 3, (p ^ m) ^ k = (p ^ m) ^ 2 + p ^ m + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  rw [cubicExplicitInvPoly_eq_localMethodInvPoly (p ^ m) s]
  refine isCompositionalInverse_localMethodInvPoly_galoisField hm (by decide : 1 < 3) ?_ ?_ hf hrt
  · intro i; rw [hsum]; fin_cases i
    · exact ha
    · exact hb
    · exact one_mem_unitCircle _
  · intro i; fin_cases i
    · exact zero_lt_one
    · exact zero_lt_one
    · exact hs

end CubicExplicitInverse

/-! ### 3. Explicit Adjugate Entries for $f_1, \dots, f_6$ and Counterexamples -/

section ExplicitAdjugateTables

private lemma sub_eq_add_of_charTwo {E : Type*} [Field E] [CharP E 2] (x y : E) :
    x - y = x + y := by
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have hneg : -y = y := (eq_neg_of_add_eq_zero_left (by linear_combination y * h2)).symm
  rw [sub_eq_add_neg, hneg]

private lemma pow_sub_eq_mul_inv {E : Type*} [Field E] {a : E} (ha0 : a ≠ 0) {m n : ℕ}
    (h : n ≤ m) : a ^ (m - n) = a ^ m * (a ^ n)⁻¹ := by
  have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
  calc a ^ (m - n) = a ^ (m - n) * (a ^ n * (a ^ n)⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero n ha0), mul_one]
    _ = a ^ m * (a ^ n)⁻¹ := by rw [← mul_assoc, ← pow_add, ← hm]

/-- Closed-form $3 \times 3$ adjugate `cubicAdjD1 q a (a ^ (2 ^ k))` over any field of
characteristic $2$ for $a \in \mu_{q^2 + q + 1}$. -/
theorem cubicAdjD1_f1 {E : Type*} [Field E] [CharP E 2] {q : ℕ} (k : ℕ) {a : E}
    (ha : a ∈ unitCircle E (q ^ 2 + q + 1)) :
    cubicAdjD1 q a (a ^ (2 ^ k)) =
      !![a ^ (2 ^ k * q) + (a ^ (2 ^ k))⁻¹, 1 + (a ^ (2 ^ k))⁻¹, 1 + a ^ (2 ^ k * q);
         a ^ q + a⁻¹, 1 + a⁻¹, 1 + a ^ q;
         a ^ q * (a ^ (2 ^ k))⁻¹ + a ^ (2 ^ k * q) * a⁻¹, (a ^ (2 ^ k))⁻¹ + a⁻¹,
           a ^ (2 ^ k * q) + a ^ q] := by
  rw [cubicAdjD1_of_mem_cubicUnitCircle ha (pow_mem_unitCircle ha (2 ^ k))]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_of_charTwo, ← pow_mul] <;> ring

/-- Closed-form last row of $\mathrm{adj}(D_2)$ for $b = a^{2^k}$ over any field of
characteristic $2$. -/
theorem cubicAdjD2LastRow_f1 {E : Type*} [Field E] [CharP E 2] (k : ℕ) (a : E) :
    cubicAdjD2LastRow a (a ^ (2 ^ k)) = ![1 + a ^ (2 ^ k), 1 + a, a + a ^ (2 ^ k)] := by
  rw [cubicAdjD2LastRow_def]
  ext j
  fin_cases j <;> simp [sub_eq_add_of_charTwo] <;> ring

/-- Closed-form $3 \times 3$ adjugate `cubicAdjD1 q a (a ^ q)` over any field $E$ for $1 \le q$
and $a \in \mu_{q^2 + q + 1}$. -/
theorem cubicAdjD1_f2 {E : Type*} [Field E] {q : ℕ} (hq : 1 ≤ q) {a : E}
    (ha : a ∈ unitCircle E (q ^ 2 + q + 1)) :
    cubicAdjD1 q a (a ^ q) =
      !![a ^ (q ^ 2) - (a ^ q)⁻¹, (a ^ q)⁻¹ - 1, 1 - a ^ (q ^ 2);
         a⁻¹ - a ^ q, 1 - a⁻¹, a ^ q - 1;
         1 - a ^ (q ^ 2 - 1), a⁻¹ - (a ^ q)⁻¹, a ^ (q ^ 2) - a ^ q] := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have h1 : (a ^ q) ^ q = a ^ (q ^ 2) := by rw [← pow_mul, sq]
  have h31 : a ^ q * (a ^ q)⁻¹ - a ^ (q ^ 2) * a⁻¹ = 1 - a ^ (q ^ 2 - 1) := by
    rw [mul_inv_cancel₀ (pow_ne_zero q ha0), pow_sub_eq_mul_inv ha0 hq2, pow_one]
  rw [cubicAdjD1_of_mem_cubicUnitCircle ha (pow_mem_unitCircle ha q)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h31]

/-- Closed-form last row of $\mathrm{adj}(D_2)$ for $b = a^q$. -/
theorem cubicAdjD2LastRow_f2 {R : Type*} [Ring R] (q : ℕ) (a : R) :
    cubicAdjD2LastRow a (a ^ q) = ![1 - a ^ q, a - 1, a ^ q - a] := by
  rfl

/-- Closed-form $3 \times 3$ adjugate `cubicAdjD1 q a (a ^ (2 + q))` over any field $E$ for
$2 \le q$ and $a \in \mu_{q^2 + q + 1}$. -/
theorem cubicAdjD1_f3 {E : Type*} [Field E] {q : ℕ} (hq : 2 ≤ q) {a : E}
    (ha : a ∈ unitCircle E (q ^ 2 + q + 1)) :
    cubicAdjD1 q a (a ^ (2 + q)) =
      !![a ^ (q - 1) - a ^ (q ^ 2 - 1), a ^ (q ^ 2 - 1) - 1, 1 - a ^ (q - 1);
         a⁻¹ - a ^ q, 1 - a⁻¹, a ^ q - 1;
         (a ^ 2)⁻¹ - a ^ (q - 2), a⁻¹ - a ^ (q ^ 2 - 1), a ^ (q - 1) - a ^ q] := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have h1 : a ^ (q ^ 2 + q + 1) = 1 := mem_unitCircle.mp ha
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hbq : (a ^ (2 + q)) ^ q = a ^ (q - 1) := by
    have hexp : (2 + q) * q = (q ^ 2 + q + 1) + (q - 1) := by
      have hqm1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
      nlinarith
    rw [← pow_mul, hexp, pow_add, h1, one_mul]
  have hbinv : (a ^ (2 + q))⁻¹ = a ^ (q ^ 2 - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, show 2 + q + (q ^ 2 - 1) = q ^ 2 + q + 1 by omega, h1]
  have h31_left : a ^ q * a ^ (q ^ 2 - 1) = (a ^ 2)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, ← pow_add, show q + (q ^ 2 - 1) + 2 = q ^ 2 + q + 1 by omega, h1]
  have h31_right : a ^ (q - 1) * a⁻¹ = a ^ (q - 2) := by
    rw [show q - 2 = (q - 1) - 1 by omega, pow_sub_eq_mul_inv ha0 (by omega : 1 ≤ q - 1), pow_one]
  rw [cubicAdjD1_of_mem_cubicUnitCircle ha (pow_mem_unitCircle ha (2 + q))]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hbq, hbinv, h31_left, h31_right]

/-- Closed-form last row of $\mathrm{adj}(D_2)$ for $b = a^{2 + q}$. -/
theorem cubicAdjD2LastRow_f3 {R : Type*} [Ring R] (q : ℕ) (a : R) :
    cubicAdjD2LastRow a (a ^ (2 + q)) = ![1 - a ^ (2 + q), a - 1, a ^ (2 + q) - a] := by
  rfl

/-- Closed-form $3 \times 3$ adjugate `cubicAdjD1 q a (a ^ (2 + q ^ 2))` over any field $E$ for
$1 \le q$ and $a \in \mu_{q^2 + q + 1}$. -/
theorem cubicAdjD1_f4 {E : Type*} [Field E] {q : ℕ} (hq : 1 ≤ q) {a : E}
    (ha : a ∈ unitCircle E (q ^ 2 + q + 1)) :
    cubicAdjD1 q a (a ^ (2 + q ^ 2)) =
      !![a ^ (2 * q + 1) - a ^ (q - 1), a ^ (q - 1) - 1, 1 - a ^ (2 * q + 1);
         a⁻¹ - a ^ q, 1 - a⁻¹, a ^ q - 1;
         a ^ (2 * q - 1) - a ^ (2 * q), a⁻¹ - a ^ (q - 1), a ^ (2 * q + 1) - a ^ q] := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have h1 : a ^ (q ^ 2 + q + 1) = 1 := mem_unitCircle.mp ha
  have hbq : (a ^ (2 + q ^ 2)) ^ q = a ^ (2 * q + 1) := by
    rw [← pow_mul, show (2 + q ^ 2) * q = 2 * q + q ^ 3 by ring, pow_add, pow_cube_eq_self ha,
      ← pow_succ]
  have hbinv : (a ^ (2 + q ^ 2))⁻¹ = a ^ (q - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, show 2 + q ^ 2 + (q - 1) = q ^ 2 + q + 1 by omega, h1]
  have h31_left : a ^ q * a ^ (q - 1) = a ^ (2 * q - 1) := by
    rw [← pow_add, show q + (q - 1) = 2 * q - 1 by omega]
  have h31_right : a ^ (2 * q + 1) * a⁻¹ = a ^ (2 * q) := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
  rw [cubicAdjD1_of_mem_cubicUnitCircle ha (pow_mem_unitCircle ha (2 + q ^ 2))]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hbq, hbinv, h31_left, h31_right]

/-- Closed-form last row of $\mathrm{adj}(D_2)$ for $b = a^{2 + q^2}$. -/
theorem cubicAdjD2LastRow_f4 {R : Type*} [Ring R] (q : ℕ) (a : R) :
    cubicAdjD2LastRow a (a ^ (2 + q ^ 2)) =
      ![1 - a ^ (2 + q ^ 2), a - 1, a ^ (2 + q ^ 2) - a] := by
  rfl

/-- Closed-form $3 \times 3$ adjugate `cubicAdjD1 q a (a ^ 2)` over any field $E$ for $2 \le q$
and $a \in \mu_{q^2 + q + 1}$. -/
theorem cubicAdjD1_f5 {E : Type*} [Field E] {q : ℕ} (hq : 2 ≤ q) {a : E}
    (ha : a ∈ unitCircle E (q ^ 2 + q + 1)) :
    cubicAdjD1 q a (a ^ 2) =
      !![a ^ (2 * q) - (a ^ 2)⁻¹, (a ^ 2)⁻¹ - 1, 1 - a ^ (2 * q);
         a⁻¹ - a ^ q, 1 - a⁻¹, a ^ q - 1;
         a ^ (q - 2) - a ^ (2 * q - 1), a⁻¹ - (a ^ 2)⁻¹, a ^ (2 * q) - a ^ q] := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have hbq : (a ^ 2) ^ q = a ^ (2 * q) := (pow_mul a 2 q).symm
  have h31_left : a ^ q * (a ^ 2)⁻¹ = a ^ (q - 2) := (pow_sub_eq_mul_inv ha0 hq).symm
  have h31_right : a ^ (2 * q) * a⁻¹ = a ^ (2 * q - 1) := by
    rw [pow_sub_eq_mul_inv ha0 (by omega : 1 ≤ 2 * q), pow_one]
  rw [cubicAdjD1_of_mem_cubicUnitCircle ha (pow_mem_unitCircle ha 2)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hbq, h31_left, h31_right]

/-- Closed-form last row of $\mathrm{adj}(D_2)$ for $b = a^2$. -/
theorem cubicAdjD2LastRow_f5 {R : Type*} [Ring R] (a : R) :
    cubicAdjD2LastRow a (a ^ 2) = ![1 - a ^ 2, a - 1, a ^ 2 - a] := by
  rfl

/-- Closed-form $3 \times 3$ adjugate `cubicAdjD1 q a (a ^ (q + q ^ 2))` over any field $E$ for
$a \in \mu_{q^2 + q + 1}$. -/
theorem cubicAdjD1_f6 {E : Type*} [Field E] {q : ℕ} {a : E}
    (ha : a ∈ unitCircle E (q ^ 2 + q + 1)) :
    cubicAdjD1 q a (a ^ (q + q ^ 2)) =
      !![(a ^ q)⁻¹ - a, a - 1, 1 - (a ^ q)⁻¹;
         a⁻¹ - a ^ q, 1 - a⁻¹, a ^ q - 1;
         (a ^ (q ^ 2))⁻¹ - a ^ (q ^ 2), a⁻¹ - a, (a ^ q)⁻¹ - a ^ q] := by
  have h1 : a ^ (q ^ 2 + q + 1) = 1 := mem_unitCircle.mp ha
  have hb : a ^ (q + q ^ 2) = a⁻¹ := (inv_eq_pow_add_sq ha).symm
  have hbq : (a ^ (q + q ^ 2)) ^ q = (a ^ q)⁻¹ := by rw [hb, inv_pow]
  have hbinv : (a ^ (q + q ^ 2))⁻¹ = a := by rw [hb, inv_inv]
  have h31_left : a ^ q * a = (a ^ (q ^ 2))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, ← pow_add, show q + 1 + q ^ 2 = q ^ 2 + q + 1 by ring, h1]
  have h31_right : (a ^ q)⁻¹ * a⁻¹ = a ^ (q ^ 2) := by
    rw [← mul_inv, ← pow_succ]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, show q + 1 + q ^ 2 = q ^ 2 + q + 1 by ring, h1]
  rw [cubicAdjD1_of_mem_cubicUnitCircle ha (pow_mem_unitCircle ha (q + q ^ 2))]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hbq, hbinv, h31_left, h31_right]

/-- Closed-form last row of $\mathrm{adj}(D_2)$ for $b = a^{q + q^2} = a^{-1}$ over any field $E$
with $a \in \mu_{q^2 + q + 1}$. -/
theorem cubicAdjD2LastRow_f6 {E : Type*} [Field E] {q : ℕ} {a : E}
    (ha : a ∈ unitCircle E (q ^ 2 + q + 1)) :
    cubicAdjD2LastRow a (a ^ (q + q ^ 2)) = ![1 - a⁻¹, a - 1, a⁻¹ - a] := by
  rw [cubicAdjD2LastRow_def, ← inv_eq_pow_add_sq ha]

/-- Concrete counterexample over `GaloisField 2 3` ($m = 1, k = 1, s = 3$) showing that for a
permutation polynomial `permPolyF1 1 1 3 a`, the true adjugate entries $a_{31}$ and $a_{32}$ of
`cubicD1 (2 ^ 1) a (a ^ (2 ^ 1))` differ from $a^{q - 2^k} + a^{2^k - 1}$ and
$a^{(2^k + 1) q} + a^{-1}$. -/
theorem exists_counterexample_table1_col1 :
    ∃ a : GaloisField 2 (3 * 1),
      a ∈ unitCircle (GaloisField 2 (3 * 1)) ((2 ^ 1) ^ 2 + 2 ^ 1 + 1) ∧ a ≠ 1 ∧
      (permPolyF1 1 1 3 a).IsPermutation ∧
      cubicAdjD1 (2 ^ 1) a (a ^ (2 ^ 1)) 2 0 ≠
        a ^ (2 ^ 1 - 2 ^ 1) + a ^ (2 ^ 1 - 1) ∧
      cubicAdjD1 (2 ^ 1) a (a ^ (2 ^ 1)) 2 1 ≠
        a ^ ((2 ^ 1 + 1) * 2 ^ 1) + a⁻¹ := by
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 (by decide : 0 < 1)
  obtain ⟨ha7, _, _, _, hperm5⟩ := galoisField_two_three_cubic_helpers ha ha1
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have h2 : (2 : GaloisField 2 (3 * 1)) = 0 := CharP.cast_eq_zero _ 2
  have hperm1 : (permPolyF1 1 1 3 a).IsPermutation := by
    rw [permPolyF1_eq_localMethodPoly (by decide : 0 < 1)]
    have hperm5' :
        (FiniteField.localMethodPoly (2 ^ 1) 3 ![a, a ^ 2, 1] 1 ![1, 1, 3]).IsPermutation := by
      rwa [← permPolyF5_eq_localMethodPoly (by decide : 0 < 1)]
    simpa only [pow_one] using hperm5'
  have h31 : cubicAdjD1 (2 ^ 1) a (a ^ (2 ^ 1)) 2 0 ≠
      a ^ (2 ^ 1 - 2 ^ 1) + a ^ (2 ^ 1 - 1) := by
    rw [cubicAdjD1_f1 1 ha]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
    intro heq
    have hmul : a ^ 2 * (a ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 ha0)
    have hpow : a ^ 4 * a⁻¹ = a ^ 3 := by
      calc a ^ 4 * a⁻¹ = a ^ 3 * (a * a⁻¹) := by ring
        _ = a ^ 3 * 1 := by rw [mul_inv_cancel₀ ha0]
        _ = a ^ 3 := mul_one _
    rw [hmul, hpow] at heq
    have heq0 : a ^ 3 + a = 0 := by
      calc a ^ 3 + a = (1 + a ^ 3) - (1 + a) + 2 * a := by ring
        _ = (1 + a ^ 3) - (1 + a) := by rw [h2, zero_mul, add_zero]
        _ = 0 := sub_eq_zero.mpr heq
    have ha3_eq : a ^ 3 = a := by linear_combination heq0 - a * h2
    have ha4_eq : a ^ 4 = a ^ 2 := by
      calc a ^ 4 = a ^ 3 * a := by ring
        _ = a * a := by rw [ha3_eq]
        _ = a ^ 2 := by ring
    have ha6_eq : a ^ 6 = a ^ 2 := by
      calc a ^ 6 = a ^ 4 * a ^ 2 := by ring
        _ = a ^ 2 * a ^ 2 := by rw [ha4_eq]
        _ = a ^ 4 := by ring
        _ = a ^ 2 := ha4_eq
    have ha7_eq : a ^ 7 = a ^ 3 := by
      calc a ^ 7 = a ^ 6 * a := by ring
        _ = a ^ 2 * a := by rw [ha6_eq]
        _ = a ^ 3 := by ring
    have ha3_one : a ^ 3 = 1 := ha7_eq.symm.trans ha7
    have ha_one : a = 1 := ha3_eq.symm.trans ha3_one
    exact ha1 ha_one
  have h32 : cubicAdjD1 (2 ^ 1) a (a ^ (2 ^ 1)) 2 1 ≠
      a ^ ((2 ^ 1 + 1) * 2 ^ 1) + a⁻¹ := by
    rw [cubicAdjD1_f1 1 ha]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
    intro heq
    have ha6 : a ^ 6 = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ha7])
    rw [ha6] at heq
    have ha2 : a ^ 2 = a := inv_injective heq
    have ha_eq : a = 1 := mul_right_cancel₀ ha0 (by simpa [sq] using ha2)
    exact ha1 ha_eq
  exact ⟨a, ha, ha1, hperm1, h31, h32⟩

/-- Primality fact for `5` used by the `GaloisField 5 3` column-shift counterexample. -/
local instance instFactPrimeFiveCompInvPaper : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma galoisField_five_three_no_sqrt_neg_three (z : GaloisField 5 (3 * 1)) :
    z ^ 2 ≠ -3 := by
  intro hz
  have h5 : (5 : GaloisField 5 (3 * 1)) = 0 := CharP.cast_eq_zero _ 5
  have hz2 : z ^ 2 = 2 := by linear_combination hz - h5
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hz2
    exact one_ne_zero (by linear_combination h5 + 2 * hz2 : (1 : GaloisField 5 (3 * 1)) = 0)
  let _ : Fintype (GaloisField 5 (3 * 1)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 5 (3 * 1)) = 125 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 (3 * 1) (by decide)]
    norm_num
  have hz124 : z ^ 124 = 1 := by
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one z hz0
  have h4 : (4 : GaloisField 5 (3 * 1)) = -1 := by linear_combination h5
  have hneg : z ^ 124 = -1 := by
    calc z ^ 124 = ((z ^ 2) ^ 2) ^ 31 := by ring
      _ = (4 : GaloisField 5 (3 * 1)) ^ 31 := by rw [hz2]; norm_num
      _ = (-1 : GaloisField 5 (3 * 1)) ^ 31 := by rw [h4]
      _ = -1 := by norm_num
  have h20 : (2 : GaloisField 5 (3 * 1)) = 0 := by linear_combination hneg - hz124
  exact one_ne_zero (by linear_combination h5 - 2 * h20 : (1 : GaloisField 5 (3 * 1)) = 0)

private lemma galoisField_five_three_quad_ne_zero {u v : GaloisField 5 (3 * 1)} (hv1 : v ≠ 1) :
    u ^ 2 * v ^ 2 - u * v ^ 2 - u * v + v ^ 2 - v + 1 ≠ 0 := by
  intro h0
  have hsum : (2 * u * v - v - 1) ^ 2 + 3 * (v - 1) ^ 2 = 0 := by linear_combination 4 * h0
  have hv0 : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  have hsq : ((2 * u * v - v - 1) / (v - 1)) ^ 2 = -3 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hv0)]
    linear_combination hsum
  exact galoisField_five_three_no_sqrt_neg_three _ hsq

private lemma galoisField_five_three_orderOf {a : GaloisField 5 (3 * 1)}
    (ha : a ∈ unitCircle (GaloisField 5 (3 * 1)) ((5 ^ 1) ^ 2 + 5 ^ 1 + 1)) (ha1 : a ≠ 1) :
    orderOf a = 31 := by
  have ha31 : a ^ 31 = 1 := by simpa using mem_unitCircle.mp ha
  have hdvd : orderOf a ∣ 31 := orderOf_dvd_of_pow_eq_one ha31
  rcases (by decide : Nat.Prime 31).eq_one_or_self_of_dvd _ hdvd with h1 | h31
  · exact absurd (orderOf_eq_one_iff.mp h1) ha1
  · exact h31

/-- Concrete counterexample over `GaloisField 5 3` ($q = 5$, $s = 3$) showing that for a
simultaneous witness $a \in \mu_{31} \setminus \{1\}$ where all five polynomials
`permPolyF2 5 1 3 a` through `permPolyF6 5 1 3 a` are permutation polynomials, the true adjugate
entry $d_{31}$ of $f_t$ disagrees with the printed entry in column $t$ for every
$t \in \{2, 3, 4, 5, 6\}$. -/
theorem exists_counterexample_table1_column_shift :
    ∃ a : GaloisField 5 (3 * 1),
      a ∈ unitCircle (GaloisField 5 (3 * 1)) ((5 ^ 1) ^ 2 + 5 ^ 1 + 1) ∧ a ≠ 1 ∧
      (permPolyF2 5 1 3 a).IsPermutation ∧
      (permPolyF3 5 1 3 a).IsPermutation ∧
      (permPolyF4 5 1 3 a).IsPermutation ∧
      (permPolyF5 5 1 3 a).IsPermutation ∧
      (permPolyF6 5 1 3 a).IsPermutation ∧
      cubicAdjD2LastRow a (a ^ (5 ^ 1)) 0 ≠ 1 - a ^ 2 ∧
      cubicAdjD2LastRow a (a ^ (2 + 5 ^ 1)) 0 ≠ 1 - a⁻¹ ∧
      cubicAdjD2LastRow a (a ^ (2 + (5 ^ 1) ^ 2)) 0 ≠ 1 - a ^ (5 ^ 1) ∧
      cubicAdjD2LastRow a (a ^ 2) 0 ≠ 1 - a ^ (2 + 5 ^ 1) ∧
      cubicAdjD2LastRow a (a ^ (5 ^ 1 + (5 ^ 1) ^ 2)) 0 ≠ 1 - a ^ (2 + (5 ^ 1) ^ 2) := by
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 5 (by decide : 0 < 1)
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have ha31 : a ^ 31 = 1 := by simpa using mem_unitCircle.mp ha
  have hord : orderOf a = 31 := galoisField_five_three_orderOf ha ha1
  have hmod : ∀ n : ℕ, a ^ n = a ^ (n % 31) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 31, pow_add, pow_mul, ha31, one_pow, one_mul]
  have hpow_ne : ∀ {i j : ℕ}, i % 31 ≠ j % 31 → a ^ i ≠ a ^ j := by
    intro i j hij heq
    rw [hmod i, hmod j] at heq
    have hlt_cancel : ∀ {r s : ℕ}, r < s → s < 31 → a ^ r ≠ a ^ s := by
      intro r s hrs hs he
      have hdiff : a ^ (s - r) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero r ha0)
        have hexp : r + (s - r) = s := Nat.add_sub_cancel' hrs.le
        calc a ^ r * a ^ (s - r) = a ^ (r + (s - r)) := (pow_add a r (s - r)).symm
          _ = a ^ s := congrArg (fun n ↦ a ^ n) hexp
          _ = a ^ r * 1 := he.symm.trans (mul_one (a ^ r)).symm
      have hdvd : 31 ∣ s - r := hord ▸ orderOf_dvd_of_pow_eq_one hdiff
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_cancel hlt (Nat.mod_lt j (by decide)) heq
    · exact hlt_cancel hgt (Nat.mod_lt i (by decide)) heq.symm
  have hpow_ne1 : ∀ {i : ℕ}, i % 31 ≠ 0 → a ^ i ≠ 1 := fun {i} hi ↦ by
    simpa only [pow_zero] using hpow_ne (i := i) (j := 0) hi
  have hcop3 : (3 : ℕ).Coprime (5 ^ 1 - 1) := by decide
  have hm1 : 0 < 1 := by decide
  have hs3 : 0 < 3 := by decide
  have ha5 : a ^ 5 ≠ 1 := hpow_ne1 (by decide)
  have ha25 : a ^ 25 ≠ 1 := hpow_ne1 (by decide)
  have ha30 : a ^ 30 = a⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ha31])
  have hperm2 : (permPolyF2 5 1 3 a).IsPermutation := by
    rw [permPolyF2_eq_localMethodPoly hm1 3 ha,
      isPermutation_cubicLocalMethod_iff hm1 hs3 ha (pow_mem_unitCircle ha (5 ^ 1))]
    refine ⟨hcop3, ?_, ?_⟩
    · rw [det_cubicD1]; norm_num; intro hd0
      have hmul : a ^ 5 * ((a ^ 5 - 1) * ((a ^ 5) ^ 30 - 1) -
          ((a ^ 5) ^ 5 - 1) * (a ^ 30 - 1)) = 0 := by rw [hd0, mul_zero]
      have hid : a ^ 5 * ((a ^ 5 - 1) * ((a ^ 5) ^ 30 - 1) -
          ((a ^ 5) ^ 5 - 1) * (a ^ 30 - 1)) =
          -((a ^ 25) ^ 2 * (a ^ 5) ^ 2 - a ^ 25 * (a ^ 5) ^ 2 - a ^ 25 * a ^ 5 +
            (a ^ 5) ^ 2 - a ^ 5 + 1) := by
        have hRHS : -((a ^ 25) ^ 2 * (a ^ 5) ^ 2 - a ^ 25 * (a ^ 5) ^ 2 - a ^ 25 * a ^ 5 +
            (a ^ 5) ^ 2 - a ^ 5 + 1) =
            -(a ^ 60 - a ^ 35 - a ^ 30 + a ^ 10 - a ^ 5 + 1) := by ring
        have h160 : a ^ 160 = a ^ 5 := by rw [hmod 160]
        have h155 : a ^ 155 = 1 := by rw [hmod 155]; norm_num
        have h60 : a ^ 60 = a ^ 29 := by rw [hmod 60]
        have h35 : a ^ 35 = a ^ 4 := by rw [hmod 35]
        calc a ^ 5 * ((a ^ 5 - 1) * ((a ^ 5) ^ 30 - 1) -
            ((a ^ 5) ^ 5 - 1) * (a ^ 30 - 1))
            = a ^ 160 - a ^ 155 - a ^ 10 + a ^ 5 - a ^ 60 + a ^ 35 + a ^ 30 - a ^ 5 := by ring
          _ = a ^ 5 - 1 - a ^ 10 + a ^ 5 - a ^ 29 + a ^ 4 + a ^ 30 - a ^ 5 := by
              rw [h160, h155, h60, h35]
          _ = -(a ^ 29 - a ^ 4 - a ^ 30 + a ^ 10 - a ^ 5 + 1) := by ring
          _ = -((a ^ 25) ^ 2 * (a ^ 5) ^ 2 - a ^ 25 * (a ^ 5) ^ 2 - a ^ 25 * a ^ 5 +
              (a ^ 5) ^ 2 - a ^ 5 + 1) := by rw [hRHS, h60, h35]
      exact galoisField_five_three_quad_ne_zero ha5 (neg_eq_zero.mp (hid.symm.trans hmul))
    · rw [det_cubicD2]; norm_num; intro hd0
      have hmul : a ^ 5 * ((a - 1) * ((a ^ 5) ^ 26 - 1) -
          (a ^ 5 - 1) * (a ^ 26 - 1)) = 0 := by rw [hd0, mul_zero]
      have hid : a ^ 5 * ((a - 1) * ((a ^ 5) ^ 26 - 1) - (a ^ 5 - 1) * (a ^ 26 - 1)) =
          a ^ 2 * (a ^ 5) ^ 2 - a * (a ^ 5) ^ 2 - a * a ^ 5 + (a ^ 5) ^ 2 - a ^ 5 + 1 := by
        have h136 : a ^ 136 = a ^ 12 := by rw [hmod 136]
        have h135 : a ^ 135 = a ^ 11 := by rw [hmod 135]
        have h36 : a ^ 36 = a ^ 5 := by rw [hmod 36]
        have h31 : a ^ 31 = 1 := ha31
        calc a ^ 5 * ((a - 1) * ((a ^ 5) ^ 26 - 1) - (a ^ 5 - 1) * (a ^ 26 - 1))
            = a ^ 136 - a ^ 135 - a ^ 6 + a ^ 5 - a ^ 36 + a ^ 10 + a ^ 31 - a ^ 5 := by ring
          _ = a ^ 12 - a ^ 11 - a ^ 6 + a ^ 5 - a ^ 5 + a ^ 10 + 1 - a ^ 5 := by
              rw [h136, h135, h36, h31]
          _ = a ^ 2 * (a ^ 5) ^ 2 - a * (a ^ 5) ^ 2 - a * a ^ 5 + (a ^ 5) ^ 2 - a ^ 5 + 1 := by
              ring
      exact galoisField_five_three_quad_ne_zero ha5 (hid.symm.trans hmul)
  have hperm3 : (permPolyF3 5 1 3 a).IsPermutation := by
    rw [permPolyF3_eq_localMethodPoly hm1 3 ha,
      isPermutation_cubicLocalMethod_iff hm1 hs3 ha (pow_mem_unitCircle ha (2 + 5 ^ 1))]
    refine ⟨hcop3, ?_, ?_⟩
    · rw [det_cubicD1]; norm_num; intro hd0
      have hid : (a ^ 5 - 1) * ((a ^ 7) ^ 30 - 1) - ((a ^ 7) ^ 5 - 1) * (a ^ 30 - 1) =
          -(a ^ 5 * ((a ^ 5) ^ 2 * (a ^ 25) ^ 2 - a ^ 5 * (a ^ 25) ^ 2 - a ^ 5 * a ^ 25 +
            (a ^ 25) ^ 2 - a ^ 25 + 1)) := by
        simp only [← pow_mul]
        norm_num
        rw [show (a ^ 5 - 1) * (a ^ 210 - 1) - (a ^ 35 - 1) * (a ^ 30 - 1) =
          a ^ 215 - a ^ 210 - a ^ 65 + a ^ 35 + a ^ 30 - a ^ 5 by ring,
          show -(a ^ 5 * (a ^ 10 * a ^ 50 - a ^ 5 * a ^ 50 - a ^ 5 * a ^ 25 +
            a ^ 50 - a ^ 25 + 1)) =
            -(a ^ 65 - a ^ 60 - a ^ 35 + a ^ 55 - a ^ 30 + a ^ 5) by ring]
        rw [hmod 215, hmod 210, hmod 65, hmod 60, hmod 55, hmod 35, hmod 30]; norm_num; ring
      exact galoisField_five_three_quad_ne_zero ha25
        ((mul_eq_zero.mp (neg_eq_zero.mp (hid.symm.trans hd0))).resolve_left (pow_ne_zero 5 ha0))
    · rw [det_cubicD2]; norm_num; intro hd0
      have hmul : a ^ 25 * ((a - 1) * ((a ^ 7) ^ 26 - 1) - (a ^ 7 - 1) * (a ^ 26 - 1)) = 0 := by
        rw [hd0, mul_zero]
      have hid : a ^ 25 * ((a - 1) * ((a ^ 7) ^ 26 - 1) - (a ^ 7 - 1) * (a ^ 26 - 1)) =
          a * (a ^ 2 * (a ^ 25) ^ 2 - a * (a ^ 25) ^ 2 - a * a ^ 25 +
            (a ^ 25) ^ 2 - a ^ 25 + 1) := by
        simp only [← pow_mul]
        norm_num
        rw [show a ^ 25 * ((a - 1) * (a ^ 182 - 1) - (a ^ 7 - 1) * (a ^ 26 - 1)) =
          a ^ 208 - a ^ 207 - a ^ 58 + a ^ 51 + a ^ 32 - a ^ 26 by ring,
          show a * (a ^ 2 * a ^ 50 - a * a ^ 50 - a * a ^ 25 +
            a ^ 50 - a ^ 25 + 1) =
            a ^ 53 - a ^ 52 - a ^ 27 + a ^ 51 - a ^ 26 + a by ring]
        rw [hmod 208, hmod 207, hmod 58, hmod 53, hmod 52, hmod 51, hmod 32]; norm_num; ring
      exact galoisField_five_three_quad_ne_zero ha25
        ((mul_eq_zero.mp (hid.symm.trans hmul)).resolve_left ha0)
  have hperm4 : (permPolyF4 5 1 3 a).IsPermutation := by
    rw [permPolyF4_eq_localMethodPoly hm1 3 ha,
      isPermutation_cubicLocalMethod_iff hm1 hs3 ha (pow_mem_unitCircle ha (2 + (5 ^ 1) ^ 2))]
    refine ⟨hcop3, ?_, ?_⟩
    · rw [det_cubicD1]; norm_num; intro hd0
      have hmul : a ^ 25 * ((a ^ 5 - 1) * ((a ^ 27) ^ 30 - 1) -
          ((a ^ 27) ^ 5 - 1) * (a ^ 30 - 1)) = 0 := by rw [hd0, mul_zero]
      have hid : a ^ 25 * ((a ^ 5 - 1) * ((a ^ 27) ^ 30 - 1) -
          ((a ^ 27) ^ 5 - 1) * (a ^ 30 - 1)) =
          a ^ 5 * ((a ^ 5) ^ 2 * (a ^ 25) ^ 2 - a ^ 5 * (a ^ 25) ^ 2 - a ^ 5 * a ^ 25 +
            (a ^ 25) ^ 2 - a ^ 25 + 1) := by
        simp only [← pow_mul]
        norm_num
        rw [show a ^ 25 * ((a ^ 5 - 1) * (a ^ 810 - 1) - (a ^ 135 - 1) * (a ^ 30 - 1)) =
          a ^ 840 - a ^ 835 - a ^ 190 + a ^ 160 + a ^ 55 - a ^ 30 by ring,
          show a ^ 5 * (a ^ 10 * a ^ 50 - a ^ 5 * a ^ 50 - a ^ 5 * a ^ 25 +
            a ^ 50 - a ^ 25 + 1) =
            a ^ 65 - a ^ 60 - a ^ 35 + a ^ 55 - a ^ 30 + a ^ 5 by ring]
        rw [hmod 840, hmod 835, hmod 190, hmod 160, hmod 65, hmod 60, hmod 55, hmod 35]
        norm_num; ring
      exact galoisField_five_three_quad_ne_zero ha25
        ((mul_eq_zero.mp (hid.symm.trans hmul)).resolve_left (pow_ne_zero 5 ha0))
    · rw [det_cubicD2]; norm_num; intro hd0
      have hid : (a - 1) * ((a ^ 27) ^ 26 - 1) - (a ^ 27 - 1) * (a ^ 26 - 1) =
          -(a * (a ^ 2 * (a ^ 25) ^ 2 - a * (a ^ 25) ^ 2 - a * a ^ 25 +
            (a ^ 25) ^ 2 - a ^ 25 + 1)) := by
        simp only [← pow_mul]
        norm_num
        rw [show (a - 1) * (a ^ 702 - 1) - (a ^ 27 - 1) * (a ^ 26 - 1) =
          a ^ 703 - a ^ 702 - a ^ 53 + a ^ 27 + a ^ 26 - a by ring,
          show -(a * (a ^ 2 * a ^ 50 - a * a ^ 50 - a * a ^ 25 +
            a ^ 50 - a ^ 25 + 1)) =
            -(a ^ 53 - a ^ 52 - a ^ 27 + a ^ 51 - a ^ 26 + a) by ring]
        rw [hmod 703, hmod 702, hmod 53, hmod 52, hmod 51]; norm_num; ring
      exact galoisField_five_three_quad_ne_zero ha25
        ((mul_eq_zero.mp (neg_eq_zero.mp (hid.symm.trans hd0))).resolve_left ha0)
  have hperm5 : (permPolyF5 5 1 3 a).IsPermutation := by
    rw [permPolyF5_eq_localMethodPoly hm1 3,
      isPermutation_cubicLocalMethod_iff hm1 hs3 ha (pow_mem_unitCircle ha 2)]
    refine ⟨hcop3, ?_, ?_⟩
    · rw [det_cubicD1]; norm_num
      have hid : (a ^ 5 - 1) * ((a ^ 2) ^ 30 - 1) - ((a ^ 2) ^ 5 - 1) * (a ^ 30 - 1) =
          (a ^ 5 - 1) * (a ^ 30 - 1) * (a ^ 30 - a ^ 5) := by ring
      rw [hid]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha5) (sub_ne_zero.mpr (hpow_ne1 (by decide))))
        (sub_ne_zero.mpr (hpow_ne (by decide)))
    · rw [det_cubicD2]; norm_num
      have hid : (a - 1) * ((a ^ 2) ^ 26 - 1) - (a ^ 2 - 1) * (a ^ 26 - 1) =
          (a - 1) * (a ^ 26 - 1) * (a ^ 26 - a) := by ring
      rw [hid]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha1) (sub_ne_zero.mpr (hpow_ne1 (by decide))))
        (sub_ne_zero.mpr (by simpa only [pow_one] using hpow_ne (i := 26) (j := 1) (by decide)))
  have hperm6 : (permPolyF6 5 1 3 a).IsPermutation := by
    rw [permPolyF6_eq_localMethodPoly hm1 3 ha,
      isPermutation_cubicLocalMethod_iff hm1 hs3 ha (pow_mem_unitCircle ha (5 ^ 1 + (5 ^ 1) ^ 2))]
    refine ⟨hcop3, ?_, ?_⟩
    · rw [det_cubicD1]; norm_num; intro hd0
      have hfac : a ^ 6 * ((a ^ 5 - 1) * ((a ^ 30) ^ 30 - 1) -
          ((a ^ 30) ^ 5 - 1) * (a ^ 30 - 1)) = (a ^ 5 - 1) * (a - 1) * (a ^ 6 - 1) := by
        simp only [← pow_mul]
        norm_num
        rw [show a ^ 6 * ((a ^ 5 - 1) * (a ^ 900 - 1) - (a ^ 150 - 1) * (a ^ 30 - 1)) =
          a ^ 911 - a ^ 906 - a ^ 186 + a ^ 156 + a ^ 36 - a ^ 11 by ring,
          show (a ^ 5 - 1) * (a - 1) * (a ^ 6 - 1) =
          a ^ 12 - a ^ 11 - a ^ 7 + a ^ 5 + a - 1 by ring]
        rw [hmod 911, hmod 906, hmod 186, hmod 156, hmod 36]; norm_num; ring
      rw [hd0, mul_zero] at hfac
      exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha5) (sub_ne_zero.mpr ha1))
        (sub_ne_zero.mpr (hpow_ne1 (by decide)))) hfac.symm
    · rw [det_cubicD2]; norm_num; intro hd0
      have hfac : a ^ 6 * ((a - 1) * ((a ^ 30) ^ 26 - 1) - (a ^ 30 - 1) * (a ^ 26 - 1)) =
          (a - 1) * (a ^ 5 - 1) * (a ^ 6 - 1) := by
        simp only [← pow_mul]
        norm_num
        rw [show a ^ 6 * ((a - 1) * (a ^ 780 - 1) - (a ^ 30 - 1) * (a ^ 26 - 1)) =
          a ^ 787 - a ^ 786 - a ^ 62 + a ^ 36 + a ^ 32 - a ^ 7 by ring,
          show (a - 1) * (a ^ 5 - 1) * (a ^ 6 - 1) =
          a ^ 12 - a ^ 11 - a ^ 7 + a ^ 5 + a - 1 by ring]
        rw [hmod 787, hmod 786, hmod 62, hmod 36, hmod 32]; norm_num; ring
      rw [hd0, mul_zero] at hfac
      exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha1) (sub_ne_zero.mpr ha5))
        (sub_ne_zero.mpr (hpow_ne1 (by decide)))) hfac.symm
  refine ⟨a, ha, ha1, hperm2, hperm3, hperm4, hperm5, hperm6, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [cubicAdjD2LastRow_def] using hpow_ne (i := 5) (j := 2) (by decide)
  · rw [cubicAdjD2LastRow_def, ← ha30]
    simpa using hpow_ne (i := 7) (j := 30) (by decide)
  · simpa [cubicAdjD2LastRow_def] using hpow_ne (i := 27) (j := 5) (by decide)
  · simpa [cubicAdjD2LastRow_def] using hpow_ne (i := 2) (j := 7) (by decide)
  · simpa [cubicAdjD2LastRow_def] using hpow_ne (i := 30) (j := 27) (by decide)

end ExplicitAdjugateTables

/-! ### 4. Explicit Compositional Inverses for the Six Families $f_1, \dots, f_6$ -/

section SixClassesInverses

/-- Explicit compositional inverse for `permPolyF1 m k s a` over `GaloisField 2 (3 * m)` ($0 < m$,
$0 < s$, $a \in \mu_{(2^m)^2 + 2^m + 1}$). -/
theorem isCompositionalInverse_permPolyF1 {m k s : ℕ} (hm : 0 < m) (hs : 0 < s)
    {a : GaloisField 2 (3 * m)} {r t : Fin 3 → ℕ}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hf : (permPolyF1 m k s a).IsPermutation)
    (hrt : ∀ i : Fin 3, 0 < r i ∧
      (![1, 1, s] : Fin 3 → ℕ) i * r i ≡ 1 + t i * (2 ^ m - 1) [MOD (2 ^ m) ^ 3 - 1]) :
    FiniteField.IsCompositionalInverse (permPolyF1 m k s a)
      (cubicExplicitInvPoly (2 ^ m) a (a ^ (2 ^ k)) r t) := by
  rw [permPolyF1_eq_localMethodPoly hm k s a] at hf ⊢
  exact isCompositionalInverse_cubicExplicitInvPoly hm hs ha (pow_mem_unitCircle ha (2 ^ k))
    hf hrt

/-- Explicit compositional inverse for `permPolyF2 p m s a` over `GaloisField p (3 * m)` ($0 < m$,
$0 < s$, $a \in \mu_{(p^m)^2 + p^m + 1}$). -/
theorem isCompositionalInverse_permPolyF2 {p m s : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    {a : GaloisField p (3 * m)} {r t : Fin 3 → ℕ}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (permPolyF2 p m s a).IsPermutation)
    (hrt : ∀ i : Fin 3, 0 < r i ∧
      (![1, 1, s] : Fin 3 → ℕ) i * r i ≡ 1 + t i * (p ^ m - 1) [MOD (p ^ m) ^ 3 - 1]) :
    FiniteField.IsCompositionalInverse (permPolyF2 p m s a)
      (cubicExplicitInvPoly (p ^ m) a (a ^ (p ^ m)) r t) := by
  rw [permPolyF2_eq_localMethodPoly hm s ha] at hf ⊢
  exact isCompositionalInverse_cubicExplicitInvPoly hm hs ha (pow_mem_unitCircle ha (p ^ m))
    hf hrt

/-- Explicit compositional inverse for `permPolyF3 p m s a` over `GaloisField p (3 * m)` ($0 < m$,
$0 < s$, $a \in \mu_{(p^m)^2 + p^m + 1}$). -/
theorem isCompositionalInverse_permPolyF3 {p m s : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    {a : GaloisField p (3 * m)} {r t : Fin 3 → ℕ}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (permPolyF3 p m s a).IsPermutation)
    (hrt : ∀ i : Fin 3, 0 < r i ∧
      (![1, 1, s] : Fin 3 → ℕ) i * r i ≡ 1 + t i * (p ^ m - 1) [MOD (p ^ m) ^ 3 - 1]) :
    FiniteField.IsCompositionalInverse (permPolyF3 p m s a)
      (cubicExplicitInvPoly (p ^ m) a (a ^ (2 + p ^ m)) r t) := by
  rw [permPolyF3_eq_localMethodPoly hm s ha] at hf ⊢
  exact isCompositionalInverse_cubicExplicitInvPoly hm hs ha (pow_mem_unitCircle ha (2 + p ^ m))
    hf hrt

/-- Explicit compositional inverse for `permPolyF4 p m s a` over `GaloisField p (3 * m)` ($0 < m$,
$0 < s$, $a \in \mu_{(p^m)^2 + p^m + 1}$). -/
theorem isCompositionalInverse_permPolyF4 {p m s : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    {a : GaloisField p (3 * m)} {r t : Fin 3 → ℕ}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (permPolyF4 p m s a).IsPermutation)
    (hrt : ∀ i : Fin 3, 0 < r i ∧
      (![1, 1, s] : Fin 3 → ℕ) i * r i ≡ 1 + t i * (p ^ m - 1) [MOD (p ^ m) ^ 3 - 1]) :
    FiniteField.IsCompositionalInverse (permPolyF4 p m s a)
      (cubicExplicitInvPoly (p ^ m) a (a ^ (2 + (p ^ m) ^ 2)) r t) := by
  rw [permPolyF4_eq_localMethodPoly hm s ha] at hf ⊢
  exact isCompositionalInverse_cubicExplicitInvPoly hm hs ha
    (pow_mem_unitCircle ha (2 + (p ^ m) ^ 2)) hf hrt

/-- Explicit compositional inverse for `permPolyF5 p m s a` over `GaloisField p (3 * m)` ($0 < m$,
$0 < s$, $a \in \mu_{(p^m)^2 + p^m + 1}$). -/
theorem isCompositionalInverse_permPolyF5 {p m s : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    {a : GaloisField p (3 * m)} {r t : Fin 3 → ℕ}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (permPolyF5 p m s a).IsPermutation)
    (hrt : ∀ i : Fin 3, 0 < r i ∧
      (![1, 1, s] : Fin 3 → ℕ) i * r i ≡ 1 + t i * (p ^ m - 1) [MOD (p ^ m) ^ 3 - 1]) :
    FiniteField.IsCompositionalInverse (permPolyF5 p m s a)
      (cubicExplicitInvPoly (p ^ m) a (a ^ 2) r t) := by
  rw [permPolyF5_eq_localMethodPoly hm s a] at hf ⊢
  exact isCompositionalInverse_cubicExplicitInvPoly hm hs ha (pow_mem_unitCircle ha 2) hf hrt

/-- Explicit compositional inverse for `permPolyF6 p m s a` over `GaloisField p (3 * m)` ($0 < m$,
$0 < s$, $a \in \mu_{(p^m)^2 + p^m + 1}$). -/
theorem isCompositionalInverse_permPolyF6 {p m s : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    {a : GaloisField p (3 * m)} {r t : Fin 3 → ℕ}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (permPolyF6 p m s a).IsPermutation)
    (hrt : ∀ i : Fin 3, 0 < r i ∧
      (![1, 1, s] : Fin 3 → ℕ) i * r i ≡ 1 + t i * (p ^ m - 1) [MOD (p ^ m) ^ 3 - 1]) :
    FiniteField.IsCompositionalInverse (permPolyF6 p m s a)
      (cubicExplicitInvPoly (p ^ m) a (a ^ (p ^ m + (p ^ m) ^ 2)) r t) := by
  rw [permPolyF6_eq_localMethodPoly hm s ha] at hf ⊢
  exact isCompositionalInverse_cubicExplicitInvPoly hm hs ha
    (pow_mem_unitCircle ha (p ^ m + (p ^ m) ^ 2)) hf hrt

end SixClassesInverses

end Papers.arxiv_2407_12688
