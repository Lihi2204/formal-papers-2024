module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Varun Ramanathan, Ramprasad
   Saptharishi, Ben Lee Volk, "Towards Deterministic Algorithms for Constant-Depth Factors of
   Constant-Depth Circuits", arXiv:2403.01965, https://arxiv.org/abs/2403.01965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation
public import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearGadget
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Papers.arxiv_2403_01965.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Preliminaries and Building Blocks (`arXiv:2403.01965`, Appendices A–B)

This module formalizes the interpolation, resultant, Gauss's lemma, linear-algebra,
shift-irreducibility, multiplicity-reduction, and factor bit-complexity building blocks from
Appendices A and B of `2023-KRSV-Sparse.tex`:

- `univariate_interpolation` & `ratBitComplexity_lagrangeCoeff_le` (`lem:interpolation-univariate`,
  L556–562).
- `homComponentFormula`, `polynomial_homComponentFormula`, `productDepth_homComponentFormula_le`,
  `nodeCount_homComponentFormula_le` (`lem:computing-hom-components`, L564–571).
- `iteratedLastVarDeriv_eq_interpolation`, `derivLastFormula`, `polynomial_derivLastFormula`,
  `productDepth_derivLastFormula_le`, `nodeCount_derivLastFormula_le_eight`
  (`lem: partial derivatives with respect to one variable`, L573–585).
- `sylvesterMatrix`, `det_sylvesterMatrix_eq_resultant` (`defn: resultant`, L605–625),
  `resultant_eq_zero_iff_natDegree_gcd_ge_one`, `resultant_bezout`, and
  `resultant_bezout_deg_zero_counterexample` (`lem: resultant gcd property`, L628–633).
- `gauss_lemma_irreducible_iff` and `gauss_lemma_factorization_cor` (`lem: gauss lemma`, L636–640).
- `rank_polyConjTranspose_mul_self` and `det_transpose_mul_self_rat_ne_zero`
  (`lem:rank-of-M-transpose-M`, L724–734).
- `irreducible_shiftLastVar` (`lem: irreducibility-under-shifts`, L739–747).
- `multiplicity_one_iteratedLastVarDeriv` (multiplicity reduction via `y`-derivatives, §2 & §5.2).
- `polyBitComplexity_monic_factor_le` (Cauchy/Gauss bit-complexity bound for monic rational
  factors).
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

/-! ### Univariate interpolation and Lagrange bit-complexity (`lem:interpolation-univariate`) -/

/-- The `r`-th coefficient of the `j`-th Lagrange basis polynomial on nodes `0, 1, …, d` over a
field `F`. -/
noncomputable def lagrangeCoeff (F : Type*) [Field F] (d r j : ℕ) : F :=
  (Lagrange.basis (range (d + 1)) (fun k : ℕ => (k : F)) j).coeff r

/-- **Univariate interpolation** (`lem:interpolation-univariate`, L556–562): for any polynomial
`f ∈ F[x]` of degree at most `d` over a field of characteristic zero, the `r`-th coefficient of
`f` is an explicit `F`-linear combination of `f(0), …, f(d)` with weights `lagrangeCoeff F d r j`.
-/
theorem univariate_interpolation {F : Type*} [Field F] [CharZero F] {d : ℕ} {f : Polynomial F}
    (hf : f.natDegree ≤ d) (r : ℕ) :
    f.coeff r = ∑ j ∈ range (d + 1), lagrangeCoeff F d r j * f.eval (j : F) := by
  have h := Lagrange.coeff_eq_sum_coeff_basis_smul_eval (K := F) (R := F)
    (v := fun k : ℕ => (k : F)) (s := range (d + 1)) Nat.cast_injective.injOn
    (by rw [card_range]; omega) r (q := f)
  simpa [lagrangeCoeff, smul_eq_mul] using h

private theorem nat_log2_mul_le (a b : ℕ) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self one_lt_two a
  have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self one_lt_two b
  have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    have := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    rw [← pow_add] at this
    convert this using 2
    omega
  have hlt : Nat.log 2 (a * b) < Nat.log 2 a + Nat.log 2 b + 2 :=
    (Nat.log_lt_iff_lt_pow one_lt_two (Nat.mul_ne_zero ha.ne' hb.ne')).2 hmul
  omega

private theorem nat_log2_pow_le (a k : ℕ) : Nat.log 2 (a ^ k) ≤ k * (Nat.log 2 a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h := nat_log2_mul_le (a ^ k) a
    have hmul : (k + 1) * (Nat.log 2 a + 1) = k * (Nat.log 2 a + 1) + Nat.log 2 a + 1 := by ring
    omega

private theorem nat_log2_le_self (a : ℕ) : Nat.log 2 a ≤ a :=
  (Nat.log_le_self 2 a)

theorem rat_num_den_le_of_div (a b : ℤ) (hb : b ≠ 0) :
    let q : ℚ := (a : ℚ) / (b : ℚ)
    q.num.natAbs ≤ a.natAbs ∧ q.den ≤ b.natAbs := by
  intro q
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.pos.ne'
  have hcrossQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    field_simp [hbQ, hdenQ] at hq
    exact hq.trans (mul_comm _ _)
  have hcrossZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hcrossN : q.num.natAbs * b.natAbs = a.natAbs * q.den := by
    have := congrArg Int.natAbs hcrossZ
    simpa [Int.natAbs_mul] using this
  have hden_dvd : q.den ∣ b.natAbs := by
    have hdvd : q.den ∣ q.num.natAbs * b.natAbs := ⟨a.natAbs, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvd
  have hden_le : q.den ≤ b.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hden_dvd
  have hnum_le : q.num.natAbs ≤ a.natAbs := by
    rcases eq_or_ne a 0 with rfl | ha
    · have hq0 : q = 0 := by simp [q]
      simp [hq0]
    · have hdvd : q.num.natAbs ∣ a.natAbs * q.den := ⟨b.natAbs, by linarith⟩
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (q.reduced.dvd_of_dvd_mul_right hdvd)
  exact ⟨hnum_le, hden_le⟩

private theorem ratBitComplexity_div_int_le (a : ℤ) (b : ℤ) (hb : b ≠ 0) :
    ratBitComplexity ((a : ℚ) / (b : ℚ)) ≤
      (Nat.log 2 a.natAbs + 1) + (Nat.log 2 b.natAbs + 1) + 1 := by
  obtain ⟨hnum_le, hden_le⟩ := rat_num_den_le_of_div a b hb
  rw [ratBitComplexity_eq_add]
  have h1 := Nat.log_mono_right (b := 2) hnum_le
  have h2 := Nat.log_mono_right (b := 2) hden_le
  omega

private theorem prod_linear_int_coeff_abs_le (s : Finset ℕ) (M : ℕ)
    (hM : ∀ k ∈ s, k ≤ M) :
    ∀ r, ((∏ k ∈ s, (Polynomial.X - Polynomial.C (k : ℤ))).coeff r).natAbs ≤
      (M + 1) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r
    simp only [prod_empty, card_empty, pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    intro r
    have haM : a ≤ M := hM a (mem_insert_self a s)
    have hsM : ∀ k ∈ s, k ≤ M := fun k hk => hM k (mem_insert_of_mem hk)
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    set P : Polynomial ℤ := ∏ k ∈ s, (Polynomial.X - Polynomial.C (k : ℤ))
    have hXmul : (Polynomial.X * P).coeff r = if r = 0 then 0 else P.coeff (r - 1) := by
      cases r with
      | zero => simp
      | succ r => simp [Polynomial.coeff_X_mul]
    have hcoeff : ((Polynomial.X - Polynomial.C (a : ℤ)) * P).coeff r =
        (if r = 0 then 0 else P.coeff (r - 1)) - (a : ℤ) * P.coeff r := by
      rw [sub_mul, Polynomial.coeff_sub, hXmul, Polynomial.coeff_C_mul]
    rw [hcoeff]
    have h1 : (if r = 0 then (0 : ℤ) else P.coeff (r - 1)).natAbs ≤ (M + 1) ^ s.card := by
      split_ifs
      · simp
      · exact ih hsM (r - 1)
    have h2 : ((a : ℤ) * P.coeff r).natAbs ≤ M * (M + 1) ^ s.card := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul haM (ih hsM r)
    have htri : ((if r = 0 then (0 : ℤ) else P.coeff (r - 1)) - (a : ℤ) * P.coeff r).natAbs ≤
        (if r = 0 then (0 : ℤ) else P.coeff (r - 1)).natAbs +
          ((a : ℤ) * P.coeff r).natAbs := Int.natAbs_sub_le _ _
    calc _ ≤ (M + 1) ^ s.card + M * (M + 1) ^ s.card := by omega
      _ = (M + 1) * (M + 1) ^ s.card := by ring

/-- **Polynomial bit-complexity of Lagrange interpolation weights** (`lem:interpolation-univariate`,
L561): every rational weight `lagrangeCoeff ℚ d r j` for `j ≤ d` has bit-complexity at most
`2 * (d + 1) * (d + 2) + 3` (`poly(d)`). -/
theorem ratBitComplexity_lagrangeCoeff_le (d r j : ℕ) (hj : j ∈ range (d + 1)) :
    ratBitComplexity (lagrangeCoeff ℚ d r j) ≤ 2 * (d + 1) * (d + 2) + 3 := by
  classical
  set s := (range (d + 1)).erase j
  set Pz : Polynomial ℤ := ∏ k ∈ s, (Polynomial.X - Polynomial.C (k : ℤ))
  set Dz : ℤ := ∏ k ∈ s, ((j : ℤ) - (k : ℤ))
  have hDz_ne : Dz ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    have hkj : k ≠ j := ne_of_mem_erase hk
    omega
  have hbasis : Lagrange.basis (range (d + 1)) (fun k : ℕ => (k : ℚ)) j =
      Polynomial.C ((Dz : ℚ)⁻¹) * Pz.map (Int.castRingHom ℚ) := by
    have hdiv : ∀ k : ℕ, Lagrange.basisDivisor (j : ℚ) (k : ℚ) =
        Polynomial.C (((j : ℚ) - (k : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (k : ℚ)) := fun k => rfl
    rw [Lagrange.basis, Polynomial.map_prod]
    simp_rw [hdiv]
    rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_inv_distrib]
    congr 1
    · congr 1
      simp [Dz, s]
    · refine Finset.prod_congr rfl fun k _ => ?_
      simp [Polynomial.map_sub, Polynomial.map_X]
  have hcoeff : lagrangeCoeff ℚ d r j = (Pz.coeff r : ℚ) / (Dz : ℚ) := by
    rw [lagrangeCoeff, hbasis, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast,
      div_eq_inv_mul]
  rw [hcoeff]
  have hbound := ratBitComplexity_div_int_le (Pz.coeff r) Dz hDz_ne
  have hs_card : s.card = d := by
    rw [card_erase_of_mem hj, card_range]
    omega
  have hPz_le : (Pz.coeff r).natAbs ≤ (d + 1) ^ d := by
    have h1 := prod_linear_int_coeff_abs_le s d (fun k hk => by
      have := mem_range.1 (mem_of_mem_erase hk); omega) r
    rw [hs_card] at h1
    exact h1
  have hDz_le : Dz.natAbs ≤ (d + 1) ^ d := by
    have hj_le : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hprod : Dz.natAbs = ∏ k ∈ s, ((j : ℤ) - (k : ℤ)).natAbs := by
      simp [Dz, Int.natAbs_prod]
    rw [hprod]
    calc ∏ k ∈ s, ((j : ℤ) - (k : ℤ)).natAbs
        ≤ ∏ _k ∈ s, (d + 1) := Finset.prod_le_prod fun k hk => by
          have hk_le : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 (mem_of_mem_erase hk))
          omega
      _ = (d + 1) ^ s.card := prod_const _
      _ = (d + 1) ^ d := by rw [hs_card]
  have hlogP : Nat.log 2 (Pz.coeff r).natAbs ≤ d * (d + 2) := by
    calc Nat.log 2 (Pz.coeff r).natAbs
        ≤ Nat.log 2 ((d + 1) ^ d) := Nat.log_mono_right hPz_le
      _ ≤ d * (Nat.log 2 (d + 1) + 1) := nat_log2_pow_le (d + 1) d
      _ ≤ d * (d + 2) := Nat.mul_le_mul_left d (Nat.add_le_add_right (nat_log2_le_self _) 1)
  have hlogD : Nat.log 2 Dz.natAbs ≤ d * (d + 2) := by
    calc Nat.log 2 Dz.natAbs
        ≤ Nat.log 2 ((d + 1) ^ d) := Nat.log_mono_right hDz_le
      _ ≤ d * (Nat.log 2 (d + 1) + 1) := nat_log2_pow_le (d + 1) d
      _ ≤ d * (d + 2) := Nat.mul_le_mul_left d (Nat.add_le_add_right (nat_log2_le_self _) 1)
  nlinarith

/-! ### Computing homogeneous components (`lem:computing-hom-components`) -/

/-- Scaling all variables by `c : F` multiplies the `k`-th homogeneous component by `c ^ k`. -/
private theorem aeval_scale_eq_sum_hom {F : Type*} [Field F] {n d : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ d) (c : F) :
    aeval (fun k => C c * X k) f =
      ∑ i ∈ range (d + 1), C c ^ i * homogeneousComponent i f := by
  calc aeval (fun k => C c * X k) f
      = ∑ s ∈ f.support, C c ^ s.degree * monomial s (f.coeff s) := by
        conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [aeval_monomial, algebraMap_eq, monomial_eq, Finsupp.prod, Finsupp.prod]
        simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, Finsupp.degree_apply]
        ring
    _ = _ := by
        rw [← sum_fiberwise_of_maps_to
          (fun s hs => mem_range_succ_iff.2 ((le_totalDegree hs).trans hf))]
        refine sum_congr rfl fun k _ => ?_
        rw [homogeneousComponent_apply, mul_sum]
        exact sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]

/-- **Homogeneous component interpolation formula** (`lem:computing-hom-components`, L564–569):
for `f ∈ F[x]` of degree at most `d` over characteristic zero,
`Hom_i(f) = ∑_{j=0}^d β_{i,j} f(j · x)`. -/
theorem homogeneousComponent_eq_sum_scale {F : Type*} [Field F] [CharZero F] {n d : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ d) (i : ℕ) :
    homogeneousComponent i f =
      ∑ j ∈ range (d + 1), C (lagrangeCoeff F d i j) * aeval (fun k => C (j : F) * X k) f := by
  let Q : Polynomial (MvPolynomial (Fin n) F) :=
    ∑ k ∈ range (d + 1), Polynomial.C (homogeneousComponent k f) * Polynomial.X ^ k
  have hQdeg : Q.natDegree < #(range (d + 1)) := by
    rw [card_range]
    exact Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_range_succ_iff.1 hk))
  have hQcoeff : Q.coeff i = homogeneousComponent i f := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · exact (homogeneousComponent_eq_zero _ _ (by omega)).symm
  have hQeval (c : F) : Q.eval (C c) = aeval (fun k => C c * X k) f := by
    rw [aeval_scale_eq_sum_hom hf, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  rw [← hQcoeff, Lagrange.coeff_eq_sum_coeff_basis_smul_eval (v := fun j : ℕ => (j : F))
    Nat.cast_injective.injOn hQdeg]
  refine sum_congr rfl fun j _ => ?_
  rw [algebraMap_eq, hQeval, smul_eq_C_mul, lagrangeCoeff]

/-- Scale every input of an `SPFormula` by `c : K` without increasing product-depth. -/
def scaleInput {K : Type*} {n : ℕ} (c : K) (k : Fin n) : SPFormula K n :=
  SPFormula.add ![c] ![.input k]

@[simp] theorem polynomial_scaleInput {K : Type*} [CommSemiring K] {n : ℕ} (c : K) (k : Fin n) :
    (scaleInput c k).polynomial = C c * X k := by
  simp [scaleInput]

@[simp] theorem productDepth_scaleInput {K : Type*} {n : ℕ} (c : K) (k : Fin n) :
    (scaleInput c k).productDepth = 0 := by
  rw [scaleInput, SPFormula.productDepth_add]
  exact Nat.le_zero.1 (Finset.sup_le fun j _ => by fin_cases j; simp)

@[simp] theorem nodeCount_scaleInput {K : Type*} {n : ℕ} (c : K) (k : Fin n) :
    (scaleInput c k).nodeCount = 2 := by
  simp [scaleInput]

/-- An `SPFormula` computing the `i`-th homogeneous component `Hom_i(F)` for a formula `F` of
degree at most `d` (`lem:computing-hom-components`, L570). -/
noncomputable def homComponentFormula {K : Type*} [Field K] {n : ℕ} (i d : ℕ)
    (F : SPFormula K n) : SPFormula K n :=
  SPFormula.sumOn (range (d + 1)) (fun j => lagrangeCoeff K d i j) fun j =>
    SPFormula.substFormula (scaleInput (j : K)) F

theorem polynomial_homComponentFormula {K : Type*} [Field K] [CharZero K] {n d : ℕ}
    {F : SPFormula K n} (hd : F.polynomial.totalDegree ≤ d) (i : ℕ) :
    (homComponentFormula i d F).polynomial = homogeneousComponent i F.polynomial := by
  rw [homComponentFormula, SPFormula.polynomial_sumOn, homogeneousComponent_eq_sum_scale hd i]
  refine sum_congr rfl fun j _ => ?_
  rw [SPFormula.polynomial_substFormula]
  simp only [polynomial_scaleInput]

theorem productDepth_homComponentFormula_le {K : Type*} [Field K] {n : ℕ} (i d : ℕ)
    (F : SPFormula K n) : (homComponentFormula i d F).productDepth ≤ F.productDepth :=
  SPFormula.productDepth_sumOn_le _ fun _ _ =>
    (SPFormula.productDepth_substFormula_le (B := 0)
      (fun k => (productDepth_scaleInput _ k).le) F).trans_eq (add_zero _)

theorem nodeCount_homComponentFormula_le {K : Type*} [Field K] {n : ℕ} (i d : ℕ)
    (F : SPFormula K n) :
    (homComponentFormula i d F).nodeCount ≤ (d + 1) * (2 * F.nodeCount) + 1 := by
  rw [homComponentFormula, SPFormula.nodeCount_sumOn]
  refine Nat.add_le_add_right ((sum_le_sum fun j _ => SPFormula.nodeCount_substFormula_le (S := 2)
    (fun k => (nodeCount_scaleInput _ k).le) (by norm_num) F).trans_eq ?_) 1
  rw [sum_const, card_range, smul_eq_mul, mul_comm 2]

/-! ### Partial derivatives in one variable (`lem: partial derivatives...`) -/

/-- The `r`-th iterated partial derivative with respect to the last variable `y = x_n`. -/
noncomputable def iteratedLastVarDeriv {R : Type*} [CommSemiring R] {n : ℕ} (r : ℕ)
    (f : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin (n + 1)) R :=
  lastVarDeriv^[r] f

theorem lastVariableEquiv_iteratedLastVarDeriv {R : Type*} [CommSemiring R] {n : ℕ} (r : ℕ)
    (f : MvPolynomial (Fin (n + 1)) R) :
    lastVariableEquiv R n (iteratedLastVarDeriv r f) =
      Polynomial.derivative^[r] (lastVariableEquiv R n f) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [iteratedLastVarDeriv, Function.iterate_succ_apply', Function.iterate_succ_apply',
      lastVariableEquiv_lastVarDeriv, ← ih]
    rfl

/-- **Explicit interpolation formula for iterated partial derivatives**
(`lem: partial derivatives with respect to one variable`, L577):
`∂^r f / ∂y^r = ∑_{i=0}^d y^i · ∑_{j=0}^d β_{i,j} f(x, j)` with `β_{i,j} ∈ F` of `poly(d)`
bit-complexity. -/
theorem iteratedLastVarDeriv_eq_interpolation {F : Type*} [Field F] [CharZero F] {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} (hf : f.degreeOf (Fin.last n) ≤ d) (r : ℕ) :
    let β : ℕ → ℕ → F := fun i j =>
      ((Nat.descFactorial (i + r) r : ℕ) : F) * lagrangeCoeff F d (i + r) j
    iteratedLastVarDeriv r f =
      ∑ i ∈ range (d + 1), X (Fin.last n) ^ i *
        (∑ j ∈ range (d + 1), C (β i j) *
          aeval (Fin.lastCases (C (j : F)) (fun k => X k.castSucc) :
            Fin (n + 1) → MvPolynomial (Fin (n + 1)) F) f) := by
  intro β
  apply (lastVariableEquiv F n).injective
  rw [lastVariableEquiv_iteratedLastVarDeriv, map_sum]
  set P := lastVariableEquiv F n f
  have hPdeg : P.natDegree ≤ d := by rwa [natDegree_lastVariableEquiv]
  have hDdeg : (Polynomial.derivative^[r] P).natDegree ≤ d :=
    (Polynomial.natDegree_iterate_derivative P r).trans (Nat.sub_le _ _ |>.trans hPdeg)
  rw [(Polynomial.derivative^[r] P).as_sum_range_C_mul_X_pow]
  have hsub : range ((Polynomial.derivative^[r] P).natDegree + 1) ⊆ range (d + 1) :=
    range_mono (Nat.succ_le_succ hDdeg)
  rw [sum_subset hsub (fun i _ hi => by
    have hgt : (Polynomial.derivative^[r] P).natDegree < i := by
      simp only [mem_range] at hi; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt])]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, lastVariableEquiv_X_last, map_sum, Polynomial.coeff_iterate_derivative]
  have hinterp := Lagrange.coeff_eq_sum_coeff_basis_smul_eval (K := F) (R := MvPolynomial (Fin n) F)
    (v := fun j : ℕ => (j : F)) (s := range (d + 1)) Nat.cast_injective.injOn
    (by rw [card_range]; omega) (i + r) (q := P)
  have hC : ∀ j : ℕ, lastVariableEquiv F n
      (aeval (Fin.lastCases (C (j : F)) (fun k => X k.castSucc) :
        Fin (n + 1) → MvPolynomial (Fin (n + 1)) F) f) =
      Polynomial.C (P.eval (C (j : F))) := by
    intro j
    have heq : (lastVariableEquiv F n).toRingHom.comp
        (aeval (Fin.lastCases (C (j : F)) (fun k => X k.castSucc) :
          Fin (n + 1) → MvPolynomial (Fin (n + 1)) F)).toRingHom =
        Polynomial.C.comp ((Polynomial.evalRingHom (C (j : F))).comp
          (lastVariableEquiv F n).toRingHom) := by
      refine ringHom_ext (fun a => by simp) (fun k => ?_)
      refine Fin.lastCases ?_ (fun m => ?_) k
      · simp
      · simp [lastVariableEquiv_X_castSucc]
    exact RingHom.congr_fun heq f
  simp only [map_mul, lastVariableEquiv_C, hC]
  rw [mul_comm (Polynomial.X ^ i)]
  have hsumC : ∑ j ∈ range (d + 1), Polynomial.C (C (β i j)) * Polynomial.C (P.eval (C (j : F))) =
      Polynomial.C (∑ j ∈ range (d + 1), C (β i j) * P.eval (C (j : F))) := by
    rw [map_sum]
    refine sum_congr rfl fun j _ => (Polynomial.C_mul).symm
  rw [hsumC]
  congr 2
  rw [hinterp, nsmul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [β]
  rw [smul_eq_C_mul, algebraMap_eq, lagrangeCoeff, map_mul, ← C_eq_natCast]
  ring

/-- Taylor-shift formula for `∂^r f / ∂y^r` via substituting `y ↦ y + j` (`j = 0, …, d`), which
preserves product-depth directly for all `k ≥ 0`. -/
theorem iteratedLastVarDeriv_eq_sum_shift {F : Type*} [Field F] [CharZero F] {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} (hf : f.degreeOf (Fin.last n) ≤ d) (r : ℕ) :
    iteratedLastVarDeriv r f =
      ∑ j ∈ range (d + 1), C ((r.factorial : F) * lagrangeCoeff F d r j) *
        aeval (Fin.lastCases (X (Fin.last n) + C (j : F)) (fun k => X k.castSucc) :
          Fin (n + 1) → MvPolynomial (Fin (n + 1)) F) f := by
  apply (lastVariableEquiv F n).injective
  rw [lastVariableEquiv_iteratedLastVarDeriv, map_sum]
  set P := lastVariableEquiv F n f
  -- Polynomial `Q(t) = P(y + t) ∈ (F[x][y])[t]` of degree at most `d` in `t`.
  let Q : Polynomial (Polynomial (MvPolynomial (Fin n) F)) :=
    Polynomial.taylor Polynomial.X (P.map Polynomial.C)
  have hQdeg : Q.natDegree ≤ d := by
    have h1 : Q.natDegree ≤ (P.map Polynomial.C).natDegree := by
      dsimp only [Q]
      rw [Polynomial.taylor_apply]
      have hdegX : (Polynomial.X +
          Polynomial.C (Polynomial.X : Polynomial (MvPolynomial (Fin n) F))).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      exact Polynomial.natDegree_comp_le.trans
        ((Nat.mul_le_mul_left _ hdegX).trans_eq (mul_one _))
    exact h1.trans (Polynomial.natDegree_map_le.trans (by rwa [natDegree_lastVariableEquiv]))
  have hQcoeff : Q.coeff r = Polynomial.hasseDeriv r P := by
    simp [Q, Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, Polynomial.eval_map,
      Polynomial.eval₂_C_X]
  have hQeval (c : F) : Q.eval (Polynomial.C (C c)) =
      lastVariableEquiv F n (aeval (Fin.lastCases (X (Fin.last n) + C c) (fun k => X k.castSucc) :
        Fin (n + 1) → MvPolynomial (Fin (n + 1)) F) f) := by
    have heq : ((Polynomial.evalRingHom (Polynomial.C (C c))).comp
        ((Polynomial.taylorAlgHom
          (Polynomial.X : Polynomial (MvPolynomial (Fin n) F))).toRingHom.comp
          ((Polynomial.mapRingHom Polynomial.C).comp (lastVariableEquiv F n).toRingHom))) =
        (lastVariableEquiv F n).toRingHom.comp
          (aeval (Fin.lastCases (X (Fin.last n) + C c) (fun k => X k.castSucc) :
            Fin (n + 1) → MvPolynomial (Fin (n + 1)) F)).toRingHom := by
      refine ringHom_ext (fun a => by simp) (fun k => ?_)
      refine Fin.lastCases ?_ (fun m => ?_) k
      · simp [add_comm]
      · simp [lastVariableEquiv_X_castSucc]
    exact RingHom.congr_fun heq f
  have hinterp := Lagrange.coeff_eq_sum_coeff_basis_smul_eval
    (K := F) (R := Polynomial (MvPolynomial (Fin n) F))
    (v := fun j : ℕ => (j : F)) (s := range (d + 1)) Nat.cast_injective.injOn
    (by rw [card_range]; omega) r (q := Q)
  rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply, ← hQcoeff, hinterp,
    Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, lastVariableEquiv_C, Polynomial.algebraMap_apply, algebraMap_eq, hQeval (j : F),
    nsmul_eq_mul, Algebra.smul_def, Polynomial.algebraMap_apply, algebraMap_eq]
  simp only [map_mul, lagrangeCoeff, ← Polynomial.C_eq_natCast, ← C_eq_natCast]
  ring

/-- Shift the last input `y ↦ y + c` while keeping the prefix inputs unchanged. -/
def shiftLastInput {K : Type*} [One K] {n : ℕ} (c : K) :
    Fin (n + 1) → SPFormula K (n + 1) :=
  Fin.lastCases (SPFormula.add ![1, c] ![.input (Fin.last n), SPFormula.const 1])
    (fun k => .input k.castSucc)

theorem shiftLastInput_last {K : Type*} [One K] {n : ℕ} (c : K) :
    shiftLastInput (n := n) c (Fin.last n) =
      SPFormula.add ![1, c] ![.input (Fin.last n), SPFormula.const 1] := by
  simp [shiftLastInput]

theorem shiftLastInput_castSucc {K : Type*} [One K] {n : ℕ} (c : K) (k : Fin n) :
    shiftLastInput (n := n) c k.castSucc = .input k.castSucc := by
  simp [shiftLastInput]

theorem polynomial_shiftLastInput {K : Type*} [CommSemiring K] {n : ℕ} (c : K)
    (i : Fin (n + 1)) :
    (shiftLastInput c i).polynomial =
      Fin.lastCases (X (Fin.last n) + C c) (fun k => X k.castSucc) i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [shiftLastInput, Fin.sum_univ_two]
  · simp [shiftLastInput]

theorem productDepth_shiftLastInput {K : Type*} [One K] {n : ℕ} (c : K) (i : Fin (n + 1)) :
    (shiftLastInput c i).productDepth = 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [shiftLastInput, Fin.lastCases_last, SPFormula.productDepth_add]
    exact Nat.le_zero.1 (Finset.sup_le fun j _ => by fin_cases j <;> simp)
  · simp [shiftLastInput]

theorem nodeCount_shiftLastInput_le {K : Type*} [One K] {n : ℕ} (c : K) (i : Fin (n + 1)) :
    (shiftLastInput c i).nodeCount ≤ 3 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [shiftLastInput, Fin.sum_univ_two]
  · simp [shiftLastInput]

/-- An `SPFormula` computing `∂^r F / ∂y^r` for a formula `F` of `y`-degree at most `d`
(`lem: partial derivatives with respect to one variable`, L579). -/
noncomputable def derivLastFormula {K : Type*} [Field K] {n : ℕ} (r d : ℕ)
    (F : SPFormula K (n + 1)) : SPFormula K (n + 1) :=
  SPFormula.sumOn (range (d + 1)) (fun j => (r.factorial : K) * lagrangeCoeff K d r j) fun j =>
    SPFormula.substFormula (shiftLastInput (j : K)) F

theorem spFormulaConstBit_derivLastFormula {n : ℕ} (r d : ℕ) (F : SPFormula ℚ (n + 1)) :
    spFormulaConstBit (derivLastFormula r d F) =
      (∑ j ∈ range (d + 1), ratBitComplexity ((r.factorial : ℚ) * lagrangeCoeff ℚ d r j)) +
        ∑ j ∈ range (d + 1),
          spFormulaConstBit (SPFormula.substFormula (shiftLastInput (j : ℚ)) F) := by
  rw [derivLastFormula, SPFormula.sumOn, spFormulaConstBit_add]
  congr 1
  · exact ((range (d + 1)).equivFin.symm.sum_comp fun j : range (d + 1) =>
      ratBitComplexity ((r.factorial : ℚ) * lagrangeCoeff ℚ d r j)).trans
      (Finset.sum_coe_sort (range (d + 1)) fun j =>
        ratBitComplexity ((r.factorial : ℚ) * lagrangeCoeff ℚ d r j))
  · exact ((range (d + 1)).equivFin.symm.sum_comp fun j : range (d + 1) =>
      spFormulaConstBit (SPFormula.substFormula (shiftLastInput (j : ℚ)) F)).trans
      (Finset.sum_coe_sort (range (d + 1)) fun j =>
        spFormulaConstBit (SPFormula.substFormula (shiftLastInput (j : ℚ)) F))

theorem polynomial_derivLastFormula {K : Type*} [Field K] [CharZero K] {n d : ℕ}
    {F : SPFormula K (n + 1)} (hd : F.polynomial.degreeOf (Fin.last n) ≤ d) (r : ℕ) :
    (derivLastFormula r d F).polynomial = iteratedLastVarDeriv r F.polynomial := by
  rw [derivLastFormula, SPFormula.polynomial_sumOn, iteratedLastVarDeriv_eq_sum_shift hd r]
  refine sum_congr rfl fun j _ => ?_
  rw [SPFormula.polynomial_substFormula]
  congr 1
  have hfun : (fun i => (shiftLastInput (j : K) i).polynomial) =
      (Fin.lastCases (X (Fin.last n) + C (j : K)) (fun k => X k.castSucc)) :=
    funext (polynomial_shiftLastInput (j : K))
  rw [hfun]

theorem productDepth_derivLastFormula_le {K : Type*} [Field K] {n : ℕ} (r d : ℕ)
    (F : SPFormula K (n + 1)) : (derivLastFormula r d F).productDepth ≤ F.productDepth :=
  SPFormula.productDepth_sumOn_le _ fun _ _ =>
    (SPFormula.productDepth_substFormula_le (B := 0)
      (fun k => (productDepth_shiftLastInput _ k).le) F).trans_eq (add_zero _)

theorem nodeCount_derivLastFormula_le {K : Type*} [Field K] {n : ℕ} (r d : ℕ)
    (F : SPFormula K (n + 1)) :
    (derivLastFormula r d F).nodeCount ≤ (d + 1) * (3 * F.nodeCount) + 1 := by
  rw [derivLastFormula, SPFormula.nodeCount_sumOn]
  refine Nat.add_le_add_right ((sum_le_sum fun j _ => SPFormula.nodeCount_substFormula_le (S := 3)
    (fun k => nodeCount_shiftLastInput_le _ k) (by norm_num) F).trans_eq ?_) 1
  rw [sum_const, card_range, smul_eq_mul, mul_comm 3]

/-- Exact paper size bound `≤ 8 * s * d ^ 3` (`lem: partial derivatives with respect to one
variable`, L579) whenever `1 ≤ d` and `F.nodeCount ≤ s`. -/
theorem nodeCount_derivLastFormula_le_eight {K : Type*} [Field K] {n r d s : ℕ}
    (hd : 1 ≤ d) {F : SPFormula K (n + 1)} (hs : F.nodeCount ≤ s) :
    (derivLastFormula r d F).nodeCount ≤ 8 * s * d ^ 3 := by
  have h1 : 1 ≤ F.nodeCount := Cslib.Circuits.Formula.nodeCount_pos F
  have h2 := nodeCount_derivLastFormula_le r d F
  have hd_le : d ≤ d ^ 3 := Nat.le_self_pow (by norm_num) d
  have hd3 : d + 1 ≤ 2 * d ^ 3 := by omega
  have hds : 1 ≤ s * d ^ 3 := by nlinarith
  nlinarith

/-! ### Resultant, Sylvester matrix, and Gauss's Lemma (`defn: resultant`,
`lem: resultant gcd property`, `lem: gauss lemma`) -/

/-- **The Sylvester matrix** `Γ` of `g` (degree `d`) and `h` (degree `D`) (`defn: resultant`,
L605–625): rows `0, …, d - 1` contain shifts of `h`, and rows `d, …, d + D - 1` contain shifts of
`g`. It is the transpose of Mathlib's `Polynomial.sylvester g h d D`. -/
def sylvesterMatrix {R : Type*} [Semiring R] (g h : Polynomial R) (d D : ℕ) :
    Matrix (Fin (d + D)) (Fin (d + D)) R :=
  (Polynomial.sylvester g h d D).transpose

/-- The determinant of the Sylvester matrix `Γ` equals Mathlib's `Polynomial.resultant`. -/
theorem det_sylvesterMatrix_eq_resultant {R : Type*} [CommRing R] (g h : Polynomial R) (d D : ℕ) :
    (sylvesterMatrix g h d D).det = Polynomial.resultant g h d D := by
  rw [sylvesterMatrix, Matrix.det_transpose, Polynomial.resultant]

/-- **Resultant and GCD** (`lem: resultant gcd property`, L628–633, Corollary 6.20 [GG13]):
over a UFD `R` with nonzero `g, h ∈ R[y]`, `deg_y(gcd(g, h)) ≥ 1 ↔ Res_y(g, h) = 0`. -/
theorem resultant_eq_zero_iff_natDegree_gcd_ge_one {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [UniqueFactorizationMonoid R] {g h : Polynomial R}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    1 ≤ (gcd g h).natDegree ↔ Polynomial.resultant g h = 0 := by
  classical
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have hres : Polynomial.resultant g h = 0 ↔
      Polynomial.resultant (g.map φ) (h.map φ) = 0 := by
    have hdeg_g : (g.map φ).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hφ g
    have hdeg_h : (h.map φ).natDegree = h.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hφ h
    have hmap : Polynomial.resultant (g.map φ) (h.map φ) = φ (Polynomial.resultant g h) := by
      have h0 := Polynomial.resultant_map_map g h g.natDegree h.natDegree φ
      conv_lhs at h0 => rw [← hdeg_g, ← hdeg_h]
      exact h0
    rw [hmap]
    exact ⟨fun h0 => by rw [h0, map_zero], fun h0 => hφ (h0.trans (map_zero φ).symm)⟩
  rw [hres, Polynomial.resultant_eq_zero_iff]
  have hgK : g.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 hg
  have hhK : h.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 hh
  simp only [hgK, ne_eq, not_false_eq_true, true_or, true_and]
  constructor
  · intro hdeg hcop
    set d := gcd g h
    have hd_dvd_g : d ∣ g := gcd_dvd_left g h
    have hd_dvd_h : d ∣ h := gcd_dvd_right g h
    have hdK_dvd_g : d.map φ ∣ g.map φ := Polynomial.map_dvd φ hd_dvd_g
    have hdK_dvd_h : d.map φ ∣ h.map φ := Polynomial.map_dvd φ hd_dvd_h
    have hunit : IsUnit (d.map φ) := hcop.isUnit_of_dvd' hdK_dvd_g hdK_dvd_h
    have hdeg0 : (d.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_map_eq_of_injective hφ] at hdeg0
    omega
  · intro hncop
    set dK : Polynomial K := EuclideanDomain.gcd (g.map φ) (h.map φ)
    have hdK_dvd_g : dK ∣ g.map φ := EuclideanDomain.gcd_dvd_left (g.map φ) (h.map φ)
    have hdK_dvd_h : dK ∣ h.map φ := EuclideanDomain.gcd_dvd_right (g.map φ) (h.map φ)
    have hdK_ne : dK ≠ 0 := fun h0 => hgK (by rw [h0, zero_dvd_iff] at hdK_dvd_g; exact hdK_dvd_g)
    have hdK_not_unit : ¬ IsUnit dK := by
      intro hu
      apply hncop
      obtain ⟨u, hu_eq⟩ := hu
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (g.map φ) (h.map φ)
      refine ⟨(u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA (g.map φ) (h.map φ),
        (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB (g.map φ) (h.map φ), ?_⟩
      calc (↑u⁻¹ * EuclideanDomain.gcdA (g.map φ) (h.map φ)) * g.map φ +
              (↑u⁻¹ * EuclideanDomain.gcdB (g.map φ) (h.map φ)) * h.map φ
          = ↑u⁻¹ * (g.map φ * EuclideanDomain.gcdA (g.map φ) (h.map φ) +
              h.map φ * EuclideanDomain.gcdB (g.map φ) (h.map φ)) := by ring
        _ = ↑u⁻¹ * dK := by rw [← hbez]
        _ = ↑u⁻¹ * ↑u := by rw [hu_eq]
        _ = 1 := Units.inv_mul u
    set d0 : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) dK
    have hd0_ne : d0 ≠ 0 := by
      rw [ne_eq, IsFractionRing.integerNormalization_eq_zero_iff]
      exact hdK_ne
    set d : Polynomial R := d0.primPart
    have hd_prim : d.IsPrimitive := Polynomial.isPrimitive_primPart d0
    have hd_not_unit : ¬ IsUnit d := fun hu =>
      hdK_not_unit (Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hdK_ne hu)
    have hd_deg_pos : 1 ≤ d.natDegree := by
      by_contra hlt
      have hd0_deg : d.natDegree = 0 := by omega
      have hdC : d = Polynomial.C (d.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0_deg
      have hu0 : IsUnit (d.coeff 0) := hd_prim (d.coeff 0) (by rw [← hdC])
      exact hd_not_unit (hdC ▸ hu0.map Polynomial.C)
    obtain ⟨b, hb, hb_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) dK
    have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hb
    have hcont_ne : d0.content ≠ 0 := Polynomial.content_eq_zero_iff.not.2 hd0_ne
    have hφb_ne : φ b ≠ 0 := fun h0 => hb_ne (hφ (h0.trans (map_zero φ).symm))
    have hφc_ne : φ d0.content ≠ 0 := fun h0 => hcont_ne (hφ (h0.trans (map_zero φ).symm))
    have hd_dvd_dK : d.map φ ∣ dK := by
      have hdecomp : d0 = Polynomial.C d0.content * d :=
        Polynomial.eq_C_content_mul_primPart d0
      have hmap_decomp : d0.map φ = Polynomial.C (φ d0.content) * d.map φ := by
        conv_lhs => rw [hdecomp]
        rw [Polynomial.map_mul, Polynomial.map_C]
      have hsmul : b • dK = Polynomial.C (φ b) * dK := by
        rw [Algebra.smul_def, Polynomial.algebraMap_apply]
      have heq : Polynomial.C (φ d0.content) * d.map φ = Polynomial.C (φ b) * dK := by
        rw [← hmap_decomp, hb_eq, hsmul]
      refine ⟨Polynomial.C ((φ b)⁻¹ * φ d0.content), ?_⟩
      calc dK = Polynomial.C ((φ b)⁻¹) * (Polynomial.C (φ b) * dK) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hφb_ne, map_one, one_mul]
        _ = Polynomial.C ((φ b)⁻¹) * (Polynomial.C (φ d0.content) * d.map φ) := by rw [← heq]
        _ = d.map φ * Polynomial.C ((φ b)⁻¹ * φ d0.content) := by
              rw [map_mul]; ring
    have hd_dvd_g : d ∣ g :=
      hd_prim.dvd_of_fraction_map_dvd_fraction_map (hd_dvd_dK.trans hdK_dvd_g)
    have hd_dvd_h : d ∣ h :=
      hd_prim.dvd_of_fraction_map_dvd_fraction_map (hd_dvd_dK.trans hdK_dvd_h)
    have hd_dvd_gcd : d ∣ gcd g h := dvd_gcd hd_dvd_g hd_dvd_h
    have hgcd_ne : gcd g h ≠ 0 := fun h0 => hg (by
      have := gcd_dvd_left g h; rw [h0, zero_dvd_iff] at this; exact this)
    exact hd_deg_pos.trans (Polynomial.natDegree_le_of_dvd hd_dvd_gcd hgcd_ne)

/-- **Resultant Bézout identity** (`lem: resultant gcd property`, L632):
whenever `deg g ≠ 0 ∨ deg h ≠ 0`, there exist `A, B ∈ R[y]` such that `A * g + B * h = Res(g, h)`.
-/
theorem resultant_bezout {R : Type*} [CommRing R] (g h : Polynomial R)
    (hdeg : g.natDegree ≠ 0 ∨ h.natDegree ≠ 0) :
    ∃ A B : Polynomial R, A * g + B * h = Polynomial.C (Polynomial.resultant g h) := by
  obtain ⟨A, B, -, -, hAB⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant g h le_rfl le_rfl hdeg
  exact ⟨A, B, by rw [mul_comm A g, mul_comm B h]; exact hAB⟩

/-- Compiling sharpness witness for the degree-0 boundary of `lem: resultant gcd property` (L632):
for `g = 2` and `h = 4` in `ℤ[y]`, both are nonzero of degree `0`, `Res_y(2, 4) = 1`, yet no
`A, B ∈ ℤ[y]` satisfy `A * 2 + B * 4 = 1`. -/
theorem resultant_bezout_deg_zero_counterexample :
    let g : Polynomial ℤ := Polynomial.C 2
    let h : Polynomial ℤ := Polynomial.C 4
    g ≠ 0 ∧ h ≠ 0 ∧ Polynomial.resultant g h = 1 ∧
      ¬ ∃ A B : Polynomial ℤ, A * g + B * h = Polynomial.C (Polynomial.resultant g h) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp [Polynomial.resultant]
  · rintro ⟨A, B, hAB⟩
    have hres : Polynomial.resultant (Polynomial.C (2 : ℤ)) (Polynomial.C (4 : ℤ)) = 1 := by
      simp [Polynomial.resultant]
    have h0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hAB
    rw [hres] at h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_C_zero] at h0
    omega

/-- **Gauss's Lemma** (`lem: gauss lemma`, L636–640, Corollary 6.10 [GG13]):
over a UFD `R` with fraction field `K`, a monic polynomial `f ∈ R[y]` is irreducible in `R[y]`
iff it is irreducible in `K[y]`. -/
theorem gauss_lemma_irreducible_iff {R K : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {f : Polynomial R} (hf : f.Monic) :
    Irreducible f ↔ Irreducible (f.map (algebraMap R K)) :=
  hf.isPrimitive.irreducible_iff_irreducible_map_fraction_map

/-- **Gauss's Lemma factorization corollary** (`lem: gauss lemma`, L639):
for a monic polynomial `f ∈ R[y]` over a UFD `R`, every monic irreducible factor of `f` in `K[y]`
is the image of a monic irreducible factor of `f` in `R[y]`, and the normalized factor multisets
agree under `Polynomial.map (algebraMap R K)`. -/
theorem gauss_lemma_factorization_cor {R K : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [NormalizedGCDMonoid R] [Field K] [NormalizedGCDMonoid K]
    [Algebra R K] [IsFractionRing R K] {f : Polynomial R} (hf : f.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors f).map (Polynomial.map (algebraMap R K)) =
      UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap R K)) := by
  classical
  let φ : R →+* K := algebraMap R K
  have hf0 : f ≠ 0 := hf.ne_zero
  have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hf0
  have hmon_fac : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors f, p.Monic := by
    intro p hp
    have hdvd : p ∣ f := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
    have hunit : IsUnit p.leadingCoeff := by
      obtain ⟨q, hq⟩ := hdvd
      have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hq, hf.leadingCoeff]
      exact IsUnit.of_mul_eq_one _ hlc
    have hnorm : normalize p = p := UniqueFactorizationMonoid.normalize_normalized_factor p hp
    have hlc_norm : (normalize p).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_normalize, normalize_eq_one.2 hunit]
    rwa [hnorm] at hlc_norm
  have hmap_irr : ∀ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).map (Polynomial.map φ),
      Irreducible q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    exact (gauss_lemma_irreducible_iff (hmon_fac p hp)).1
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp)
  have hmap_norm : ∀ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).map (Polynomial.map φ),
      normalize q = q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    exact ((hmon_fac p hp).map φ).normalize_eq_self
  have hmap_prod : ((UniqueFactorizationMonoid.normalizedFactors f).map (Polynomial.map φ)).prod =
      f.map φ := by
    rw [← Polynomial.map_multiset_prod]
    obtain ⟨u, hu⟩ := hprod
    have hprod_monic : (UniqueFactorizationMonoid.normalizedFactors f).prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic
        (UniqueFactorizationMonoid.normalizedFactors f) id fun p hp => hmon_fac p hp
    have hu1 : (u : Polynomial R) = 1 := by
      have hdeg0 : (u : Polynomial R).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hlc : (u : Polynomial R).leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hu
        rw [Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul, hf.leadingCoeff] at this
        exact this
      rw [Polynomial.leadingCoeff, hdeg0] at hlc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hlc, map_one]
    rw [hu1, mul_one] at hu
    rw [hu]
  rw [← hmap_prod, UniqueFactorizationMonoid.normalizedFactors_prod_eq _ hmap_irr]
  exact (Multiset.map_id' _).symm.trans (Multiset.map_congr rfl fun q hq => (hmap_norm q hq).symm)

/-! ### Rank of `M† M` over `ℂ(x)` (`lem:rank-of-M-transpose-M`) -/

/-- Entrywise coefficient-conjugate transpose of a matrix of complex multivariate polynomials:
`(polyConjTranspose M)_{i, j}` conjugates the coefficients in `ℂ` while keeping variables formal. -/
noncomputable def polyConjTranspose {n r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) ℂ)) :
    Matrix (Fin c) (Fin r) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun i j => MvPolynomial.map (starRingEnd ℂ) (M j i)

@[simp] theorem polyConjTranspose_apply {n r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) ℂ)) (i : Fin c) (j : Fin r) :
    polyConjTranspose M i j = MvPolynomial.map (starRingEnd ℂ) (M j i) := by
  simp [polyConjTranspose]

private theorem eval_ofReal_map_conj {n : ℕ} (a : Fin n → ℝ) (p : MvPolynomial (Fin n) ℂ) :
    eval (fun i => (a i : ℂ)) (MvPolynomial.map (starRingEnd ℂ) p) =
      starRingEnd ℂ (eval (fun i => (a i : ℂ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem exists_real_eval_ne_zero {n : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p ≠ 0) :
    ∃ a : Fin n → ℝ, eval (fun i => (a i : ℂ)) p ≠ 0 := by
  by_contra! hall
  apply hp
  have hinf : Set.Infinite (Set.range (Complex.ofReal : ℝ → ℂ)) :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  refine MvPolynomial.funext_set (s := fun _ => Set.range (Complex.ofReal : ℝ → ℂ))
    (fun _ => hinf) ?_
  intro x hx
  have hreal : ∀ i, ∃ r : ℝ, (r : ℂ) = x i := fun i => hx i (Set.mem_univ i)
  choose a ha using hreal
  have hxeq : x = fun i => (a i : ℂ) := funext fun i => (ha i).symm
  rw [hxeq, hall a, map_zero]

/-- **Rank of `M† M` over `ℂ(x)`** (`lem:rank-of-M-transpose-M`, L724–734):
if `M` is an `r × c` matrix over `ℂ[x]` whose rank over `ℂ(x)` equals `c`, then `M† M` has
nonzero determinant in `ℂ[x]` and rank `c` over `ℂ(x)`. -/
theorem rank_polyConjTranspose_mul_self {n r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) ℂ))
    (hrank : (M.map (algebraMap (MvPolynomial (Fin n) ℂ)
      (FractionRing (MvPolynomial (Fin n) ℂ)))).rank = c) :
    (polyConjTranspose M * M).det ≠ 0 ∧
      ((polyConjTranspose M * M).map (algebraMap (MvPolynomial (Fin n) ℂ)
        (FractionRing (MvPolynomial (Fin n) ℂ)))).rank = c := by
  let K := FractionRing (MvPolynomial (Fin n) ℂ)
  let φ : MvPolynomial (Fin n) ℂ →+* K := algebraMap _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  obtain ⟨rows0, cols0, hrows0, hcols0, hdetK0⟩ :=
    Matrix.exists_submatrix_det_ne_zero (M.map φ)
  let eR : Fin c ≃ Fin (M.map φ).rank := finCongr hrank.symm
  let rows : Fin c → Fin r := rows0 ∘ eR
  let cols : Fin c → Fin c := cols0 ∘ eR
  have hcols : Function.Injective cols := hcols0.comp eR.injective
  have hdetK : ((M.map φ).submatrix rows cols).det ≠ 0 := by
    have hsub : (M.map φ).submatrix rows cols = ((M.map φ).submatrix rows0 cols0).submatrix eR eR :=
      rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hdetK0
  let eCol : Fin c ≃ Fin c := Equiv.ofBijective cols (Finite.injective_iff_bijective.1 hcols)
  have hdetSub : (M.submatrix rows id).det ≠ 0 := by
    intro h0
    apply hdetK
    have h1 : (M.map φ).submatrix rows cols =
        (((M.submatrix rows id).map φ).transpose.submatrix eCol id).transpose := by
      ext i j; rfl
    rw [h1, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
    have hmap0 : ((M.submatrix rows id).map φ).det = 0 := by
      change (φ.mapMatrix (M.submatrix rows id)).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    rw [hmap0, mul_zero]
  obtain ⟨a, ha⟩ := exists_real_eval_ne_zero hdetSub
  let ev : MvPolynomial (Fin n) ℂ →+* ℂ := eval (fun i => (a i : ℂ))
  let N : Matrix (Fin r) (Fin c) ℂ := M.map ev
  have hNsub : (N.submatrix rows id).det ≠ 0 := by
    have hmap : N.submatrix rows id = ev.mapMatrix (M.submatrix rows id) := by ext i j; rfl
    rw [hmap, ← RingHom.map_det]
    exact ha
  have hNrank : N.rank = c := by
    apply le_antisymm
    · exact Matrix.rank_le_width N
    · have h1 : (N.submatrix rows id).rank = c := by
        rw [Matrix.rank_of_det_ne_zero hNsub, Fintype.card_fin]
      calc c = (N.submatrix rows id).rank := h1.symm
        _ ≤ N.rank := Matrix.rank_submatrix_le N rows id
  have hNinj : Function.Injective N.mulVecLin := by
    refine LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 ?_)
    have hdim := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    change Module.finrank ℂ (LinearMap.range N.mulVecLin) = c at hNrank
    rw [hNrank, Module.finrank_pi, Fintype.card_fin] at hdim
    omega
  have hNNinj : Function.Injective (N.conjTranspose * N).mulVecLin := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hdot0 : dotProduct (star v) ((N.conjTranspose * N).mulVec v) = 0 := by
      rw [hv, dotProduct_zero]
    have hdot_eq : dotProduct (star v) ((N.conjTranspose * N).mulVec v) =
        ∑ i : Fin r, ((Complex.normSq (N.mulVec v i) : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hvec : Matrix.vecMul (star v) N.conjTranspose = star (N.mulVec v) := by
        ext i
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul, mul_comm]
      rw [hvec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hdot_eq] at hdot0
    have hre0 : ∑ i : Fin r, Complex.normSq (N.mulVec v i) = 0 := by
      have := congrArg Complex.re hdot0
      simpa [Complex.re_sum] using this
    have hNv0 : N.mulVecLin v = 0 := by
      ext i
      have hsq0 : Complex.normSq (N.mulVec v i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1 hre0 i (mem_univ i)
      exact Complex.normSq_eq_zero.1 hsq0
    exact hNinj (hNv0.trans (map_zero N.mulVecLin).symm)
  have hNNdet : (N.conjTranspose * N).det ≠ 0 := by
    have hu : IsUnit (N.conjTranspose * N) := Matrix.mulVec_injective_iff_isUnit.1 hNNinj
    exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have hevProd : ev.mapMatrix (polyConjTranspose M * M) = N.conjTranspose * N := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul,
      polyConjTranspose, Matrix.of_apply, Matrix.conjTranspose_apply, N, ev, Complex.star_def,
      eval_ofReal_map_conj]
  have hdetPoly : (polyConjTranspose M * M).det ≠ 0 := by
    intro h0
    apply hNNdet
    rw [← hevProd, ← RingHom.map_det, h0, map_zero]
  refine ⟨hdetPoly, ?_⟩
  have hdetK' : ((polyConjTranspose M * M).map φ).det ≠ 0 := by
    change (φ.mapMatrix (polyConjTranspose M * M)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun h0 => hdetPoly (hφ (h0.trans (map_zero φ).symm))
  rw [Matrix.rank_of_det_ne_zero hdetK', Fintype.card_fin]

/-- Rational specialization of `lem:rank-of-M-transpose-M`: over `ℚ[x]`, if `M` has full column
rank `c` over `ℚ(x)`, then `Mᵀ * M` has nonzero determinant in `ℚ[x]` and rank `c` over `ℚ(x)`. -/
theorem det_transpose_mul_self_rat_ne_zero {n r c : ℕ}
    (M : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) ℚ))
    (hrank : (M.map (algebraMap (MvPolynomial (Fin n) ℚ)
      (FractionRing (MvPolynomial (Fin n) ℚ)))).rank = c) :
    (M.transpose * M).det ≠ 0 := by
  let ι : ℚ →+* ℂ := Rat.castHom ℂ
  let mapC : MvPolynomial (Fin n) ℚ →+* MvPolynomial (Fin n) ℂ := MvPolynomial.map ι
  have hmapC_inj : Function.Injective mapC := MvPolynomial.map_injective ι Rat.cast_injective
  let MC : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) ℂ) := M.map mapC
  have hconj : polyConjTranspose MC = MC.transpose := by
    ext i j
    simp only [polyConjTranspose, Matrix.of_apply, Matrix.transpose_apply, MC, Matrix.map_apply,
      mapC, MvPolynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp ι = ι := by
      apply RingHom.ext
      intro q
      simp [ι]
    rw [hcomp]
  let KQ := FractionRing (MvPolynomial (Fin n) ℚ)
  let KC := FractionRing (MvPolynomial (Fin n) ℂ)
  let φQ : MvPolynomial (Fin n) ℚ →+* KQ := algebraMap _ _
  let φC : MvPolynomial (Fin n) ℂ →+* KC := algebraMap _ _
  let liftC : KQ →+* KC := IsFractionRing.map (A := MvPolynomial (Fin n) ℚ)
    (B := MvPolynomial (Fin n) ℂ) (K := KQ) (L := KC) hmapC_inj
  obtain ⟨rows0, cols0, _, _, hdetQ0⟩ := Matrix.exists_submatrix_det_ne_zero (M.map φQ)
  let eR : Fin c ≃ Fin (M.map φQ).rank := finCongr hrank.symm
  let rows : Fin c → Fin r := rows0 ∘ eR
  let cols : Fin c → Fin c := cols0 ∘ eR
  have hdetQ : ((M.map φQ).submatrix rows cols).det ≠ 0 := by
    have hsub : (M.map φQ).submatrix rows cols =
        ((M.map φQ).submatrix rows0 cols0).submatrix eR eR := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hdetQ0
  have hrankC : (MC.map φC).rank = c := by
    apply le_antisymm
    · exact Matrix.rank_le_width _
    · have hsub : ((MC.map φC).submatrix rows cols).det ≠ 0 := by
        have hcomp : MC.map φC = (M.map φQ).map liftC := by
          ext i j
          simp only [Matrix.map_apply, MC, liftC, φQ, φC, IsFractionRing.map]
          exact (IsLocalization.map_eq _ (M i j)).symm
        rw [hcomp]
        have hsub' : ((M.map φQ).map liftC).submatrix rows cols =
            liftC.mapMatrix ((M.map φQ).submatrix rows cols) := by ext i j; rfl
        rw [hsub', ← RingHom.map_det]
        exact map_ne_zero_of_mem_nonZeroDivisors liftC liftC.injective
          (mem_nonZeroDivisors_of_ne_zero hdetQ)
      have h1 : ((MC.map φC).submatrix rows cols).rank = c := by
        rw [Matrix.rank_of_det_ne_zero hsub, Fintype.card_fin]
      calc c = ((MC.map φC).submatrix rows cols).rank := h1.symm
        _ ≤ (MC.map φC).rank := Matrix.rank_submatrix_le (MC.map φC) rows cols
  have hdetC := (rank_polyConjTranspose_mul_self MC hrankC).1
  rw [hconj] at hdetC
  intro h0
  apply hdetC
  have hm : MC.transpose * MC = mapC.mapMatrix (M.transpose * M) := by
    ext i j
    simp [MC, Matrix.mul_apply, map_sum, map_mul]
  rw [hm, ← RingHom.map_det, h0, map_zero]

/-! ### Irreducibility under linear variable shifts (`lem: irreducibility-under-shifts`) -/

/-- The substitution `g(x) ↦ g(x + a · y)` mapping `F[x_1, …, x_n]` into `F[x_1, …, x_n, y]`. -/
noncomputable def shiftLastVar {F : Type*} [CommRing F] {n : ℕ} (a : Fin n → F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin (n + 1)) F :=
  aeval fun i => X i.castSucc + C (a i) * X (Fin.last n)

@[simp] theorem shiftLastVar_X {F : Type*} [CommRing F] {n : ℕ} (a : Fin n → F) (i : Fin n) :
    shiftLastVar a (X i) = X i.castSucc + C (a i) * X (Fin.last n) := by
  simp [shiftLastVar]

/-- The invertible linear automorphism `(x, y) ↦ (x + a · y, y)` of `F[x, y]`. -/
noncomputable def shiftLastVarEquiv {F : Type*} [CommRing F] {n : ℕ} (a : Fin n → F) :
    MvPolynomial (Fin (n + 1)) F ≃ₐ[F] MvPolynomial (Fin (n + 1)) F :=
  AlgEquiv.ofAlgHom
    (aeval (Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc + C (a i) * X (Fin.last n)))
    (aeval (Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc - C (a i) * X (Fin.last n)))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp)

theorem shiftLastVar_eq_equiv_rename {F : Type*} [CommRing F] {n : ℕ} (a : Fin n → F)
    (g : MvPolynomial (Fin n) F) :
    shiftLastVar a g = shiftLastVarEquiv a (rename Fin.castSucc g) := by
  have h : shiftLastVar a = (shiftLastVarEquiv a).toAlgHom.comp (rename Fin.castSucc) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftLastVar, shiftLastVarEquiv]
  exact AlgHom.congr_fun h g

/-- **Irreducibility under linear shifts** (`lem: irreducibility-under-shifts`, L739–747):
if `g(x) ∈ F[x]` is irreducible, then `g(x + a · y) ∈ F[x, y]` is irreducible for every `a ∈ Fⁿ`.
-/
theorem irreducible_shiftLastVar {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    {g : MvPolynomial (Fin n) F} (hg : Irreducible g) :
    Irreducible (shiftLastVar a g) := by
  rw [shiftLastVar_eq_equiv_rename]
  have hren : Irreducible (rename Fin.castSucc g) := by
    rw [← MulEquiv.irreducible_iff (f := (lastVariableEquiv F n).toMulEquiv)]
    have hC : lastVariableEquiv F n (rename Fin.castSucc g) = Polynomial.C g := by
      have h : (lastVariableEquiv F n).toAlgHom.comp (rename Fin.castSucc) =
          (Polynomial.CAlgHom (R := F)).comp (AlgHom.id F _) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [lastVariableEquiv_X_castSucc]
      exact AlgHom.congr_fun h g
    change Irreducible (lastVariableEquiv F n (rename Fin.castSucc g))
    rw [hC]
    refine ⟨fun hu => hg.not_isUnit (Polynomial.isUnit_C.1 hu), fun p q hpq => ?_⟩
    have hp0 : p ≠ 0 := fun h0 => hg.ne_zero (Polynomial.C_eq_zero.1 (by rw [hpq, h0, zero_mul]))
    have hq0 : q ≠ 0 := fun h0 => hg.ne_zero (Polynomial.C_eq_zero.1 (by rw [hpq, h0, mul_zero]))
    have hdeg0 : p.natDegree + q.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, Polynomial.natDegree_C]
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hgmul : g = p.coeff 0 * q.coeff 0 :=
      Polynomial.C_injective (by
        calc Polynomial.C g = p * q := hpq
          _ = Polynomial.C (p.coeff 0) * Polynomial.C (q.coeff 0) := by rw [← hpC, ← hqC]
          _ = Polynomial.C (p.coeff 0 * q.coeff 0) := (map_mul Polynomial.C _ _).symm)
    rcases hg.isUnit_or_isUnit hgmul with hu | hu
    · exact Or.inl (hpC ▸ Polynomial.isUnit_C.2 hu)
    · exact Or.inr (hqC ▸ Polynomial.isUnit_C.2 hu)
  exact (MulEquiv.irreducible_iff (f := (shiftLastVarEquiv a).toMulEquiv)).2 hren

/-! ### Multiplicity reduction under `y`-derivatives (§2 & §5.2) -/

private theorem iterated_deriv_pow_mul {R : Type*} [CommRing R] {g h : Polynomial R}
    (k j : ℕ) (hjk : j ≤ k) :
    ∃ q : Polynomial R,
      Polynomial.derivative^[j] (g ^ k * h) =
        g ^ (k - j) * (Polynomial.C ((Nat.descFactorial k j : ℕ) : R) *
          g.derivative ^ j * h + g * q) := by
  induction j with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le hjk)
    rw [Function.iterate_succ_apply', hq]
    set m := k - j
    have hm : 1 ≤ m := by omega
    have hm_sub : m - 1 = k - (j + 1) := by omega
    have hpow : g ^ m = g ^ (k - (j + 1)) * g := by
      rw [← pow_succ, ← hm_sub, Nat.sub_add_cancel hm]
    have hderiv_pow : (g ^ m).derivative =
        Polynomial.C (m : R) * g ^ (k - (j + 1)) * g.derivative := by
      rw [Polynomial.derivative_pow, hm_sub]
    set A := Polynomial.C ((Nat.descFactorial k j : ℕ) : R) * g.derivative ^ j * h + g * q
    refine ⟨Polynomial.C (m : R) * g.derivative * q + A.derivative, ?_⟩
    rw [Polynomial.derivative_mul, hderiv_pow, hpow]
    have hdesc : Nat.descFactorial k (j + 1) = m * Nat.descFactorial k j := by
      rw [Nat.descFactorial_succ, mul_comm]
    have hCdesc : Polynomial.C ((Nat.descFactorial k (j + 1) : ℕ) : R) =
        Polynomial.C (m : R) * Polynomial.C ((Nat.descFactorial k j : ℕ) : R) := by
      rw [hdesc, Nat.cast_mul, map_mul]
    rw [hCdesc]
    simp only [A, pow_succ]
    ring

/-- **Multiplicity reduction by `y`-derivatives** (§2 L192 & §5.2 L538):
in characteristic zero, if `f = g ^ k * h` with `1 ≤ k`, `g` irreducible, `g ∤ h`, and
`1 ≤ deg_y(g)`, then `g` divides `∂_y^{k - 1} f` with exact multiplicity `1`
(i.e. `g ∣ ∂_y^{k - 1} f` and `g ^ 2 ∤ ∂_y^{k - 1} f`). -/
theorem multiplicity_one_iteratedLastVarDeriv {F : Type*} [Field F] [CharZero F] {n k : ℕ}
    (hk : 1 ≤ k) {f g h : MvPolynomial (Fin (n + 1)) F} (hfac : f = g ^ k * h)
    (hgirr : Irreducible g) (hndvd : ¬ g ∣ h) (hdeg : 1 ≤ g.degreeOf (Fin.last n)) :
    g ∣ iteratedLastVarDeriv (k - 1) f ∧ ¬ g ^ 2 ∣ iteratedLastVarDeriv (k - 1) f := by
  let e := lastVariableEquiv F n
  set G := e g
  set H := e h
  have hGirr : Irreducible G := (MulEquiv.irreducible_iff (f := e.toMulEquiv)).2 hgirr
  have hGprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hGirr
  have hGndvdH : ¬ G ∣ H := fun hd => hndvd (by
    obtain ⟨q, hq⟩ := hd
    exact ⟨e.symm q, by apply e.injective; rw [map_mul, e.apply_symm_apply]; exact hq⟩)
  obtain ⟨q, hq⟩ := iterated_deriv_pow_mul (g := G) (h := H) k (k - 1) (Nat.sub_le k 1)
  have hsub : k - (k - 1) = 1 := by omega
  have hdesc : Nat.descFactorial k (k - 1) = k.factorial := by
    cases k with
    | zero => omega
    | succ m =>
      have h1 := Nat.descFactorial_self (m + 1)
      rw [Nat.descFactorial_succ] at h1
      simpa [Nat.sub_self] using h1
  rw [hsub, pow_one, hdesc] at hq
  have hiter : e (iteratedLastVarDeriv (k - 1) f) =
      G * (Polynomial.C (C (k.factorial : F)) * G.derivative ^ (k - 1) * H + G * q) := by
    rw [lastVariableEquiv_iteratedLastVarDeriv, hfac, map_mul, map_pow]
    simpa [Polynomial.C_eq_natCast, map_natCast] using hq
  constructor
  · refine ⟨e.symm (Polynomial.C (C (k.factorial : F)) * G.derivative ^ (k - 1) * H + G * q), ?_⟩
    apply e.injective
    rw [map_mul, e.apply_symm_apply]
    exact hiter
  · intro hdvd2
    obtain ⟨w, hw⟩ := hdvd2
    have hew : G * (Polynomial.C (C (k.factorial : F)) * G.derivative ^ (k - 1) * H + G * q) =
        G * (G * e w) := by
      rw [← hiter, hw, map_mul, map_pow, sq, mul_assoc]
    have hcancel : Polynomial.C (C (k.factorial : F)) * G.derivative ^ (k - 1) * H + G * q =
        G * e w := mul_left_cancel₀ hGirr.ne_zero hew
    have hGdvd : G ∣ Polynomial.C (C (k.factorial : F)) * G.derivative ^ (k - 1) * H := by
      refine ⟨e w - q, ?_⟩
      linear_combination hcancel
    have hfac_unit : IsUnit (Polynomial.C (C (k.factorial : F)) :
        Polynomial (MvPolynomial (Fin n) F)) := by
      have hk0 : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      exact (isUnit_iff_ne_zero.2 hk0).map (Polynomial.C.comp C)
    have hGdvd' : G ∣ G.derivative ^ (k - 1) * H := by
      rw [mul_assoc] at hGdvd
      exact (hfac_unit.dvd_mul_left).1 hGdvd
    rcases hGprime.dvd_or_dvd hGdvd' with hGd | hGH
    · have hGd1 : G ∣ G.derivative := hGprime.dvd_of_dvd_pow hGd
      have hGdeg : 1 ≤ G.natDegree := by rwa [natDegree_lastVariableEquiv]
      have hGderiv_ne : G.derivative ≠ 0 := by
        intro h0
        have hlc := congrArg (fun p : Polynomial (MvPolynomial (Fin n) F) =>
          p.coeff (G.natDegree - 1)) h0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hGdeg] at hlc
        have hcast : ((G.natDegree - 1 : ℕ) : MvPolynomial (Fin n) F) + 1 =
            ((G.natDegree : ℕ) : MvPolynomial (Fin n) F) := by
          norm_cast
          omega
        rw [hcast] at hlc
        have hlc_ne : G.coeff G.natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.2 hGirr.ne_zero
        have hnat_ne : ((G.natDegree : ℕ) : MvPolynomial (Fin n) F) ≠ 0 := by
          rw [← C_eq_natCast]
          exact C_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))
        exact mul_ne_zero hlc_ne hnat_ne hlc
      have hle : G.natDegree ≤ G.derivative.natDegree :=
        Polynomial.natDegree_le_of_dvd hGd1 hGderiv_ne
      have hlt : G.derivative.natDegree < G.natDegree :=
        Polynomial.natDegree_derivative_lt (by omega)
      omega
    · exact hGndvdH hGH


end Papers.arxiv_2403_01965

end
