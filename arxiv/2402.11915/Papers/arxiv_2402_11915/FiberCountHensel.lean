module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2402_11915.Defs
public import Papers.arxiv_2402_11915.Lecerf

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_11915.HypothesisH

/-!
# Explicit Polynomial Hensel Normalization for Bivariate Indecomposable Polynomials

This module provides affine normalization of bivariate indecomposable polynomials over an
algebraically closed field of arbitrary characteristic together with the explicit polynomial
Hensel numerator recurrence `henselScaled` and its specialized power-series root
`henselSpecSeries` used in `FiberCount.lean`.

## Main definitions

* `tupleSumSet`: finite set of `j`-tuples summing to `r`.
* `henselScaled`: polynomial Hensel numerator in `K[u]` scaled by `(q'(u))^(2m-1)`.
* `henselSpecSeries`: specialized Hensel root series over any field extension `E`.

## Main results

* `normalize_biv_indecomposable`: affine coordinate change putting any indecomposable bivariate
  polynomial into `y`-monic degree-`d` form with nonvanishing `y`-derivative at `x = 0`.
* `natDegree_henselScaled_le`: degree bound on `henselScaled`.
* `coeff_henselSpecSeries_mul_pow`: numerator evaluation identity for `henselSpecSeries`.
* `eval_henselSpecSeries_eq_zero`: `f₁(X, henselSpecSeries) = 0` in `E[[X]]`.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 1. Affine Normalization of Indecomposable Bivariate Polynomials -/

/-- Every algebraically closed field is infinite. -/
private lemma infinite_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] : Infinite K := by
  refine Infinite.of_not_fintype fun hfin ↦ ?_
  let _ := hfin
  let P : Polynomial K := (∏ a : K, (Polynomial.X - Polynomial.C a)) + 1
  have hP_deg : P.natDegree = Fintype.card K := by
    have hprod_mon : (∏ a : K, (Polynomial.X - Polynomial.C a)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hprod_deg : (∏ a : K, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card K := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hlt :
        (1 : Polynomial K).natDegree < (∏ a : K, (Polynomial.X - Polynomial.C a)).natDegree := by
      rw [Polynomial.natDegree_one, hprod_deg]; exact Fintype.card_pos
    dsimp [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hprod_deg]
  have hP_ne0 : P.degree ≠ 0 := by
    have hne : P ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hP_deg
      exact Fintype.card_ne_zero hP_deg.symm
    rw [Polynomial.degree_eq_natDegree hne, hP_deg]
    exact_mod_cast Fintype.card_ne_zero
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hP_ne0
  have hev : P.eval r = 1 := by
    dsimp [P]
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp), zero_add]
  exact one_ne_zero (hev.symm.trans hr)

/-- Over an algebraically closed field, any nonzero univariate polynomial has a non-root. -/
private lemma exists_eval_ne_zero_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {p : Polynomial K} (hp : p ≠ 0) : ∃ a : K, p.eval a ≠ 0 := by
  classical
  have := infinite_of_isAlgClosed K
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  refine ⟨a, fun h0 ↦ ha ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact h0

/-- Over an algebraically closed field, any nonzero bivariate polynomial has a non-zero point. -/
private lemma exists_biv_eval_ne_zero_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) : ∃ x : Fin 2 → K, MvPolynomial.eval x f ≠ 0 := by
  let P : Polynomial (Polynomial K) := bivToPolyXY f
  have hP_ne : P ≠ 0 :=
    fun h0 ↦ hf (bivToPolyXY_injective (h0.trans (by simp [bivToPolyXY_eq_map])))
  obtain ⟨k, hk⟩ : ∃ k, P.coeff k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP_ne (by ext k a; simp [hall k])
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_isAlgClosed hk
  let Pa : Polynomial K := P.map (Polynomial.evalRingHom a)
  have hPa_ne : Pa ≠ 0 := fun h0 ↦ ha (by
    have := congr_arg (fun q : Polynomial K ↦ q.coeff k) h0
    simpa [Pa, Polynomial.coeff_map] using this)
  obtain ⟨b, hb⟩ := exists_eval_ne_zero_of_isAlgClosed hPa_ne
  refine ⟨![a, b], fun h0 ↦ hb ?_⟩
  have hev : ∀ g : MvPolynomial (Fin 2) K,
      ((bivToPolyXY g).map (Polynomial.evalRingHom a)).eval b = MvPolynomial.eval ![a, b] g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      have hC : bivToPolyXY (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
        rw [bivToPolyXY_eq_map]
        have hcomm := AlgEquiv.commutes (finLastEquiv K 1) r
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
          (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
        have h1 : finLastEquiv K 1 (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
          simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
        rw [h1]; simp
      rw [hC]; simp
    | add p q hp hq =>
      rw [bivToPolyXY_add, Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [bivToPolyXY_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
      congr 1
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · have hX0 : bivToPolyXY (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) =
            Polynomial.C Polynomial.X := by
          rw [bivToPolyXY_eq_map, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
            finLastEquiv_X_castSucc, Polynomial.map_C]
          simp
        rw [hX0]; simp
      · rw [Fin.eq_zero j', show (0 : Fin 1).succ = 1 from rfl]
        have hX1 : bivToPolyXY (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = Polynomial.X := by
          rw [bivToPolyXY_eq_map, show (1 : Fin 2) = Fin.last 1 from rfl, finLastEquiv_X_last,
            Polynomial.map_X]
        rw [hX1]; simp
  rw [show Pa.eval b = MvPolynomial.eval ![a, b] f from hev f, h0]

/-- Over an algebraically closed field, any indecomposable bivariate polynomial has a nonzero
partial derivative (in arbitrary characteristic). -/
private lemma exists_pderiv_ne_zero_of_isIndecomposable_algClosed {K : Type*} [Field K]
    [IsAlgClosed K] {f : MvPolynomial (Fin 2) K} (hind : IsIndecomposable f) :
    MvPolynomial.pderiv 0 f ≠ 0 ∨ MvPolynomial.pderiv 1 f ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨h0, h1⟩ := hall
  obtain ⟨p, hp⟩ := CharP.exists K
  by_cases hp0 : p = 0
  · subst hp0
    have : CharZero K := CharP.charP_to_charZero K
    have hdeg0 : f.totalDegree = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      have hmz : ∀ j : Fin 2, m j = 0 := fun j ↦ by
        have hdj : MvPolynomial.pderiv j f = 0 := by fin_cases j <;> assumption
        by_contra hmj
        have hc := congr_arg
          (fun q : MvPolynomial (Fin 2) K ↦ q.coeff (m - Finsupp.single j 1)) hdj
        rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmj))] at hc
        have hm_sub : ((m - Finsupp.single j 1 : Fin 2 →₀ ℕ) j : K) + 1 = (m j : K) := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          have hnat : m j - 1 + 1 = m j := by omega
          simpa using congr_arg (Nat.cast (R := K)) hnat
        rw [hm_sub] at hc
        have hne : (m j : K) ≠ 0 := Nat.cast_ne_zero.mpr hmj
        exact (MvPolynomial.mem_support_iff.mp hm) ((mul_eq_zero.mp hc).resolve_right hne)
      rw [show m = 0 from Finsupp.ext hmz]; simp
    have := hind.1; omega
  · have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp0
    have hdvd : ∀ m ∈ f.support, p ∣ m 0 ∧ p ∣ m 1 := by
      intro m hm
      have hd : ∀ j : Fin 2, p ∣ m j := fun j ↦ by
        by_cases hmj : m j = 0
        · rw [hmj]; exact dvd_zero p
        · have hdj : MvPolynomial.pderiv j f = 0 := by fin_cases j <;> assumption
          have hc := congr_arg
            (fun q : MvPolynomial (Fin 2) K ↦ q.coeff (m - Finsupp.single j 1)) hdj
          rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv,
            tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmj))]
              at hc
          have hm_sub : ((m - Finsupp.single j 1 : Fin 2 →₀ ℕ) j : K) + 1 = (m j : K) := by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
            have hnat : m j - 1 + 1 = m j := by omega
            simpa using congr_arg (Nat.cast (R := K)) hnat
          rw [hm_sub] at hc
          have hcast : (m j : K) = 0 :=
            (mul_eq_zero.mp hc).resolve_left (MvPolynomial.mem_support_iff.mp hm)
          exact (CharP.cast_eq_zero_iff K p (m j)).mp hcast
      exact ⟨hd 0, hd 1⟩
    have hroot : ∀ c : K, ∃ r : K, r ^ p = c := fun c ↦ by
      have hdeg : (Polynomial.X ^ p - Polynomial.C c : Polynomial K).degree ≠ 0 := by
        have hnat : (Polynomial.X ^ p - Polynomial.C c : Polynomial K).natDegree = p := by
          rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
        have hne : (Polynomial.X ^ p - Polynomial.C c : Polynomial K) ≠ 0 := fun hz ↦ by
          rw [hz, Polynomial.natDegree_zero] at hnat; exact hp0 hnat.symm
        rw [Polynomial.degree_eq_natDegree hne, hnat]; exact_mod_cast hp0
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
      exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)⟩
    choose rootp hrootp using hroot
    let h : MvPolynomial (Fin 2) K :=
      ∑ m ∈ f.support, MvPolynomial.monomial
        (Finsupp.single 0 (m 0 / p) + Finsupp.single 1 (m 1 / p)) (rootp (f.coeff m))
    have : Fact p.Prime := ⟨hprime⟩
    have hhp : h ^ p = f := by
      have : ExpChar K p := ExpChar.prime hprime
      have : ExpChar (MvPolynomial (Fin 2) K) p :=
        expChar_of_injective_ringHom MvPolynomial.C.injective p
      have hsum_pow : h ^ p = ∑ m ∈ f.support,
          (MvPolynomial.monomial
            (Finsupp.single 0 (m 0 / p) + Finsupp.single 1 (m 1 / p)) (rootp (f.coeff m))) ^ p := by
        change frobenius (MvPolynomial (Fin 2) K) p h =
          ∑ m ∈ f.support, frobenius (MvPolynomial (Fin 2) K) p _
        exact map_sum (frobenius (MvPolynomial (Fin 2) K) p) _ f.support
      rw [hsum_pow]
      conv_rhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [MvPolynomial.monomial_pow, hrootp (f.coeff m)]
      have hm_eq : p • (Finsupp.single (0 : Fin 2) (m 0 / p) + Finsupp.single 1 (m 1 / p)) = m := by
        obtain ⟨hd0, hd1⟩ := hdvd m hm
        ext j; fin_cases j <;> simp [Nat.mul_div_cancel' hd0, Nat.mul_div_cancel' hd1]
      rw [hm_eq]
    exact hind.2 ⟨h, Polynomial.X ^ p, by rw [Polynomial.natDegree_X_pow]; exact hprime.two_le, by
      rw [map_pow, Polynomial.aeval_X, hhp]⟩

/-- Translation automorphism `X_i ↦ X_i + x₀ i` of `K[X_0, X_1]`. -/
private noncomputable def translateAut {K : Type*} [CommRing K] (x₀ : Fin 2 → K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (x₀ i))
    (MvPolynomial.aeval fun i ↦ MvPolynomial.X i - MvPolynomial.C (x₀ i))
    (by
      apply MvPolynomial.algHom_ext; intro i
      simp [map_sub])
    (by
      apply MvPolynomial.algHom_ext; intro i
      simp [map_add])

private lemma totalDegree_translateAut_le {K : Type*} [CommRing K] (x₀ : Fin 2 → K)
    (f : MvPolynomial (Fin 2) K) : (translateAut x₀ f).totalDegree ≤ f.totalDegree := by
  change (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (x₀ i)) f).totalDegree ≤ _
  conv_lhs => rw [f.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod_le : (m.prod fun i k ↦ (MvPolynomial.X i + MvPolynomial.C (x₀ i)) ^ k).totalDegree ≤
      ∑ i ∈ m.support, ((MvPolynomial.X i + MvPolynomial.C (x₀ i)) ^ m i).totalDegree :=
    MvPolynomial.totalDegree_finsetProd m.support
      (fun i ↦ (MvPolynomial.X i + MvPolynomial.C (x₀ i)) ^ m i)
  refine hprod_le.trans ?_
  have h1 : ∑ i ∈ m.support, ((MvPolynomial.X i + MvPolynomial.C (x₀ i)) ^ m i).totalDegree ≤
      ∑ i ∈ m.support, m i * 1 := by
    refine Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_add _ _).trans ?_))
    rw [MvPolynomial.totalDegree_C]
    exact max_le (by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)) (Nat.zero_le 1)
  exact h1.trans ((by simp [Finsupp.sum] : ∑ i ∈ m.support, m i * 1 = m.sum fun _ e ↦ e).le.trans
    (Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm))

private lemma totalDegree_translateAut {K : Type*} [CommRing K] (x₀ : Fin 2 → K)
    (f : MvPolynomial (Fin 2) K) : (translateAut x₀ f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_translateAut_le x₀ f) ?_
  have hinv : translateAut (-x₀) (translateAut x₀ f) = f := by
    have : translateAut (-x₀) = (translateAut x₀).symm := by
      apply AlgEquiv.ext; intro p
      change MvPolynomial.aeval _ p = MvPolynomial.aeval _ p
      congr 1; ext i; simp [sub_eq_add_neg]
    rw [this, AlgEquiv.symm_apply_apply]
  conv_lhs => rw [← hinv]
  exact totalDegree_translateAut_le (-x₀) _

private lemma eval_zero_pderiv_translateAut {K : Type*} [CommRing K] (x₀ : Fin 2 → K)
    (k : Fin 2) (f : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv k (translateAut x₀ f)) =
      MvPolynomial.eval x₀ (MvPolynomial.pderiv k f) := by
  have hpderiv : MvPolynomial.pderiv k (translateAut x₀ f) =
      translateAut x₀ (MvPolynomial.pderiv k f) := by
    induction f using MvPolynomial.induction_on with
    | C r =>
      have hC : translateAut x₀ (MvPolynomial.C r) = MvPolynomial.C r := by
        simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (translateAut x₀) r
      rw [hC, MvPolynomial.pderiv_C, map_zero]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      congr 1
      · rw [show translateAut x₀ (MvPolynomial.X j) =
            MvPolynomial.X j + MvPolynomial.C (x₀ j) from by simp [translateAut],
          map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_X]
        by_cases hkj : j = k
        · subst hkj; simp
        · simp [Pi.single_eq_of_ne hkj]
  have hev0 : ∀ g : MvPolynomial (Fin 2) K, MvPolynomial.eval 0 (translateAut x₀ g) =
      MvPolynomial.eval x₀ g := fun g ↦ by
    induction g using MvPolynomial.induction_on with
    | C r =>
      have hC : translateAut x₀ (MvPolynomial.C r) = MvPolynomial.C r := by
        simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (translateAut x₀) r
      rw [hC, MvPolynomial.eval_C, MvPolynomial.eval_C]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp, show translateAut x₀ (MvPolynomial.X j) =
          MvPolynomial.X j + MvPolynomial.C (x₀ j) from by simp [translateAut]]
      simp
  rw [hpderiv, hev0]

private lemma evalZeroY_C {K : Type*} [CommRing K] {n : ℕ} (c : K) :
    evalZeroY (MvPolynomial.C c : MvPolynomial (Fin (n + 1)) K) = Polynomial.C c := by
  rw [evalZeroY_eq_map_finLastEquiv]
  have hcomm := AlgEquiv.commutes (finLastEquiv K n) c
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
    (Polynomial (MvPolynomial (Fin n) K))] at hcomm
  have h1 : finLastEquiv K n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
  rw [h1, Polynomial.map_C, MvPolynomial.eval_C]

private lemma evalZeroY_add {K : Type*} [CommRing K] {n : ℕ}
    (p q : MvPolynomial (Fin (n + 1)) K) :
    evalZeroY (p + q) = evalZeroY p + evalZeroY q := by
  simp only [evalZeroY_eq_map_finLastEquiv, map_add, Polynomial.map_add]

private lemma evalZeroY_mul {K : Type*} [CommRing K] {n : ℕ}
    (p q : MvPolynomial (Fin (n + 1)) K) :
    evalZeroY (p * q) = evalZeroY p * evalZeroY q := by
  simp only [evalZeroY_eq_map_finLastEquiv, map_mul, Polynomial.map_mul]

private lemma evalZeroY_pow {K : Type*} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    evalZeroY (p ^ k) = evalZeroY p ^ k := by
  simp only [evalZeroY_eq_map_finLastEquiv, map_pow, Polynomial.map_pow]

private lemma evalZeroY_sum {K ι : Type*} [CommRing K] {n : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin (n + 1)) K) :
    evalZeroY (∑ i ∈ s, f i) = ∑ i ∈ s, evalZeroY (f i) := by
  simp only [evalZeroY_eq_map_finLastEquiv, map_sum, Polynomial.map_sum]

private lemma evalZeroY_X_last {K : Type*} [CommRing K] {n : ℕ} :
    evalZeroY (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) = Polynomial.X := by
  simp [evalZeroY_eq_map_finLastEquiv]

private lemma evalZeroY_X_castSucc {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) :
    evalZeroY (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) K) = 0 := by
  simp [evalZeroY_eq_map_finLastEquiv]

private lemma coeff_one_evalZeroY_shearAut {K : Type*} [CommRing K] (a : K)
    (g : MvPolynomial (Fin 2) K) :
    (evalZeroY (shearAut ![a] g)).coeff 1 =
      a * MvPolynomial.eval 0 (MvPolynomial.pderiv 0 g) +
        MvPolynomial.eval 0 (MvPolynomial.pderiv 1 g) := by
  have hev0 : ∀ p : MvPolynomial (Fin 2) K, (evalZeroY (shearAut ![a] p)).coeff 0 =
      MvPolynomial.eval 0 p := fun p ↦ by
    have h1 := eval_evalZeroY (shearAut ![a] p) 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, eval_shearAut] at h1
    have hv : Fin.snoc (fun i : Fin 1 ↦ (0 : Fin 1 → K) i + ![a] i * 0) 0 = (0 : Fin 2 → K) := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; rfl
      · rw [Fin.snoc_castSucc]; simp
    rw [h1, hv]
  induction g using MvPolynomial.induction_on with
  | C r =>
    have h1 : evalZeroY (shearAut ![a] (MvPolynomial.C r)) = Polynomial.C r := by
      have hsh : shearAut ![a] (MvPolynomial.C r) = MvPolynomial.C r := by
        simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (shearAut ![a]) r
      rw [hsh, evalZeroY_C]
    rw [h1, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_C]
    simp
  | add p q hp hq =>
    rw [map_add, evalZeroY_add, Polynomial.coeff_add, hp, hq, map_add, map_add, map_add, map_add]
    ring
  | mul_X p j hp =>
    rw [map_mul, evalZeroY_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      MvPolynomial.eval_X, Pi.zero_apply, zero_mul, add_zero, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_X]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have hX0 : evalZeroY (shearAut ![a] (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)) =
          Polynomial.C a * Polynomial.X := by
        rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, shearAut_X_castSucc, evalZeroY_add,
          evalZeroY_mul, evalZeroY_X_castSucc, zero_add, evalZeroY_X_last, evalZeroY_C]
        simp
      rw [hX0, show evalZeroY (shearAut ![a] p) * (Polynomial.C a * Polynomial.X) =
          Polynomial.C a * (evalZeroY (shearAut ![a] p) * Polynomial.X) by ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, hev0]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne]
    · rw [Fin.eq_zero j', show (0 : Fin 1).succ = 1 from rfl]
      have hX1 : evalZeroY (shearAut ![a] (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) =
          Polynomial.X := by
        rw [show (1 : Fin 2) = Fin.last 1 from rfl, shearAut_X_last, evalZeroY_X_last]
      rw [hX1, Polynomial.coeff_mul_X, hev0]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne]

/-- Affine normalization of an indecomposable bivariate polynomial `f ∈ K[X, Y]` of degree `d ≥ 2`
over an algebraically closed field `K`: produces `f₁` monic in `Y` of degree `d` with
`(evalZeroY f₁).derivative ≠ 0` and an equicardinal set `S₁` of reducible fiber values. -/
lemma normalize_biv_indecomposable {K : Type*} [Field K] [IsAlgClosed K]
    {f : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 2 ≤ d) (hdeg : f.totalDegree = d)
    (hind : IsIndecomposable f) (S : Finset K)
    (hS : ∀ b ∈ S, ¬ Irreducible (f - MvPolynomial.C b)) :
    ∃ (f₁ : MvPolynomial (Fin 2) K) (S₁ : Finset K),
      S₁.card = S.card ∧
      f₁.totalDegree = d ∧
      IsIndecomposable f₁ ∧
      (finLastEquiv K 1 f₁).Monic ∧
      MvPolynomial.degreeOf (Fin.last 1) f₁ = d ∧
      (evalZeroY f₁).derivative ≠ 0 ∧
      ∀ b ∈ S₁, ¬ Irreducible (f₁ - MvPolynomial.C b) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, MvPolynomial.pderiv k f ≠ 0 := by
    rcases exists_pderiv_ne_zero_of_isIndecomposable_algClosed hind with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨x₀, hx₀⟩ := exists_biv_eval_ne_zero_of_isAlgClosed hk
  let f₀ : MvPolynomial (Fin 2) K := translateAut x₀ f
  have hf₀_deg : f₀.totalDegree = d := (totalDegree_translateAut x₀ f).trans hdeg
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by simp [h0] at hf₀_deg; omega
  have hf₀_ind : IsIndecomposable f₀ := by
    refine ⟨by omega, ?_⟩
    rintro ⟨h, g, hg, heq⟩
    apply hind.2
    refine ⟨(translateAut x₀).symm h, g, hg, ?_⟩
    have h1 := congr_arg (translateAut x₀).symm heq
    rw [AlgEquiv.symm_apply_apply] at h1
    rw [h1, Polynomial.aeval_algHom_apply]
  have hf₀_grad : MvPolynomial.eval 0 (MvPolynomial.pderiv 0 f₀) ≠ 0 ∨
      MvPolynomial.eval 0 (MvPolynomial.pderiv 1 f₀) ≠ 0 := by
    have hk' : MvPolynomial.eval 0 (MvPolynomial.pderiv k f₀) ≠ 0 := by
      rwa [eval_zero_pderiv_translateAut]
    fin_cases k
    · exact Or.inl hk'
    · exact Or.inr hk'
  obtain ⟨B, hB_ne, _, hB⟩ := lem_hypH_1 hf₀_ne hf₀_deg
  let Bpoly : Polynomial K := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) B
  have hBpoly_eval : ∀ a : K, Bpoly.eval a = MvPolynomial.eval ![a] B := fun a ↦ by
    have hgen : ∀ P : MvPolynomial (Fin 1) K,
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) P).eval a = MvPolynomial.eval ![a] P :=
      fun P ↦ by
        induction P using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
        | mul_X p j hp => fin_cases j; rw [map_mul, Polynomial.eval_mul, map_mul, hp]; simp
    exact hgen B
  have hBpoly_ne : Bpoly ≠ 0 := by
    intro h0
    apply hB_ne
    apply MvPolynomial.ext; intro m
    have hcoeff : Bpoly.coeff (m 0) = B.coeff m := by
      dsimp [Bpoly]
      conv_lhs => rw [B.as_sum, map_sum]
      rw [show (∑ s ∈ B.support, MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
          (MvPolynomial.monomial s (B.coeff s))).coeff (m 0) =
        ∑ s ∈ B.support, (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
          (MvPolynomial.monomial s (B.coeff s))).coeff (m 0) from
          map_sum (Polynomial.lcoeff K (m 0)) _ _]
      by_cases hm : m ∈ B.support
      · rw [Finset.sum_eq_single m]
        · rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
            Fin.prod_univ_one, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
          simp
        · intro s _ hsm
          rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
            Fin.prod_univ_one, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
          have hne : s 0 ≠ m 0 := fun heq ↦ hsm (Finsupp.ext fun j ↦ by fin_cases j; exact heq)
          simp [hne]
        · intro h'; exact absurd hm h'
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          Fin.prod_univ_one, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
        have hne : s 0 ≠ m 0 := fun heq ↦ hm (show m ∈ B.support by
          rwa [show m = s from Finsupp.ext fun j ↦ by fin_cases j; exact heq.symm])
        simp [hne]
    rw [← hcoeff, h0, Polynomial.coeff_zero]; rfl
  let B₁ : Polynomial K :=
    Polynomial.C (MvPolynomial.eval 0 (MvPolynomial.pderiv 0 f₀)) * Polynomial.X +
      Polynomial.C (MvPolynomial.eval 0 (MvPolynomial.pderiv 1 f₀))
  have hB₁_ne : B₁ ≠ 0 := by
    intro h0
    rcases hf₀_grad with hg0 | hg1
    · have := congr_arg (fun q : Polynomial K ↦ q.coeff 1) h0
      simp only [B₁, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C,
        one_ne_zero, ↓reduceIte, add_zero, Polynomial.coeff_zero] at this
      exact hg0 this
    · have := congr_arg (fun q : Polynomial K ↦ q.coeff 0) h0
      simp only [B₁, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero, Polynomial.coeff_C,
        ↓reduceIte, zero_add, Polynomial.coeff_zero] at this
      exact hg1 this
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_isAlgClosed (mul_ne_zero hBpoly_ne hB₁_ne)
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at ha
  have hBa : MvPolynomial.eval ![a] B ≠ 0 := by rw [← hBpoly_eval]; exact ha.1
  have hB₁a : B₁.eval a ≠ 0 := ha.2
  obtain ⟨hdegy, hcoeff⟩ := hB ![a] hBa
  set c : K := MvPolynomial.eval ![a] B
  let f₁ : MvPolynomial (Fin 2) K := MvPolynomial.C c⁻¹ * shearAut ![a] f₀
  let S₁ : Finset K := S.image (fun b ↦ c⁻¹ * b)
  have hS₁_card : S₁.card = S.card :=
    Finset.card_image_of_injective S (mul_right_injective₀ (inv_ne_zero hBa))
  have hf₁_deg : f₁.totalDegree = d := by
    dsimp [f₁]
    have hsh_ne : shearAut ![a] f₀ ≠ 0 :=
      fun h0 ↦ hf₀_ne ((shearAut ![a]).injective (by simpa using h0))
    rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr (inv_ne_zero hBa))
      hsh_ne, MvPolynomial.totalDegree_C, zero_add, totalDegree_shearAut, hf₀_deg]
  have hf₁_ind : IsIndecomposable f₁ := by
    refine ⟨by omega, ?_⟩
    rintro ⟨h, g, hg, heq⟩
    apply hf₀_ind.2
    refine ⟨(shearAut ![a]).symm h, Polynomial.C c * g, ?_, ?_⟩
    · rwa [Polynomial.natDegree_C_mul hBa]
    · have h1 : shearAut ![a] f₀ = MvPolynomial.C c * f₁ := by
        dsimp [f₁]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hBa, map_one, one_mul]
      have h2 := congr_arg (shearAut ![a]).symm (h1.trans (congr_arg (MvPolynomial.C c * ·) heq))
      rw [AlgEquiv.symm_apply_apply, map_mul,
        show (shearAut ![a]).symm (MvPolynomial.C c) = MvPolynomial.C c from by
          have := AlgEquiv.commutes (shearAut ![a]).symm c
          simpa [MvPolynomial.algebraMap_eq] using this,
        show (shearAut ![a]).symm (Polynomial.aeval h g) =
          Polynomial.aeval ((shearAut ![a]).symm h) g from
          (Polynomial.aeval_algHom_apply (shearAut ![a]).symm.toAlgHom h g).symm] at h2
      simpa [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] using h2
  have hfin_f₁ : finLastEquiv K 1 f₁ =
      Polynomial.C (MvPolynomial.C c⁻¹) * finLastEquiv K 1 (shearAut ![a] f₀) := by
    dsimp [f₁]; rw [map_mul]
    congr 1
    have hcomm := AlgEquiv.commutes (finLastEquiv K 1) c⁻¹
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
      (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
    simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
  have hf₁_degy : MvPolynomial.degreeOf (Fin.last 1) f₁ = d := by
    rw [← natDegree_finLastEquiv, hfin_f₁]
    refine le_antisymm
      ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [natDegree_finLastEquiv, hdegy]))
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ hBa, map_one]
    exact one_ne_zero
  have hf₁_monic : (finLastEquiv K 1 f₁).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_finLastEquiv, hf₁_degy, hfin_f₁,
      Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ hBa, map_one]
  have hf₁_der_ne : (evalZeroY f₁).derivative ≠ 0 := by
    intro h0
    have hc0 := congr_arg (fun q : Polynomial K ↦ q.coeff 0) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, zero_add, Nat.cast_zero, zero_add,
      mul_one] at hc0
    have hev1 : (evalZeroY f₁).coeff 1 = c⁻¹ * (evalZeroY (shearAut ![a] f₀)).coeff 1 := by
      dsimp [f₁]; rw [evalZeroY_mul, evalZeroY_C, Polynomial.coeff_C_mul]
    rw [hev1, coeff_one_evalZeroY_shearAut] at hc0
    have hB1_eq : B₁.eval a =
        a * MvPolynomial.eval 0 (MvPolynomial.pderiv 0 f₀) +
          MvPolynomial.eval 0 (MvPolynomial.pderiv 1 f₀) := by
      simp only [B₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [← hB1_eq] at hc0
    exact hB₁a ((mul_eq_zero.mp hc0).resolve_left (inv_ne_zero hBa))
  refine ⟨f₁, S₁, hS₁_card, hf₁_deg, hf₁_ind, hf₁_monic, hf₁_degy, hf₁_der_ne, fun b₁ hb₁ ↦ ?_⟩
  rcases Finset.mem_image.mp hb₁ with ⟨b, hbS, rfl⟩
  intro hirr
  apply hS b hbS
  have heq : f₁ - MvPolynomial.C (c⁻¹ * b) =
      MvPolynomial.C c⁻¹ * shearAut ![a] (translateAut x₀ (f - MvPolynomial.C b)) := by
    have htr : translateAut x₀ (f - MvPolynomial.C b) = f₀ - MvPolynomial.C b := by
      rw [map_sub, show translateAut x₀ (MvPolynomial.C b) = MvPolynomial.C b from by
        simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (translateAut x₀) b]
    have hsh : shearAut ![a] (f₀ - MvPolynomial.C b) = shearAut ![a] f₀ - MvPolynomial.C b := by
      rw [map_sub, show shearAut ![a] (MvPolynomial.C b) = MvPolynomial.C b from by
        simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (shearAut ![a]) b]
    rw [htr, hsh, mul_sub, ← map_mul]
  rw [heq] at hirr
  have hu : IsUnit (MvPolynomial.C c⁻¹ : MvPolynomial (Fin 2) K) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hBa)).map MvPolynomial.C
  rw [mul_comm] at hirr
  have hirr1 : Irreducible (shearAut ![a] (translateAut x₀ (f - MvPolynomial.C b))) :=
    (associated_mul_unit_right _ _ hu).symm.irreducible hirr
  have hirr2 : Irreducible (translateAut x₀ (f - MvPolynomial.C b)) :=
    (MulEquiv.irreducible_iff (shearAut ![a]).toMulEquiv).mp hirr1
  exact (MulEquiv.irreducible_iff (translateAut x₀).toMulEquiv).mp hirr2

/-! ### 2. Explicit Polynomial Hensel Root in `K[u]` with Degree Bounds -/

/-- The finset of all `j`-tuples of natural numbers summing to `r`. -/
def tupleSumSet (j r : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset fun _ : Fin j ↦ Finset.range (r + 1)).filter fun a ↦ ∑ t, a t = r

/-- Every tuple in `tupleSumSet j r` sums to `r`. -/
theorem sum_eq_of_mem_tupleSumSet {j r : ℕ} {a : Fin j → ℕ} (ha : a ∈ tupleSumSet j r) :
    ∑ t, a t = r :=
  (Finset.mem_filter.mp ha).2

/-- The `r`-th coefficient of `s ^ j` in `PowerSeries R` expressed as a sum over `tupleSumSet`. -/
lemma coeff_pow_powerSeries {R : Type*} [CommSemiring R] (s : PowerSeries R) :
    ∀ (j r : ℕ), PowerSeries.coeff r (s ^ j) =
      ∑ a ∈ tupleSumSet j r, ∏ t : Fin j, PowerSeries.coeff (a t) s := by
  intro j
  induction j with
  | zero =>
    intro r
    rw [pow_zero, PowerSeries.coeff_one]
    by_cases hr : r = 0
    · subst hr
      have hset : tupleSumSet 0 0 = {Fin.elim0} := by
        ext a
        simp only [tupleSumSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, by simp⟩⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hset]; simp
    · have hset : tupleSumSet 0 r = ∅ := by
        ext a; simp [tupleSumSet, Ne.symm hr]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), hset]; simp
  | succ j ih =>
    intro r
    rw [pow_succ, PowerSeries.coeff_mul]
    simp_rw [ih]
    have hsum : ∑ p ∈ Finset.antidiagonal r,
        (∑ a ∈ tupleSumSet j p.1, ∏ t : Fin j, PowerSeries.coeff (a t) s) *
          PowerSeries.coeff p.2 s =
      ∑ p ∈ Finset.antidiagonal r,
        ∑ a ∈ tupleSumSet j p.1,
          (∏ t : Fin j, PowerSeries.coeff (a t) s) * PowerSeries.coeff p.2 s :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    rw [hsum, ← Finset.sum_sigma (Finset.antidiagonal r) (fun p ↦ tupleSumSet j p.1)
      (fun x ↦ (∏ t : Fin j, PowerSeries.coeff (x.2 t) s) * PowerSeries.coeff x.1.2 s)]
    refine Finset.sum_bij (fun x _ ↦ Fin.snoc x.2 x.1.2) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hp, ha⟩
      have hpr : x.1.1 + x.1.2 = r := Finset.mem_antidiagonal.mp hp
      have hasum : ∑ t : Fin j, x.2 t = x.1.1 := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Fintype.mem_piFinset.mpr fun t ↦ ?_
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · rw [Fin.snoc_last, Finset.mem_range]; omega
        · rw [Fin.snoc_castSucc, Finset.mem_range]
          have := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 i)
          omega
      · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        simp_rw [Fin.snoc_castSucc]; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have hlast : x₁.1.2 = x₂.1.2 := by
        have := congr_fun heq (Fin.last j); simpa using this
      have hinit : x₁.2 = x₂.2 := funext fun i ↦ by
        have := congr_fun heq i.castSucc; simpa using this
      have hfirst : x₁.1.1 = x₂.1.1 := by
        have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).2
        rw [← h1, ← h2, hinit]
      exact Sigma.ext (Prod.ext hfirst hlast) (heq_of_eq hinit)
    · intro b hb
      have hbsum : ∑ t : Fin (j + 1), b t = r := (Finset.mem_filter.mp hb).2
      let a : Fin j → ℕ := fun i ↦ b i.castSucc
      let s1 : ℕ := ∑ i : Fin j, a i
      refine ⟨⟨(s1, b (Fin.last j)), a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr ?_,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, rfl⟩⟩, ?_⟩
      · rw [Fin.sum_univ_castSucc] at hbsum; exact hbsum
      · exact Nat.lt_succ_of_le (Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
      · ext t; refine Fin.lastCases ?_ (fun i ↦ ?_) t <;> simp [a]
    · intro x _
      rw [Fin.prod_univ_castSucc, Fin.snoc_last]
      simp_rw [Fin.snoc_castSucc]

/-- Number of positive entries in a tuple `a : Fin j → ℕ`. -/
private def posFinset {j : ℕ} (a : Fin j → ℕ) : Finset (Fin j) :=
  Finset.univ.filter fun t ↦ 1 ≤ a t

private lemma two_le_posFinset_card {j m : ℕ} (hm : 1 ≤ m) {a : Fin j → ℕ}
    (hsum : ∑ t, a t = m) (hlt : ∀ t, a t < m) : 2 ≤ (posFinset a).card := by
  by_contra hlt2
  have hle1 : (posFinset a).card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hall0 : ∀ t, a t = 0 := fun t ↦ by
      by_contra hne
      have hmem : t ∈ posFinset a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have := Finset.card_pos.mpr ⟨t, hmem⟩; omega
    simp [hall0] at hsum; omega
  · obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp h1
    have hsum_eq : ∑ t, a t = a t₀ := by
      rw [Finset.sum_eq_single t₀]
      · intro t _ hne
        by_contra hpos
        have hmem : t ∈ posFinset a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [ht₀, Finset.mem_singleton] at hmem
        exact hne hmem
      · intro h; exact absurd (Finset.mem_univ t₀) h
    have := hlt t₀
    omega

/-- Explicit polynomial numerator `A_m(u) ∈ K[u]` for the Hensel root
`μ(X) = u + ∑_{m ≥ 1} (A_m(u) / q'(u)^(2m - 1)) X^m` of `f₁(X, Y) - q(u) = 0`. -/
private noncomputable def henselNum {K : Type*} [CommRing K]
    (f₁ : MvPolynomial (Fin 2) K) (d : ℕ) : ℕ → Polynomial K :=
  WellFounded.fix Nat.lt_wfRel.wf fun m rec ↦
    if hm : m = 0 then Polynomial.X
    else
      let q' : Polynomial K := (evalZeroY f₁).derivative
      let c : ℕ → ℕ → K := fun i j ↦ f₁.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
      let term0 : Polynomial K :=
        ∑ j ∈ Finset.range (d + 1), Polynomial.C (c 0 j) *
          ∑ a ∈ ((tupleSumSet j m).filter fun a ↦ ∀ t, a t < m).attach,
            q' ^ ((posFinset a.1).card - 2) * Polynomial.X ^ (j - (posFinset a.1).card) *
              ∏ t ∈ (posFinset a.1).attach,
                rec (a.1 t.1) ((Finset.mem_filter.mp a.2).2 t.1)
      let term1 : Polynomial K :=
        ∑ i ∈ ((Finset.range (min m d + 1)).erase 0).attach,
          ∑ j ∈ Finset.range (d - i.1 + 1), Polynomial.C (c i.1 j) *
            ∑ a ∈ (tupleSumSet j (m - i.1)).attach,
              q' ^ (2 * i.1 + (posFinset a.1).card - 2) *
                Polynomial.X ^ (j - (posFinset a.1).card) *
                ∏ t ∈ (posFinset a.1).attach,
                  rec (a.1 t.1) (by
                    have hi0 : 1 ≤ i.1 := Nat.pos_of_ne_zero (Finset.mem_erase.mp i.2).1
                    have hle : a.1 t.1 ≤ m - i.1 :=
                      (Finset.single_le_sum (f := a.1) (fun _ _ ↦ Nat.zero_le _)
                        (Finset.mem_univ t.1)).trans_eq (Finset.mem_filter.mp a.2).2
                    exact Nat.lt_of_le_of_lt hle (Nat.sub_lt (Nat.pos_of_ne_zero hm) hi0));
      -(term0 + term1)

private lemma henselNum_zero {K : Type*} [CommRing K] (f₁ : MvPolynomial (Fin 2) K) (d : ℕ) :
    henselNum f₁ d 0 = Polynomial.X := by
  rw [henselNum, WellFounded.fix_eq]; simp

private lemma henselNum_pos {K : Type*} [CommRing K] (f₁ : MvPolynomial (Fin 2) K) (d : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    henselNum f₁ d m =
      -( (∑ j ∈ Finset.range (d + 1),
            Polynomial.C (f₁.coeff (Finsupp.single 0 0 + Finsupp.single 1 j)) *
            ∑ a ∈ (tupleSumSet j m).filter (fun a ↦ ∀ t, a t < m),
              (evalZeroY f₁).derivative ^ ((posFinset a).card - 2) *
                Polynomial.X ^ (j - (posFinset a).card) *
                ∏ t ∈ posFinset a, henselNum f₁ d (a t)) +
         (∑ i ∈ (Finset.range (min m d + 1)).erase 0,
            ∑ j ∈ Finset.range (d - i + 1),
              Polynomial.C (f₁.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) *
              ∑ a ∈ tupleSumSet j (m - i),
                (evalZeroY f₁).derivative ^ (2 * i + (posFinset a).card - 2) *
                  Polynomial.X ^ (j - (posFinset a).card) *
                  ∏ t ∈ posFinset a, henselNum f₁ d (a t)) ) := by
  conv_lhs => rw [henselNum, WellFounded.fix_eq]
  simp only [Nat.ne_of_gt hm, ↓reduceDIte]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [← Finset.sum_attach ((tupleSumSet j m).filter fun a ↦ ∀ t, a t < m)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [← Finset.prod_attach (posFinset a.1)]
    rfl
  · rw [← Finset.sum_attach ((Finset.range (min m d + 1)).erase 0)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [← Finset.sum_attach (tupleSumSet j (m - i.1))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [← Finset.prod_attach (posFinset a.1)]
    rfl

/-- Tight degree bound `(henselNum f₁ d m).natDegree ≤ 2 * m * d - d - 1` for all `m ≥ 1`. -/
private lemma natDegree_evalZeroY_le_totalDegree {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) : (evalZeroY f).natDegree ≤ f.totalDegree := by
  have h1 : (evalZeroY f).natDegree ≤ (finLastEquiv K 1 f).natDegree := by
    rw [evalZeroY_eq_map_finLastEquiv]; exact Polynomial.natDegree_map_le
  exact h1.trans (by rw [natDegree_finLastEquiv]; exact MvPolynomial.degreeOf_le_totalDegree _ _)

private lemma natDegree_henselNum_le {K : Type*} [Field K]
    {f₁ : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 2 ≤ d) (hdeg : f₁.totalDegree = d)
    (m : ℕ) (hm : 1 ≤ m) :
    (henselNum f₁ d m).natDegree ≤ 2 * m * d - d - 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hq'_deg : (evalZeroY f₁).derivative.natDegree ≤ d - 1 := by
      have h1 : (evalZeroY f₁).natDegree ≤ d := hdeg ▸ natDegree_evalZeroY_le_totalDegree f₁
      exact (Polynomial.natDegree_derivative_le _).trans (by omega)
    rw [henselNum_pos f₁ d hm, Polynomial.natDegree_neg]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · -- `term0` bound
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun a ha ↦ ?_⟩
      have hasum : ∑ t : Fin j, a t = m := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have halt : ∀ t, a t < m := (Finset.mem_filter.mp ha).2
      have hk2 : 2 ≤ (posFinset a).card := two_le_posFinset_card hm hasum halt
      have hkj : (posFinset a).card ≤ j := (Finset.card_le_univ _).trans_eq (Fintype.card_fin j)
      have hsum_pos : ∑ t ∈ posFinset a, a t = m := by
        rw [← hasum, ← Finset.sum_subset (Finset.subset_univ (posFinset a))]
        intro t _ ht
        simp only [posFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
        omega
      have hprod : ∑ t ∈ posFinset a, (henselNum f₁ d (a t)).natDegree ≤
          ∑ t ∈ posFinset a, (2 * a t * d - d - 1) :=
        Finset.sum_le_sum fun t ht ↦ ih (a t) (halt t) (Finset.mem_filter.mp ht).2
      have hbound_pos : ∀ t ∈ posFinset a, 2 * a t * d - d - 1 + (d + 1) = 2 * a t * d := by
        intro t ht
        have h1 : 1 ≤ a t := (Finset.mem_filter.mp ht).2
        have : d + 1 ≤ 2 * a t * d := by nlinarith
        omega
      have hsum_eq : ∑ t ∈ posFinset a, (2 * a t * d - d - 1) +
          (posFinset a).card * (d + 1) = 2 * m * d := by
        calc ∑ t ∈ posFinset a, (2 * a t * d - d - 1) + (posFinset a).card * (d + 1)
            = ∑ t ∈ posFinset a, (2 * a t * d - d - 1 + (d + 1)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          _ = ∑ t ∈ posFinset a, (2 * a t * d) := Finset.sum_congr rfl hbound_pos
          _ = 2 * (∑ t ∈ posFinset a, a t) * d := by
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = 2 * m * d := by rw [hsum_pos]
      refine (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
          (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hq'_deg))
          (Polynomial.natDegree_X_pow_le _)))
        ((Polynomial.natDegree_prod_le _ _).trans hprod))).trans ?_
      -- Combine in `ℤ` to avoid `ℕ` subtraction pitfalls!
      have hd_le_2md : d ≤ 2 * m * d := by nlinarith
      have h1_le_sub : 1 ≤ 2 * m * d - d := by
        have : d + 1 ≤ 2 * m * d := by nlinarith
        omega
      zify [hk2, hkj, hjd, show 1 ≤ d by omega, hd_le_2md, h1_le_sub] at hsum_eq ⊢
      have hk2' : (2 : ℤ) ≤ ((posFinset a).card : ℤ) := by exact_mod_cast hk2
      have hkj' : ((posFinset a).card : ℤ) ≤ (j : ℤ) := by exact_mod_cast hkj
      have hjd' : (j : ℤ) ≤ (d : ℤ) := by exact_mod_cast hjd
      have hd' : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      nlinarith
    · -- `term1` bound
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
      have hi0 : 1 ≤ i := Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1
      have hi_le_m : i ≤ m := by
        have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega
      have hi_le_d : i ≤ d := by
        have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
      have hij : i + j ≤ d := by have := Finset.mem_range.mp hj; omega
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun a ha ↦ ?_⟩
      have hasum : ∑ t : Fin j, a t = m - i := (Finset.mem_filter.mp ha).2
      have hkj : (posFinset a).card ≤ j := (Finset.card_le_univ _).trans_eq (Fintype.card_fin j)
      have hsum_pos : ∑ t ∈ posFinset a, a t = m - i := by
        rw [← hasum, ← Finset.sum_subset (Finset.subset_univ (posFinset a))]
        intro t _ ht
        simp only [posFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht
        omega
      have hprod : ∑ t ∈ posFinset a, (henselNum f₁ d (a t)).natDegree ≤
          ∑ t ∈ posFinset a, (2 * a t * d - d - 1) :=
        Finset.sum_le_sum fun t ht ↦ ih (a t) (by
          have hle : a t ≤ m - i := (Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ t)).trans_eq hasum
          omega) (Finset.mem_filter.mp ht).2
      have hbound_pos : ∀ t ∈ posFinset a, 2 * a t * d - d - 1 + (d + 1) = 2 * a t * d := by
        intro t ht
        have h1 : 1 ≤ a t := (Finset.mem_filter.mp ht).2
        have : d + 1 ≤ 2 * a t * d := by nlinarith
        omega
      have hsum_eq : ∑ t ∈ posFinset a, (2 * a t * d - d - 1) +
          (posFinset a).card * (d + 1) = 2 * (m - i) * d := by
        calc ∑ t ∈ posFinset a, (2 * a t * d - d - 1) + (posFinset a).card * (d + 1)
            = ∑ t ∈ posFinset a, (2 * a t * d - d - 1 + (d + 1)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          _ = ∑ t ∈ posFinset a, (2 * a t * d) := Finset.sum_congr rfl hbound_pos
          _ = 2 * (∑ t ∈ posFinset a, a t) * d := by rw [Finset.mul_sum, Finset.sum_mul]
          _ = 2 * (m - i) * d := by rw [hsum_pos]
      refine (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
          (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hq'_deg))
          (Polynomial.natDegree_X_pow_le _)))
        ((Polynomial.natDegree_prod_le _ _).trans hprod))).trans ?_
      have h2i : 2 ≤ 2 * i + (posFinset a).card := by omega
      have hd_le_2md : d ≤ 2 * m * d := by nlinarith
      have h1_le_sub : 1 ≤ 2 * m * d - d := by
        have : d + 1 ≤ 2 * m * d := by nlinarith
        omega
      zify [h2i, hkj, hi_le_m, show 1 ≤ d by omega, hd_le_2md, h1_le_sub] at hsum_eq ⊢
      have hi1' : (1 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi0
      have hij' : (i : ℤ) + (j : ℤ) ≤ (d : ℤ) := by exact_mod_cast hij
      have hk0' : (0 : ℤ) ≤ ((posFinset a).card : ℤ) := Nat.cast_nonneg _
      have hkj' : ((posFinset a).card : ℤ) ≤ (j : ℤ) := by exact_mod_cast hkj
      have hd' : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      nlinarith

/-- Scaled polynomial numerator `B_m(u) = q'(u)^(2m) * μ_m` (`B_0 = u`, `B_m = q' * A_m` for
`m ≥ 1`), with uniform degree bound `(B_m).natDegree ≤ 2 * m * d + 1` for all `m ≥ 0`. -/
noncomputable def henselScaled {K : Type*} [CommRing K]
    (f₁ : MvPolynomial (Fin 2) K) (d : ℕ) (m : ℕ) : Polynomial K :=
  if m = 0 then Polynomial.X else (evalZeroY f₁).derivative * henselNum f₁ d m

/-- Uniform degree bound on the scaled Hensel numerator `henselScaled f₁ d m`. -/
lemma natDegree_henselScaled_le {K : Type*} [Field K]
    {f₁ : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 2 ≤ d) (hdeg : f₁.totalDegree = d) (m : ℕ) :
    (henselScaled f₁ d m).natDegree ≤ 2 * m * d + 1 := by
  dsimp [henselScaled]
  split_ifs with hm
  · subst hm; simp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hq'_deg : (evalZeroY f₁).derivative.natDegree ≤ d - 1 := by
      have h1 : (evalZeroY f₁).natDegree ≤ d := hdeg ▸ natDegree_evalZeroY_le_totalDegree f₁
      exact (Polynomial.natDegree_derivative_le _).trans (by omega)
    have hA := natDegree_henselNum_le hd hdeg m hm1
    refine Polynomial.natDegree_mul_le.trans ?_
    have : d + 1 ≤ 2 * m * d := by nlinarith
    omega

/-- Evaluated power-series root `μ(X) ∈ E[[X]]` obtained by specializing `henselNum` along
`φ : K →+* E` at any point `u₀ : E` with `(q'.map φ).eval u₀ ≠ 0`. -/
noncomputable def henselSpecSeries {K E : Type*} [Field K] [Field E]
    (f₁ : MvPolynomial (Fin 2) K) (d : ℕ) (φ : K →+* E) (u₀ : E) : PowerSeries E :=
  PowerSeries.mk fun m ↦
    if m = 0 then u₀
    else ((henselNum f₁ d m).map φ).eval u₀ /
      (((evalZeroY f₁).derivative.map φ).eval u₀) ^ (2 * m - 1)

/-- Multiplication identity clearing the denominator of `coeff m (henselSpecSeries ...)`. -/
lemma coeff_henselSpecSeries_mul_pow {K E : Type*} [Field K] [Field E]
    (f₁ : MvPolynomial (Fin 2) K) (d : ℕ) (φ : K →+* E) (u₀ : E)
    (hq' : ((evalZeroY f₁).derivative.map φ).eval u₀ ≠ 0) (m : ℕ) :
    (((evalZeroY f₁).derivative.map φ).eval u₀) ^ (2 * m) *
        PowerSeries.coeff m (henselSpecSeries f₁ d φ u₀) =
      ((henselScaled f₁ d m).map φ).eval u₀ := by
  dsimp [henselSpecSeries, henselScaled]
  rw [PowerSeries.coeff_mk]
  split_ifs with hm
  · subst hm; simp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    set D : E := ((evalZeroY f₁).derivative.map φ).eval u₀
    have h2m : D ^ (2 * m) = D * D ^ (2 * m - 1) := by
      rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
    rw [h2m, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hq'), Polynomial.map_mul,
      Polynomial.eval_mul]

/-- Unified verification that `henselSpecSeries f₁ d φ u₀` is a root of `f₁(X, Y) - q(u₀) = 0`
in `E[[X]]` whenever `(q'.map φ).eval u₀ ≠ 0`. -/
lemma eval_henselSpecSeries_eq_zero {K E : Type*} [Field K] [Field E]
    {f₁ : MvPolynomial (Fin 2) K} {d : ℕ} (hdeg : f₁.totalDegree = d)
    (φ : K →+* E) (u₀ : E)
    (hq' : ((evalZeroY f₁).derivative.map φ).eval u₀ ≠ 0) :
    (bivToPS (MvPolynomial.map φ f₁ - MvPolynomial.C (((evalZeroY f₁).map φ).eval u₀))).eval
      (henselSpecSeries f₁ d φ u₀) = 0 := by
  classical
  let q := evalZeroY f₁
  let q' := q.derivative
  let D : E := (q'.map φ).eval u₀
  have hD_ne : D ≠ 0 := hq'
  let μ := henselSpecSeries f₁ d φ u₀
  let c : ℕ → ℕ → K := fun i j ↦ f₁.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
  -- Expand `f₁` as `∑ i ≤ d, ∑ j ≤ d - i, C (c i j) * X_0^i * X_1^j`.
  have hf₁_sum : f₁ = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d - i + 1),
      MvPolynomial.C (c i j) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
    apply MvPolynomial.ext; intro s
    have hcoeff_mon : ∀ i j,
        (MvPolynomial.C (c i j) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ i *
          MvPolynomial.X 1 ^ j).coeff s =
        if s 0 = i ∧ s 1 = j then c i j else 0 := by
      intro i j
      have hm : MvPolynomial.C (c i j) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ i *
          MvPolynomial.X 1 ^ j =
          MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) (c i j) := by
        rw [MvPolynomial.monomial_eq,
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index, mul_assoc]
      rw [hm, MvPolynomial.coeff_monomial]
      have hiff : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = s) ↔ s 0 = i ∧ s 1 = j := by
        constructor
        · rintro rfl; simp
        · rintro ⟨h0, h1⟩; ext t; fin_cases t <;> simp [h0, h1]
      simp only [hiff]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, hcoeff_mon]
    by_cases hs : s 0 + s 1 ≤ d
    · rw [Finset.sum_eq_single (s 0)]
      · rw [Finset.sum_eq_single (s 1)]
        · simp [c, show Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single 1 (s 1) = s by
            ext t; fin_cases t <;> simp]
        · intro j _ hjs; simp [Ne.symm hjs]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · intro i _ his
        refine Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm his]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · have hs0 : f₁.coeff s = 0 := by
        by_contra hne
        have hle : s.sum (fun _ e ↦ e) ≤ f₁.totalDegree :=
          Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e)
            (MvPolynomial.mem_support_iff.mpr hne)
        have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
        omega
      rw [hs0]; symm
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ d - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : ¬ (s 0 = i ∧ s 1 = j) := by omega
      simp [hne]
  -- Express `bivToPS (map φ f₁)` evaluated at `μ` as `∑ C (φ (c i j)) * X^i * μ^j`.
  have heval_f₁ : (bivToPS (MvPolynomial.map φ f₁)).eval μ =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d - i + 1),
        PowerSeries.C (φ (c i j)) * PowerSeries.X ^ i * μ ^ j := by
    have hev_μ : ∀ (s : Finset ℕ) (g : ℕ → Polynomial (PowerSeries E)),
        (∑ x ∈ s, g x).eval μ = ∑ x ∈ s, (g x).eval μ :=
      fun s g ↦ map_sum (Polynomial.evalRingHom μ) g s
    conv_lhs => rw [hf₁_sum]
    rw [map_sum, bivToPS_eq_map, bivToPolyXY_sum, Polynomial.map_sum, hev_μ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, bivToPolyXY_sum, Polynomial.map_sum, hev_μ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_mul, MvPolynomial.map_C, map_pow, map_pow, MvPolynomial.map_X,
      MvPolynomial.map_X]
    change (bivToPS (MvPolynomial.C (φ (c i j)) * MvPolynomial.X 0 ^ i *
      MvPolynomial.X 1 ^ j)).eval μ = _
    rw [bivToPS_eq_finLast, map_mul, map_mul, map_pow, map_pow, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
      show (1 : Fin 2) = Fin.last 1 from rfl, finLastEquiv_X_last, Polynomial.map_X,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, finLastEquiv_X_castSucc,
      Polynomial.map_C]
    have hC : finLastEquiv E 1 (MvPolynomial.C (φ (c i j))) =
        Polynomial.C (MvPolynomial.C (φ (c i j))) := by
      have hcomm := AlgEquiv.commutes (finLastEquiv E 1) (φ (c i j))
      rw [IsScalarTower.algebraMap_apply E (MvPolynomial (Fin 1) E)
        (Polynomial (MvPolynomial (Fin 1) E))] at hcomm
      simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
    rw [hC, Polynomial.map_C]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  -- Evaluate `q` and `q'` coefficients in terms of `c 0 j`.
  have hq_coeff : ∀ j, q.coeff j = c 0 j := fun j ↦ by
    change (evalZeroY f₁).coeff j = c 0 j
    conv_lhs => rw [hf₁_sum]
    rw [evalZeroY_sum]
    rw [show (∑ i ∈ Finset.range (d + 1), evalZeroY (∑ j' ∈ Finset.range (d - i + 1),
        MvPolynomial.C (c i j') * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j')).coeff j =
      ∑ i ∈ Finset.range (d + 1), (evalZeroY (∑ j' ∈ Finset.range (d - i + 1),
        MvPolynomial.C (c i j') * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j')).coeff j from
      map_sum (Polynomial.lcoeff K j) _ _]
    rw [Finset.sum_eq_single 0]
    · rw [evalZeroY_sum, Nat.sub_zero, show (∑ j' ∈ Finset.range (d + 1), evalZeroY
          (MvPolynomial.C (c 0 j') * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ j')).coeff j =
        ∑ j' ∈ Finset.range (d + 1), (evalZeroY
          (MvPolynomial.C (c 0 j') * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ j')).coeff j from
        map_sum (Polynomial.lcoeff K j) _ _]
      have hterm : ∀ j', evalZeroY (MvPolynomial.C (c 0 j') *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 0 *
          MvPolynomial.X 1 ^ j') = Polynomial.monomial j' (c 0 j') := fun j' ↦ by
        rw [pow_zero, mul_one, evalZeroY_mul, evalZeroY_pow, show (1 : Fin 2) = Fin.last 1 from rfl,
          evalZeroY_X_last, evalZeroY_C, Polynomial.C_mul_X_pow_eq_monomial]
      simp_rw [hterm]
      by_cases hjd : j ≤ d
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; rw [Polynomial.coeff_monomial]; simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · have h0 : c 0 j = 0 := by
          dsimp [c]; by_contra hne
          have hle : (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 j).sum (fun _ e ↦ e) ≤
              f₁.totalDegree :=
            Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e)
              (MvPolynomial.mem_support_iff.mpr hne)
          have hsum :
              (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 j).sum (fun _ e ↦ e) = j := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp
          omega
        rw [h0]
        refine Finset.sum_eq_zero fun j' hj' ↦ by
          rw [Polynomial.coeff_monomial]
          simp [show j' ≠ j by have := Finset.mem_range.mp hj'; omega]
    · intro i _ hi0
      rw [evalZeroY_sum]
      have h0 : ∑ j' ∈ Finset.range (d - i + 1), evalZeroY
          (MvPolynomial.C (c i j') * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ i *
            MvPolynomial.X 1 ^ j') = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ by
          rw [evalZeroY_mul, evalZeroY_mul, evalZeroY_pow,
            show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
            evalZeroY_X_castSucc, zero_pow hi0, mul_zero, zero_mul]
      rw [h0, Polynomial.coeff_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h
  have hq_eval : (q.map φ).eval u₀ = ∑ j ∈ Finset.range (d + 1), φ (c 0 j) * u₀ ^ j := by
    rw [Polynomial.eval_eq_sum_range' (n := d + 1)]
    · refine Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_map, hq_coeff]
    · have h1 : q.natDegree ≤ d := hdeg ▸ natDegree_evalZeroY_le_totalDegree f₁
      exact Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans h1)
  have hq'_eval : D = ∑ j ∈ Finset.range (d + 1), φ (c 0 j) * (j : E) * u₀ ^ (j - 1) := by
    dsimp [D, q']
    rw [← Polynomial.derivative_map, Polynomial.eval_eq_sum_range' (n := d + 1)]
    · have htop0 : ((q.map φ).derivative.coeff d) * u₀ ^ d = 0 := by
        rw [Polynomial.coeff_derivative, Polynomial.coeff_map, hq_coeff]
        have hc0 : c 0 (d + 1) = 0 := by
          dsimp [c]; by_contra hne
          have hle : (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 (d + 1)).sum (fun _ e ↦ e) ≤
              f₁.totalDegree :=
            Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e)
              (MvPolynomial.mem_support_iff.mpr hne)
          have hsum : (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 (d + 1)).sum (fun _ e ↦ e) =
              d + 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp
          omega
        simp [hc0]
      rw [Finset.sum_range_succ, htop0, add_zero]
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coeff_derivative, Polynomial.coeff_map, hq_coeff]
      simp [mul_comm]
    · have h1 : q.natDegree ≤ d := hdeg ▸ natDegree_evalZeroY_le_totalDegree f₁
      exact Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le _).trans
        ((Nat.sub_le _ _).trans (Polynomial.natDegree_map_le.trans h1)))
  -- Helper: evaluate `D ^ (2 * m - 2) * ∏ t : Fin j, coeff (a t) μ` for tuples `a` with `∑ a = r`.
  have hprod_eval : ∀ (j r : ℕ) (a : Fin j → ℕ) (e_tot : ℕ),
      (∑ t, a t = r) → 2 * r - (posFinset a).card ≤ e_tot →
      D ^ e_tot * (∏ t : Fin j, PowerSeries.coeff (a t) μ) =
        D ^ (e_tot - (2 * r - (posFinset a).card)) * u₀ ^ (j - (posFinset a).card) *
          ∏ t ∈ posFinset a, ((henselNum f₁ d (a t)).map φ).eval u₀ := by
    intro j r a e_tot hasum hle
    have hsum_pos : ∑ t ∈ posFinset a, a t = r := by
      rw [← hasum, ← Finset.sum_subset (Finset.subset_univ (posFinset a))]
      intro t _ ht
      simp only [posFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ht; omega
    have hpow_sum : ∑ t ∈ posFinset a, (2 * a t - 1) = 2 * r - (posFinset a).card := by
      have h1 : ∑ t ∈ posFinset a, (2 * a t - 1) + (posFinset a).card = 2 * r := by
        calc ∑ t ∈ posFinset a, (2 * a t - 1) + (posFinset a).card
            = ∑ t ∈ posFinset a, (2 * a t - 1 + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ t ∈ posFinset a, (2 * a t) := Finset.sum_congr rfl fun t ht ↦ by
                have := (Finset.mem_filter.mp ht).2; omega
          _ = 2 * ∑ t ∈ posFinset a, a t := (Finset.mul_sum _ _ _).symm
          _ = 2 * r := by rw [hsum_pos]
      omega
    have hsplit_prod : ∏ t : Fin j, PowerSeries.coeff (a t) μ =
        u₀ ^ (j - (posFinset a).card) *
          (∏ t ∈ posFinset a, ((henselNum f₁ d (a t)).map φ).eval u₀) /
            D ^ (2 * r - (posFinset a).card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin j ↦ 1 ≤ a t)]
      have hzero : ∏ t ∈ Finset.univ.filter (fun t : Fin j ↦ ¬ 1 ≤ a t),
          PowerSeries.coeff (a t) μ = u₀ ^ (j - (posFinset a).card) := by
        have hcard : (Finset.univ.filter (fun t : Fin j ↦ ¬ 1 ≤ a t)).card =
            j - (posFinset a).card := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin j)))
            (p := fun t ↦ 1 ≤ a t)
          rw [Finset.card_univ, Fintype.card_fin] at this
          dsimp [posFinset]; omega
        rw [← hcard, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        have hat0 : a t = 0 := by
          have := (Finset.mem_filter.mp ht).2; omega
        simp [μ, henselSpecSeries, hat0]
      have hpos : ∏ t ∈ posFinset a, PowerSeries.coeff (a t) μ =
          (∏ t ∈ posFinset a, ((henselNum f₁ d (a t)).map φ).eval u₀) /
            D ^ (2 * r - (posFinset a).card) := by
        rw [← hpow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        have hat1 : a t ≠ 0 := by have := (Finset.mem_filter.mp ht).2; omega
        simp [μ, henselSpecSeries, D, q', q, hat1]
      change (∏ t ∈ posFinset a, PowerSeries.coeff (a t) μ) *
        (∏ t ∈ Finset.univ.filter (fun t : Fin j ↦ ¬ 1 ≤ a t), PowerSeries.coeff (a t) μ) = _
      rw [hzero, hpos]; ring
    rw [hsplit_prod]
    conv_lhs =>
      rw [show e_tot = (e_tot - (2 * r - (posFinset a).card)) +
        (2 * r - (posFinset a).card) by omega, pow_add]
    have hDpow : D ^ (2 * r - (posFinset a).card) ≠ 0 := pow_ne_zero _ hD_ne
    rw [mul_div_assoc', mul_comm (D ^ (e_tot - (2 * r - (posFinset a).card))), mul_assoc,
      mul_div_cancel_left₀ _ hDpow]
    ring
  -- Now prove every coefficient `m` of `(bivToPS (map φ f₁ - C (q(u₀)))).eval μ` vanishes!
  have hC_biv : bivToPS (MvPolynomial.C ((q.map φ).eval u₀) : MvPolynomial (Fin 2) E) =
      Polynomial.C (PowerSeries.C ((q.map φ).eval u₀)) := by
    rw [bivToPS_eq_finLast]
    have hcomm := AlgEquiv.commutes (finLastEquiv E 1) ((q.map φ).eval u₀)
    rw [IsScalarTower.algebraMap_apply E (MvPolynomial (Fin 1) E)
      (Polynomial (MvPolynomial (Fin 1) E))] at hcomm
    have h1 : finLastEquiv E 1 (MvPolynomial.C ((q.map φ).eval u₀)) =
        Polynomial.C (MvPolynomial.C ((q.map φ).eval u₀)) := by
      simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
    rw [h1, Polynomial.map_C]
    simp
  have hsub_eval : (bivToPS (MvPolynomial.map φ f₁ - MvPolynomial.C ((q.map φ).eval u₀))).eval μ =
      (bivToPS (MvPolynomial.map φ f₁)).eval μ - PowerSeries.C ((q.map φ).eval u₀) := by
    rw [bivToPS_eq_map, bivToPolyXY_eq_map, map_sub, Polynomial.map_sub, Polynomial.map_sub,
      Polynomial.eval_sub]
    change (bivToPS (MvPolynomial.map φ f₁)).eval μ -
      (bivToPS (MvPolynomial.C ((q.map φ).eval u₀))).eval μ = _
    rw [hC_biv, Polynomial.eval_C]
  rw [hsub_eval, heval_f₁]
  apply PowerSeries.ext; intro m
  rw [map_zero, map_sub, map_sum]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `m = 0`: `q(u₀) - q(u₀) = 0`.
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C, hq_eval]
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, map_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_zero, mul_one, map_mul, map_pow, PowerSeries.constantCoeff_C,
        ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [μ, henselSpecSeries]
    · intro i _ hi0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hi0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h
  · -- `m ≥ 1`: clear denominator `D ^ (2 * m - 2)` and match `henselNum_pos`!
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hm)), sub_zero]
    apply mul_left_cancel₀ (pow_ne_zero (2 * m - 2) hD_ne)
    rw [mul_zero, Finset.mul_sum]
    have hcoeff_term : ∀ i j,
        PowerSeries.coeff m (PowerSeries.C (φ (c i j)) * PowerSeries.X ^ i * μ ^ j) =
        if i ≤ m then φ (c i j) * PowerSeries.coeff (m - i) (μ ^ j) else 0 := by
      intro i j
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp
    simp_rw [map_sum, hcoeff_term]
    -- Split `i = 0` from `1 ≤ i ≤ min m d` (terms with `i > m` are `0`).
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ d))]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have hrest_eq : ∑ i ∈ (Finset.range (d + 1)).erase 0,
        D ^ (2 * m - 2) * ∑ j ∈ Finset.range (d - i + 1),
          (if i ≤ m then φ (c i j) * PowerSeries.coeff (m - i) (μ ^ j) else 0) =
      ∑ i ∈ (Finset.range (min m d + 1)).erase 0,
        ∑ j ∈ Finset.range (d - i + 1),
          φ (c i j) * ∑ a ∈ tupleSumSet j (m - i),
            D ^ (2 * i + (posFinset a).card - 2) * u₀ ^ (j - (posFinset a).card) *
              ∏ t ∈ posFinset a, ((henselNum f₁ d (a t)).map φ).eval u₀ := by
      have hsub : (Finset.range (min m d + 1)).erase 0 ⊆ (Finset.range (d + 1)).erase 0 :=
        Finset.erase_subset_erase 0 (Finset.range_mono (by omega))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : 1 ≤ i := Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1
        have him : i ≤ m := by have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [him, ↓reduceIte, coeff_pow_powerSeries]
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hle : 2 * (m - i) - (posFinset a).card ≤ 2 * m - 2 := by omega
        have h := hprod_eval j (m - i) a (2 * m - 2) (Finset.mem_filter.mp ha).2 hle
        rw [h]
        congr 2; congr 1
        have hkj : (posFinset a).card ≤ 2 * (m - i) := by
          calc (posFinset a).card = ∑ _t ∈ posFinset a, 1 := by simp
            _ ≤ ∑ t ∈ posFinset a, a t := Finset.sum_le_sum fun t ht ↦ (Finset.mem_filter.mp ht).2
            _ ≤ ∑ t : Fin j, a t := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
            _ = m - i := (Finset.mem_filter.mp ha).2
            _ ≤ 2 * (m - i) := by omega
        omega
      · intro i hi hni
        have him : ¬ i ≤ m := by
          intro hle
          apply hni
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
            Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega)⟩
        simp [him]
    -- Split `i = 0` sum into single-entry tuples (giving `D ^ (2m - 1) * μ_m = A_m(u₀)`) and
    -- strict tuples (`∀ t, a t < m`).
    have hi0_eq : D ^ (2 * m - 2) * ∑ j ∈ Finset.range (d + 1),
        φ (c 0 j) * PowerSeries.coeff m (μ ^ j) =
      ((henselNum f₁ d m).map φ).eval u₀ +
        ∑ j ∈ Finset.range (d + 1), φ (c 0 j) *
          ∑ a ∈ (tupleSumSet j m).filter (fun a ↦ ∀ t, a t < m),
            D ^ ((posFinset a).card - 2) * u₀ ^ (j - (posFinset a).card) *
              ∏ t ∈ posFinset a, ((henselNum f₁ d (a t)).map φ).eval u₀ := by
      have hsplit_j : ∀ j ∈ Finset.range (d + 1),
          D ^ (2 * m - 2) * (φ (c 0 j) * PowerSeries.coeff m (μ ^ j)) =
            φ (c 0 j) * (j : E) * u₀ ^ (j - 1) * (D ^ (2 * m - 2) * PowerSeries.coeff m μ) +
            φ (c 0 j) * ∑ a ∈ (tupleSumSet j m).filter (fun a ↦ ∀ t, a t < m),
              D ^ ((posFinset a).card - 2) * u₀ ^ (j - (posFinset a).card) *
                ∏ t ∈ posFinset a, ((henselNum f₁ d (a t)).map φ).eval u₀ := by
        intro j _
        rw [coeff_pow_powerSeries,
          ← Finset.sum_filter_add_sum_filter_not (tupleSumSet j m) (fun a ↦ ∀ t, a t < m),
          mul_add, mul_add, add_comm]
        congr 1
        · -- Single-entry tuples (`¬ ∀ t, a t < m`): biject with `Fin j`!
          have hsingle : ∑ a ∈ (tupleSumSet j m).filter (fun a ↦ ¬ ∀ t, a t < m),
              ∏ t : Fin j, PowerSeries.coeff (a t) μ =
            (j : E) * u₀ ^ (j - 1) * PowerSeries.coeff m μ := by
            have hbij : ∑ a ∈ (tupleSumSet j m).filter (fun a ↦ ¬ ∀ t, a t < m),
                ∏ t : Fin j, PowerSeries.coeff (a t) μ =
              ∑ t₀ : Fin j, ∏ t : Fin j, PowerSeries.coeff (if t = t₀ then m else 0) μ := by
              refine (Finset.sum_bij (fun (t₀ : Fin j) _ ↦ fun t ↦ if t = t₀ then m else 0)
                ?_ ?_ ?_ ?_).symm
              · intro t₀ _
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr (by split_ifs <;> omega),
                    by simp⟩, ?_⟩
                push Not; exact ⟨t₀, by simp⟩
              · intro t₁ _ t₂ _ heq
                by_contra hne
                have := congr_fun heq t₁
                simp [hne] at this; omega
              · intro a ha
                have hasum : ∑ t, a t = m := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                have hnot := (Finset.mem_filter.mp ha).2
                push Not at hnot
                obtain ⟨t₀, ht₀⟩ := hnot
                have hle : a t₀ ≤ m := (Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ t₀)).trans_eq hasum
                have heqm : a t₀ = m := by omega
                refine ⟨t₀, Finset.mem_univ _, funext fun t ↦ ?_⟩
                split_ifs with h
                · subst h; exact heqm.symm
                · have hrest : ∑ t' ∈ Finset.univ.erase t₀, a t' = 0 := by
                    have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ t₀)
                    omega
                  exact (Finset.sum_eq_zero_iff.mp hrest t
                    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ t⟩)).symm
              · intro _ _; rfl
            rw [hbij]
            have hterm : ∀ t₀ : Fin j,
                ∏ t : Fin j, PowerSeries.coeff (if t = t₀ then m else 0) μ =
                  u₀ ^ (j - 1) * PowerSeries.coeff m μ := fun t₀ ↦ by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_comm]
              congr 1
              have hcard : (Finset.univ.erase t₀).card = j - 1 := by simp
              rw [← hcard, ← Finset.prod_const]
              refine Finset.prod_congr rfl fun t ht ↦ ?_
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp ht).1)]
              simp [μ, henselSpecSeries]
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [hsingle]; ring
        · rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hasum : ∑ t, a t = m := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have hk2 : 2 ≤ (posFinset a).card :=
            two_le_posFinset_card hm hasum (Finset.mem_filter.mp ha).2
          have hle : 2 * m - (posFinset a).card ≤ 2 * m - 2 := by omega
          have h := hprod_eval j m a (2 * m - 2) hasum hle
          rw [h]
          congr 2; congr 1
          have hkm : (posFinset a).card ≤ 2 * m := by
            calc (posFinset a).card = ∑ _t ∈ posFinset a, 1 := by simp
              _ ≤ ∑ t ∈ posFinset a, a t := Finset.sum_le_sum fun t ht ↦ (Finset.mem_filter.mp ht).2
              _ ≤ ∑ t : Fin j, a t := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              _ = m := hasum
              _ ≤ 2 * m := by omega
          omega
      rw [Finset.mul_sum, Finset.sum_congr rfl hsplit_j, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_mul, ← hq'_eval, ← mul_assoc, ← pow_succ']
      have h1 :
          D ^ (2 * m - 2 + 1) * PowerSeries.coeff m μ = ((henselNum f₁ d m).map φ).eval u₀ := by
        rw [show 2 * m - 2 + 1 = 2 * m - 1 by omega]
        dsimp [μ, henselSpecSeries]
        rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hm)),
          mul_div_cancel₀ _ (pow_ne_zero _ hD_ne)]
      exact h1
    rw [hi0_eq, hrest_eq]
    have hev_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → Polynomial E),
        (∑ x ∈ s, g x).eval u₀ = ∑ x ∈ s, (g x).eval u₀ :=
      fun s g ↦ map_sum (Polynomial.evalRingHom u₀) g s
    have hAm := congr_arg (fun P : Polynomial K ↦ (P.map φ).eval u₀) (henselNum_pos f₁ d hm)
    simp only [Polynomial.map_neg, Polynomial.eval_neg, Polynomial.map_add, Polynomial.eval_add,
      Polynomial.map_sum, hev_sum, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
      Polynomial.eval_C, Polynomial.map_pow, Polynomial.eval_pow, Polynomial.map_X,
      Polynomial.eval_X, Polynomial.map_prod, Polynomial.eval_prod] at hAm
    rw [hAm]
    dsimp only [D, q', q, c]
    ring


end Papers.arxiv_2402_11915
