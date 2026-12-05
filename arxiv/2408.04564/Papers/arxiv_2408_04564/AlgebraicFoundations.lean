module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Harold Davenport, "First steps
   towards Computational Polynomials in Lean", arXiv:2408.04564,
   https://arxiv.org/abs/2408.04564. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.EuclideanDomain.Defs
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.Span

/-!
# Algebraic Foundations for Computational Polynomials

This module formalizes the foundational algebraic contrasts discussed in Sections 1.2, 1.3,
and 3 of James Harold Davenport, *First steps towards Computational Polynomials in Lean*
(`arXiv:2408.04564`, `main.tex`).

## Main results

- `singletonMvPolyEquiv`: isomorphism `MvPolynomial (Fin 1) R ≃ₐ[R] R[X]` (§1.2, `main.tex:77`).
- `univariate_exponent_ordered_cancel` and `univariate_field_division`: univariate exponent
  subtraction and division with strictly smaller remainder (§1.2, `main.tex:77`).
- `multivariate_exponent_not_comparable` and `multivariate_vars_not_dvd`: failure of exponent
  total divisibility for `x^1 y^0` and `x^0 y^1` (§1.2, `main.tex:77`).
- `univariate_pseudo_division`: pseudo-division of univariate polynomials over any integral
  domain (§1.2, `main.tex:78`).
- `univariate_field_euclideanDomain`, `multivariate_not_principalIdealRing`, and
  `multivariate_not_euclideanDomain`: univariate polynomials over a field form a Euclidean
  domain, whereas multivariate polynomials in at least two variables over any nontrivial
  commutative ring fail to be a PID or Euclidean domain (§1.2, `main.tex:79`).
- `mvPolynomial_subsingleton_of_zero_eq_one` and `mvPolynomial_support_eq_empty_of_subsingleton`:
  triviality of polynomials over the one-element ring (§1.3, `main.tex:80-81`).
- `distributedEquivRecursiveStep` and `distributedEquivRecursiveThree`: canonical algebra
  isomorphisms `R[x, y, z] ≃ₐ[R] R[x][y][z]` (§3, `main.tex:100`).
-/

public section

namespace Papers.arxiv_2408_04564

open Polynomial

section UnivariateVsMultivariate

/-- A univariate polynomial ring is algebra-isomorphic to multivariate polynomials in a single
variable (`Fin 1`) (§1.2, `main.tex:77`). -/
noncomputable def singletonMvPolyEquiv (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 1) R ≃ₐ[R] R[X] :=
  MvPolynomial.uniqueAlgEquiv R (Fin 1)

/-- In the univariate exponent monoid `ℕ`, `b ≤ a` guarantees an exact difference `c` with
`a = b + c` (§1.2, `main.tex:77`). -/
theorem univariate_exponent_ordered_cancel (a b : ℕ) (h : b ≤ a) :
    ∃ c : ℕ, a = b + c :=
  ⟨a - b, (Nat.add_sub_of_le h).symm⟩

/-- Given two nonzero univariate polynomials `f, g` over a field, dividing the higher-degree
polynomial by the lower-degree one yields a remainder `h` which is either zero or has degree
strictly less than `min f.natDegree g.natDegree` (§1.2, `main.tex:77`). -/
theorem univariate_field_division {K : Type*} [Field K] {f g : K[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (∃ q h : K[X], f = q * g + h ∧ (h = 0 ∨ h.natDegree < min f.natDegree g.natDegree)) ∨
    (∃ q h : K[X], g = q * f + h ∧ (h = 0 ∨ h.natDegree < min f.natDegree g.natDegree)) := by
  classical
  rcases le_total g.natDegree f.natDegree with hle | hle
  · left
    refine ⟨f / g, f % g, ?_, ?_⟩
    · rw [mul_comm, EuclideanDomain.div_add_mod]
    · by_cases hr : f % g = 0
      · exact Or.inl hr
      · right
        rw [min_eq_right hle]
        have hlt : (f % g).degree < g.degree := Polynomial.degree_mod_lt f hg
        rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree hg] at hlt
        exact WithBot.coe_lt_coe.mp hlt
  · right
    refine ⟨g / f, g % f, ?_, ?_⟩
    · rw [mul_comm, EuclideanDomain.div_add_mod]
    · by_cases hr : g % f = 0
      · exact Or.inl hr
      · right
        rw [min_eq_left hle]
        have hlt : (g % f).degree < f.degree := Polynomial.degree_mod_lt g hf
        rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree hf] at hlt
        exact WithBot.coe_lt_coe.mp hlt

/-- For bivariate exponent vectors `e₁ = (1, 0)` (representing `x^1 y^0`) and `e₂ = (0, 1)`
(representing `x^0 y^1`), neither can be obtained from the other by adding a nonnegative
exponent vector (§1.2, `main.tex:77`). -/
theorem multivariate_exponent_not_comparable :
    let e₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let e₂ : Fin 2 →₀ ℕ := Finsupp.single 1 1
    (¬ ∃ c : Fin 2 →₀ ℕ, e₁ = e₂ + c) ∧ (¬ ∃ c : Fin 2 →₀ ℕ, e₂ = e₁ + c) := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hc
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
    have h0 : (Finsupp.single (0 : Fin 2) 1) 1 = 0 :=
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)
    omega
  · rintro ⟨c, hc⟩
    have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hc
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0
    have h1 : (Finsupp.single (1 : Fin 2) 1) 0 = 0 :=
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)
    omega

/-- In `MvPolynomial (Fin 2) R` over any nontrivial commutative ring `R`, neither variable `X 0`
nor `X 1` divides the other (§1.2, `main.tex:77`). -/
theorem multivariate_vars_not_dvd {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ (MvPolynomial.X (R := R) (0 : Fin 2) ∣ MvPolynomial.X 1) ∧
    ¬ (MvPolynomial.X (R := R) (1 : Fin 2) ∣ MvPolynomial.X 0) := by
  constructor
  · rintro ⟨q, hq⟩
    have h := congr_arg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : R) else 1)) hq
    simp at h
  · rintro ⟨q, hq⟩
    have h := congr_arg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 1 then (0 : R) else 1)) hq
    simp at h

private theorem pseudo_div_aux {R : Type*} [CommRing R] [IsDomain R] {g : R[X]} (hg : g ≠ 0) :
    ∀ (n : ℕ) (f : R[X]), f.degree < ((g.natDegree + n : ℕ) : WithBot ℕ) →
      ∃ q r : R[X],
        Polynomial.C g.leadingCoeff ^ n * f = q * g + r ∧ r.degree < g.degree
  | 0, f, hf => by
      refine ⟨0, f, ?_, ?_⟩
      · simp
      · rw [Polynomial.degree_eq_natDegree hg]
        simpa using hf
  | n + 1, f, hf => by
      by_cases hlt : f.degree < ((g.natDegree + n : ℕ) : WithBot ℕ)
      · obtain ⟨q, r, heq, hr⟩ := pseudo_div_aux hg n f hlt
        refine ⟨Polynomial.C g.leadingCoeff * q, Polynomial.C g.leadingCoeff * r, ?_, ?_⟩
        · rw [pow_succ', mul_assoc, heq]
          ring
        · have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
          by_cases hr0 : r = 0
          · simp [hr0, Polynomial.degree_eq_natDegree hg]
          · rw [Polynomial.degree_C_mul hlc]
            exact hr
      · have hf0 : f ≠ 0 := by
          intro h0
          apply hlt
          rw [h0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        have hdeg_f : f.degree = (f.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hf0
        have hfn_lt : f.natDegree < g.natDegree + (n + 1) := by
          rw [hdeg_f] at hf
          exact WithBot.coe_lt_coe.mp hf
        have hfn_ge : g.natDegree + n ≤ f.natDegree := by
          rw [hdeg_f] at hlt
          have hnot : ¬ f.natDegree < g.natDegree + n := fun h ↦ hlt (WithBot.coe_lt_coe.mpr h)
          omega
        have hfn_eq : f.natDegree = g.natDegree + n := by omega
        let f' : R[X] :=
          Polynomial.C g.leadingCoeff * f - Polynomial.C f.leadingCoeff * X ^ n * g
        have hf'_deg : f'.degree < ((g.natDegree + n : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro m hm
          have hsub : f'.coeff m = (Polynomial.C g.leadingCoeff * f).coeff m -
              (Polynomial.C f.leadingCoeff * X ^ n * g).coeff m :=
            Polynomial.coeff_sub _ _ m
          rw [hsub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow_mul']
          by_cases hm_eq : m = g.natDegree + n
          · subst hm_eq
            have hle : n ≤ g.natDegree + n := Nat.le_add_left n g.natDegree
            simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
            rw [← hfn_eq, Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
            ring
          · have hm_gt : g.natDegree + n < m := lt_of_le_of_ne hm (Ne.symm hm_eq)
            have hf_zero : f.coeff m = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hle : n ≤ m := by omega
            have hg_zero : g.coeff (m - n) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hf_zero, hle, hg_zero]
        obtain ⟨q', r', heq', hr'⟩ := pseudo_div_aux hg n f' hf'_deg
        refine ⟨q' + Polynomial.C g.leadingCoeff ^ n * (Polynomial.C f.leadingCoeff * X ^ n),
          r', ?_, hr'⟩
        have hstep : Polynomial.C g.leadingCoeff ^ (n + 1) * f =
            Polynomial.C g.leadingCoeff ^ n * f' +
            Polynomial.C g.leadingCoeff ^ n * (Polynomial.C f.leadingCoeff * X ^ n) * g := by
          dsimp [f']
          rw [pow_succ']
          ring
        rw [hstep, heq']
        ring

/-- Univariate pseudo-division over any integral domain `R`: for any `f, g : R[X]` with
`g ≠ 0`, multiplying `f` by `C g.leadingCoeff ^ (f.natDegree + 1 - g.natDegree)` yields
`q, r : R[X]` such that `C g.leadingCoeff ^ k * f = q * g + r` and `r.degree < g.degree`
(equivalently `r = 0 ∨ r.natDegree < g.natDegree`) (§1.2, `main.tex:78`). -/
theorem univariate_pseudo_division {R : Type*} [CommRing R] [IsDomain R]
    (f g : R[X]) (hg : g ≠ 0) :
    ∃ q r : R[X],
      Polynomial.C g.leadingCoeff ^ (f.natDegree + 1 - g.natDegree) * f = q * g + r ∧
      (r = 0 ∨ r.natDegree < g.natDegree) := by
  have hlt : f.degree < ((g.natDegree + (f.natDegree + 1 - g.natDegree) : ℕ) : WithBot ℕ) := by
    by_cases hf0 : f = 0
    · rw [hf0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hf0]
      have hnat : f.natDegree < g.natDegree + (f.natDegree + 1 - g.natDegree) := by omega
      exact WithBot.coe_lt_coe.mpr hnat
  obtain ⟨q, r, heq, hr⟩ := pseudo_div_aux hg (f.natDegree + 1 - g.natDegree) f hlt
  refine ⟨q, r, heq, ?_⟩
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · right
    rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hg] at hr
    exact WithBot.coe_lt_coe.mp hr

/-- Univariate polynomials over any field form a Euclidean domain (§1.2, `main.tex:79`). -/
theorem univariate_field_euclideanDomain (K : Type*) [Field K] :
    Nonempty (EuclideanDomain K[X]) := by
  classical
  exact ⟨inferInstance⟩

private theorem coeff_mul_single_of_coeff_zero {σ R : Type*} [CommRing R]
    (a d : MvPolynomial σ R) (hd0 : d.coeff 0 = 0) (k : σ) :
    (a * d).coeff (Finsupp.single k 1) = a.coeff 0 * d.coeff (Finsupp.single k 1) := by
  classical
  rw [MvPolynomial.coeff_mul]
  have hmem : ((0 : σ →₀ ℕ), Finsupp.single k 1) ∈
      Finset.antidiagonal (Finsupp.single k 1) := by
    simp [Finset.mem_antidiagonal]
  rw [Finset.sum_eq_single ((0 : σ →₀ ℕ), Finsupp.single k 1)]
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    by_cases hv : v = 0
    · simp [hv, hd0]
    · exfalso
      have hle : v ≤ Finsupp.single k 1 := by
        rw [← huv]
        exact le_add_self
      have hvk_le : v k ≤ 1 := by
        simpa [Finsupp.single_eq_same] using hle k
      have hv_other : ∀ m, m ≠ k → v m = 0 := by
        intro m hm
        have hmle := hle m
        rw [Finsupp.single_eq_of_ne hm] at hmle
        exact Nat.eq_zero_of_le_zero hmle
      have hvk_eq : v k = 1 := by
        by_contra hne1
        have hvk0 : v k = 0 := by omega
        apply hv
        ext m
        by_cases hmk : m = k
        · subst hmk; exact hvk0
        · exact hv_other m hmk
      have hv_single : v = Finsupp.single k 1 := by
        ext m
        by_cases hmk : m = k
        · subst hmk; simp [hvk_eq]
        · simp [Finsupp.single_eq_of_ne hmk, hv_other m hmk]
      have hu_zero : u = 0 := by
        rw [hv_single] at huv
        exact add_right_cancel (by
          simpa using huv : u + Finsupp.single k 1 = 0 + Finsupp.single k 1)
      exact hne (Prod.ext hu_zero hv_single)
  · intro hnot
    exact absurd hmem hnot

private theorem eval_zero_eq_coeff_zero {σ R : Type*} [CommRing R] (d : MvPolynomial σ R) :
    MvPolynomial.eval (0 : σ → R) d = d.coeff 0 := by
  have h : MvPolynomial.eval (0 : σ → R) d = MvPolynomial.constantCoeff d := by
    induction d using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n _ => simp
  rw [h, MvPolynomial.constantCoeff_eq]

/-- Over any nontrivial commutative ring `R`, a multivariate polynomial ring in at least two
distinct variables `i ≠ j` is not a principal ideal ring: the ideal `⟨X i, X j⟩` is not
principal (§1.2, `main.tex:79`). -/
theorem multivariate_not_principalIdealRing {σ R : Type*} [CommRing R] [Nontrivial R]
    {i j : σ} (hij : i ≠ j) :
    ¬ IsPrincipalIdealRing (MvPolynomial σ R) := by
  classical
  intro hpir
  let I : Ideal (MvPolynomial σ R) :=
    Ideal.span ({MvPolynomial.X i, MvPolynomial.X j} : Set (MvPolynomial σ R))
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
  have hd_span : I = Ideal.span ({d} : Set (MvPolynomial σ R)) := hd
  have hd_mem : d ∈ I := by
    rw [hd_span]
    exact Ideal.subset_span (Set.mem_singleton d)
  have hxi_mem : MvPolynomial.X i ∈ Ideal.span ({d} : Set (MvPolynomial σ R)) := by
    rw [← hd_span]
    exact Ideal.subset_span (by simp)
  have hxj_mem : MvPolynomial.X j ∈ Ideal.span ({d} : Set (MvPolynomial σ R)) := by
    rw [← hd_span]
    exact Ideal.subset_span (by simp)
  have hd0 : d.coeff 0 = 0 := by
    have heval : MvPolynomial.eval (0 : σ → R) d = 0 := by
      have hle : I ≤ RingHom.ker (MvPolynomial.eval (0 : σ → R)) := by
        rw [Ideal.span_le]
        intro p hp
        rcases hp with rfl | rfl <;> simp
      exact hle hd_mem
    rwa [eval_zero_eq_coeff_zero] at heval
  rw [Ideal.mem_span_singleton] at hxi_mem hxj_mem
  obtain ⟨a, ha⟩ := hxi_mem
  obtain ⟨b, hb⟩ := hxj_mem
  have ha' : a * d = MvPolynomial.X i := by rw [mul_comm, ← ha]
  have hb' : b * d = MvPolynomial.X j := by rw [mul_comm, ← hb]
  have h1 : a.coeff 0 * d.coeff (Finsupp.single i 1) = 1 := by
    have h := congr_arg (fun p : MvPolynomial σ R ↦ p.coeff (Finsupp.single i 1)) ha'
    rw [coeff_mul_single_of_coeff_zero a d hd0 i, MvPolynomial.coeff_X] at h
    simpa using h
  have h2 : b.coeff 0 * d.coeff (Finsupp.single j 1) = 1 := by
    have h := congr_arg (fun p : MvPolynomial σ R ↦ p.coeff (Finsupp.single j 1)) hb'
    rw [coeff_mul_single_of_coeff_zero b d hd0 j, MvPolynomial.coeff_X] at h
    simpa using h
  have h3 : a.coeff 0 * d.coeff (Finsupp.single j 1) = 0 := by
    have h := congr_arg (fun p : MvPolynomial σ R ↦ p.coeff (Finsupp.single j 1)) ha'
    rw [coeff_mul_single_of_coeff_zero a d hd0 j, MvPolynomial.coeff_X] at h
    have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := by
      intro heq
      have h0 := congr_arg (fun f : σ →₀ ℕ ↦ f i) heq
      simp [Finsupp.single_eq_of_ne hij] at h0
    simpa [hne] using h
  have hzero_eq_one : (0 : R) = 1 := by
    calc (0 : R)
        = d.coeff (Finsupp.single i 1) * (a.coeff 0 * d.coeff (Finsupp.single j 1)) *
            b.coeff 0 := by rw [h3]; ring
      _ = (a.coeff 0 * d.coeff (Finsupp.single i 1)) *
            (b.coeff 0 * d.coeff (Finsupp.single j 1)) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1
  exact zero_ne_one hzero_eq_one

/-- Consequently, multivariate polynomials in at least two distinct variables over any
nontrivial commutative ring admit no `EuclideanDomain` structure compatible with their
polynomial ring operations (§1.2, `main.tex:79`). -/
theorem multivariate_not_euclideanDomain {σ R : Type*} [CommRing R] [Nontrivial R]
    {i j : σ} (hij : i ≠ j) (e : EuclideanDomain (MvPolynomial σ R))
    (he : e.toCommRing = (inferInstance : CommRing (MvPolynomial σ R))) : False := by
  have hpir_e : @IsPrincipalIdealRing (MvPolynomial σ R) e.toCommRing.toSemiring := by
    have : EuclideanDomain (MvPolynomial σ R) := e
    infer_instance
  have hpir : IsPrincipalIdealRing (MvPolynomial σ R) := by
    have hsemi : e.toCommRing.toSemiring =
        (inferInstance : CommRing (MvPolynomial σ R)).toSemiring :=
      congr_arg (fun c : CommRing (MvPolynomial σ R) ↦ c.toSemiring) he
    rw [hsemi] at hpir_e
    exact hpir_e
  exact multivariate_not_principalIdealRing hij hpir

end UnivariateVsMultivariate

section TrivialRing

/-- In any commutative ring satisfying `0 = 1`, all elements are equal (§1.3, `main.tex:81`). -/
theorem subsingleton_of_zero_eq_one {R : Type*} [CommRing R] (h : (0 : R) = 1) :
    Subsingleton R :=
  _root_.subsingleton_of_zero_eq_one h

/-- Multivariate polynomials over the one-element ring (`0 = 1`) form a subsingleton
(§1.3, `main.tex:81`). -/
theorem mvPolynomial_subsingleton_of_zero_eq_one {σ R : Type*} [CommRing R] (h : (0 : R) = 1) :
    Subsingleton (MvPolynomial σ R) := by
  have : Subsingleton R := _root_.subsingleton_of_zero_eq_one h
  infer_instance

/-- Every multivariate polynomial over a subsingleton ring has empty support
(§1.3, `main.tex:81`). -/
theorem mvPolynomial_support_eq_empty_of_subsingleton {σ R : Type*} [CommSemiring R]
    [Subsingleton R] (f : MvPolynomial σ R) : f.support = ∅ := by
  have hf : f = 0 := Subsingleton.elim f 0
  simp [hf]

/-- Univariate polynomials over a subsingleton ring form a subsingleton (§1.3, `main.tex:81`). -/
theorem polynomial_subsingleton_of_subsingleton {R : Type*} [Semiring R] [Subsingleton R] :
    Subsingleton R[X] :=
  inferInstance

end TrivialRing

section DistributedVsRecursive

/-- One-step isomorphism between distributed multivariate polynomials in `n + 1` variables and
univariate polynomials over `n`-variable polynomials (§3, `main.tex:100`). -/
noncomputable def distributedEquivRecursiveStep (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] (MvPolynomial (Fin n) R)[X] :=
  MvPolynomial.finSuccEquiv R n

/-- Canonical algebra isomorphism `R[x, y, z] ≃ₐ[R] R[x][y][z]` relating distributed and
recursive representations of three-variable polynomials (§3, `main.tex:100`). -/
noncomputable def distributedEquivRecursiveThree (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 3) R ≃ₐ[R] R[X][X][X] :=
  (MvPolynomial.finSuccEquiv R 2).trans
    (Polynomial.mapAlgEquiv
      ((MvPolynomial.finSuccEquiv R 1).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)))))

/-- Under `distributedEquivRecursiveThree`, the three variables `X 0, X 1, X 2` map to the
outermost, middle, and innermost indeterminates respectively (§3, `main.tex:100`). -/
theorem distributedEquivRecursiveThree_vars (R : Type*) [CommSemiring R] :
    distributedEquivRecursiveThree R (MvPolynomial.X 0) = Polynomial.X ∧
    distributedEquivRecursiveThree R (MvPolynomial.X 1) = Polynomial.C Polynomial.X ∧
    distributedEquivRecursiveThree R (MvPolynomial.X 2) =
      Polynomial.C (Polynomial.C Polynomial.X) := by
  refine ⟨?_, ?_, ?_⟩
  · change Polynomial.map _ (MvPolynomial.finSuccEquiv R 2 (MvPolynomial.X 0)) = Polynomial.X
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  · change Polynomial.map _ (MvPolynomial.finSuccEquiv R 2 (MvPolynomial.X (0 : Fin 2).succ)) =
      Polynomial.C Polynomial.X
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
    congr 1
    change Polynomial.map _ (MvPolynomial.finSuccEquiv R 1 (MvPolynomial.X 0)) = Polynomial.X
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  · change Polynomial.map _ (MvPolynomial.finSuccEquiv R 2 (MvPolynomial.X (1 : Fin 2).succ)) =
      Polynomial.C (Polynomial.C Polynomial.X)
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
    congr 1
    change Polynomial.map _ (MvPolynomial.finSuccEquiv R 1 (MvPolynomial.X (0 : Fin 1).succ)) =
      Polynomial.C Polynomial.X
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
    congr 1
    simp [MvPolynomial.uniqueAlgEquiv_apply]

end DistributedVsRecursive

end Papers.arxiv_2408_04564
