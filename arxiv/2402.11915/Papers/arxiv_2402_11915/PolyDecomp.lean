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


public import Papers.arxiv_2402_11915.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Polynomial Composition Degree, Bézout Identity, and Rational Closure (`arXiv:2402.11915` §2)

This module proves the basic degree, Bézout, and rational-field algebraic-closure lemmas used to
establish multivariate Lüroth factorization and indecomposability results in `arXiv:2402.11915`.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 1. Total Degree Under Univariate Composition and Indecomposable Factors -/

/-- Over an integral domain, `(h ^ k).totalDegree = k * h.totalDegree`. -/
theorem totalDegree_pow_of_isDomain {σ R : Type*} [CommRing R] [IsDomain R]
    (h : MvPolynomial σ R) (k : ℕ) : (h ^ k).totalDegree = k * h.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hh : h = 0
    · subst hh; simp
    · rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero k hh) hh, ih]
      ring

/-- Over a field, for nonzero `g : Polynomial F` and non-constant `h : MvPolynomial σ F`,
`totalDegree (g(h)) = g.natDegree * h.totalDegree`. -/
theorem totalDegree_aeval_polynomial {σ F : Type*} [Field F] {h : MvPolynomial σ F}
    {g : Polynomial F} (hg : g ≠ 0) (hh : 1 ≤ h.totalDegree) :
    (Polynomial.aeval h g).totalDegree = g.natDegree * h.totalDegree := by
  classical
  have hh0 : h ≠ 0 := by intro h0; simp [h0] at hh
  have hsplit : Polynomial.aeval h g =
      MvPolynomial.C g.leadingCoeff * h ^ g.natDegree +
        ∑ i ∈ g.support.erase g.natDegree, MvPolynomial.C (g.coeff i) * h ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      ← Finset.add_sum_erase _ _ (Polynomial.natDegree_mem_support_of_ne_zero hg)]
    simp only [Polynomial.leadingCoeff, MvPolynomial.algebraMap_eq]
  have htop : (MvPolynomial.C g.leadingCoeff * h ^ g.natDegree).totalDegree =
      g.natDegree * h.totalDegree := by
    have hlc : MvPolynomial.C g.leadingCoeff ≠ (0 : MvPolynomial σ F) :=
      MvPolynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg)
    rw [MvPolynomial.totalDegree_mul_of_isDomain hlc (pow_ne_zero _ hh0),
      MvPolynomial.totalDegree_C, zero_add, totalDegree_pow_of_isDomain]
  rcases Nat.eq_zero_or_pos g.natDegree with hdeg0 | hdeg_pos
  · have herase : g.support.erase g.natDegree = ∅ := by
      ext i
      simp only [Finset.mem_erase, Polynomial.mem_support_iff, Finset.notMem_empty, iff_false,
        not_and]
      intro hne hc
      have hle : i ≤ g.natDegree := Polynomial.le_natDegree_of_ne_zero hc
      omega
    rw [hsplit, herase, Finset.sum_empty, add_zero, htop]
  · have hlt : (∑ i ∈ g.support.erase g.natDegree,
        MvPolynomial.C (g.coeff i) * h ^ i).totalDegree < g.natDegree * h.totalDegree := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (Nat.mul_pos hdeg_pos hh)]
      intro i hi
      have hne : i ≠ g.natDegree := (Finset.mem_erase.mp hi).1
      have hmem : i ∈ g.support := (Finset.mem_erase.mp hi).2
      have hle : i < g.natDegree :=
        lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i hmem) hne
      calc (MvPolynomial.C (g.coeff i) * h ^ i).totalDegree
          ≤ (MvPolynomial.C (g.coeff i)).totalDegree + (h ^ i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = i * h.totalDegree := by
            rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_pow_of_isDomain]
        _ < g.natDegree * h.totalDegree := Nat.mul_lt_mul_of_pos_right hle hh
    rw [hsplit, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (htop.symm ▸ hlt), htop]

/-- Every non-constant multivariate polynomial over a field factors as `f = g(h)` with `h`
indecomposable and `1 ≤ g.natDegree` (`main.tex:648`). -/
theorem exists_indecomposable_factor {σ F : Type*} [Field F] {f : MvPolynomial σ F}
    (hf : 1 ≤ f.totalDegree) :
    ∃ (h : MvPolynomial σ F) (g : Polynomial F),
      IsIndecomposable h ∧ 1 ≤ g.natDegree ∧ f = Polynomial.aeval h g := by
  suffices ∀ d : ℕ, ∀ p : MvPolynomial σ F, p.totalDegree = d → 1 ≤ d →
      ∃ (h : MvPolynomial σ F) (g : Polynomial F),
        IsIndecomposable h ∧ 1 ≤ g.natDegree ∧ p = Polynomial.aeval h g from
    this f.totalDegree f rfl hf
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hp hd
    by_cases hind : IsIndecomposable p
    · exact ⟨p, Polynomial.X, hind, by simp, by simp⟩
    · have hdec : IsDecomposable p := by
        rw [isIndecomposable_iff] at hind
        push Not at hind
        exact hind (hp ▸ hd)
      rcases hdec with ⟨h₁, g₁, hg₁, rfl⟩
      have hg₁_ne : g₁ ≠ 0 := by intro h0; simp [h0] at hg₁
      have hh₁_pos : 1 ≤ h₁.totalDegree := by
        by_contra h0
        push Not at h0
        have hdeg0 : h₁.totalDegree = 0 := Nat.lt_one_iff.mp h0
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
        have hC : (Polynomial.aeval h₁ g₁).totalDegree = 0 := by
          have haev : Polynomial.aeval h₁ g₁ =
              MvPolynomial.C (Polynomial.aeval (h₁.coeff 0) g₁) := by
            conv_lhs => rw [hdeg0]
            have h1 := Polynomial.aeval_algHom_apply (Algebra.ofId F (MvPolynomial σ F))
              (h₁.coeff 0) g₁
            simpa only [Algebra.ofId_apply, MvPolynomial.algebraMap_eq] using h1
          rw [haev, MvPolynomial.totalDegree_C]
        omega
      have hmul : g₁.natDegree * h₁.totalDegree = d := by
        rw [← hp, totalDegree_aeval_polynomial hg₁_ne hh₁_pos]
      have hlt : h₁.totalDegree < d := by
        have h2 : 2 * h₁.totalDegree ≤ g₁.natDegree * h₁.totalDegree :=
          Nat.mul_le_mul_right _ hg₁
        omega
      obtain ⟨h, g₂, hind_h, hg₂, hh₁_eq⟩ := ih h₁.totalDegree hlt h₁ rfl hh₁_pos
      refine ⟨h, g₁.comp g₂, hind_h, ?_, ?_⟩
      · rw [Polynomial.natDegree_comp]
        exact Nat.mul_pos (by omega) hg₂
      · rw [hh₁_eq, Polynomial.aeval_comp]

/-- A multivariate polynomial of prime total degree is either indecomposable or a univariate
polynomial of the same degree composed with a linear polynomial (`main.tex:676-682`). -/
theorem prime_totalDegree_indecomposable_or_linear {σ F : Type*} [Field F]
    {f : MvPolynomial σ F} (hp : f.totalDegree.Prime) :
    IsIndecomposable f ∨
      ∃ (h : MvPolynomial σ F) (g : Polynomial F),
        h.totalDegree = 1 ∧ g.natDegree = f.totalDegree ∧ f = Polynomial.aeval h g := by
  obtain ⟨h, g, hind, hg, hfg⟩ := exists_indecomposable_factor hp.one_le
  have hg_ne : g ≠ 0 := by intro h0; simp [h0] at hg
  have hmul : g.natDegree * h.totalDegree = f.totalDegree := by
    rw [hfg, totalDegree_aeval_polynomial hg_ne hind.1]
  rcases hp.eq_one_or_self_of_dvd g.natDegree ⟨h.totalDegree, hmul.symm⟩ with hg1 | hgp
  · left
    have hlin : ∃ a b : F, a ≠ 0 ∧ g = Polynomial.C a * Polynomial.X + Polynomial.C b := by
      refine ⟨g.coeff 1, g.coeff 0, ?_, ?_⟩
      · have hlc := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
        rwa [Polynomial.leadingCoeff, hg1] at hlc
      · ext k
        rcases k with _ | _ | k
        · simp
        · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
    rcases hlin with ⟨a, b, ha, rfl⟩
    refine ⟨hp.one_le, ?_⟩
    rintro ⟨h', g', hg', heq⟩
    apply hind.2
    refine ⟨h', (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b)).comp g', ?_, ?_⟩
    · rw [Polynomial.natDegree_comp]
      have hdeg_lin : (Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b)).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero ha), Polynomial.natDegree_X_sub_C]
      rw [hdeg_lin, one_mul]
      exact hg'
    · rw [Polynomial.aeval_comp, ← heq, hfg]
      simp only [map_mul, map_sub, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
      rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  · right
    have hh1 : h.totalDegree = 1 := by
      have hpos : 0 < f.totalDegree := hp.pos
      rw [hgp] at hmul
      exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using hmul)
    exact ⟨h, g, hh1, hgp, hfg⟩

/-! ### 2. Transcendence, Bézout's Identity, and Algebraic Closure in `RatFunc` -/

/-- A multivariate polynomial over a field is a unit iff it is nonzero of degree 0. -/
theorem isUnit_mvPolynomial_iff {σ F : Type*} [Field F] {p : MvPolynomial σ F} :
    IsUnit p ↔ p ≠ 0 ∧ p.totalDegree = 0 := by
  constructor
  · intro hu
    refine ⟨hu.ne_zero, ?_⟩
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have hq0 : q ≠ 0 := by intro h0; simp [h0] at hq
    have hsum := MvPolynomial.totalDegree_mul_of_isDomain hu.ne_zero hq0
    rw [hq, MvPolynomial.totalDegree_one] at hsum
    omega
  · rintro ⟨hp0, hdeg0⟩
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    rw [hdeg0] at hp0 ⊢
    exact (isUnit_iff_ne_zero.mpr (MvPolynomial.C_ne_zero.mp hp0)).map MvPolynomial.C

/-- Evaluating a nonzero univariate polynomial at a non-constant polynomial is nonzero. -/
theorem aeval_ne_zero_of_one_le_totalDegree {σ F : Type*} [Field F]
    {h : MvPolynomial σ F} (hh : 1 ≤ h.totalDegree) {g : Polynomial F} (hg : g ≠ 0) :
    Polynomial.aeval h g ≠ 0 := by
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hg ⊢
    simpa [MvPolynomial.algebraMap_eq] using Polynomial.C_ne_zero.mp hg
  · intro hzero
    have hdeg := totalDegree_aeval_polynomial hg hh
    rw [hzero, MvPolynomial.totalDegree_zero] at hdeg
    have : 0 < g.natDegree * h.totalDegree := Nat.mul_pos hpos hh
    omega

/-- Evaluation at a non-constant multivariate polynomial is injective on univariate polynomials. -/
theorem aeval_injective_of_one_le_totalDegree {σ F : Type*} [Field F]
    {h : MvPolynomial σ F} (hh : 1 ≤ h.totalDegree) :
    Function.Injective (Polynomial.aeval h : Polynomial F →ₐ[F] MvPolynomial σ F) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra hne
  exact aeval_ne_zero_of_one_le_totalDegree hh hne hg

/-- Dividing two univariate polynomials by their gcd yields coprime polynomials. -/
theorem isCoprime_div_gcd_poly {F : Type*} [Field F] {P₀ Q₀ : Polynomial F}
    (hQ₀ : Q₀ ≠ 0) :
    ∃ P Q : Polynomial F, IsCoprime P Q ∧ Q ≠ 0 ∧ P * Q₀ = Q * P₀ := by
  classical
  set d := EuclideanDomain.gcd P₀ Q₀
  have hd_ne : d ≠ 0 := fun h ↦ hQ₀ (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  obtain ⟨P, hP⟩ := EuclideanDomain.gcd_dvd_left P₀ Q₀
  obtain ⟨Q, hQ⟩ := EuclideanDomain.gcd_dvd_right P₀ Q₀
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ₀ (by rw [hQ, h0, mul_zero])
  have hbez := EuclideanDomain.gcd_eq_gcd_ab P₀ Q₀
  have hcop : IsCoprime P Q := by
    refine ⟨EuclideanDomain.gcdA P₀ Q₀, EuclideanDomain.gcdB P₀ Q₀, ?_⟩
    apply mul_left_cancel₀ hd_ne
    calc d * (EuclideanDomain.gcdA P₀ Q₀ * P + EuclideanDomain.gcdB P₀ Q₀ * Q)
        = (d * P) * EuclideanDomain.gcdA P₀ Q₀ + (d * Q) * EuclideanDomain.gcdB P₀ Q₀ := by ring
      _ = P₀ * EuclideanDomain.gcdA P₀ Q₀ + Q₀ * EuclideanDomain.gcdB P₀ Q₀ := by rw [← hP, ← hQ]
      _ = d * 1 := by rw [← hbez, mul_one]
  refine ⟨P, Q, hcop, hQ_ne, ?_⟩
  apply mul_left_cancel₀ hd_ne
  calc d * (P * Q₀) = (d * P) * Q₀ := by ring
    _ = P₀ * (d * Q) := by rw [← hP, ← hQ]
    _ = d * (Q * P₀) := by ring

/-- For any non-constant polynomial `h ∈ F[x]`, `F(h) ∩ F[x] = F[h]`. -/
theorem exists_polynomial_eq_of_mem_adjoin_single {σ F : Type*} [Field F]
    {h p : MvPolynomial σ F} (hh : 1 ≤ h.totalDegree)
    (hp : algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) p ∈
      IntermediateField.adjoin F
        {algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) h}) :
    ∃ g : Polynomial F, p = Polynomial.aeval h g := by
  classical
  by_cases hp0 : p = 0
  · exact ⟨0, by simp [hp0]⟩
  set L := FractionRing (MvPolynomial σ F)
  set ι := algebraMap (MvPolynomial σ F) L
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  rw [IntermediateField.mem_adjoin_simple_iff] at hp
  rcases hp with ⟨P₀, Q₀, hdiv⟩
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero, div_zero] at hdiv
    exact hp0 (hι_inj (hdiv.trans (map_zero ι).symm))
  obtain ⟨P, Q, hcop, hQ_ne, hcross⟩ := isCoprime_div_gcd_poly hQ₀_ne
  have haev_Q₀ : Polynomial.aeval (ι h) Q₀ ≠ 0 := by
    have hmap : Polynomial.aeval (ι h) Q₀ = ι (Polynomial.aeval h Q₀) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F (MvPolynomial σ F) L) h Q₀
    rw [hmap]
    exact fun hz ↦ aeval_ne_zero_of_one_le_totalDegree hh hQ₀_ne
      (hι_inj (hz.trans (map_zero ι).symm))
  have haev_Q : Polynomial.aeval (ι h) Q ≠ 0 := by
    have hmap : Polynomial.aeval (ι h) Q = ι (Polynomial.aeval h Q) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F (MvPolynomial σ F) L) h Q
    rw [hmap]
    exact fun hz ↦ aeval_ne_zero_of_one_le_totalDegree hh hQ_ne
      (hι_inj (hz.trans (map_zero ι).symm))
  have hmul_L : ι p * Polynomial.aeval (ι h) Q = Polynomial.aeval (ι h) P := by
    have h1 : ι p * Polynomial.aeval (ι h) Q₀ = Polynomial.aeval (ι h) P₀ :=
      (eq_div_iff haev_Q₀).mp hdiv
    apply mul_right_cancel₀ haev_Q₀
    calc ι p * Polynomial.aeval (ι h) Q * Polynomial.aeval (ι h) Q₀
        = (ι p * Polynomial.aeval (ι h) Q₀) * Polynomial.aeval (ι h) Q := by ring
      _ = Polynomial.aeval (ι h) P₀ * Polynomial.aeval (ι h) Q := by rw [h1]
      _ = Polynomial.aeval (ι h) (Q * P₀) := by rw [map_mul, mul_comm]
      _ = Polynomial.aeval (ι h) (P * Q₀) := by rw [hcross]
      _ = Polynomial.aeval (ι h) P * Polynomial.aeval (ι h) Q₀ := map_mul _ _ _
  have hmul : p * Polynomial.aeval h Q = Polynomial.aeval h P := by
    apply hι_inj
    have hmap : ∀ r : Polynomial F, ι (Polynomial.aeval h r) = Polynomial.aeval (ι h) r := fun r ↦
      (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F (MvPolynomial σ F) L) h r).symm
    simpa [ι, map_mul, hmap] using hmul_L
  obtain ⟨U, V, hUV⟩ := hcop
  have hunit : IsUnit (Polynomial.aeval h Q) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨Polynomial.aeval h U * p + Polynomial.aeval h V, ?_⟩
    have h1 := congr_arg (Polynomial.aeval h) hUV
    simp only [map_add, map_mul, map_one] at h1
    calc Polynomial.aeval h Q * (Polynomial.aeval h U * p + Polynomial.aeval h V)
        = Polynomial.aeval h U * (p * Polynomial.aeval h Q) +
            Polynomial.aeval h V * Polynomial.aeval h Q := by ring
      _ = Polynomial.aeval h U * Polynomial.aeval h P +
            Polynomial.aeval h V * Polynomial.aeval h Q := by rw [hmul]
      _ = 1 := h1
  have hQ_deg0 : Q.natDegree = 0 := by
    have h0 := (isUnit_mvPolynomial_iff.mp hunit).2
    rw [totalDegree_aeval_polynomial hQ_ne hh] at h0
    rcases mul_eq_zero.mp h0 with hq0 | hh0
    · exact hq0
    · omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0] at hmul hQ_ne
  have hc_ne : Q.coeff 0 ≠ 0 := Polynomial.C_ne_zero.mp hQ_ne
  refine ⟨Polynomial.C (Q.coeff 0)⁻¹ * P, ?_⟩
  simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hmul ⊢
  rw [← hmul]
  calc p = MvPolynomial.C ((Q.coeff 0)⁻¹ * Q.coeff 0) * p := by
        rw [inv_mul_cancel₀ hc_ne, map_one, one_mul]
    _ = MvPolynomial.C (Q.coeff 0)⁻¹ * (p * MvPolynomial.C (Q.coeff 0)) := by
        rw [map_mul]; ring

/-- Any field `F` is algebraically closed in `RatFunc F`. -/
private lemma mem_algebraMap_of_isAlgebraic_ratFunc {F : Type*} [Field F] {u : RatFunc F}
    (hu : IsAlgebraic F u) : u ∈ Set.range (algebraMap F (RatFunc F)) := by
  classical
  rcases hu with ⟨M, hM_ne, hM_root⟩
  set p := u.num
  set q := u.denom
  have hq_ne : q ≠ 0 := RatFunc.denom_ne_zero u
  have hcop : IsCoprime p q := by
    have hgcd := RatFunc.isCoprime_num_denom u
    exact hgcd
  have hu_eq : u = algebraMap (Polynomial F) (RatFunc F) p /
      algebraMap (Polynomial F) (RatFunc F) q := (RatFunc.num_div_denom u).symm
  -- Clear denominators `q ^ M.natDegree` in `F[X]` to show `q ∣ M.leadingCoeff * p ^ M.natDegree`.
  set d := M.natDegree
  have hclear : ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (M.coeff i) * p ^ i * q ^ (d - i) = 0 := by
    apply RatFunc.algebraMap_injective F
    rw [map_zero, map_sum]
    have hqL : algebraMap (Polynomial F) (RatFunc F) q ≠ 0 :=
      fun h ↦ hq_ne (RatFunc.algebraMap_injective F (by simpa using h))
    have hsum : (∑ i ∈ Finset.range (d + 1),
        algebraMap (Polynomial F) (RatFunc F)
          (Polynomial.C (M.coeff i) * p ^ i * q ^ (d - i))) =
        (algebraMap (Polynomial F) (RatFunc F) q) ^ d * Polynomial.aeval u M := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, map_mul, map_pow, map_pow, hu_eq, div_pow]
      have hC : algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (M.coeff i)) =
          algebraMap F (RatFunc F) (M.coeff i) := rfl
      rw [hC]
      have hpow : (algebraMap (Polynomial F) (RatFunc F) q) ^ d =
          (algebraMap (Polynomial F) (RatFunc F) q) ^ (d - i) *
            (algebraMap (Polynomial F) (RatFunc F) q) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      rw [hpow]
      field_simp [hqL]
    rw [hsum, hM_root, mul_zero]
  have hlc_ne : M.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hM_ne
  have hq_dvd : q ∣ Polynomial.C M.leadingCoeff * p ^ d := by
    have hsplit : Polynomial.C M.leadingCoeff * p ^ d =
        -(∑ i ∈ Finset.range d, Polynomial.C (M.coeff i) * p ^ i * q ^ (d - i)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hclear
      change (∑ i ∈ Finset.range d, Polynomial.C (M.coeff i) * p ^ i * q ^ (d - i)) +
          Polynomial.C M.leadingCoeff * p ^ d = 0 at hclear
      exact eq_neg_of_add_eq_zero_right hclear
    rw [hsplit]
    refine dvd_neg.mpr (Finset.dvd_sum fun i hi ↦ ?_)
    have hilt : i < d := Finset.mem_range.mp hi
    have hpos : 1 ≤ d - i := by omega
    refine dvd_mul_of_dvd_right ?_ _
    exact dvd_pow_self q (by omega)
  have hq_unit : IsUnit q := by
    have hq_dvd_p : q ∣ p ^ d := by
      obtain ⟨r, hr⟩ := hq_dvd
      refine ⟨Polynomial.C M.leadingCoeff⁻¹ * r, ?_⟩
      calc p ^ d = Polynomial.C M.leadingCoeff⁻¹ * (Polynomial.C M.leadingCoeff * p ^ d) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul]
        _ = Polynomial.C M.leadingCoeff⁻¹ * (q * r) := by rw [hr]
        _ = q * (Polynomial.C M.leadingCoeff⁻¹ * r) := by ring
    exact (hcop.symm.pow_right (n := d)).isUnit_of_dvd' dvd_rfl hq_dvd_p
  have hq_deg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
  rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg0] at hq_ne hu_eq
  have hqc : q.coeff 0 ≠ 0 := Polynomial.C_ne_zero.mp hq_ne
  set r := Polynomial.C (q.coeff 0)⁻¹ * p
  have hu_poly : u = algebraMap (Polynomial F) (RatFunc F) r := by
    rw [hu_eq, map_mul]
    have hC : algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (q.coeff 0)) =
        algebraMap F (RatFunc F) (q.coeff 0) := rfl
    have hC' : algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (q.coeff 0)⁻¹) =
        (algebraMap F (RatFunc F) (q.coeff 0))⁻¹ := by
      change algebraMap F (RatFunc F) (q.coeff 0)⁻¹ = _
      exact map_inv₀ _ _
    rw [hC, hC', div_eq_inv_mul]
  have hr_root : Polynomial.aeval r M = 0 := by
    apply RatFunc.algebraMap_injective F
    rw [map_zero]
    have hmap := Polynomial.aeval_algHom_apply
      (IsScalarTower.toAlgHom F (Polynomial F) (RatFunc F)) r M
    exact hmap.symm.trans (by rw [IsScalarTower.coe_toAlgHom', ← hu_poly]; exact hM_root)
  have hr_deg0 : r.natDegree = 0 := by
    by_contra hne
    have hr_pos : 0 < r.natDegree := Nat.pos_of_ne_zero hne
    have hM_pos : 0 < M.natDegree := by
      by_contra h0
      have hd0 : M.natDegree = 0 := Nat.eq_zero_of_le_zero (by omega)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hr_root hM_ne
      simp only [Polynomial.aeval_C, Polynomial.algebraMap_eq] at hr_root
      exact Polynomial.C_ne_zero.mp hM_ne (Polynomial.C_eq_zero.mp hr_root)
    -- Top term `C M.leadingCoeff * r ^ d` has degree `d * r.natDegree`, strictly larger than rest.
    have htop : (Polynomial.C M.leadingCoeff * r ^ d).natDegree = d * r.natDegree := by
      rw [Polynomial.natDegree_C_mul hlc_ne, Polynomial.natDegree_pow]
    have hrest : (∑ i ∈ Finset.range d, Polynomial.C (M.coeff i) * r ^ i).natDegree <
        d * r.natDegree := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.mul_pos hM_pos hr_pos, fun i hi ↦ ?_⟩
      have hilt : i < d := Finset.mem_range.mp hi
      calc (Polynomial.C (M.coeff i) * r ^ i).natDegree
          ≤ (r ^ i).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ = i * r.natDegree := Polynomial.natDegree_pow r i
        _ < d * r.natDegree := Nat.mul_lt_mul_of_pos_right hilt hr_pos
    have hsum : Polynomial.aeval r M =
        Polynomial.C M.leadingCoeff * r ^ d +
          ∑ i ∈ Finset.range d, Polynomial.C (M.coeff i) * r ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
      dsimp only [d]
      simp only [Polynomial.algebraMap_eq, Polynomial.leadingCoeff]
    have hdeg_eq : (Polynomial.aeval r M).natDegree = d * r.natDegree := by
      rw [hsum, Polynomial.natDegree_add_eq_left_of_natDegree_lt (htop.symm ▸ hrest), htop]
    rw [hr_root, Polynomial.natDegree_zero] at hdeg_eq
    have : 0 < d * r.natDegree := Nat.mul_pos hM_pos hr_pos
    omega
  refine ⟨r.coeff 0, ?_⟩
  rw [hu_poly]
  conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg0]
  rfl

/-- Inductive step for `mem_adjoin_single_X_of_isAlgebraic` when the variable index is not the last
coordinate (`k' = k₀.castSucc`). -/
private lemma mem_adjoin_single_X_castSucc {K : Type*} [Field K] {n : ℕ}
    (ih : ∀ (k₀ : Fin (n + 1)) (y : FractionRing (MvPolynomial (Fin (n + 1)) K)),
      IsAlgebraic (IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin (n + 1)) K) (FractionRing (MvPolynomial (Fin (n + 1)) K))
          (MvPolynomial.X k₀)}) y →
      y ∈ IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin (n + 1)) K) (FractionRing (MvPolynomial (Fin (n + 1)) K))
          (MvPolynomial.X k₀)})
    (k₀ : Fin (n + 1)) (w : FractionRing (MvPolynomial (Fin (n + 2)) K))
    (hw : IsAlgebraic (IntermediateField.adjoin K
      {algebraMap (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K))
        (MvPolynomial.X k₀.castSucc)}) w) :
    w ∈ IntermediateField.adjoin K
      {algebraMap (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K))
        (MvPolynomial.X k₀.castSucc)} := by
  classical
  let R := MvPolynomial (Fin (n + 1)) K
  let L₀ := FractionRing R
  let R' := MvPolynomial (Fin (n + 2)) K
  let L' := FractionRing R'
  -- Embed `R' ≃ Polynomial R ↪ Polynomial L₀ ↪ RatFunc L₀`, inducing `L' ↪ RatFunc L₀`.
  let embR : R' →ₐ[K] Polynomial L₀ :=
    (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K R L₀)).comp (finLastEquiv K (n + 1)).toAlgHom
  have hembR_inj : Function.Injective embR := by
    refine (Polynomial.map_injective _ (IsFractionRing.injective R L₀)).comp
      (finLastEquiv K (n + 1)).injective
  let embF : L' →ₐ[K] RatFunc L₀ :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors R') (S := L')
      (f := (IsScalarTower.toAlgHom K (Polynomial L₀) (RatFunc L₀)).comp embR)
      (fun y ↦ isUnit_iff_ne_zero.mpr (by
        intro h0
        have hy0 : embR y.1 = 0 := RatFunc.algebraMap_injective L₀ (by simpa using h0)
        exact nonZeroDivisors.ne_zero y.2 (hembR_inj (by simpa using hy0))))
  have hembF_inj : Function.Injective embF := RingHom.injective embF.toRingHom
  have hembF_alg : ∀ p : R', embF (algebraMap R' L' p) =
      algebraMap (Polynomial L₀) (RatFunc L₀)
        ((finLastEquiv K (n + 1) p).map (algebraMap R L₀)) := fun p ↦ by
    have h1 : embF (algebraMap R' L' p) =
        ((IsScalarTower.toAlgHom K (Polynomial L₀) (RatFunc L₀)).comp embR) p :=
      (IsLocalization.liftAlgHom_apply _ _).trans (IsLocalization.lift_eq _ p)
    exact h1
  have hembF_X : embF (algebraMap R' L' (MvPolynomial.X k₀.castSucc)) =
      algebraMap L₀ (RatFunc L₀) (algebraMap R L₀ (MvPolynomial.X k₀)) := by
    rw [hembF_alg, finLastEquiv_X_castSucc, Polynomial.map_C]
    rfl
  -- Every element of `K(X k₀.castSucc)` maps into `algebraMap L₀ (RatFunc L₀)`.
  have hKXk_in_L0 : ∀ x ∈ IntermediateField.adjoin K
      {algebraMap R' L' (MvPolynomial.X k₀.castSucc)},
      ∃ y : L₀, embF x = algebraMap L₀ (RatFunc L₀) y := by
    intro x hx
    rw [IntermediateField.mem_adjoin_simple_iff] at hx
    rcases hx with ⟨P, Q, rfl⟩
    refine ⟨Polynomial.aeval (algebraMap R L₀ (MvPolynomial.X k₀)) P /
        Polynomial.aeval (algebraMap R L₀ (MvPolynomial.X k₀)) Q, ?_⟩
    rw [map_div₀, map_div₀]
    have h1 : ∀ r : Polynomial K,
        embF (Polynomial.aeval (algebraMap R' L' (MvPolynomial.X k₀.castSucc)) r) =
          algebraMap L₀ (RatFunc L₀)
            (Polynomial.aeval (algebraMap R L₀ (MvPolynomial.X k₀)) r) := fun r ↦ by
      rw [← Polynomial.aeval_algHom_apply embF, hembF_X]
      exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K L₀ (RatFunc L₀))
        (algebraMap R L₀ (MvPolynomial.X k₀)) r
    rw [h1 P, h1 Q]
  -- Hence `embF w` is algebraic over `L₀` in `RatFunc L₀`, so `embF w = algebraMap L₀ _ y₀`.
  have h_alg_L0 : IsAlgebraic L₀ (embF w) := by
    rcases hw with ⟨P, hP_ne, hP_root⟩
    choose c hc using fun i ↦ hKXk_in_L0 (P.coeff i).1 (P.coeff i).2
    let Q : Polynomial L₀ := ∑ i ∈ P.support, Polynomial.monomial i (c i)
    have hQ_coeff : ∀ i, Q.coeff i = if i ∈ P.support then c i else 0 := by
      intro i
      dsimp [Q]
      rw [show (∑ j ∈ P.support, Polynomial.monomial j (c j)).coeff i =
        ∑ j ∈ P.support, (Polynomial.monomial j (c j)).coeff i from
          map_sum (Polynomial.lcoeff L₀ i) _ _]
      by_cases hi : i ∈ P.support
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; rw [Polynomial.coeff_monomial]; simp [hji]
        · intro h; exact absurd hi h
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Polynomial.coeff_monomial]
        have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [hne]
    have hQ_ne : Q ≠ 0 := by
      obtain ⟨i₀, hi₀_mem⟩ := Polynomial.support_nonempty.mpr hP_ne
      have hi₀ : P.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀_mem
      intro hQ0
      have hc0 : c i₀ = 0 := by
        have := congr_arg (fun r : Polynomial L₀ ↦ r.coeff i₀) hQ0
        rw [hQ_coeff, Polynomial.coeff_zero] at this
        simpa [hi₀_mem] using this
      have hzero : embF (P.coeff i₀).1 = 0 := by rw [hc i₀, hc0, map_zero]
      exact hi₀ (Subtype.ext (hembF_inj (by simpa using hzero)))
    refine ⟨Q, hQ_ne, ?_⟩
    have hev : Polynomial.aeval (embF w) Q = embF (Polynomial.aeval w P) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
        Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
      have hsub : Q.support ⊆ P.support := by
        intro i hi
        rw [Polynomial.mem_support_iff, hQ_coeff] at hi
        by_contra hnot; simp [hnot] at hi
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hQ_coeff]
        simp only [hi, ↓reduceIte]
        rw [map_mul, map_pow, ← hc i]
        rfl
      · intro i hi hnot
        rw [Polynomial.notMem_support_iff] at hnot
        rw [hnot, map_zero, zero_mul]
    rw [hev, hP_root, map_zero]
  obtain ⟨y₀, hy₀⟩ := mem_algebraMap_of_isAlgebraic_ratFunc h_alg_L0
  -- Embed `L₀ ↪ L'` via `castSucc`, matching `embF` on `L₀`, so `w = inclF y₀`.
  let inclR : R →ₐ[K] R' := MvPolynomial.rename (Fin.castSucc : Fin (n + 1) → Fin (n + 2))
  have hinclR_inj : Function.Injective inclR :=
    MvPolynomial.rename_injective _ (Fin.castSucc_injective (n + 1))
  let inclF : L₀ →ₐ[K] L' :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors R) (S := L₀)
      (f := (IsScalarTower.toAlgHom K R' L').comp inclR)
      (fun y ↦ isUnit_iff_ne_zero.mpr (fun h0 ↦ nonZeroDivisors.ne_zero y.2 (hinclR_inj
        (IsFractionRing.injective R' L' (by simpa using h0)))))
  have hinclF_alg : ∀ p : R, inclF (algebraMap R L₀ p) = algebraMap R' L' (inclR p) := fun p ↦
    (IsLocalization.liftAlgHom_apply _ _).trans (IsLocalization.lift_eq _ p)
  have hembF_inclF : ∀ z : L₀, embF (inclF z) = algebraMap L₀ (RatFunc L₀) z := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hpoly : ∀ p : R, embF (inclF (algebraMap R L₀ p)) =
        algebraMap L₀ (RatFunc L₀) (algebraMap R L₀ p) := fun p ↦ by
      have h1 : finLastEquiv K (n + 1) (inclR p) = Polynomial.C p := by
        induction p using MvPolynomial.induction_on with
        | C c =>
          rw [show inclR (MvPolynomial.C c) = MvPolynomial.C c from MvPolynomial.rename_C _ c]
          have hcomm := AlgEquiv.commutes (finLastEquiv K (n + 1)) c
          rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (n + 1)) K)
            (Polynomial (MvPolynomial (Fin (n + 1)) K))] at hcomm
          simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
        | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
        | mul_X p i hp =>
          rw [map_mul, map_mul, hp,
            show inclR (MvPolynomial.X i) = MvPolynomial.X i.castSucc from
              MvPolynomial.rename_X _ i,
            finLastEquiv_X_castSucc, ← Polynomial.C_mul]
      rw [hinclF_alg, hembF_alg, h1, Polynomial.map_C]
      rfl
    rw [map_div₀, map_div₀, map_div₀, hpoly a, hpoly b]
  have hw_eq : w = inclF y₀ := hembF_inj (by rw [← hy₀, hembF_inclF])
  have hinclF_X : inclF (algebraMap R L₀ (MvPolynomial.X k₀)) =
      algebraMap R' L' (MvPolynomial.X k₀.castSucc) := by
    rw [hinclF_alg, show inclR (MvPolynomial.X k₀) = MvPolynomial.X k₀.castSucc from
      MvPolynomial.rename_X _ k₀]
  -- Apply `ih` to `y₀ ∈ L₀`, which is algebraic over `K(X k₀)`.
  have hy₀_alg : IsAlgebraic (IntermediateField.adjoin K
      {algebraMap R L₀ (MvPolynomial.X k₀)}) y₀ := by
    rcases hw with ⟨P, hP_ne, hP_root⟩
    have hpull : ∀ x ∈ IntermediateField.adjoin K
        {algebraMap R' L' (MvPolynomial.X k₀.castSucc)},
        ∃ y ∈ IntermediateField.adjoin K {algebraMap R L₀ (MvPolynomial.X k₀)},
          inclF y = x := by
      intro x hx
      rw [IntermediateField.mem_adjoin_simple_iff] at hx
      rcases hx with ⟨A, B, rfl⟩
      refine ⟨Polynomial.aeval (algebraMap R L₀ (MvPolynomial.X k₀)) A /
          Polynomial.aeval (algebraMap R L₀ (MvPolynomial.X k₀)) B,
          (IntermediateField.mem_adjoin_simple_iff _ _).mpr ⟨A, B, rfl⟩, ?_⟩
      rw [map_div₀, ← Polynomial.aeval_algHom_apply inclF,
        ← Polynomial.aeval_algHom_apply inclF, hinclF_X]
    choose c hc_mem hc_eq using fun i ↦ hpull (P.coeff i).1 (P.coeff i).2
    let E₀ := IntermediateField.adjoin K {algebraMap R L₀ (MvPolynomial.X k₀)}
    let Q : Polynomial E₀ := ∑ i ∈ P.support, Polynomial.monomial i ⟨c i, hc_mem i⟩
    have hQ_coeff : ∀ i, Q.coeff i = if i ∈ P.support then ⟨c i, hc_mem i⟩ else 0 := by
      intro i
      dsimp [Q]
      rw [show (∑ j ∈ P.support, Polynomial.monomial j (⟨c j, hc_mem j⟩ : E₀)).coeff i =
        ∑ j ∈ P.support, (Polynomial.monomial j (⟨c j, hc_mem j⟩ : E₀)).coeff i from
          map_sum (Polynomial.lcoeff E₀ i) _ _]
      by_cases hi : i ∈ P.support
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; rw [Polynomial.coeff_monomial]; simp [hji]
        · intro h; exact absurd hi h
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Polynomial.coeff_monomial]
        have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [hne]
    have hQ_ne : Q ≠ 0 := by
      obtain ⟨i₀, hi₀_mem⟩ := Polynomial.support_nonempty.mpr hP_ne
      have hi₀ : P.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀_mem
      intro hQ0
      have hc0 : c i₀ = 0 := by
        have := congr_arg (fun r : Polynomial E₀ ↦ (r.coeff i₀).1) hQ0
        rw [hQ_coeff, Polynomial.coeff_zero] at this
        simpa [hi₀_mem] using this
      have : (P.coeff i₀).1 = 0 := by rw [← hc_eq i₀, hc0, map_zero]
      exact hi₀ (Subtype.ext this)
    refine ⟨Q, hQ_ne, ?_⟩
    apply RingHom.injective inclF.toRingHom
    change inclF (Polynomial.aeval y₀ Q) = inclF 0
    rw [map_zero]
    have hev : inclF (Polynomial.aeval y₀ Q) = Polynomial.aeval w P := by
      rw [hw_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
        Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
      have hsub : Q.support ⊆ P.support := by
        intro i hi
        rw [Polynomial.mem_support_iff, hQ_coeff] at hi
        by_contra hnot; simp [hnot] at hi
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hQ_coeff]
        simp only [hi, ↓reduceIte]
        rw [map_mul, map_pow]
        exact congr_arg (· * inclF y₀ ^ i) (hc_eq i)
      · intro i hi hnot
        rw [Polynomial.notMem_support_iff] at hnot
        rw [hnot, map_zero, zero_mul, map_zero]
    rw [hev, hP_root]
  have hy₀_mem := ih k₀ y₀ hy₀_alg
  rw [IntermediateField.mem_adjoin_simple_iff] at hy₀_mem
  rcases hy₀_mem with ⟨A, B, rfl⟩
  rw [hw_eq, IntermediateField.mem_adjoin_simple_iff]
  refine ⟨A, B, ?_⟩
  rw [map_div₀, ← Polynomial.aeval_algHom_apply inclF,
    ← Polynomial.aeval_algHom_apply inclF, hinclF_X]

/-- For any `n` and `k`, `K(X k)` is algebraically closed in `Frac(K[x₀, ..., x_{n-1}])`. -/
theorem mem_adjoin_single_X_of_isAlgebraic {K : Type*} [Field K] :
    ∀ (n : ℕ) (k : Fin n) (u : FractionRing (MvPolynomial (Fin n) K)),
      IsAlgebraic (IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (MvPolynomial.X k)}) u →
      u ∈ IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (MvPolynomial.X k)}
  | 0, k, _, _ => Fin.elim0 k
  | 1, k, u, _ => by
    have hk0 : k = 0 := Subsingleton.elim _ _
    subst hk0
    obtain ⟨a, b, hb, hu_eq⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) K) u
    rw [← hu_eq]
    have hmem_poly : ∀ p : MvPolynomial (Fin 1) K,
        algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) p ∈
          IntermediateField.adjoin K
            {algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))
              (MvPolynomial.X 0)} := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hC : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))
            (MvPolynomial.C c) = algebraMap K _ c := rfl
        rw [hC]
        exact IntermediateField.algebraMap_mem _ c
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p j hp =>
        have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        rw [map_mul]
        exact mul_mem hp (IntermediateField.mem_adjoin_simple_self K _)
    exact div_mem (hmem_poly a) (hmem_poly b)
  | n + 2, k, u, hu => by
    let j : Fin (n + 2) := if k = Fin.last (n + 1) then 0 else Fin.last (n + 1)
    have hjk : j ≠ k := by
      dsimp [j]
      split_ifs with h
      · rw [h]; intro h0; exact absurd (congr_arg Fin.val h0) (by simp)
      · exact Ne.symm h
    let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap j (Fin.last (n + 1))
    let eR : MvPolynomial (Fin (n + 2)) K ≃ₐ[K] MvPolynomial (Fin (n + 2)) K :=
      MvPolynomial.renameEquiv K σ
    let eF : FractionRing (MvPolynomial (Fin (n + 2)) K) ≃ₐ[K]
        FractionRing (MvPolynomial (Fin (n + 2)) K) :=
      IsFractionRing.algEquivOfAlgEquiv eR
    have hk'_ne : σ k ≠ Fin.last (n + 1) := by
      intro h
      have := σ.injective (h.trans (Equiv.swap_apply_left j (Fin.last (n + 1))).symm)
      exact hjk this.symm
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (n + 1), k₀.castSucc = σ k :=
      ⟨(σ k).castPred hk'_ne, Fin.castSucc_castPred (σ k) hk'_ne⟩
    have hmap_X : eF (algebraMap (MvPolynomial (Fin (n + 2)) K)
        (FractionRing (MvPolynomial (Fin (n + 2)) K)) (MvPolynomial.X k)) =
        algebraMap (MvPolynomial (Fin (n + 2)) K)
          (FractionRing (MvPolynomial (Fin (n + 2)) K)) (MvPolynomial.X k₀.castSucc) := by
      rw [hk₀, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
      simp [eR]
    have hmem_img : eF u ∈ IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K))
          (MvPolynomial.X k₀.castSucc)} := by
      refine mem_adjoin_single_X_castSucc (mem_adjoin_single_X_of_isAlgebraic (n + 1)) k₀ (eF u) ?_
      rcases hu with ⟨P, hP_ne, hP_root⟩
      let E₁ := IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K))
          (MvPolynomial.X k)}
      let E₂ := IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K))
          (MvPolynomial.X k₀.castSucc)}
      have hE_eq : E₁.map eF.toAlgHom = E₂ := by
        rw [IntermediateField.adjoin_map]
        simp [E₂, hmap_X]
      let φ : E₁ →+* E₂ :=
        { toFun := fun x ↦ ⟨eF x.1, hE_eq ▸ ⟨x.1, x.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one eF)
          map_mul' := fun x y ↦ Subtype.ext (map_mul eF x.1 y.1)
          map_zero' := Subtype.ext (map_zero eF)
          map_add' := fun x y ↦ Subtype.ext (map_add eF x.1 y.1) }
      have hφ_inj : Function.Injective φ := fun x y h ↦
        Subtype.ext (eF.injective (congr_arg Subtype.val h))
      refine ⟨P.map φ, fun h0 ↦ hP_ne (Polynomial.map_injective φ hφ_inj
        (h0.trans (Polynomial.map_zero φ).symm)), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap E₂ _).comp φ = eF.toRingEquiv.toRingHom.comp (algebraMap E₁ _) := by
        ext x; rfl
      rw [hcomp]
      change Polynomial.eval₂ (eF.toRingEquiv.toRingHom.comp (algebraMap E₁ _))
        (eF.toRingEquiv.toRingHom u) P = 0
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hP_root, map_zero]
    have hback : (IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K))
          (MvPolynomial.X k₀.castSucc)}).map eF.symm.toAlgHom =
        IntermediateField.adjoin K
          {algebraMap (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K))
            (MvPolynomial.X k)} := by
      rw [IntermediateField.adjoin_map]
      simp only [Set.image_singleton]
      rw [← hmap_X]
      change IntermediateField.adjoin K {eF.symm (eF _)} = _
      rw [AlgEquiv.symm_apply_apply]
    have h1 : eF.symm (eF u) ∈ (IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K))
          (MvPolynomial.X k₀.castSucc)}).map eF.symm.toAlgHom := ⟨eF u, hmem_img, rfl⟩
    rw [AlgEquiv.symm_apply_apply, hback] at h1
    exact h1


end Papers.arxiv_2402_11915
