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


public import Papers.arxiv_2402_11915.PolyDecomp

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Multivariate Lüroth Criterion for Indecomposable Polynomials (`arXiv:2402.11915` §2)

This module proves that over an algebraically closed field `K`, any proper algebraic extension of
`K(f)` inside `Frac(K[x₁, ..., xₙ])` forces `f` to be decomposable over `K`.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 3. Multivariate Lüroth Theorem for `K(f, u)` and Polynomial Generators -/

private lemma exists_eval_ne_zero_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {p : Polynomial K} (hp : p ≠ 0) : ∃ c : K, p.eval c ≠ 0 := by
  by_contra hall
  push Not at hall
  have hinf : Infinite K := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let _ := Fintype.ofFinite K
    let q : Polynomial K := 1 + ∏ a : K, (Polynomial.X - Polynomial.C a)
    have hq_deg : q.degree ≠ 0 := by
      have hprod_mon : (∏ a : K, (Polynomial.X - Polynomial.C a)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hprod_deg : (∏ a : K, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card K := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp
      have hpos : 0 < Fintype.card K := Fintype.card_pos
      have hq_nat : q.natDegree = Fintype.card K := by
        dsimp [q]
        rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact hprod_deg
        · rw [Polynomial.natDegree_one, hprod_deg]; exact hpos
      have hq_ne : q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hq_nat; omega
      rw [Polynomial.degree_eq_natDegree hq_ne, hq_nat]
      exact_mod_cast hpos.ne'
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hq_deg
    have hprod0 : (∏ a : K, (Polynomial.X - Polynomial.C a)).eval r = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
    have h1 : q.eval r = 1 := by simp [q, hprod0]
    rw [hr.eq_zero] at h1
    exact zero_ne_one h1
  exact hp (Polynomial.funext fun x ↦ by simp [hall x])

/-- Evaluation of the last variable `X (Fin.last n)` at `c : K`. -/
private noncomputable def evalLast {K : Type*} [CommSemiring K] {n : ℕ} (c : K) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (Fin.snoc (fun i : Fin n ↦ MvPolynomial.X i) (MvPolynomial.C c))

private lemma evalLast_X_castSucc {K : Type*} [CommSemiring K] {n : ℕ} (c : K) (i : Fin n) :
    evalLast c (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
  simp [evalLast]

private lemma evalLast_X_last {K : Type*} [CommSemiring K] {n : ℕ} (c : K) :
    evalLast c (MvPolynomial.X (Fin.last n)) = MvPolynomial.C c := by
  simp [evalLast]

private lemma coeff_evalLast_eq_poly_eval {K : Type*} [CommRing K] {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) K) (m' : Fin n →₀ ℕ) :
    ∃ P : Polynomial K,
      (∀ k : ℕ, P.coeff k = q.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc m' k))) ∧
      ∀ c : K, (evalLast c q).coeff m' = P.eval c := by
  classical
  let P : Polynomial K := ∑ m ∈ q.support,
    if (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m i.castSucc) = m' then
      Polynomial.monomial (m (Fin.last n)) (q.coeff m)
    else 0
  refine ⟨P, ?_, ?_⟩
  · intro k
    let m₀ : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.snoc m' k)
    have hsum : P.coeff k = ∑ m ∈ q.support,
        (if (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m i.castSucc) = m' then
          Polynomial.monomial (m (Fin.last n)) (q.coeff m) else 0).coeff k :=
      map_sum (Polynomial.lcoeff K k) _ _
    rw [hsum]
    by_cases hm₀ : m₀ ∈ q.support
    · rw [Finset.sum_eq_single m₀]
      · have hrestr : (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m₀ i.castSucc) = m' := by
          ext i; simp [m₀]
        have hlast : m₀ (Fin.last n) = k := by simp [m₀]
        simp only [hrestr, ↓reduceIte, hlast, Polynomial.coeff_monomial, Finsupp.single_eq_same]
        rfl
      · intro m _ hne
        split_ifs with hr
        · rw [Polynomial.coeff_monomial]
          refine Finsupp.single_eq_of_ne fun hlast ↦ hne ?_
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [m₀, hlast]
          · have hi := congr_arg (fun f : Fin n →₀ ℕ ↦ f i) hr
            simpa [m₀] using hi
        · simp
      · intro h; exact absurd hm₀ h
    · rw [MvPolynomial.notMem_support_iff.mp hm₀]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      split_ifs with hr
      · rw [Polynomial.coeff_monomial]
        refine Finsupp.single_eq_of_ne fun hlast ↦ hm₀ ?_
        have heq : m = m₀ := by
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [m₀, hlast]
          · have hi := congr_arg (fun f : Fin n →₀ ℕ ↦ f i) hr
            simpa [m₀] using hi
        exact heq ▸ hm
      · simp
  · intro c
    have hev : evalLast c q = ∑ m ∈ q.support,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m i.castSucc)
          (q.coeff m * c ^ m (Fin.last n)) := by
      conv_lhs => rw [q.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [evalLast, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_castSucc, Fin.snoc_last, MvPolynomial.monomial_eq]
      simp only [Fin.snoc_castSucc, ← map_pow]
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      have hprod : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^
          ((Finsupp.equivFunOnFinite.symm fun j : Fin n ↦ m j.castSucc) i)) =
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ m i.castSucc :=
        Finset.prod_congr rfl fun i _ ↦ by simp
      rw [hprod, map_mul]
      ring
    rw [hev, MvPolynomial.coeff_sum]
    dsimp [P]
    rw [show Polynomial.eval c (∑ m ∈ q.support,
        if (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m i.castSucc) = m' then
          Polynomial.monomial (m (Fin.last n)) (q.coeff m)
        else 0) =
      ∑ m ∈ q.support, Polynomial.eval c
        (if (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m i.castSucc) = m' then
          Polynomial.monomial (m (Fin.last n)) (q.coeff m)
        else 0) from map_sum (Polynomial.evalRingHom c) _ _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · simp [Polynomial.eval_monomial]
    · simp

/-- First step of specialization: picks `c : K` and a localized subalgebra `Ab ≤ Frac(K[x])`
containing `K[x]` and `u`, with a specialization hom `ψ : Ab →ₐ[K] Frac(K[x'])`. -/
private lemma exists_ab_specialization {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K)
    (u : FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hm₁ : ∃ m₁ ∈ f.support, ∃ i₁ : Fin (n + 1), i₁ ≠ Fin.last n ∧ m₁ i₁ ≠ 0) :
    ∃ (c : K) (Ab : Subalgebra K (FractionRing (MvPolynomial (Fin (n + 1)) K)))
      (ψ : Ab →ₐ[K] FractionRing (MvPolynomial (Fin n) K)),
      1 ≤ (evalLast c f).totalDegree ∧
      (∀ p : MvPolynomial (Fin (n + 1)) K,
        algebraMap (MvPolynomial (Fin (n + 1)) K)
          (FractionRing (MvPolynomial (Fin (n + 1)) K)) p ∈ Ab) ∧
      u ∈ Ab ∧
      (∀ (x : Ab) (p : MvPolynomial (Fin (n + 1)) K),
        x.1 = algebraMap (MvPolynomial (Fin (n + 1)) K)
          (FractionRing (MvPolynomial (Fin (n + 1)) K)) p →
        ψ x = algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (evalLast c p)) := by
  classical
  let R := MvPolynomial (Fin (n + 1)) K
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  obtain ⟨m₁, hm₁_supp, i₁, hi₁_ne, hm₁_pos⟩ := hm₁
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀.castSucc = i₁ :=
    ⟨i₁.castPred hi₁_ne, Fin.castSucc_castPred i₁ hi₁_ne⟩
  let m₁' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m₁ i.castSucc
  have hm₁'_apply : ∀ i : Fin n, m₁' i = m₁ i.castSucc := fun i ↦ rfl
  obtain ⟨P₁, hP₁_coeff, hP₁_eval⟩ := coeff_evalLast_eq_poly_eval f m₁'
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have hc := hP₁_coeff (m₁ (Fin.last n))
    rw [h0, Polynomial.coeff_zero] at hc
    have heq : (Finsupp.equivFunOnFinite.symm (Fin.snoc m₁' (m₁ (Fin.last n)))) = m₁ := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [m₁']
    rw [heq] at hc
    exact MvPolynomial.mem_support_iff.mp hm₁_supp hc.symm
  obtain ⟨a, b, hb_nz, hu_div⟩ := IsFractionRing.div_surjective (A := R) u
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_nz
  have hbL : ι b ≠ 0 := fun h ↦ hb_ne (IsFractionRing.injective R L (h.trans (map_zero ι).symm))
  have hb_supp : b.support.Nonempty := MvPolynomial.support_nonempty.mpr hb_ne
  obtain ⟨m₂, hm₂_supp⟩ := hb_supp
  let m₂' : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ m₂ i.castSucc
  obtain ⟨P₂, hP₂_coeff, hP₂_eval⟩ := coeff_evalLast_eq_poly_eval b m₂'
  have hP₂_ne : P₂ ≠ 0 := by
    intro h0
    have hc := hP₂_coeff (m₂ (Fin.last n))
    rw [h0, Polynomial.coeff_zero] at hc
    have heq : (Finsupp.equivFunOnFinite.symm (Fin.snoc m₂' (m₂ (Fin.last n)))) = m₂ := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [m₂']
    rw [heq] at hc
    exact MvPolynomial.mem_support_iff.mp hm₂_supp hc.symm
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_of_isAlgClosed (mul_ne_zero hP₁_ne hP₂_ne)
  rw [Polynomial.eval_mul] at hc
  have hc₁ : P₁.eval c ≠ 0 := left_ne_zero_of_mul hc
  have hc₂ : P₂.eval c ≠ 0 := right_ne_zero_of_mul hc
  let f_c : MvPolynomial (Fin n) K := evalLast c f
  let b_c : MvPolynomial (Fin n) K := evalLast c b
  have hfc_deg : 1 ≤ f_c.totalDegree := by
    have hmem : m₁' ∈ f_c.support := by
      rw [MvPolynomial.mem_support_iff, hP₁_eval c]; exact hc₁
    have hle : m₁'.sum (fun _ e ↦ e) ≤ f_c.totalDegree :=
      Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
    have hm₁'_pos : 1 ≤ m₁'.sum (fun _ e ↦ e) := by
      have hmem0 : i₀ ∈ m₁'.support := by
        rw [Finsupp.mem_support_iff, hm₁'_apply, hi₀]
        exact hm₁_pos
      have h1 := Finset.single_le_sum (f := fun j ↦ m₁' j) (fun _ _ ↦ Nat.zero_le _) hmem0
      have hpos0 : 0 < m₁' i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem0)
      exact le_trans hpos0 h1
    exact hm₁'_pos.trans hle
  have hbc_ne : b_c ≠ 0 := by
    intro h0
    have := congr_arg (fun q : MvPolynomial (Fin n) K ↦ q.coeff m₂') h0
    rw [hP₂_eval c, AddMonoidAlgebra.coeff_zero] at this
    exact hc₂ this
  let R' := MvPolynomial (Fin n) K
  let L' := FractionRing R'
  let ι' : R' →+* L' := algebraMap R' L'
  have hbc_L' : ι' b_c ≠ 0 :=
    fun h ↦ hbc_ne (IsFractionRing.injective R' L' (h.trans (map_zero ι').symm))
  -- Construct specialization `ψ : A_b →ₐ[K] L'` on `A_b = {p / b^k}`.
  let Ab : Subalgebra K L :=
    { carrier := {x : L | ∃ (p : R) (k : ℕ), x = ι p / (ι b) ^ k}
      mul_mem' := by
        rintro _ _ ⟨p₁, k₁, rfl⟩ ⟨p₂, k₂, rfl⟩
        refine ⟨p₁ * p₂, k₁ + k₂, ?_⟩
        rw [map_mul, pow_add, div_mul_div_comm]
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, k₁, rfl⟩ ⟨p₂, k₂, rfl⟩
        refine ⟨p₁ * b ^ k₂ + p₂ * b ^ k₁, k₁ + k₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
        field_simp [hbL]
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun r ↦ ⟨MvPolynomial.C r, 0, by rw [pow_zero, div_one]; rfl⟩ }
  have hwd : ∀ (p₁ p₂ : R) (k₁ k₂ : ℕ),
      ι p₁ / (ι b) ^ k₁ = ι p₂ / (ι b) ^ k₂ →
      ι' (evalLast c p₁) / (ι' b_c) ^ k₁ = ι' (evalLast c p₂) / (ι' b_c) ^ k₂ := by
    intro p₁ p₂ k₁ k₂ h
    have hcross : p₁ * b ^ k₂ = p₂ * b ^ k₁ := by
      apply IsFractionRing.injective R L
      simp only [map_mul, map_pow]
      exact (div_eq_div_iff (pow_ne_zero k₁ hbL) (pow_ne_zero k₂ hbL)).mp h
    have hcross' : evalLast c p₁ * b_c ^ k₂ = evalLast c p₂ * b_c ^ k₁ := by
      have := congr_arg (evalLast c) hcross
      simpa only [map_mul, map_pow, b_c] using this
    rw [div_eq_div_iff (pow_ne_zero k₁ hbc_L') (pow_ne_zero k₂ hbc_L')]
    have := congr_arg ι' hcross'
    simpa only [map_mul, map_pow] using this
  obtain ⟨ψ, hψ_spec⟩ : ∃ ψ : Ab →ₐ[K] L',
      ∀ (x : Ab) (p : R) (k : ℕ), x.1 = ι p / (ι b) ^ k →
        ψ x = ι' (evalLast c p) / (ι' b_c) ^ k := by
    let ψ_fun : Ab → L' := fun x ↦
      ι' (evalLast c x.2.choose) / (ι' b_c) ^ x.2.choose_spec.choose
    have hψ_fun : ∀ (x : Ab) (p : R) (k : ℕ), x.1 = ι p / (ι b) ^ k →
        ψ_fun x = ι' (evalLast c p) / (ι' b_c) ^ k := fun x p k hx ↦
      hwd _ p _ k (x.2.choose_spec.choose_spec.symm.trans hx)
    refine ⟨{ toFun := ψ_fun
              map_one' := by
                rw [hψ_fun 1 1 0 (by rw [OneMemClass.coe_one, map_one, pow_zero, div_one])]
                simp
              map_mul' := fun x y ↦ by
                obtain ⟨p₁, k₁, hx⟩ := x.2
                obtain ⟨p₂, k₂, hy⟩ := y.2
                rw [hψ_fun x p₁ k₁ hx, hψ_fun y p₂ k₂ hy,
                  hψ_fun (x * y) (p₁ * p₂) (k₁ + k₂) (by
                    change x.1 * y.1 = _
                    rw [hx, hy, map_mul, pow_add, div_mul_div_comm])]
                rw [map_mul, map_mul, pow_add, div_mul_div_comm]
              map_zero' := by
                rw [hψ_fun 0 0 0 (by rw [ZeroMemClass.coe_zero, map_zero, pow_zero, div_one])]
                simp
              map_add' := fun x y ↦ by
                obtain ⟨p₁, k₁, hx⟩ := x.2
                obtain ⟨p₂, k₂, hy⟩ := y.2
                rw [hψ_fun x p₁ k₁ hx, hψ_fun y p₂ k₂ hy,
                  hψ_fun (x + y) (p₁ * b ^ k₂ + p₂ * b ^ k₁) (k₁ + k₂) (by
                    change x.1 + y.1 = _
                    rw [hx, hy, map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
                    field_simp [hbL])]
                have hb_c_eq : evalLast c b = b_c := rfl
                rw [map_add, map_mul, map_mul, map_pow, map_pow, hb_c_eq, map_add, map_mul,
                  map_mul, map_pow, map_pow, pow_add]
                field_simp [hbc_L']
              commutes' := fun r ↦ by
                have h1 : (algebraMap K Ab r).1 = ι (MvPolynomial.C r) / (ι b) ^ 0 := by
                  rw [pow_zero, div_one]; rfl
                rw [hψ_fun (algebraMap K Ab r) (MvPolynomial.C r) 0 h1, pow_zero, div_one]
                have hevC : evalLast (n := n) c (MvPolynomial.C r) = MvPolynomial.C r :=
                  MvPolynomial.aeval_C _ r
                rw [hevC]; rfl }, hψ_fun⟩
  refine ⟨c, Ab, ψ, hfc_deg, fun p ↦ ⟨p, 0, by rw [pow_zero, div_one]⟩,
    ⟨a, 1, by rw [pow_one]; exact hu_div.symm⟩, fun x p hx ↦ ?_⟩
  rw [hψ_spec x p 0 (by simpa using hx), pow_zero, div_one]

/-- Specialization embedding for `exists_generator_adjoin_pair_step`: produces `c : K` with
`1 ≤ (evalLast c f).totalDegree` and a `K`-algebra embedding
`Ψ : K(f, u) →ₐ[K] Frac(K[x₀,...,x_{n-1}])` sending `ι f` to `ι' (evalLast c f)`. -/
private lemma exists_specialization_algHom {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : 1 ≤ f.totalDegree)
    (u : FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hu : IsAlgebraic (IntermediateField.adjoin K
      {algebraMap (MvPolynomial (Fin (n + 1)) K)
        (FractionRing (MvPolynomial (Fin (n + 1)) K)) f}) u)
    (hm₁ : ∃ m₁ ∈ f.support, ∃ i₁ : Fin (n + 1), i₁ ≠ Fin.last n ∧ m₁ i₁ ≠ 0) :
    ∃ (c : K) (Ψ : IntermediateField.adjoin K
        (insert (algebraMap (MvPolynomial (Fin (n + 1)) K)
          (FractionRing (MvPolynomial (Fin (n + 1)) K)) f) {u}) →ₐ[K]
        FractionRing (MvPolynomial (Fin n) K)),
      1 ≤ (evalLast c f).totalDegree ∧
      Ψ ⟨algebraMap (MvPolynomial (Fin (n + 1)) K)
          (FractionRing (MvPolynomial (Fin (n + 1)) K)) f,
          IntermediateField.mem_adjoin_pair_left K _ _⟩ =
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (evalLast c f) := by
  classical
  let R := MvPolynomial (Fin (n + 1)) K
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  let R' := MvPolynomial (Fin n) K
  let L' := FractionRing R'
  let ι' : R' →+* L' := algebraMap R' L'
  obtain ⟨c, Ab, ψ, hfc_deg, hR_Ab, hu_Ab, hψ_spec⟩ := exists_ab_specialization f u hm₁
  let f_c : MvPolynomial (Fin n) K := evalLast c f
  -- `S := Algebra.adjoin K {ι f, u} ≤ Ab`, and `ψ` is injective on `S`.
  let E := IntermediateField.adjoin K ({ι f, u} : Set L)
  let S := Algebra.adjoin K ({ι f, u} : Set L)
  have hf_Ab : ι f ∈ Ab := hR_Ab f
  have hS_le_Ab : S ≤ Ab := Algebra.adjoin_le (by
    intro x hx; rcases hx with rfl | rfl; exacts [hf_Ab, hu_Ab])
  have hS_le_E : (S : Set L) ⊆ (E : Set L) := fun x hx ↦
    Algebra.adjoin_le (fun y hy ↦ IntermediateField.subset_adjoin K _ hy) hx
  have hE_alg : ∀ w ∈ E, IsAlgebraic (IntermediateField.adjoin K {ι f}) w := by
    intro w hw
    let Kf := IntermediateField.adjoin K {ι f}
    have hE_eq : E = (IntermediateField.adjoin Kf {u}).restrictScalars K := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rcases hx with hx | hx
        · rw [hx]
          exact IntermediateField.algebraMap_mem (IntermediateField.adjoin Kf {u})
            ⟨ι f, IntermediateField.mem_adjoin_simple_self K _⟩
        · rw [Set.mem_singleton_iff.mp hx]
          exact IntermediateField.mem_adjoin_simple_self Kf u
      · intro x hx
        change x ∈ IntermediateField.adjoin Kf {u} at hx
        have hKf_le : Kf ≤ E := IntermediateField.adjoin_le_iff.mpr
          (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_pair_left K _ _))
        have hu_E : u ∈ E := IntermediateField.mem_adjoin_pair_right K _ _
        rw [IntermediateField.mem_adjoin_simple_iff] at hx
        rcases hx with ⟨P, Q, rfl⟩
        have haev : ∀ r : Polynomial Kf, Polynomial.aeval u r ∈ E := fun r ↦ by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          exact sum_mem fun i _ ↦ mul_mem (hKf_le (r.coeff i).2) (pow_mem hu_E i)
        exact div_mem (haev P) (haev Q)
    have hw' : w ∈ IntermediateField.adjoin Kf {u} := by rw [hE_eq] at hw; exact hw
    have : Algebra.IsAlgebraic Kf (IntermediateField.adjoin Kf {u}) :=
      IntermediateField.isAlgebraic_adjoin (by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact hu.isIntegral)
    have hint : IsIntegral Kf (⟨w, hw'⟩ : IntermediateField.adjoin Kf {u}) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := Kf)
        (⟨w, hw'⟩ : IntermediateField.adjoin Kf {u})).isIntegral
    exact (hint.map (IntermediateField.adjoin Kf {u}).val).isAlgebraic
  have hψ_inj_S : ∀ x : S, ψ ⟨x.1, hS_le_Ab x.2⟩ = 0 → x = 0 := by
    intro x hx0
    by_contra hx_ne
    have hx1_ne : x.1 ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
    obtain ⟨P, hP_ne, hP_root⟩ := hE_alg x.1 (hS_le_E x.2)
    have hex_nz : ∃ Q : Polynomial (IntermediateField.adjoin K {ι f}),
        Q.coeff 0 ≠ 0 ∧ Polynomial.aeval x.1 Q = 0 := by
      suffices ∀ k : ℕ, ∀ Q : Polynomial (IntermediateField.adjoin K {ι f}),
          Q.natDegree = k → Q ≠ 0 → Polynomial.aeval x.1 Q = 0 →
          ∃ Q' : Polynomial (IntermediateField.adjoin K {ι f}),
            Q'.coeff 0 ≠ 0 ∧ Polynomial.aeval x.1 Q' = 0 from
        this P.natDegree P rfl hP_ne hP_root
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro Q hQk hQ_ne hQ_root
        by_cases hc0 : Q.coeff 0 ≠ 0
        · exact ⟨Q, hc0, hQ_root⟩
        · push Not at hc0
          have hdvd : Polynomial.X ∣ Q := Polynomial.X_dvd_iff.mpr hc0
          obtain ⟨Q₁, hQ₁⟩ := hdvd
          have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQ₁, h0, mul_zero])
          have hQ₁_root : Polynomial.aeval x.1 Q₁ = 0 := by
            rw [hQ₁, map_mul, Polynomial.aeval_X] at hQ_root
            exact (mul_eq_zero.mp hQ_root).resolve_left hx1_ne
          have hlt : Q₁.natDegree < k := by
            rw [← hQk, hQ₁, Polynomial.natDegree_X_mul hQ₁_ne]; omega
          exact ihk Q₁.natDegree hlt Q₁ rfl hQ₁_ne hQ₁_root
    obtain ⟨Q, hQ0, hQ_root⟩ := hex_nz
    have hfrac : ∀ i, ∃ A B : Polynomial K, B ≠ 0 ∧
        (Q.coeff i).1 = Polynomial.aeval (ι f) A / Polynomial.aeval (ι f) B := by
      intro i
      have hmem := (Q.coeff i).2
      rw [IntermediateField.mem_adjoin_simple_iff] at hmem
      rcases hmem with ⟨A, B, hAB⟩
      by_cases hB0 : B = 0
      · refine ⟨0, 1, one_ne_zero, ?_⟩
        rw [hB0, map_zero, div_zero] at hAB
        simp [hAB]
      · exact ⟨A, B, hB0, hAB⟩
    choose A B hB_ne hAB using hfrac
    let D : Polynomial K := ∏ i ∈ Finset.range (Q.natDegree + 1), B i
    let Cpoly : ℕ → Polynomial K := fun i ↦
      A i * ∏ j ∈ (Finset.range (Q.natDegree + 1)).erase i, B j
    have hC0_ne : Cpoly 0 ≠ 0 := by
      have hA0 : A 0 ≠ 0 := by
        intro h0
        apply hQ0
        apply Subtype.ext
        rw [hAB 0, h0, map_zero, zero_div]
        rfl
      exact mul_ne_zero hA0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hB_ne j)
    have hrel_Ab : ∑ i ∈ Finset.range (Q.natDegree + 1),
        (⟨ι (Polynomial.aeval f (Cpoly i)), hR_Ab (Polynomial.aeval f (Cpoly i))⟩ : Ab) *
          (⟨x.1, hS_le_Ab x.2⟩ : Ab) ^ i = 0 := by
      apply Subtype.ext
      rw [show (∑ i ∈ Finset.range (Q.natDegree + 1),
          (⟨ι (Polynomial.aeval f (Cpoly i)), hR_Ab (Polynomial.aeval f (Cpoly i))⟩ : Ab) *
            (⟨x.1, hS_le_Ab x.2⟩ : Ab) ^ i).1 =
          ∑ i ∈ Finset.range (Q.natDegree + 1),
            ((⟨ι (Polynomial.aeval f (Cpoly i)), hR_Ab (Polynomial.aeval f (Cpoly i))⟩ : Ab) *
              (⟨x.1, hS_le_Ab x.2⟩ : Ab) ^ i).1 from map_sum Ab.val _ _,
        ZeroMemClass.coe_zero]
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
      have hterm : ∀ i ∈ Finset.range (Q.natDegree + 1),
          ι (Polynomial.aeval f (Cpoly i)) =
            Polynomial.aeval (ι f) D * (Q.coeff i).1 := by
        intro i hi
        have hBi_ne : Polynomial.aeval (ι f) (B i) ≠ 0 := by
          have hmap := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) f (B i)
          rw [show (IsScalarTower.toAlgHom K R L) f = ι f from rfl] at hmap
          rw [hmap]
          exact fun hz ↦ aeval_ne_zero_of_one_le_totalDegree hf (hB_ne i)
            (IsFractionRing.injective R L (hz.trans (map_zero ι).symm))
        have hD_split : D = B i * ∏ j ∈ (Finset.range (Q.natDegree + 1)).erase i, B j :=
          (Finset.mul_prod_erase _ _ hi).symm
        have hmapC := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) f (Cpoly i)
        rw [show (IsScalarTower.toAlgHom K R L) f = ι f from rfl] at hmapC
        rw [show ι (Polynomial.aeval f (Cpoly i)) = Polynomial.aeval (ι f) (Cpoly i) from
            hmapC.symm, hAB i, hD_split, map_mul, map_mul]
        field_simp [hBi_ne]
      calc ∑ i ∈ Finset.range (Q.natDegree + 1),
              ι (Polynomial.aeval f (Cpoly i)) * x.1 ^ i
          = ∑ i ∈ Finset.range (Q.natDegree + 1),
              Polynomial.aeval (ι f) D * ((Q.coeff i).1 * x.1 ^ i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [hterm i hi, mul_assoc]
        _ = Polynomial.aeval (ι f) D *
              ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).1 * x.1 ^ i := by
            rw [← Finset.mul_sum]
        _ = Polynomial.aeval (ι f) D * Polynomial.aeval x.1 Q := by
            congr 1; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]; rfl
        _ = 0 := by rw [hQ_root, mul_zero]
    have hψ0 := congr_arg ψ hrel_Ab
    rw [map_zero, map_sum, Finset.sum_range_succ'] at hψ0
    have hrest0 : ∑ i ∈ Finset.range Q.natDegree,
        ψ ((⟨ι (Polynomial.aeval f (Cpoly (i + 1))),
          hR_Ab (Polynomial.aeval f (Cpoly (i + 1)))⟩ : Ab) *
          (⟨x.1, hS_le_Ab x.2⟩ : Ab) ^ (i + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_mul, map_pow, hx0, zero_pow (Nat.succ_ne_zero i), mul_zero]
    rw [hrest0, zero_add, map_mul,
      show (⟨x.1, hS_le_Ab x.2⟩ : Ab) ^ 0 = 1 from pow_zero _, map_one, mul_one] at hψ0
    rw [hψ_spec _ (Polynomial.aeval f (Cpoly 0)) rfl] at hψ0
    have hfc_eval : evalLast c (Polynomial.aeval f (Cpoly 0)) =
        Polynomial.aeval f_c (Cpoly 0) :=
      (Polynomial.aeval_algHom_apply (evalLast c) f (Cpoly 0)).symm
    rw [hfc_eval] at hψ0
    exact aeval_ne_zero_of_one_le_totalDegree hfc_deg hC0_ne
      (IsFractionRing.injective R' L' (hψ0.trans (map_zero ι').symm))
  -- Extend `ψ|_S` to a `K`-algebra embedding `Ψ : E →ₐ[K] L'`.
  have hE_div : ∀ x : E, ∃ r s : S, s ≠ 0 ∧ x.1 = r.1 / s.1 := by
    intro x
    obtain ⟨r, hr, s, hs, hdiv⟩ := IntermediateField.mem_adjoin_iff_div.mp x.2
    by_cases hs0 : s = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hs0, div_zero] at hdiv
      simp [hdiv]
    · exact ⟨⟨r, hr⟩, ⟨s, hs⟩, fun h ↦ hs0 (congr_arg Subtype.val h), hdiv⟩
  have hψ_ne : ∀ s : S, s ≠ 0 → ψ ⟨s.1, hS_le_Ab s.2⟩ ≠ 0 :=
    fun s hs h0 ↦ hs (hψ_inj_S s h0)
  have hΨ_wd : ∀ (r₁ s₁ r₂ s₂ : S), s₁ ≠ 0 → s₂ ≠ 0 →
      r₁.1 / s₁.1 = r₂.1 / s₂.1 →
      ψ ⟨r₁.1, hS_le_Ab r₁.2⟩ / ψ ⟨s₁.1, hS_le_Ab s₁.2⟩ =
        ψ ⟨r₂.1, hS_le_Ab r₂.2⟩ / ψ ⟨s₂.1, hS_le_Ab s₂.2⟩ := by
    intro r₁ s₁ r₂ s₂ hs₁ hs₂ h
    have hs1' : s₁.1 ≠ 0 := fun h0 ↦ hs₁ (Subtype.ext h0)
    have hs2' : s₂.1 ≠ 0 := fun h0 ↦ hs₂ (Subtype.ext h0)
    have hcross : (⟨r₁.1, hS_le_Ab r₁.2⟩ : Ab) * ⟨s₂.1, hS_le_Ab s₂.2⟩ =
        ⟨r₂.1, hS_le_Ab r₂.2⟩ * ⟨s₁.1, hS_le_Ab s₁.2⟩ :=
      Subtype.ext ((div_eq_div_iff hs1' hs2').mp h)
    rw [div_eq_div_iff (hψ_ne s₁ hs₁) (hψ_ne s₂ hs₂)]
    have := congr_arg ψ hcross
    simpa only [map_mul] using this
  obtain ⟨Ψ, hΨ_spec⟩ : ∃ Ψ : E →ₐ[K] L',
      ∀ (x : E) (r s : S), s ≠ 0 → x.1 = r.1 / s.1 →
        Ψ x = ψ ⟨r.1, hS_le_Ab r.2⟩ / ψ ⟨s.1, hS_le_Ab s.2⟩ := by
    let Ψ_fun : E → L' := fun x ↦
      ψ ⟨(hE_div x).choose.1, hS_le_Ab (hE_div x).choose.2⟩ /
        ψ ⟨(hE_div x).choose_spec.choose.1, hS_le_Ab (hE_div x).choose_spec.choose.2⟩
    have hΨ_fun : ∀ (x : E) (r s : S), s ≠ 0 → x.1 = r.1 / s.1 →
        Ψ_fun x = ψ ⟨r.1, hS_le_Ab r.2⟩ / ψ ⟨s.1, hS_le_Ab s.2⟩ := fun x r s hs hx ↦
      hΨ_wd _ _ r s (hE_div x).choose_spec.choose_spec.1 hs
        ((hE_div x).choose_spec.choose_spec.2.symm.trans hx)
    refine ⟨{ toFun := Ψ_fun
              map_one' := by
                rw [hΨ_fun 1 1 1 one_ne_zero (by rw [OneMemClass.coe_one, OneMemClass.coe_one,
                  div_one])]
                change ψ 1 / ψ 1 = 1
                rw [map_one, div_one]
              map_mul' := fun x y ↦ by
                obtain ⟨r₁, s₁, hs₁, hx⟩ := hE_div x
                obtain ⟨r₂, s₂, hs₂, hy⟩ := hE_div y
                rw [hΨ_fun x r₁ s₁ hs₁ hx, hΨ_fun y r₂ s₂ hs₂ hy,
                  hΨ_fun (x * y) (r₁ * r₂) (s₁ * s₂) (mul_ne_zero hs₁ hs₂) (by
                    change x.1 * y.1 = _; rw [hx, hy, Subalgebra.coe_mul, Subalgebra.coe_mul,
                      div_mul_div_comm])]
                change ψ (⟨r₁.1, hS_le_Ab r₁.2⟩ * ⟨r₂.1, hS_le_Ab r₂.2⟩) /
                    ψ (⟨s₁.1, hS_le_Ab s₁.2⟩ * ⟨s₂.1, hS_le_Ab s₂.2⟩) = _
                rw [map_mul, map_mul, div_mul_div_comm]
              map_zero' := by
                rw [hΨ_fun 0 0 1 one_ne_zero
                  (by rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, OneMemClass.coe_one,
                    zero_div])]
                change ψ 0 / ψ 1 = 0
                rw [map_zero, map_one, zero_div]
              map_add' := fun x y ↦ by
                obtain ⟨r₁, s₁, hs₁, hx⟩ := hE_div x
                obtain ⟨r₂, s₂, hs₂, hy⟩ := hE_div y
                have hs1' : s₁.1 ≠ 0 := fun h0 ↦ hs₁ (Subtype.ext h0)
                have hs2' : s₂.1 ≠ 0 := fun h0 ↦ hs₂ (Subtype.ext h0)
                rw [hΨ_fun x r₁ s₁ hs₁ hx, hΨ_fun y r₂ s₂ hs₂ hy,
                  hΨ_fun (x + y) (r₁ * s₂ + r₂ * s₁) (s₁ * s₂) (mul_ne_zero hs₁ hs₂) (by
                    change x.1 + y.1 = _
                    rw [hx, hy, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul,
                      Subalgebra.coe_mul]
                    field_simp [hs1', hs2'])]
                have hnum : (⟨(r₁ * s₂ + r₂ * s₁).1, hS_le_Ab (r₁ * s₂ + r₂ * s₁).2⟩ : Ab) =
                    ⟨r₁.1, hS_le_Ab r₁.2⟩ * ⟨s₂.1, hS_le_Ab s₂.2⟩ +
                      ⟨r₂.1, hS_le_Ab r₂.2⟩ * ⟨s₁.1, hS_le_Ab s₁.2⟩ := rfl
                have hden : (⟨(s₁ * s₂).1, hS_le_Ab (s₁ * s₂).2⟩ : Ab) =
                    ⟨s₁.1, hS_le_Ab s₁.2⟩ * ⟨s₂.1, hS_le_Ab s₂.2⟩ := rfl
                have hψ_add : ∀ a b : Ab, ψ (a + b) = ψ a + ψ b := fun a b ↦ ψ.map_add' a b
                have hψ_mul : ∀ a b : Ab, ψ (a * b) = ψ a * ψ b := fun a b ↦ ψ.map_mul' a b
                rw [hnum, hden, hψ_add, hψ_mul, hψ_mul, hψ_mul]
                field_simp [hψ_ne s₁ hs₁, hψ_ne s₂ hs₂]
              commutes' := fun r ↦ by
                rw [hΨ_fun (algebraMap K E r) (algebraMap K S r) 1 one_ne_zero (by
                  rw [OneMemClass.coe_one, div_one]; rfl)]
                have h1 : (⟨(algebraMap K S r).1, hS_le_Ab (algebraMap K S r).2⟩ : Ab) =
                    algebraMap K Ab r := rfl
                have h2 : (⟨(1 : S).1, hS_le_Ab (1 : S).2⟩ : Ab) = 1 := rfl
                rw [h1, h2, ψ.commutes, map_one, div_one] }, hΨ_fun⟩
  let fE : E := ⟨ι f, IntermediateField.mem_adjoin_pair_left K (ι f) u⟩
  have hΨ_f : Ψ fE = ι' f_c := by
    rw [hΨ_spec fE ⟨ι f, Algebra.subset_adjoin (by simp)⟩ 1 one_ne_zero (by
      change ι f = ι f / 1; rw [div_one])]
    have h2 : (⟨(1 : S).1, hS_le_Ab (1 : S).2⟩ : Ab) = 1 := rfl
    rw [h2, map_one, div_one, hψ_spec _ f rfl]
  exact ⟨c, Ψ, hfc_deg, hΨ_f⟩

/-- Specialization step for `exists_generator_adjoin_pair` when `f` depends on a variable other
than `Fin.last n`. -/
private lemma exists_generator_adjoin_pair_step {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (ih : ∀ (f_c : MvPolynomial (Fin n) K), 1 ≤ f_c.totalDegree →
      ∀ u' : FractionRing (MvPolynomial (Fin n) K),
        IsAlgebraic (IntermediateField.adjoin K
          {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f_c}) u' →
        ∃ v' : FractionRing (MvPolynomial (Fin n) K),
          IntermediateField.adjoin K
            {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f_c, u'} =
            IntermediateField.adjoin K {v'})
    (f : MvPolynomial (Fin (n + 1)) K) (hf : 1 ≤ f.totalDegree)
    (u : FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hu : IsAlgebraic (IntermediateField.adjoin K
      {algebraMap (MvPolynomial (Fin (n + 1)) K)
        (FractionRing (MvPolynomial (Fin (n + 1)) K)) f}) u)
    (hm₁ : ∃ m₁ ∈ f.support, ∃ i₁ : Fin (n + 1), i₁ ≠ Fin.last n ∧ m₁ i₁ ≠ 0) :
    ∃ v : FractionRing (MvPolynomial (Fin (n + 1)) K),
      IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin (n + 1)) K)
          (FractionRing (MvPolynomial (Fin (n + 1)) K)) f, u} =
        IntermediateField.adjoin K {v} := by
  classical
  let R := MvPolynomial (Fin (n + 1)) K
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  let R' := MvPolynomial (Fin n) K
  let L' := FractionRing R'
  let ι' : R' →+* L' := algebraMap R' L'
  let E := IntermediateField.adjoin K ({ι f, u} : Set L)
  let S := Algebra.adjoin K ({ι f, u} : Set L)
  obtain ⟨c, Ψ, hfc_deg, hΨ_f⟩ := exists_specialization_algHom f hf u hu hm₁
  let f_c : MvPolynomial (Fin n) K := evalLast c f
  have hΨ_inj : Function.Injective Ψ := RingHom.injective Ψ.toRingHom
  let fE : E := ⟨ι f, IntermediateField.mem_adjoin_pair_left K (ι f) u⟩
  let uE : E := ⟨u, IntermediateField.mem_adjoin_pair_right K (ι f) u⟩
  have hS_le_E : (S : Set L) ⊆ (E : Set L) := fun x hx ↦
    Algebra.adjoin_le (fun y hy ↦ IntermediateField.subset_adjoin K _ hy) hx
  have hE_div : ∀ x : E, ∃ r s : S, s ≠ 0 ∧ x.1 = r.1 / s.1 := by
    intro x
    obtain ⟨r, hr, s, hs, hdiv⟩ := IntermediateField.mem_adjoin_iff_div.mp x.2
    by_cases hs0 : s = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hs0, div_zero] at hdiv
      simp [hdiv]
    · exact ⟨⟨r, hr⟩, ⟨s, hs⟩, fun h ↦ hs0 (congr_arg Subtype.val h), hdiv⟩
  have hΨu_alg : IsAlgebraic (IntermediateField.adjoin K {ι' f_c}) (Ψ uE) := by
    rcases hu with ⟨P, hP_ne, hP_root⟩
    have hKf_le : IntermediateField.adjoin K {ι f} ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr fE.2)
    have hmap_Kf : ∀ (z : L) (hz : z ∈ IntermediateField.adjoin K {ι f}),
        Ψ ⟨z, hKf_le hz⟩ ∈ IntermediateField.adjoin K {ι' f_c} := by
      intro z hz
      rw [IntermediateField.mem_adjoin_simple_iff] at hz
      rcases hz with ⟨A, B, rfl⟩
      have h1 : (⟨Polynomial.aeval (ι f) A / Polynomial.aeval (ι f) B,
          hKf_le (by rw [IntermediateField.mem_adjoin_simple_iff]; exact ⟨A, B, rfl⟩)⟩ : E) =
          Polynomial.aeval fE A / Polynomial.aeval fE B := by
        apply Subtype.ext
        change _ = E.val (Polynomial.aeval fE A / Polynomial.aeval fE B)
        rw [map_div₀,
          ← Polynomial.aeval_algHom_apply E.val fE A,
          ← Polynomial.aeval_algHom_apply E.val fE B]
        rfl
      rw [h1, map_div₀, ← Polynomial.aeval_algHom_apply Ψ fE A,
        ← Polynomial.aeval_algHom_apply Ψ fE B, hΨ_f, IntermediateField.mem_adjoin_simple_iff]
      exact ⟨A, B, rfl⟩
    let φK : IntermediateField.adjoin K {ι f} →+* IntermediateField.adjoin K {ι' f_c} :=
      { toFun := fun z ↦ ⟨Ψ ⟨z.1, hKf_le z.2⟩, hmap_Kf z.1 z.2⟩
        map_one' := Subtype.ext (map_one Ψ)
        map_mul' := fun x y ↦ Subtype.ext (map_mul Ψ ⟨x.1, hKf_le x.2⟩ ⟨y.1, hKf_le y.2⟩)
        map_zero' := Subtype.ext (map_zero Ψ)
        map_add' := fun x y ↦ Subtype.ext (map_add Ψ ⟨x.1, hKf_le x.2⟩ ⟨y.1, hKf_le y.2⟩) }
    have hφK_inj : Function.Injective φK := by
      intro x y h
      have h1 : (⟨x.1, hKf_le x.2⟩ : E) = ⟨y.1, hKf_le y.2⟩ :=
        hΨ_inj (congr_arg Subtype.val h)
      exact Subtype.ext (congr_arg (Subtype.val : E → L) h1)
    refine ⟨P.map φK, fun h0 ↦ hP_ne (Polynomial.map_injective φK hφK_inj
      (h0.trans (Polynomial.map_zero φK).symm)), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    let valE : E := ∑ i ∈ Finset.range (P.natDegree + 1),
      (⟨(P.coeff i).1, hKf_le (P.coeff i).2⟩ : E) * uE ^ i
    have hvalE : valE.1 = Polynomial.aeval u P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      simp [valE, uE]
    have hvalE0 : valE = 0 := Subtype.ext (hvalE.trans hP_root)
    have hsum : ∑ i ∈ Finset.range (P.natDegree + 1),
        ((algebraMap (IntermediateField.adjoin K {ι' f_c}) L').comp φK) (P.coeff i) *
          Ψ uE ^ i = Ψ valE := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow]; rfl
    rw [hsum, hvalE0, map_zero]
  obtain ⟨v', hv'⟩ := ih f_c hfc_deg (Ψ uE) hΨu_alg
  have hΨ_range : Ψ.fieldRange = IntermediateField.adjoin K {ι' f_c, Ψ uE} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨r, s, hs, hx⟩ := hE_div x
      have hS_in : ∀ t : S, Ψ ⟨t.1, hS_le_E t.2⟩ ∈ IntermediateField.adjoin K {ι' f_c,
        Ψ uE} := by
        intro t
        refine Algebra.adjoin_induction
          (p := fun z hz ↦ Ψ ⟨z, hS_le_E hz⟩ ∈ IntermediateField.adjoin K {ι' f_c, Ψ uE})
          (fun y hy ↦ ?_) (fun c ↦ ?_) (fun a b ha hb ha' hb' ↦ ?_)
          (fun a b ha hb ha' hb' ↦ ?_) t.2
        · rcases hy with rfl | rfl
          · rw [show (⟨ι f, _⟩ : E) = fE from rfl, hΨ_f]
            exact IntermediateField.mem_adjoin_pair_left K _ _
          · exact IntermediateField.mem_adjoin_pair_right K _ _
        · rw [show (⟨algebraMap K L c, _⟩ : E) = algebraMap K E c from rfl, Ψ.commutes]
          exact IntermediateField.algebraMap_mem _ c
        · rw [show (⟨a + b, _⟩ : E) = ⟨a, hS_le_E ha⟩ + ⟨b, hS_le_E hb⟩ from rfl, map_add]
          exact add_mem ha' hb'
        · rw [show (⟨a * b, _⟩ : E) = ⟨a, hS_le_E ha⟩ * ⟨b, hS_le_E hb⟩ from rfl, map_mul]
          exact mul_mem ha' hb'
      have hxE : x = ⟨r.1, hS_le_E r.2⟩ / ⟨s.1, hS_le_E s.2⟩ := Subtype.ext hx
      rw [hxE, map_div₀]
      exact div_mem (hS_in r) (hS_in s)
    · rw [IntermediateField.adjoin_le_iff]
      rintro y (rfl | rfl)
      · exact ⟨fE, hΨ_f⟩
      · exact ⟨uE, rfl⟩
  have hv'_in : v' ∈ Ψ.fieldRange := by
    rw [hΨ_range, hv']
    exact IntermediateField.mem_adjoin_simple_self K v'
  obtain ⟨vE, hvE⟩ := hv'_in
  refine ⟨vE.1, ?_⟩
  apply le_antisymm
  · intro x hx
    have hΨx : Ψ ⟨x, hx⟩ ∈ IntermediateField.adjoin K {v'} := by
      rw [← hv', ← hΨ_range]
      exact ⟨⟨x, hx⟩, rfl⟩
    rw [IntermediateField.mem_adjoin_simple_iff] at hΨx
    rcases hΨx with ⟨A, B, hAB⟩
    rw [IntermediateField.mem_adjoin_simple_iff]
    refine ⟨A, B, ?_⟩
    have hEq : (⟨x, hx⟩ : E) = Polynomial.aeval vE A / Polynomial.aeval vE B := by
      apply hΨ_inj
      have hvE' : Ψ vE = v' := hvE
      rw [map_div₀, ← Polynomial.aeval_algHom_apply Ψ vE A,
        ← Polynomial.aeval_algHom_apply Ψ vE B, hvE', hAB]
    have hval := congr_arg Subtype.val hEq
    change x = E.val (Polynomial.aeval vE A / Polynomial.aeval vE B) at hval
    rw [map_div₀, ← Polynomial.aeval_algHom_apply E.val vE A,
      ← Polynomial.aeval_algHom_apply E.val vE B] at hval
    exact hval
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact vE.2

/-- Multivariate Lüroth theorem for a simple algebraic extension `K(f, u)` of `K(f)` inside
`Frac(K[x₀, ..., x_{n-1}])` over an algebraically closed field `K`. -/
private theorem exists_generator_adjoin_pair {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (f : MvPolynomial (Fin n) K), 1 ≤ f.totalDegree →
      ∀ u : FractionRing (MvPolynomial (Fin n) K),
        IsAlgebraic (IntermediateField.adjoin K
          {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f}) u →
        ∃ v : FractionRing (MvPolynomial (Fin n) K),
          IntermediateField.adjoin K
            {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f, u} =
            IntermediateField.adjoin K {v}
  | 0, f, hf, _, _ => by
    have h0 : f.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m _ ↦ by
        have hm : m = 0 := Subsingleton.elim _ _; simp [hm])
    omega
  | n + 1, f, hf, u, hu => by
    classical
    let R := MvPolynomial (Fin (n + 1)) K
    let L := FractionRing R
    let ι : R →+* L := algebraMap R L
    -- Check whether `f` depends on at most one variable (which includes `n = 0`).
    by_cases hone : ∃ k : Fin (n + 1), ∀ m ∈ f.support, ∀ i : Fin (n + 1), i ≠ k → m i = 0
    · rcases hone with ⟨k, hk⟩
      let Lk := IntermediateField.adjoin K {ι (MvPolynomial.X k)}
      have hf_mem : ι f ∈ Lk := by
        have hsum : f = ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) * MvPolynomial.X k ^ m k := by
          conv_lhs => rw [f.as_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [MvPolynomial.monomial_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
            Finset.prod_eq_single k]
          · intro i _ hik; rw [hk m hm i hik, pow_zero]
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [hsum, map_sum]
        refine sum_mem fun m _ ↦ ?_
        rw [map_mul, map_pow]
        refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self K _) _)
        have hC : ι (MvPolynomial.C (f.coeff m)) = algebraMap K L (f.coeff m) := rfl
        rw [hC]
        exact IntermediateField.algebraMap_mem Lk _
      have hKf_le : IntermediateField.adjoin K {ι f} ≤ Lk :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hf_mem)
      have hu_alg_Lk : IsAlgebraic Lk u := by
        rcases hu with ⟨P, hP_ne, hP_root⟩
        let incl : IntermediateField.adjoin K {ι f} →+* Lk :=
          (IntermediateField.inclusion hKf_le).toRingHom
        have hincl_inj : Function.Injective incl :=
          fun x y h ↦ Subtype.ext (congr_arg (Subtype.val : Lk → L) h)
        refine ⟨P.map incl, fun h0 ↦ hP_ne (Polynomial.map_injective incl hincl_inj
          (h0.trans (Polynomial.map_zero incl).symm)), ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap Lk L).comp incl =
          algebraMap (IntermediateField.adjoin K {ι f}) L :=
          by ext x; rfl
        rw [hcomp, ← Polynomial.aeval_def, hP_root]
      have hu_mem : u ∈ Lk := mem_adjoin_single_X_of_isAlgebraic (n + 1) k u hu_alg_Lk
      -- Identify `Lk` with `RatFunc K` via `RatFunc.liftAlgHom` and apply 1-variable Lüroth!
      have hXk_deg : 1 ≤ (MvPolynomial.X k : R).totalDegree := by
        rw [MvPolynomial.totalDegree_X]
      let φ_poly : Polynomial K →ₐ[K] L :=
        (IsScalarTower.toAlgHom K R L).comp (Polynomial.aeval (MvPolynomial.X k))
      have hφ_inj : Function.Injective φ_poly :=
        (IsFractionRing.injective R L).comp (aeval_injective_of_one_le_totalDegree hXk_deg)
      let φ : RatFunc K →ₐ[K] L := RatFunc.liftAlgHom φ_poly
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hφ_inj)
      have hφ_X : φ RatFunc.X = ι (MvPolynomial.X k) := by
        have h1 : (RatFunc.X : RatFunc K) =
            algebraMap (Polynomial K) (RatFunc K) Polynomial.X /
              algebraMap (Polynomial K) (RatFunc K) 1 := by
          rw [map_one, div_one]; rfl
        rw [h1, RatFunc.liftAlgHom_apply_div]
        simp [φ_poly, ι]
      have hφ_range : φ.fieldRange = Lk := by
        apply le_antisymm
        · rintro _ ⟨r, rfl⟩
          change φ r ∈ Lk
          rw [← RatFunc.num_div_denom r, RatFunc.liftAlgHom_apply_div,
            IntermediateField.mem_adjoin_simple_iff]
          refine ⟨r.num, r.denom, ?_⟩
          have h1 : ∀ p : Polynomial K, φ_poly p = Polynomial.aeval (ι (MvPolynomial.X k)) p :=
            fun p ↦ (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) _ p).symm
          rw [h1, h1]
        · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          exact ⟨RatFunc.X, hφ_X⟩
      let E : IntermediateField K L := IntermediateField.adjoin K {ι f, u}
      have hE_le : E ≤ Lk := IntermediateField.adjoin_le_iff.mpr (by
        intro x hx; rcases hx with rfl | rfl; exacts [hf_mem, hu_mem])
      let E' : IntermediateField K (RatFunc K) := E.comap φ
      let g := RatFunc.Luroth.generator E'
      have hE'_eq : E' = IntermediateField.adjoin K {g} :=
        RatFunc.Luroth.eq_adjoin_generator (E := E')
      refine ⟨φ g, ?_⟩
      apply le_antisymm
      · intro x hx
        have hx_rng : x ∈ φ.fieldRange := by rw [hφ_range]; exact hE_le hx
        rcases hx_rng with ⟨r, hr⟩
        change φ r = x at hr
        have hrE' : r ∈ E' := by change φ r ∈ E; rw [hr]; exact hx
        rw [hE'_eq, IntermediateField.mem_adjoin_simple_iff] at hrE'
        rcases hrE' with ⟨P, Q, rfl⟩
        rw [← hr, map_div₀, ← Polynomial.aeval_algHom_apply φ,
          ← Polynomial.aeval_algHom_apply φ, IntermediateField.mem_adjoin_simple_iff]
        exact ⟨P, Q, rfl⟩
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        have hg_mem : g ∈ E' := RatFunc.Luroth.generator_mem (E := E')
        exact hg_mem
    · push Not at hone
      exact exists_generator_adjoin_pair_step (exists_generator_adjoin_pair n) f hf u hu
        (hone (Fin.last n))

private lemma isRelPrime_of_isUnit_left {R : Type*} [CommMonoid R] {a b : R} (ha : IsUnit a) :
    IsRelPrime a b := fun _ hr _ ↦ isUnit_of_dvd_unit hr ha

private lemma isRelPrime_of_isUnit_right {R : Type*} [CommMonoid R] {a b : R} (hb : IsUnit b) :
    IsRelPrime a b := fun _ _ hr ↦ isUnit_of_dvd_unit hr hb

private lemma isRelPrime_multiset_prod_right {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {a : R} {s : Multiset R} (h : ∀ x ∈ s, IsRelPrime a x) :
    IsRelPrime a s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact isRelPrime_of_isUnit_right isUnit_one
  | cons x s ih =>
    rw [Multiset.prod_cons]
    exact (h x (Multiset.mem_cons_self _ _)).mul_right
      (ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy))

private lemma isRelPrime_multiset_prod_left {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {s : Multiset R} {b : R} (h : ∀ x ∈ s, IsRelPrime x b) :
    IsRelPrime s.prod b :=
  (isRelPrime_multiset_prod_right fun x hx ↦ (h x hx).symm).symm

/-- Key multivariate Lüroth criterion: over an algebraically closed field `K`, if `f ∈ K[x]` is
non-constant and `Frac(K[x])` contains an element `u ∉ K(f)` algebraic over `K(f)`, then `f` is
decomposable over `K`. -/
theorem isDecomposable_of_exists_algebraic_not_mem {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {f : MvPolynomial (Fin n) K} (hf : 1 ≤ f.totalDegree)
    {u : FractionRing (MvPolynomial (Fin n) K)}
    (hu_alg : IsAlgebraic (IntermediateField.adjoin K
      {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f}) u)
    (hu_not : u ∉ IntermediateField.adjoin K
      {algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) f}) :
    IsDecomposable f := by
  classical
  let R := MvPolynomial (Fin n) K
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  obtain ⟨v, hv⟩ := exists_generator_adjoin_pair n f hf u hu_alg
  have hv_not : v ∉ IntermediateField.adjoin K {ι f} := by
    intro hv_in
    apply hu_not
    have hle : IntermediateField.adjoin K {v} ≤ IntermediateField.adjoin K {ι f} :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hv_in)
    rw [← hv] at hle
    exact hle (IntermediateField.mem_adjoin_pair_right K (ι f) u)
  have hf_in_Kv : ι f ∈ IntermediateField.adjoin K {v} := by
    rw [← hv]
    exact IntermediateField.mem_adjoin_pair_left K (ι f) u
  -- Write `v = a / b` in lowest terms in the UFD `R = MvPolynomial (Fin n) K`.
  obtain ⟨a, ⟨b, hb_nz⟩, hrel_ab, hv_mk⟩ := IsFractionRing.exists_reduced_fraction (A := R) v
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_nz
  have hv_eq : v = ι a / ι b := by
    rw [← hv_mk, IsFractionRing.mk'_eq_div]
  -- Write `f = P(v) / Q(v)` with coprime `P, Q ∈ K[T]`.
  have hf_in_Kv' := hf_in_Kv
  rw [IntermediateField.mem_adjoin_simple_iff] at hf_in_Kv'
  rcases hf_in_Kv' with ⟨P₀, Q₀, hf_div⟩
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero, div_zero] at hf_div
    have hf0 : f = 0 := IsFractionRing.injective R L (hf_div.trans (map_zero ι).symm)
    rw [hf0, MvPolynomial.totalDegree_zero] at hf
    omega
  obtain ⟨P, Q, hcop_PQ, hQ_ne, hcross_PQ⟩ := isCoprime_div_gcd_poly hQ₀_ne
  -- Note `v` is transcendental over `K` (otherwise `ι f ∈ K(v)` would be algebraic over `K`).
  have hv_trans : ∀ r : Polynomial K, r ≠ 0 → Polynomial.aeval v r ≠ 0 := by
    intro r hr hrv
    have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {v}) :=
      IntermediateField.isAlgebraic_adjoin (by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact (show IsAlgebraic K v from ⟨r, hr, hrv⟩).isIntegral)
    have hint : IsIntegral K (⟨ι f, hf_in_Kv⟩ : IntermediateField.adjoin K {v}) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := K)
        (⟨ι f, hf_in_Kv⟩ : IntermediateField.adjoin K {v})).isIntegral
    have hf_alg : IsAlgebraic K (ι f) :=
      (hint.map (IntermediateField.adjoin K {v}).val).isAlgebraic
    rcases hf_alg with ⟨M, hM_ne, hM_root⟩
    have hM0 : Polynomial.aeval f M = 0 := IsFractionRing.injective R L (by
      have hmap := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L) f M
      rw [show (IsScalarTower.toAlgHom K R L) f = ι f from rfl] at hmap
      rw [map_zero]
      change (IsScalarTower.toAlgHom K R L) (Polynomial.aeval f M) = 0
      rw [← hmap, hM_root])
    exact aeval_ne_zero_of_one_le_totalDegree hf hM_ne hM0
  have hf_eq_PQ : ι f = Polynomial.aeval v P / Polynomial.aeval v Q := by
    have h1 : ι f * Polynomial.aeval v Q₀ = Polynomial.aeval v P₀ :=
      (eq_div_iff (hv_trans Q₀ hQ₀_ne)).mp hf_div
    rw [eq_div_iff (hv_trans Q hQ_ne)]
    apply mul_right_cancel₀ (hv_trans Q₀ hQ₀_ne)
    calc ι f * Polynomial.aeval v Q * Polynomial.aeval v Q₀
        = (ι f * Polynomial.aeval v Q₀) * Polynomial.aeval v Q := by ring
      _ = Polynomial.aeval v P₀ * Polynomial.aeval v Q := by rw [h1]
      _ = Polynomial.aeval v (Q * P₀) := by rw [map_mul, mul_comm]
      _ = Polynomial.aeval v (P * Q₀) := by rw [hcross_PQ]
      _ = Polynomial.aeval v P * Polynomial.aeval v Q₀ := map_mul _ _ _
  let m := max P.natDegree Q.natDegree
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hP1 : P.natDegree ≤ 1 := by omega
    have hQ1 : Q.natDegree ≤ 1 := by omega
    have hP_lin : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
      rw [P.as_sum_range' 2 (by omega), Finset.sum_range_succ, Finset.sum_range_one]
      simp [← Polynomial.C_mul_X_pow_eq_monomial, add_comm]
    have hQ_lin : Q = Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
      rw [Q.as_sum_range' 2 (by omega), Finset.sum_range_succ, Finset.sum_range_one]
      simp [← Polynomial.C_mul_X_pow_eq_monomial, add_comm]
    have hlin : ι f * (algebraMap K L (Q.coeff 1) * v + algebraMap K L (Q.coeff 0)) =
        algebraMap K L (P.coeff 1) * v + algebraMap K L (P.coeff 0) := by
      have h1 := (eq_div_iff (hv_trans Q hQ_ne)).mp hf_eq_PQ
      rw [hP_lin, hQ_lin] at h1
      simpa only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using h1
    have hdenom_ne : ι f * algebraMap K L (Q.coeff 1) - algebraMap K L (P.coeff 1) ≠ 0 := by
      intro h0
      have hQ1_0 : Q.coeff 1 = 0 := by
        by_contra hq1
        have hf_const : ι f = algebraMap K L (P.coeff 1 / Q.coeff 1) := by
          rw [map_div₀]
          have : ι f * algebraMap K L (Q.coeff 1) = algebraMap K L (P.coeff 1) :=
            sub_eq_zero.mp h0
          exact (eq_div_iff (fun hz ↦ hq1 ((map_eq_zero (algebraMap K L)).mp hz))).mpr this
        have hfC : f = MvPolynomial.C (P.coeff 1 / Q.coeff 1) :=
          IsFractionRing.injective R L hf_const
        rw [hfC, MvPolynomial.totalDegree_C] at hf; omega
      have hP1_0 : P.coeff 1 = 0 := by
        rw [hQ1_0, map_zero, mul_zero, zero_sub, neg_eq_zero] at h0
        exact (map_eq_zero (algebraMap K L)).mp h0
      rw [hP1_0, hQ1_0, map_zero, zero_mul, zero_add, zero_add] at hlin
      have hQ0_ne : Q.coeff 0 ≠ 0 := by
        intro hz; rw [hQ1_0, hz, map_zero, zero_mul, add_zero] at hQ_lin; exact hQ_ne hQ_lin
      have hf_const : ι f = algebraMap K L (P.coeff 0 / Q.coeff 0) := by
        rw [map_div₀]
        exact (eq_div_iff (fun hz ↦ hQ0_ne ((map_eq_zero (algebraMap K L)).mp hz))).mpr hlin
      have hfC : f = MvPolynomial.C (P.coeff 0 / Q.coeff 0) :=
        IsFractionRing.injective R L hf_const
      rw [hfC, MvPolynomial.totalDegree_C] at hf; omega
    have hv_eq_f : v = (algebraMap K L (P.coeff 0) - ι f * algebraMap K L (Q.coeff 0)) /
        (ι f * algebraMap K L (Q.coeff 1) - algebraMap K L (P.coeff 1)) := by
      rw [eq_div_iff hdenom_ne]
      linear_combination hlin
    apply hv_not
    rw [hv_eq_f]
    exact div_mem
      (sub_mem (IntermediateField.algebraMap_mem _ _)
        (mul_mem (IntermediateField.mem_adjoin_simple_self K _)
          (IntermediateField.algebraMap_mem _ _)))
      (sub_mem (mul_mem (IntermediateField.mem_adjoin_simple_self K _)
        (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _))
  -- Homogenize `P` and `Q` to degree `m`: `P*(a, b) = ∑ P_i a^i b^{m-i}`, `Q*(a, b) = ∑ Q_i a^i
  -- b^{m-i}`.
  let homEval : Polynomial K → R := fun S ↦
    ∑ i ∈ Finset.range (m + 1), MvPolynomial.C (S.coeff i) * a ^ i * b ^ (m - i)
  have hhom_mul : ∀ (S : Polynomial K), S.natDegree ≤ m →
      ι (homEval S) = (ι b) ^ m * Polynomial.aeval v S := by
    intro S hSm
    have hbL : ι b ≠ 0 := fun h ↦ hb_ne (IsFractionRing.injective R L (h.trans (map_zero ι).symm))
    dsimp [homEval]
    rw [map_sum, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap K L) (Nat.lt_succ_of_le hSm), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_mul, map_pow, map_pow, hv_eq, div_pow]
    have hpow : (ι b) ^ m = (ι b) ^ (m - i) * (ι b) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel him]
    rw [hpow]
    have hC : ι (MvPolynomial.C (S.coeff i)) = algebraMap K L (S.coeff i) := rfl
    rw [hC]
    field_simp [hbL]
  have hhom_eq : f * homEval Q = homEval P := by
    apply IsFractionRing.injective R L
    rw [map_mul, hhom_mul Q (le_max_right _ _), hhom_mul P (le_max_left _ _)]
    have h1 := (eq_div_iff (hv_trans Q hQ_ne)).mp hf_eq_PQ
    calc ι f * ((ι b) ^ m * Polynomial.aeval v Q)
        = (ι b) ^ m * (ι f * Polynomial.aeval v Q) := by ring
      _ = (ι b) ^ m * Polynomial.aeval v P := by rw [h1]
  have hhom_factor : ∀ (S : Polynomial K), S ≠ 0 → S.natDegree ≤ m →
      homEval S = MvPolynomial.C S.leadingCoeff * b ^ (m - S.natDegree) *
        (S.roots.map fun r ↦ a - MvPolynomial.C r * b).prod := by
    intro S hS hSm
    have hspl : S.Splits := IsAlgClosed.splits S
    have hS_prod : S = Polynomial.C S.leadingCoeff *
        (S.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
      hspl.eq_prod_roots
    have hcard : S.roots.card = S.natDegree := Polynomial.splits_iff_card_roots.mp hspl
    apply IsFractionRing.injective R L
    rw [hhom_mul S hSm]
    have hbL : ι b ≠ 0 := fun h ↦ hb_ne (IsFractionRing.injective R L (h.trans (map_zero ι).symm))
    rw [map_mul, map_mul, map_pow, map_multiset_prod, Multiset.map_map]
    conv_lhs => rw [hS_prod, map_mul, Polynomial.aeval_C]
    have hprod_eq : Polynomial.aeval v (S.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod =
        ((S.roots.map fun r ↦ ι (a - MvPolynomial.C r * b)).prod) / (ι b) ^ S.natDegree := by
      rw [map_multiset_prod, Multiset.map_map, ← hcard]
      have hdiv_prod : ∀ s : Multiset K,
          (s.map (fun r ↦ Polynomial.aeval v (Polynomial.X - Polynomial.C r))).prod =
            (s.map (fun r ↦ ι (a - MvPolynomial.C r * b))).prod / (ι b) ^ s.card := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons r s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
          rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hv_eq, map_sub, map_mul]
          have hC : ι (MvPolynomial.C r) = algebraMap K L r := rfl
          rw [hC]
          field_simp [hbL]
          ring
      exact hdiv_prod S.roots
    rw [hprod_eq]
    have hpow : (ι b) ^ m = (ι b) ^ (m - S.natDegree) * (ι b) ^ S.natDegree := by
      rw [← pow_add, Nat.sub_add_cancel hSm]
    have hC : ι (MvPolynomial.C S.leadingCoeff) = algebraMap K L S.leadingCoeff := rfl
    rw [hpow, hC]
    dsimp only [Function.comp_def]
    field_simp [hbL]
    ring
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_div] at hf_eq_PQ
    have hf0 : f = 0 := IsFractionRing.injective R L (hf_eq_PQ.trans (map_zero ι).symm)
    rw [hf0, MvPolynomial.totalDegree_zero] at hf
    omega
  have hrel_lin : ∀ α β : K, α ≠ β →
      IsRelPrime (a - MvPolynomial.C α * b) (a - MvPolynomial.C β * b) := by
    intro α β hαβ r hr1 hr2
    have hdiff : r ∣ MvPolynomial.C (β - α) * b := by
      convert dvd_sub hr1 hr2 using 1
      rw [map_sub]; ring
    have hr_b : r ∣ b := by
      obtain ⟨t, ht⟩ := hdiff
      refine ⟨MvPolynomial.C (β - α)⁻¹ * t, ?_⟩
      calc b = MvPolynomial.C (β - α)⁻¹ * (MvPolynomial.C (β - α) * b) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hαβ.symm), map_one,
              one_mul]
        _ = MvPolynomial.C (β - α)⁻¹ * (r * t) := by rw [ht]
        _ = r * (MvPolynomial.C (β - α)⁻¹ * t) := by ring
    have hr_a : r ∣ a := by
      have : a = (a - MvPolynomial.C α * b) + MvPolynomial.C α * b := by ring
      rw [this]
      exact dvd_add hr1 (dvd_mul_of_dvd_right hr_b _)
    exact hrel_ab hr_a hr_b
  have hrel_b_lin : ∀ α : K, IsRelPrime b (a - MvPolynomial.C α * b) := by
    intro α r hr1 hr2
    have hr_a : r ∣ a := by
      have : a = (a - MvPolynomial.C α * b) + MvPolynomial.C α * b := by ring
      rw [this]
      exact dvd_add hr2 (dvd_mul_of_dvd_right hr1 _)
    exact hrel_ab hr_a hr1
  have hno_common_root : ∀ r : K, r ∈ P.roots → r ∈ Q.roots → False := by
    intro r hrP hrQ
    have h1 : P.IsRoot r := (Polynomial.mem_roots hP_ne).mp hrP
    have h2 : Q.IsRoot r := (Polynomial.mem_roots hQ_ne).mp hrQ
    obtain ⟨U, V, hUV⟩ := hcop_PQ
    have := congr_arg (Polynomial.eval r) hUV
    simp [h1.eq_zero, h2.eq_zero] at this
  have hQ_unit : IsUnit (homEval Q) := by
    have hrel_PQ : IsRelPrime (homEval P) (homEval Q) := by
      rw [hhom_factor P hP_ne (le_max_left _ _), hhom_factor Q hQ_ne (le_max_right _ _)]
      have hunitP : IsUnit (MvPolynomial.C P.leadingCoeff : R) :=
        (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)).map MvPolynomial.C
      have hunitQ : IsUnit (MvPolynomial.C Q.leadingCoeff : R) :=
        (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)).map MvPolynomial.C
      refine IsRelPrime.mul_left (IsRelPrime.mul_left (isRelPrime_of_isUnit_left hunitP) ?_) ?_
      · refine IsRelPrime.mul_right (IsRelPrime.mul_right (isRelPrime_of_isUnit_right hunitQ) ?_) ?_
        · rcases le_total P.natDegree Q.natDegree with hPQ | hQP
          · have hq0 : m - Q.natDegree = 0 := by omega
            rw [hq0, pow_zero]; exact isRelPrime_of_isUnit_right isUnit_one
          · have hp0 : m - P.natDegree = 0 := by omega
            rw [hp0, pow_zero]; exact isRelPrime_of_isUnit_left isUnit_one
        · refine IsRelPrime.pow_left (isRelPrime_multiset_prod_right fun x hx ↦ ?_)
          rcases Multiset.mem_map.mp hx with ⟨r, _, rfl⟩
          exact hrel_b_lin r
      · refine isRelPrime_multiset_prod_left fun x hx ↦ ?_
        rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
        refine IsRelPrime.mul_right (IsRelPrime.mul_right (isRelPrime_of_isUnit_right hunitQ) ?_) ?_
        · exact (hrel_b_lin α).symm.pow_right
        · refine isRelPrime_multiset_prod_right fun y hy ↦ ?_
          rcases Multiset.mem_map.mp hy with ⟨β, hβ, rfl⟩
          exact hrel_lin α β fun heq ↦ hno_common_root α hα (heq ▸ hβ)
    exact hrel_PQ.symm dvd_rfl ⟨f, by rw [mul_comm]; exact hhom_eq.symm⟩
  -- Deduce `f = g(h)` from `IsUnit (homEval Q)`.
  rw [hhom_factor Q hQ_ne (le_max_right _ _)] at hQ_unit
  have hb_pow_unit : IsUnit (b ^ (m - Q.natDegree)) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hQ_unit)
  have hroots_unit : ∀ r ∈ Q.roots, IsUnit (a - MvPolynomial.C r * b) := by
    intro r hr
    have hprod_unit : IsUnit (Q.roots.map fun s ↦ a - MvPolynomial.C s * b).prod :=
      isUnit_of_mul_isUnit_right hQ_unit
    exact isUnit_of_dvd_unit (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)) hprod_unit
  rcases Nat.eq_zero_or_pos Q.natDegree with hQ0 | hQpos
  · -- Case 1: `deg Q = 0`, so `m = deg P ≥ 2`, `b^m` is a unit, hence `b ∈ Kˣ`.
    have hm_pos : 0 < m - Q.natDegree := by omega
    have hb_unit : IsUnit b := isUnit_of_dvd_unit (dvd_pow_self b hm_pos.ne') hb_pow_unit
    have hb_deg0 : b.totalDegree = 0 := (isUnit_mvPolynomial_iff.mp hb_unit).2
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hb_deg0
    have hb0 : b.coeff 0 ≠ 0 := MvPolynomial.C_ne_zero.mp (hb_deg0 ▸ hb_ne)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0] at hQ_ne hf_eq_PQ
    have hq0 : Q.coeff 0 ≠ 0 := Polynomial.C_ne_zero.mp hQ_ne
    refine ⟨MvPolynomial.C (b.coeff 0)⁻¹ * a, Polynomial.C (Q.coeff 0)⁻¹ * P, ?_, ?_⟩
    · rw [Polynomial.natDegree_C_mul (inv_ne_zero hq0)]
      omega
    · apply IsFractionRing.injective R L
      change ι f = ι (Polynomial.aeval (MvPolynomial.C (b.coeff 0)⁻¹ * a)
        (Polynomial.C (Q.coeff 0)⁻¹ * P))
      rw [hf_eq_PQ, Polynomial.aeval_C, map_mul, Polynomial.aeval_C]
      have hmapP := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K R L)
        (MvPolynomial.C (b.coeff 0)⁻¹ * a) P
      have hv_eq' : ι (MvPolynomial.C (b.coeff 0)⁻¹ * a) = v := by
        rw [hv_eq, map_mul]
        conv_rhs => rw [hb_deg0]
        have hC1 : ι (MvPolynomial.C (b.coeff 0)) = algebraMap K L (b.coeff 0) := rfl
        have hC2 : ι (MvPolynomial.C (b.coeff 0)⁻¹) = (algebraMap K L (b.coeff 0))⁻¹ := by
          change algebraMap K L (b.coeff 0)⁻¹ = _; exact map_inv₀ _ _
        rw [hC1, hC2, div_eq_inv_mul]
      rw [map_mul]
      change _ = ι (algebraMap K R (Q.coeff 0)⁻¹) *
        (IsScalarTower.toAlgHom K R L) (Polynomial.aeval (MvPolynomial.C (b.coeff 0)⁻¹ * a) P)
      rw [← hmapP, show (IsScalarTower.toAlgHom K R L) (MvPolynomial.C (b.coeff 0)⁻¹ * a) =
        ι (MvPolynomial.C (b.coeff 0)⁻¹ * a) from rfl, hv_eq', div_eq_inv_mul]
      have hCq : algebraMap K L (Q.coeff 0)⁻¹ = (algebraMap K L (Q.coeff 0))⁻¹ := map_inv₀ _ _
      change _ = algebraMap K L (Q.coeff 0)⁻¹ * _
      rw [hCq]
  · -- Case 2: `deg Q ≥ 1`. Since `v ∉ K`, `b` cannot be a unit (else `Q(v) ∈ Kˣ`, impossible).
    have hb_not_unit : ¬ IsUnit b := by
      intro hb_u
      have hcard_pos : 0 < Q.roots.card := by
        rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Q)]; exact hQpos
      obtain ⟨β, hβ⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
      have hlin_u := hroots_unit β hβ
      have hb_deg0 := (isUnit_mvPolynomial_iff.mp hb_u).2
      have hlin_deg0 := (isUnit_mvPolynomial_iff.mp hlin_u).2
      have ha_deg0 : a.totalDegree = 0 := by
        have : a = (a - MvPolynomial.C β * b) + MvPolynomial.C β * b := by ring
        rw [this]
        refine Nat.eq_zero_of_le_zero
          ((MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) ?_))
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [hb_deg0])
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at ha_deg0 hb_deg0
      have hvK : v = algebraMap K L (a.coeff 0 / b.coeff 0) := by
        conv_lhs => rw [hv_eq, ha_deg0, hb_deg0]
        rw [map_div₀]; rfl
      exact hv_trans (Polynomial.X - Polynomial.C (a.coeff 0 / b.coeff 0))
        (Polynomial.X_sub_C_ne_zero _) (by
          rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hvK, sub_self])
    have hm_eq_Q : m = Q.natDegree := by
      by_contra hne
      have hpos : 0 < m - Q.natDegree := by omega
      exact hb_not_unit (isUnit_of_dvd_unit (dvd_pow_self b hpos.ne') hb_pow_unit)
    have hcard_pos : 0 < Q.roots.card := by
      rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Q)]; exact hQpos
    obtain ⟨β, hβ⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
    have hlin_β := hroots_unit β hβ
    have hlin_deg0 := (isUnit_mvPolynomial_iff.mp hlin_β).2
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hlin_deg0
    let c₀ : K := (a - MvPolynomial.C β * b : MvPolynomial (Fin n) K).coeff 0
    have hc₀_ne : c₀ ≠ 0 := MvPolynomial.C_ne_zero.mp (hlin_deg0 ▸ hlin_β.ne_zero)
    have ha_eq : a = MvPolynomial.C β * b + MvPolynomial.C c₀ := by
      linear_combination hlin_deg0
    have hall_eq : ∀ r ∈ Q.roots, r = β := by
      intro r hr
      by_contra hrβ
      have hlin_r := hroots_unit r hr
      have hdeg_r := (isUnit_mvPolynomial_iff.mp hlin_r).2
      have hdiff : MvPolynomial.C (β - r) * b =
          (a - MvPolynomial.C r * b) - (a - MvPolynomial.C β * b) := by
        rw [map_sub]; ring
      have hb_deg0 : b.totalDegree = 0 := by
        have h1 : (MvPolynomial.C (β - r) * b).totalDegree = 0 := by
          rw [hdiff]
          exact Nat.eq_zero_of_le_zero ((MvPolynomial.totalDegree_sub _ _).trans
            (max_le (by omega) (by rw [hlin_deg0]; simp)))
        have hb_eq' : b = MvPolynomial.C (β - r)⁻¹ * (MvPolynomial.C (β - r) * b) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hrβ)),
            map_one, one_mul]
        rw [hb_eq']
        exact Nat.eq_zero_of_le_zero ((MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, h1]))
      exact hb_not_unit (isUnit_mvPolynomial_iff.mpr ⟨hb_ne, hb_deg0⟩)
    have hQ_const : homEval Q = MvPolynomial.C (Q.leadingCoeff * c₀ ^ m) := by
      rw [hhom_factor Q hQ_ne (le_max_right _ _), hm_eq_Q, Nat.sub_self, pow_zero, mul_one]
      have hprod : (Q.roots.map fun r ↦ a - MvPolynomial.C r * b).prod =
          MvPolynomial.C (c₀ ^ Q.natDegree) := by
        have hmap_const : Q.roots.map (fun r ↦ a - MvPolynomial.C r * b) =
            Multiset.replicate Q.roots.card (MvPolynomial.C c₀) := by
          rw [Multiset.eq_replicate]
          refine ⟨by simp, fun x hx ↦ ?_⟩
          rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
          rw [hall_eq r hr, hlin_deg0]
        rw [hmap_const, Multiset.prod_replicate,
          Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Q), map_pow]
      rw [hprod, ← map_mul]
    have hqc_ne : Q.leadingCoeff * c₀ ^ m ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) (pow_ne_zero m hc₀_ne)
    let G : Polynomial K := Polynomial.C (Q.leadingCoeff * c₀ ^ m)⁻¹ *
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (P.coeff i) *
          (Polynomial.C β * Polynomial.X + Polynomial.C c₀) ^ i * Polynomial.X ^ (m - i)
    have hG_eval : Polynomial.aeval b G = f := by
      have h1 : Polynomial.aeval b (∑ i ∈ Finset.range (m + 1),
          Polynomial.C (P.coeff i) *
            (Polynomial.C β * Polynomial.X + Polynomial.C c₀) ^ i * Polynomial.X ^ (m - i)) =
          homEval P := by
        dsimp only [homEval]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X]
        change MvPolynomial.C (P.coeff i) * (MvPolynomial.C β * b + MvPolynomial.C c₀) ^ i *
            b ^ (m - i) = _
        rw [← ha_eq]
      dsimp [G]
      rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, h1, ← hhom_eq, hQ_const]
      rw [← mul_assoc, mul_comm (MvPolynomial.C _), mul_assoc, ← map_mul,
        inv_mul_cancel₀ hqc_ne, map_one, mul_one]
    have hG_deg : G.natDegree = m := by
      let S_poly : Polynomial K := ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (P.coeff i) *
          (Polynomial.C β * Polynomial.X + Polynomial.C c₀) ^ i * Polynomial.X ^ (m - i)
      have hS_le : S_poly.natDegree ≤ m := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le m, fun i hi ↦ ?_⟩
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlin : (Polynomial.C β * Polynomial.X + Polynomial.C c₀).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans
            (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
        have hpow : ((Polynomial.C β * Polynomial.X + Polynomial.C c₀) ^ i).natDegree ≤ i :=
          Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left i hlin)
        exact (Polynomial.natDegree_mul_le).trans
          ((add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans hpow)
            (Polynomial.natDegree_X_pow_le _)).trans (by omega))
      have hS_coeff_m : S_poly.coeff m = P.eval β := by
        have hsum_c : S_poly.coeff m = ∑ i ∈ Finset.range (m + 1),
            (Polynomial.C (P.coeff i) *
              (Polynomial.C β * Polynomial.X + Polynomial.C c₀) ^ i *
              Polynomial.X ^ (m - i)).coeff m :=
          map_sum (Polynomial.lcoeff K m) _ _
        rw [hsum_c, Polynomial.eval_eq_sum_range'
          (Nat.lt_succ_of_le (le_max_left P.natDegree Q.natDegree))]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hm_split : m = i + (m - i) := (Nat.add_sub_of_le him).symm
        conv_lhs => arg 2; rw [hm_split]
        rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul]
        congr 1
        clear hm_split him hi hsum_c S_poly hS_le
        induction i with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, pow_succ, Polynomial.coeff_mul]
          rw [Finset.sum_eq_single (k, 1)]
          · rw [ihk]; simp
          · intro x hx hne
            rw [Finset.mem_antidiagonal] at hx
            have hlin : (Polynomial.C β * Polynomial.X + Polynomial.C c₀).natDegree ≤ 1 :=
              (Polynomial.natDegree_add_le _ _).trans
                (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
                  (by simp))
            have hpowk : ((Polynomial.C β * Polynomial.X + Polynomial.C c₀) ^ k).natDegree ≤ k :=
              Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hlin)
            by_cases h1 : k < x.1
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hpowk.trans_lt h1), zero_mul]
            · have h2 : 1 < x.2 := by
                by_contra hle; exact hne (Prod.ext (by omega) (by omega))
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hlin.trans_lt h2), mul_zero]
          · intro h; simp at h
      have hPβ_ne : P.eval β ≠ 0 := fun h0 ↦
        hno_common_root β ((Polynomial.mem_roots hP_ne).mpr h0) hβ
      have hS_deg : S_poly.natDegree = m :=
        le_antisymm hS_le (Polynomial.le_natDegree_of_ne_zero (hS_coeff_m.symm ▸ hPβ_ne))
      rw [show G = Polynomial.C (Q.leadingCoeff * c₀ ^ m)⁻¹ * S_poly from rfl,
        Polynomial.natDegree_C_mul (inv_ne_zero hqc_ne), hS_deg]
    exact ⟨b, G, hG_deg.symm ▸ hm_ge2, hG_eval.symm⟩


end Papers.arxiv_2402_11915
