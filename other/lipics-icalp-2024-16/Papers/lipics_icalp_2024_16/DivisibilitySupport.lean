module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.lipics_icalp_2024_16.Preliminaries
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Divisibility Sparsity and Support Lower Bounds (Claims 25 and 26)

This module formalizes Claims 25 and 26 from Baraskar, Dewan, Saha, and Sinha
(ICALP 2024, `lipics-icalp-2024-16`):

* Claim 25 (`sparsity_ge_of_linearForm_pow_dvd`): over a field of characteristic `0`, any nonzero
  polynomial divisible by `ℓ ^ d` for a linear form `ℓ` in at least two variables has sparsity at
  least `d + 1`.
* Claim 26 (`polySupport_prod_linearForm_pow_ge`): for linearly independent linear forms
  `ℓ₁, …, ℓᵣ` spanning at least `σ` variables, `Supp((∏ ℓᵢ) ^ d) ≥ σ` whenever `d ≥ σ` and
  either `char(F) = 0`, `char(F) > d`, or `char(F) > σ` with `d = char(F) ^ k - 1`.
-/

public section

namespace Papers.lipics_icalp_2024_16

open MvPolynomial

/-! ### Claim 25: Sparsity Lower Bound for Multiples of `ℓ ^ d` in Characteristic `0` -/

section Claim25

/-- Univariate version of Claim 25: over a field of characteristic `0`, any nonzero univariate
polynomial divisible by `(X - C α) ^ d` with `α ≠ 0` has at least `d + 1` nonzero terms. -/
theorem univariate_card_support_ge_of_pow_dvd {K : Type*} [Field K] [CharZero K]
    {α : K} (hα : α ≠ 0) :
    ∀ (d : ℕ) (P : Polynomial K), P ≠ 0 → (Polynomial.X - Polynomial.C α) ^ d ∣ P →
      d + 1 ≤ P.support.card := by
  intro d
  induction d with
  | zero =>
    intro P hP _
    exact Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hP)
  | succ d ih =>
    intro P hP hdvd
    let k := P.natTrailingDegree
    let Q : Polynomial K := ∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ (i - k)
    have hle_k : ∀ i ∈ P.support, k ≤ i := fun i hi ↦
      Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    have hQ_coeff : ∀ j : ℕ, Q.coeff j = P.coeff (j + k) := by
      intro j
      dsimp only [Q]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hmem : j + k ∈ P.support
      · rw [Finset.sum_eq_single (j + k)]
        · simp
        · intro i hi hne
          rw [ite_eq_right_iff]
          intro hsub
          exfalso
          have := hle_k i hi
          omega
        · intro hnm; exact absurd hmem hnm
      · have h0 : P.coeff (j + k) = 0 := Polynomial.notMem_support_iff.mp hmem
        rw [h0]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [ite_eq_right_iff]
        intro hsub
        exfalso
        have := hle_k i hi
        have heq : i = j + k := by omega
        exact hmem (heq ▸ hi)
    have hP_eq : P = Polynomial.X ^ k * Q := by
      have hle : ∀ i < k, P.coeff i = 0 := fun i hi ↦
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
      ext n
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hkn
      · rw [hQ_coeff (n - k), Nat.sub_add_cancel hkn]
      · exact hle n (by omega)
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hP_eq; exact hP hP_eq
    have hQ0 : Q.coeff 0 ≠ 0 := by
      rw [hQ_coeff 0, zero_add]
      exact Polynomial.trailingCoeff_ne_zero.mpr hP
    have hcard_eq : Q.support.card = P.support.card := by
      have hsup : P.support = Q.support.image (· + k) := by
        ext n
        simp only [Polynomial.mem_support_iff, Finset.mem_image]
        rw [hP_eq, Polynomial.coeff_X_pow_mul']
        split_ifs with hkn
        · constructor
          · intro hn; exact ⟨n - k, hn, Nat.sub_add_cancel hkn⟩
          · rintro ⟨m, hm, rfl⟩; simpa using hm
        · constructor
          · intro h0; exact absurd rfl h0
          · rintro ⟨m, _, rfl⟩; omega
      rw [hsup, Finset.card_image_of_injective _ (add_left_injective k)]
    have hcop : IsCoprime (Polynomial.X ^ k) ((Polynomial.X - Polynomial.C α) ^ (d + 1)) := by
      refine IsCoprime.pow ?_
      refine ⟨Polynomial.C α⁻¹, -Polynomial.C α⁻¹, ?_⟩
      simp [mul_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hα]
    have hQdvd : (Polynomial.X - Polynomial.C α) ^ (d + 1) ∣ Q :=
      hcop.symm.dvd_of_dvd_mul_left (hP_eq ▸ hdvd)
    have hderiv_ne : Polynomial.derivative Q ≠ 0 := by
      intro h0
      have hdeg0 : Q.natDegree = 0 := by
        by_contra hpos
        have hlead : (Polynomial.derivative Q).coeff (Q.natDegree - 1) ≠ 0 := by
          have h1 : Q.natDegree - 1 + 1 = Q.natDegree :=
            Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)
          rw [Polynomial.coeff_derivative]
          refine mul_ne_zero (by simpa [h1] using Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) ?_
          rw [← Nat.cast_one (R := K), ← Nat.cast_add, h1]
          exact Nat.cast_ne_zero.mpr hpos
        rw [h0, Polynomial.coeff_zero] at hlead
        exact hlead rfl
      rcases hQdvd with ⟨H, hH⟩
      have hH_ne : H ≠ 0 := by
        intro hH0; rw [hH0, mul_zero] at hH; exact hQ_ne hH
      have hdeg_lin : ((Polynomial.X - Polynomial.C α) ^ (d + 1)).natDegree = d + 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hdeg_mul := Polynomial.natDegree_mul
        (pow_ne_zero (d + 1) (Polynomial.X_sub_C_ne_zero α)) hH_ne
      rw [← hH, hdeg0, hdeg_lin] at hdeg_mul
      omega
    have hderiv_dvd : (Polynomial.X - Polynomial.C α) ^ d ∣ Polynomial.derivative Q := by
      rcases hQdvd with ⟨H, hH⟩
      rw [hH]
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
        mul_one]
      refine dvd_add ?_ ?_
      · exact ⟨Polynomial.C ((d + 1 : ℕ) : K) * H, by push_cast; ring⟩
      · exact ⟨(Polynomial.X - Polynomial.C α) * Polynomial.derivative H, by rw [pow_succ]; ring⟩
    have hih := ih (Polynomial.derivative Q) hderiv_ne hderiv_dvd
    have hcard_deriv : (Polynomial.derivative Q).support.card + 1 ≤ Q.support.card := by
      have hsub : (Polynomial.derivative Q).support.image (· + 1) ⊆ Q.support.erase 0 := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
        rw [Finset.mem_erase, Polynomial.mem_support_iff]
        refine ⟨Nat.succ_ne_zero m, ?_⟩
        rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hm
        exact left_ne_zero_of_mul hm
      have h0mem : (0 : ℕ) ∈ Q.support := Polynomial.mem_support_iff.mpr hQ0
      have hcard_sub := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Nat.succ_injective,
        Finset.card_erase_of_mem h0mem] at hcard_sub
      have hQpos : 1 ≤ Q.support.card := Finset.card_pos.mpr ⟨0, h0mem⟩
      omega
    omega

/-- Claim 25: Over a field of characteristic `0`, if a nonzero polynomial `f` is divisible by
`ℓ ^ d` for a linear form `ℓ` in at least two variables, then `𝒮(f) ≥ d + 1`. -/
theorem sparsity_ge_of_linearForm_pow_dvd {σ F : Type*} [Field F] [CharZero F]
    {f ℓ : MvPolynomial σ F} (hf : f ≠ 0) (hℓ : IsLinearForm ℓ)
    (hvars : 2 ≤ ℓ.vars.card) {d : ℕ} (hdvd : ℓ ^ d ∣ f) :
    d + 1 ≤ sparsity f := by
  classical
  obtain ⟨hℓsum, hℓcoeffs⟩ := isLinearForm_eq_sum_vars hℓ
  obtain ⟨v₁, hv₁, v₂, hv₂, hne₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < ℓ.vars.card)
  let c₁ : F := ℓ.coeff (Finsupp.single v₁ 1)
  let c₂ : F := ℓ.coeff (Finsupp.single v₂ 1)
  have hc₁ : c₁ ≠ 0 := hℓcoeffs v₁ hv₁
  have hc₂ : c₂ ≠ 0 := hℓcoeffs v₂ hv₂
  let τ := {v : σ // v ≠ v₁ ∧ v ≠ v₂}
  let e : σ ≃ Bool ⊕ τ :=
    { toFun := fun v ↦
        if h1 : v = v₁ then Sum.inl true
        else if h2 : v = v₂ then Sum.inl false
        else Sum.inr ⟨v, h1, h2⟩
      invFun := fun s ↦ match s with
        | Sum.inl true => v₁
        | Sum.inl false => v₂
        | Sum.inr w => w.1
      left_inv := fun v ↦ by
        dsimp only
        split_ifs with h1 h2
        · exact h1.symm
        · exact h2.symm
        · rfl
      right_inv := fun s ↦ by
        rcases s with (b | ⟨w, hw1, hw2⟩)
        · cases b
          · simp [hne₁₂.symm]
          · simp
        · simp [hw1, hw2] }
  let R := MvPolynomial τ F
  let Φ : MvPolynomial σ F ≃ₐ[F] MvPolynomial Bool R :=
    (renameEquiv F e).trans (sumAlgEquiv F Bool τ)
  rcases hdvd with ⟨q, hfq⟩
  have hq : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfq; exact hf hfq
  let f' : MvPolynomial Bool R := Φ f
  let ℓ' : MvPolynomial Bool R := Φ ℓ
  let q' : MvPolynomial Bool R := Φ q
  have hq'_ne : q' ≠ 0 := fun h0 ↦ hq (Φ.injective (by rw [map_zero]; exact h0))
  have hfq' : f' = ℓ' ^ d * q' := by
    simp only [f', ℓ', q', hfq, map_mul, map_pow]
  have hℓ'_top : ℓ'.totalDegree ≤ 1 ∧
      homogeneousComponent 1 ℓ' = C (C c₁) * X true + C (C c₂) * X false := by
    have hℓ_rw : ℓ' = ∑ i ∈ ℓ.vars, C (C (ℓ.coeff (Finsupp.single i 1))) * Φ (X i) := by
      conv_lhs => rw [show ℓ' = Φ ℓ from rfl, hℓsum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, ← algebraMap_eq (R := F), AlgEquiv.commutes,
        IsScalarTower.algebraMap_apply F R (MvPolynomial Bool R), algebraMap_eq, algebraMap_eq]
    have hΦX : ∀ i : σ, Φ (X i) = match e i with
        | Sum.inl b => X b
        | Sum.inr w => C (X w) := by
      intro i
      simp only [Φ, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
      cases h : e i with
      | inl b => exact sumRingEquiv_X_inl F Bool τ b
      | inr w => exact sumRingEquiv_X_inr F Bool τ w
    constructor
    · rw [hℓ_rw]
      refine (Finset.induction_on ℓ.vars (by simp) fun a s ha ih ↦ ?_)
      rw [Finset.sum_insert ha]
      refine (totalDegree_add _ _).trans (max_le ?_ ih)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      rw [hΦX a]
      cases e a with
      | inl b => exact totalDegree_X_le_one b
      | inr w => simp
    · rw [hℓ_rw, map_sum]
      have hterm : ∀ i ∈ ℓ.vars,
          homogeneousComponent 1 (C (C (ℓ.coeff (Finsupp.single i 1))) * Φ (X i)) =
            if i = v₁ then C (C c₁) * X true
            else if i = v₂ then C (C c₂) * X false
            else 0 := by
        intro i _
        rw [hΦX i]
        by_cases h1 : i = v₁
        · have he : e i = Sum.inl true := by simp [e, h1]
          rw [he, h1]
          simp only [↓reduceIte]
          rw [show ℓ.coeff (Finsupp.single v₁ 1) = c₁ from rfl]
          exact homogeneousComponent_of_isHomogeneous_same
            (isHomogeneous_C_mul (isHomogeneous_X R true) (C c₁))
        · by_cases h2 : i = v₂
          · have he : e i = Sum.inl false := by rw [h2]; simp [e, hne₁₂.symm]
            rw [he, h2]
            simp only [hne₁₂.symm, ↓reduceIte]
            rw [show ℓ.coeff (Finsupp.single v₂ 1) = c₂ from rfl]
            exact homogeneousComponent_of_isHomogeneous_same
              (isHomogeneous_C_mul (isHomogeneous_X R false) (C c₂))
          · have he : e i = Sum.inr ⟨i, h1, h2⟩ := by simp [e, h1, h2]
            rw [he, ← map_mul]
            simp only [h1, h2, ↓reduceIte]
            exact homogeneousComponent_of_isHomogeneous_ne (isHomogeneous_C Bool _) (by omega)
      rw [Finset.sum_congr rfl hterm]
      have hsplit : ∑ i ∈ ℓ.vars,
          (if i = v₁ then C (C c₁) * X true
            else if i = v₂ then C (C c₂) * X false else (0 : MvPolynomial Bool R)) =
          (∑ i ∈ ℓ.vars, if i = v₁ then C (C c₁) * X true else 0) +
          (∑ i ∈ ℓ.vars, if i = v₂ then C (C c₂) * X false else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h1 h2
        · subst h1; exact absurd h2 hne₁₂
        · simp
        · simp
        · simp
      rw [hsplit, Finset.sum_ite_eq' ℓ.vars v₁, Finset.sum_ite_eq' ℓ.vars v₂]
      simp only [hv₁, hv₂, ↓reduceIte]
  let dq := q'.totalDegree
  have hℓpow_top : ∀ k : ℕ, (ℓ' ^ k).totalDegree ≤ k ∧
      homogeneousComponent k (ℓ' ^ k) = (C (C c₁) * X true + C (C c₂) * X false) ^ k := by
    intro k
    induction k with
    | zero =>
      simp [homogeneousComponent_of_isHomogeneous_same (isHomogeneous_one Bool R)]
    | succ k ih =>
      refine ⟨(totalDegree_pow _ _).trans ?_, ?_⟩
      · simpa using Nat.mul_le_mul_left (k + 1) hℓ'_top.1
      rw [pow_succ, pow_succ, ← ih.2, ← hℓ'_top.2]
      exact homogeneousComponent_add_mul ih.1 hℓ'_top.1
  have hq'_top_ne : homogeneousComponent dq q' ≠ 0 := by
    have hsupp : q'.support.Nonempty := MvPolynomial.support_nonempty.mpr hq'_ne
    obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup _ hsupp fun s ↦ s.sum fun _ e ↦ e
    have hmd : m.sum (fun _ e ↦ e) = dq := hmd.symm
    dsimp only [Finsupp.sum] at hmd
    intro h0
    have h1 := congrArg (fun p : MvPolynomial Bool R ↦ p.coeff m) h0
    rw [coeff_homogeneousComponent, Finsupp.degree_apply] at h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmd h,
      show (0 : MvPolynomial Bool R).coeff m = 0 from rfl] at h1
    exact mem_support_iff.mp hm h1
  have htop_f' : homogeneousComponent (d + dq) f' =
      (C (C c₁) * X true + C (C c₂) * X false) ^ d * homogeneousComponent dq q' := by
    rw [hfq', ← (hℓpow_top d).2]
    exact homogeneousComponent_add_mul (hℓpow_top d).1 le_rfl
  let fTop := homogeneousComponent (d + dq) f'
  have hfTop_ne : fTop ≠ 0 := by
    rw [show fTop = (C (C c₁) * X true + C (C c₂) * X false) ^ d * homogeneousComponent dq q' from
      htop_f']
    refine mul_ne_zero (pow_ne_zero d ?_) hq'_top_ne
    intro h0
    have h1 := congrArg (fun p : MvPolynomial Bool R ↦ p.coeff (Finsupp.single true 1)) h0
    have hne_bf : Finsupp.single false 1 ≠ Finsupp.single true 1 := by
      intro h; have := Finsupp.ext_iff.mp h true; simp at this
    rw [show (C (C c₁) * X true + C (C c₂) * X false : MvPolynomial Bool R).coeff
      (Finsupp.single true 1) = (C (C c₁) * X true).coeff (Finsupp.single true 1) +
      (C (C c₂) * X false).coeff (Finsupp.single true 1) from rfl,
      coeff_C_mul, coeff_C_mul, coeff_X, coeff_X] at h1
    simp only [hne_bf, ↓reduceIte, mul_one, mul_zero, add_zero] at h1
    rw [show (0 : MvPolynomial Bool R).coeff (Finsupp.single true 1) = 0 from rfl] at h1
    exact hc₁ (by simpa using congrArg constantCoeff h1)
  let K := FractionRing R
  let ιK : R →+* K := algebraMap R K
  let dehom : MvPolynomial Bool R →+* Polynomial K :=
    eval₂Hom (Polynomial.C.comp ιK) (fun b ↦ if b then Polynomial.X else 1)
  have hdehom_coeff : ∀ (p : MvPolynomial Bool R) (D : ℕ), p.IsHomogeneous D →
      ∀ j ≤ D, (dehom p).coeff j =
        ιK (p.coeff (Finsupp.single true j + Finsupp.single false (D - j))) := by
    intro p D hp j hj
    conv_lhs => rw [p.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
    have hterm : ∀ m ∈ p.support,
        (dehom (monomial m (p.coeff m))).coeff j =
          if m = Finsupp.single true j +
            Finsupp.single false (D - j) then ιK (p.coeff m) else 0 := by
      intro m hm
      have hdeg : m true + m false = D := by
        have h1 := hp (mem_support_iff.mp hm)
        rw [weight_one_eq_degree, Finsupp.degree_apply] at h1
        rw [Finset.sum_subset (Finset.subset_univ m.support)
          (fun b _ hb ↦ Finsupp.notMem_support_iff.mp hb), Fintype.sum_bool] at h1
        exact h1
      have hmeq : m = Finsupp.single true (m true) + Finsupp.single false (m false) := by
        ext b; cases b <;> simp
      have hdehom_mon : dehom (monomial m (p.coeff m)) =
          Polynomial.C (ιK (p.coeff m)) * Polynomial.X ^ (m true) := by
        rw [monomial_eq, map_mul, show dehom (C (p.coeff m)) =
          Polynomial.C (ιK (p.coeff m)) from by simp [dehom],
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp [dehom]
      rw [hdehom_mon, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        apply h2
        rw [hmeq, ← h1, show m false = D - j by omega]
      · exfalso
        apply h1
        have := Finsupp.ext_iff.mp h2 true
        simp at this
        exact this.symm
      · rfl
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [not_not.mp (mem_support_iff.not.mp hmem), map_zero]
  let P : Polynomial K := dehom fTop
  have hP_ne : P ≠ 0 := by
    obtain ⟨m, hm⟩ :=
      Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hfTop_ne)
    have hdeg : m true + m false = d + dq := by
      have h1 := homogeneousComponent_isHomogeneous (d + dq) f' (mem_support_iff.mp hm)
      rw [weight_one_eq_degree, Finsupp.degree_apply] at h1
      rw [Finset.sum_subset (Finset.subset_univ m.support)
        (fun b _ hb ↦ Finsupp.notMem_support_iff.mp hb), Fintype.sum_bool] at h1
      exact h1
    intro h0
    have hcoeff := hdehom_coeff fTop (d + dq) (homogeneousComponent_isHomogeneous (d + dq) f')
      (m true) (by omega)
    rw [show dehom fTop = P from rfl, h0, Polynomial.coeff_zero] at hcoeff
    have hmeq : Finsupp.single true (m true) + Finsupp.single false (d + dq - m true) = m := by
      ext b; cases b <;> simp; omega
    rw [hmeq] at hcoeff
    have hzero : fTop.coeff m = 0 := IsFractionRing.injective R K (by simpa [ιK] using hcoeff.symm)
    exact mem_support_iff.mp hm hzero
  let α : K := -(ιK (C c₂)) / (ιK (C c₁))
  have hc₁K : ιK (C c₁) ≠ 0 := by
    intro h0
    have h0' : ιK (C c₁) = ιK 0 := by simpa using h0
    have hC : C c₁ = (0 : R) := IsFractionRing.injective R K h0'
    exact hc₁ (by simpa using congrArg constantCoeff hC)
  have hc₂K : ιK (C c₂) ≠ 0 := by
    intro h0
    have h0' : ιK (C c₂) = ιK 0 := by simpa using h0
    have hC : C c₂ = (0 : R) := IsFractionRing.injective R K h0'
    exact hc₂ (by simpa using congrArg constantCoeff hC)
  have hα : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc₂K) hc₁K
  have hP_dvd : (Polynomial.X - Polynomial.C α) ^ d ∣ P := by
    have hlin : dehom (C (C c₁) * X true + C (C c₂) * X false) =
        Polynomial.C (ιK (C c₁)) * (Polynomial.X - Polynomial.C α) := by
      simp only [dehom, map_add, map_mul, coe_eval₂Hom, eval₂_C, eval₂_X, RingHom.comp_apply,
        ite_true, α]
      rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ hc₁K, map_neg, sub_neg_eq_add]
      simp
    refine ⟨Polynomial.C (ιK (C c₁)) ^ d * dehom (homogeneousComponent dq q'), ?_⟩
    simp only [P, fTop, htop_f', map_mul, map_pow, hlin, mul_pow]
    ring
  have : CharZero K := ⟨fun m n h ↦ Nat.cast_injective (R := R)
    (IsFractionRing.injective R K (by simpa using h))⟩
  have hP_card : d + 1 ≤ P.support.card := univariate_card_support_ge_of_pow_dvd hα d P hP_ne hP_dvd
  have hP_le_f' : P.support.card ≤ f'.support.card := by
    let emb : ℕ → (Bool →₀ ℕ) := fun j ↦ Finsupp.single true j + Finsupp.single false (d + dq - j)
    have hinj : Function.Injective emb := by
      intro j₁ j₂ h
      have := Finsupp.ext_iff.mp h true
      simpa [emb] using this
    have hsub : P.support.image emb ⊆ f'.support := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      rw [Polynomial.mem_support_iff] at hj
      have hjle : j ≤ d + dq := by
        by_contra hgt
        push Not at hgt
        have hdegP : P.natDegree ≤ d + dq := by
          rw [show P = dehom fTop from rfl, fTop.as_sum, map_sum]
          refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
          have hdegk : k true + k false = d + dq := by
            have h1 := homogeneousComponent_isHomogeneous (d + dq) f' (mem_support_iff.mp hk)
            rw [weight_one_eq_degree, Finsupp.degree_apply] at h1
            rw [Finset.sum_subset (Finset.subset_univ k.support)
              (fun b _ hb ↦ Finsupp.notMem_support_iff.mp hb), Fintype.sum_bool] at h1
            exact h1
          have hdehom_mon : dehom (monomial k (fTop.coeff k)) =
              Polynomial.C (ιK (fTop.coeff k)) * Polynomial.X ^ (k true) := by
            rw [monomial_eq, map_mul, show dehom (C (fTop.coeff k)) =
              Polynomial.C (ιK (fTop.coeff k)) from
              eval₂_C _ _ _,
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
            simp [dehom]
          dsimp only [Function.comp_def]
          rw [hdehom_mon]
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
        exact hj (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
      have hcoeff := hdehom_coeff fTop (d + dq) (homogeneousComponent_isHomogeneous (d + dq) f')
        j hjle
      rw [show dehom fTop = P from rfl] at hcoeff
      have hfTop_ne_m : fTop.coeff (emb j) ≠ 0 := by
        intro h0; rw [h0, map_zero] at hcoeff; exact hj hcoeff
      rw [show fTop = homogeneousComponent (d + dq) f' from rfl,
        coeff_homogeneousComponent] at hfTop_ne_m
      split_ifs at hfTop_ne_m
      · exact mem_support_iff.mpr hfTop_ne_m
      · exact absurd rfl hfTop_ne_m
    calc P.support.card = (P.support.image emb).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ f'.support.card := Finset.card_le_card hsub
  have hf'_le_f : f'.support.card ≤ sparsity f := by
    have h1 : f'.support.card ≤ (rename e f).support.card := by
      have hsum_eq : f' = sumAlgEquiv F Bool τ (rename e f) := rfl
      rw [hsum_eq]
      let proj : (Bool ⊕ τ →₀ ℕ) → (Bool →₀ ℕ) :=
        fun k ↦ Finsupp.comapDomain Sum.inl k Sum.inl_injective.injOn
      have hmon : ∀ (k : Bool ⊕ τ →₀ ℕ) (a : F),
          sumAlgEquiv F Bool τ (monomial k a) =
            monomial (proj k)
              (monomial (Finsupp.comapDomain Sum.inr k Sum.inr_injective.injOn) a) := by
        intro k a
        induction k using Finsupp.induction with
        | zero =>
          simp [proj, Finsupp.comapDomain_zero]
        | single_add x n k hxk hn ih =>
          rw [show monomial (Finsupp.single x n + k) a =
              monomial (Finsupp.single x n) 1 * monomial k a by
            rw [monomial_mul_monomial, one_mul], map_mul, ih]
          have hsingle : sumAlgEquiv F Bool τ (monomial (Finsupp.single x n) 1) =
              monomial (proj (Finsupp.single x n))
                (monomial (Finsupp.comapDomain Sum.inr (Finsupp.single x n) Sum.inr_injective.injOn)
                  1) := by
            rw [X_pow_eq_monomial.symm, map_pow]
            cases x with
            | inl b =>
              have hl : proj (Finsupp.single (Sum.inl b) n) = Finsupp.single b n := by
                ext b'; simp [proj, Finsupp.single_apply]
              have hr : Finsupp.comapDomain (Sum.inr : τ → Bool ⊕ τ) (Finsupp.single (Sum.inl b) n)
                  Sum.inr_injective.injOn = 0 := by
                ext w; simp
              rw [hl, hr, show sumAlgEquiv F Bool τ (X (Sum.inl b)) = X b from
                sumRingEquiv_X_inl F Bool τ b, X_pow_eq_monomial,
                show (monomial (0 : τ →₀ ℕ) (1 : F) : R) = 1 from rfl]
            | inr w =>
              have hl : proj (Finsupp.single (Sum.inr w) n) = 0 := by
                ext b'; simp [proj]
              have hr : Finsupp.comapDomain (Sum.inr : τ → Bool ⊕ τ) (Finsupp.single (Sum.inr w) n)
                  Sum.inr_injective.injOn = Finsupp.single w n := by
                ext w'; simp [Finsupp.single_apply]
              rw [hl, hr, show sumAlgEquiv F Bool τ (X (Sum.inr w)) = C (X w) from
                sumRingEquiv_X_inr F Bool τ w, ← map_pow, X_pow_eq_monomial, C_apply]
          rw [hsingle, monomial_mul_monomial, monomial_mul_monomial, one_mul]
          have hl_add : proj (Finsupp.single x n) + proj k = proj (Finsupp.single x n + k) := by
            ext b; simp [proj]
          have hr_add : Finsupp.comapDomain Sum.inr (Finsupp.single x n) Sum.inr_injective.injOn +
              Finsupp.comapDomain Sum.inr k Sum.inr_injective.injOn =
              Finsupp.comapDomain Sum.inr (Finsupp.single x n + k) Sum.inr_injective.injOn := by
            ext w; simp [Finsupp.comapDomain_apply]
          rw [hl_add, hr_add]
      have hsub :
          (sumAlgEquiv F Bool τ (rename e f)).support ⊆ (rename e f).support.image proj := by
        intro m hm
        rw [mem_support_iff, (rename e f).as_sum, map_sum, coeff_sum] at hm
        obtain ⟨k, hk, hmk⟩ : ∃ k ∈ (rename e f).support,
            (sumAlgEquiv F Bool τ (monomial k ((rename e f).coeff k))).coeff m ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hm (Finset.sum_eq_zero hall)
        rw [hmon, coeff_monomial] at hmk
        split_ifs at hmk with heq
        · exact Finset.mem_image.mpr ⟨k, hk, heq⟩
        · exact absurd rfl hmk
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    calc f'.support.card ≤ (rename e f).support.card := h1
      _ = sparsity f := sparsity_rename_equiv e f
  exact hP_card.trans (hP_le_f'.trans hf'_le_f)

end Claim25

/-! ### Claim 26: Support Lower Bound for Powers of Products of Linearly Independent Linear Forms -/

section Claim26

/-- Condition under which Claim 26 holds for support threshold `σ` and exponent `d`:
`char(F) = 0`, or `char(F) = p > d`, or `char(F) = p > σ` and `d = p ^ k - 1`. -/
@[expose] def SupportCharCond (F : Type*) [Field F] (σ d : ℕ) : Prop :=
  ringChar F = 0 ∨ d < ringChar F ∨ (σ < ringChar F ∧ ∃ k : ℕ, d = ringChar F ^ k - 1)

variable {V F : Type*} [Field F]

/-- List of variable indices corresponding to a multi-index `β : Fin r →₀ ℕ`. -/
private noncomputable def multiIndexList {r : ℕ} (β : Fin r →₀ ℕ) : List (Fin r) :=
  (List.ofFn fun i : Fin r ↦ List.replicate (β i) i).flatten

/-- Apply a differential operator polynomial `P(∂₀, ..., ∂_{r-1})` to
`Q ∈ MvPolynomial (Fin r) F`. -/
private noncomputable def applyDiffOp {r : ℕ} (P Q : MvPolynomial (Fin r) F) :
    MvPolynomial (Fin r) F :=
  ∑ β ∈ P.support, C (P.coeff β) * (multiIndexList β).foldr (fun i acc ↦ pderiv i acc) Q

private theorem foldr_pderiv_add {σ R : Type*} [CommSemiring R] (l : List σ)
    (p q : MvPolynomial σ R) :
    l.foldr (fun i acc ↦ pderiv i acc) (p + q) =
      l.foldr (fun i acc ↦ pderiv i acc) p + l.foldr (fun i acc ↦ pderiv i acc) q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, map_add]

private theorem foldr_pderiv_C_mul {σ R : Type*} [CommSemiring R] (l : List σ) (c : R)
    (p : MvPolynomial σ R) :
    l.foldr (fun i acc ↦ pderiv i acc) (C c * p) =
      C c * l.foldr (fun i acc ↦ pderiv i acc) p := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem foldr_pderiv_zero {σ R : Type*} [CommSemiring R] (l : List σ) :
    l.foldr (fun i acc ↦ pderiv i acc) (0 : MvPolynomial σ R) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem foldr_pderiv_sum {σ R ι : Type*} [CommSemiring R] (l : List σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    l.foldr (fun i acc ↦ pderiv i acc) (∑ k ∈ s, f k) =
      ∑ k ∈ s, l.foldr (fun i acc ↦ pderiv i acc) (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [foldr_pderiv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, foldr_pderiv_add, ih]

private theorem foldr_pderiv_append {σ R : Type*} [CommSemiring R] (l₁ l₂ : List σ)
    (p : MvPolynomial σ R) :
    (l₁ ++ l₂).foldr (fun i acc ↦ pderiv i acc) p =
      l₁.foldr (fun i acc ↦ pderiv i acc) (l₂.foldr (fun i acc ↦ pderiv i acc) p) := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih => simp [ih]

private theorem pderiv_foldr_comm {σ R : Type*} [CommSemiring R] (v : σ) (l : List σ)
    (p : MvPolynomial σ R) :
    pderiv v (l.foldr (fun i acc ↦ pderiv i acc) p) =
      l.foldr (fun i acc ↦ pderiv i acc) (pderiv v p) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons]; rw [pderiv_comm, ih]

private theorem foldr_pderiv_perm {σ R : Type*} [CommSemiring R] {l₁ l₂ : List σ}
    (h : l₁.Perm l₂) (p : MvPolynomial σ R) :
    l₁.foldr (fun i acc ↦ pderiv i acc) p = l₂.foldr (fun i acc ↦ pderiv i acc) p := by
  induction h generalizing p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [pderiv_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ p).trans (ih₂ p)

private theorem count_multiIndexList {r : ℕ} (γ : Fin r →₀ ℕ) (j : Fin r) :
    (multiIndexList γ).count j = γ j := by
  simp only [multiIndexList, List.count_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [List.count_replicate]; simp [hij]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem multiIndexList_add_perm {r : ℕ} (α β : Fin r →₀ ℕ) :
    (multiIndexList (α + β)).Perm (multiIndexList α ++ multiIndexList β) := by
  rw [List.perm_iff_count]
  intro j
  rw [List.count_append, count_multiIndexList, count_multiIndexList, count_multiIndexList,
    Finsupp.add_apply]

private theorem applyDiffOp_C_mul_X {r : ℕ} (c : F) (i : Fin r) (Q : MvPolynomial (Fin r) F) :
    applyDiffOp (C c * X i) Q = C c * pderiv i Q := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [applyDiffOp]
  · have hmon : (C c * X i : MvPolynomial (Fin r) F) = monomial (Finsupp.single i 1) c := by
      rw [X, C_mul_monomial, mul_one]
    simp only [applyDiffOp, hmon, support_monomial, hc, ↓reduceIte, Finset.sum_singleton,
      coeff_monomial]
    congr 1
    have hperm : (multiIndexList (Finsupp.single i 1)).Perm [i] := by
      rw [List.perm_iff_count]
      intro j
      rw [count_multiIndexList, Finsupp.single_apply, List.count_singleton]
      by_cases h : i = j
      · subst h; simp
      · simp [h, beq_iff_eq]
    exact foldr_pderiv_perm hperm Q

private theorem applyDiffOp_add {r : ℕ} (P₁ P₂ Q : MvPolynomial (Fin r) F) :
    applyDiffOp (P₁ + P₂) Q = applyDiffOp P₁ Q + applyDiffOp P₂ Q := by
  classical
  have hsub : (P₁ + P₂).support ⊆ P₁.support ∪ P₂.support := support_add
  have h1 : ∀ P : MvPolynomial (Fin r) F, ∀ s : Finset (Fin r →₀ ℕ), P.support ⊆ s →
      applyDiffOp P Q = ∑ β ∈ s, C (P.coeff β) *
        (multiIndexList β).foldr (fun i acc ↦ pderiv i acc) Q := by
    intro P s hs
    unfold applyDiffOp
    exact (Finset.sum_subset hs fun β _ hβ ↦ by
      rw [not_not.mp (mem_support_iff.not.mp hβ), map_zero, zero_mul])
  rw [h1 (P₁ + P₂) (P₁.support ∪ P₂.support) hsub,
    h1 P₁ (P₁.support ∪ P₂.support) Finset.subset_union_left,
    h1 P₂ (P₁.support ∪ P₂.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show (P₁ + P₂).coeff β = P₁.coeff β + P₂.coeff β from rfl, map_add, add_mul]

private theorem applyDiffOp_one {r : ℕ} (Q : MvPolynomial (Fin r) F) :
    applyDiffOp (1 : MvPolynomial (Fin r) F) Q = Q := by
  classical
  have h1 : (1 : MvPolynomial (Fin r) F) = monomial 0 1 := rfl
  have hnil : multiIndexList (0 : Fin r →₀ ℕ) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro j hj
    have hc : (multiIndexList (0 : Fin r →₀ ℕ)).count j = 0 := by
      rw [count_multiIndexList]; rfl
    exact absurd (List.count_pos_iff.mpr hj) (by omega)
  conv_lhs => rw [applyDiffOp, h1]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton,
    coeff_monomial, map_one, hnil, List.foldr_nil, one_mul]

private theorem applyDiffOp_mul {r : ℕ} (P₁ P₂ Q : MvPolynomial (Fin r) F) :
    applyDiffOp (P₁ * P₂) Q = applyDiffOp P₁ (applyDiffOp P₂ Q) := by
  classical
  have hmon : ∀ (α β : Fin r →₀ ℕ) (a b : F),
      applyDiffOp (monomial α a * monomial β b) Q =
        applyDiffOp (monomial α a) (applyDiffOp (monomial β b) Q) := by
    intro α β a b
    by_cases ha : a = 0
    · subst ha; simp [applyDiffOp]
    by_cases hb : b = 0
    · subst hb; simp [applyDiffOp, foldr_pderiv_zero]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    rw [monomial_mul_monomial]
    simp only [applyDiffOp, support_monomial, ha, hb, hab, ↓reduceIte,
      Finset.sum_singleton, coeff_monomial]
    rw [foldr_pderiv_C_mul, ← mul_assoc, ← map_mul]
    congr 1
    rw [← foldr_pderiv_append]
    exact foldr_pderiv_perm (multiIndexList_add_perm α β) Q
  have hadd_Q : ∀ (P Q₁ Q₂ : MvPolynomial (Fin r) F),
      applyDiffOp P (Q₁ + Q₂) = applyDiffOp P Q₁ + applyDiffOp P Q₂ := by
    intro P Q₁ Q₂
    simp only [applyDiffOp, foldr_pderiv_add, mul_add, Finset.sum_add_distrib]
  have hsum_Q : ∀ (P : MvPolynomial (Fin r) F) (s : Finset (Fin r →₀ ℕ))
      (f : (Fin r →₀ ℕ) → MvPolynomial (Fin r) F),
      applyDiffOp P (∑ k ∈ s, f k) = ∑ k ∈ s, applyDiffOp P (f k) := by
    intro P s f
    induction s using Finset.induction_on with
    | empty => simp [applyDiffOp, foldr_pderiv_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_Q, ih]
  have hsum_P : ∀ (s : Finset (Fin r →₀ ℕ)) (f : (Fin r →₀ ℕ) → MvPolynomial (Fin r) F)
      (Q : MvPolynomial (Fin r) F),
      applyDiffOp (∑ k ∈ s, f k) Q = ∑ k ∈ s, applyDiffOp (f k) Q := by
    intro s f Q
    induction s using Finset.induction_on with
    | empty => simp [applyDiffOp]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, applyDiffOp_add, ih]
  conv_lhs => rw [P₁.as_sum, P₂.as_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [hsum_P]
  conv_rhs => rw [P₁.as_sum, P₂.as_sum, hsum_P]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hsum_P, hsum_P, hsum_Q]
  refine Finset.sum_congr rfl fun β _ ↦ hmon α β _ _

private theorem foldr_pderiv_monomial_one {r : ℕ} (β d : Fin r →₀ ℕ) :
    (multiIndexList β).foldr (fun i acc ↦ pderiv i acc) (monomial d (1 : F)) =
      if β ≤ d then
        monomial (d - β) (∏ i : Fin r, ((Nat.descFactorial (d i) (β i) : ℕ) : F))
      else 0 := by
  classical
  have hstep : ∀ (l : List (Fin r)) (e : Fin r →₀ ℕ),
      l.foldr (fun i acc ↦ pderiv i acc) (monomial e (1 : F)) =
        if ∀ i, l.count i ≤ e i then
          monomial (e - Finsupp.onFinset Finset.univ (fun i ↦ l.count i) (by simp))
            (∏ i : Fin r, ((Nat.descFactorial (e i) (l.count i) : ℕ) : F))
        else 0 := by
    intro l
    induction l with
    | nil =>
      intro e
      have h0 : Finsupp.onFinset Finset.univ (fun _ : Fin r ↦ 0) (by simp) = 0 := by ext; simp
      simp [h0]
    | cons a l ih =>
      intro e
      simp only [List.foldr_cons, ih e]
      split_ifs with h1 h2 h2
      · rw [pderiv_monomial]
        have hlt : l.count a < e a := by
          have := h2 a; simp only [List.count_cons_self] at this; omega
        have hsub : e - Finsupp.onFinset Finset.univ (fun i ↦ l.count i) (by simp) -
            Finsupp.single a 1 =
            e - Finsupp.onFinset Finset.univ (fun i ↦ (a :: l).count i) (by simp) := by
          ext i
          simp only [Finsupp.tsub_apply, Finsupp.onFinset_apply, Finsupp.single_apply]
          by_cases hi : i = a
          · subst hi; simp [List.count_cons_self]; omega
          · simp [Ne.symm hi]
        rw [hsub]
        congr 1
        have hval : ((e - Finsupp.onFinset Finset.univ (fun i ↦ l.count i) (by simp)) a : F) =
            ((e a - l.count a : ℕ) : F) := by simp
        rw [hval, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        rw [mul_comm _ ((e a - l.count a : ℕ) : F), ← mul_assoc]
        congr 1
        · rw [List.count_cons_self, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ a := (Finset.mem_erase.mp hi).1
          simp [Ne.symm hne]
      · push Not at h2
        rcases h2 with ⟨i, hi⟩
        have h1i := h1 i
        by_cases hia : i = a
        · subst hia
          rw [List.count_cons_self] at hi
          have heq : e i = l.count i := by omega
          rw [pderiv_monomial]
          simp [heq]
        · rw [List.count_cons_of_ne (Ne.symm hia)] at hi; omega
      · exfalso
        apply h1
        intro i
        have := h2 i
        by_cases hia : i = a
        · subst hia; rw [List.count_cons_self] at this; omega
        · rwa [List.count_cons_of_ne (Ne.symm hia)] at this
      · simp
  rw [hstep (multiIndexList β) d]
  simp_rw [count_multiIndexList]
  have hβ_eq : Finsupp.onFinset Finset.univ (fun i ↦ β i) (by simp) = β := by ext i; simp
  by_cases h1 : β ≤ d
  · have hp : ∀ i, β i ≤ d i := h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, hβ_eq]
  · have hn : ¬ ∀ i, β i ≤ d i := h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, ite_eq_right_iff.mpr fun h ↦ absurd h h1]

private theorem length_le_polySupport_of_foldr_pderiv_ne_zero {σ R : Type*} [CommSemiring R]
    {l : List σ} (hnd : l.Nodup) {g : MvPolynomial σ R}
    (hne : l.foldr (fun v acc ↦ pderiv v acc) g ≠ 0) :
    l.length ≤ polySupport g := by
  classical
  have hmon : ∀ (l' : List σ), l'.Nodup → ∀ (m : σ →₀ ℕ) (a : R),
      l'.foldr (fun v acc ↦ pderiv v acc) (monomial m a) ≠ 0 → ∀ v ∈ l', 1 ≤ m v := by
    intro l'
    induction l' with
    | nil => intro _ m a _ v hv; simp at hv
    | cons u vs ih =>
      intro hnd' m a hne_m v hv
      simp only [List.foldr_cons] at hne_m
      have hnd'' := List.nodup_cons.mp hnd'
      rcases List.mem_cons.mp hv with rfl | hv'
      · by_contra hlt
        have hm0 : m v = 0 := by omega
        have h0 : pderiv v (vs.foldr (fun w acc ↦ pderiv w acc) (monomial m a)) = 0 := by
          rw [pderiv_foldr_comm, pderiv_monomial, hm0, Nat.cast_zero, mul_zero, monomial_zero,
            foldr_pderiv_zero]
        exact hne_m h0
      · have hne_vs : vs.foldr (fun w acc ↦ pderiv w acc) (monomial m a) ≠ 0 := by
          intro h0; rw [h0, map_zero] at hne_m; exact hne_m rfl
        exact ih hnd''.2 m a hne_vs v hv'
  obtain ⟨m, hm, hne_m⟩ : ∃ m ∈ g.support,
      l.foldr (fun v acc ↦ pderiv v acc) (monomial m (g.coeff m)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [g.as_sum, foldr_pderiv_sum]
    exact Finset.sum_eq_zero hall
  have hsub : l.toFinset ⊆ m.support := by
    intro v hv
    rw [List.mem_toFinset] at hv
    have := hmon l hnd m (g.coeff m) hne_m v hv
    exact Finsupp.mem_support_iff.mpr (by omega)
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ m.support.card := Finset.card_le_card hsub
    _ ≤ polySupport g := Finset.le_sup (f := fun e : σ →₀ ℕ ↦ e.support.card) hm

/-- Claim 26: Let `ℓ : Fin r → MvPolynomial V F` be linearly independent linear forms over `F`
whose union of variables has cardinality at least `σ`. If `σ ≤ d` and `SupportCharCond F σ d`
holds, then `polySupport ((∏ i, ℓ i) ^ d) ≥ σ`. -/
theorem polySupport_prod_linearForm_pow_ge [DecidableEq V] {r σ d : ℕ}
    (ℓ : Fin r → MvPolynomial V F) (hlin : ∀ i, IsLinearForm (ℓ i))
    (hind : LinearIndependent F ℓ)
    (hvars : σ ≤ (Finset.univ.biUnion fun i ↦ (ℓ i).vars).card)
    (hd : σ ≤ d) (hchar : SupportCharCond F σ d) :
    σ ≤ polySupport ((∏ i : Fin r, ℓ i) ^ d) := by
  classical
  by_cases hσ0 : σ = 0
  · omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hvars
  let vs : List V := S.toList
  have hvs_len : vs.length = σ := by rw [Finset.length_toList, hScard]
  have hvs_nd : vs.Nodup := S.nodup_toList
  let Φ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial V F := aeval ℓ
  -- Step 1: `Φ` is injective via a linear left inverse on `V →₀ F`.
  have hΦ_inj : Function.Injective Φ := by
    let coeffVec : Fin r → (V →₀ F) := fun i ↦
      Finsupp.onFinset (ℓ i).vars (fun v ↦ (ℓ i).coeff (Finsupp.single v 1)) fun v hv ↦ by
        obtain ⟨hsum, _⟩ := isLinearForm_eq_sum_vars (hlin i)
        by_contra hnv
        apply hv
        rw [hsum, coeff_sum]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        rw [coeff_C_mul, coeff_X]
        have hne : Finsupp.single w 1 ≠ Finsupp.single v 1 := by
          intro h
          exact hnv (((Finsupp.single_left_inj one_ne_zero).mp h) ▸ hw)
        simp [hne]
    have hcoeff_ind : LinearIndependent F coeffVec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hℓg : ∑ i : Fin r, g i • ℓ i = 0 := by
        ext m
        rw [show (0 : MvPolynomial V F).coeff m = 0 from rfl, coeff_sum]
        have hlin_sum : (∑ i : Fin r, g i • ℓ i).IsHomogeneous 1 :=
          IsHomogeneous.sum _ _ _ fun i _ ↦ by
            simpa [smul_eq_C_mul] using isHomogeneous_C_mul (hlin i) (g i)
        by_cases hm : Finsupp.degree m = 1
        · obtain ⟨v, rfl⟩ : ∃ v, m = Finsupp.single v 1 := by
            rw [Finsupp.degree_apply] at hm
            obtain ⟨v, hv⟩ : m.support.Nonempty := by
              by_contra he
              rw [Finset.not_nonempty_iff_eq_empty] at he
              simp [he] at hm
            have hmv : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hle : m v ≤ ∑ x ∈ m.support, m x :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
            refine ⟨v, Finsupp.ext fun w ↦ ?_⟩
            rw [Finsupp.single_apply]
            split_ifs with hw
            · subst hw; omega
            · by_contra hne
              have hw' : w ∈ m.support := Finsupp.mem_support_iff.mpr hne
              have := Finset.add_le_sum (f := fun k ↦ m k) (fun _ _ ↦ Nat.zero_le _) hv hw' hw
              have hmw : 1 ≤ m w := Nat.pos_of_ne_zero hne
              omega
          have hfinset_sum_v : ∀ (s : Finset (Fin r)) (h : Fin r → (V →₀ F)) (w : V),
              (∑ i ∈ s, h i) w = ∑ i ∈ s, h i w := by
            intro s h w
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
          have hgv := Finsupp.ext_iff.mp hg v
          rw [hfinset_sum_v] at hgv
          simpa [coeff_smul, smul_eq_mul, coeffVec] using hgv
        · rw [← coeff_sum]
          by_contra hne
          have hdeg := hlin_sum hne
          rw [weight_one_eq_degree] at hdeg
          exact hm hdeg
      exact Fintype.linearIndependent_iff.mp hind g hℓg
    have hinj_lc : Function.Injective (Finsupp.linearCombination F coeffVec) := hcoeff_ind
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
      (Finsupp.linearCombination F coeffVec) (LinearMap.ker_eq_bot.mpr hinj_lc)
    let Ψ : MvPolynomial V F →ₐ[F] MvPolynomial (Fin r) F :=
      aeval fun v ↦ ∑ j : Fin r, C (L (Finsupp.single v 1) j) * X j
    refine Function.LeftInverse.injective (g := Ψ) fun Q ↦ ?_
    have hcomp : Ψ.comp Φ = AlgHom.id F (MvPolynomial (Fin r) F) := by
      apply algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ, aeval_X]
      obtain ⟨hsum, _⟩ := isLinearForm_eq_sum_vars (hlin i)
      conv_lhs => rw [hsum, map_sum]
      have h1 : ∑ v ∈ (ℓ i).vars, Ψ (C ((ℓ i).coeff (Finsupp.single v 1)) * X v) =
          ∑ j : Fin r, C (L (coeffVec i) j) * X j := by
        simp only [map_mul, algHom_C, algebraMap_eq, Ψ, aeval_X, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        have hvars_sum_w : ∀ (s : Finset V) (h : V → (V →₀ F)) (w : V),
            (∑ v ∈ s, h v) w = ∑ v ∈ s, h v w := by
          intro s h w
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
        have hfinset_sum_j : ∀ (s : Finset V) (h : V → (Fin r →₀ F)) (k : Fin r),
            (∑ v ∈ s, h v) k = ∑ v ∈ s, h v k := by
          intro s h k
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
        have hvec : coeffVec i =
            ∑ v ∈ (ℓ i).vars, (ℓ i).coeff (Finsupp.single v 1) • Finsupp.single v 1 := by
          ext w
          rw [hvars_sum_w]
          simp only [coeffVec, Finsupp.onFinset_apply, Finsupp.coe_smul, Pi.smul_apply,
            Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
          split_ifs with hw
          · rfl
          · by_contra hne
            have hmem : w ∈ (ℓ i).vars :=
              (mem_vars_iff_mem_support w).mpr ⟨Finsupp.single w 1, mem_support_iff.mpr hne,
                by simp⟩
            exact hw hmem
        rw [hvec, map_sum, hfinset_sum_j, map_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [h1]
      have hLi : L (coeffVec i) = Finsupp.single i 1 := by
        have := LinearMap.congr_fun hL (Finsupp.single i 1)
        simpa [Finsupp.linearCombination_single] using this
      rw [hLi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact AlgHom.congr_fun hcomp Q
  -- Step 2: Chain rule for `pderiv v (Φ Q)`.
  let Lform : V → MvPolynomial (Fin r) F := fun v ↦
    ∑ i : Fin r, C ((ℓ i).coeff (Finsupp.single v 1)) * X i
  have hchain : ∀ (v : V) (Q : MvPolynomial (Fin r) F),
      pderiv v (Φ Q) = Φ (applyDiffOp (Lform v) Q) := by
    intro v Q
    have hpderiv_ℓ : ∀ i : Fin r, pderiv v (ℓ i) = C ((ℓ i).coeff (Finsupp.single v 1)) := by
      intro i
      obtain ⟨hsum, _⟩ := isLinearForm_eq_sum_vars (hlin i)
      conv_lhs => rw [hsum, map_sum]
      have hterm : ∀ w ∈ (ℓ i).vars,
          pderiv v (C ((ℓ i).coeff (Finsupp.single w 1)) * X w) =
            if w = v then C ((ℓ i).coeff (Finsupp.single v 1)) else 0 := by
        intro w _
        rw [pderiv_C_mul, pderiv_X, Pi.single_apply]
        split_ifs with h
        · subst h; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hv
      · rfl
      · symm
        have h0 : (ℓ i).coeff (Finsupp.single v 1) = 0 := by
          by_contra hne
          exact hv ((mem_vars_iff_mem_support v).mpr
            ⟨Finsupp.single v 1, mem_support_iff.mpr hne, by simp⟩)
        simp [h0]
    have hLsum : applyDiffOp (Lform v) Q =
        ∑ i : Fin r, C ((ℓ i).coeff (Finsupp.single v 1)) * pderiv i Q := by
      have hsum_op : ∀ (s : Finset (Fin r)) (f : Fin r → MvPolynomial (Fin r) F),
          applyDiffOp (∑ i ∈ s, f i) Q = ∑ i ∈ s, applyDiffOp (f i) Q := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [applyDiffOp]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, applyDiffOp_add, ih]
      rw [show Lform v = ∑ i : Fin r, C ((ℓ i).coeff (Finsupp.single v 1)) * X i from rfl,
        hsum_op]
      exact Finset.sum_congr rfl fun i _ ↦ applyDiffOp_C_mul_X _ i Q
    rw [hLsum, map_sum]
    have hchain_gen : ∀ Q' : MvPolynomial (Fin r) F,
        pderiv v (Φ Q') = ∑ i : Fin r, Φ (C ((ℓ i).coeff (Finsupp.single v 1)) * pderiv i Q') := by
      intro Q'
      induction Q' using MvPolynomial.induction_on with
      | C a => simp [Φ]
      | add p q hp hq =>
        simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
      | mul_X p j hp =>
        simp only [map_mul, Derivation.leibniz, hp, Φ, aeval_X, hpderiv_ℓ, pderiv_X, smul_eq_mul,
          Pi.single_apply, map_add, algHom_C, algebraMap_eq, apply_ite (aeval ℓ), map_zero,
          mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        congr 1
        · exact mul_comm _ _
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    exact hchain_gen Q
  -- Step 3: Iterate the chain rule along `vs`.
  have hchain_list : ∀ (l : List V) (Q : MvPolynomial (Fin r) F),
      l.foldr (fun v acc ↦ pderiv v acc) (Φ Q) =
        Φ (applyDiffOp ((l.map Lform).prod) Q) := by
    intro l
    induction l with
    | nil => intro Q; simp [applyDiffOp_one]
    | cons v l ih =>
      intro Q
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih Q, hchain, applyDiffOp_mul]
  -- Step 4: `(vs.map Lform).prod ≠ 0` and apply it to `Q₀ = monomial (const d) 1`.
  let P : MvPolynomial (Fin r) F := (vs.map Lform).prod
  have hL_ne : ∀ v ∈ vs, Lform v ≠ 0 := by
    intro v hv
    have hv' : v ∈ S := Finset.mem_toList.mp hv
    have hvu : v ∈ Finset.univ.biUnion fun i ↦ (ℓ i).vars := hSsub hv'
    rcases Finset.mem_biUnion.mp hvu with ⟨i, _, hvi⟩
    obtain ⟨_, hcoeffs⟩ := isLinearForm_eq_sum_vars (hlin i)
    intro h0
    have h1 := congrArg (fun p : MvPolynomial (Fin r) F ↦ p.coeff (Finsupp.single i 1)) h0
    rw [show (0 : MvPolynomial (Fin r) F).coeff (Finsupp.single i 1) = 0 from rfl, coeff_sum] at h1
    rw [Finset.sum_eq_single i] at h1
    · simp only [coeff_C_mul, coeff_X, ↓reduceIte, mul_one] at h1
      exact hcoeffs v hvi h1
    · intro j _ hji
      rw [coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
      intro heq; exfalso; exact hji ((Finsupp.single_left_inj one_ne_zero).mp heq)
    · intro h; exact absurd (Finset.mem_univ i) h
  have hP_ne : P ≠ 0 := by
    refine List.prod_ne_zero ?_
    intro h0
    rcases List.mem_map.mp h0 with ⟨v, hv, hv0⟩
    exact hL_ne v hv hv0
  have hP_hom : P.IsHomogeneous σ := by
    rw [← hvs_len]
    have hgen : ∀ l : List V, (l.map Lform).prod.IsHomogeneous l.length := by
      intro l
      induction l with
      | nil => simp [isHomogeneous_one]
      | cons v l ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
        have hLv : (Lform v).IsHomogeneous 1 :=
          IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul (isHomogeneous_X F i) _
        exact hLv.mul ih
    exact hgen vs
  let dvec : Fin r →₀ ℕ := Finsupp.onFinset Finset.univ (fun _ ↦ d) (by simp)
  let Q₀ : MvPolynomial (Fin r) F := monomial dvec 1
  have hΦQ₀ : Φ Q₀ = (∏ i : Fin r, ℓ i) ^ d := by
    rw [show Q₀ = monomial dvec 1 from rfl, monomial_eq, C_1, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ by simp [Φ, dvec]
  -- Step 5: `applyDiffOp P Q₀ ≠ 0`.
  have hne_op : applyDiffOp P Q₀ ≠ 0 := by
    obtain ⟨β, hβ⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hP_ne)
    have hβ_sum : β.sum (fun _ e ↦ e) = σ := by
      have h1 := hP_hom (mem_support_iff.mp hβ)
      rw [weight_one_eq_degree, Finsupp.degree_apply] at h1
      exact h1
    have hβ_le : ∀ i : Fin r, β i ≤ σ := fun i ↦ by
      have : β i ≤ β.sum (fun _ e ↦ e) := by
        by_cases hi : i ∈ β.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      exact this.trans_eq hβ_sum
    have hβ_le_d : β ≤ dvec := fun i ↦ by
      simp only [dvec, Finsupp.onFinset_apply]
      exact (hβ_le i).trans hd
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin r) F ↦ p.coeff (dvec - β)) h0
    rw [show (0 : MvPolynomial (Fin r) F).coeff (dvec - β) =
      0 from rfl, applyDiffOp, coeff_sum] at hcoeff
    rw [Finset.sum_eq_single β] at hcoeff
    · rw [foldr_pderiv_monomial_one β dvec] at hcoeff
      simp only [hβ_le_d, ↓reduceIte, C_mul_monomial, coeff_monomial] at hcoeff
      have hdesc_ne : ∀ i : Fin r, ((Nat.descFactorial (dvec i) (β i) : ℕ) : F) ≠ 0 := by
        intro i
        have hbi : β i ≤ σ := hβ_le i
        have hbid : β i ≤ d := hbi.trans hd
        simp only [dvec, Finsupp.onFinset_apply]
        rcases hchar with h0 | hlt | ⟨hσlt, k, rfl⟩
        · have : CharP F 0 := h0 ▸ ringChar.charP F; have : CharZero F := CharP.charP_to_charZero F
          exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hbid).ne'
        · have hp_ne : ringChar F ≠ 0 := by omega
          have hp : (ringChar F).Prime :=
            (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hp_ne
          intro hzero
          have hdvd : ringChar F ∣ d.descFactorial (β i) :=
            (CharP.cast_eq_zero_iff F (ringChar F) _).mp hzero
          have hfac : d.descFactorial (β i) ∣ Nat.factorial d := by
            rw [← Nat.factorial_mul_descFactorial (by omega : β i ≤ d)]
            exact dvd_mul_left _ _
          exact (hp.dvd_factorial.not.mpr (by omega)) (hdvd.trans hfac)
        · have hp_ne : ringChar F ≠ 0 := by omega
          have hp : (ringChar F).Prime :=
            (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hp_ne
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            subst this; simp at hd; omega
          have hpdvd : ringChar F ∣ ringChar F ^ k := dvd_pow_self _ (by omega)
          intro hzero
          have hdvd : ringChar F ∣ (ringChar F ^ k - 1).descFactorial (β i) :=
            (CharP.cast_eq_zero_iff F (ringChar F) _).mp hzero
          have hdesc_prod : ∀ n k : ℕ, n.descFactorial k = ∏ u ∈ Finset.range k, (n - u) := by
            intro n k'
            induction k' with
            | zero => simp
            | succ k' ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]
          rw [hdesc_prod] at hdvd
          have hdvd_prod : ∀ (s : Finset ℕ) (g : ℕ → ℕ),
              ringChar F ∣ ∏ u ∈ s, g u → ∃ u ∈ s, ringChar F ∣ g u := by
            intro s g hpg
            induction s using Finset.induction_on with
            | empty =>
              rw [Finset.prod_empty] at hpg
              exact absurd (Nat.le_of_dvd Nat.one_pos hpg) (by have := hp.two_le; omega)
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha] at hpg
              rcases hp.dvd_mul.mp hpg with hpa | hps
              · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
              · rcases ih hps with ⟨u, hu, hpu⟩
                exact ⟨u, Finset.mem_insert_of_mem hu, hpu⟩
          rcases hdvd_prod (Finset.range (β i)) (fun u ↦ ringChar F ^ k - 1 - u) hdvd with
            ⟨u, hu, hpu⟩
          rw [Finset.mem_range] at hu
          have hpu' : ringChar F ∣ u + 1 := by
            have hdvd_sub : ∀ {a b c : ℕ}, a ∣ b → a ∣ c → c ≤ b → a ∣ b - c := by
              intro a b c hb hc _
              rcases hb with ⟨k₁, rfl⟩
              rcases hc with ⟨k₂, rfl⟩
              exact ⟨k₁ - k₂, by rw [Nat.mul_sub]⟩
            have := hdvd_sub hpdvd hpu (by omega)
            rwa [show ringChar F ^ k - (ringChar F ^ k - 1 - u) = u + 1 by omega] at this
          have hle_p := Nat.le_of_dvd (by omega) hpu'
          omega
      have hprod_ne : (∏ i : Fin r, ((Nat.descFactorial (dvec i) (β i) : ℕ) : F)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdesc_ne i
      exact mul_ne_zero (mem_support_iff.mp hβ) hprod_ne hcoeff
    · intro γ hγ hγβ
      rw [foldr_pderiv_monomial_one γ dvec]
      split_ifs with hγle
      · rw [C_mul_monomial, coeff_monomial, ite_eq_right_iff]
        intro heq
        exfalso
        apply hγβ
        ext i
        have h1 := Finsupp.ext_iff.mp heq i
        simp only [Finsupp.tsub_apply] at h1
        have hγi : γ i ≤ dvec i := hγle i
        have hβi : β i ≤ dvec i := hβ_le_d i
        omega
      · simp
    · intro hnb; exact absurd hβ hnb
  -- Step 6: Conclude `σ ≤ polySupport (Φ Q₀)`.
  have hderiv_ne : vs.foldr (fun v acc ↦ pderiv v acc) (Φ Q₀) ≠ 0 := by
    rw [hchain_list]
    intro h0
    exact hne_op (hΦ_inj (by rw [map_zero]; exact h0))
  rw [← hΦQ₀, ← hvs_len]
  exact length_le_polySupport_of_foldr_pderiv_ne_zero hvs_nd hderiv_ne

end Claim26

end Papers.lipics_icalp_2024_16
