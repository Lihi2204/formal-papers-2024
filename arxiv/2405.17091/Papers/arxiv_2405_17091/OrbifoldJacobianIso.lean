module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rarovskii, "Non-invertible
   quasihomogeneous singularities and their Landau-Ginzburg orbifolds", arXiv:2405.17091,
   https://arxiv.org/abs/2405.17091v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_17091.OrbifoldEquivalence
public import Papers.arxiv_2405_17091.OrbifoldJacobian
public import Papers.arxiv_2405_17091.OrbifoldJacobianHom

import Mathlib.Tactic.FinCases

/-!
# Explicit Isomorphism $\mathrm{Jac}(\bar{f}) \simeq_k \mathrm{Jac}(f, G)$

This module formalizes Proposition `\label{HHJ}` (`main.tex`, lines 1050--1096) of Anton Rarovskii,
*Non-invertible quasihomogeneous singularities and their Landau-Ginzburg orbifolds*
(`arXiv:2405.17091v2`, updated 2025-07-18), under standard Lean axioms, constructing the inverse
linear map, proving two-sided invertibility, bundling the $k$-algebra isomorphism, and specializing
to glued loop-with-branches potentials.

## Main declarations

- `orbifoldJacobianIso`, `orbifoldJacobianIso_X_of_ne`, `orbifoldJacobianIso_X_left`,
  `orbifoldJacobianIso_X_right`, `orbifoldJacobianIso_xiG_sq`: the $k$-algebra isomorphism
  $\mathrm{Jac}(\bar{f}) \simeq_k \mathrm{Jac}(f, G)$ together with its explicit evaluation on the
  coordinate generators and $\xi_g^2 = [x_{i_1}]^2$.
- `preGlued_z2_symm_and_disj`, `gluedPoly_orbifoldJacobianIso`, `example_glued_orbifoldJacobianIso`:
  specialization to the glued loop-with-branches potential `(preGluedPoly, gluedPoly)` and a
  four-variable non-trivial $\mathbb{C}$-singularity witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial

/-! ### Inverse map, bijectivity, and main isomorphism -/

section MainIsomorphism

variable {k : Type*} [Field k] [CharZero k] {n : ℕ}

private noncomputable def projEvenNo1 {i₁ : Fin n} (g : Fin n → k) :
    MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k where
  toFun p := evalZeroOn ({i₁} : Set (Fin n)) ((2 : k)⁻¹ • (p + rescale g p))
  map_add' p q := by simp [map_add, add_add_add_comm, smul_add]
  map_smul' r p := by simp [map_smul, smul_add, smul_comm r]

private lemma projEvenNo1_mem_even {i₀ i₁ : Fin n} (hi : i₀ < i₁) (p : MvPolynomial (Fin n) k) :
    let q := projEvenNo1 (i₁ := i₁) (z2Weights (k := k) i₀ i₁) p
    (∀ d ∈ q.support, Even (d i₀)) ∧ (∀ d ∈ q.support, d i₁ = 0) := by
  let g := z2Weights (k := k) i₀ i₁
  let avg := (2 : k)⁻¹ • (p + rescale g p)
  have havg_sym : rescale g avg = avg := by
    dsimp only [avg]
    rw [map_smul, map_add, rescale_rescale_of_mul_eq_one
      (fun j ↦ congr_fun (z2Weights_mul_self i₀ i₁) j), add_comm]
  have havg_even_sum : ∀ d ∈ avg.support, Even (d i₀ + d i₁) := by
    intro d hd
    have hcoeff : (rescale g avg).coeff d = avg.coeff d := by rw [havg_sym]
    rw [coeff_rescale] at hcoeff
    have hprod1 : (d.prod fun j m ↦ g j ^ m) = 1 :=
      mul_right_cancel₀ (mem_support_iff.mp hd) (hcoeff.trans (one_mul _).symm)
    have hprod_eq : (d.prod fun j m ↦ g j ^ m) = (-1 : k) ^ (d i₀ + d i₁) := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
          (Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_univ i₁⟩)]
      have hrest : ∏ x ∈ (Finset.univ.erase i₀).erase i₁, g x ^ d x = 1 :=
        Finset.prod_eq_one fun x hx ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
          simp [g, hx.1, hx.2]
      rw [hrest, mul_one, show g i₀ = -1 by simp [g], show g i₁ = -1 by simp [g], ← pow_add]
    rcases Nat.even_or_odd (d i₀ + d i₁) with he | ho
    · exact he
    · exfalso
      rw [hprod_eq, ho.neg_one_pow] at hprod1
      exact neg_one_ne_one_charZero hprod1
  have hno1 : ∀ d ∈ (evalZeroOn ({i₁} : Set (Fin n)) avg).support, d i₁ = 0 := by
    classical
    intro d hd
    change d ∈ (evalZeroOn ({i₁} : Set (Fin n)) avg).support at hd
    rw [avg.as_sum, map_sum] at hd
    obtain ⟨e, _, hde⟩ := Finset.mem_biUnion.mp (support_sum hd)
    by_cases he1 : e i₁ = 0
    · rw [evalZeroOn_monomial_of_forall_notMem _
        (fun j hj ↦ by rw [Set.mem_singleton_iff.mp hj]; exact he1)] at hde
      rw [Finset.mem_singleton.mp (support_monomial_subset hde)]; exact he1
    · rw [evalZeroOn_monomial_of_exists_mem _ ⟨i₁, Set.mem_singleton i₁, he1⟩, support_zero] at hde
      simp at hde
  refine ⟨fun d hd ↦ ?_, hno1⟩
  have hmem_avg : d ∈ avg.support := by
    classical
    change d ∈ (evalZeroOn ({i₁} : Set (Fin n)) avg).support at hd
    rw [avg.as_sum, map_sum] at hd
    obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.mp (support_sum hd)
    by_cases he1 : e i₁ = 0
    · rw [evalZeroOn_monomial_of_forall_notMem _
        (fun j hj ↦ by rw [Set.mem_singleton_iff.mp hj]; exact he1)] at hde
      rwa [Finset.mem_singleton.mp (support_monomial_subset hde)]
    · rw [evalZeroOn_monomial_of_exists_mem _ ⟨i₁, Set.mem_singleton i₁, he1⟩, support_zero] at hde
      simp at hde
  have hsum := havg_even_sum d hmem_avg
  rw [hno1 d hd, add_zero] at hsum
  exact hsum

omit [CharZero k] in
private lemma divX_of_odd {i₀ : Fin n} {p : MvPolynomial (Fin n) k}
    (hp : ∀ d ∈ p.support, Odd (d i₀)) :
    ∃ s : MvPolynomial (Fin n) k, p = X i₀ * s ∧ ∀ d ∈ s.support, Even (d i₀) := by
  classical
  refine ⟨∑ d ∈ p.support, monomial (d - Finsupp.single i₀ 1) (p.coeff d), ?_, fun e he ↦ ?_⟩
  · conv_lhs => rw [p.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨m, hm⟩ := hp d hd
    have hle : Finsupp.single i₀ 1 ≤ d := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [hm]
      · simp [Ne.symm hj]
    rw [show (X i₀ : MvPolynomial (Fin n) k) = monomial (Finsupp.single i₀ 1) 1 from rfl,
      monomial_mul_monomial, one_mul, add_comm (Finsupp.single i₀ 1), tsub_add_cancel_of_le hle]
  · obtain ⟨d, hd, hde⟩ := Finset.mem_biUnion.mp (support_sum he)
    rw [Finset.mem_singleton.mp (support_monomial_subset hde)]
    obtain ⟨m, hm⟩ := hp d hd
    exact ⟨m, by simp [hm]; omega⟩

private noncomputable def invPart1 {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    MilnorAlgebra (f₀ + X i₁ ^ 2) →ₗ[k] MilnorAlgebra (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) := by
  let f := f₀ + X i₁ ^ 2
  let fBar := halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀
  let g := z2Weights (k := k) i₀ i₁
  let mapRaw : MvPolynomial (Fin n) k →ₗ[k] MilnorAlgebra fBar :=
    (mkMilnor fBar).toLinearMap.comp
      ((halveEvenVar i₀).comp (projEvenNo1 (i₁ := i₁) g))
  have hno := support_noVar_of_pderiv_eq_zero hf₀_no
  have hev := support_even_of_rescale_single hf₀_even
  have hker : ∀ p ∈ RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) f, mapRaw p = 0 := by
    intro p hp
    rw [RingTheory.jacobianIdeal_def, Ideal.mem_span_range_iff_exists_fun] at hp
    obtain ⟨c, hp⟩ := hp
    rw [← hp, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change mkMilnor fBar (halveEvenVar i₀ (projEvenNo1 (i₁ := i₁) g
      (c j * pderiv j f))) = 0
    rw [RingTheory.mkMilnor_eq_zero_iff]
    let q := c j
    by_cases hj1 : j = i₁
    · subst hj1
      have hpd : pderiv j f = 2 * X j := by
        simp [f, hf₀_no]
      have hz : projEvenNo1 (i₁ := j) g (q * pderiv j f) = 0 := by
        simp only [projEvenNo1, LinearMap.coe_mk, AddHom.coe_mk, hpd, map_mul, map_ofNat,
          rescale_X, show g j = -1 by simp [g]]
        have hfac : q * (2 * X j) + rescale g q * (2 * (C (-1) * X j)) =
            2 * (q - rescale g q) * X j := by
          rw [map_neg, map_one]; ring
        rw [hfac, smul_eq_C_mul, ← mul_assoc, map_mul, evalZeroOn_X_of_mem (Set.mem_singleton j),
          mul_zero]
      rw [hz, map_zero]
      exact Ideal.zero_mem _
    · by_cases hj0 : j = i₀
      · subst hj0
        have hpd : pderiv j f = pderiv j f₀ := by
          simp [f, Pi.single_eq_of_ne (Ne.symm hj1)]
        have hpd_odd : rescale g (pderiv j f₀) = -pderiv j f₀ := by
          conv_lhs => rw [f₀.as_sum, map_sum, map_sum]
          conv_rhs => rw [f₀.as_sum, map_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [pderiv_monomial, rescale_monomial]
          obtain ⟨m, hm⟩ := hev d hd
          rcases m with _ | m
          · rw [show (0 : ℕ) + (0 : ℕ) = 0 from rfl] at hm
            simp [hm]
          · have hprodN1 : ((d - Finsupp.single j 1).prod fun l (a : ℕ) ↦ g l ^ a) = -1 := by
              rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
              have hrest : ∏ x ∈ Finset.univ.erase j,
                  g x ^ ((d - Finsupp.single j 1 : Fin n →₀ ℕ) x) = 1 :=
                Finset.prod_eq_one fun x hx ↦ by
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
                  by_cases hx1 : x = i₁
                  · subst hx1
                    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi.ne', Nat.sub_zero,
                      hno d hd, pow_zero]
                  · simp [g, hx, hx1]
              have hodd : Odd ((d - Finsupp.single j 1 : Fin n →₀ ℕ) j) :=
                ⟨m, by simp [hm]; omega⟩
              rw [hrest, mul_one, show g j = -1 by simp [g], hodd.neg_one_pow]
            rw [hprodN1, neg_one_mul, map_neg]
        have havg : projEvenNo1 (i₁ := i₁) g (q * pderiv j f) =
            evalZeroOn ({i₁} : Set (Fin n)) ((2 : k)⁻¹ • (q - rescale g q)) * pderiv j f₀ := by
          simp only [projEvenNo1, LinearMap.coe_mk, AddHom.coe_mk, hpd, map_mul, hpd_odd,
            mul_neg]
          have hfac : (2 : k)⁻¹ • (q * pderiv j f₀ + -(rescale g q * pderiv j f₀)) =
              ((2 : k)⁻¹ • (q - rescale g q)) * pderiv j f₀ := by
            rw [← sub_eq_add_neg, ← sub_mul, smul_mul_assoc]
          rw [hfac, map_mul]
          congr 1
          rw [f₀.as_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [pderiv_monomial]
          by_cases hd0 : d j = 0
          · simp [hd0]
          · exact evalZeroOn_monomial_of_forall_notMem _ fun l hl ↦ by
              rw [Set.mem_singleton_iff.mp hl, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi.ne',
                Nat.sub_zero]; exact hno d hd
        let r := evalZeroOn ({i₁} : Set (Fin n)) ((2 : k)⁻¹ • (q - rescale g q))
        have hr_odd : ∀ d ∈ r.support, Odd (d j) := by
          intro d hd
          have hsym : rescale g r = -r := by
            simp only [r]
            have hres_eval : rescale g (evalZeroOn ({i₁} : Set (Fin n))
                ((2 : k)⁻¹ • (q - rescale g q))) =
                evalZeroOn ({i₁} : Set (Fin n)) (rescale g ((2 : k)⁻¹ • (q - rescale g q))) := by
              rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
              congr 1; refine algHom_ext fun m ↦ ?_
              by_cases hm : m = i₁
              · subst hm
                rw [AlgHom.comp_apply, AlgHom.comp_apply,
                  evalZeroOn_X_of_mem (Set.mem_singleton m), map_zero, rescale_X, map_mul,
                  evalZeroOn_X_of_mem (Set.mem_singleton m), mul_zero]
              · rw [AlgHom.comp_apply, AlgHom.comp_apply,
                  evalZeroOn_X_of_notMem (Set.notMem_singleton_iff.mpr hm), rescale_X, map_mul,
                  evalZeroOn_X_of_notMem (Set.notMem_singleton_iff.mpr hm)]
                simp
            rw [hres_eval, map_smul, map_sub, rescale_rescale_of_mul_eq_one
              (fun l ↦ congr_fun (z2Weights_mul_self j i₁) l), ← neg_sub, smul_neg, map_neg]
          have hcoeff : (rescale g r).coeff d = -r.coeff d := by rw [hsym, coeff_neg]
          rw [coeff_rescale] at hcoeff
          have hprodN1 : (d.prod fun l a ↦ g l ^ a) = -1 := by
            have hmul : (d.prod fun l a ↦ g l ^ a) * r.coeff d = -1 * r.coeff d := by
              simpa using hcoeff
            exact mul_right_cancel₀ (mem_support_iff.mp hd) hmul
          have hr_no1 : d i₁ = 0 := by
            classical
            have hd' : d ∈ (evalZeroOn ({i₁} : Set (Fin n))
                ((2 : k)⁻¹ • (q - rescale g q))).support := hd
            rw [((2 : k)⁻¹ • (q - rescale g q)).as_sum, map_sum] at hd'
            obtain ⟨e, _, hde⟩ := Finset.mem_biUnion.mp (support_sum hd')
            by_cases he1 : e i₁ = 0
            · rw [evalZeroOn_monomial_of_forall_notMem _ (fun l hl ↦ by
                rw [Set.mem_singleton_iff.mp hl]; exact he1)] at hde
              rw [Finset.mem_singleton.mp (support_monomial_subset hde)]; exact he1
            · rw [evalZeroOn_monomial_of_exists_mem _ ⟨i₁, Set.mem_singleton i₁, he1⟩,
                support_zero] at hde
              simp at hde
          have hprod_eq : (d.prod fun l a ↦ g l ^ a) = (-1 : k) ^ d j := by
            rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            have hrest : ∏ x ∈ Finset.univ.erase j, g x ^ d x = 1 :=
              Finset.prod_eq_one fun x hx ↦ by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
                by_cases hx1 : x = i₁
                · subst hx1; rw [hr_no1, pow_zero]
                · simp [g, hx, hx1]
            rw [hrest, mul_one, show g j = -1 by simp [g]]
          rcases Nat.even_or_odd (d j) with he | ho
          · exfalso; rw [hprod_eq, he.neg_one_pow] at hprodN1
            have h2 : (2 : k) = 0 := by linear_combination hprodN1
            exact two_ne_zero h2
          · exact ho
        obtain ⟨s, hrs, hs_even⟩ := divX_of_odd hr_odd
        let A₀ := shklyarovHessianCoeff g f₀ j j
        have h2X : 2 * X j * A₀ = pderiv j f₀ :=
          two_mul_X_mul_shklyarovHessianCoeff_self g j (by simp [g]) hev
        have hA₀_even : ∀ d ∈ A₀.support, Even (d j) := by
          intro d hd
          classical
          rw [show A₀ = shklyarovHessianCoeff g f₀ j j from rfl, f₀.as_sum] at hd
          simp only [shklyarovHessianCoeff_sum] at hd
          obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.mp (support_sum hd)
          obtain ⟨m, hm⟩ := hev e he
          rw [shklyarovHessianCoeff_monomial_even g j (by simp [g]) e m (by omega)] at hde
          rw [Finset.mem_singleton.mp (support_monomial_subset hde)]
          rcases m with _ | m <;> [simp [hm]; exact ⟨m, by simp [hm]; omega⟩]
        have h2X2 : ∀ e ∈ (2 * X j ^ 2 : MvPolynomial (Fin n) k).support, Even (e j) := by
          classical
          intro e he
          rw [show (2 : MvPolynomial (Fin n) k) * X j ^ 2 = C 2 * X j ^ 2 from rfl,
            X_pow_eq_monomial, C_mul_monomial, mul_one, support_monomial,
            ite_eq_right_iff.mpr (fun h ↦ absurd h two_ne_zero), Finset.mem_singleton] at he
          rw [he, Finsupp.single_eq_same]; exact ⟨1, rfl⟩
        have hA_mul_even : ∀ d ∈ (2 * X j ^ 2 * A₀).support, Even (d j) := by
          classical
          intro d hd
          rw [(2 * X j ^ 2 : MvPolynomial (Fin n) k).as_sum, A₀.as_sum, Finset.sum_mul] at hd
          obtain ⟨e₁, he₁, hd₁⟩ := Finset.mem_biUnion.mp (support_sum hd)
          rw [Finset.mul_sum] at hd₁
          obtain ⟨e₂, he₂, hd₂⟩ := Finset.mem_biUnion.mp (support_sum hd₁)
          rw [monomial_mul_monomial] at hd₂
          rw [Finset.mem_singleton.mp (support_monomial_subset hd₂), Finsupp.add_apply]
          exact (h2X2 e₁ he₁).add (hA₀_even e₂ he₂)
        have hrew : projEvenNo1 (i₁ := i₁) g (q * pderiv j f) =
            s * (2 * X j ^ 2 * A₀) := by
          rw [havg]; change r * pderiv j f₀ = _; rw [hrs, ← h2X]; ring
        rw [hrew, halveEvenVar_mul_of_even hs_even hA_mul_even]
        have hhalve2 : halveEvenVar j (2 * X j ^ 2 * A₀) =
            2 * X j * pderiv j (halveEvenVar j f₀) := by
          rw [show (2 : MvPolynomial (Fin n) k) * X j ^ 2 * A₀ =
            (2 * X j ^ 2) * A₀ from rfl, halveEvenVar_mul_of_even h2X2 hA₀_even]
          rw [show (2 : MvPolynomial (Fin n) k) * X j ^ 2 = monomial (Finsupp.single j 2) 2 by
              rw [X_pow_eq_monomial, ← map_ofNat C 2, C_mul_monomial, mul_one],
            halveEvenVar_monomial]
          simp only [Finsupp.single_eq_same, Nat.mod_self, ↓reduceIte, Nat.reduceDiv]
          have hsub1 : Finsupp.single j 2 - Finsupp.single j 1 = Finsupp.single j 1 := by
            ext l; by_cases hl : l = j <;> simp [hl]
          rw [hsub1, show monomial (Finsupp.single j 1) (2 : k) = 2 * X j by
            rw [show (X j : MvPolynomial (Fin n) k) = monomial (Finsupp.single j 1) 1 from rfl,
              ← map_ofNat C 2, C_mul_monomial, mul_one],
            pderiv_halveEvenVar_self g (by simp [g]) hev, mul_assoc]
        rw [hhalve2]
        have hpdBar0 : pderiv j fBar = pderiv j (halveEvenVar j f₀) + X i₁ ^ 2 := by
          simp [fBar, pderiv_X_of_ne hi.ne']
        have hpdBar1 : pderiv i₁ fBar = 2 * X i₁ * X j := by
          have hpd0 : pderiv i₁ (halveEvenVar j f₀) = 0 := by
            have hno' := hasNoVar_halveEvenVar hi.ne' hno
            conv_lhs => rw [(halveEvenVar j f₀).as_sum, map_sum]
            refine Finset.sum_eq_zero fun d hd ↦ ?_
            rw [pderiv_monomial, hno' d hd, Nat.cast_zero, mul_zero, monomial_zero]
          simp only [fBar, map_add, hpd0, zero_add, pderiv_mul, pderiv_pow, pderiv_X_self,
            pderiv_X_of_ne hi.ne, mul_zero, add_zero]; ring
        have hmem_core : 2 * X j * pderiv j (halveEvenVar j f₀) =
            2 * X j * pderiv j fBar - X i₁ * pderiv i₁ fBar := by
          rw [hpdBar0, hpdBar1]; ring
        rw [hmem_core]
        refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _
          (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ fBar j))
          (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ fBar i₁)))
      · have hpd : pderiv j f = pderiv j f₀ := by
          simp [f, Pi.single_eq_of_ne (Ne.symm hj1)]
        have hpd_sym : rescale g (pderiv j f₀) = pderiv j f₀ := by
          conv_lhs => rw [(pderiv j f₀).as_sum, map_sum]
          conv_rhs => rw [(pderiv j f₀).as_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [rescale_monomial]
          have hprod1 : (d.prod fun l a ↦ g l ^ a) = 1 := by
            rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
            refine Finset.prod_eq_one fun l _ ↦ ?_
            by_cases hl0 : l = i₀
            · subst hl0
              rw [show g l = -1 by simp [g],
                (support_even_pderiv_of_ne hj0 hev d hd).neg_one_pow]
            · by_cases hl1 : l = i₁
              · subst hl1; simp [hasNoVar_pderiv (j := j) hno d hd]
              · simp [g, hl0, hl1]
          rw [hprod1, one_mul]
        have hno_pd := hasNoVar_pderiv (j := j) hno
        have havg : projEvenNo1 (i₁ := i₁) g (q * pderiv j f) =
            projEvenNo1 (i₁ := i₁) g q * pderiv j f₀ := by
          simp only [projEvenNo1, LinearMap.coe_mk, AddHom.coe_mk, hpd, map_mul, hpd_sym]
          rw [show (2 : k)⁻¹ • (q * pderiv j f₀ + rescale g q * pderiv j f₀) =
            ((2 : k)⁻¹ • (q + rescale g q)) * pderiv j f₀ by rw [← add_mul, smul_mul_assoc],
            map_mul]
          congr 1
          have hev_one : ∀ d ∈ (pderiv j f₀).support,
              evalZeroOn ({i₁} : Set (Fin n)) (monomial d ((pderiv j f₀).coeff d)) =
                monomial d ((pderiv j f₀).coeff d) := fun d hd ↦
            evalZeroOn_monomial_of_forall_notMem _ fun l hl ↦ by
              rw [Set.mem_singleton_iff.mp hl]; exact hno_pd d hd
          conv_lhs => rw [(pderiv j f₀).as_sum, map_sum, Finset.sum_congr rfl hev_one]
          exact ((pderiv j f₀).as_sum).symm
        have hev_left := (projEvenNo1_mem_even hi q).1
        have hev_right := support_even_pderiv_of_ne hj0 hev
        change halveEvenVar i₀ (projEvenNo1 (i₁ := i₁) g (q * pderiv j f)) ∈
          RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) fBar
        rw [havg, halveEvenVar_mul_of_even hev_left hev_right, ← pderiv_halveEvenVar_of_ne hj0 hev]
        have hpdBar : pderiv j (halveEvenVar i₀ f₀) = pderiv j fBar := by
          simp [fBar, Pi.single_eq_of_ne (Ne.symm hj0), Pi.single_eq_of_ne (Ne.symm hj1)]
        rw [hpdBar]
        exact Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ fBar j)
  exact RingTheory.liftMilnorLinear (MvPolynomial.pderiv (R := k)) f mapRaw hker

private lemma invPart1_mkMilnor {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) (p : MvPolynomial (Fin n) k) :
    invPart1 hi hf₀_no hf₀_even (mkMilnor (f₀ + X i₁ ^ 2) p) =
      mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀)
        (halveEvenVar i₀ (projEvenNo1 (i₁ := i₁) (z2Weights (k := k) i₀ i₁) p)) :=
  RingTheory.liftMilnorLinear_mkMilnor _ _ _ _ p

omit [CharZero k] in
private lemma halveEvenVar_sub_evalZeroOn_pair {i₀ i₁ : Fin n}
    {p : MvPolynomial (Fin n) k} (hp_ev : ∀ d ∈ p.support, Even (d i₀))
    (hp_no1 : ∀ d ∈ p.support, d i₁ = 0) :
    ∃ S : MvPolynomial (Fin n) k,
      halveEvenVar i₀ p - evalZeroOn ({i₀, i₁} : Set (Fin n)) p = S * X i₀ := by
  classical
  have hterm : ∀ d ∈ p.support, ∃ s : MvPolynomial (Fin n) k,
      halveEvenVar i₀ (monomial d (p.coeff d)) -
        evalZeroOn ({i₀, i₁} : Set (Fin n)) (monomial d (p.coeff d)) = s * X i₀ := by
    intro d hd
    obtain ⟨m, hm⟩ := hp_ev d hd
    have hmod : d i₀ % 2 = 0 := by omega
    rw [halveEvenVar_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
    rcases m with _ | m
    · have hd0 : d i₀ = 0 := by omega
      have hsub0 : d - Finsupp.single i₀ (d i₀ / 2) = d := by simp [hd0]
      have hnot : ∀ j ∈ ({i₀, i₁} : Set (Fin n)), d j = 0 := by
        rintro j (rfl | rfl)
        · exact hd0
        · exact hp_no1 d hd
      rw [hsub0, evalZeroOn_monomial_of_forall_notMem _ hnot, sub_self]
      exact ⟨0, by simp⟩
    · have hex : ∃ j ∈ ({i₀, i₁} : Set (Fin n)), d j ≠ 0 := ⟨i₀, by simp, by omega⟩
      rw [evalZeroOn_monomial_of_exists_mem _ hex, sub_zero]
      have hle : Finsupp.single i₀ 1 ≤ d - Finsupp.single i₀ (d i₀ / 2) := fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; simp; omega
        · simp [hj]
      refine ⟨monomial (d - Finsupp.single i₀ (d i₀ / 2) - Finsupp.single i₀ 1) (p.coeff d), ?_⟩
      rw [show (X i₀ : MvPolynomial (Fin n) k) = monomial (Finsupp.single i₀ 1) 1 from rfl,
        monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
  choose s hs using hterm
  refine ⟨∑ d ∈ p.support, if hd : d ∈ p.support then s d hd else 0, ?_⟩
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  split_ifs
  exact hs d hd

private noncomputable def invPart2 {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    MilnorAlgebra (fixedRestrict (z2Weights (k := k) i₀ i₁) (f₀ + X i₁ ^ 2)) →ₗ[k]
      MilnorAlgebra (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) := by
  let f := f₀ + X i₁ ^ 2
  let fBar := halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀
  let g := z2Weights (k := k) i₀ i₁
  let mapRaw : MvPolynomial (FixedVar g) k →ₗ[k] MilnorAlgebra fBar :=
    (mkMilnor fBar).toLinearMap.comp
      ((LinearMap.mul k (MvPolynomial (Fin n) k)).flip (X i₁) ∘ₗ (embedFixed g).toLinearMap)
  have hno := support_noVar_of_pderiv_eq_zero hf₀_no
  have hev := support_even_of_rescale_single hf₀_even
  have hker : ∀ r ∈ RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) (fixedRestrict g f),
      mapRaw r = 0 := by
    classical
    let _instFin : Fintype (FixedVar g) := Subtype.fintype _
    intro r hr
    rw [RingTheory.jacobianIdeal_def, Ideal.mem_span_range_iff_exists_fun] at hr
    obtain ⟨c, hr⟩ := hr
    rw [← hr, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change mkMilnor fBar (embedFixed g (c j * pderiv j (fixedRestrict g f)) * X i₁) = 0
    rw [RingTheory.mkMilnor_eq_zero_iff, map_mul, mul_assoc]
    refine Ideal.mul_mem_left _ _ ?_
    have hj0 : j.1 ≠ i₀ := fun h ↦ by
      have hj1 : g i₀ = 1 := h ▸ j.2
      rw [show g i₀ = -1 by simp [g]] at hj1
      exact neg_one_ne_one_charZero hj1
    have hj1 : j.1 ≠ i₁ := fun h ↦ by
      have hj1' : g i₁ = 1 := h ▸ j.2
      rw [show g i₁ = -1 by simp [g]] at hj1'
      exact neg_one_ne_one_charZero hj1'
    have hf_eq : fixedRestrict g f = MvPolynomial.fixedLocusRestrict g f₀ := by
      have hg1 : g i₁ ≠ 1 := by
        rw [show g i₁ = -1 by simp [g]]
        exact neg_one_ne_one_charZero
      rw [fixedRestrict_def, show f = f₀ + X i₁ ^ 2 from rfl, fixedLocusRestrict_add, pow_two,
        fixedLocusRestrict_mul, fixedLocusRestrict_X_of_ne_one hg1, zero_mul, add_zero]
    have hpd_emb : embedFixed g (pderiv j (fixedRestrict g f)) =
        evalZeroOn ({i₀, i₁} : Set (Fin n)) (pderiv j.1 f₀) := by
      rw [hf_eq, pderiv_fixedLocusRestrict, embedFixed_fixedLocusRestrict_eq_evalZeroOn hi]
    obtain ⟨S, hS⟩ := halveEvenVar_sub_evalZeroOn_pair (support_even_pderiv_of_ne hj0 hev)
      (hasNoVar_pderiv hno)
    have hid : evalZeroOn ({i₀, i₁} : Set (Fin n)) (pderiv j.1 f₀) * X i₁ =
        halveEvenVar i₀ (pderiv j.1 f₀) * X i₁ - S * (X i₀ * X i₁) := by
      linear_combination -hS * X i₁
    rw [hpd_emb, hid, ← pderiv_halveEvenVar_of_ne hj0 hev]
    have hpdBar_j : pderiv j.1 fBar = pderiv j.1 (halveEvenVar i₀ f₀) := by
      simp [fBar, Pi.single_eq_of_ne (Ne.symm hj0), Pi.single_eq_of_ne (Ne.symm hj1)]
    have hpdBar_1 : pderiv i₁ fBar = 2 * X i₁ * X i₀ := by
      have hpd0 : pderiv i₁ (halveEvenVar i₀ f₀) = 0 := by
        have hno' := hasNoVar_halveEvenVar hi.ne' hno
        conv_lhs => rw [(halveEvenVar i₀ f₀).as_sum, map_sum]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rw [pderiv_monomial, hno' d hd, Nat.cast_zero, mul_zero, monomial_zero]
      simp only [fBar, map_add, hpd0, zero_add, pderiv_mul, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne hi.ne, mul_zero, add_zero]; ring
    have hX01 : X i₀ * X i₁ = C ((2 : k)⁻¹) * pderiv i₁ fBar := by
      rw [hpdBar_1, show (2 : MvPolynomial (Fin n) k) = C 2 from rfl, ← mul_assoc, ← mul_assoc,
        ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]; ring
    rw [← hpdBar_j, hX01]
    exact Ideal.sub_mem _
      (Ideal.mul_mem_right _ _ (RingTheory.derivation_mem_jacobianIdeal _ fBar j.1))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
        (RingTheory.derivation_mem_jacobianIdeal _ fBar i₁)))
  exact RingTheory.liftMilnorLinear (MvPolynomial.pderiv (R := k)) (fixedRestrict g f) mapRaw hker

private lemma invPart2_mkMilnor {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀)
    (r : MvPolynomial (FixedVar (z2Weights (k := k) i₀ i₁)) k) :
    invPart2 hi hf₀_no hf₀_even (mkMilnor (fixedRestrict (z2Weights (k := k) i₀ i₁)
        (f₀ + X i₁ ^ 2)) r) =
      mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀)
        (embedFixed (z2Weights (k := k) i₀ i₁) r * X i₁) :=
  RingTheory.liftMilnorLinear_mkMilnor _ _ _ _ r

private noncomputable def orbifoldJacobianInvMap {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
    OrbifoldJacobianInv hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2 →ₗ[k]
      MilnorAlgebra (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) :=
  let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
  let f := f₀ + X i₁ ^ 2
  { toFun := fun z ↦ invPart1 hi hf₀_no hf₀_even z.1.untwisted +
      invPart2 hi hf₀_no hf₀_even z.1.twisted
    map_add' := fun x y ↦ by
      change invPart1 hi hf₀_no hf₀_even (x.1.untwisted + y.1.untwisted) +
        invPart2 hi hf₀_no hf₀_even (x.1.twisted + y.1.twisted) = _
      simp only [map_add]; abel
    map_smul' := fun c x ↦ by
      change invPart1 hi hf₀_no hf₀_even (c • x.1.untwisted) +
        invPart2 hi hf₀_no hf₀_even (c • x.1.twisted) = _
      simp only [map_smul, RingHom.id_apply, smul_add] }

private lemma orbifoldJacobianIso_rightInverse {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    Function.RightInverse (orbifoldJacobianInvMap hi hf₀_no hf₀_even)
      (orbifoldJacobianHom hi hf₀_no hf₀_even) := by
  intro z
  let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
  let f := f₀ + X i₁ ^ 2
  let fBar := halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀
  let g := z2Weights (k := k) i₀ i₁
  obtain ⟨p, hp⟩ := RingTheory.mkMilnor_surjective _ f z.1.untwisted
  obtain ⟨r, hr⟩ := RingTheory.mkMilnor_surjective _ (fixedRestrict g f) z.1.twisted
  have hz_sym : milnorDiagAut g (z2Weights_isUnit i₀ i₁) f hpair.1 (mkMilnor f p) = mkMilnor f p :=
    hp.symm ▸ (mem_orbifoldJacobianInv_iff hi f hpair.1 hpair.2 z.1).mp z.2
  have hp_avg : mkMilnor f ((2 : k)⁻¹ • (p + rescale g p)) = mkMilnor f p := by
    rw [map_smul, map_add, ← milnorDiagAut_mkMilnor g (z2Weights_isUnit i₀ i₁) f hpair.1 p, hz_sym,
      ← two_smul k, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hmk_evalZero : ∀ s : MvPolynomial (Fin n) k,
      mkMilnor f (evalZeroOn ({i₁} : Set (Fin n)) s) = mkMilnor f s := fun s ↦ by
    rw [← AlgHom.comp_apply]
    refine AlgHom.congr_fun (algHom_ext fun m ↦ ?_) s
    by_cases hm : m = i₁
    · rcases hm with rfl
      rw [AlgHom.comp_apply, evalZeroOn_X_of_mem (Set.mem_singleton m), map_zero]
      have hX1 : (X m : MvPolynomial (Fin n) k) = C ((2 : k)⁻¹) * pderiv m f := by
        have hpd1 : pderiv m f = 2 * X m := by simp [f, hf₀_no]
        rw [hpd1, show (2 : MvPolynomial (Fin n) k) = C 2 from rfl, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
      rw [hX1, map_mul, RingTheory.mkMilnor_derivation, mul_zero]
    · rw [AlgHom.comp_apply, evalZeroOn_X_of_notMem (by simp [hm])]
  have h1 : (orbifoldJacobianHom hi hf₀_no hf₀_even (invPart1 hi hf₀_no hf₀_even z.1.untwisted) :
      OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) = ⟨z.1.untwisted, 0⟩ := by
    rw [← hp, invPart1_mkMilnor, orbifoldJacobianHom_mkMilnor]
    have hq_prop := projEvenNo1_mem_even hi p
    rw [orbifoldJacobianHomAux_of_hasNoVar hi hf₀_no hf₀_even
      (hasNoVar_halveEvenVar hi.ne' hq_prop.2), doubleVar_halveEvenVar_of_even hq_prop.1]
    congr 1
    exact (hmk_evalZero ((2 : k)⁻¹ • (p + rescale g p))).trans hp_avg
  have hemb_no1 : ∀ d ∈ (embedFixed g r).support, d i₁ = 0 := fun d hd ↦ by
    rw [← fixedLocusRestrict_embedFixed g r, embedFixed_fixedLocusRestrict_eq_evalZeroOn hi] at hd
    by_contra hne
    have hcoeff : (evalZeroOn ({i₀, i₁} : Set (Fin n)) (embedFixed g r)).coeff d = 0 := by
      rw [(embedFixed g r).as_sum, map_sum, coeff_sum]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases he : ∃ m ∈ ({i₀, i₁} : Set (Fin n)), e m ≠ 0
      · rw [evalZeroOn_monomial_of_exists_mem _ he]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      · push Not at he
        rw [evalZeroOn_monomial_of_forall_notMem _ he, coeff_monomial]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ he i₁ (by simp)) hne
    exact (mem_support_iff.mp hd) hcoeff
  have hdbl_emb : doubleVar i₀ (embedFixed g r) = embedFixed g r := by
    rw [← AlgHom.comp_apply]
    refine AlgHom.congr_fun (algHom_ext fun j ↦ ?_) r
    have hj0 : j.1 ≠ i₀ := fun h ↦ by
      have hj : g i₀ = 1 := h ▸ j.2
      rw [show g i₀ = -1 by simp [g]] at hj
      exact neg_one_ne_one_charZero hj
    simp [embedFixed_X, doubleVar_X, hj0]
  have h2 : (orbifoldJacobianHom hi hf₀_no hf₀_even (invPart2 hi hf₀_no hf₀_even z.1.twisted) :
      OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) = ⟨0, z.1.twisted⟩ := by
    rw [← hr, invPart2_mkMilnor]
    change ((orbifoldJacobianHom hi hf₀_no hf₀_even)
        (mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) (embedFixed g r * X i₁)) :
      OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) = ⟨0, mkMilnor (fixedRestrict g f) r⟩
    have hmul_mk : mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) (embedFixed g r * X i₁) =
        mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) (embedFixed g r) *
        mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) (X i₁) := map_mul _ _ _
    rw [hmul_mk, map_mul, Subalgebra.coe_mul, orbifoldJacobianHom_mkMilnor,
      orbifoldJacobianHom_mkMilnor, orbifoldJacobianHomAux_of_hasNoVar hi hf₀_no hf₀_even hemb_no1,
      orbifoldJacobianHomAux_X_right, hdbl_emb]
    ext
    · simp
    · simp only [OrbifoldJacobianZ2.mul_twisted, restrictMilnorZ2_mkMilnor,
        mul_one, zero_mul, add_zero]
      exact congrArg (mkMilnor _) (fixedLocusRestrict_embedFixed g r)
  apply Subtype.ext
  have hcoe : (orbifoldJacobianHom hi hf₀_no hf₀_even
      (invPart1 hi hf₀_no hf₀_even z.1.untwisted + invPart2 hi hf₀_no hf₀_even z.1.twisted) :
      OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) =
    (orbifoldJacobianHom hi hf₀_no hf₀_even (invPart1 hi hf₀_no hf₀_even z.1.untwisted) :
      OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) +
    (orbifoldJacobianHom hi hf₀_no hf₀_even (invPart2 hi hf₀_no hf₀_even z.1.twisted) :
      OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) := by
    have hadd := (orbifoldJacobianHom hi hf₀_no hf₀_even).map_add
      (invPart1 hi hf₀_no hf₀_even z.1.untwisted) (invPart2 hi hf₀_no hf₀_even z.1.twisted)
    exact congrArg Subtype.val hadd
  change (orbifoldJacobianHom hi hf₀_no hf₀_even
    (invPart1 hi hf₀_no hf₀_even z.1.untwisted + invPart2 hi hf₀_no hf₀_even z.1.twisted) :
    OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) = z.1
  rw [hcoe, h1, h2]
  ext <;> simp

private lemma orbifoldJacobianIso_leftInverse {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    Function.LeftInverse (orbifoldJacobianInvMap hi hf₀_no hf₀_even)
      (orbifoldJacobianHom hi hf₀_no hf₀_even) := by
  let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
  let f := f₀ + X i₁ ^ 2
  let fBar := halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀
  let g := z2Weights (k := k) i₀ i₁
  have hno := support_noVar_of_pderiv_eq_zero hf₀_no
  have hno_h := hasNoVar_halveEvenVar hi.ne' hno
  have hpdBar0 : pderiv i₀ fBar = pderiv i₀ (halveEvenVar i₀ f₀) + X i₁ ^ 2 := by
    simp [fBar, pderiv_X_of_ne hi.ne']
  have hpdBar1 : pderiv i₁ fBar = 2 * X i₁ * X i₀ := by
    have hpd0 : pderiv i₁ (halveEvenVar i₀ f₀) = 0 := by
      conv_lhs => rw [(halveEvenVar i₀ f₀).as_sum, map_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [pderiv_monomial, hno_h d hd, Nat.cast_zero, mul_zero, monomial_zero]
    simp only [fBar, map_add, hpd0, zero_add, pderiv_mul, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne hi.ne, mul_zero, add_zero]; ring
  have hmon : ∀ m : ℕ, ∀ (d : Fin n →₀ ℕ) (c : k), d i₁ = m →
      orbifoldJacobianInvMap hi hf₀_no hf₀_even
        (orbifoldJacobianHom hi hf₀_no hf₀_even (mkMilnor fBar (monomial d c))) =
        mkMilnor fBar (monomial d c) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro d c hdm
      rcases m with _ | m
      · have hno_d : ∀ e ∈ (monomial d c).support, e i₁ = 0 := fun e he ↦ by
          rw [Finset.mem_singleton.mp (support_monomial_subset he)]; exact hdm
        have heven_dbl : rescale g (doubleVar i₀ (monomial d c)) = doubleVar i₀ (monomial d c) := by
          rw [doubleVar_monomial, rescale_monomial]
          have hprod1 : ((d + Finsupp.single i₀ (d i₀)).prod fun j r ↦ g j ^ r) = 1 := by
            rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
            refine Finset.prod_eq_one fun j _ ↦ ?_
            by_cases hj0 : j = i₀
            · subst hj0
              have hev2 : Even ((d + Finsupp.single j (d j)) j) := ⟨d j, by simp⟩
              rw [show g j = -1 by simp [g], hev2.neg_one_pow]
            · by_cases hj1 : j = i₁
              · subst hj1; simp [Finsupp.single_eq_of_ne hi.ne', hdm]
              · simp [g, hj0, hj1]
          rw [hprod1, one_mul]
        have hev0_dbl : evalZeroOn ({i₁} : Set (Fin n)) (doubleVar i₀ (monomial d c)) =
            doubleVar i₀ (monomial d c) := by
          rw [doubleVar_monomial]
          exact evalZeroOn_monomial_of_forall_notMem _ fun j hj ↦ by
            rw [Set.mem_singleton_iff.mp hj, Finsupp.add_apply, Finsupp.single_eq_of_ne hi.ne',
              hdm, add_zero]
        change invPart1 hi hf₀_no hf₀_even _ + invPart2 hi hf₀_no hf₀_even _ = _
        rw [orbifoldJacobianHom_mkMilnor,
          orbifoldJacobianHomAux_of_hasNoVar hi hf₀_no hf₀_even hno_d]
        change invPart1 hi hf₀_no hf₀_even (mkMilnor f (doubleVar i₀ (monomial d c))) +
          invPart2 hi hf₀_no hf₀_even 0 = _
        rw [map_zero, add_zero, invPart1_mkMilnor]
        have hproj : projEvenNo1 (i₁ := i₁) g (doubleVar i₀ (monomial d c)) =
            doubleVar i₀ (monomial d c) := by
          simp only [projEvenNo1, LinearMap.coe_mk, AddHom.coe_mk, heven_dbl]
          rw [← two_smul k, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, hev0_dbl]
        rw [hproj, halveEvenVar_doubleVar]
      · rcases m with _ | m
        · by_cases hd0 : d i₀ = 0
          · let p₀ : MvPolynomial (Fin n) k := monomial (d - Finsupp.single i₁ 1) c
            let r := MvPolynomial.fixedLocusRestrict g p₀
            have hemb_eq : embedFixed g r = p₀ := by
              rw [embedFixed_fixedLocusRestrict_eq_evalZeroOn hi]
              refine evalZeroOn_monomial_of_forall_notMem _ fun j hj ↦ ?_
              rcases hj with rfl | rfl
              · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi.ne, hd0]
              · simp [Finsupp.tsub_apply, hdm]
            have hle : Finsupp.single i₁ 1 ≤ d := fun j ↦ by
              by_cases hj : j = i₁
              · subst hj; simp [hdm]
              · simp [hj]
            have hmul_eq : embedFixed g r * X i₁ = monomial d c := by
              rw [hemb_eq, show (X i₁ : MvPolynomial (Fin n) k) =
                monomial (Finsupp.single i₁ 1) 1 from rfl, monomial_mul_monomial, mul_one,
                tsub_add_cancel_of_le hle]
            have hemb_no1 : ∀ e ∈ (embedFixed g r).support, e i₁ = 0 := fun e he ↦ by
              rw [hemb_eq] at he
              rw [Finset.mem_singleton.mp (support_monomial_subset he), Finsupp.tsub_apply,
                Finsupp.single_eq_same, hdm]
            have hdbl_emb : doubleVar i₀ (embedFixed g r) = embedFixed g r := by
              rw [← AlgHom.comp_apply]
              refine AlgHom.congr_fun (algHom_ext fun j ↦ ?_) r
              have hj0 : j.1 ≠ i₀ := fun h ↦ by
                have hj : g i₀ = 1 := h ▸ j.2
                rw [show g i₀ = -1 by simp [g]] at hj
                exact neg_one_ne_one_charZero hj
              simp [embedFixed_X, doubleVar_X, hj0]
            have hphi : (orbifoldJacobianHom hi hf₀_no hf₀_even (mkMilnor fBar (monomial d c)) :
                OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) =
                ⟨0, mkMilnor (fixedRestrict g f) r⟩ := by
              rw [← hmul_eq]
              change ((orbifoldJacobianHom hi hf₀_no hf₀_even)
                  (mkMilnor fBar (embedFixed g r * X i₁)) :
                OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) =
                ⟨0, mkMilnor (fixedRestrict g f) r⟩
              have hmul_mk : mkMilnor fBar (embedFixed g r * X i₁) =
                  mkMilnor fBar (embedFixed g r) * mkMilnor fBar (X i₁) := map_mul _ _ _
              rw [hmul_mk, map_mul, Subalgebra.coe_mul, orbifoldJacobianHom_mkMilnor,
                orbifoldJacobianHom_mkMilnor,
                orbifoldJacobianHomAux_of_hasNoVar hi hf₀_no hf₀_even hemb_no1,
                orbifoldJacobianHomAux_X_right, hdbl_emb]
              ext
              · simp
              · simp only [OrbifoldJacobianZ2.mul_twisted, restrictMilnorZ2_mkMilnor,
                  mul_one, zero_mul, add_zero]
                exact congrArg (mkMilnor _) (fixedLocusRestrict_embedFixed g r)
            change invPart1 hi hf₀_no hf₀_even _ + invPart2 hi hf₀_no hf₀_even _ = _
            have h0 : (orbifoldJacobianHom hi hf₀_no hf₀_even
                (mkMilnor fBar (monomial d c))).1.untwisted = 0 :=
              congrArg OrbifoldJacobianZ2.untwisted hphi
            have h1 : (orbifoldJacobianHom hi hf₀_no hf₀_even
                (mkMilnor fBar (monomial d c))).1.twisted = mkMilnor (fixedRestrict g f) r :=
              congrArg OrbifoldJacobianZ2.twisted hphi
            rw [h0, h1, map_zero, zero_add, invPart2_mkMilnor, hmul_eq]
          · have hle01 : Finsupp.single i₀ 1 + Finsupp.single i₁ 1 ≤ d := fun j ↦ by
              by_cases hj0 : j = i₀
              · subst hj0; simp [Finsupp.single_eq_of_ne hi.ne]; omega
              · by_cases hj1 : j = i₁
                · subst hj1; simp [Finsupp.single_eq_of_ne hi.ne', hdm]
                · simp [hj0, hj1]
            have hmk0 : mkMilnor fBar (monomial d c) = 0 := by
              rw [RingTheory.mkMilnor_eq_zero_iff]
              have hfac : monomial d c =
                  monomial (d - (Finsupp.single i₀ 1 + Finsupp.single i₁ 1)) (c * (2 : k)⁻¹) *
                    pderiv i₁ fBar := by
                rw [hpdBar1, mul_assoc, show (2 : MvPolynomial (Fin n) k) * (X i₁ * X i₀) =
                  monomial (Finsupp.single i₀ 1 + Finsupp.single i₁ 1) (2 : k) by
                    rw [show (X i₁ : MvPolynomial (Fin n) k) =
                        monomial (Finsupp.single i₁ 1) 1 from rfl,
                      show (X i₀ : MvPolynomial (Fin n) k) =
                        monomial (Finsupp.single i₀ 1) 1 from rfl,
                      show (2 : MvPolynomial (Fin n) k) = C 2 from rfl,
                      monomial_mul_monomial, C_mul_monomial, mul_one, mul_one, add_comm],
                  monomial_mul_monomial, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one,
                  tsub_add_cancel_of_le hle01]
              rw [hfac]
              exact Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ fBar i₁)
            rw [hmk0, map_zero, map_zero]
        · let p₀ : MvPolynomial (Fin n) k := monomial (d - Finsupp.single i₁ 2) c
          let q : MvPolynomial (Fin n) k := -(p₀ * pderiv i₀ (halveEvenVar i₀ f₀))
          have hle2 : Finsupp.single i₁ 2 ≤ d := fun j ↦ by
            by_cases hj : j = i₁
            · subst hj; simp [hdm]
            · simp [hj]
          have hsq_eq : monomial d c = p₀ * X i₁ ^ 2 := by
            rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle2]
          have hmk_eq : mkMilnor fBar (monomial d c) = mkMilnor fBar q := by
            rw [hsq_eq, map_mul, show mkMilnor fBar (X i₁ ^ 2) =
                -mkMilnor fBar (pderiv i₀ (halveEvenVar i₀ f₀)) by
              have h0 : mkMilnor fBar (pderiv i₀ fBar) = 0 :=
                RingTheory.mkMilnor_derivation _ fBar i₀
              rw [hpdBar0, map_add] at h0
              linear_combination h0, mul_neg, ← map_mul, ← map_neg]
          have hq_deg : ∀ e ∈ q.support, e i₁ ≤ m + 1 := fun e he ↦ by
            rw [support_neg] at he
            have hmul_sup : e ∈
                Finset.image₂ (· + ·) p₀.support (pderiv i₀ (halveEvenVar i₀ f₀)).support :=
              support_mul p₀ (pderiv i₀ (halveEvenVar i₀ f₀)) he
            obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hmul_sup
            have ha_eq : a = d - Finsupp.single i₁ 2 :=
              Finset.mem_singleton.mp (support_monomial_subset ha)
            have hb_no1 : b i₁ = 0 := hasNoVar_pderiv hno_h b hb
            rw [Finsupp.add_apply, ha_eq, Finsupp.tsub_apply, Finsupp.single_eq_same, hdm, hb_no1]
            omega
          rw [hmk_eq]
          conv_lhs => rw [q.as_sum, map_sum, map_sum, map_sum]
          conv_rhs => rw [q.as_sum, map_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          exact ih (e i₁) (by have := hq_deg e he; omega) e (q.coeff e) rfl
  intro x
  obtain ⟨P, rfl⟩ := RingTheory.mkMilnor_surjective _ fBar x
  conv_lhs => rw [P.as_sum, map_sum, map_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ hmon (d i₁) d (P.coeff d) rfl

/-- **Proposition `\label{HHJ}`** (`main.tex`, lines 1050--1096): explicit $k$-algebra isomorphism
$\psi : \mathrm{Jac}(\bar{f}) \simeq_k \mathrm{Jac}(f, G)$ between the Milnor algebra of the
glued potential $\bar{f}$ and the $G$-invariant orbifold Jacobian algebra of $(f, G)$. -/
noncomputable def orbifoldJacobianIso {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
    MilnorAlgebra (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) ≃ₐ[k]
      OrbifoldJacobianInv hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2 :=
  AlgEquiv.ofBijective (orbifoldJacobianHom hi hf₀_no hf₀_even)
    ⟨(orbifoldJacobianIso_leftInverse hi hf₀_no hf₀_even).injective,
      (orbifoldJacobianIso_rightInverse hi hf₀_no hf₀_even).surjective⟩

/-- Unfolding identity for `orbifoldJacobianIso`: its underlying algebra homomorphism is
`orbifoldJacobianHom`. -/
theorem orbifoldJacobianIso_apply {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀)
    (x : MilnorAlgebra (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀)) :
    orbifoldJacobianIso hi hf₀_no hf₀_even x = orbifoldJacobianHom hi hf₀_no hf₀_even x :=
  AlgEquiv.ofBijective_apply _ _ x

/-- Generator evaluation (`main.tex`, line 1053): for $j \ne i_0, i_1$,
$\psi([X_j]) = [X_j] \xi_{\mathrm{id}}$. -/
theorem orbifoldJacobianIso_X_of_ne {i₀ i₁ j : Fin n} (hi : i₀ < i₁) (hj0 : j ≠ i₀) (hj1 : j ≠ i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    (orbifoldJacobianIso hi hf₀_no hf₀_even
        (mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) (X j)) :
      OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) _ _) =
      ⟨mkMilnor (f₀ + X i₁ ^ 2) (X j), 0⟩ := by
  rw [orbifoldJacobianIso_apply, orbifoldJacobianHom_mkMilnor,
    orbifoldJacobianHomAux_X_of_ne hi hj1, doubleVar_X, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]

/-- Generator evaluation (`main.tex`, line 1054): $\psi([X_{i_0}]) = [X_{i_0}^2] \xi_{\mathrm{id}}$.
-/
theorem orbifoldJacobianIso_X_left {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    (orbifoldJacobianIso hi hf₀_no hf₀_even
        (mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) (X i₀)) :
      OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) _ _) =
      ⟨mkMilnor (f₀ + X i₁ ^ 2) (X i₀ ^ 2), 0⟩ := by
  rw [orbifoldJacobianIso_apply, orbifoldJacobianHom_mkMilnor,
    orbifoldJacobianHomAux_X_of_ne hi hi.ne, doubleVar_X,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Generator evaluation (`main.tex`, line 1055): $\psi([X_{i_1}]) = \xi_g$. -/
theorem orbifoldJacobianIso_X_right {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    (orbifoldJacobianIso hi hf₀_no hf₀_even
        (mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) (X i₁)) :
      OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) _ _) = ⟨0, 1⟩ := by
  rw [orbifoldJacobianIso_apply, orbifoldJacobianHom_mkMilnor, orbifoldJacobianHomAux_X_right]

/-- Compatibility check (`main.tex`, lines 1069--1095): $\xi_g^2 = -[A_{i_0,i_0}]\xi_{\mathrm{id}}
= \psi([X_{i_1}]^2)$ in $\mathrm{Jac}(f, G)$. -/
theorem orbifoldJacobianIso_xiG_sq {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
    ((⟨0, 1⟩ : OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2) ^ 2 =
      ⟨-mkMilnor (f₀ + X i₁ ^ 2)
        (shklyarovHessianCoeff (z2Weights (k := k) i₀ i₁) (f₀ + X i₁ ^ 2) i₀ i₀), 0⟩) ∧
    ((orbifoldJacobianIso hi hf₀_no hf₀_even
        (mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) (X i₁ ^ 2)) :
      OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2) =
      (⟨0, 1⟩ : OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2) ^ 2) := by
  let g := z2Weights (k := k) i₀ i₁
  let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
  have hno := support_noVar_of_pderiv_eq_zero hf₀_no
  have hA1 : shklyarovHessianCoeff g (f₀ + X i₁ ^ 2) i₁ i₁ = 1 := by
    rw [shklyarovHessianCoeff_add, shklyarovHessianCoeff_eq_zero_of_notMem g i₁ i₁ hno, zero_add,
      X_pow_eq_monomial, shklyarovHessianCoeff_monomial_even g i₁ (by simp [g])
        (Finsupp.single i₁ 2) 1 (by simp) 1]
    simp
  refine ⟨?_, ?_⟩
  · have hsig : shklyarovSigmaZ2 (i₀ := i₀) (i₁ := i₁) (f₀ + X i₁ ^ 2) =
        -mkMilnor (f₀ + X i₁ ^ 2) (shklyarovHessianCoeff g (f₀ + X i₁ ^ 2) i₀ i₀) := by
      rw [shklyarovSigmaZ2_eq hi hpair.2, hA1, mul_one]
    have hmul : ((⟨0, 1⟩ : OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2) ^ 2) =
        ⟨0, 1⟩ * ⟨0, 1⟩ := pow_two _
    rw [hmul]
    ext
    · simp only [OrbifoldJacobianZ2.mul_untwisted, zero_mul, zero_add, one_mul]
      rw [← map_one (mkMilnor (fixedRestrict (z2Weights (k := k) i₀ i₁) (f₀ + X i₁ ^ 2))),
        twistMulSigma_mkMilnor, embedFixed_def, map_one, map_one, one_mul]
      exact hsig
    · simp
  · have hpow : ((orbifoldJacobianIso hi hf₀_no hf₀_even
        (mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) (X i₁ ^ 2)) :
        OrbifoldJacobianInv hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2) :
        OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2) =
      ((orbifoldJacobianIso hi hf₀_no hf₀_even
        (mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) (X i₁)) :
        OrbifoldJacobianInv hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2) :
        OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2) ^ 2 := by
      rw [map_pow, map_pow, Subalgebra.coe_pow]
    rw [hpow, orbifoldJacobianIso_X_right]

end MainIsomorphism

/-! ### Specialization to glued loop-with-branches potentials and four-variable witness -/

section GluedSpecialization

private lemma pderiv_last_rename_castSucc {n : ℕ} {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin n) R) :
    pderiv (Fin.last n) (rename Fin.castSucc p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial d c =>
    rw [rename_monomial, pderiv_monomial, Finsupp.mapDomain_of_notMem_range]
    · simp
    · rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj

private lemma rescale_single_castSucc {n : ℕ} (t : Fin n) {p : MvPolynomial (Fin n) ℂ}
    (heven : ∀ d ∈ p.support, Even (d t)) :
    rescale (Function.update (1 : Fin (n + 1) → ℂ) t.castSucc (-1)) (rename Fin.castSucc p) =
      rename Fin.castSucc p := by
  refine (forall_even_support_iff_rescale_neg_one t.castSucc (rename Fin.castSucc p)).mp
    fun d hd ↦ ?_
  rw [support_rename_of_injective (Fin.castSucc_injective n), Finset.mem_image] at hd
  obtain ⟨d₀, hd₀, rfl⟩ := hd
  rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
  exact heven d₀ hd₀

private lemma halveCoord_rename_castSucc {n : ℕ} {R : Type*} [CommRing R] (t : Fin n)
    (p : MvPolynomial (Fin n) R) :
    halveCoord t.castSucc (rename Fin.castSucc p) = rename Fin.castSucc (halveCoord t p) := by
  rw [halveCoord_def, halveCoord_def, support_rename_of_injective (Fin.castSucc_injective n),
    Finset.sum_image (Finsupp.mapDomain_injective (Fin.castSucc_injective n)).injOn, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective n), rename_monomial]
  refine congrArg (fun x ↦ monomial x _) (Finsupp.ext fun u ↦ ?_)
  rw [Finsupp.update_apply]
  by_cases hu : u = t.castSucc
  · subst hu
    simp [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n), Finsupp.update_apply]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
    by_cases hmem : ∃ j : Fin n, j.castSucc = u
    · obtain ⟨j, rfl⟩ := hmem
      have hjt : j ≠ t := fun h ↦ hu (by simp [h])
      rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
        Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
        Finsupp.update_apply, ite_eq_right_iff.mpr (fun h ↦ (hjt h).elim)]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hmem, Finsupp.mapDomain_of_notMem_range _ _ hmem]

/-- $\mathbb{Z}/2\mathbb{Z}$-invariance and coordinate-disjointness of `preGluedPoly`. -/
theorem preGlued_z2_symm_and_disj {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) (a₀ : Fin n → ℕ) {fAdd₀ : MvPolynomial (Fin n) ℂ}
    (hAdd_even : ∀ d ∈ fAdd₀.support, Even (d t)) :
    rescale (z2Weights (k := ℂ) t.castSucc (Fin.last n)) (preGluedPoly κ₀ a₀ t fAdd₀) =
        preGluedPoly κ₀ a₀ t fAdd₀ ∧
      ∀ d ∈ (preGluedPoly κ₀ a₀ t fAdd₀).support, d t.castSucc = 0 ∨ d (Fin.last n) = 0 := by
  let f₀ := unitChoicePoly ℂ κ₀ (Function.update a₀ t (2 * a₀ t)) + fAdd₀
  have heven : ∀ d ∈ f₀.support, Even (d t) := fun d hd ↦ by
    rcases Finset.mem_union.mp (support_add hd) with h1 | h2
    · exact even_leaf_support_unitChoicePoly ht a₀ h1
    · exact hAdd_even d h2
  have h := z2_symm_and_disj_of_add_sq (Fin.castSucc_lt_last t)
    (pderiv_last_rename_castSucc f₀) (rescale_single_castSucc t heven)
  simpa only [preGluedPoly_eq_rename_add_sq] using h

private noncomputable def orbifoldJacobianInvCongr {k : Type*} [Field k] [CharZero k] {n : ℕ}
    {i₀ i₁ : Fin n} (hi : i₀ < i₁) {f₁ f₂ : MvPolynomial (Fin n) k} (h : f₁ = f₂)
    (hs₁ : rescale (z2Weights (k := k) i₀ i₁) f₁ = f₁)
    (hd₁ : ∀ d ∈ f₁.support, d i₀ = 0 ∨ d i₁ = 0)
    (hs₂ : rescale (z2Weights (k := k) i₀ i₁) f₂ = f₂)
    (hd₂ : ∀ d ∈ f₂.support, d i₀ = 0 ∨ d i₁ = 0) :
    OrbifoldJacobianInv hi f₁ hs₁ hd₁ ≃ₐ[k] OrbifoldJacobianInv hi f₂ hs₂ hd₂ := by
  subst h; exact AlgEquiv.refl

/-- **Proposition `\label{HHJ}` for glued potentials**: for any choice map $\kappa_0$ on
`Fin n`, leaf $t \in \mathrm{leaves}\,\kappa_0$, valid exponents $a_0$, and even-$t$-exponent
remainder $f_{\mathrm{add}, 0}$, there is a canonical $\mathbb{C}$-algebra isomorphism
$\mathrm{Jac}(\bar{f}) \simeq_{\mathbb{C}} \mathrm{Jac}(f, G)$ between the Milnor algebra of
`gluedPoly κ₀ a₀ t fAdd₀` and the $\mathbb{Z}/2\mathbb{Z}$-invariant orbifold Jacobian algebra
of `preGluedPoly κ₀ a₀ t fAdd₀`. -/
noncomputable def gluedPoly_orbifoldJacobianIso {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) (a₀ : Fin n → ℕ) {fAdd₀ : MvPolynomial (Fin n) ℂ}
    (hAdd_even : ∀ d ∈ fAdd₀.support, Even (d t)) :
    let hpair := preGlued_z2_symm_and_disj ht a₀ hAdd_even
    MilnorAlgebra (gluedPoly κ₀ a₀ t fAdd₀) ≃ₐ[ℂ]
      OrbifoldJacobianInv (Fin.castSucc_lt_last t) (preGluedPoly κ₀ a₀ t fAdd₀)
        hpair.1 hpair.2 := by
  let f₀ := unitChoicePoly ℂ κ₀ (Function.update a₀ t (2 * a₀ t)) + fAdd₀
  have heven : ∀ d ∈ f₀.support, Even (d t) := fun d hd ↦ by
    rcases Finset.mem_union.mp (support_add hd) with h1 | h2
    · exact even_leaf_support_unitChoicePoly ht a₀ h1
    · exact hAdd_even d h2
  have heven_ren : ∀ d ∈ (rename Fin.castSucc f₀).support, Even (d t.castSucc) := fun d hd ↦ by
    rw [support_rename_of_injective (Fin.castSucc_injective n), Finset.mem_image] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
    exact heven d₀ hd₀
  have hfBar_eq :
      halveEvenVar t.castSucc (rename Fin.castSucc f₀) + X (Fin.last n) ^ 2 * X t.castSucc =
        gluedPoly κ₀ a₀ t fAdd₀ := by
    rw [halveEvenVar_eq_halveCoord_of_even heven_ren, halveCoord_rename_castSucc,
      halveCoord_add, halveCoord_unitChoicePoly_leaf ht a₀, gluedPoly_eq_rename_add_mul]
  have hpre_eq : rename Fin.castSucc f₀ + X (Fin.last n) ^ 2 = preGluedPoly κ₀ a₀ t fAdd₀ :=
    (preGluedPoly_eq_rename_add_sq κ₀ a₀ t fAdd₀).symm
  let baseIso := orbifoldJacobianIso (Fin.castSucc_lt_last t)
    (pderiv_last_rename_castSucc f₀) (rescale_single_castSucc t heven)
  have hL : MilnorAlgebra (gluedPoly κ₀ a₀ t fAdd₀) ≃ₐ[ℂ]
      MilnorAlgebra (halveEvenVar t.castSucc (rename Fin.castSucc f₀) +
        X (Fin.last n) ^ 2 * X t.castSucc) := by
    rw [← hfBar_eq]
  exact hL.trans (baseIso.trans (orbifoldJacobianInvCongr (Fin.castSucc_lt_last t) hpre_eq _ _ _ _))

/-- Non-vacuous four-variable $\mathbb{C}$ witness for Proposition `\label{HHJ}` on the
Example L865 potentials $f = x_0^3 + x_1^4 x_0 + x_2^8 x_0 + x_1^4 x_2^4 + x_3^2$ and
$\bar{f} = x_0^3 + x_1^2 x_0 + x_2^8 x_0 + x_1^2 x_2^4 + x_3^2 x_1$: both Milnor/orbifold algebras
are non-trivial and isomorphic as $\mathbb{C}$-algebras. -/
theorem example_glued_orbifoldJacobianIso :
    let κ₀ : Fin 3 → Fin 3 := ![0, 0, 0]
    let a₀ : Fin 3 → ℕ := ![2, 2, 8]
    let fAdd₀ : MvPolynomial (Fin 3) ℂ := X 1 ^ 4 * X 2 ^ 4
    let f := preGluedPoly κ₀ a₀ 1 fAdd₀
    let fBar := gluedPoly κ₀ a₀ 1 fAdd₀
    Nontrivial (MilnorAlgebra fBar) ∧
    ∃ (hf_sym : rescale (z2Weights (k := ℂ) (1 : Fin 3).castSucc (Fin.last 3)) f = f)
      (hf_disj : ∀ d ∈ f.support, d (1 : Fin 3).castSucc = 0 ∨ d (Fin.last 3) = 0),
      Nonempty (MilnorAlgebra fBar ≃ₐ[ℂ]
        OrbifoldJacobianInv (Fin.castSucc_lt_last (1 : Fin 3)) f hf_sym hf_disj) := by
  intro κ₀ a₀ fAdd₀ f fBar
  have ht : (1 : Fin 3) ∈ leaves κ₀ := by
    rw [mem_leaves_iff]; intro j; fin_cases j <;> decide
  have hAdd_supp : fAdd₀.support ⊆ {Finsupp.single (1 : Fin 3) 4 + Finsupp.single 2 4} := by
    have hmon : fAdd₀ = monomial (Finsupp.single (1 : Fin 3) 4 + Finsupp.single 2 4) 1 := by
      rw [← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
    rw [hmon]; exact support_monomial_subset
  have hAdd_even : ∀ d ∈ fAdd₀.support, Even (d 1) := fun d hd ↦ by
    rw [Finset.mem_singleton.mp (hAdd_supp hd)]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Fin.isValue]
    have hs : (Finsupp.single (2 : Fin 3) 4) 1 = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    rw [hs, add_zero]
    exact ⟨2, rfl⟩
  have hnontriv : Nontrivial (MilnorAlgebra fBar) := by
    refine nontrivial_iff.mpr ⟨1, 0, fun h10 ↦ ?_⟩
    rw [← map_one (mkMilnor fBar)] at h10
    have hmem : (1 : MvPolynomial (Fin 4) ℂ) ∈
        RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := ℂ)) fBar :=
      RingTheory.mkMilnor_eq_zero_iff.mp h10
    have hfBar_eq : fBar =
        X 0 ^ 3 + X 1 ^ 2 * X 0 + X 2 ^ 8 * X 0 + X 1 ^ 2 * X 2 ^ 4 + X 3 ^ 2 * X 1 := by
      rw [show fBar = gluedPoly κ₀ a₀ 1 fAdd₀ from rfl, gluedPoly_eq_rename_add_mul,
        unitChoicePoly_eq_sum, Fin.sum_univ_three]
      have hhalve : halveCoord (1 : Fin 3) ((X 1 : MvPolynomial (Fin 3) ℂ) ^ 4 * X 2 ^ 4) =
          X 1 ^ 2 * X 2 ^ 4 := by
        have hmon : (X 1 : MvPolynomial (Fin 3) ℂ) ^ 4 * X 2 ^ 4 =
            monomial (Finsupp.single 1 4 + Finsupp.single 2 4) 1 := by
          rw [← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
        rw [hmon, halveCoord_monomial]
        have hupd : (Finsupp.single (1 : Fin 3) 4 + Finsupp.single 2 4 : Fin 3 →₀ ℕ).update 1
            ((Finsupp.single (1 : Fin 3) 4 + Finsupp.single 2 4 : Fin 3 →₀ ℕ) 1 / 2) =
            Finsupp.single 1 2 + Finsupp.single 2 4 := by
          refine Finsupp.ext fun i ↦ ?_
          fin_cases i <;> simp [Finsupp.update_apply]
        rw [hupd, ← one_mul (1 : ℂ), ← monomial_mul_monomial, ← X_pow_eq_monomial,
          ← X_pow_eq_monomial]
      rw [show fAdd₀ = X 1 ^ 4 * X 2 ^ 4 from rfl, hhalve]
      simp [κ₀, a₀, map_add, map_mul, map_pow, rename_X]; ring
    have hpd0 : ∀ i : Fin 4, eval 0 (pderiv i fBar) = 0 := fun i ↦ by
      rw [hfBar_eq]
      fin_cases i <;> simp [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    have hev0 : eval 0 (1 : MvPolynomial (Fin 4) ℂ) = 0 := by
      rw [RingTheory.jacobianIdeal_def, Ideal.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      rw [← hc, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, hpd0 i, mul_zero]
    simp at hev0
  exact ⟨hnontriv, _, _, ⟨gluedPoly_orbifoldJacobianIso ht a₀ hAdd_even⟩⟩

end GluedSpecialization

end Papers.arxiv_2405_17091
