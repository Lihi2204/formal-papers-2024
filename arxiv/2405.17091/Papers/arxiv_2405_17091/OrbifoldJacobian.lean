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

public import PaperLib.AlgebraicGeometry.SingularityTheory.WeightedJacobian
public import Papers.arxiv_2405_17091.ShklyarovConstants
public import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# $\mathbb{Z}/2\mathbb{Z}$-Orbifold Jacobian Algebra $\mathrm{Jac}'(f, G)$ and $\mathrm{Jac}(f, G)$

This module formalizes the $\mathbb{Z}/2\mathbb{Z}$-orbifold Jacobian algebra $\mathrm{Jac}'(f, G)$,
its $G$-action, and the $G$-invariant subalgebra $\mathrm{Jac}(f, G) = (\mathrm{Jac}'(f, G))^G$
from Section 8 ("Isomorphism of algebras", lines 1037--1049) of Anton Rarovskii, *Non-invertible
quasihomogeneous singularities and their Landau-Ginzburg orbifolds* (`arXiv:2405.17091v2`, updated
2025-07-18), under standard Lean axioms.

## Main declarations

- `embedFixed_fixedLocusRestrict_eq_evalZeroOn`: embedding a fixed-locus restriction recovers
  `evalZeroOn {i₀, i₁}` for the $\mathbb{Z}/2\mathbb{Z}$ involution flipping $i_0 < i_1$.
- `restrictMilnorZ2`, `restrictMilnorZ2_mkMilnor`: canonical restriction homomorphism
  $\mathrm{Jac}(f) \to \mathrm{Jac}(f^g)$.
- `shklyarovSigmaZ2`, `shklyarovSigmaZ2_eq`: Shklyarov's structure constant $\sigma_{g,g}$
  transferred to `MilnorAlgebra f` and evaluated as $-[A_{i_0,i_0} A_{i_1,i_1}]$.
- `twistMulSigma`, `twistMulSigma_mkMilnor`, `twistMulSigma_restrictMilnor_mul`: well-defined
  multiplication by $\sigma_{g,g}$ from $\mathrm{Jac}(f^g)$ to $\mathrm{Jac}(f)$.
- `OrbifoldJacobianZ2`: the $\mathbb{Z}/2\mathbb{Z}$-orbifold Jacobian algebra
  $\mathrm{Jac}'(f, G) = \mathrm{Jac}(f)\xi_{\mathrm{id}} \oplus \mathrm{Jac}(f^g)\xi_g$ with
  its `CommRing` and `Algebra k` structures.
- `z2Weights_isUnit`, `orbifoldAction`, `orbifoldAction_untwisted`, `orbifoldAction_twisted`,
  `orbifoldAction_involutive`: the involutive $k$-algebra action of $g \in \mathbb{Z}/2\mathbb{Z}$
  on $\mathrm{Jac}'(f, G)$.
- `OrbifoldJacobianInv`, `mem_orbifoldJacobianInv_iff`, `orbifoldJacobianInvLinearEquiv`:
  the $G$-invariant subalgebra $\mathrm{Jac}(f, G) = (\mathrm{Jac}'(f, G))^G$ and its direct-sum
  splitting $\mathrm{Jac}(f, G) \simeq_k (\mathrm{Jac}(f))^G \times \mathrm{Jac}(f^g)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial

/-! ### Restriction map, structure constant $\sigma_{g,g}$, and twisted multiplication -/

section OrbifoldSetup

variable {k : Type*} [Field k] {n : ℕ}

/-- Shklyarov's structure constant $\sigma_{g,g} \in \mathrm{Jac}(f)$ transferred from
$\mathrm{Jac}(f^{g^2})$ via `milnorFixedOneEquiv`. -/
noncomputable def shklyarovSigmaZ2 {i₀ i₁ : Fin n} (f : MvPolynomial (Fin n) k) :
    MilnorAlgebra f :=
  milnorFixedOneEquiv (z2Weights_mul_self (k := k) i₀ i₁) f
    (shklyarovSigma (z2Weights (k := k) i₀ i₁) (z2Weights (k := k) i₀ i₁) f)

/-- Definitional expansion of `shklyarovSigmaZ2`. -/
theorem shklyarovSigmaZ2_def {i₀ i₁ : Fin n} (f : MvPolynomial (Fin n) k) :
    shklyarovSigmaZ2 (i₀ := i₀) (i₁ := i₁) f =
      milnorFixedOneEquiv (z2Weights_mul_self (k := k) i₀ i₁) f
        (shklyarovSigma (z2Weights (k := k) i₀ i₁) (z2Weights (k := k) i₀ i₁) f) := by rfl

/-- Every coordinate weight of `z2Weights i₀ i₁` is a unit ($\pm 1$). -/
theorem z2Weights_isUnit (i₀ i₁ : Fin n) (m : Fin n) :
    IsUnit (z2Weights (k := k) i₀ i₁ m) := by
  simp only [z2Weights_apply]
  split_ifs
  · exact isUnit_neg_one
  · exact isUnit_one

variable [CharZero k]

private lemma neg_one_ne_one_charZero : (-1 : k) ≠ 1 := fun h ↦
  two_ne_zero (α := k) (by linear_combination -h)

private lemma even_of_rescale_z2 {i₀ i₁ : Fin n} (hi : i₀ < i₁) {f : MvPolynomial (Fin n) k}
    (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    ∀ d ∈ f.support, Even (d i₀) ∧ Even (d i₁) := by
  intro d hd
  let g := z2Weights (k := k) i₀ i₁
  have hcoeff : (rescale g f).coeff d = f.coeff d := by rw [hf_sym]
  rw [coeff_rescale] at hcoeff
  have hne : f.coeff d ≠ 0 := mem_support_iff.mp hd
  have hprod1 : (d.prod fun i m ↦ g i ^ m) = 1 :=
    mul_right_cancel₀ hne (hcoeff.trans (one_mul _).symm)
  have hprod_eq : (d.prod fun i m ↦ g i ^ m) = (-1 : k) ^ (d i₀ + d i₁) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      ← Finset.mul_prod_erase Finset.univ (fun x ↦ g x ^ d x) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ g x ^ d x)
        (Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_univ i₁⟩)]
    have hrest : ∏ x ∈ (Finset.univ.erase i₀).erase i₁, g x ^ d x = 1 :=
      Finset.prod_eq_one fun x hx ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        simp [g, z2Weights_apply, hx.1, hx.2]
    have hg0 : g i₀ = -1 := by simp [g, z2Weights_apply]
    have hg1 : g i₁ = -1 := by simp [g, z2Weights_apply]
    rw [hrest, mul_one, hg0, hg1, pow_add]
  have hev_sum : Even (d i₀ + d i₁) := by
    rcases Nat.even_or_odd (d i₀ + d i₁) with he | ho
    · exact he
    · exfalso
      have hpow : (-1 : k) ^ (d i₀ + d i₁) = -1 := ho.neg_one_pow
      rw [hprod_eq, hpow] at hprod1
      exact neg_one_ne_one_charZero hprod1
  rcases hf_disj d hd with hd0 | hd1
  · rw [hd0, zero_add] at hev_sum; exact ⟨hd0 ▸ Even.zero, hev_sum⟩
  · rw [hd1, add_zero] at hev_sum; exact ⟨hev_sum, hd1 ▸ Even.zero⟩

private lemma fixedLocusRestrict_pderiv_mem_z2 {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f : MvPolynomial (Fin n) k} (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) (m : Fin n) :
    MvPolynomial.fixedLocusRestrict (z2Weights (k := k) i₀ i₁) (pderiv m f) ∈
      jacobianIdeal (fixedRestrict (z2Weights (k := k) i₀ i₁) f) := by
  let g := z2Weights (k := k) i₀ i₁
  by_cases hm : g m = 1
  · rw [← pderiv_fixedLocusRestrict g f ⟨m, hm⟩]
    exact RingTheory.derivation_mem_jacobianIdeal _ _ _
  · have heven := even_of_rescale_z2 hi hf_sym hf_disj
    have hm_flip : m = i₀ ∨ m = i₁ := by
      have hnf : m ∈ nonFixedSet g := mem_nonFixedSet_iff.mpr hm
      rw [nonFixedSet_z2Weights hi] at hnf
      simpa using hnf
    have hzero : MvPolynomial.fixedLocusRestrict g (pderiv m f) = 0 := by
      rw [← fixedLocusRestrictAlgHom_apply]
      conv_lhs => rw [f.as_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [pderiv_monomial]
      have hdm_even : Even (d m) := by
        rcases hm_flip with rfl | rfl
        · exact (heven d hd).1
        · exact (heven d hd).2
      by_cases hdm : d m = 0
      · simp [hdm]
      · obtain ⟨r, hr⟩ := hdm_even
        let d' : Fin n →₀ ℕ := d - Finsupp.single m 1
        have hpos : 0 < d' m := by simp [d']; omega
        rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, Finsupp.prod, map_prod]
        have hprod0 : ∏ x ∈ d'.support,
            fixedLocusRestrictAlgHom g (X x ^ d' x) = 0 := by
          refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hpos.ne') ?_
          rw [map_pow, fixedLocusRestrictAlgHom_apply, fixedLocusRestrict_X_of_ne_one hm,
            zero_pow hpos.ne']
        rw [hprod0, mul_zero]
    rw [hzero]
    exact Ideal.zero_mem _

/-- Canonical restriction $k$-algebra homomorphism $\mathrm{Jac}(f) \to \mathrm{Jac}(f^g)$
for the $\mathbb{Z}/2\mathbb{Z}$ involution $g$ flipping $i_0 < i_1$. -/
noncomputable def restrictMilnorZ2 {i₀ i₁ : Fin n} (hi : i₀ < i₁) (f : MvPolynomial (Fin n) k)
    (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    MilnorAlgebra f →ₐ[k] MilnorAlgebra (fixedRestrict (z2Weights (k := k) i₀ i₁) f) :=
  RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) f
    ((mkMilnor (fixedRestrict (z2Weights (k := k) i₀ i₁) f)).comp
      (fixedLocusRestrictAlgHom (z2Weights (k := k) i₀ i₁)))
    fun m ↦ by
      rw [AlgHom.comp_apply, fixedLocusRestrictAlgHom_apply]
      exact RingTheory.mkMilnor_eq_zero_iff.mpr
        (fixedLocusRestrict_pderiv_mem_z2 hi hf_sym hf_disj m)

/-- Evaluation of `restrictMilnorZ2` on a Milnor quotient class `mkMilnor f p`. -/
@[simp]
theorem restrictMilnorZ2_mkMilnor {i₀ i₁ : Fin n} (hi : i₀ < i₁) (f : MvPolynomial (Fin n) k)
    (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) (p : MvPolynomial (Fin n) k) :
    restrictMilnorZ2 hi f hf_sym hf_disj (mkMilnor f p) =
      mkMilnor (fixedRestrict (z2Weights (k := k) i₀ i₁) f)
        (MvPolynomial.fixedLocusRestrict (z2Weights (k := k) i₀ i₁) p) := by
  rw [restrictMilnorZ2, RingTheory.liftMilnor_mkMilnor, AlgHom.comp_apply,
    fixedLocusRestrictAlgHom_apply]

/-- Re-embedding the fixed-locus restriction of a polynomial under the $\mathbb{Z}/2\mathbb{Z}$
involution flipping $i_0 < i_1$ equals setting $X_{i_0} = X_{i_1} = 0$. -/
theorem embedFixed_fixedLocusRestrict_eq_evalZeroOn {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    (p : MvPolynomial (Fin n) k) :
    embedFixed (z2Weights (k := k) i₀ i₁)
        (MvPolynomial.fixedLocusRestrict (z2Weights (k := k) i₀ i₁) p) =
      evalZeroOn ({i₀, i₁} : Set (Fin n)) p := by
  let g := z2Weights (k := k) i₀ i₁
  rw [← fixedLocusRestrictAlgHom_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun m ↦ ?_
  simp only [AlgHom.comp_apply, fixedLocusRestrictAlgHom_apply]
  by_cases hm : m ∈ ({i₀, i₁} : Set (Fin n))
  · have hgm : g m ≠ 1 := by
      have hnf : m ∈ nonFixedSet g := by
        rw [nonFixedSet_z2Weights hi]
        simpa using hm
      exact mem_nonFixedSet_iff.mp hnf
    rw [fixedLocusRestrict_X_of_ne_one hgm, map_zero, evalZeroOn_X_of_mem hm]
  · have hgm : g m = 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm
      simp [g, z2Weights_apply, hm.1, hm.2]
    rw [fixedLocusRestrict_X_of_eq_one hgm, embedFixed_X, evalZeroOn_X_of_notMem hm]

omit [CharZero k] in
private lemma sub_evalZeroOn_mem_span_pair (i₀ i₁ : Fin n) (p : MvPolynomial (Fin n) k) :
    p - evalZeroOn ({i₀, i₁} : Set (Fin n)) p ∈
      Ideal.span ({X i₀, X i₁} : Set (MvPolynomial (Fin n) k)) := by
  classical
  rw [p.as_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun d _ ↦ ?_
  by_cases h0 : d i₀ = 0
  · by_cases h1 : d i₁ = 0
    · have hnot : ∀ j ∈ ({i₀, i₁} : Set (Fin n)), d j = 0 := by
        rintro j (rfl | rfl) <;> assumption
      rw [evalZeroOn_monomial_of_forall_notMem _ hnot, sub_self]
      exact Ideal.zero_mem _
    · have hex : ∃ j ∈ ({i₀, i₁} : Set (Fin n)), d j ≠ 0 := ⟨i₁, by simp, h1⟩
      rw [evalZeroOn_monomial_of_exists_mem _ hex, sub_zero]
      have hle : Finsupp.single i₁ 1 ≤ d := fun j ↦ by
        by_cases hj : j = i₁
        · subst hj; simp; omega
        · simp [Ne.symm hj]
      rw [show monomial d (p.coeff d) = monomial (d - Finsupp.single i₁ 1) (p.coeff d) * X i₁ by
        rw [show (X i₁ : MvPolynomial (Fin n) k) = monomial (Finsupp.single i₁ 1) 1 from rfl,
          monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · have hex : ∃ j ∈ ({i₀, i₁} : Set (Fin n)), d j ≠ 0 := ⟨i₀, by simp, h0⟩
    rw [evalZeroOn_monomial_of_exists_mem _ hex, sub_zero]
    have hle : Finsupp.single i₀ 1 ≤ d := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    rw [show monomial d (p.coeff d) = monomial (d - Finsupp.single i₀ 1) (p.coeff d) * X i₀ by
      rw [show (X i₀ : MvPolynomial (Fin n) k) = monomial (Finsupp.single i₀ 1) 1 from rfl,
        monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-- Exact evaluation $\sigma_{g,g} = -[A_{i_0,i_0} A_{i_1,i_1}]$ in `MilnorAlgebra f` when no
monomial of $f$ contains both $X_{i_0}$ and $X_{i_1}$. -/
theorem shklyarovSigmaZ2_eq {i₀ i₁ : Fin n} (hi : i₀ < i₁) {f : MvPolynomial (Fin n) k}
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    shklyarovSigmaZ2 (i₀ := i₀) (i₁ := i₁) f =
      -mkMilnor f (shklyarovHessianCoeff (z2Weights (k := k) i₀ i₁) f i₀ i₀ *
        shklyarovHessianCoeff (z2Weights (k := k) i₀ i₁) f i₁ i₁) :=
  shklyarovSigma_z2_self hi hf_disj

private lemma X_mul_shklyarovSigmaZ2_eq_zero {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f : MvPolynomial (Fin n) k} (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    mkMilnor f (X i₀) * shklyarovSigmaZ2 (k := k) (i₀ := i₀) (i₁ := i₁) f = 0 ∧
      mkMilnor f (X i₁) * shklyarovSigmaZ2 (k := k) (i₀ := i₀) (i₁ := i₁) f = 0 := by
  let g := z2Weights (k := k) i₀ i₁
  have heven := even_of_rescale_z2 hi hf_sym hf_disj
  have hsig := shklyarovSigmaZ2_eq hi hf_disj
  have h0 : mkMilnor f (X i₀ * shklyarovHessianCoeff g f i₀ i₀) = 0 := by
    have h2 : 2 * X i₀ * shklyarovHessianCoeff g f i₀ i₀ = pderiv i₀ f :=
      two_mul_X_mul_shklyarovHessianCoeff_self g i₀ (by simp [g, z2Weights_apply])
        fun d hd ↦ (heven d hd).1
    have hmk : (2 : k) • mkMilnor f (X i₀ * shklyarovHessianCoeff g f i₀ i₀) = 0 := by
      rw [two_smul, ← two_mul, ← map_ofNat (mkMilnor f) 2, ← map_mul, ← mul_assoc, h2]
      exact RingTheory.mkMilnor_derivation _ f i₀
    exact (smul_eq_zero.mp hmk).resolve_left two_ne_zero
  have h1 : mkMilnor f (X i₁ * shklyarovHessianCoeff g f i₁ i₁) = 0 := by
    have h2 : 2 * X i₁ * shklyarovHessianCoeff g f i₁ i₁ = pderiv i₁ f :=
      two_mul_X_mul_shklyarovHessianCoeff_self g i₁ (by simp [g, z2Weights_apply])
        fun d hd ↦ (heven d hd).2
    have hmk : (2 : k) • mkMilnor f (X i₁ * shklyarovHessianCoeff g f i₁ i₁) = 0 := by
      rw [two_smul, ← two_mul, ← map_ofNat (mkMilnor f) 2, ← map_mul, ← mul_assoc, h2]
      exact RingTheory.mkMilnor_derivation _ f i₁
    exact (smul_eq_zero.mp hmk).resolve_left two_ne_zero
  refine ⟨?_, ?_⟩
  · rw [hsig, map_mul, mul_neg, ← mul_assoc, ← map_mul, h0, zero_mul, neg_zero]
  · rw [hsig, map_mul, mul_neg, mul_left_comm, ← map_mul, h1, mul_zero, neg_zero]

private lemma embedFixed_pderiv_mul_sigma_eq_zero {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f : MvPolynomial (Fin n) k} (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0)
    (j : FixedVar (z2Weights (k := k) i₀ i₁)) :
    mkMilnor f (embedFixed (z2Weights (k := k) i₀ i₁)
        (pderiv j (fixedRestrict (z2Weights (k := k) i₀ i₁) f))) *
      shklyarovSigmaZ2 (k := k) (i₀ := i₀) (i₁ := i₁) f = 0 := by
  let g := z2Weights (k := k) i₀ i₁
  have hsub : pderiv j.1 f - embedFixed g (pderiv j (fixedRestrict g f)) ∈
      Ideal.span ({X i₀, X i₁} : Set (MvPolynomial (Fin n) k)) := by
    rw [fixedRestrict_def, pderiv_fixedLocusRestrict,
      embedFixed_fixedLocusRestrict_eq_evalZeroOn hi]
    exact sub_evalZeroOn_mem_span_pair i₀ i₁ (pderiv j.1 f)
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hsub
  obtain ⟨hx0, hx1⟩ := X_mul_shklyarovSigmaZ2_eq_zero hi hf_sym hf_disj
  have hdiff : mkMilnor f (pderiv j.1 f) -
      mkMilnor f (embedFixed g (pderiv j (fixedRestrict g f))) =
      mkMilnor f a * mkMilnor f (X i₀) + mkMilnor f b * mkMilnor f (X i₁) := by
    rw [← map_sub, ← hab, map_add, map_mul, map_mul]
  have hpd : mkMilnor f (pderiv j.1 f) = 0 := RingTheory.mkMilnor_derivation _ f j.1
  rw [hpd, zero_sub, neg_eq_iff_eq_neg] at hdiff
  rw [hdiff, neg_mul, add_mul, mul_assoc, mul_assoc, hx0, hx1, mul_zero, mul_zero, add_zero,
    neg_zero]

/-- Well-defined $k$-linear multiplication by $\sigma_{g,g}$ from $\mathrm{Jac}(f^g)$ to
$\mathrm{Jac}(f)$. -/
noncomputable def twistMulSigma {i₀ i₁ : Fin n} (hi : i₀ < i₁) (f : MvPolynomial (Fin n) k)
    (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    MilnorAlgebra (fixedRestrict (z2Weights (k := k) i₀ i₁) f) →ₗ[k] MilnorAlgebra f :=
  let g := z2Weights (k := k) i₀ i₁
  let mapRaw : MvPolynomial (FixedVar g) k →ₗ[k] MilnorAlgebra f :=
    ((LinearMap.mul k (MilnorAlgebra f)).flip (shklyarovSigmaZ2 (i₀ := i₀) (i₁ := i₁) f)).comp
      ((mkMilnor f).comp (embedFixed g)).toLinearMap
  have hker : ∀ x ∈ RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) (fixedRestrict g f),
      mapRaw x = 0 := by
    classical
    intro x hx
    rw [RingTheory.jacobianIdeal_def, Ideal.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, hx⟩ := hx
    rw [← hx, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change mkMilnor f (embedFixed g (c j * pderiv j (fixedRestrict g f))) *
      shklyarovSigmaZ2 (i₀ := i₀) (i₁ := i₁) f = 0
    rw [map_mul, map_mul, mul_assoc,
      embedFixed_pderiv_mul_sigma_eq_zero hi hf_sym hf_disj j, mul_zero]
  RingTheory.liftMilnorLinear (MvPolynomial.pderiv (R := k)) (fixedRestrict g f) mapRaw hker

/-- Evaluation of `twistMulSigma` on a Milnor quotient class `mkMilnor (fixedRestrict g f) r`. -/
@[simp]
theorem twistMulSigma_mkMilnor {i₀ i₁ : Fin n} (hi : i₀ < i₁) (f : MvPolynomial (Fin n) k)
    (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0)
    (r : MvPolynomial (FixedVar (z2Weights (k := k) i₀ i₁)) k) :
    twistMulSigma hi f hf_sym hf_disj
        (mkMilnor (fixedRestrict (z2Weights (k := k) i₀ i₁) f) r) =
      mkMilnor f (embedFixed (z2Weights (k := k) i₀ i₁) r) *
        shklyarovSigmaZ2 (i₀ := i₀) (i₁ := i₁) f :=
  RingTheory.liftMilnorLinear_mkMilnor _ _ _ _ r

/-- Module compatibility of `twistMulSigma` with restriction:
$\mathrm{twistMulSigma}(\mathrm{res}(a) \cdot b) = a \cdot \mathrm{twistMulSigma}(b)$. -/
theorem twistMulSigma_restrictMilnor_mul {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f : MvPolynomial (Fin n) k} (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0)
    (a : MilnorAlgebra f)
    (b : MilnorAlgebra (fixedRestrict (z2Weights (k := k) i₀ i₁) f)) :
    twistMulSigma hi f hf_sym hf_disj (restrictMilnorZ2 hi f hf_sym hf_disj a * b) =
      a * twistMulSigma hi f hf_sym hf_disj b := by
  let g := z2Weights (k := k) i₀ i₁
  obtain ⟨p, rfl⟩ := RingTheory.mkMilnor_surjective _ f a
  obtain ⟨q, rfl⟩ := RingTheory.mkMilnor_surjective _ (fixedRestrict g f) b
  rw [restrictMilnorZ2_mkMilnor, ← map_mul, twistMulSigma_mkMilnor, twistMulSigma_mkMilnor,
    map_mul, map_mul, mul_assoc,
    mul_left_comm (mkMilnor f (embedFixed g (MvPolynomial.fixedLocusRestrict g p)))
      (mkMilnor f (embedFixed g q)),
    mul_left_comm (mkMilnor f p) (mkMilnor f (embedFixed g q))]
  congr 1
  have hsub : p - embedFixed g (MvPolynomial.fixedLocusRestrict g p) ∈
      Ideal.span ({X i₀, X i₁} : Set (MvPolynomial (Fin n) k)) := by
    rw [embedFixed_fixedLocusRestrict_eq_evalZeroOn hi]
    exact sub_evalZeroOn_mem_span_pair i₀ i₁ p
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hsub
  obtain ⟨hx0, hx1⟩ := X_mul_shklyarovSigmaZ2_eq_zero hi hf_sym hf_disj
  have hdiff : mkMilnor f p - mkMilnor f (embedFixed g (MvPolynomial.fixedLocusRestrict g p)) =
      mkMilnor f u * mkMilnor f (X i₀) + mkMilnor f v * mkMilnor f (X i₁) := by
    rw [← map_sub, ← huv, map_add, map_mul, map_mul]
  have hmul : (mkMilnor f p - mkMilnor f (embedFixed g (MvPolynomial.fixedLocusRestrict g p))) *
      shklyarovSigmaZ2 (i₀ := i₀) (i₁ := i₁) f = 0 := by
    rw [hdiff, add_mul, mul_assoc, mul_assoc, hx0, hx1, mul_zero, mul_zero, add_zero]
  rw [sub_mul, sub_eq_zero] at hmul
  exact hmul.symm

end OrbifoldSetup

/-! ### The $\mathbb{Z}/2\mathbb{Z}$-orbifold Jacobian algebra $\mathrm{Jac}'(f, G)$ -/

/-- The $\mathbb{Z}/2\mathbb{Z}$-orbifold Jacobian algebra
$\mathrm{Jac}'(f, G) = \mathrm{Jac}(f) \xi_{\mathrm{id}} \oplus \mathrm{Jac}(f^g) \xi_g$. -/
@[ext]
structure OrbifoldJacobianZ2 {k : Type*} [Field k] {n : ℕ}
    (i₀ i₁ : Fin n) (hi : i₀ < i₁) (f : MvPolynomial (Fin n) k)
    (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) : Type _ where
  /-- Untwisted $\xi_{\mathrm{id}}$-sector component in $\mathrm{Jac}(f)$. -/
  untwisted : MilnorAlgebra f
  /-- Twisted $\xi_g$-sector component in $\mathrm{Jac}(f^g)$. -/
  twisted : MilnorAlgebra (fixedRestrict (z2Weights (k := k) i₀ i₁) f)

namespace OrbifoldJacobianZ2

section AlgebraInstance

variable {k : Type*} [Field k] {n : ℕ} {i₀ i₁ : Fin n} {hi : i₀ < i₁}
  {f : MvPolynomial (Fin n) k}
  {hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f}
  {hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0}

/-- Zero element of `OrbifoldJacobianZ2`. -/
noncomputable instance instZero : Zero (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :=
  ⟨⟨0, 0⟩⟩

/-- Multiplicative identity $\xi_{\mathrm{id}}$ of `OrbifoldJacobianZ2`. -/
noncomputable instance instOne : One (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :=
  ⟨⟨1, 0⟩⟩

/-- Sector-wise addition on `OrbifoldJacobianZ2`. -/
noncomputable instance instAdd : Add (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, x.2 + y.2⟩⟩

/-- Sector-wise negation on `OrbifoldJacobianZ2`. -/
noncomputable instance instNeg : Neg (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :=
  ⟨fun x ↦ ⟨-x.1, -x.2⟩⟩

/-- Sector-wise subtraction on `OrbifoldJacobianZ2`. -/
noncomputable instance instSub : Sub (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, x.2 - y.2⟩⟩

/-- Sector-wise scalar multiplication by $k$ on `OrbifoldJacobianZ2`. -/
noncomputable instance instSMul : SMul k (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :=
  ⟨fun c x ↦ ⟨c • x.1, c • x.2⟩⟩

/-- Orbifold cup-product multiplication on `OrbifoldJacobianZ2` with structure constant
$\sigma_{g,g}$. -/
noncomputable instance instMul [CharZero k] :
    Mul (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :=
  ⟨fun x y ↦
    ⟨x.1 * y.1 + twistMulSigma hi f hf_sym hf_disj (x.2 * y.2),
      restrictMilnorZ2 hi f hf_sym hf_disj x.1 * y.2 +
        x.2 * restrictMilnorZ2 hi f hf_sym hf_disj y.1⟩⟩

/-- Untwisted component of `0`. -/
@[simp] theorem zero_untwisted :
    (0 : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj).untwisted = 0 := rfl

/-- Twisted component of `0`. -/
@[simp] theorem zero_twisted :
    (0 : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj).twisted = 0 := rfl

/-- Untwisted component of `1`. -/
@[simp] theorem one_untwisted :
    (1 : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj).untwisted = 1 := rfl

/-- Twisted component of `1`. -/
@[simp] theorem one_twisted :
    (1 : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj).twisted = 0 := rfl

/-- Untwisted component of `x + y`. -/
@[simp] theorem add_untwisted (x y : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (x + y).untwisted = x.untwisted + y.untwisted := rfl

/-- Twisted component of `x + y`. -/
@[simp] theorem add_twisted (x y : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (x + y).twisted = x.twisted + y.twisted := rfl

/-- Untwisted component of `-x`. -/
@[simp] theorem neg_untwisted (x : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (-x).untwisted = -x.untwisted := rfl

/-- Twisted component of `-x`. -/
@[simp] theorem neg_twisted (x : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (-x).twisted = -x.twisted := rfl

/-- Untwisted component of `x - y`. -/
@[simp] theorem sub_untwisted (x y : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (x - y).untwisted = x.untwisted - y.untwisted := rfl

/-- Twisted component of `x - y`. -/
@[simp] theorem sub_twisted (x y : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (x - y).twisted = x.twisted - y.twisted := rfl

/-- Untwisted component of `c • x`. -/
@[simp] theorem smul_untwisted (c : k) (x : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (c • x).untwisted = c • x.untwisted := rfl

/-- Twisted component of `c • x`. -/
@[simp] theorem smul_twisted (c : k) (x : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (c • x).twisted = c • x.twisted := rfl

/-- Untwisted component of `x * y`. -/
@[simp] theorem mul_untwisted [CharZero k] (x y : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (x * y).untwisted =
      x.untwisted * y.untwisted + twistMulSigma hi f hf_sym hf_disj (x.twisted * y.twisted) := rfl

/-- Twisted component of `x * y`. -/
@[simp] theorem mul_twisted [CharZero k] (x y : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (x * y).twisted =
      restrictMilnorZ2 hi f hf_sym hf_disj x.untwisted * y.twisted +
        x.twisted * restrictMilnorZ2 hi f hf_sym hf_disj y.untwisted := rfl

/-- Commutative ring structure on `OrbifoldJacobianZ2`. -/
noncomputable instance instCommRing [CharZero k] :
    CommRing (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp [mul_add, map_add] <;> ring
  right_distrib a b c := by ext <;> simp [add_mul, map_add] <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by
    let tw := twistMulSigma hi f hf_sym hf_disj
    let r := restrictMilnorZ2 hi f hf_sym hf_disj
    have htw (u : MilnorAlgebra f) (v : MilnorAlgebra (fixedRestrict _ f)) :
        tw (r u * v) = u * tw v := twistMulSigma_restrictMilnor_mul hi hf_sym hf_disj u v
    ext
    · simp only [mul_untwisted, mul_twisted, map_add, add_mul, mul_add]
      change (a.1 * b.1) * c.1 + tw (a.2 * b.2) * c.1 +
          (tw (r a.1 * b.2 * c.2) + tw (a.2 * r b.1 * c.2)) =
        a.1 * (b.1 * c.1) + a.1 * tw (b.2 * c.2) +
          (tw (a.2 * (r b.1 * c.2)) + tw (a.2 * (b.2 * r c.1)))
      rw [mul_comm (tw (a.2 * b.2)) c.1, ← htw c.1 (a.2 * b.2), ← htw a.1 (b.2 * c.2),
        show r c.1 * (a.2 * b.2) = a.2 * (b.2 * r c.1) by ring,
        show r a.1 * (b.2 * c.2) = r a.1 * b.2 * c.2 by ring,
        show a.2 * (r b.1 * c.2) = a.2 * r b.1 * c.2 by ring]
      ring
    · simp only [mul_untwisted, mul_twisted, map_add, map_mul, add_mul, mul_add]
      have hmid : r (tw (a.2 * b.2)) * c.2 = r (tw (b.2 * c.2)) * a.2 := by
        obtain ⟨u, hu⟩ := RingTheory.mkMilnor_surjective _ _ a.2
        obtain ⟨v, hv⟩ := RingTheory.mkMilnor_surjective _ _ b.2
        obtain ⟨w, hw⟩ := RingTheory.mkMilnor_surjective _ _ c.2
        rw [← hu, ← hv, ← hw]
        let f' := fixedRestrict (z2Weights (k := k) i₀ i₁) f
        change r (tw (mkMilnor f' u * mkMilnor f' v)) * mkMilnor f' w =
          r (tw (mkMilnor f' v * mkMilnor f' w)) * mkMilnor f' u
        dsimp only [tw, r, f']
        rw [← map_mul (mkMilnor _), ← map_mul (mkMilnor _),
          twistMulSigma_mkMilnor, twistMulSigma_mkMilnor]
        simp only [map_mul, restrictMilnorZ2_mkMilnor, fixedLocusRestrict_embedFixed]
        ring
      change (r a.1 * r b.1) * c.2 + r (tw (a.2 * b.2)) * c.2 +
          (r a.1 * b.2 * r c.1 + a.2 * r b.1 * r c.1) =
        r a.1 * (r b.1 * c.2) + r a.1 * (b.2 * r c.1) +
          (a.2 * (r b.1 * r c.1) + a.2 * r (tw (b.2 * c.2)))
      rw [mul_comm a.2 (r (tw (b.2 * c.2))), hmid]
      ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp [mul_comm]; ring

/-- $k$-algebra structure on `OrbifoldJacobianZ2`. -/
noncomputable instance instAlgebra [CharZero k] :
    Algebra k (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap k _ c, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun c d ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun c d ↦ by ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext <;> simp [Algebra.smul_def]

/-- Untwisted component of `algebraMap k _ c`. -/
@[simp] theorem algebraMap_untwisted [CharZero k] (c : k) :
    (algebraMap k (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) c).untwisted =
      algebraMap k _ c := rfl

/-- Twisted component of `algebraMap k _ c`. -/
@[simp] theorem algebraMap_twisted [CharZero k] (c : k) :
    (algebraMap k (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) c).twisted = 0 := rfl

/-- Untwisted component of a natural number cast in `OrbifoldJacobianZ2`. -/
@[simp] theorem natCast_untwisted [CharZero k] (m : ℕ) :
    (m : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj).untwisted = m := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.cast_succ, ih]

/-- Twisted component of a natural number cast in `OrbifoldJacobianZ2`. -/
@[simp] theorem natCast_twisted [CharZero k] (m : ℕ) :
    (m : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj).twisted = 0 := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.cast_succ, ih]

/-- Untwisted component of a numeral `OfNat.ofNat m` ($m \ge 2$) in `OrbifoldJacobianZ2`. -/
@[simp] theorem ofNat_untwisted [CharZero k] (m : ℕ) [m.AtLeastTwo] :
    (OfNat.ofNat m : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj).untwisted = OfNat.ofNat m :=
  natCast_untwisted (i₀ := i₀) (i₁ := i₁) (hi := hi) (f := f)
    (hf_sym := hf_sym) (hf_disj := hf_disj) m

/-- Twisted component of a numeral `OfNat.ofNat m` ($m \ge 2$) in `OrbifoldJacobianZ2`. -/
@[simp] theorem ofNat_twisted [CharZero k] (m : ℕ) [m.AtLeastTwo] :
    (OfNat.ofNat m : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj).twisted = 0 :=
  natCast_twisted (i₀ := i₀) (i₁ := i₁) (hi := hi) (f := f)
    (hf_sym := hf_sym) (hf_disj := hf_disj) m

/-- Untwisted component of a finite sum in `OrbifoldJacobianZ2`. -/
@[simp] theorem finset_sum_untwisted [CharZero k] {ι : Type*} (s : Finset ι)
    (F : ι → OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (∑ a ∈ s, F a).untwisted = ∑ a ∈ s, (F a).untwisted := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Twisted component of a finite sum in `OrbifoldJacobianZ2`. -/
@[simp] theorem finset_sum_twisted [CharZero k] {ι : Type*} (s : Finset ι)
    (F : ι → OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (∑ a ∈ s, F a).twisted = ∑ a ∈ s, (F a).twisted := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end AlgebraInstance

end OrbifoldJacobianZ2

/-! ### The $G$-action and $G$-invariant subalgebra $\mathrm{Jac}(f, G)$ -/

section OrbifoldActionAndInvariants

variable {k : Type*} [Field k] [CharZero k] {n : ℕ}

private lemma rescale_shklyarovHessianCoeff_z2 {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f : MvPolynomial (Fin n) k} (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    let g := z2Weights (k := k) i₀ i₁
    rescale g (shklyarovHessianCoeff g f i₀ i₀) = shklyarovHessianCoeff g f i₀ i₀ ∧
      rescale g (shklyarovHessianCoeff g f i₁ i₁) = shklyarovHessianCoeff g f i₁ i₁ := by
  let g := z2Weights (k := k) i₀ i₁
  have heven := even_of_rescale_z2 hi hf_sym hf_disj
  have hres (i : Fin n) (hgi : g i = -1) (hf_ev : ∀ d ∈ f.support, Even (d i))
      (hf_ev2 : ∀ d ∈ f.support, ∀ j ∈ ({i₀, i₁} : Finset (Fin n)), j ≠ i → Even (d j)) :
      rescale g (shklyarovHessianCoeff g f i i) = shklyarovHessianCoeff g f i i := by
    classical
    conv_lhs => rw [f.as_sum, shklyarovHessianCoeff_sum, map_sum]
    conv_rhs => rw [f.as_sum, shklyarovHessianCoeff_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨m, hm⟩ := hf_ev d hd
    rw [shklyarovHessianCoeff_monomial_even g i hgi d m (by omega), rescale_monomial]
    rcases m with _ | m
    · simp
    · have hprod1 : ((d - Finsupp.single i 2).prod fun j a ↦ g j ^ a) = 1 := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        refine Finset.prod_eq_one fun j _ ↦ ?_
        by_cases hj : j = i₀ ∨ j = i₁
        · have hgj : g j = -1 := by simp [g, z2Weights_apply, hj]
          have hev_j : Even ((d - Finsupp.single i 2 : Fin n →₀ ℕ) j) := by
            by_cases hji : j = i
            · subst hji; exact ⟨m, by simp [hm]; omega⟩
            · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, Nat.sub_zero]
              rcases hj with rfl | rfl <;> exact hf_ev2 d hd _ (by simp) hji
          rw [hgj, hev_j.neg_one_pow]
        · have hgj : g j = 1 := by simp [g, z2Weights_apply, hj]
          rw [hgj, one_pow]
      rw [hprod1, one_mul]
  refine ⟨hres i₀ (by simp [g, z2Weights_apply]) (fun d hd ↦ (heven d hd).1)
      (fun d hd j hj hji ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hj1
        · exact absurd rfl hji
        · rw [Finset.mem_singleton.mp hj1]; exact (heven d hd).2),
    hres i₁ (by simp [g, z2Weights_apply]) (fun d hd ↦ (heven d hd).2)
      (fun d hd j hj hji ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hj1
        · exact (heven d hd).1
        · exact absurd (Finset.mem_singleton.mp hj1) hji)⟩

/-- Action of the generator $g \in \mathbb{Z}/2\mathbb{Z}$ on $\mathrm{Jac}'(f, G)$:
$[\phi(x)] \xi_{\mathrm{id}} \mapsto [\phi(g(x))] \xi_{\mathrm{id}}$ and
$[\psi(x)] \xi_g \mapsto [\psi(x)] \xi_g$ (since $|I_g^c| = 2$ gives sign $(-1)^{-2} = 1$). -/
noncomputable def orbifoldAction {i₀ i₁ : Fin n} (hi : i₀ < i₁) (f : MvPolynomial (Fin n) k)
    (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj ≃ₐ[k]
      OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj := by
  let g := z2Weights (k := k) i₀ i₁
  let aut := milnorDiagAut g (z2Weights_isUnit i₀ i₁) f hf_sym
  have haut_sq : ∀ x : MilnorAlgebra f, aut (aut x) = x := fun x ↦ by
    obtain ⟨p, hp⟩ := RingTheory.mkMilnor_surjective _ f x
    rw [← hp]
    simp only [aut, milnorDiagAut_mkMilnor]
    rw [rescale_rescale_of_mul_eq_one (fun j ↦ congr_fun (z2Weights_mul_self i₀ i₁) j)]
  have haut_sig : aut (shklyarovSigmaZ2 (i₀ := i₀) (i₁ := i₁) f) =
      shklyarovSigmaZ2 (i₀ := i₀) (i₁ := i₁) f := by
    rw [shklyarovSigmaZ2_eq hi hf_disj, map_neg, map_mul, map_mul]
    obtain ⟨h0, h1⟩ := rescale_shklyarovHessianCoeff_z2 hi hf_sym hf_disj
    simp only [aut, milnorDiagAut_mkMilnor]
    rw [h0, h1]
  have haut_emb (r : MvPolynomial (FixedVar g) k) :
      aut (mkMilnor f (embedFixed g r)) = mkMilnor f (embedFixed g r) := by
    simp only [aut, milnorDiagAut_mkMilnor]
    congr 1
    rw [← AlgHom.comp_apply]
    have hcomp : (rescale g).comp (embedFixed g) = embedFixed g := algHom_ext fun j ↦ by
      simp [embedFixed_X, rescale_X, j.2]
    rw [hcomp]
  have hres_aut (x : MilnorAlgebra f) :
      restrictMilnorZ2 hi f hf_sym hf_disj (aut x) =
        restrictMilnorZ2 hi f hf_sym hf_disj x := by
    obtain ⟨p, hp⟩ := RingTheory.mkMilnor_surjective _ f x
    rw [← hp]
    simp only [aut, milnorDiagAut_mkMilnor, restrictMilnorZ2_mkMilnor]
    congr 1
    rw [← fixedLocusRestrictAlgHom_apply, ← fixedLocusRestrictAlgHom_apply, ← AlgHom.comp_apply]
    congr 1
    refine algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, rescale_X, map_mul, fixedLocusRestrictAlgHom_apply]
    by_cases hj : g j = 1
    · rw [fixedLocusRestrict_C, fixedLocusRestrict_X_of_eq_one hj, hj, map_one, one_mul]
    · rw [fixedLocusRestrict_X_of_ne_one hj, mul_zero]
  let fwd : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj →ₐ[k]
      OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj :=
    { toFun := fun x ↦ ⟨aut x.1, x.2⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y ↦ by
        ext
        · simp only [OrbifoldJacobianZ2.mul_untwisted, map_add, map_mul]
          congr 1
          obtain ⟨q, hq⟩ := RingTheory.mkMilnor_surjective _ (fixedRestrict g f) (x.2 * y.2)
          rw [← hq, twistMulSigma_mkMilnor, map_mul, haut_emb, haut_sig]
        · simp only [OrbifoldJacobianZ2.mul_twisted, hres_aut]
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp
      commutes' := fun c ↦ by
        ext
        · exact aut.commutes c
        · rfl }
  exact AlgEquiv.ofAlgHom fwd fwd
    (AlgHom.ext fun x ↦ by ext <;> [exact haut_sq x.1; rfl])
    (AlgHom.ext fun x ↦ by ext <;> [exact haut_sq x.1; rfl])

/-- Untwisted component of `orbifoldAction` is `milnorDiagAut` on `x.untwisted`. -/
@[simp]
theorem orbifoldAction_untwisted {i₀ i₁ : Fin n} (hi : i₀ < i₁) (f : MvPolynomial (Fin n) k)
    (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0)
    (x : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (orbifoldAction hi f hf_sym hf_disj x).untwisted =
      milnorDiagAut (z2Weights (k := k) i₀ i₁) (z2Weights_isUnit i₀ i₁) f hf_sym x.untwisted := by
  rw [orbifoldAction]; rfl

/-- Twisted component of `orbifoldAction` fixes `x.twisted` pointwise. -/
@[simp]
theorem orbifoldAction_twisted {i₀ i₁ : Fin n} (hi : i₀ < i₁) (f : MvPolynomial (Fin n) k)
    (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0)
    (x : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    (orbifoldAction hi f hf_sym hf_disj x).twisted = x.twisted := by
  rw [orbifoldAction]; rfl

/-- The orbifold action `orbifoldAction` is an involution ($g^2 = 1$). -/
@[simp]
theorem orbifoldAction_involutive {i₀ i₁ : Fin n} (hi : i₀ < i₁) (f : MvPolynomial (Fin n) k)
    (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0)
    (x : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    orbifoldAction hi f hf_sym hf_disj (orbifoldAction hi f hf_sym hf_disj x) = x := by
  ext
  · simp only [orbifoldAction_untwisted]
    obtain ⟨p, hp⟩ := RingTheory.mkMilnor_surjective _ f x.untwisted
    rw [← hp]
    simp only [milnorDiagAut_mkMilnor]
    rw [rescale_rescale_of_mul_eq_one (fun j ↦ congr_fun (z2Weights_mul_self i₀ i₁) j)]
  · simp

/-- The $G$-invariant orbifold Jacobian algebra $\mathrm{Jac}(f, G) = (\mathrm{Jac}'(f, G))^G$
for $G = \mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def OrbifoldJacobianInv {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    (f : MvPolynomial (Fin n) k) (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    Subalgebra k (OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :=
  AlgHom.equalizer (orbifoldAction hi f hf_sym hf_disj).toAlgHom (AlgHom.id k _)

/-- Definitional expansion of `OrbifoldJacobianInv`. -/
theorem orbifoldJacobianInv_def {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    (f : MvPolynomial (Fin n) k) (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    OrbifoldJacobianInv hi f hf_sym hf_disj =
      AlgHom.equalizer (orbifoldAction hi f hf_sym hf_disj).toAlgHom (AlgHom.id k _) := by rfl

/-- Membership in `OrbifoldJacobianInv` holds if and only if the untwisted component is
invariant under `milnorDiagAut`. -/
@[simp]
theorem mem_orbifoldJacobianInv_iff {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    (f : MvPolynomial (Fin n) k) (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0)
    (x : OrbifoldJacobianZ2 i₀ i₁ hi f hf_sym hf_disj) :
    x ∈ OrbifoldJacobianInv hi f hf_sym hf_disj ↔
      milnorDiagAut (z2Weights (k := k) i₀ i₁) (z2Weights_isUnit i₀ i₁) f hf_sym x.untwisted =
        x.untwisted := by
  rw [orbifoldJacobianInv_def, AlgHom.mem_equalizer, AlgHom.id_apply]
  change orbifoldAction hi f hf_sym hf_disj x = x ↔ _
  constructor
  · intro h; simpa using congrArg OrbifoldJacobianZ2.untwisted h
  · intro h; ext <;> [simpa using h; simp]

/-- Direct-sum $k$-linear equivalence
$\mathrm{Jac}(f, G) \simeq_k (\mathrm{Jac}(f))^G \times \mathrm{Jac}(f^g)$
(`main.tex`, line 1048). -/
noncomputable def orbifoldJacobianInvLinearEquiv {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    (f : MvPolynomial (Fin n) k) (hf_sym : rescale (z2Weights (k := k) i₀ i₁) f = f)
    (hf_disj : ∀ d ∈ f.support, d i₀ = 0 ∨ d i₁ = 0) :
    OrbifoldJacobianInv hi f hf_sym hf_disj ≃ₗ[k]
      (AlgHom.equalizer
          (milnorDiagAut (z2Weights (k := k) i₀ i₁) (z2Weights_isUnit i₀ i₁) f hf_sym).toAlgHom
          (AlgHom.id k _) ×
        MilnorAlgebra (fixedRestrict (z2Weights (k := k) i₀ i₁) f)) where
  toFun z :=
    (⟨z.1.untwisted, (mem_orbifoldJacobianInv_iff hi f hf_sym hf_disj z.1).mp z.2⟩, z.1.twisted)
  invFun p :=
    ⟨⟨p.1.1, p.2⟩, (mem_orbifoldJacobianInv_iff hi f hf_sym hf_disj ⟨p.1.1, p.2⟩).mpr p.1.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end OrbifoldActionAndInvariants

end Papers.arxiv_2405_17091
