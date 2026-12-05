module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxi Li, Zhongzhi Wang, "On propositional
   logic semirings", arXiv:2401.09043, https://arxiv.org/abs/2401.09043v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09043.SemiringAlgebra
public import Papers.arxiv_2401_09043.FiniteFree
public import Papers.arxiv_2401_09043.Groebner
public import Papers.arxiv_2401_09043.Deduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise

/-!
# Finite-Variable Gröbner–Shirshov Deduction Criterion

Formalization of the finite-variable Gröbner–Shirshov deduction criterion
(`Proposition \ref{finiteimplication}`, `main.tex`, lines 305–308)
and explicit Gröbner–Shirshov bases for lifted deduction ideals from Section 4 of Li and Wang,
*On propositional logic semirings* (`arXiv:2401.09043v1`), proved under standard Lean axioms:
1. **Lifted projection & deduction ideal**: `projXYToFinite`, compatibility
   `evalBoolSet_projXYToFinite`, and the lifted two-sided ideal `liftedDeduceIdeal`.
2. **Gröbner–Shirshov deduction criterion** (`Proposition \ref{finiteimplication}`):
   `finite_deduces_iff_reduces_zero_of_isGS` reduces `Γ ⊢ β` to Bokut–Chen–Mo reduction of
   `b - 1` to `0` modulo any Gröbner–Shirshov basis `R` of `liftedDeduceIdeal k n Γ`.
3. **Explicit Gröbner–Shirshov basis `relSetGamma`**:
   `exists_isGroebnerShirshovBasis_liftedDeduceIdeal` constructs a Gröbner–Shirshov basis for
   every `Γ` (`0 < n`) via `premiseMask n Γ`, with `finite_deduces_iff_sub_one_mem_idealSpan`.
4. **Order obstruction**: `not_exists_compat_strictOrder_finiteLogicSemiring` proves no nontrivial
   irreflexive relation on `FiniteLogicSemiring n` (`0 < n`) is compatible with addition.

## Main declarations
* `projXYToFinite`, `evalBoolSet_projXYToFinite`, `projXYToFinite_nfRig`: canonical projection.
* `liftedDeduceIdeal`, `liftedDeduceIdeal_def`: lifted semiring-algebra ideal `J(Γ)`.
* `finite_deduces_iff_reduces_zero_of_isGS`: Gröbner–Shirshov criterion (`Proposition 4.2`).
* `premiseMask`, `mem_premiseMask`, `relSetGamma`, `relSetGamma_def`,
  `exists_isGroebnerShirshovBasis_liftedDeduceIdeal`: explicit Gröbner–Shirshov basis for `J(Γ)`.
* `finite_deduces_iff_sub_one_mem_idealSpan`,
  `not_exists_compat_strictOrder_finiteLogicSemiring`: ideal criterion and order obstruction.

## Source correspondence
* Section 4, `Proposition \ref{finiteimplication}` (`main.tex`, lines 305–308): `projXYToFinite`,
  `liftedDeduceIdeal`, `finite_deduces_iff_reduces_zero_of_isGS`, `relSetGamma`,
  `exists_isGroebnerShirshovBasis_liftedDeduceIdeal`, `finite_deduces_iff_sub_one_mem_idealSpan`,
  `not_exists_compat_strictOrder_finiteLogicSemiring`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2401_09043

open scoped MonomialOrder

/-! ### Finite-variable Gröbner–Shirshov criterion (`Proposition \ref{finiteimplication}`) -/

section FiniteGroebner

/-- Canonical quotient projection `Rig[\tilde{X}_n ∪ Y_n] →+* S_c[X_n]` sending `x_i ↦ x_i`,
`x_i^c ↦ x_i^c`, and `y_k ↦ y_k`. -/
@[expose]
noncomputable def projXYToFinite (n : ℕ) : RigTilXY n →+* FiniteLogicSemiring n :=
  MvPolynomial.eval₂Hom (Nat.castRingHom _)
    (Sum.elim (varX n) (Sum.elim (varXc n) (minterm n)))

@[simp]
theorem projXYToFinite_varXAll (n : ℕ) (i : Fin n) :
    projXYToFinite n (varXAll n i) = varX n i :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)

@[simp]
theorem projXYToFinite_varXcAll (n : ℕ) (i : Fin n) :
    projXYToFinite n (varXcAll n i) = varXc n i :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inr (Sum.inl i))

@[simp]
theorem projXYToFinite_varYAll (n : ℕ) (k : Fin (2 ^ n)) :
    projXYToFinite n (varYAll n k) = minterm n k :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inr (Sum.inr k))

private theorem evalBoolSetXY_varXAll (n : ℕ) (i : Fin n) :
    evalBoolSetXY n (varXAll n i) = ⟨atomSet n i⟩ :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)

private theorem evalBoolSetXY_varXcAll (n : ℕ) (i : Fin n) :
    evalBoolSetXY n (varXcAll n i) = ⟨atomComplSet n i⟩ :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inr (Sum.inl i))

private theorem evalBoolSetXY_varYAll (n : ℕ) (k : Fin (2 ^ n)) :
    evalBoolSetXY n (varYAll n k) = ⟨{k}⟩ :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inr (Sum.inr k))

private theorem nfRig_eq (n : ℕ) (D : Finset (Fin (2 ^ n))) :
    nfRig n D = if D = Finset.univ then 1 else ∑ k ∈ D, varYAll n k := rfl

private theorem monomial_zero_one (n : ℕ) :
    (MvPolynomial.monomial (0 : (Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ) (1 : ℕ) : RigTilXY n) =
      1 := by
  simp [MvPolynomial.monomial_eq]

/-- `evalBoolSet n ∘ projXYToFinite n = evalBoolSetXY n`. -/
theorem evalBoolSet_projXYToFinite (n : ℕ) (s : RigTilXY n) :
    evalBoolSet n (projXYToFinite n s) = evalBoolSetXY n s := by
  have hhom : (evalBoolSet n).comp (projXYToFinite n) = evalBoolSetXY n := by
    refine MvPolynomial.ringHom_ext (fun a ↦ by simp) fun v ↦ ?_
    rcases v with i | i | k
    · change evalBoolSet n (projXYToFinite n (varXAll n i)) = evalBoolSetXY n (varXAll n i)
      rw [projXYToFinite_varXAll, evalBoolSet_varX, evalBoolSetXY_varXAll]
    · change evalBoolSet n (projXYToFinite n (varXcAll n i)) = evalBoolSetXY n (varXcAll n i)
      rw [projXYToFinite_varXcAll, evalBoolSet_varXc, evalBoolSetXY_varXcAll]
    · change evalBoolSet n (projXYToFinite n (varYAll n k)) = evalBoolSetXY n (varYAll n k)
      rw [projXYToFinite_varYAll, evalBoolSet_minterm, evalBoolSetXY_varYAll]
  exact DFunLike.congr_fun hhom s

/-- Projection of the canonical normal form `nfRig n D` equals `∑ k ∈ D, minterm n k`. -/
@[simp]
theorem projXYToFinite_nfRig (n : ℕ) (D : Finset (Fin (2 ^ n))) :
    projXYToFinite n (nfRig n D) = ∑ k ∈ D, minterm n k := by
  rw [nfRig_eq]; split_ifs with hD
  · subst hD; rw [map_one, sum_univ_minterm_eq_one]
  · rw [map_sum]; simp

private theorem evalBoolSetXY_sum_varYAll (n : ℕ) (D : Finset (Fin (2 ^ n))) :
    evalBoolSetXY n (∑ k ∈ D, varYAll n k) = ⟨D⟩ := by
  classical
  induction D using Finset.induction_on with
  | empty => exact BoolSemiring.ext (by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, evalBoolSetXY_varYAll, ih]
    exact BoolSemiring.ext (by ext; simp)

private theorem projXYToFinite_relSetR1 {n : ℕ} (hn : 0 < n) {u v : RigTilXY n}
    (h : (u, v) ∈ relSetR1 n) : projXYToFinite n u = projXYToFinite n v := by
  change relSetR1Mem n u v at h
  induction h using relSetR1Mem.rec with
  | r1 k => rw [map_mul, projXYToFinite_varYAll, minterm_mul_self]
  | r2 hkj =>
    rw [map_mul, projXYToFinite_varYAll, projXYToFinite_varYAll, map_zero,
      minterm_mul_of_ne n hkj]
  | r3 k => rw [map_add, projXYToFinite_varYAll, minterm_add_self hn]
  | r4 i => rw [projXYToFinite_varXAll, map_sum]; simp [varX_eq_sum_minterm]
  | r5 i => rw [projXYToFinite_varXcAll, map_sum]; simp [varXc_eq_sum_minterm]
  | r6 => rw [map_sum, map_one]; simp [sum_univ_minterm_eq_one]
  | r7 k => rw [map_add, map_one, projXYToFinite_varYAll, one_add_minterm_eq_one hn]
  | r8 => rw [map_add, map_one, one_add_one_eq_one hn]

private noncomputable def mapKerIdeal {k S T : Type*} [CommRing k] [CommSemiring S]
    [CommSemiring T] (φ : S →+* T) : SemiringAlgebraIdeal k S where
  toSubmodule :=
    { carrier := {g | SemiringAlgebra.map φ g = 0}
      zero_mem' := map_zero _
      add_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change SemiringAlgebra.map φ (g₁ + g₂) = 0; rw [map_add, h₁, h₂, add_zero]
      smul_mem' := fun c {g} hg ↦ by
        change SemiringAlgebra.map φ (c • g) = 0; rw [SemiringAlgebra.map_smul, hg, smul_zero] }
  mul_mem' := fun g {x} hx ↦ by
    change SemiringAlgebra.map φ (g * x) = 0; rw [map_mul, hx, mul_zero]
  mulMul_mem' := fun g {x} hx ↦ by
    change SemiringAlgebra.map φ (SemiringAlgebra.mulMul g x) = 0
    rw [SemiringAlgebra.map_mulMul, hx, SemiringAlgebra.mulMul_zero]

/-- The lifted two-sided semiring-algebra ideal `J(Γ)` in `SemiringAlgebra k (RigTilXY n)`
generated by `R_1` together with `{s - 1 | projXYToFinite n s ∈ Γ}`. -/
@[expose]
noncomputable def liftedDeduceIdeal (k : Type*) [CommRing k] (n : ℕ)
    (Γ : Set (FiniteLogicSemiring n)) : SemiringAlgebraIdeal k (RigTilXY n) :=
  SemiringAlgebraIdeal.idealSpan k
    (fun u v ↦ (u, v) ∈ relSetR1 n ∨ (projXYToFinite n u ∈ Γ ∧ v = 1))

/-- Unfolding lemma for `liftedDeduceIdeal`. -/
theorem liftedDeduceIdeal_def (k : Type*) [CommRing k] (n : ℕ)
    (Γ : Set (FiniteLogicSemiring n)) :
    liftedDeduceIdeal k n Γ =
      SemiringAlgebraIdeal.idealSpan k
        (fun u v ↦ (u, v) ∈ relSetR1 n ∨ (projXYToFinite n u ∈ Γ ∧ v = 1)) := rfl

private theorem sub_nfRig_mem_idealSpan_relSetR1 {n : ℕ} (hn : 0 < n) (k : Type*) [CommRing k]
    (s : RigTilXY n) :
    SemiringAlgebra.single s (1 : k) -
      SemiringAlgebra.single (nfRig n (evalBoolSetXY n s).val) 1 ∈
      SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ relSetR1 n) := by
  by_cases hk : Nontrivial k
  · exact sub_mem_idealSpan_of_reduces (reduces_relSetR1_normalForm hn k s)
  · rw [not_nontrivial_iff_subsingleton] at hk
    have h0 : SemiringAlgebra.single s (1 : k) -
        SemiringAlgebra.single (nfRig n (evalBoolSetXY n s).val) 1 = 0 := by
      ext t; exact Subsingleton.elim _ _
    rw [h0]; exact SemiringAlgebraIdeal.zero_mem _

private theorem single_sub_mem_lifted_of_deduceCon {n : ℕ} (hn : 0 < n) (k : Type*) [CommRing k]
    {Γ : Set (FiniteLogicSemiring n)} {s₁ s₂ : RigTilXY n}
    (h : deduceCon Γ (projXYToFinite n s₁) (projXYToFinite n s₂)) :
    SemiringAlgebra.single s₁ (1 : k) - SemiringAlgebra.single s₂ 1 ∈
      liftedDeduceIdeal k n Γ := by
  set I := liftedDeduceIdeal k n Γ
  let r : FiniteLogicSemiring n → RigTilXY n := fun α ↦ nfRig n (evalBoolSet n α).val
  have hleR1 : SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ relSetR1 n) ≤ I :=
    SemiringAlgebraIdeal.span_le.mpr fun x ⟨u, v, huv, hx⟩ ↦
      hx ▸ SemiringAlgebraIdeal.mem_idealSpan_of k (Or.inl huv)
  have hr_eq : ∀ s : RigTilXY n,
      SemiringAlgebra.single s (1 : k) -
        SemiringAlgebra.single (r (projXYToFinite n s)) 1 ∈ I := fun s ↦ by
    have hmem := hleR1 (sub_nfRig_mem_idealSpan_relSetR1 hn k s)
    rwa [← evalBoolSet_projXYToFinite] at hmem
  have hr_proj : ∀ α : FiniteLogicSemiring n, projXYToFinite n (r α) = α := fun α ↦ by
    simp only [r, projXYToFinite_nfRig]; exact (eq_sum_minterm_evalBoolSet hn α).symm
  have hr_one : r 1 = 1 := by simp [r, nfRig_eq]
  have hmain : ∀ {α β : FiniteLogicSemiring n}, deduceCon Γ α β →
      SemiringAlgebra.single (r α) (1 : k) - SemiringAlgebra.single (r β) 1 ∈ I := by
    intro α β hab
    rw [deduceCon_apply_iff] at hab
    change RingConGen.Rel (fun u v ↦ u ∈ Γ ∧ v = 1) α β at hab
    induction hab with
    | of u v huv =>
      rcases huv with ⟨hu, rfl⟩; rw [hr_one]
      exact SemiringAlgebraIdeal.mem_idealSpan_of k (Or.inr ⟨by rw [hr_proj]; exact hu, rfl⟩)
    | refl a => rw [sub_self]; exact SemiringAlgebraIdeal.zero_mem _
    | symm _ ih => rw [← neg_sub]; exact SemiringAlgebraIdeal.neg_mem ih
    | trans _ _ ih₁ ih₂ =>
      rename_i a b c _ _
      rw [← sub_add_sub_cancel (SemiringAlgebra.single (r a) (1 : k))
        (SemiringAlgebra.single (r b) 1) (SemiringAlgebra.single (r c) 1)]
      exact SemiringAlgebraIdeal.add_mem ih₁ ih₂
    | @add a b c d _ _ ih₁ ih₂ =>
      have h1 : SemiringAlgebra.single (r a + r c) (1 : k) -
          SemiringAlgebra.single (r (a + c)) 1 ∈ I := by
        simpa only [map_add, hr_proj] using hr_eq (r a + r c)
      have h2 : SemiringAlgebra.single (r b + r d) (1 : k) -
          SemiringAlgebra.single (r (b + d)) 1 ∈ I := by
        simpa only [map_add, hr_proj] using hr_eq (r b + r d)
      have h3 := SemiringAlgebraIdeal.add_mem (SemiringAlgebraIdeal.mul_mem_right _ ih₁
        (SemiringAlgebra.single (r c) 1)) (SemiringAlgebraIdeal.mul_mem_left _
        (SemiringAlgebra.single (r b) 1) ih₂)
      have h3' : SemiringAlgebra.single (r a + r c) (1 : k) -
          SemiringAlgebra.single (r b + r d) 1 ∈ I := by
        simpa [sub_mul, mul_sub] using h3
      simpa only [neg_sub, sub_add_sub_cancel] using SemiringAlgebraIdeal.add_mem
        (SemiringAlgebraIdeal.add_mem (SemiringAlgebraIdeal.neg_mem h1) h3') h2
    | @mul a b c d _ _ ih₁ ih₂ =>
      have h1 : SemiringAlgebra.single (r a * r c) (1 : k) -
          SemiringAlgebra.single (r (a * c)) 1 ∈ I := by
        simpa only [map_mul, hr_proj] using hr_eq (r a * r c)
      have h2 : SemiringAlgebra.single (r b * r d) (1 : k) -
          SemiringAlgebra.single (r (b * d)) 1 ∈ I := by
        simpa only [map_mul, hr_proj] using hr_eq (r b * r d)
      have h3 := SemiringAlgebraIdeal.add_mem (SemiringAlgebraIdeal.mulMul_mem_right _ ih₁
        (SemiringAlgebra.single (r c) 1)) (SemiringAlgebraIdeal.mulMul_mem_left _
        (SemiringAlgebra.single (r b) 1) ih₂)
      have h3' : SemiringAlgebra.single (r a * r c) (1 : k) -
          SemiringAlgebra.single (r b * r d) 1 ∈ I := by
        simpa [SemiringAlgebra.sub_mulMul, SemiringAlgebra.mulMul_sub] using h3
      simpa only [neg_sub, sub_add_sub_cancel] using SemiringAlgebraIdeal.add_mem
        (SemiringAlgebraIdeal.add_mem (SemiringAlgebraIdeal.neg_mem h1) h3') h2
  have hmid := SemiringAlgebraIdeal.add_mem (hr_eq s₁) (hmain h)
  rw [sub_add_sub_cancel] at hmid
  have htot := SemiringAlgebraIdeal.sub_mem hmid (hr_eq s₂)
  rwa [sub_sub_sub_cancel_right] at htot

private theorem deduceCon_of_single_sub_mem_lifted {n : ℕ} (hn : 0 < n) (k : Type*)
    [CommRing k] [Nontrivial k] {Γ : Set (FiniteLogicSemiring n)} {s₁ s₂ : RigTilXY n}
    (h : SemiringAlgebra.single s₁ (1 : k) - SemiringAlgebra.single s₂ 1 ∈
      liftedDeduceIdeal k n Γ) :
    deduceCon Γ (projXYToFinite n s₁) (projXYToFinite n s₂) := by
  let π : RigTilXY n →+* (deduceCon Γ).Quotient := (deduceCon Γ).mk'.comp (projXYToFinite n)
  have hle : liftedDeduceIdeal k n Γ ≤ mapKerIdeal π := by
    refine SemiringAlgebraIdeal.span_le.mpr ?_
    rintro x ⟨u, v, huv | ⟨hu, rfl⟩, rfl⟩
    · change SemiringAlgebra.map π (SemiringAlgebra.single u 1 - SemiringAlgebra.single v 1) = 0
      rw [map_sub, SemiringAlgebra.map_single, SemiringAlgebra.map_single]
      simp only [π, RingHom.comp_apply, projXYToFinite_relSetR1 hn huv, sub_self]
    · change SemiringAlgebra.map π (SemiringAlgebra.single u 1 - SemiringAlgebra.single 1 1) = 0
      rw [map_sub, SemiringAlgebra.map_single, SemiringAlgebra.map_single]
      have hproj : π u = π 1 := by
        simp only [π, RingHom.comp_apply, map_one]
        exact Quotient.sound (RingConGen.Rel.of _ _ ⟨hu, rfl⟩)
      rw [hproj, sub_self]
  have hker : SemiringAlgebra.map π (SemiringAlgebra.single s₁ (1 : k) -
      SemiringAlgebra.single s₂ 1) = 0 := hle h
  rw [map_sub, SemiringAlgebra.map_single, SemiringAlgebra.map_single, sub_eq_zero] at hker
  exact (deduceCon Γ).eq.mp ((SemiringAlgebra.single_left_inj (one_ne_zero (α := k))).mp hker)

/-- **Proposition 4.2** (`Proposition \ref{finiteimplication}`, `main.tex`, lines 305–308):
given any Gröbner–Shirshov basis `R` of the lifted ideal `liftedDeduceIdeal k n Γ` in
`SemiringAlgebra k (RigTilXY n)`, `Γ ⊢ β` iff `b - 1` reduces to `0` modulo `R` for any
representative `b` of `β`. -/
theorem finite_deduces_iff_reduces_zero_of_isGS {n : ℕ} (hn : 0 < n) (k : Type*)
    [CommRing k] [Nontrivial k] {Γ : Set (FiniteLogicSemiring n)}
    {R : Set (RigTilXY n × RigTilXY n)}
    (hspan : SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ R) = liftedDeduceIdeal k n Γ)
    (hgs : IsGroebnerShirshovBasis k R) {β : FiniteLogicSemiring n} {b : RigTilXY n}
    (hb : projXYToFinite n b = β) :
    Deduces Γ β ↔
      Reduces R (SemiringAlgebra.single b (1 : k) - SemiringAlgebra.single 1 1) 0 := by
  constructor
  · intro hd
    rw [deduces_def] at hd
    have hmem : SemiringAlgebra.single b (1 : k) - SemiringAlgebra.single 1 1 ∈
        SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ R) := by
      rw [hspan]; refine single_sub_mem_lifted_of_deduceCon hn k ?_; rw [hb, map_one]; exact hd
    exact (isGroebnerShirshovBasis_iff_reduces_zero k R).mp hgs _ hmem
  · intro hred
    have hmem : SemiringAlgebra.single b (1 : k) - SemiringAlgebra.single 1 1 ∈
        liftedDeduceIdeal k n Γ := by
      rw [← hspan]; exact mem_idealSpan_of_reduces_zero hred
    have hcon := deduceCon_of_single_sub_mem_lifted hn k hmem
    rwa [hb, map_one, ← deduces_def] at hcon

/-- The intersection `M(Γ) = ⋂_{α ∈ Γ} evalBoolSet(α)` of support sets for premises `Γ`. -/
@[expose]
noncomputable def premiseMask (n : ℕ) (Γ : Set (FiniteLogicSemiring n)) :
    Finset (Fin (2 ^ n)) :=
  @Finset.filter (Fin (2 ^ n)) (fun k ↦ ∀ α ∈ Γ, k ∈ (evalBoolSet n α).val)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `premiseMask`: `k ∈ premiseMask n Γ` iff `k` lies in the
characteristic set of every premise `α ∈ Γ`. -/
theorem mem_premiseMask {n : ℕ} {Γ : Set (FiniteLogicSemiring n)} {k : Fin (2 ^ n)} :
    k ∈ premiseMask n Γ ↔ ∀ α ∈ Γ, k ∈ (evalBoolSet n α).val := by
  simp [premiseMask]

/-- Explicit Gröbner–Shirshov rule set `relSetGamma n Γ` for `liftedDeduceIdeal k n Γ`, adjoining
to `relSetR1 n` the annihilation rules `(y_k, 0)` for `k ∉ M(Γ)` and either `(∑_{j ∈ M(Γ)} y_j, 1)`
when `M(Γ)` is nonempty or `(1, 0)` when `M(Γ) = ∅`. -/
@[expose]
noncomputable def relSetGamma (n : ℕ) (Γ : Set (FiniteLogicSemiring n)) :
    Set (RigTilXY n × RigTilXY n) :=
  relSetR1 n ∪
    {p | ∃ k : Fin (2 ^ n), k ∉ premiseMask n Γ ∧ p = (varYAll n k, 0)} ∪
    if (premiseMask n Γ).Nonempty then {(∑ j ∈ premiseMask n Γ, varYAll n j, 1)} else {(1, 0)}

/-- Unfolding lemma for `relSetGamma`. -/
theorem relSetGamma_def (n : ℕ) (Γ : Set (FiniteLogicSemiring n)) :
    relSetGamma n Γ =
      relSetR1 n ∪
        {p | ∃ k : Fin (2 ^ n), k ∉ premiseMask n Γ ∧ p = (varYAll n k, 0)} ∪
        if (premiseMask n Γ).Nonempty then
          {(∑ j ∈ premiseMask n Γ, varYAll n j, 1)}
        else {(1, 0)} := rfl

private theorem rigMonomialOrder_zero_lt_single (n : ℕ) (v : Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) :
    (0 : (Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ) ≺[rigMonomialOrder n] Finsupp.single v 1 := by
  have hle : (0 : (Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ) ≤ Finsupp.single v 1 := bot_le
  have hne : (0 : (Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ) ≠ Finsupp.single v 1 := fun h ↦ by
    have := congrArg (fun f ↦ f v) h; simp at this
  exact lt_of_le_of_ne ((rigMonomialOrder n).toSyn_monotone hle)
    (fun h ↦ hne ((rigMonomialOrder n).toSyn.injective h))

private theorem sum_varYAll_coeff {n : ℕ} (D : Finset (Fin (2 ^ n)))
    (q : (Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ) :
    (∑ j ∈ D, varYAll n j).coeff q =
      if ∃ j ∈ D, q = Finsupp.single (Sum.inr (Sum.inr j)) 1 then 1 else 0 := by
  classical
  rw [MvPolynomial.coeff_sum]; split_ifs with hex
  · obtain ⟨j, hjD, rfl⟩ := hex
    rw [Finset.sum_eq_single j]
    · change (MvPolynomial.X (Sum.inr (Sum.inr j)) : RigTilXY n).coeff _ = 1
      simp [MvPolynomial.coeff_X]
    · intro j' _ hj'j
      change (MvPolynomial.X (Sum.inr (Sum.inr j')) : RigTilXY n).coeff _ = 0
      rw [MvPolynomial.coeff_X]; split_ifs with h
      · have h1 := congrArg (fun f ↦ f (Sum.inr (Sum.inr j'))) h
        rw [Finsupp.single_eq_of_ne (fun h' ↦ hj'j (Sum.inr.inj (Sum.inr.inj h')))] at h1
        simp at h1
      · rfl
    · intro h; exact absurd hjD h
  · refine Finset.sum_eq_zero fun j hjD ↦ ?_
    change (MvPolynomial.X (Sum.inr (Sum.inr j)) : RigTilXY n).coeff q = 0
    rw [MvPolynomial.coeff_X]; split_ifs with h
    · exact absurd ⟨j, hjD, h.symm⟩ hex
    · rfl

private theorem rigLt_one_sum_varYAll {n : ℕ} {D : Finset (Fin (2 ^ n))} (hD : D.Nonempty) :
    rigLt n 1 (∑ j ∈ D, varYAll n j) := by
  obtain ⟨k, hk⟩ := hD
  have hex : ∃ j ∈ D,
      (Finsupp.single (Sum.inr (Sum.inr k)) 1 : (Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ) =
        Finsupp.single (Sum.inr (Sum.inr j)) 1 := ⟨k, hk, rfl⟩
  have hcoeff : (∑ j ∈ D, varYAll n j).coeff (Finsupp.single (Sum.inr (Sum.inr k)) 1) = 1 := by
    rw [sum_varYAll_coeff]; simp [hex]
  have hne : (∑ j ∈ D, varYAll n j) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : RigTilXY n ↦ p.coeff (Finsupp.single (Sum.inr (Sum.inr k)) 1)) h0
    rw [hcoeff] at this; simp at this
  refine rigLt_of_degree_lt hne (Or.inr ?_)
  rw [(rigMonomialOrder n).degree_one]
  exact lt_of_lt_of_le (rigMonomialOrder_zero_lt_single n (Sum.inr (Sum.inr k)))
    ((rigMonomialOrder n).le_degree
      (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)))

private def boolSetRestrHom {α : Type*} [Fintype α] [DecidableEq α] (M : Finset α) :
    BoolSet α →+* BoolSet {x : α // x ∈ M} where
  toFun D := ⟨D.val.subtype (· ∈ M)⟩
  map_zero' := BoolSemiring.ext (by ext ⟨x, _⟩; simp)
  map_one' := BoolSemiring.ext (by ext ⟨x, hx⟩; simp)
  map_add' D₁ D₂ := BoolSemiring.ext (by ext ⟨x, _⟩; simp)
  map_mul' D₁ D₂ := BoolSemiring.ext (by ext ⟨x, _⟩; simp)

private theorem rigLt_one_imp_eq_zero {n : ℕ} {t : RigTilXY n} (h : rigLt n t 1) : t = 0 := by
  rw [rigLt_iff] at h; obtain ⟨m, hm, hlt⟩ := h
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : RigTilXY n).coeff m = 0 := by simp [MvPolynomial.coeff_one, Ne.symm hne]
    omega
  subst hm0
  have ht0 : t.coeff 0 = 0 := by simp at hlt; omega
  ext m'; by_cases hm' : m' = 0
  · subst hm'; simpa using ht0
  · have hpos : (0 : (Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ) ≺[rigMonomialOrder n] m' :=
      lt_of_le_of_ne ((rigMonomialOrder n).toSyn_monotone bot_le)
        (fun h ↦ hm' ((rigMonomialOrder n).toSyn.injective h.symm))
    rw [hm m' hpos, MvPolynomial.coeff_one]; simp [Ne.symm hm']

private theorem coeff_zero_of_inter_ne {n : ℕ} {M D : Finset (Fin (2 ^ n))} (hDM : D ≠ M)
    {t : RigTilXY n} (ht : (evalBoolSetXY n t).val ∩ M = D) : t.coeff 0 = 0 := by
  by_contra h0
  have h1 : 1 ≤ t.coeff 0 := Nat.pos_of_ne_zero h0
  have hmem : ∀ x : Fin (2 ^ n), x ∈ (evalBoolSetXY n t).val := fun x ↦ by
    have h0mem : (0 : (Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ) ∈ t.support :=
      MvPolynomial.mem_support_iff.mpr h0
    have hsplit : t = MvPolynomial.monomial 0 (t.coeff 0) +
        ∑ m ∈ t.support.erase 0, MvPolynomial.monomial m (t.coeff m) := by
      conv_lhs => rw [MvPolynomial.as_sum t, ← Finset.add_sum_erase _ _ h0mem]
    rw [hsplit, map_add, BoolSemiring.val_add]
    refine Finset.mem_union_left _ ?_
    have hC : MvPolynomial.monomial (0 : (Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ) (t.coeff 0) =
        MvPolynomial.C (t.coeff 0) := by simp [MvPolynomial.monomial_eq]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h1
    rw [hC, hc, add_comm, map_add (MvPolynomial.C : ℕ →+* RigTilXY n) c 1, map_one,
      map_add, BoolSemiring.val_add, map_one, BoolSemiring.val_one]
    exact Finset.mem_union_right _ (Finset.mem_univ x)
  have huniv : (evalBoolSetXY n t).val = Finset.univ := by ext x; simp [hmem x]
  rw [huniv, Finset.univ_inter] at ht; exact hDM ht.symm

private theorem not_rigLt_sum_varYAll_of_inter_eq {n : ℕ} {M D : Finset (Fin (2 ^ n))}
    (hDM : D ≠ M) {t : RigTilXY n} (ht : (evalBoolSetXY n t).val ∩ M = D) :
    ¬ rigLt n t (∑ j ∈ D, varYAll n j) := by
  intro hlt
  have ht0 : t.coeff 0 = 0 := coeff_zero_of_inter_ne hDM ht
  rw [rigLt_iff] at hlt; obtain ⟨m, hmgt, hmlt⟩ := hlt
  have hex_m : ∃ j ∈ D, m = Finsupp.single (Sum.inr (Sum.inr j)) 1 := by
    by_contra hno; rw [sum_varYAll_coeff] at hmlt; simp only [hno, ↓reduceIte] at hmlt; omega
  obtain ⟨j, hjD, rfl⟩ := hex_m
  have hex_self : ∃ j' ∈ D,
      (Finsupp.single (Sum.inr (Sum.inr j)) 1 : (Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ) =
        Finsupp.single (Sum.inr (Sum.inr j')) 1 := ⟨j, hjD, rfl⟩
  rw [sum_varYAll_coeff] at hmlt; simp only [hex_self, ↓reduceIte] at hmlt
  have htm0 : t.coeff (Finsupp.single (Sum.inr (Sum.inr j)) 1) = 0 := by omega
  have hj_ev : j ∈ (evalBoolSetXY n t).val := (Finset.mem_inter.mp (ht.symm ▸ hjD)).1
  have hmem_sum : ∀ (S : Finset ((Fin n ⊕ Fin n ⊕ Fin (2 ^ n)) →₀ ℕ)),
      j ∈ (evalBoolSetXY n (∑ q ∈ S, MvPolynomial.monomial q (t.coeff q))).val →
      ∃ q ∈ S, j ∈ (evalBoolSetXY n (MvPolynomial.monomial q (t.coeff q))).val := by
    classical intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, map_add, BoolSemiring.val_add, Finset.mem_union]
      rintro (h1 | h2)
      · exact ⟨a, Finset.mem_insert_self a S, h1⟩
      · obtain ⟨q, hq, hqj⟩ := ih h2; exact ⟨q, Finset.mem_insert_of_mem hq, hqj⟩
  obtain ⟨q, hq_supp, hqj⟩ := hmem_sum t.support (MvPolynomial.as_sum t ▸ hj_ev)
  have hq_ne0 : q ≠ 0 := fun h ↦ MvPolynomial.mem_support_iff.mp hq_supp (h ▸ ht0)
  have hq_nem : q ≠ Finsupp.single (Sum.inr (Sum.inr j)) 1 :=
    fun h ↦ MvPolynomial.mem_support_iff.mp hq_supp (h ▸ htm0)
  have hq_gt : Finsupp.single (Sum.inr (Sum.inr j)) 1 ≺[rigMonomialOrder n] q := by
    by_cases hxy : ∃ v, q v ≠ 0 ∧ ((∃ i, v = Sum.inl i) ∨ (∃ i, v = Sum.inr (Sum.inl i)))
    · obtain ⟨v, hvq, hv_kind⟩ := hxy
      have hle := (rigMonomialOrder n).toSyn_monotone
        (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hvq))
      rcases hv_kind with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact lt_of_lt_of_le (lt_trans (rigMonomialOrder_varXc_gt_varY n i j)
          (rigMonomialOrder_varX_gt_varXc n i i)) hle
      · exact lt_of_lt_of_le (rigMonomialOrder_varXc_gt_varY n i j) hle
    · push Not at hxy
      have hsupp_eq : ∀ v ∈ q.support, v = Sum.inr (Sum.inr j) := fun v hv ↦ by
        have hv0 : q v ≠ 0 := Finsupp.mem_support_iff.mp hv
        rcases v with i | i | k
        · exact absurd rfl ((hxy (Sum.inl i) hv0).1 i)
        · exact absurd rfl ((hxy (Sum.inr (Sum.inl i)) hv0).2 i)
        · have hpow : MvPolynomial.X (Sum.inr (Sum.inr k)) *
              (MvPolynomial.X (Sum.inr (Sum.inr k)) : RigTilXY n) ^
                (q (Sum.inr (Sum.inr k)) - 1) =
              (MvPolynomial.X (Sum.inr (Sum.inr k)) : RigTilXY n) ^
                q (Sum.inr (Sum.inr k)) := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)]
          have hmul_fac : ∃ p : RigTilXY n,
              MvPolynomial.monomial q (t.coeff q) = varYAll n k * p := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod, ← Finset.mul_prod_erase _ _ hv, ← hpow]
            refine ⟨MvPolynomial.C (t.coeff q) *
              ((MvPolynomial.X (Sum.inr (Sum.inr k)) : RigTilXY n) ^
                (q (Sum.inr (Sum.inr k)) - 1) *
                ∏ w ∈ q.support.erase (Sum.inr (Sum.inr k)),
                  (MvPolynomial.X w : RigTilXY n) ^ q w), ?_⟩
            change _ = MvPolynomial.X (Sum.inr (Sum.inr k)) * _; ring
          obtain ⟨p, hp⟩ := hmul_fac
          rw [hp, map_mul, BoolSemiring.val_mul, evalBoolSetXY_varYAll] at hqj
          rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hqj).1]
      have hq_single : q = Finsupp.single (Sum.inr (Sum.inr j)) (q (Sum.inr (Sum.inr j))) := by
        ext v; by_cases hv : v = Sum.inr (Sum.inr j)
        · subst hv; simp
        · rw [Finsupp.single_eq_of_ne hv]; by_contra hv0
          exact hv (hsupp_eq v (Finsupp.mem_support_iff.mpr hv0))
      have hr1 : 1 ≤ q (Sum.inr (Sum.inr j)) := by
        by_contra hlt1
        have h0 : q (Sum.inr (Sum.inr j)) = 0 := by omega
        rw [h0, Finsupp.single_zero] at hq_single; exact hq_ne0 hq_single
      exact lt_of_le_of_ne
        ((rigMonomialOrder n).toSyn_monotone (hq_single ▸ Finsupp.single_le_iff.mpr (by simpa)))
        (fun h ↦ hq_nem ((rigMonomialOrder n).toSyn.injective h.symm))
  have hq_not_s : ¬ ∃ j' ∈ D, q = Finsupp.single (Sum.inr (Sum.inr j')) 1 := by
    rintro ⟨j', _, rfl⟩
    have hmon_eq : MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inr j')) (1 : ℕ))
        (t.coeff (Finsupp.single (Sum.inr (Sum.inr j')) 1)) =
        MvPolynomial.C (t.coeff (Finsupp.single (Sum.inr (Sum.inr j')) 1)) * varYAll n j' := by
      have hvarY : varYAll n j' = (MvPolynomial.X (Sum.inr (Sum.inr j')) : RigTilXY n) := rfl
      rw [hvarY, MvPolynomial.monomial_eq]; simp
    rw [hmon_eq, map_mul, BoolSemiring.val_mul, evalBoolSetXY_varYAll] at hqj
    have hjj' : j = j' := Finset.mem_singleton.mp (Finset.mem_inter.mp hqj).2
    subst hjj'; exact lt_irrefl _ hq_gt
  have hcoef_eq := hmgt q hq_gt
  rw [sum_varYAll_coeff] at hcoef_eq; simp only [hq_not_s, ↓reduceIte] at hcoef_eq
  exact MvPolynomial.mem_support_iff.mp hq_supp hcoef_eq

private theorem map_boolSetRestrHom_eq_zero {n : ℕ} (hn : 0 < n) (k : Type*) [CommRing k]
    (Γ : Set (FiniteLogicSemiring n)) {f : SemiringAlgebra k (RigTilXY n)}
    (hf : f ∈ SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ relSetGamma n Γ)) :
    SemiringAlgebra.map
      ((boolSetRestrHom (premiseMask n Γ)).comp (evalBoolSetXY n)) f = 0 := by
  let M := premiseMask n Γ
  let φ : RigTilXY n →+* BoolSet {x : Fin (2 ^ n) // x ∈ M} :=
    (boolSetRestrHom M).comp (evalBoolSetXY n)
  have hle : SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ relSetGamma n Γ) ≤
      mapKerIdeal φ := by
    refine SemiringAlgebraIdeal.span_le.mpr ?_
    rintro x ⟨u, v, huv, rfl⟩
    change SemiringAlgebra.map φ (SemiringAlgebra.single u 1 - SemiringAlgebra.single v 1) = 0
    rw [map_sub, SemiringAlgebra.map_single, SemiringAlgebra.map_single]
    have heq : φ u = φ v := by
      by_cases hM : M.Nonempty
      · rcases huv with (hR1 | ⟨j, hj, hpair⟩) | htop
        · simp only [φ, RingHom.comp_apply, ← evalBoolSet_projXYToFinite,
            projXYToFinite_relSetR1 hn hR1]
        · injection hpair with hu hv; subst hu hv
          apply BoolSemiring.ext; ext ⟨x, hx⟩
          simp only [φ, RingHom.comp_apply, boolSetRestrHom, RingHom.coe_mk,
            MonoidHom.coe_mk, OneHom.coe_mk, evalBoolSetXY_varYAll, map_zero,
            BoolSemiring.val_zero, Finset.bot_eq_empty, Finset.mem_subtype,
            Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro rfl; exact hj hx
        · have hM' : (premiseMask n Γ).Nonempty := hM
          simp only [hM', ↓reduceIte, Set.mem_singleton_iff] at htop
          injection htop with hu hv; subst hu hv; dsimp only [φ]
          rw [RingHom.comp_apply, RingHom.comp_apply, evalBoolSetXY_sum_varYAll, map_one]
          apply BoolSemiring.ext; ext ⟨x, hx⟩; simp only [boolSetRestrHom, RingHom.coe_mk,
            MonoidHom.coe_mk, OneHom.coe_mk, Finset.mem_subtype, BoolSemiring.val_one,
            Finset.top_eq_univ, Finset.mem_univ, iff_true]
          exact hx
      · have hM0 : M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM
        apply BoolSemiring.ext; ext ⟨x, hx⟩
        rw [hM0] at hx; exact absurd hx (Finset.notMem_empty x)
    rw [heq, sub_self]
  exact hle hf

private theorem exists_ne_map_eq_of_map_eq_zero {k S T : Type*} [CommRing k]
    [CommSemiring S] [CommSemiring T] {φ : S →+* T} {f : SemiringAlgebra k S}
    (hker : SemiringAlgebra.map φ f = 0) {s : S} (hs : s ∈ f.toFinsupp.support) :
    ∃ t ∈ f.toFinsupp.support, t ≠ s ∧ φ t = φ s := by
  classical
  by_contra hno; push Not at hno
  have hcoeff_zero : (SemiringAlgebra.map φ f).coeff (φ s) = 0 := by
    rw [hker, SemiringAlgebra.coeff_zero]
  have hmap_val : (SemiringAlgebra.map φ f).coeff (φ s) = f.coeff s := by
    change (Finsupp.mapDomain φ f.toFinsupp) (φ s) = f.toFinsupp s
    conv_lhs => rw [← Finsupp.sum_single f.toFinsupp, Finsupp.mapDomain_sum, Finsupp.sum_apply]
    rw [Finsupp.sum, Finset.sum_eq_single s]
    · simp
    · intro t ht hts
      have hne : φ t ≠ φ s := hno t ht hts
      simp [Finsupp.mapDomain_single, hne]
    · intro h; exact absurd hs h
  rw [hcoeff_zero] at hmap_val
  exact Finsupp.mem_support_iff.mp hs hmap_val.symm

/-- Existence of a Gröbner–Shirshov basis for `liftedDeduceIdeal k n Γ`: `relSetGamma n Γ`
generates `liftedDeduceIdeal k n Γ` and is a Gröbner–Shirshov basis for every `Γ` (`0 < n`). -/
theorem exists_isGroebnerShirshovBasis_liftedDeduceIdeal {n : ℕ} (hn : 0 < n) (k : Type*)
    [CommRing k] (Γ : Set (FiniteLogicSemiring n)) :
    SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ relSetGamma n Γ) =
      liftedDeduceIdeal k n Γ ∧ IsGroebnerShirshovBasis k (relSetGamma n Γ) := by
  set M := premiseMask n Γ
  set R := relSetGamma n Γ
  have hR1_sub : relSetR1 n ⊆ R := fun p hp ↦ Or.inl (Or.inl hp)
  have hmin_zero : ∀ j : Fin (2 ^ n), j ∉ M → deduceCon Γ (minterm n j) 0 := by
    intro j hj; rw [mem_premiseMask] at hj; push Not at hj
    obtain ⟨α, hαΓ, hjα⟩ := hj
    have hmul : minterm n j * α = 0 := by
      apply (finiteLogicSemiringEquivBoolSet hn).injective
      rw [finiteLogicSemiringEquivBoolSet_apply, finiteLogicSemiringEquivBoolSet_apply,
        map_mul, evalBoolSet_minterm, map_zero]
      apply BoolSemiring.ext; ext x
      simp only [BoolSemiring.val_mul, Finset.mem_inter, Finset.mem_singleton,
        BoolSemiring.val_zero, Finset.bot_eq_empty, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact hjα
    have h1 := (deduceCon Γ).mul ((deduceCon Γ).refl (minterm n j))
      (RingConGen.Rel.of α 1 ⟨hαΓ, rfl⟩)
    rw [hmul, mul_one] at h1; exact (deduceCon Γ).symm h1
  have hsum_compl_zero : deduceCon Γ (∑ j ∈ Mᶜ, minterm n j) 0 := by
    classical
    refine Finset.sum_induction (minterm n) (fun x ↦ deduceCon Γ x 0)
      (fun x y hx hy ↦ by simpa using (deduceCon Γ).add hx hy)
      ((deduceCon Γ).refl 0) (fun j hj ↦ hmin_zero j (Finset.mem_compl.mp hj))
  have hsumM_one : deduceCon Γ (∑ j ∈ M, minterm n j) 1 := by
    have hpart : (∑ j ∈ M, minterm n j) + ∑ j ∈ Mᶜ, minterm n j = 1 := by
      rw [sum_minterm_union hn, Finset.union_compl, sum_univ_minterm_eq_one]
    have h1 := (deduceCon Γ).add ((deduceCon Γ).refl (∑ j ∈ M, minterm n j)) hsum_compl_zero
    rw [hpart, add_zero] at h1; exact (deduceCon Γ).symm h1
  have hspan : SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ R) =
      liftedDeduceIdeal k n Γ := by
    apply le_antisymm
    · refine SemiringAlgebraIdeal.span_le.mpr ?_
      rintro x ⟨u, v, huv, rfl⟩
      refine single_sub_mem_lifted_of_deduceCon hn k ?_
      rcases huv with (hR1 | ⟨j, hj, hpair⟩) | htop
      · rw [projXYToFinite_relSetR1 hn hR1]; exact (deduceCon Γ).refl _
      · injection hpair with hu hv; subst hu hv
        rw [projXYToFinite_varYAll, map_zero]; exact hmin_zero j hj
      · split_ifs at htop with hM <;> rw [Set.mem_singleton_iff] at htop <;>
          injection htop with hu hv <;> subst hu hv
        · rw [map_sum, map_one]; simpa only [projXYToFinite_varYAll] using hsumM_one
        · have hM0 : M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM
          rw [hM0, Finset.sum_empty] at hsumM_one
          rw [map_one, map_zero]
          exact (deduceCon Γ).symm hsumM_one
    · refine SemiringAlgebraIdeal.span_le.mpr ?_
      rintro x ⟨u, v, huv | ⟨huΓ, rfl⟩, rfl⟩
      · exact SemiringAlgebraIdeal.mem_idealSpan_of k (hR1_sub huv)
      · have hleR1 : SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ relSetR1 n) ≤
            SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ R) :=
          SemiringAlgebraIdeal.span_le.mpr fun y ⟨a, b, hab, hy⟩ ↦
            hy ▸ SemiringAlgebraIdeal.mem_idealSpan_of k (hR1_sub hab)
        have hred_u := hleR1 (sub_nfRig_mem_idealSpan_relSetR1 hn k u)
        set D := (evalBoolSetXY n u).val
        have hMD : M ⊆ D := fun j hj ↦ by
          have hj' := (mem_premiseMask.mp hj) (projXYToFinite n u) huΓ
          rwa [evalBoolSet_projXYToFinite] at hj'
        have hnf_one : SemiringAlgebra.single (nfRig n D) (1 : k) -
            SemiringAlgebra.single 1 1 ∈
            SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ R) := by
          rw [nfRig_eq]; split_ifs with hDu
          · rw [sub_self]; exact SemiringAlgebraIdeal.zero_mem _
          · have hD_split : ∑ j ∈ D, varYAll n j =
                (∑ j ∈ M, varYAll n j) + ∑ j ∈ D \ M, varYAll n j := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hMD]
            have hdiff_mem : ∀ S : Finset (Fin (2 ^ n)), (∀ j ∈ S, j ∉ M) →
                SemiringAlgebra.single (∑ j ∈ S, varYAll n j) (1 : k) -
                  SemiringAlgebra.single 0 1 ∈
                  SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ R) := by
              classical intro S hS; induction S using Finset.induction_on with
              | empty => simp [SemiringAlgebraIdeal.zero_mem]
              | @insert a S ha ih =>
                have hSa := SemiringAlgebraIdeal.mem_idealSpan_of (k := k)
                  (R := fun x y ↦ (x, y) ∈ R)
                  (Or.inl (Or.inr ⟨a, hS a (Finset.mem_insert_self a S), rfl⟩))
                have hih := ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
                rw [Finset.sum_insert ha]
                simpa [sub_mul, mul_sub] using SemiringAlgebraIdeal.add_mem
                  (SemiringAlgebraIdeal.mul_mem_right _ hSa
                    (SemiringAlgebra.single (∑ j ∈ S, varYAll n j) 1))
                  (SemiringAlgebraIdeal.mul_mem_left _ (SemiringAlgebra.single 0 1) hih)
            have hDM_zero := hdiff_mem (D \ M) (fun j hj ↦ (Finset.mem_sdiff.mp hj).2)
            have hM_one : SemiringAlgebra.single (∑ j ∈ M, varYAll n j) (1 : k) -
                SemiringAlgebra.single 1 1 ∈
                SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ R) := by
              by_cases hM : M.Nonempty
              · exact SemiringAlgebraIdeal.mem_idealSpan_of k (Or.inr (by simp [M, hM]))
              · rw [Finset.not_nonempty_iff_eq_empty.mp hM, Finset.sum_empty, ← neg_sub]
                exact SemiringAlgebraIdeal.neg_mem
                  (SemiringAlgebraIdeal.mem_idealSpan_of k (Or.inr (by simp [M, hM])))
            have hmul := SemiringAlgebraIdeal.mul_mem_left _
              (SemiringAlgebra.single (∑ j ∈ M, varYAll n j) (1 : k)) hDM_zero
            have hmul' : SemiringAlgebra.single
                ((∑ j ∈ M, varYAll n j) + ∑ j ∈ D \ M, varYAll n j) (1 : k) -
                SemiringAlgebra.single (∑ j ∈ M, varYAll n j) 1 ∈
                SemiringAlgebraIdeal.idealSpan k (fun a b ↦ (a, b) ∈ R) := by
              simpa [mul_sub] using hmul
            rw [hD_split, ← sub_add_sub_cancel (SemiringAlgebra.single
                ((∑ j ∈ M, varYAll n j) + ∑ j ∈ D \ M, varYAll n j) (1 : k))
              (SemiringAlgebra.single (∑ j ∈ M, varYAll n j) 1) (SemiringAlgebra.single 1 1)]
            exact SemiringAlgebraIdeal.add_mem hmul' hM_one
        rw [← sub_add_sub_cancel (SemiringAlgebra.single u (1 : k))
          (SemiringAlgebra.single (nfRig n D) 1) (SemiringAlgebra.single 1 1)]
        exact SemiringAlgebraIdeal.add_mem hred_u hnf_one
  refine ⟨hspan, fun f hf hne ↦ ?_⟩
  have hsupp : f.toFinsupp.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hne (by ext x; exact congrArg (fun g ↦ g x) h0)
  obtain ⟨s, hs, hmax⟩ := f.toFinsupp.support.exists_max_image (toRigSyn n) hsupp
  refine ⟨s, hs, hmax, ?_⟩
  by_cases hnf : s = nfRig n (evalBoolSetXY n s).val
  · set D := (evalBoolSetXY n s).val
    by_cases hM : M.Nonempty
    · by_cases hDu : D = Finset.univ
      · exfalso
        have hs1 : s = 1 := by simp [hnf, nfRig_eq, hDu]
        obtain ⟨t, ht, hts, hφt⟩ :=
          exists_ne_map_eq_of_map_eq_zero (map_boolSetRestrHom_eq_zero hn k Γ hf) hs
        have ht_lt : rigLt n t 1 := hs1 ▸
          lt_of_le_of_ne (hmax t ht) (fun h ↦ hts ((toRigSyn n).injective h))
        rw [rigLt_one_imp_eq_zero ht_lt, hs1, map_zero, map_one] at hφt
        obtain ⟨x, hx⟩ := hM
        have hmem := congrArg (fun b ↦ (⟨x, hx⟩ : {y // y ∈ M}) ∈ b.val) hφt
        simp at hmem
      · have hs_sum : s = ∑ j ∈ D, varYAll n j := by simp [hnf, nfRig_eq, hDu]
        by_cases hex : ∃ j ∈ D, j ∉ M
        · obtain ⟨j, hjD, hjM⟩ := hex
          refine ⟨varYAll n j, 0, ∑ j' ∈ D.erase j, varYAll n j', 0,
            Or.inl (Or.inr ⟨j, hjM, rfl⟩),
            rigLt_of_degree_lt (MvPolynomial.X_ne_zero _) (Or.inl rfl), ?_⟩
          rw [hs_sum, monomial_zero_one, one_mul, add_comm, Finset.add_sum_erase _ _ hjD]
        · push Not at hex
          by_cases hDM : D = M
          · refine ⟨∑ j ∈ M, varYAll n j, 1, 0, 0, Or.inr (by simp [M, hM]),
              rigLt_one_sum_varYAll hM, ?_⟩
            rw [hs_sum, hDM, monomial_zero_one, one_mul, zero_add]
          · exfalso
            obtain ⟨t, ht, hts, hφt⟩ :=
              exists_ne_map_eq_of_map_eq_zero (map_boolSetRestrHom_eq_zero hn k Γ hf) hs
            have ht_lt : rigLt n t (∑ j ∈ D, varYAll n j) := hs_sum ▸
              lt_of_le_of_ne (hmax t ht) (fun h ↦ hts ((toRigSyn n).injective h))
            have ht_inter : (evalBoolSetXY n t).val ∩ M = D := by
              ext x; rw [Finset.mem_inter]
              have hiff : ∀ hxM : x ∈ M, x ∈ (evalBoolSetXY n t).val ↔ x ∈ D := fun hxM ↦ by
                have hmem := congrArg (fun b ↦ (⟨x, hxM⟩ : {y // y ∈ M}) ∈ b.val) hφt
                exact eq_iff_iff.mp (by simpa only [RingHom.comp_apply, boolSetRestrHom,
                  RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Finset.mem_subtype] using hmem)
              exact ⟨fun ⟨hxt, hxM⟩ ↦ (hiff hxM).mp hxt, fun hxD ↦
                ⟨(hiff (hex x hxD)).mpr hxD, hex x hxD⟩⟩
            exact not_rigLt_sum_varYAll_of_inter_eq hDM ht_inter ht_lt
    · have hM0 : M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM
      by_cases hDu : D = Finset.univ
      · refine ⟨1, 0, 0, 0, Or.inr (by simp [M, hM]),
          rigLt_of_degree_lt one_ne_zero (Or.inl rfl), ?_⟩
        rw [hnf, nfRig_eq]; simp [hDu, monomial_zero_one]
      · have hs_sum : s = ∑ j ∈ D, varYAll n j := by simp [hnf, nfRig_eq, hDu]
        by_cases hDne : D.Nonempty
        · obtain ⟨j, hjD⟩ := hDne
          refine ⟨varYAll n j, 0, ∑ j' ∈ D.erase j, varYAll n j', 0,
            Or.inl (Or.inr ⟨j, by simp [M, hM0], rfl⟩),
            rigLt_of_degree_lt (MvPolynomial.X_ne_zero _) (Or.inl rfl), ?_⟩
          rw [hs_sum, monomial_zero_one, one_mul, add_comm, Finset.add_sum_erase _ _ hjD]
        · exfalso
          have hs0 : s = 0 := by
            rw [hs_sum, Finset.not_nonempty_iff_eq_empty.mp hDne, Finset.sum_empty]
          obtain ⟨t, ht, hts, _⟩ :=
            exists_ne_map_eq_of_map_eq_zero (map_boolSetRestrHom_eq_zero hn k Γ hf) hs
          have hle0 : toRigSyn n t ≤ toRigSyn n 0 := hs0 ▸ hmax t ht
          have hge0 : toRigSyn n 0 ≤ toRigSyn n t := by rw [map_zero]; exact bot_le
          exact hts (hs0 ▸ (toRigSyn n).injective (le_antisymm hle0 hge0))
  · have hred := reduces_relSetR1_normalForm hn ℤ s
    rcases Relation.ReflTransGen.cases_head hred with heq | ⟨g, hstep, _⟩
    · exact absurd ((SemiringAlgebra.single_left_inj (one_ne_zero (α := ℤ))).mp heq) hnf
    · rcases hstep with ⟨u, v, a, d, c, hR1, hlt, hc, hcoeff, _⟩
      have hs_eq : s = a + MvPolynomial.monomial d 1 * u := by
        by_contra hne_s
        rw [SemiringAlgebra.coeff_single_of_ne (fun h ↦ hne_s h.symm)] at hcoeff
        exact hc hcoeff.symm
      exact ⟨u, v, a, d, hR1_sub hR1, hlt, hs_eq⟩

/-- Direct semiring-algebra ideal characterization of deduction in `FiniteLogicSemiring n`. -/
theorem finite_deduces_iff_sub_one_mem_idealSpan (n : ℕ) (k : Type*) [CommRing k] [Nontrivial k]
    (Γ : Set (FiniteLogicSemiring n)) (β : FiniteLogicSemiring n) :
    Deduces Γ β ↔
      SemiringAlgebra.single β (1 : k) - SemiringAlgebra.single 1 1 ∈
        SemiringAlgebraIdeal.idealSpan k (fun x y ↦ x ∈ Γ ∧ y = 1) :=
  deduces_iff_sub_one_mem_idealSpan k Γ β

/-- No nontrivial irreflexive relation on `FiniteLogicSemiring n` (`0 < n`) is strictly compatible
with addition, explaining why Bokut–Chen–Mo Gröbner–Shirshov reduction operates on the free
semiring `RigTilXY n` rather than directly on `FiniteLogicSemiring n`. -/
theorem not_exists_compat_strictOrder_finiteLogicSemiring {n : ℕ} (hn : 0 < n) :
    ¬ ∃ lt : FiniteLogicSemiring n → FiniteLogicSemiring n → Prop,
      (∀ a, ¬ lt a a) ∧
      (∀ a b c, lt a b → lt (c + a) (c + b)) ∧
      (∃ a b, lt a b) := by
  have : IsIdempComplement (FiniteLogicSemiring n) := FiniteLogicSemiring.isIdempComplement hn
  rintro ⟨lt, hirrefl, hadd, a, b, hab⟩
  have h1 := hadd a b 1 hab
  rw [one_add_self, one_add_self] at h1
  exact hirrefl 1 h1

end FiniteGroebner

end Papers.arxiv_2401_09043
