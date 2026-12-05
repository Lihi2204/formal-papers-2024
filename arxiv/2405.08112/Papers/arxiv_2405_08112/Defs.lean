module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Hiram H. López,
   Eliseo Sarmiento, Ivan Soprunov, "On the affine permutation group of certain decreasing
   Cartesian codes", arXiv:2405.08112, https://arxiv.org/abs/2405.08112. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PadicDigitOrder
public import PaperLib.InformationTheory.Coding.CartesianCode
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.InformationTheory.Hamming

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Affine Permutations of Decreasing Cartesian Codes

This module formalizes the foundational definitions, remarks, and introductory example of
Camps-Moreno, López, Sarmiento, and Soprunov (`arXiv:2405.08112`, Section II and the
$p$-Borel graph definitions of Section III) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2405_08112.vanishingIdeal_eq_span`,
  `Papers.arxiv_2405_08112.cartesianEvalQuotEquiv`: properties of the vanishing ideal
  `MvPolynomial.vanishingIdeal F (cartesianSet A)`, its explicit generator set
  $\bigl(\prod_{\alpha \in A_j}(x_j - \alpha)\bigr)_{j=1}^m$, and the linear isomorphism
  $R / I_{\mathcal{A}} \simeq_F F^{\mathcal{A}}$.
* `Papers.arxiv_2405_08112.remark_two_poly_of_mem_permutationAut`: polynomial representative
  modulo $I_{\mathcal{A}}$ for any permutation in $\mathrm{Perm}(L(\mathcal{A}))$.
* `Papers.arxiv_2405_08112.affineVec`, `Papers.arxiv_2405_08112.affinePoly`,
  `Papers.arxiv_2405_08112.IsAffinePermutation`,
  `Papers.arxiv_2405_08112.isAffinePermutation_mem_permutationAut`,
  `Papers.arxiv_2405_08112.isUnit_det_of_image_cartesianSet_eq`: affine transformation action
  on points and polynomials, the affine permutation group $\mathrm{Perm}_A(L(\mathcal{A}))$, its
  embedding into `TauCeti.permutationAut`, and invertibility of $A$ whenever
  $\lvert A_i\rvert \ge 2$.
* `Papers.arxiv_2405_08112.example4_not_isAffinePermutation`,
  `Papers.arxiv_2405_08112.example4_not_isometry`: concrete counterexample over $\mathbb{F}_3$
  showing condition $T(\mathcal{A}) = \mathcal{A}$ is necessary for an affine map to induce an
  isometry of $L(\mathcal{A})$.
* `Papers.arxiv_2405_08112.borelMove`, `Papers.arxiv_2405_08112.HasBorelProperty`,
  `Papers.arxiv_2405_08112.pBorelMove`, `Papers.arxiv_2405_08112.IsStandardPBorelMovement`,
  `Papers.arxiv_2405_08112.pBorelEdge`, `Papers.arxiv_2405_08112.IsValidPBorelMovement`,
  `Papers.arxiv_2405_08112.IsLStableMatrix`,
  `Papers.arxiv_2405_08112.lower_triangular_affinePoly_mem_span`: Borel movements, standard and
  valid $p$-Borel movements, the $p$-Borel graph $G_L$, $L$-stable matrices $M_L$, and lower
  triangular invariance (`Matrix.IsLowerTriangular`).

## Source correspondence

* `ISIT.tex` (`arXiv:2405.08112`):
  Section II (`ISIT.tex:93-168`), Remark 2 (`ISIT.tex:120-124`),
  Definition `\label{D:affine-perm}` (`ISIT.tex:138-147`),
  Example 4 (`ISIT.tex:151-158`), Section II.C (`ISIT.tex:160-168`),
  and Section III definitions (`ISIT.tex:182, 225-235`).

## Formalization Notes

None for the definitions in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08112

open CodingTheory Finset MvPolynomial Submodule TauCeti
open scoped BigOperators Matrix

/-! ### 1. Vanishing ideal and canonical reduction on Cartesian sets -/

section VanishingIdeal

/-- Membership in `MvPolynomial.vanishingIdeal F (cartesianSet A)` is equivalent to lying in the
kernel of `cartesianEvalLinearMap A`. -/
theorem mem_vanishingIdeal_iff_eval_eq_zero {F : Type*} [Field F] {m : ℕ}
    {A : Fin m → Set F} {f : MvPolynomial (Fin m) F} :
    f ∈ MvPolynomial.vanishingIdeal F (cartesianSet A) ↔ cartesianEvalLinearMap A f = 0 := by
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro hf
    ext P
    rw [cartesianEvalLinearMap_apply]
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hf P.1 P.2
  · intro hf P hP
    have h0 := congrFun hf ⟨P, hP⟩
    simpa [cartesianEvalLinearMap_apply, MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using h0

/-- Two polynomials agree on `cartesianSet A` if and only if their difference lies in
`MvPolynomial.vanishingIdeal F (cartesianSet A)`. -/
theorem eval_eq_iff_sub_mem_vanishingIdeal {F : Type*} [Field F] {m : ℕ}
    {A : Fin m → Set F} {f g : MvPolynomial (Fin m) F} :
    cartesianEvalLinearMap A f = cartesianEvalLinearMap A g ↔
      f - g ∈ MvPolynomial.vanishingIdeal F (cartesianSet A) := by
  rw [mem_vanishingIdeal_iff_eval_eq_zero, map_sub, sub_eq_zero]

/-- For every polynomial $f$, the discrepancy $f - \overline{f}$ lies in the vanishing ideal
$I_{\mathcal{A}}$. -/
theorem sub_cartesianReduce_mem_vanishingIdeal {F : Type*} [Field F] {m : ℕ}
    (A : Fin m → Set F) [∀ i, Fintype (A i)] (f : MvPolynomial (Fin m) F) :
    f - cartesianReduce A f ∈ MvPolynomial.vanishingIdeal F (cartesianSet A) := by
  rw [← eval_eq_iff_sub_mem_vanishingIdeal, cartesianEvalLinearMap_cartesianReduce]

/-- Uniqueness of the reduced representative $\overline{g}$ in
`cartesianSpanOfExponents F (cartesianReducedExponents A)`. -/
theorem cartesianReduce_eq_of_mem_span_of_sub_mem {F : Type*} [Field F] {m : ℕ}
    (A : Fin m → Set F) [∀ i, Fintype (A i)] {g f : MvPolynomial (Fin m) F}
    (hf : f ∈ cartesianSpanOfExponents F (cartesianReducedExponents A : Set (Fin m → ℕ)))
    (hsub : g - f ∈ MvPolynomial.vanishingIdeal F (cartesianSet A)) :
    cartesianReduce A g = f := by
  have hev : cartesianEvalLinearMap A g = cartesianEvalLinearMap A f :=
    eval_eq_iff_sub_mem_vanishingIdeal.mpr hsub
  have heq : cartesianReduce A g = cartesianReduce A f := by
    rw [cartesianReduce_def]
    simp only [LinearMap.coe_comp, Function.comp_apply, hev]
  rw [heq, cartesianReduce_eq_self_of_mem A hf]

private lemma exists_reduced_mod_cartesianIdeal {F : Type*} [Field F] {m : ℕ}
    (A : Fin m → Set F) [∀ i, Fintype (A i)] (f : MvPolynomial (Fin m) F) :
    ∃ r ∈ cartesianSpanOfExponents F (cartesianReducedExponents A : Set (Fin m → ℕ)),
      f - r ∈
        Ideal.span (Set.range fun j : Fin m ↦
          ∏ α ∈ (A j).toFinset, (MvPolynomial.X j - MvPolynomial.C α)) := by
  classical
  let J : Ideal (MvPolynomial (Fin m) F) :=
    Ideal.span (Set.range fun j : Fin m ↦
      ∏ α ∈ (A j).toFinset, (MvPolynomial.X j - MvPolynomial.C α))
  by_cases hempty : ∃ j : Fin m, A j = ∅
  · obtain ⟨j, hj⟩ := hempty
    have h1J : (1 : MvPolynomial (Fin m) F) ∈ J := by
      refine Ideal.subset_span ⟨j, ?_⟩
      simp [hj]
    have htop : J = ⊤ := Ideal.eq_top_of_isUnit_mem J h1J isUnit_one
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    change f - 0 ∈ J
    rw [htop]
    trivial
  push Not at hempty
  let q : Fin m → Polynomial F := fun j ↦
    ∏ α ∈ (A j).toFinset, (Polynomial.X - Polynomial.C α)
  have hq_monic : ∀ j, (q j).Monic := fun j ↦
    Polynomial.monic_prod_of_monic _ _ fun α _ ↦ Polynomial.monic_X_sub_C α
  have hq_deg : ∀ j, (q j).natDegree = Fintype.card (A j) := fun j ↦ by
    have hdeg := Polynomial.natDegree_prod_of_monic (s := (A j).toFinset)
      (f := fun α : F ↦ Polynomial.X - Polynomial.C α)
      fun α _ ↦ Polynomial.monic_X_sub_C α
    simp [q, Set.toFinset_card]
  have hq_ne_one : ∀ j, q j ≠ 1 := fun j h1 ↦ by
    have hdeg0 := congrArg Polynomial.natDegree h1
    rw [hq_deg j, Polynomial.natDegree_one] at hdeg0
    have hpos : 0 < Fintype.card (A j) :=
      Fintype.card_pos_iff.mpr ⟨⟨_, (hempty j).some_mem⟩⟩
    omega
  have hq_mem : ∀ j, Polynomial.aeval (MvPolynomial.X j) (q j) ∈ J := fun j ↦ by
    refine Ideal.subset_span ⟨j, ?_⟩
    simp [q, map_prod, MvPolynomial.algebraMap_eq]
  let redSpan := cartesianSpanOfExponents F (cartesianReducedExponents A : Set (Fin m → ℕ))
  have hpow : ∀ (j : Fin m) (d : ℕ), ∃ p : Polynomial F,
      p.natDegree < Fintype.card (A j) ∧
      (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ d -
        Polynomial.aeval (MvPolynomial.X j) p ∈ J := by
    intro j d
    let rem : Polynomial F := (Polynomial.X ^ d) %ₘ (q j)
    have hlt : rem.natDegree < Fintype.card (A j) := by
      rw [← hq_deg j]
      exact Polynomial.natDegree_modByMonic_lt _ (hq_monic j) (hq_ne_one j)
    refine ⟨rem, hlt, ?_⟩
    have hdiv : rem + q j * ((Polynomial.X ^ d) /ₘ (q j)) = Polynomial.X ^ d :=
      Polynomial.modByMonic_add_div _ (q j)
    have hmap := congrArg (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin m) F)) hdiv
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X] at hmap
    have heq : (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ d -
          Polynomial.aeval (MvPolynomial.X j) rem =
        Polynomial.aeval (MvPolynomial.X j) (q j) *
          Polynomial.aeval (MvPolynomial.X j) ((Polynomial.X ^ d) /ₘ (q j)) := by
      rw [← hmap, add_comm, add_sub_cancel_right]
    rw [heq]
    exact Ideal.mul_mem_right _ J (hq_mem j)
  have hprod : ∀ (s : Finset (Fin m)) (d : Fin m → ℕ),
      ∃ r : MvPolynomial (Fin m) F,
        r ∈ cartesianSpanOfExponents F
          {ν : Fin m → ℕ | (∀ j ∈ s, ν j < Fintype.card (A j)) ∧ (∀ j ∉ s, ν j = 0)} ∧
        (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ d j) - r ∈ J := by
    intro s d
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      have h0mem : (0 : Fin m → ℕ) ∈
          {ν : Fin m → ℕ | (∀ j ∈ (∅ : Finset (Fin m)), ν j < Fintype.card (A j)) ∧
            (∀ j ∉ (∅ : Finset (Fin m)), ν j = 0)} :=
        ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ ↦ rfl⟩
      rw [← cartesianMonomial_zero F (ι := Fin m), cartesianSpanOfExponents_def]
      exact Submodule.subset_span ⟨0, h0mem, rfl⟩
    | cons j s hjs ih =>
      obtain ⟨p, hp_deg, hpJ⟩ := hpow j (d j)
      obtain ⟨rs, hrs_mem, hrsJ⟩ := ih
      have hp_span : Polynomial.aeval (MvPolynomial.X j) p ∈
          cartesianSpanOfExponents F {ν : Fin m → ℕ | ν j < Fintype.card (A j) ∧
            ∀ k, k ≠ j → ν k = 0} := by
        rw [p.as_sum_range, map_sum]
        refine Submodule.sum_mem _ fun e he ↦ ?_
        rw [Finset.mem_range] at he
        have he_lt : e < Fintype.card (A j) := by
          rcases eq_or_ne p 0 with rfl | _
          · simp at he
            omega
          · have hmem : e < p.natDegree + 1 := he
            omega
        have hmon : (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ e =
            cartesianMonomial F (Pi.single j e) := by
          refine Eq.symm ?_
          rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm (Pi.single j e))
              (fun k n ↦ (MvPolynomial.X k : MvPolynomial (Fin m) F) ^ n) (fun _ ↦ pow_zero _)]
          rw [Finset.prod_eq_single j]
          · simp [Finsupp.equivFunOnFinite]
          · intro k _ hkj
            simp [Finsupp.equivFunOnFinite, hkj]
          · intro hjmem
            exact (hjmem (Finset.mem_univ j)).elim
        simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        rw [hmon, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, cartesianSpanOfExponents_def]
        refine Submodule.smul_mem _ (p.coeff e) (Submodule.subset_span ?_)
        refine ⟨Pi.single j e, ⟨?_, fun k hkj ↦ by simp [hkj]⟩, rfl⟩
        simpa using he_lt
      let S₃ := {ν : Fin m → ℕ |
        (∀ k ∈ Finset.cons j s hjs, ν k < Fintype.card (A k)) ∧
          (∀ k ∉ Finset.cons j s hjs, ν k = 0)}
      have hmul_mem : Polynomial.aeval (MvPolynomial.X j) p * rs ∈
          cartesianSpanOfExponents F S₃ := by
        rw [cartesianSpanOfExponents_def] at hp_span hrs_mem ⊢
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hp_span
        rintro _ ⟨ν₁, hν₁, rfl⟩
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) hrs_mem
        rintro _ ⟨ν₂, hν₂, rfl⟩
        rw [← cartesianMonomial_add]
        refine Submodule.subset_span ⟨ν₁ + ν₂, ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, rfl⟩
        · rcases Finset.mem_cons.mp hk with hkj | hks
          · subst hkj
            have h2 : ν₂ k = 0 := hν₂.2 k hjs
            simp only [Pi.add_apply, h2, add_zero]
            exact hν₁.1
          · have hkj : k ≠ j := fun h ↦ hjs (h ▸ hks)
            have h1 : ν₁ k = 0 := hν₁.2 k hkj
            simp only [Pi.add_apply, h1, zero_add]
            exact hν₂.1 k hks
        · have hkj : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_cons_self j s)
          have hks : k ∉ s := fun h ↦ hk (Finset.mem_cons_of_mem h)
          simp [hν₁.2 k hkj, hν₂.2 k hks]
      refine ⟨Polynomial.aeval (MvPolynomial.X j) p * rs, hmul_mem, ?_⟩
      rw [Finset.prod_cons]
      have hdiff : (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ d j *
            (∏ x ∈ s, MvPolynomial.X x ^ d x) -
            Polynomial.aeval (MvPolynomial.X j) p * rs =
          ((MvPolynomial.X j : MvPolynomial (Fin m) F) ^ d j -
            Polynomial.aeval (MvPolynomial.X j) p) * (∏ x ∈ s, MvPolynomial.X x ^ d x) +
          Polynomial.aeval (MvPolynomial.X j) p *
            ((∏ x ∈ s, MvPolynomial.X x ^ d x) - rs) := by
        ring
      rw [hdiff]
      exact Ideal.add_mem J (Ideal.mul_mem_right _ J hpJ) (Ideal.mul_mem_left J _ hrsJ)
  refine MvPolynomial.induction_on' f (fun d c ↦ ?_)
      (fun f₁ f₂ ⟨r₁, hr₁, h₁J⟩ ⟨r₂, hr₂, h₂J⟩ ↦ ?_)
  · obtain ⟨r, hr, hprodJ⟩ := hprod Finset.univ d
    have hr_red : r ∈ redSpan := by
      refine cartesianSpanOfExponents_mono F (fun ν hν ↦ ?_) hr
      rw [Finset.mem_coe, mem_cartesianReducedExponents_iff]
      intro j
      exact hν.1 j (Finset.mem_univ j)
    refine ⟨c • r, Submodule.smul_mem _ c hr_red, ?_⟩
    have hmon_eq : MvPolynomial.monomial d c =
        MvPolynomial.C c * ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ d j := by
      rw [MvPolynomial.monomial_eq]
      congr 1
      exact Finsupp.prod_fintype _ (fun j e ↦ MvPolynomial.X j ^ e) (fun _ ↦ pow_zero _)
    rw [hmon_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_sub]
    exact Ideal.mul_mem_left J _ hprodJ
  · refine ⟨r₁ + r₂, Submodule.add_mem _ hr₁ hr₂, ?_⟩
    have hsub : f₁ + f₂ - (r₁ + r₂) = (f₁ - r₁) + (f₂ - r₂) := by ring
    rw [hsub]
    exact Ideal.add_mem J h₁J h₂J

/-- Generating set of the vanishing ideal of a finite Cartesian set:
$I_{\mathcal{A}} = \bigl(\prod_{\alpha \in A_j} (x_j - \alpha)\bigr)_{j=1}^m$. -/
theorem vanishingIdeal_eq_span {F : Type*} [Field F] {m : ℕ} (A : Fin m → Set F)
    [∀ i, Fintype (A i)] :
    MvPolynomial.vanishingIdeal F (cartesianSet A) =
      Ideal.span (Set.range fun j : Fin m ↦
        ∏ α ∈ (A j).toFinset, (MvPolynomial.X j - MvPolynomial.C α)) := by
  classical
  let J : Ideal (MvPolynomial (Fin m) F) :=
    Ideal.span (Set.range fun j : Fin m ↦
      ∏ α ∈ (A j).toFinset, (MvPolynomial.X j - MvPolynomial.C α))
  have hle : J ≤ MvPolynomial.vanishingIdeal F (cartesianSet A) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_iff]
    intro P hP
    rw [map_prod]
    have hPj : P j ∈ (A j).toFinset := (Set.mem_toFinset).mpr (mem_cartesianSet_iff.mp hP j)
    refine Finset.prod_eq_zero hPj ?_
    simp
  refine le_antisymm (fun f hf ↦ ?_) hle
  obtain ⟨r, hr, hfrJ⟩ := exists_reduced_mod_cartesianIdeal A f
  have hr_van : r ∈ MvPolynomial.vanishingIdeal F (cartesianSet A) := by
    have hsub : f - (f - r) = r := by ring
    rw [← hsub]
    exact Ideal.sub_mem _ hf (hle hfrJ)
  have hreval : cartesianEvalLinearMap A r = 0 :=
    (mem_vanishingIdeal_iff_eval_eq_zero).mp hr_van
  have hr0 : r = 0 := by
    have hred0 : cartesianReducedEvalEquiv A ⟨r, hr⟩ = cartesianReducedEvalEquiv A 0 := by
      ext P
      rw [cartesianReducedEvalEquiv_apply, ← cartesianEvalLinearMap_apply, hreval]
      simp
    exact congrArg Subtype.val ((cartesianReducedEvalEquiv A).injective hred0)
  simpa [hr0] using hfrJ

/-- The evaluation map induces an $F$-linear isomorphism
$F[X_1, \dots, X_m] / I_{\mathcal{A}} \simeq_F F^{\mathcal{A}}$. -/
def cartesianEvalQuotEquiv {F : Type*} [Field F] {m : ℕ} (A : Fin m → Set F)
    [∀ i, Fintype (A i)] :
    (MvPolynomial (Fin m) F ⧸
        (MvPolynomial.vanishingIdeal F (cartesianSet A)).restrictScalars F) ≃ₗ[F]
      (↥(cartesianSet A) → F) :=
  (Submodule.quotEquivOfEq
      ((MvPolynomial.vanishingIdeal F (cartesianSet A)).restrictScalars F)
      (LinearMap.ker (cartesianEvalLinearMap A)) (by
    ext f
    rw [Submodule.restrictScalars_mem, LinearMap.mem_ker]
    exact mem_vanishingIdeal_iff_eval_eq_zero)).trans
    (LinearMap.quotKerEquivOfSurjective (cartesianEvalLinearMap A) (by
      rw [← LinearMap.range_eq_top]
      refine eq_top_iff.mpr fun c _ ↦ ?_
      have hc : c ∈ cartesianCode A (cartesianReducedExponents A) := by
        rw [cartesianCode_reducedExponents_eq_top]
        trivial
      rw [cartesianCode_eq_map_cartesianSpanOfExponents, Submodule.mem_map] at hc
      obtain ⟨f, _, rfl⟩ := hc
      exact ⟨f, rfl⟩))

@[simp]
theorem cartesianEvalQuotEquiv_mk {F : Type*} [Field F] {m : ℕ} (A : Fin m → Set F)
    [∀ i, Fintype (A i)] (f : MvPolynomial (Fin m) F) :
    cartesianEvalQuotEquiv A (Submodule.Quotient.mk f) = cartesianEvalLinearMap A f := by
  simp [cartesianEvalQuotEquiv]

end VanishingIdeal

/-! ### 2. Permutation automorphisms and affine transformations -/

section AffineTransformations

/-- Polynomial representation modulo $I_{\mathcal{A}}$ for any permutation in
$\mathrm{Perm}(L(\mathcal{A}))$: for every $f \in \mathrm{Span}_F(L)$, there is a polynomial
$f_\pi \in \mathrm{Span}_F(L)$ such that $f_\pi(P) = f(\pi(P))$ for all $P \in \mathcal{A}$. -/
theorem remark_two_poly_of_mem_permutationAut {F : Type*} [Field F] {m : ℕ}
    (A : Fin m → Set F) {L : Set (Fin m → ℕ)}
    {π : Equiv.Perm ↥(cartesianSet A)}
    (hπ : LinearEquiv.funCongrLeft F F π ∈ permutationAut (cartesianCode A L))
    {f : MvPolynomial (Fin m) F} (hf : f ∈ cartesianSpanOfExponents F L) :
    ∃ fπ ∈ cartesianSpanOfExponents F L,
      ∀ P : ↥(cartesianSet A), MvPolynomial.eval P.1 fπ = MvPolynomial.eval (π P).1 f := by
  have hev : cartesianEvalLinearMap A f ∈ cartesianCode A L := by
    rw [cartesianCode_eq_map_cartesianSpanOfExponents]
    exact Submodule.mem_map_of_mem hf
  have hperm : LinearEquiv.funCongrLeft F F π (cartesianEvalLinearMap A f) ∈
      cartesianCode A L :=
    apply_mem_of_mem_permutationAut hπ hev
  rw [cartesianCode_eq_map_cartesianSpanOfExponents, Submodule.mem_map] at hperm
  obtain ⟨fπ, hfπ, hfeq⟩ := hperm
  refine ⟨fπ, hfπ, fun P ↦ ?_⟩
  have hP := congrFun hfeq P
  simpa [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    cartesianEvalLinearMap_apply] using hP

/-- The affine point transformation $T(P) = A P + b$ on $F^m$. -/
def affineVec {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b P : Fin m → F) : Fin m → F :=
  A *ᵥ P + b

/-- Definitional formula for `affineVec`. -/
theorem affineVec_def {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b P : Fin m → F) :
    affineVec A b P = A *ᵥ P + b :=
  (rfl)

@[simp]
theorem affineVec_apply {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b P : Fin m → F) (i : Fin m) :
    affineVec A b P i = (∑ j : Fin m, A i j * P j) + b i := by
  simp [affineVec_def, Matrix.mulVec, dotProduct]

@[simp]
theorem affineVec_one_zero {F : Type*} [CommRing F] {m : ℕ} (P : Fin m → F) :
    affineVec (1 : Matrix (Fin m) (Fin m) F) 0 P = P := by
  simp [affineVec_def]

theorem affineVec_comp {F : Type*} [CommRing F] {m : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) F) (b₁ b₂ P : Fin m → F) :
    affineVec A₁ b₁ (affineVec A₂ b₂ P) = affineVec (A₁ * A₂) (A₁ *ᵥ b₂ + b₁) P := by
  simp only [affineVec_def, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  ring

/-- Over a field, $T(x) = Ax + b$ is bijective on $F^m$ if and only if $\det A$ is a unit. -/
theorem affineVec_bijective_iff {F : Type*} [Field F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    Function.Bijective (affineVec A b) ↔ IsUnit A.det := by
  constructor
  · intro hbij
    have hinj : Function.Injective A.mulVec := fun x y hxy ↦ by
      apply hbij.1
      simp [affineVec_def, hxy]
    have hsurj : Function.Surjective A.mulVec := by
      intro y
      obtain ⟨x, hx⟩ := hbij.2 (y + b)
      refine ⟨x, ?_⟩
      rw [affineVec_def] at hx
      exact add_right_cancel hx
    let hiso : (Fin m → F) ≃ₗ[F] (Fin m → F) := LinearEquiv.ofBijective A.mulVecLin ⟨hinj, hsurj⟩
    let B : Matrix (Fin m) (Fin m) F :=
      (Matrix.toLin' (R := F) (m := Fin m) (n := Fin m)).symm hiso.symm.toLinearMap
    have hBA : B * A = 1 := (Matrix.toLin' (R := F) (m := Fin m) (n := Fin m)).injective <| by
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearEquiv.apply_symm_apply]
      refine LinearMap.ext fun x ↦ ?_
      change hiso.symm (Matrix.toLin' A x) = x
      rw [Matrix.toLin'_apply]
      exact hiso.left_inv x
    have hAB : A * B = 1 := (Matrix.toLin' (R := F) (m := Fin m) (n := Fin m)).injective <| by
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearEquiv.apply_symm_apply]
      refine LinearMap.ext fun x ↦ ?_
      change Matrix.toLin' A (hiso.symm x) = x
      rw [Matrix.toLin'_apply]
      exact hiso.right_inv x
    exact (Matrix.isUnit_iff_isUnit_det A).mp ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  · intro hdet
    have hinv := Matrix.nonsing_inv_mul A hdet
    have hmul := Matrix.mul_nonsing_inv A hdet
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · simp only [affineVec_def] at hxy
      have h1 : A *ᵥ x = A *ᵥ y := add_right_cancel hxy
      calc
        x = (1 : Matrix (Fin m) (Fin m) F) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (A⁻¹ * A) *ᵥ x := by rw [hinv]
        _ = A⁻¹ *ᵥ (A *ᵥ y) := by rw [← Matrix.mulVec_mulVec, h1]
        _ = (A⁻¹ * A) *ᵥ y := Matrix.mulVec_mulVec y A⁻¹ A
        _ = y := by rw [hinv, Matrix.one_mulVec]
    · refine ⟨A⁻¹ *ᵥ (y - b), ?_⟩
      rw [affineVec_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, sub_add_cancel]

/-- Whenever every coordinate set $A_i$ has cardinality at least $2$, any affine map
$T(x) = Ax + b$ satisfying $T(\mathcal{A}) = \mathcal{A}$ must have nonsingular matrix $A$. -/
theorem isUnit_det_of_image_cartesianSet_eq {F : Type*} [Field F] {m : ℕ}
    (Aset : Fin m → Set F) (hcard : ∀ i, (Aset i).Nontrivial)
    {A : Matrix (Fin m) (Fin m) F} {b : Fin m → F}
    (himg : affineVec A b '' cartesianSet Aset = cartesianSet Aset) :
    IsUnit A.det := by
  classical
  choose α₀ hα₀ β₀ hβ₀ hne using hcard
  have hP0 : α₀ ∈ cartesianSet Aset := mem_cartesianSet_iff.mpr hα₀
  have hQ : ∀ i : Fin m, Function.update α₀ i (β₀ i) ∈ cartesianSet Aset := fun i ↦
    mem_cartesianSet_iff.mpr fun j ↦ by
      by_cases hij : j = i
      · subst hij; simpa using hβ₀ j
      · simp [hij, hα₀ j]
  have himg_surj : Function.Surjective A.mulVec := by
    intro y
    have hspan_basis : ∀ i : Fin m, ∃ v : Fin m → F, A *ᵥ v = Pi.single i (β₀ i - α₀ i) := by
      intro i
      obtain ⟨u, _, hu⟩ := himg.symm.subset (hQ i)
      obtain ⟨u₀, _, hu₀⟩ := himg.symm.subset hP0
      refine ⟨u - u₀, ?_⟩
      rw [Matrix.mulVec_sub]
      have hdiff : affineVec A b u - affineVec A b u₀ = A *ᵥ u - A *ᵥ u₀ := by
        ext j; simp [affineVec_def]
      rw [← hdiff, hu, hu₀]
      ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    choose v hv using hspan_basis
    refine ⟨∑ i : Fin m, (y i / (β₀ i - α₀ i)) • v i, ?_⟩
    rw [← Matrix.mulVecLin_apply, map_sum]
    ext j
    simp only [map_smul, Matrix.mulVecLin_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [hv j, Pi.single_eq_same, div_mul_cancel₀ _ (sub_ne_zero.mpr (hne j).symm)]
    · intro i _ hij
      rw [hv i, Pi.single_eq_of_ne hij.symm, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hmul_bij : Function.Bijective A.mulVec :=
    ⟨(LinearMap.injective_iff_surjective (f := A.mulVecLin)).mpr himg_surj, himg_surj⟩
  have hlin_bij : Function.Bijective (affineVec A 0) := by
    rw [show affineVec A 0 = A.mulVec by ext x; simp only [affineVec_def, add_zero]]
    exact hmul_bij
  exact (affineVec_bijective_iff A 0).mp hlin_bij

/-- The affine substitution $F$-algebra endomorphism $T(f) = f(Ax + b)$ on $F[X_1, \dots, X_m]$. -/
def affinePoly {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval fun i ↦ (∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) +
    MvPolynomial.C (b i)

/-- Definitional formula for `affinePoly`. -/
theorem affinePoly_def {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    affinePoly A b =
      MvPolynomial.aeval fun i ↦
        (∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) + MvPolynomial.C (b i) :=
  (rfl)

@[simp]
theorem affinePoly_X {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) (i : Fin m) :
    affinePoly A b (MvPolynomial.X i) =
      (∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) + MvPolynomial.C (b i) := by
  simp [affinePoly_def]

@[simp]
theorem eval_affinePoly {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b P : Fin m → F) (f : MvPolynomial (Fin m) F) :
    MvPolynomial.eval P (affinePoly A b f) = MvPolynomial.eval (affineVec A b P) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, affineVec_apply]

theorem affinePoly_monomial {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) (ν : Fin m → ℕ) :
    affinePoly A b (cartesianMonomial F ν) =
      ∏ i : Fin m, ((∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) +
        MvPolynomial.C (b i)) ^ ν i := by
  rw [affinePoly_def, cartesianMonomial_def, MvPolynomial.aeval_monomial,
    MvPolynomial.algebraMap_eq, map_one, one_mul]
  exact Finsupp.prod_fintype _
    (fun i e ↦ ((∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) +
      MvPolynomial.C (b i)) ^ e)
    (fun _ ↦ pow_zero _)

/-- Definition of an **affine permutation** of the monomial Cartesian code $L(\mathcal{A})$:
the affine map $T(x) = Ax + b$ leaves $\mathcal{A}$ invariant ($T(\mathcal{A}) = \mathcal{A}$) and
maps every monomial in $L$ into $\mathrm{Span}_F(L)$ modulo $I_{\mathcal{A}}$
($\overline{T(L)} \subseteq \mathrm{Span}_F(L)$). -/
def IsAffinePermutation {F : Type*} [Field F] {m : ℕ}
    (Aset : Fin m → Set F) [∀ i, Fintype (Aset i)] (L : Set (Fin m → ℕ))
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) : Prop :=
  affineVec A b '' cartesianSet Aset = cartesianSet Aset ∧
    ∀ ν ∈ L, cartesianReduce Aset (affinePoly A b (cartesianMonomial F ν)) ∈
      cartesianSpanOfExponents F L

/-- Definitional unfolding for `IsAffinePermutation`. -/
theorem isAffinePermutation_def {F : Type*} [Field F] {m : ℕ}
    (Aset : Fin m → Set F) [∀ i, Fintype (Aset i)] (L : Set (Fin m → ℕ))
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    IsAffinePermutation Aset L A b ↔
      affineVec A b '' cartesianSet Aset = cartesianSet Aset ∧
        ∀ ν ∈ L, cartesianReduce Aset (affinePoly A b (cartesianMonomial F ν)) ∈
          cartesianSpanOfExponents F L :=
  Iff.rfl

@[simp]
theorem isAffinePermutation_iff {F : Type*} [Field F] {m : ℕ}
    {Aset : Fin m → Set F} [∀ i, Fintype (Aset i)] {L : Set (Fin m → ℕ)}
    {A : Matrix (Fin m) (Fin m) F} {b : Fin m → F} :
    IsAffinePermutation Aset L A b ↔
      affineVec A b '' cartesianSet Aset = cartesianSet Aset ∧
        ∀ ν ∈ L, cartesianReduce Aset (affinePoly A b (cartesianMonomial F ν)) ∈
          cartesianSpanOfExponents F L :=
  Iff.rfl

/-- Characterization of `IsAffinePermutation` in terms of membership of polynomial evaluations in
the Cartesian code $L(\mathcal{A})$ when $L \subseteq \Delta$. -/
theorem isAffinePermutation_iff_mem_code {F : Type*} [Field F] {m : ℕ}
    {Aset : Fin m → Set F} [∀ i, Fintype (Aset i)] {L : Set (Fin m → ℕ)}
    (hL : L ⊆ cartesianReducedExponents Aset)
    {A : Matrix (Fin m) (Fin m) F} {b : Fin m → F} :
    IsAffinePermutation Aset L A b ↔
      affineVec A b '' cartesianSet Aset = cartesianSet Aset ∧
        ∀ ν ∈ L, cartesianEvalLinearMap Aset (affinePoly A b (cartesianMonomial F ν)) ∈
          cartesianCode Aset L := by
  simp only [isAffinePermutation_iff, eval_mem_cartesianCode_iff_cartesianReduce_mem Aset hL]

/-- Sufficient criterion for `IsAffinePermutation`: if $T(\mathcal{A}) = \mathcal{A}$ and $T(u)$
already lies in $\mathrm{Span}_F(L)$ for every $u \in L$ (with $L \subseteq \Delta$), then $T$ is
an affine permutation of $L(\mathcal{A})$. -/
theorem isAffinePermutation_of_span {F : Type*} [Field F] {m : ℕ}
    {Aset : Fin m → Set F} [∀ i, Fintype (Aset i)] {L : Set (Fin m → ℕ)}
    (hL : L ⊆ cartesianReducedExponents Aset)
    {A : Matrix (Fin m) (Fin m) F} {b : Fin m → F}
    (himg : affineVec A b '' cartesianSet Aset = cartesianSet Aset)
    (hspan : ∀ ν ∈ L, affinePoly A b (cartesianMonomial F ν) ∈ cartesianSpanOfExponents F L) :
    IsAffinePermutation Aset L A b := by
  refine isAffinePermutation_iff.mpr ⟨himg, fun ν hν ↦ ?_⟩
  have hmem := cartesianSpanOfExponents_mono F hL (hspan ν hν)
  rw [cartesianReduce_eq_self_of_mem Aset hmem]
  exact hspan ν hν

/-- The permutation equivalence on `↥(cartesianSet Aset)` induced by an affine map satisfying
$T(\mathcal{A}) = \mathcal{A}$. -/
def affinePermEquiv {F : Type*} [Field F] {m : ℕ}
    (Aset : Fin m → Set F) [∀ i, Fintype (Aset i)]
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F)
    (himg : affineVec A b '' cartesianSet Aset = cartesianSet Aset) :
    Equiv.Perm ↥(cartesianSet Aset) :=
  let _ : Fintype ↥(cartesianSet Aset) := Fintype.ofEquiv _ (cartesianSetEquivPi Aset).symm
  have hmaps : Set.MapsTo (affineVec A b) (cartesianSet Aset) (cartesianSet Aset) := fun P hP ↦ by
    rw [← himg]
    exact Set.mem_image_of_mem _ hP
  let φ : ↥(cartesianSet Aset) → ↥(cartesianSet Aset) := fun P ↦ ⟨affineVec A b P.1, hmaps P.2⟩
  have hsurj : Function.Surjective φ := by
    intro ⟨Q, hQ⟩
    rw [← himg] at hQ
    obtain ⟨P, hP, hPQ⟩ := hQ
    exact ⟨⟨P, hP⟩, Subtype.ext hPQ⟩
  Equiv.ofBijective φ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

@[simp]
theorem affinePermEquiv_apply {F : Type*} [Field F] {m : ℕ}
    (Aset : Fin m → Set F) [∀ i, Fintype (Aset i)]
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F)
    (himg : affineVec A b '' cartesianSet Aset = cartesianSet Aset)
    (P : ↥(cartesianSet Aset)) :
    (affinePermEquiv Aset A b himg P).1 = affineVec A b P.1 := by
  simp only [affinePermEquiv]
  rfl

/-- Every affine permutation `IsAffinePermutation Aset L A b` induces a code permutation
automorphism in `TauCeti.permutationAut (cartesianCode Aset L)`. -/
theorem isAffinePermutation_mem_permutationAut {F : Type*} [Field F] {m : ℕ}
    {Aset : Fin m → Set F} [∀ i, Fintype (Aset i)] {L : Set (Fin m → ℕ)}
    (hL : L ⊆ cartesianReducedExponents Aset)
    {A : Matrix (Fin m) (Fin m) F} {b : Fin m → F}
    (hperm : IsAffinePermutation Aset L A b) :
    LinearEquiv.funCongrLeft F F (affinePermEquiv Aset A b (isAffinePermutation_iff.mp hperm).1) ∈
      permutationAut (cartesianCode Aset L) := by
  let _ : Fintype ↥(cartesianSet Aset) := Fintype.ofEquiv _ (cartesianSetEquivPi Aset).symm
  have himg := (isAffinePermutation_iff.mp hperm).1
  have hcode : ∀ c ∈ cartesianCode Aset L,
      LinearEquiv.funCongrLeft F F (affinePermEquiv Aset A b himg) c ∈
        cartesianCode Aset L := by
    intro c hc
    rw [cartesianCode_def] at hc
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ a hx) hc
    rintro _ ⟨ν, hν, rfl⟩
    have hact :
        LinearEquiv.funCongrLeft F F (affinePermEquiv Aset A b himg)
          (cartesianEvalLinearMap Aset (cartesianMonomial F ν)) =
        cartesianEvalLinearMap Aset (affinePoly A b (cartesianMonomial F ν)) := by
      ext P
      simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    rw [hact]
    exact ((isAffinePermutation_iff_mem_code hL).mp hperm).2 ν hν
  exact funCongrLeft_mem_permutationAut_cartesianCode Aset L
    (affinePermEquiv Aset A b himg) hcode

end AffineTransformations

/-! ### 3. Example 4: necessity of $T(\mathcal{A}) = \mathcal{A}$ -/

section ExampleFour

local instance instFactThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Coordinate subsets $\mathcal{A} = \mathbb{F}_3^* \times \{0, 1\}$. -/
@[expose] def example4Aset : Fin 2 → Set (ZMod 3)
  | 0 => ({1, 2} : Finset (ZMod 3))
  | 1 => ({0, 1} : Finset (ZMod 3))

/-- Finite instance on each factor of `example4Aset`. -/
instance instFintypeExample4Aset : ∀ i : Fin 2, Fintype ↥(example4Aset i)
  | 0 => inferInstanceAs (Fintype ↥(({1, 2} : Finset (ZMod 3)) : Set (ZMod 3)))
  | 1 => inferInstanceAs (Fintype ↥(({0, 1} : Finset (ZMod 3)) : Set (ZMod 3)))

/-- Explicit `Fintype` instance on `↥(cartesianSet example4Aset)`. -/
instance instFintypeCartesianSetExample4 : Fintype ↥(cartesianSet example4Aset) :=
  Fintype.ofEquiv _ (cartesianSetEquivPi example4Aset).symm

/-- Monomial exponent set $L = \{x_2, x_1, 1\}$ encoded as $\{(0, 1), (1, 0), (0, 0)\}$. -/
def example4L : Set (Fin 2 → ℕ) :=
  ({![0, 1], ![1, 0], ![0, 0]} : Finset (Fin 2 → ℕ))

/-- Lower triangular matrix $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ over $\mathbb{F}_3$. -/
def example4A : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of ![![1, 0], ![1, 1]]

theorem example4_L_subset :
    example4L ⊆ cartesianReducedExponents example4Aset := by
  intro ν hν
  simp only [example4L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hν
  rw [Finset.mem_coe, mem_cartesianReducedExponents_iff]
  intro i
  fin_cases i <;> rcases hν with rfl | rfl | rfl <;> decide

/-- Polynomial invariance condition (2) holds for `example4A` on `example4L`. -/
theorem example4_poly_invariant :
    ∀ ν ∈ example4L,
      affinePoly example4A 0 (cartesianMonomial (ZMod 3) ν) ∈
        cartesianSpanOfExponents (ZMod 3) example4L := by
  intro ν hν
  simp only [example4L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hν
  rw [cartesianSpanOfExponents_def]
  have h1 : cartesianMonomial (ZMod 3) ![0, 0] ∈ Submodule.span (ZMod 3)
      (cartesianMonomial (ZMod 3) '' example4L) :=
    Submodule.subset_span ⟨![0, 0], by simp [example4L], rfl⟩
  have h2 : cartesianMonomial (ZMod 3) ![1, 0] ∈ Submodule.span (ZMod 3)
      (cartesianMonomial (ZMod 3) '' example4L) :=
    Submodule.subset_span ⟨![1, 0], by simp [example4L], rfl⟩
  have h3 : cartesianMonomial (ZMod 3) ![0, 1] ∈ Submodule.span (ZMod 3)
      (cartesianMonomial (ZMod 3) '' example4L) :=
    Submodule.subset_span ⟨![0, 1], by simp [example4L], rfl⟩
  have h0eq : (![0, 0] : Fin 2 → ℕ) = 0 := by
    ext i
    fin_cases i <;> rfl
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 3)) =
      cartesianMonomial (ZMod 3) ![1, 0] := by
    rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul]
    rw [Finsupp.prod_fintype _ (fun i e ↦ (MvPolynomial.X i) ^ e) (fun _ ↦ pow_zero _)]
    simp [Fin.prod_univ_two]
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3)) =
      cartesianMonomial (ZMod 3) ![0, 1] := by
    rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul]
    rw [Finsupp.prod_fintype _ (fun i e ↦ (MvPolynomial.X i) ^ e) (fun _ ↦ pow_zero _)]
    simp [Fin.prod_univ_two]
  rcases hν with rfl | rfl | rfl
  · have ha : affinePoly example4A 0 (cartesianMonomial (ZMod 3) ![0, 1]) =
        MvPolynomial.X 0 + MvPolynomial.X 1 := by
      rw [← hX1, affinePoly_X]
      simp [example4A, Fin.sum_univ_two]
    rw [ha, hX0, hX1]
    exact Submodule.add_mem _ h2 h3
  · have ha : affinePoly example4A 0 (cartesianMonomial (ZMod 3) ![1, 0]) = MvPolynomial.X 0 := by
      rw [← hX0, affinePoly_X]
      simp [example4A, Fin.sum_univ_two]
    rw [ha, hX0]
    exact h2
  · rw [h0eq, cartesianMonomial_zero, map_one, ← cartesianMonomial_zero (ZMod 3), ← h0eq]
    exact h1

/-- Condition (1) fails for `example4A`: $(1, 1) \in \mathcal{A}$ maps to $(1, 2) \notin
\mathcal{A}$. -/
theorem example4_image_ne :
    affineVec example4A 0 '' cartesianSet example4Aset ≠ cartesianSet example4Aset := by
  intro heq
  have h11 : (![1, 1] : Fin 2 → ZMod 3) ∈ cartesianSet example4Aset := by
    rw [mem_cartesianSet_iff]
    intro i
    fin_cases i <;> simp [example4Aset]
  have himg : affineVec example4A 0 ![1, 1] ∈ cartesianSet example4Aset := by
    rw [← heq]
    exact Set.mem_image_of_mem _ h11
  have h1 : affineVec example4A 0 ![1, 1] 1 ∈ example4Aset 1 :=
    mem_cartesianSet_iff.mp himg 1
  have hval : affineVec example4A 0 ![1, 1] 1 = (2 : ZMod 3) := by
    simp only [Fin.isValue, affineVec_apply, Fin.sum_univ_two, Matrix.cons_val_zero, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, add_zero]
    decide
  rw [hval] at h1
  simp only [example4Aset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h1
  revert h1
  decide

/-- Consequently, `example4A` is not an affine permutation of `example4L(example4Aset)`. -/
theorem example4_not_isAffinePermutation :
    ¬ IsAffinePermutation example4Aset example4L example4A 0 := by
  intro h
  exact example4_image_ne ((isAffinePermutation_iff).mp h).1

/-- Explicit non-isometry check in Example 4: for $f(x_1, x_2) = x_2 - x_1 + 1$, both $f$ and
$T(f) = x_2 + 1$ evaluate into `cartesianCode example4Aset example4L`, but their Hamming weights on
$\mathcal{A}$ differ ($2 \ne 4$). -/
theorem example4_not_isometry :
    let f : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 1 - MvPolynomial.X 0 + 1
    cartesianEvalLinearMap example4Aset f ∈ cartesianCode example4Aset example4L ∧
      cartesianEvalLinearMap example4Aset (affinePoly example4A 0 f) ∈
        cartesianCode example4Aset example4L ∧
      hammingNorm (cartesianEvalLinearMap example4Aset f) ≠
        hammingNorm (cartesianEvalLinearMap example4Aset (affinePoly example4A 0 f)) := by
  classical
  let f : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 1 - MvPolynomial.X 0 + 1
  have h0eq : (![0, 0] : Fin 2 → ℕ) = 0 := by
    ext i
    fin_cases i <;> rfl
  have hf_span : f ∈ cartesianSpanOfExponents (ZMod 3) example4L := by
    rw [cartesianSpanOfExponents_def]
    have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 3)) =
        cartesianMonomial (ZMod 3) ![1, 0] := by
      rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul]
      rw [Finsupp.prod_fintype _ (fun i e ↦ (MvPolynomial.X i) ^ e) (fun _ ↦ pow_zero _)]
      simp [Fin.prod_univ_two]
    have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3)) =
        cartesianMonomial (ZMod 3) ![0, 1] := by
      rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul]
      rw [Finsupp.prod_fintype _ (fun i e ↦ (MvPolynomial.X i) ^ e) (fun _ ↦ pow_zero _)]
      simp [Fin.prod_univ_two]
    have h1 : (1 : MvPolynomial (Fin 2) (ZMod 3)) ∈
        Submodule.span (ZMod 3) (cartesianMonomial (ZMod 3) '' example4L) := by
      rw [← cartesianMonomial_zero (ZMod 3), ← h0eq]
      exact Submodule.subset_span ⟨![0, 0], by simp [example4L], rfl⟩
    have h0 : MvPolynomial.X 0 ∈
        Submodule.span (ZMod 3) (cartesianMonomial (ZMod 3) '' example4L) := by
      rw [hX0]
      exact Submodule.subset_span ⟨![1, 0], by simp [example4L], rfl⟩
    have h2 : MvPolynomial.X 1 ∈
        Submodule.span (ZMod 3) (cartesianMonomial (ZMod 3) '' example4L) := by
      rw [hX1]
      exact Submodule.subset_span ⟨![0, 1], by simp [example4L], rfl⟩
    exact Submodule.add_mem _ (Submodule.sub_mem _ h2 h0) h1
  have hTf_eq : affinePoly example4A 0 f = MvPolynomial.X 1 + 1 := by
    simp only [f, map_add, map_sub, map_one, affinePoly_X]
    simp [example4A, Fin.sum_univ_two]
  have hTf_span : affinePoly example4A 0 f ∈ cartesianSpanOfExponents (ZMod 3) example4L := by
    rw [hTf_eq, cartesianSpanOfExponents_def]
    have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3)) =
        cartesianMonomial (ZMod 3) ![0, 1] := by
      rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul]
      rw [Finsupp.prod_fintype _ (fun i e ↦ (MvPolynomial.X i) ^ e) (fun _ ↦ pow_zero _)]
      simp [Fin.prod_univ_two]
    have h1 : (1 : MvPolynomial (Fin 2) (ZMod 3)) ∈
        Submodule.span (ZMod 3) (cartesianMonomial (ZMod 3) '' example4L) := by
      rw [← cartesianMonomial_zero (ZMod 3), ← h0eq]
      exact Submodule.subset_span ⟨![0, 0], by simp [example4L], rfl⟩
    have h2 : MvPolynomial.X 1 ∈
        Submodule.span (ZMod 3) (cartesianMonomial (ZMod 3) '' example4L) := by
      rw [hX1]
      exact Submodule.subset_span ⟨![0, 1], by simp [example4L], rfl⟩
    exact Submodule.add_mem _ h2 h1
  refine ⟨?_, ?_, ?_⟩
  · rw [cartesianCode_eq_map_cartesianSpanOfExponents]
    exact Submodule.mem_map_of_mem hf_span
  · rw [cartesianCode_eq_map_cartesianSpanOfExponents]
    exact Submodule.mem_map_of_mem hTf_span
  · let S : Type := ({p : ZMod 3 × ZMod 3 // p.1 ∈ ({1, 2} : Finset (ZMod 3)) ∧
        p.2 ∈ ({0, 1} : Finset (ZMod 3))})
    let eA : ↥(cartesianSet example4Aset) ≃ S :=
      { toFun := fun P ↦ ⟨(P.1 0, P.1 1), by
          exact ⟨mem_cartesianSet_iff.mp P.2 0, mem_cartesianSet_iff.mp P.2 1⟩⟩
        invFun := fun q ↦ ⟨![q.1.1, q.1.2], mem_cartesianSet_iff.mpr fun i ↦ by
          fin_cases i
          · exact q.2.1
          · exact q.2.2⟩
        left_inv := fun P ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
        right_inv := fun q ↦ Subtype.ext (by ext <;> rfl) }
    have hnorm_card : ∀ (g : S → ZMod 3),
        hammingNorm g = #(Finset.univ.filter fun q : S ↦ g q ≠ 0) := fun g ↦ by
      rw [hammingNorm_eq_card_toFinset_support]
      congr 1
      ext q
      simp [Function.mem_support]
    have h1_norm : hammingNorm (cartesianEvalLinearMap example4Aset f) = 2 := by
      rw [← Equiv.hammingNorm_comp eA.symm]
      have hsub : (cartesianEvalLinearMap example4Aset f ∘ eA.symm) =
          fun q : S ↦ q.1.2 - q.1.1 + 1 := by
        ext q
        rw [Function.comp_apply, cartesianEvalLinearMap_apply]
        simp only [f, map_add, map_sub, map_one, MvPolynomial.eval_X]
        rfl
      rw [hsub, hnorm_card]
      decide
    have h2_norm :
        hammingNorm (cartesianEvalLinearMap example4Aset (affinePoly example4A 0 f)) = 4 := by
      rw [← Equiv.hammingNorm_comp eA.symm]
      have hsub : (cartesianEvalLinearMap example4Aset (affinePoly example4A 0 f) ∘ eA.symm) =
          fun q : S ↦ q.1.2 + 1 := by
        ext q
        rw [Function.comp_apply, cartesianEvalLinearMap_apply, hTf_eq]
        simp only [map_add, map_one, MvPolynomial.eval_X]
        rfl
      rw [hsub, hnorm_card]
      decide
    rw [h1_norm, h2_norm]
    decide

end ExampleFour

/-! ### 4. Borel movements, $p$-Borel graph, $L$-stable matrices, and lower triangularity -/

section BorelAndPBorel

/-- Single-step Borel movement $(x_j / x_i) u$ on exponent vectors. -/
def borelMove {m : ℕ} (u : Fin m → ℕ) (i j : Fin m) : Fin m → ℕ :=
  fun k ↦ if k = j then u j + 1 else if k = i then u i - 1 else u k

theorem borelMove_def {m : ℕ} (u : Fin m → ℕ) (i j : Fin m) :
    borelMove u i j = fun k ↦ if k = j then u j + 1 else if k = i then u i - 1 else u k :=
  (rfl)

@[simp]
theorem borelMove_apply {m : ℕ} (u : Fin m → ℕ) (i j k : Fin m) :
    borelMove u i j k = if k = j then u j + 1 else if k = i then u i - 1 else u k :=
  (rfl)

/-- A monomial exponent set $L$ satisfies the **Borel property** if whenever $u \in L$,
$j < i$, and $u_i > 0$ (i.e. $x_i \mid x^u$), the Borel movement $(x_j / x_i) u$ belongs to
$L$. -/
def HasBorelProperty {m : ℕ} (L : Set (Fin m → ℕ)) : Prop :=
  ∀ ⦃u : Fin m → ℕ⦄, u ∈ L → ∀ ⦃i j : Fin m⦄, j < i → 0 < u i → borelMove u i j ∈ L

theorem hasBorelProperty_def {m : ℕ} (L : Set (Fin m → ℕ)) :
    HasBorelProperty L ↔
      ∀ ⦃u : Fin m → ℕ⦄, u ∈ L → ∀ ⦃i j : Fin m⦄, j < i → 0 < u i → borelMove u i j ∈ L :=
  Iff.rfl

@[simp]
theorem hasBorelProperty_iff {m : ℕ} {L : Set (Fin m → ℕ)} :
    HasBorelProperty L ↔
      ∀ ⦃u : Fin m → ℕ⦄, u ∈ L → ∀ ⦃i j : Fin m⦄, j < i → 0 < u i → borelMove u i j ∈ L :=
  Iff.rfl

/-- Multi-step movement $(x_j / x_i)^\ell u$ on exponent vectors, handling both $j \ne i$ and the
trivial $j = i$ self-loop uniformly when $\ell \le u_i$. -/
def pBorelMove {m : ℕ} (u : Fin m → ℕ) (i j : Fin m) (ℓ : ℕ) : Fin m → ℕ :=
  fun k ↦ u k + (if k = j then ℓ else 0) - (if k = i then ℓ else 0)

theorem pBorelMove_def {m : ℕ} (u : Fin m → ℕ) (i j : Fin m) (ℓ : ℕ) :
    pBorelMove u i j ℓ = fun k ↦ u k + (if k = j then ℓ else 0) - (if k = i then ℓ else 0) :=
  (rfl)

@[simp]
theorem pBorelMove_apply {m : ℕ} (u : Fin m → ℕ) (i j : Fin m) (ℓ : ℕ) (k : Fin m) :
    pBorelMove u i j ℓ k = u k + (if k = j then ℓ else 0) - (if k = i then ℓ else 0) :=
  (rfl)

@[simp]
theorem pBorelMove_self {m : ℕ} (u : Fin m → ℕ) (i : Fin m) (ℓ : ℕ) :
    pBorelMove u i i ℓ = u := by
  ext k
  simp [pBorelMove_apply]

@[simp]
theorem pBorelMove_zero {m : ℕ} (u : Fin m → ℕ) (i j : Fin m) :
    pBorelMove u i j 0 = u := by
  ext k
  simp [pBorelMove_apply]

theorem pBorelMove_one_of_ne {m : ℕ} (u : Fin m → ℕ) {i j : Fin m} (hji : j ≠ i) :
    pBorelMove u i j 1 = borelMove u i j := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [hji]
  · by_cases hki : k = i
    · subst hki
      simp [hkj]
    · simp [hkj, hki]

theorem sum_pBorelMove {m : ℕ} {u : Fin m → ℕ} {i j : Fin m} {ℓ : ℕ} (hℓ : ℓ ≤ u i) :
    ∑ k : Fin m, pBorelMove u i j ℓ k = ∑ k : Fin m, u k := by
  classical
  by_cases hji : j = i
  · subst hji; simp
  · have hterm : ∀ k : Fin m,
        (pBorelMove u i j ℓ k : ℤ) =
          (u k : ℤ) + (if k = j then (ℓ : ℤ) else 0) - (if k = i then (ℓ : ℤ) else 0) := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [pBorelMove_apply, hji]
      · by_cases hki : k = i
        · subst hki
          simp only [pBorelMove_apply, hkj, ↓reduceIte, add_zero]
          omega
        · simp [pBorelMove_apply, hkj, hki]
    have hsum_int :
        (∑ k : Fin m, (pBorelMove u i j ℓ k : ℤ)) = ∑ k : Fin m, (u k : ℤ) := by
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    exact Int.ofNat.inj (by simpa [Nat.cast_sum] using hsum_int)

/-- $v$ is a **standard $p$-Borel movement** of $u$ if $v = (x_j / x_i)^\ell u$ for some $j < i$,
$0 < u_i$, and $\ell \preceq_p u_i$. -/
def IsStandardPBorelMovement {m : ℕ} (p : ℕ) (u v : Fin m → ℕ) : Prop :=
  ∃ (i j : Fin m) (ℓ : ℕ), j < i ∧ 0 < u i ∧ Nat.padicDigitLE p ℓ (u i) ∧
    v = pBorelMove u i j ℓ

theorem isStandardPBorelMovement_def {m : ℕ} (p : ℕ) (u v : Fin m → ℕ) :
    IsStandardPBorelMovement p u v ↔
      ∃ (i j : Fin m) (ℓ : ℕ), j < i ∧ 0 < u i ∧ Nat.padicDigitLE p ℓ (u i) ∧
        v = pBorelMove u i j ℓ :=
  Iff.rfl

/-- Directed edge relation $(x_i, x_j) \in E(G_L)$ of the $p$-Borel graph $G_L$: for every
$u \in L$ divisible by $x_i$ and every $\ell \preceq_p u_i$, $(x_j / x_i)^\ell u \in L$. -/
def pBorelEdge {m : ℕ} (p : ℕ) (L : Set (Fin m → ℕ)) (i j : Fin m) : Prop :=
  ∀ ⦃u : Fin m → ℕ⦄, u ∈ L → 0 < u i → ∀ ℓ : ℕ, Nat.padicDigitLE p ℓ (u i) →
    pBorelMove u i j ℓ ∈ L

theorem pBorelEdge_def {m : ℕ} (p : ℕ) (L : Set (Fin m → ℕ)) (i j : Fin m) :
    pBorelEdge p L i j ↔
      ∀ ⦃u : Fin m → ℕ⦄, u ∈ L → 0 < u i → ∀ ℓ : ℕ, Nat.padicDigitLE p ℓ (u i) →
        pBorelMove u i j ℓ ∈ L :=
  Iff.rfl

@[simp]
theorem pBorelEdge_iff {m : ℕ} {p : ℕ} {L : Set (Fin m → ℕ)} {i j : Fin m} :
    pBorelEdge p L i j ↔
      ∀ ⦃u : Fin m → ℕ⦄, u ∈ L → 0 < u i → ∀ ℓ : ℕ, Nat.padicDigitLE p ℓ (u i) →
        pBorelMove u i j ℓ ∈ L :=
  Iff.rfl

/-- Every vertex $x_i$ has a self-loop in the $p$-Borel graph $G_L$. -/
theorem pBorelEdge_self {m : ℕ} (p : ℕ) (L : Set (Fin m → ℕ)) (i : Fin m) :
    pBorelEdge p L i i := by
  intro u hu _ ℓ _
  simpa using hu

private lemma pBorelMove_mem_of_hasBorelProperty {m : ℕ} {L : Set (Fin m → ℕ)}
    (hB : HasBorelProperty L) {i j : Fin m} (hji : j < i) :
    ∀ ℓ : ℕ, ∀ u : Fin m → ℕ, u ∈ L → ℓ ≤ u i → pBorelMove u i j ℓ ∈ L
  | 0, u, hu, _ => by simpa using hu
  | ℓ + 1, u, hu, hℓ => by
    have h1 : 0 < u i := by omega
    have hstep : borelMove u i j ∈ L := hB hu hji h1
    have hmove : pBorelMove u i j (ℓ + 1) = pBorelMove (borelMove u i j) i j ℓ := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [pBorelMove_apply, borelMove_apply, hji.ne]; omega
      · by_cases hki : k = i
        · subst hki; simp [pBorelMove_apply, borelMove_apply, hkj]; omega
        · simp [pBorelMove_apply, borelMove_apply, hkj, hki]
    rw [hmove]
    exact pBorelMove_mem_of_hasBorelProperty hB hji ℓ (borelMove u i j) hstep
      (by simp [borelMove_apply, hji.ne.symm]; omega)

/-- When $L$ has the Borel property and $p \ge 2$, every downward pair $(x_i, x_j)$ with $j < i$
is an edge of the $p$-Borel graph $G_L$. -/
theorem pBorelEdge_of_lt_of_hasBorelProperty {m : ℕ} {p : ℕ} (hp : 2 ≤ p)
    {L : Set (Fin m → ℕ)} (hB : HasBorelProperty L) {i j : Fin m} (hji : j < i) :
    pBorelEdge p L i j := fun _ hu _ ℓ hℓ ↦
  pBorelMove_mem_of_hasBorelProperty hB hji ℓ _ hu (Nat.padicDigitLE_le hp hℓ)

/-- Single valid $p$-Borel movement step with respect to $L$. -/
def pBorelStep {m : ℕ} (p : ℕ) (L : Set (Fin m → ℕ)) (u v : Fin m → ℕ) : Prop :=
  ∃ (i j : Fin m) (ℓ : ℕ), pBorelEdge p L i j ∧ 0 < u i ∧
    Nat.padicDigitLE p ℓ (u i) ∧ v = pBorelMove u i j ℓ

theorem pBorelStep_def {m : ℕ} (p : ℕ) (L : Set (Fin m → ℕ)) (u v : Fin m → ℕ) :
    pBorelStep p L u v ↔
      ∃ (i j : Fin m) (ℓ : ℕ), pBorelEdge p L i j ∧ 0 < u i ∧
        Nat.padicDigitLE p ℓ (u i) ∧ v = pBorelMove u i j ℓ :=
  Iff.rfl

@[simp]
theorem pBorelStep_iff {m : ℕ} {p : ℕ} {L : Set (Fin m → ℕ)} {u v : Fin m → ℕ} :
    pBorelStep p L u v ↔
      ∃ (i j : Fin m) (ℓ : ℕ), pBorelEdge p L i j ∧ 0 < u i ∧
        Nat.padicDigitLE p ℓ (u i) ∧ v = pBorelMove u i j ℓ :=
  Iff.rfl

/-- Valid $p$-Borel movement relation with respect to $L$: finite sequence of $p$-Borel
movements along edges of $G_L$. -/
def IsValidPBorelMovement {m : ℕ} (p : ℕ) (L : Set (Fin m → ℕ)) (u v : Fin m → ℕ) : Prop :=
  Relation.ReflTransGen (pBorelStep p L) u v

theorem isValidPBorelMovement_def {m : ℕ} (p : ℕ) (L : Set (Fin m → ℕ)) (u v : Fin m → ℕ) :
    IsValidPBorelMovement p L u v ↔ Relation.ReflTransGen (pBorelStep p L) u v :=
  Iff.rfl

@[simp]
theorem isValidPBorelMovement_refl {m : ℕ} (p : ℕ) (L : Set (Fin m → ℕ)) (u : Fin m → ℕ) :
    IsValidPBorelMovement p L u u :=
  Relation.ReflTransGen.refl

theorem isValidPBorelMovement_single {m : ℕ} {p : ℕ} {L : Set (Fin m → ℕ)} {u v : Fin m → ℕ}
    (h : pBorelStep p L u v) : IsValidPBorelMovement p L u v :=
  Relation.ReflTransGen.single h

theorem isValidPBorelMovement_tail {m : ℕ} {p : ℕ} {L : Set (Fin m → ℕ)} {u v w : Fin m → ℕ}
    (huv : IsValidPBorelMovement p L u v) (hvw : pBorelStep p L v w) :
    IsValidPBorelMovement p L u w :=
  Relation.ReflTransGen.tail huv hvw

theorem isValidPBorelMovement_trans {m : ℕ} {p : ℕ} {L : Set (Fin m → ℕ)} {u v w : Fin m → ℕ}
    (huv : IsValidPBorelMovement p L u v) (hvw : IsValidPBorelMovement p L v w) :
    IsValidPBorelMovement p L u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Membership in $L$ is preserved by any valid $p$-Borel movement with respect to $L$. -/
theorem mem_of_isValidPBorelMovement {m : ℕ} {p : ℕ} {L : Set (Fin m → ℕ)}
    {u v : Fin m → ℕ} (hu : u ∈ L) (huv : IsValidPBorelMovement p L u v) : v ∈ L := by
  induction huv with
  | refl => exact hu
  | tail _ hstep hw =>
    rcases hstep with ⟨i, j, ℓ, hedge, hpos, hdig, rfl⟩
    exact hedge hw hpos ℓ hdig

/-- Space $M_L$ of **$L$-stable matrices**: matrices $A \in F^{m \times m}$ satisfying $A_{ij} = 0$
whenever $(x_i, x_j) \notin E(G_L)$. -/
def IsLStableMatrix {F : Type*} [Zero F] {m : ℕ} (p : ℕ) (L : Set (Fin m → ℕ))
    (A : Matrix (Fin m) (Fin m) F) : Prop :=
  ∀ i j : Fin m, ¬ pBorelEdge p L i j → A i j = 0

theorem isLStableMatrix_def {F : Type*} [Zero F] {m : ℕ} (p : ℕ) (L : Set (Fin m → ℕ))
    (A : Matrix (Fin m) (Fin m) F) :
    IsLStableMatrix p L A ↔ ∀ i j : Fin m, ¬ pBorelEdge p L i j → A i j = 0 :=
  Iff.rfl

@[simp]
theorem isLStableMatrix_iff {F : Type*} [Zero F] {m : ℕ} {p : ℕ} {L : Set (Fin m → ℕ)}
    {A : Matrix (Fin m) (Fin m) F} :
    IsLStableMatrix p L A ↔ ∀ i j : Fin m, ¬ pBorelEdge p L i j → A i j = 0 :=
  Iff.rfl

private lemma X_pow_eq_cartesianMonomial (F : Type*) [CommSemiring F] {m : ℕ}
    (j : Fin m) (e : ℕ) :
    (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ e =
      cartesianMonomial F (Pi.single j e : Fin m → ℕ) := by
  refine Eq.symm ?_
  rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm (Pi.single j e : Fin m → ℕ))
      (fun k n ↦ (MvPolynomial.X k : MvPolynomial (Fin m) F) ^ n) (fun _ ↦ pow_zero _)]
  rw [Finset.prod_eq_single j]
  · change (MvPolynomial.X j : MvPolynomial (Fin m) F) ^ ((Pi.single j e : Fin m → ℕ) j) = _
    simp
  · intro k _ hkj
    change (MvPolynomial.X k : MvPolynomial (Fin m) F) ^ ((Pi.single j e : Fin m → ℕ) k) = 1
    simp [hkj]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private def affinePolyCoord {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) (i : Fin m) :
    MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval fun r ↦
    if r = i then
      (∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) + MvPolynomial.C (b i)
    else MvPolynomial.X r

private lemma affinePolyCoord_mem_span {F : Type*} [CommRing F] {m : ℕ}
    {L : Set (Fin m → ℕ)} (hdec : IsDivisibilityClosed L) (hB : HasBorelProperty L)
    {A : Matrix (Fin m) (Fin m) F} (hA : Matrix.IsLowerTriangular A) (b : Fin m → F) (i : Fin m)
    {f : MvPolynomial (Fin m) F} (hf : f ∈ cartesianSpanOfExponents F L) :
    affinePolyCoord A b i f ∈ cartesianSpanOfExponents F L := by
  let y : MvPolynomial (Fin m) F :=
    (∑ j : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X j) + MvPolynomial.C (b i)
  have hpow : ∀ (e : ℕ) (η : Fin m → ℕ),
      (fun r ↦ η r + if r = i then e else 0) ∈ L →
      y ^ e * cartesianMonomial F η ∈ cartesianSpanOfExponents F L := by
    intro e
    induction e with
    | zero =>
      intro η hη
      have hηL : η ∈ L := by simpa using hη
      rw [pow_zero, one_mul, cartesianSpanOfExponents_def]
      exact Submodule.subset_span ⟨η, hηL, rfl⟩
    | succ e ih =>
      intro η hη
      have hy_eq : y = MvPolynomial.C (b i) +
          ∑ j ∈ Finset.Iic i, MvPolynomial.C (A i j) * MvPolynomial.X j := by
        dsimp only [y]
        rw [add_comm (MvPolynomial.C (b i))]
        congr 1
        refine (Finset.sum_subset (f := fun j ↦ MvPolynomial.C (A i j) * MvPolynomial.X j)
          (Finset.subset_univ (Finset.Iic i)) fun j _ hj ↦ ?_).symm
        have hij : i < j := lt_of_not_ge (by simpa [Finset.mem_Iic] using hj)
        simp [hA hij]
      rw [pow_succ, mul_assoc]
      nth_rw 2 [hy_eq]
      rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j hj ↦ ?_)
      · have hconst : y ^ e * (MvPolynomial.C (b i) * cartesianMonomial F η) =
            b i • (y ^ e * cartesianMonomial F η) := by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
          ring
        rw [hconst]
        refine Submodule.smul_mem _ (b i) (ih η ?_)
        exact (isDivisibilityClosed_iff.mp hdec) hη fun r ↦ by split_ifs <;> omega
      · have hjle : j ≤ i := Finset.mem_Iic.mp hj
        have hX1 : (MvPolynomial.X j : MvPolynomial (Fin m) F) =
            cartesianMonomial F (Pi.single j 1 : Fin m → ℕ) := by
          simpa using X_pow_eq_cartesianMonomial F j 1
        have hterm :
            y ^ e * (MvPolynomial.C (A i j) * MvPolynomial.X j * cartesianMonomial F η) =
              A i j • (y ^ e * cartesianMonomial F ((Pi.single j 1 : Fin m → ℕ) + η)) := by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, hX1, mul_assoc (MvPolynomial.C _),
            ← cartesianMonomial_add]
          ring
        rw [hterm]
        refine Submodule.smul_mem _ (A i j) (ih ((Pi.single j 1 : Fin m → ℕ) + η) ?_)
        rcases eq_or_lt_of_le hjle with rfl | hjlt
        · have heq : (fun r ↦ ((Pi.single j 1 : Fin m → ℕ) + η) r + if r = j then e else 0) =
              fun r ↦ η r + if r = j then e + 1 else 0 := by
            ext r
            by_cases hrj : r = j
            · subst hrj; simp; omega
            · simp [hrj]
          rwa [heq]
        · have heq : (fun r ↦ ((Pi.single j 1 : Fin m → ℕ) + η) r + if r = i then e else 0) =
              borelMove (fun r ↦ η r + if r = i then e + 1 else 0) i j := by
            ext r
            by_cases hrj : r = j
            · subst hrj
              simp [borelMove_apply, hjlt.ne, add_comm]
            · by_cases hri : r = i
              · subst hri
                simp [borelMove_apply, hrj]
              · simp [borelMove_apply, hrj, hri]
          rw [heq]
          exact hB hη hjlt (by simp)
  rw [cartesianSpanOfExponents_def] at hf
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hf
  rintro _ ⟨ν, hν, rfl⟩
  let η : Fin m → ℕ := Function.update ν i 0
  have hmon_decomp : cartesianMonomial F ν =
      (MvPolynomial.X i : MvPolynomial (Fin m) F) ^ ν i * cartesianMonomial F η := by
    have hadd : (Pi.single i (ν i) : Fin m → ℕ) + η = ν := by
      ext r
      by_cases hri : r = i
      · subst hri; simp [η]
      · simp [η, hri]
    rw [X_pow_eq_cartesianMonomial, ← cartesianMonomial_add, hadd]
  have hmap_eta : affinePolyCoord A b i (cartesianMonomial F η) = cartesianMonomial F η := by
    dsimp only [affinePolyCoord]
    rw [cartesianMonomial_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      map_one, one_mul, MvPolynomial.monomial_eq, map_one, one_mul]
    rw [Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm η) _ (fun _ ↦ pow_zero _)]
    rw [Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm η) _ (fun _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    change (if r = i then y else MvPolynomial.X r) ^ η r = MvPolynomial.X r ^ η r
    by_cases hri : r = i
    · subst hri
      simp [η]
    · simp [hri]
  rw [hmon_decomp, map_mul, map_pow, hmap_eta]
  have hXmap : affinePolyCoord A b i (MvPolynomial.X i) = y := by
    simp [affinePolyCoord, y]
  rw [hXmap]
  refine hpow (ν i) η ?_
  have heq : (fun r ↦ η r + if r = i then ν i else 0) = ν := by
    ext r
    by_cases hri : r = i
    · subst hri; simp [η]
    · simp [η, hri]
  rwa [heq]

private def affinePolyPrefix {F : Type*} [CommRing F] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    ℕ → MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F
  | 0 => AlgHom.id F _
  | k + 1 =>
    if hk : k < m then
      (affinePolyCoord A b ⟨k, hk⟩).comp (affinePolyPrefix A b k)
    else affinePolyPrefix A b k

private lemma affinePolyPrefix_mem_span {F : Type*} [CommRing F] {m : ℕ}
    {L : Set (Fin m → ℕ)} (hdec : IsDivisibilityClosed L) (hB : HasBorelProperty L)
    {A : Matrix (Fin m) (Fin m) F} (hA : Matrix.IsLowerTriangular A) (b : Fin m → F) (k : ℕ)
    {f : MvPolynomial (Fin m) F} (hf : f ∈ cartesianSpanOfExponents F L) :
    affinePolyPrefix A b k f ∈ cartesianSpanOfExponents F L := by
  induction k generalizing f with
  | zero => simpa [affinePolyPrefix] using hf
  | succ k ih =>
    by_cases hk : k < m
    · simpa [affinePolyPrefix, hk] using
        affinePolyCoord_mem_span hdec hB hA b ⟨k, hk⟩ (ih hf)
    · simpa [affinePolyPrefix, hk] using ih hf

private lemma affinePolyPrefix_X {F : Type*} [CommRing F] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} (hA : Matrix.IsLowerTriangular A) (b : Fin m → F) (k : ℕ)
    (r : Fin m) :
    affinePolyPrefix A b k (MvPolynomial.X r) =
      if r.1 < k then affinePoly A b (MvPolynomial.X r) else MvPolynomial.X r := by
  induction k with
  | zero => simp [affinePolyPrefix]
  | succ k ih =>
    by_cases hk : k < m
    · simp only [affinePolyPrefix, hk, ↓reduceDIte, AlgHom.comp_apply, ih]
      by_cases hrk : r.1 < k
      · have hrk1 : r.1 < k + 1 := by omega
        simp only [hrk, hrk1, ↓reduceIte, affinePoly_X, map_add, map_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul]
          dsimp only [affinePolyCoord]
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          by_cases hrj : r < j
          · simp [hA hrj]
          · have hjk : j ≠ ⟨k, hk⟩ := by
              intro h
              have hval : j.1 = k := congrArg Fin.val h
              have hjr : j ≤ r := le_of_not_gt hrj
              omega
            simp [hjk]
        · simp
      · by_cases hreq : r.1 = k
        · have r_eq : r = ⟨k, hk⟩ := Fin.ext hreq
          have hrk1 : r.1 < k + 1 := by omega
          simp only [hrk, hrk1, ↓reduceIte]
          rw [r_eq]
          simp [affinePolyCoord, affinePoly_X]
        · have hrk1 : ¬ r.1 < k + 1 := by omega
          have hne : r ≠ ⟨k, hk⟩ := fun h ↦ hreq (congrArg Fin.val h)
          simp only [hrk, hrk1, ↓reduceIte]
          simp [affinePolyCoord, hne]
    · simp only [affinePolyPrefix, hk, ↓reduceDIte, ih]
      have hlt1 : r.1 < k ↔ r.1 < k + 1 := by
        have := r.2
        omega
      simp [hlt1]

/-- Any lower triangular affine map $T(x) = Ax + b$ leaves $\mathrm{Span}_F(L)$ invariant
whenever $L$ is divisibility-closed (`IsDivisibilityClosed L`) and satisfies the Borel property
(`HasBorelProperty L`). -/
theorem lower_triangular_affinePoly_mem_span {F : Type*} [CommRing F] {m : ℕ}
    {L : Set (Fin m → ℕ)} (hdec : IsDivisibilityClosed L) (hB : HasBorelProperty L)
    {A : Matrix (Fin m) (Fin m) F} (hA : Matrix.IsLowerTriangular A) (b : Fin m → F)
    {ν : Fin m → ℕ} (hν : ν ∈ L) :
    affinePoly A b (cartesianMonomial F ν) ∈ cartesianSpanOfExponents F L := by
  have heq : affinePolyPrefix A b m = affinePoly A b := by
    refine MvPolynomial.algHom_ext fun r ↦ ?_
    rw [affinePolyPrefix_X hA b m r, ite_eq_left_iff.mpr fun h ↦ absurd r.2 h]
  rw [← heq]
  refine affinePolyPrefix_mem_span hdec hB hA b m ?_
  rw [cartesianSpanOfExponents_def]
  exact Submodule.subset_span ⟨ν, hν, rfl⟩

end BorelAndPBorel

end Papers.arxiv_2405_08112
