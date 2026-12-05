module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04106.Defs
public import Papers.arxiv_2405_04106.Similarity
public import Papers.arxiv_2405_04106.SingleClass
public import Mathlib.Data.Set.Card

import PaperLib.FieldTheory.Finite.IrreducibleCount
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial class counts, class sizes, and IRR core subset counts in `M_2(F_q)`

This module formalizes `Lemma \ref{Counting polynomial types lem}` (counting LIN, IRR, SQR, and
SQD minimal polynomial classes), `Proposition \ref{Class sizes prop}` (determining the cardinality
of each type of minimal polynomial class via the `GL_2(F_q)` centralizer), and
`Theorem \ref{theorem:IRR}` (counting core and noncore subsets in LIN and IRR classes) from
Rissner and Werner (`arXiv:2405.04106`), working under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.ncard_isLin`, `ncard_isSQR`, `ncard_isSQD`, `ncard_isSQD_eq_div`,
  `ncard_isIRR`, `ncard_isIRR_eq_choose`, and `counting_polynomial_types`:
  `Lemma \ref{Counting polynomial types lem}`.
* `Papers.arxiv_2405_04106.ncard_minpolyClass_isLin`, `ncard_minpolyClass_isIRR`,
  `ncard_minpolyClass_isSQR`, `ncard_minpolyClass_isSQD`, and `class_sizes`:
  `Proposition \ref{Class sizes prop}`.
* `Papers.arxiv_2405_04106.natCard_core_subsets_isLin`, `natCard_noncore_subsets_isLin`,
  `natCard_noncore_subsets_isIRR`, `natCard_core_subsets_isIRR`, and `theorem_IRR`:
  `Theorem \ref{theorem:IRR}`.

## Source correspondence

* `section-prelim_and_sizes.tex:126-145`: `Lemma \ref{Counting polynomial types lem}`.
* `section-prelim_and_sizes.tex:147-197`: `Proposition \ref{Class sizes prop}`.
* `section-prelim_and_sizes.tex:200-223`: `Theorem \ref{theorem:IRR}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section CountingPolynomialTypes

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private lemma roots_toFinset_X_sub_C_mul [DecidableEq F] (a b : F) :
    ((X - C a) * (X - C b)).roots.toFinset = {a, b} := by
  have hne : (X - C a) * (X - C b) ≠ 0 :=
    mul_ne_zero (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero
  rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Multiset.toFinset_add, Multiset.toFinset_singleton, Multiset.toFinset_singleton]
  ext x
  simp

/-- Over a finite field `F`, there are `|F|` monic linear polynomials in `F[X]`. -/
theorem ncard_isLin :
    {m : F[X] | IsLin m}.ncard = Fintype.card F := by
  let e : F ≃ {m : F[X] // IsLin m} :=
    { toFun := fun a => ⟨X - C a, isLin_iff_exists_X_sub_C.mpr ⟨a, rfl⟩⟩
      invFun := fun m => -m.1.coeff 0
      left_inv := fun a => by simp
      right_inv := fun ⟨m, hm⟩ => by
        obtain ⟨a, rfl⟩ := isLin_iff_exists_X_sub_C.mp hm
        simp }
  rw [← Nat.card_coe_set_eq]
  change Nat.card {m : F[X] // IsLin m} = Fintype.card F
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]

/-- Over a finite field `F`, there are `|F|` SQR polynomials in `F[X]`. -/
theorem ncard_isSQR :
    {m : F[X] | IsSQR m}.ncard = Fintype.card F := by
  let e : F ≃ {m : F[X] // IsSQR m} :=
    Equiv.ofBijective
      (fun a => ⟨(X - C a) ^ 2, isSQR_iff.mpr ⟨a, rfl⟩⟩)
      ⟨fun a b hab => by
        have heq : (X - C a) ^ 2 = (X - C b) ^ 2 := congrArg Subtype.val hab
        have hev := congrArg (fun p : F[X] => p.eval a) heq
        simp only [eval_pow, eval_sub, eval_X, eval_C, sub_self, eq_comm] at hev
        have h0 : (a - b) ^ 2 = 0 := by simpa using hev
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0),
       fun ⟨_, hm⟩ => by
        obtain ⟨a, ha⟩ := isSQR_iff.mp hm
        exact ⟨a, Subtype.ext ha.symm⟩⟩
  rw [← Nat.card_coe_set_eq]
  change Nat.card {m : F[X] // IsSQR m} = Fintype.card F
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]

/-- Over a finite field `F`, there are `Nat.choose |F| 2` SQD polynomials in `F[X]`. -/
theorem ncard_isSQD :
    {m : F[X] | IsSQD m}.ncard = (Fintype.card F).choose 2 := by
  classical
  let e₁ : {s : Finset F // s.card = 2} ≃ {m : F[X] // IsSQD m} :=
    { toFun := fun ⟨s, hs⟩ =>
        ⟨∏ r ∈ s, (X - C r), by
          obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp hs
          rw [hsab, Finset.prod_pair hab]
          exact isSQD_iff.mpr ⟨a, b, hab, rfl⟩⟩
      invFun := fun ⟨m, hm⟩ =>
        ⟨m.roots.toFinset, by
          obtain ⟨a, b, hab, rfl⟩ := isSQD_iff.mp hm
          rw [roots_toFinset_X_sub_C_mul]
          exact Finset.card_pair hab⟩
      left_inv := fun ⟨s, hs⟩ => by
        obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp hs
        subst hsab
        simp only [Finset.prod_pair hab, roots_toFinset_X_sub_C_mul]
      right_inv := fun ⟨m, hm⟩ => by
        obtain ⟨a, b, hab, rfl⟩ := isSQD_iff.mp hm
        simp only [roots_toFinset_X_sub_C_mul, Finset.prod_pair hab] }
  let e₂ : {s : Finset F // s.card = 2} ≃ ((Finset.univ : Finset F).powersetCard 2) :=
    { toFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
      invFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Nat.card_coe_set_eq]
  change Nat.card {m : F[X] // IsSQD m} = (Fintype.card F).choose 2
  rw [← Nat.card_congr e₁, Nat.card_congr e₂, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Over a finite field `F`, there are `(|F| ^ 2 - |F|) / 2` SQD polynomials in `F[X]`. -/
theorem ncard_isSQD_eq_div :
    {m : F[X] | IsSQD m}.ncard = (Fintype.card F ^ 2 - Fintype.card F) / 2 := by
  rw [ncard_isSQD, Nat.choose_two_right, Nat.mul_sub_left_distrib, mul_one, sq]

/-- Over a finite field `F`, there are `(|F| ^ 2 - |F|) / 2` monic irreducible quadratic
polynomials in `F[X]`. -/
theorem ncard_isIRR :
    {m : F[X] | IsIRR m}.ncard = (Fintype.card F ^ 2 - Fintype.card F) / 2 := by
  have hset :
      {m : F[X] | IsIRR m} = (Polynomial.monicIrreduciblesFinset F 2 : Set F[X]) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Polynomial.mem_monicIrreduciblesFinset,
      isIRR_iff]
    tauto
  rw [hset, Set.ncard_coe_finset, Polynomial.card_monicIrreduciblesFinset,
    Polynomial.monicIrreducibleCount_two, Nat.card_eq_fintype_card]

/-- Over a finite field `F`, there are `Nat.choose |F| 2` monic irreducible quadratic
polynomials in `F[X]`. -/
theorem ncard_isIRR_eq_choose :
    {m : F[X] | IsIRR m}.ncard = (Fintype.card F).choose 2 := by
  rw [ncard_isIRR, Nat.choose_two_right, Nat.mul_sub_left_distrib, mul_one, sq]

/-- Enumeration of the four types (LIN, IRR, SQR, SQD) of minimal polynomials of `M_2(F)` over a
finite field `F`. -/
theorem counting_polynomial_types :
    {m : F[X] | IsLin m}.ncard = Fintype.card F ∧
      {m : F[X] | IsIRR m}.ncard = (Fintype.card F ^ 2 - Fintype.card F) / 2 ∧
      {m : F[X] | IsSQR m}.ncard = Fintype.card F ∧
      {m : F[X] | IsSQD m}.ncard = (Fintype.card F ^ 2 - Fintype.card F) / 2 :=
  ⟨ncard_isLin, ncard_isIRR, ncard_isSQR, ncard_isSQD_eq_div⟩

end CountingPolynomialTypes

section CentralizerHelpers

variable {F : Type*} [Field F]

private lemma minpolyClass_isLin_eq_singleton {a : F} :
    minpolyClass F (X - C a) = {Matrix.scalar (Fin 2) a} := by
  ext A
  simp only [mem_minpolyClass_iff, minpoly_eq_X_sub_C_iff, Set.mem_singleton_iff]

private def centSubgroup (A : Matrix (Fin 2) (Fin 2) F) : Subgroup (GL (Fin 2) F) where
  carrier := {U | Commute (U : Matrix (Fin 2) (Fin 2) F) A}
  one_mem' := Commute.one_left A
  mul_mem' hU hV := by
    change Commute (((_ * _ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) A
    rw [Units.val_mul]
    exact hU.mul_left hV
  inv_mem' {U} hU := by
    change Commute (((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) A
    rw [Commute, SemiconjBy]
    have h1 : ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (U : Matrix (Fin 2) (Fin 2) F) = 1 := U.inv_mul
    have h2 : (U : Matrix (Fin 2) (Fin 2) F) *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := U.mul_inv
    calc
      ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * A =
          ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * A * 1 := (mul_one _).symm
      _ = ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            (A * (U : Matrix (Fin 2) (Fin 2) F)) *
            ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
            rw [← h2]; simp only [mul_assoc]
      _ = ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            ((U : Matrix (Fin 2) (Fin 2) F) * A) *
            ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
            rw [hU.eq]
      _ = A * ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
            rw [← mul_assoc, h1, one_mul]

private lemma mem_centSubgroup_iff {A : Matrix (Fin 2) (Fin 2) F} {U : GL (Fin 2) F} :
    U ∈ centSubgroup A ↔ Commute (U : Matrix (Fin 2) (Fin 2) F) A :=
  Iff.rfl

private lemma ncard_minpolyClass_mul_natCard_centSubgroup {m : F[X]} (hdeg : m.natDegree = 2)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    (minpolyClass F m).ncard * Nat.card (centSubgroup A) = Nat.card (GL (Fin 2) F) := by
  let conjA : GL (Fin 2) F → minpolyClass F m := fun U =>
    ⟨(U : Matrix (Fin 2) (Fin 2) F) * A *
      ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F), by
      rw [minpolyClass_eq_conjOrbit hdeg hA]
      exact ⟨U, rfl⟩⟩
  have hcomm_iff : ∀ U V : GL (Fin 2) F, conjA U = conjA V ↔ U⁻¹ * V ∈ centSubgroup A := by
    intro U V
    rw [Subtype.mk.injEq, mem_centSubgroup_iff, Commute, SemiconjBy, Units.val_mul]
    have hU1 : (U : Matrix (Fin 2) (Fin 2) F) *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := U.mul_inv
    have hU2 : ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (U : Matrix (Fin 2) (Fin 2) F) = 1 := U.inv_mul
    have hV1 : (V : Matrix (Fin 2) (Fin 2) F) *
        ((V⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := V.mul_inv
    have hV2 : ((V⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (V : Matrix (Fin 2) (Fin 2) F) = 1 := V.inv_mul
    constructor
    · intro h
      calc
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            (V : Matrix (Fin 2) (Fin 2) F) * A =
            ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              ((V : Matrix (Fin 2) (Fin 2) F) * A * 1) := by
              simp only [mul_one, mul_assoc]
        _ = ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              ((V : Matrix (Fin 2) (Fin 2) F) * A *
                (((V⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
                  (V : Matrix (Fin 2) (Fin 2) F))) := by
              rw [hV2]
        _ = ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              ((V : Matrix (Fin 2) (Fin 2) F) * A *
                ((V⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
              (V : Matrix (Fin 2) (Fin 2) F) := by
              simp only [mul_assoc]
        _ = ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              ((U : Matrix (Fin 2) (Fin 2) F) * A *
                ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
              (V : Matrix (Fin 2) (Fin 2) F) := by
              rw [h]
        _ = A * (((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              (V : Matrix (Fin 2) (Fin 2) F)) := by
              simp only [mul_assoc]
              rw [← mul_assoc ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F), hU2, one_mul]
    · intro h
      have hmul : (U : Matrix (Fin 2) (Fin 2) F) *
            ((((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              (V : Matrix (Fin 2) (Fin 2) F)) * A) *
            ((V⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
          (U : Matrix (Fin 2) (Fin 2) F) *
            (A * (((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              (V : Matrix (Fin 2) (Fin 2) F))) *
            ((V⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
        rw [h]
      calc
        (U : Matrix (Fin 2) (Fin 2) F) * A *
            ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
            (U : Matrix (Fin 2) (Fin 2) F) * (A *
              ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) * 1 := by
              rw [mul_one, mul_assoc]
        _ = (U : Matrix (Fin 2) (Fin 2) F) *
              (A * (((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
                (V : Matrix (Fin 2) (Fin 2) F))) *
              ((V⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
              rw [← hV1]
              simp only [mul_assoc]
        _ = (U : Matrix (Fin 2) (Fin 2) F) *
              ((((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
                (V : Matrix (Fin 2) (Fin 2) F)) * A) *
              ((V⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) :=
              hmul.symm
        _ = (V : Matrix (Fin 2) (Fin 2) F) * A *
              ((V⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
              simp only [mul_assoc]
              rw [← mul_assoc (U : Matrix (Fin 2) (Fin 2) F), hU1, one_mul]
  let f : GL (Fin 2) F ⧸ centSubgroup A → minpolyClass F m :=
    Quotient.lift conjA fun U V hUV => (hcomm_iff U V).mpr (QuotientGroup.leftRel_apply.mp hUV)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn' with | h U =>
      induction q₂ using Quotient.inductionOn' with | h V =>
      exact QuotientGroup.eq.mpr ((hcomm_iff U V).mp hq)
    · rintro ⟨B, hB⟩
      rw [minpolyClass_eq_conjOrbit hdeg hA] at hB
      obtain ⟨U, rfl⟩ := hB
      exact ⟨(U : GL (Fin 2) F ⧸ centSubgroup A), rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf_bij),
    ← Subgroup.index_eq_card, Subgroup.index_mul_card]

private lemma scalar_add_smul_injective {A : Matrix (Fin 2) (Fin 2) F}
    (hns : A ∉ Set.range (Matrix.scalar (Fin 2))) :
    Function.Injective (fun p : F × F => Matrix.scalar (Fin 2) p.1 + p.2 • A) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  dsimp only at h
  have hsub : (b₁ - b₂) • A = Matrix.scalar (Fin 2) (a₂ - a₁) := by
    rw [sub_smul, map_sub]
    calc
      b₁ • A - b₂ • A = (Matrix.scalar (Fin 2) a₁ + b₁ • A) -
          (Matrix.scalar (Fin 2) a₁ + b₂ • A) := by abel
      _ = (Matrix.scalar (Fin 2) a₂ + b₂ • A) - (Matrix.scalar (Fin 2) a₁ + b₂ • A) := by
            rw [h]
      _ = Matrix.scalar (Fin 2) a₂ - Matrix.scalar (Fin 2) a₁ := by abel
  have hb : b₁ = b₂ := by
    by_contra hne
    have hinv : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
    refine hns ⟨(b₁ - b₂)⁻¹ * (a₂ - a₁), ?_⟩
    have hsmul := congrArg (fun M => (b₁ - b₂)⁻¹ • M) hsub
    rw [smul_smul, inv_mul_cancel₀ hinv, one_smul] at hsmul
    rw [hsmul]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  subst hb
  have hsc : Matrix.scalar (Fin 2) a₁ = Matrix.scalar (Fin 2) a₂ := by
    simpa using h
  have ha : a₁ = a₂ := by
    have h0 := congrFun₂ hsc 0 0
    simpa [Matrix.scalar_apply] using h0
  subst ha
  rfl

private lemma natCard_centSubgroup_eq_natCard_det_ne_zero {A : Matrix (Fin 2) (Fin 2) F}
    (hns : A ∉ Set.range (Matrix.scalar (Fin 2))) :
    Nat.card (centSubgroup A) =
      Nat.card {p : F × F // (Matrix.scalar (Fin 2) p.1 + p.2 • A).det ≠ 0} := by
  classical
  have hinj := scalar_add_smul_injective hns
  let toF : centSubgroup A → {p : F × F // (Matrix.scalar (Fin 2) p.1 + p.2 • A).det ≠ 0} :=
    fun ⟨U, hU⟩ =>
      have hcomm : Commute A (U : Matrix (Fin 2) (Fin 2) F) :=
        (mem_centSubgroup_iff.mp hU).symm
      have hex : ∃ a b : F, (U : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) a + b • A :=
        (TauCeti.commute_fin_two_iff hns).mp hcomm
      let a := Classical.choose hex
      let b := Classical.choose (Classical.choose_spec hex)
      have hab : (U : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) a + b • A :=
        Classical.choose_spec (Classical.choose_spec hex)
      have hdet : (Matrix.scalar (Fin 2) a + b • A).det ≠ 0 := by
        intro h0
        have h1 : ((U : Matrix (Fin 2) (Fin 2) F) *
            ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)).det = 1 := by
          rw [U.mul_inv, Matrix.det_one]
        rw [Matrix.det_mul, hab, h0, zero_mul] at h1
        exact zero_ne_one h1
      ⟨(a, b), hdet⟩
  let invF : {p : F × F // (Matrix.scalar (Fin 2) p.1 + p.2 • A).det ≠ 0} → centSubgroup A :=
    fun ⟨p, hp⟩ =>
      ⟨Matrix.nonsingInvUnit (Matrix.scalar (Fin 2) p.1 + p.2 • A) (Ne.isUnit hp), by
        rw [mem_centSubgroup_iff]
        exact ((TauCeti.commute_fin_two_iff hns).mpr ⟨p.1, p.2, rfl⟩).symm⟩
  have e : centSubgroup A ≃ {p : F × F // (Matrix.scalar (Fin 2) p.1 + p.2 • A).det ≠ 0} :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨U, hU⟩ => by
        apply Subtype.ext
        apply Units.ext
        have hcomm : Commute A (U : Matrix (Fin 2) (Fin 2) F) :=
          (mem_centSubgroup_iff.mp hU).symm
        have hex : ∃ a b : F,
            (U : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) a + b • A :=
          (TauCeti.commute_fin_two_iff hns).mp hcomm
        exact (Classical.choose_spec (Classical.choose_spec hex)).symm
      right_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        apply hinj
        have hcomm : Commute A (Matrix.scalar (Fin 2) p.1 + p.2 • A) :=
          (TauCeti.commute_fin_two_iff hns).mpr ⟨p.1, p.2, rfl⟩
        have hex : ∃ a b : F,
            Matrix.scalar (Fin 2) p.1 + p.2 • A = Matrix.scalar (Fin 2) a + b • A :=
          (TauCeti.commute_fin_two_iff hns).mp hcomm
        exact (Classical.choose_spec (Classical.choose_spec hex)).symm }
  exact Nat.card_congr e

private lemma det_scalar_add_smul {m : F[X]} (hdeg : m.natDegree = 2)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) (a b : F) :
    (Matrix.scalar (Fin 2) a + b • A).det =
      m.coeff 0 * b ^ 2 - m.coeff 1 * a * b + a ^ 2 := by
  have hsc : Matrix.scalar (Fin 2) a = a • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  have hrew : Matrix.scalar (Fin 2) a + b • A =
      b • A - (-a) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [hsc, neg_smul, sub_neg_eq_add, add_comm]
  rw [hrew, TauCeti.Matrix.det_smul_sub_smul_one_fin_two]
  obtain ⟨ht, hd⟩ := trace_and_det_eq_of_mem_minpolyClass hdeg hA
  rw [ht, hd]
  ring

private lemma eq_X_sq_add_C_mul_X_add_C {m : F[X]} (hm : m.Monic) (hdeg : m.natDegree = 2) :
    m = X ^ 2 + C (m.coeff 1) * X + C (m.coeff 0) := by
  ext k
  rcases k with _ | _ | k
  · simp [coeff_C]
  · simp [coeff_C]
  · by_cases hk : k = 0
    · subst hk
      have h2 : m.coeff 2 = 1 := by rw [← hdeg]; exact hm.leadingCoeff
      simp [h2]
    · have hk2 : m.natDegree < k + 2 := by rw [hdeg]; omega
      have hm0 : m.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk2
      have hX2 : ((X : F[X]) ^ 2).coeff (k + 2) = 0 := by
        rw [coeff_X_pow]; simp [hk]
      simp [hm0, hX2]

end CentralizerHelpers

section ClassSizes

variable {F : Type*} [Field F] [Fintype F]

private lemma natCard_ne_zero {α : Type*} [Fintype α] [Zero α] :
    Nat.card {x : α // x ≠ 0} = Fintype.card α - 1 := by
  classical
  let e : {x : α // x ≠ 0} ⊕ Unit ≃ α :=
    { toFun := Sum.elim Subtype.val (fun _ => 0)
      invFun := fun x => if h : x = 0 then .inr () else .inl ⟨x, h⟩
      left_inv := fun x => by
        rcases x with ⟨x, hx⟩ | ⟨⟩
        · simp [hx]
        · simp
      right_inv := fun x => by
        by_cases hx : x = 0 <;> simp [hx] }
  have hcard := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit,
    Nat.card_eq_fintype_card (α := α)] at hcard
  omega

omit [Fintype F] in
/-- A LIN minimal polynomial class has cardinality `1`. -/
theorem ncard_minpolyClass_isLin {m : F[X]} (hm : IsLin m) :
    (minpolyClass F m).ncard = 1 := by
  obtain ⟨a, rfl⟩ := isLin_iff_exists_X_sub_C.mp hm
  rw [minpolyClass_isLin_eq_singleton, Set.ncard_singleton]

/-- An IRR minimal polynomial class has cardinality `|F| ^ 2 - |F|`. -/
theorem ncard_minpolyClass_isIRR {m : F[X]} (hm : IsIRR m) :
    (minpolyClass F m).ncard = Fintype.card F ^ 2 - Fintype.card F := by
  obtain ⟨A, hA⟩ := exists_mem_minpolyClass_of_natDegree_eq_two hm.monic hm.natDegree_eq
  have hns : A ∉ Set.range (Matrix.scalar (Fin 2)) :=
    notMem_range_scalar_of_natDegree_minpoly_eq_two
      ((mem_minpolyClass_iff.mp hA) ▸ hm.natDegree_eq)
  have hdet_nz : ∀ p : F × F,
      (Matrix.scalar (Fin 2) p.1 + p.2 • A).det ≠ 0 ↔ p ≠ (0, 0) := by
    rintro ⟨a, b⟩
    rw [det_scalar_add_smul hm.natDegree_eq hA]
    constructor
    · intro hnz h0
      rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      simp at hnz
    · intro hne h0
      by_cases hb : b = 0
      · subst hb
        have ha : a = 0 := by
          have : a ^ 2 = 0 := by simpa using h0
          exact sq_eq_zero_iff.mp this
        subst ha
        exact hne rfl
      · have hm_eq := eq_X_sq_add_C_mul_X_add_C hm.monic hm.natDegree_eq
        have hev : m.eval (-a / b) = 0 := by
          have hmul : b ^ 2 * m.eval (-a / b) = 0 := by
            conv_lhs => rw [hm_eq]
            simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
            calc
              b ^ 2 * ((-a / b) ^ 2 + m.coeff 1 * (-a / b) + m.coeff 0) =
                  m.coeff 0 * b ^ 2 - m.coeff 1 * a * b + a ^ 2 := by
                field_simp [hb]
                ring
              _ = 0 := h0
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hb)
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev
        rcases hm.irreducible.isUnit_or_isUnit hq with hu | hu
        · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
        · have hq0 : q ≠ 0 := fun h => hm.monic.ne_zero (by simp [hq, h])
          have hsum := Polynomial.natDegree_mul (monic_X_sub_C (-a / b)).ne_zero hq0
          rw [← hq, hm.natDegree_eq, natDegree_X_sub_C,
            Polynomial.natDegree_eq_zero_of_isUnit hu] at hsum
          omega
  have hcent : Nat.card (centSubgroup A) = Fintype.card F ^ 2 - 1 := by
    rw [natCard_centSubgroup_eq_natCard_det_ne_zero hns]
    let e : {p : F × F // (Matrix.scalar (Fin 2) p.1 + p.2 • A).det ≠ 0} ≃
        {p : F × F // p ≠ 0} :=
      { toFun := fun ⟨p, hp⟩ => ⟨p, (hdet_nz p).mp hp⟩
        invFun := fun ⟨p, hp⟩ => ⟨p, (hdet_nz p).mpr hp⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr e, natCard_ne_zero, Fintype.card_prod, sq]
  have horb := ncard_minpolyClass_mul_natCard_centSubgroup hm.natDegree_eq hA
  rw [hcent, TauCeti.natCard_GL_fin_two_eq_sq_sub_one_mul, Nat.card_eq_fintype_card] at horb
  have hpos : 0 < Fintype.card F ^ 2 - 1 := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    have h4 : 4 ≤ Fintype.card F ^ 2 := by nlinarith
    omega
  have hdiv := Nat.mul_right_cancel hpos (horb.trans (mul_comm _ _))
  rw [hdiv, Nat.mul_sub_left_distrib, mul_one, sq]

/-- An SQR minimal polynomial class has cardinality `|F| ^ 2 - 1`. -/
theorem ncard_minpolyClass_isSQR {m : F[X]} (hm : IsSQR m) :
    (minpolyClass F m).ncard = Fintype.card F ^ 2 - 1 := by
  obtain ⟨r, rfl⟩ := isSQR_iff.mp hm
  have hmon : ((X - C r) ^ 2).Monic := (monic_X_sub_C r).pow 2
  have hdeg : ((X - C r) ^ 2).natDegree = 2 := by simp [natDegree_pow]
  obtain ⟨A, hA⟩ := exists_mem_minpolyClass_of_natDegree_eq_two hmon hdeg
  have hns : A ∉ Set.range (Matrix.scalar (Fin 2)) :=
    notMem_range_scalar_of_natDegree_minpoly_eq_two ((mem_minpolyClass_iff.mp hA) ▸ hdeg)
  have hpoly : (X - C r) ^ 2 = X ^ 2 - C (2 * r) * X + C (r ^ 2) := by
    rw [sub_sq, map_mul, map_ofNat, map_pow]
    ring
  have hc0 : ((X - C r) ^ 2).coeff 0 = r ^ 2 := by
    simp [-map_pow, hpoly, coeff_X_pow, coeff_C]
  have hc1 : ((X - C r) ^ 2).coeff 1 = -(2 * r) := by
    simp [-map_pow, hpoly, coeff_X_pow, coeff_C]
  have hdet_nz : ∀ p : F × F,
      (Matrix.scalar (Fin 2) p.1 + p.2 • A).det ≠ 0 ↔ p.1 + r * p.2 ≠ 0 := by
    rintro ⟨a, b⟩
    rw [det_scalar_add_smul hdeg hA, hc0, hc1]
    have hsq : r ^ 2 * b ^ 2 - -(2 * r) * a * b + a ^ 2 = (a + r * b) ^ 2 := by ring
    rw [hsq]
    exact pow_ne_zero_iff (by norm_num)
  have hcent : Nat.card (centSubgroup A) = (Fintype.card F - 1) * Fintype.card F := by
    rw [natCard_centSubgroup_eq_natCard_det_ne_zero hns]
    let e : {p : F × F // (Matrix.scalar (Fin 2) p.1 + p.2 • A).det ≠ 0} ≃
        {u : F // u ≠ 0} × F :=
      { toFun := fun ⟨p, hp⟩ => (⟨p.1 + r * p.2, (hdet_nz p).mp hp⟩, p.2)
        invFun := fun ⟨⟨u, hu⟩, b⟩ =>
          ⟨(u - r * b, b), (hdet_nz (u - r * b, b)).mpr (by simpa using hu)⟩
        left_inv := fun ⟨⟨a, b⟩, _⟩ => by simp
        right_inv := fun ⟨⟨u, _⟩, b⟩ => by simp }
    rw [Nat.card_congr e, Nat.card_prod, natCard_ne_zero, Nat.card_eq_fintype_card]
  have horb := ncard_minpolyClass_mul_natCard_centSubgroup hdeg hA
  rw [hcent, TauCeti.natCard_GL_fin_two_eq_sq_sub_one_mul, Nat.card_eq_fintype_card] at horb
  have hpos : 0 < (Fintype.card F - 1) * Fintype.card F := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    exact Nat.mul_pos (by omega) (by omega)
  have heq : (Fintype.card F ^ 2 - 1) * (Fintype.card F * (Fintype.card F - 1)) =
      (Fintype.card F ^ 2 - 1) * ((Fintype.card F - 1) * Fintype.card F) := by
    rw [mul_comm (Fintype.card F) (Fintype.card F - 1)]
  exact Nat.mul_right_cancel hpos (horb.trans heq)

/-- An SQD minimal polynomial class has cardinality `|F| ^ 2 + |F|`. -/
theorem ncard_minpolyClass_isSQD {m : F[X]} (hm : IsSQD m) :
    (minpolyClass F m).ncard = Fintype.card F ^ 2 + Fintype.card F := by
  obtain ⟨r, s, hrs, rfl⟩ := isSQD_iff.mp hm
  have hmon : ((X - C r) * (X - C s)).Monic := (monic_X_sub_C r).mul (monic_X_sub_C s)
  have hdeg : ((X - C r) * (X - C s)).natDegree = 2 := by
    rw [natDegree_mul (monic_X_sub_C r).ne_zero (monic_X_sub_C s).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C]
  obtain ⟨A, hA⟩ := exists_mem_minpolyClass_of_natDegree_eq_two hmon hdeg
  have hns : A ∉ Set.range (Matrix.scalar (Fin 2)) :=
    notMem_range_scalar_of_natDegree_minpoly_eq_two ((mem_minpolyClass_iff.mp hA) ▸ hdeg)
  have hpoly : (X - C r) * (X - C s) = X ^ 2 - C (r + s) * X + C (r * s) := by
    rw [map_add, map_mul]
    ring
  have hc0 : ((X - C r) * (X - C s)).coeff 0 = r * s := by
    simp [hpoly, coeff_X_pow, coeff_C]
  have hc1 : ((X - C r) * (X - C s)).coeff 1 = -(r + s) := by
    simp [hpoly, coeff_X_pow, coeff_C]
  have hdet_nz : ∀ p : F × F,
      (Matrix.scalar (Fin 2) p.1 + p.2 • A).det ≠ 0 ↔
        p.1 + r * p.2 ≠ 0 ∧ p.1 + s * p.2 ≠ 0 := by
    rintro ⟨a, b⟩
    rw [det_scalar_add_smul hdeg hA, hc0, hc1]
    have hfac : r * s * b ^ 2 - -(r + s) * a * b + a ^ 2 = (a + r * b) * (a + s * b) := by
      ring
    rw [hfac]
    exact mul_ne_zero_iff
  have hrs0 : r - s ≠ 0 := sub_ne_zero.mpr hrs
  have hcent : Nat.card (centSubgroup A) = (Fintype.card F - 1) ^ 2 := by
    rw [natCard_centSubgroup_eq_natCard_det_ne_zero hns]
    let e : {p : F × F // (Matrix.scalar (Fin 2) p.1 + p.2 • A).det ≠ 0} ≃
        {u : F // u ≠ 0} × {v : F // v ≠ 0} :=
      { toFun := fun ⟨p, hp⟩ =>
          (⟨p.1 + r * p.2, ((hdet_nz p).mp hp).1⟩,
            ⟨p.1 + s * p.2, ((hdet_nz p).mp hp).2⟩)
        invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ =>
          ⟨((r * v - s * u) / (r - s), (u - v) / (r - s)),
            (hdet_nz _).mpr ⟨by
              have h1 : (r * v - s * u) / (r - s) + r * ((u - v) / (r - s)) = u := by
                field_simp [hrs0]
                ring
              rwa [h1], by
              have h2 : (r * v - s * u) / (r - s) + s * ((u - v) / (r - s)) = v := by
                field_simp [hrs0]
                ring
              rwa [h2]⟩⟩
        left_inv := fun ⟨⟨a, b⟩, _⟩ => by
          ext
          · dsimp only
            field_simp [hrs0]
            ring
          · dsimp only
            field_simp [hrs0]
            ring
        right_inv := fun ⟨⟨u, _⟩, ⟨v, _⟩⟩ => by
          ext
          · dsimp only
            field_simp [hrs0]
            ring
          · dsimp only
            field_simp [hrs0]
            ring }
    rw [Nat.card_congr e, Nat.card_prod, natCard_ne_zero, sq]
  have horb := ncard_minpolyClass_mul_natCard_centSubgroup hdeg hA
  rw [hcent, TauCeti.natCard_GL_fin_two, Nat.card_eq_fintype_card] at horb
  have hpos : 0 < (Fintype.card F - 1) ^ 2 := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    exact pow_pos (by omega) 2
  have heq : (Fintype.card F - 1) ^ 2 * (Fintype.card F * (Fintype.card F + 1)) =
      (Fintype.card F ^ 2 + Fintype.card F) * (Fintype.card F - 1) ^ 2 := by
    rw [mul_comm ((Fintype.card F - 1) ^ 2)]
    congr 1
    ring
  exact Nat.mul_right_cancel hpos (horb.trans heq)

/-- Sizes of the four types (LIN, IRR, SQR, SQD) of minimal polynomial classes in `M_2(F)` over a
finite field `F`. -/
theorem class_sizes (m : F[X]) :
    (IsLin m → (minpolyClass F m).ncard = 1) ∧
      (IsIRR m → (minpolyClass F m).ncard = Fintype.card F ^ 2 - Fintype.card F) ∧
      (IsSQR m → (minpolyClass F m).ncard = Fintype.card F ^ 2 - 1) ∧
      (IsSQD m → (minpolyClass F m).ncard = Fintype.card F ^ 2 + Fintype.card F) :=
  ⟨ncard_minpolyClass_isLin, ncard_minpolyClass_isIRR, ncard_minpolyClass_isSQR,
    ncard_minpolyClass_isSQD⟩

end ClassSizes

section TheoremIRR

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- Every LIN minimal polynomial class contains exactly `2` core subsets. -/
theorem natCard_core_subsets_isLin {m : F[X]} (hm : IsLin m) :
    Nat.card {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S} = 2 := by
  obtain ⟨a, rfl⟩ := isLin_iff_exists_X_sub_C.mp hm
  have e : Bool ≃
      {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F (X - C a) ∧ IsCore S} := by
    classical
    exact
      { toFun := fun b =>
          if b then
            ⟨{Matrix.scalar (Fin 2) a}, by rw [minpolyClass_isLin_eq_singleton],
              isCore_of_subset_minpolyClass_isLin hm (by rw [minpolyClass_isLin_eq_singleton])⟩
          else
            ⟨∅, Set.empty_subset _, isCore_empty⟩
        invFun := fun ⟨S, _, _⟩ => decide (Matrix.scalar (Fin 2) a ∈ S)
        left_inv := fun b => by cases b <;> simp
        right_inv := fun ⟨S, hS, _⟩ => by
          rw [minpolyClass_isLin_eq_singleton, Set.subset_singleton_iff_eq] at hS
          rcases hS with rfl | rfl <;> simp }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

omit [Fintype F] in
/-- Every LIN minimal polynomial class contains `0` noncore subsets. -/
theorem natCard_noncore_subsets_isLin {m : F[X]} (hm : IsLin m) :
    Nat.card {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S} = 0 := by
  have hempty :
      IsEmpty {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S} :=
    ⟨fun ⟨_, hS, hnc⟩ => hnc (isCore_of_subset_minpolyClass_isLin hm hS)⟩
  exact Nat.card_of_isEmpty

omit [Fintype F] in
private lemma noncore_subset_isIRR_iff_exists_singleton [Finite F] {m : F[X]} (hm : IsIRR m)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} :
    S ⊆ minpolyClass F m ∧ ¬ IsCore S ↔ ∃ A ∈ minpolyClass F m, S = {A} := by
  constructor
  · rintro ⟨hS, hnc⟩
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      exact hnc isCore_empty
    have hlt : S.ncard < 2 := by
      rw [isCore_iff_two_le_ncard_of_isIRR hm hS hne] at hnc
      omega
    have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hne
    have h1 : S.ncard = 1 := by omega
    obtain ⟨A, rfl⟩ := Set.ncard_eq_one.mp h1
    exact ⟨A, hS (Set.mem_singleton A), rfl⟩
  · rintro ⟨A, hAm, rfl⟩
    have hsub : ({A} : Set (Matrix (Fin 2) (Fin 2) F)) ⊆ minpolyClass F m :=
      Set.singleton_subset_iff.mpr hAm
    refine ⟨hsub, ?_⟩
    rw [isCore_iff_two_le_ncard_of_isIRR hm hsub (Set.singleton_nonempty A), Set.ncard_singleton]
    omega

/-- Every IRR minimal polynomial class contains `|F| ^ 2 - |F|` noncore subsets. -/
theorem natCard_noncore_subsets_isIRR {m : F[X]} (hm : IsIRR m) :
    Nat.card {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S} =
      Fintype.card F ^ 2 - Fintype.card F := by
  let e : minpolyClass F m ≃
      {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S} :=
    Equiv.ofBijective
      (fun ⟨A, hA⟩ =>
        ⟨{A}, (noncore_subset_isIRR_iff_exists_singleton hm).mpr ⟨A, hA, rfl⟩⟩)
      ⟨fun ⟨A, _⟩ ⟨B, _⟩ h =>
        Subtype.ext (Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val h)),
       fun ⟨S, hS, hnc⟩ => by
        obtain ⟨A, hA, rfl⟩ := (noncore_subset_isIRR_iff_exists_singleton hm).mp ⟨hS, hnc⟩
        exact ⟨⟨A, hA⟩, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_coe_set_eq, ncard_minpolyClass_isIRR hm]

/-- Every IRR minimal polynomial class contains `2 ^ (|F| ^ 2 - |F|) - (|F| ^ 2 - |F|)` core
subsets. -/
theorem natCard_core_subsets_isIRR {m : F[X]} (hm : IsIRR m) :
    Nat.card {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S} =
      2 ^ (Fintype.card F ^ 2 - Fintype.card F) - (Fintype.card F ^ 2 - Fintype.card F) := by
  have e₁ : {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m} ≃
      {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S} ⊕
        {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S} := by
    classical
    exact
      { toFun := fun ⟨S, hS⟩ =>
          if hc : IsCore S then .inl ⟨S, hS, hc⟩ else .inr ⟨S, hS, hc⟩
        invFun := Sum.elim (fun ⟨S, hS, _⟩ => ⟨S, hS⟩) (fun ⟨S, hS, _⟩ => ⟨S, hS⟩)
        left_inv := fun ⟨S, hS⟩ => by
          by_cases hc : IsCore S <;> simp [hc]
        right_inv := fun x => by
          rcases x with ⟨S, hS, hc⟩ | ⟨S, hS, hc⟩ <;> simp [hc] }
  have e₂ : {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m} ≃
      (minpolyClass F m → Bool) := by
    classical
    exact
      { toFun := fun ⟨S, _⟩ A => if A.1 ∈ S then true else false
        invFun := fun f =>
          ⟨{A | ∃ hA : A ∈ minpolyClass F m, f ⟨A, hA⟩ = true},
            fun _ ⟨hA, _⟩ => hA⟩
        left_inv := fun ⟨S, hS⟩ => by
          ext A
          simp only [Set.mem_ofPred_eq]
          by_cases hA : A ∈ S
          · simpa [hA] using mem_minpolyClass_iff.mp (hS hA)
          · simp [hA]
        right_inv := fun f => by
          ext ⟨A, hA⟩
          dsimp only
          split_ifs with h
          · obtain ⟨_, hf⟩ := h
            exact hf.symm
          · exact (Bool.eq_false_iff.mpr fun hf => h ⟨hA, hf⟩).symm }
  have hsum := Nat.card_congr e₁
  rw [Nat.card_sum, Nat.card_congr e₂, Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_bool, Nat.card_coe_set_eq, ncard_minpolyClass_isIRR hm,
    natCard_noncore_subsets_isIRR hm] at hsum
  omega

/-- Counts of core subsets for LIN classes and noncore subsets for IRR classes. -/
theorem theorem_IRR (m : F[X]) :
    (IsLin m →
      Nat.card {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S} = 2) ∧
      (IsIRR m →
        Nat.card {S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S} =
          Fintype.card F ^ 2 - Fintype.card F) :=
  ⟨natCard_core_subsets_isLin, natCard_noncore_subsets_isIRR⟩

end TheoremIRR

end Papers.arxiv_2405_04106
