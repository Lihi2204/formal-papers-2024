module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. C. Huarcaya, Joe Palacios, "On
   polynomial automorphisms of Nagata type", arXiv:2401.12523, https://arxiv.org/abs/2401.12523.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Jacobian.PolyMap
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Nagata Polynomial Maps and Their Jacobian Determinants

This module formalizes the family of Nagata-type polynomial maps on `MvPolynomial (Fin 3) R`,
together with the classical Nagata and Bass specializations, the map Milnor number and its
constancy on all Nagata maps, explicit non-automorphism examples, the formal Jacobian determinant
and its partial-differential-equation characterization, and the explicit polynomial inverse when
the parameter polynomial depends on `X 0 * X 2 + X 1 ^ 2` and `X 2`. All results are proved in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_12523.nagataMap`, `Papers.arxiv_2401_12523.nagataAlgHom`,
  `Papers.arxiv_2401_12523.nagataMap_zero_eq_X`,
  `Papers.arxiv_2401_12523.nagataAlgHom_zero`: Nagata polynomial maps and induced algebra
  endomorphisms.
- `Papers.arxiv_2401_12523.classicalNagataPhi`, `Papers.arxiv_2401_12523.bassNagataPhi`,
  `Papers.arxiv_2401_12523.classicalNagataMap`: classical Nagata and Bass-type specializations.
- `Papers.arxiv_2401_12523.mapMilnorNumber`,
  `Papers.arxiv_2401_12523.ideal_span_nagataMap_eq`,
  `Papers.arxiv_2401_12523.mapMilnorNumber_nagataMap`: map Milnor number and proof that every
  Nagata map has map Milnor number `1`.
- `Papers.arxiv_2401_12523.eval_nagataMap_X_zero_collision`,
  `Papers.arxiv_2401_12523.not_injective_eval_nagataMap_X_zero`,
  `Papers.arxiv_2401_12523.not_hasPolyInverse_nagataMap_X_zero`,
  `Papers.arxiv_2401_12523.eval_nagataMap_X_one_collision`,
  `Papers.arxiv_2401_12523.not_injective_eval_nagataMap_X_one`,
  `Papers.arxiv_2401_12523.not_hasPolyInverse_nagataMap_X_one`: non-invertibility witnesses for
  `φ = X 0` and `φ = X 1`.
- `Papers.arxiv_2401_12523.det_jacobianMatrix_nagataMap`,
  `Papers.arxiv_2401_12523.exists_ne_zero_det_jacobianMatrix_nagataMap_iff`,
  `Papers.arxiv_2401_12523.isUnit_det_jacobianMatrix_nagataMap_iff`: Jacobian determinant formula
  and equivalence with `-2 * X 1 * pderiv 0 φ + X 2 * pderiv 1 φ = 0`.
- `Papers.arxiv_2401_12523.nagataInvMap`,
  `Papers.arxiv_2401_12523.nagataInvMap_eq_nagataMap_neg`,
  `Papers.arxiv_2401_12523.isPolyInverse_nagataMap_of_eq_aeval`,
  `Papers.arxiv_2401_12523.nagataAlgEquiv`,
  `Papers.arxiv_2401_12523.isPolyInverse_classicalNagataMap`,
  `Papers.arxiv_2401_12523.det_jacobianMatrix_classicalNagataMap`,
  `Papers.arxiv_2401_12523.isPolyInverse_bassNagataMap`,
  `Papers.arxiv_2401_12523.det_jacobianMatrix_bassNagataMap`: explicit two-sided polynomial
  inverses and algebra automorphisms.

## Source correspondence

- `article.tex` (Section 1 `\eqref{nagaut}` and Section 2 through
  Proposition 2 `\label{automp}`):
  - Equation `\eqref{nagaut}`: `classicalNagataPhi`, `classicalNagataMap`,
    `isPolyInverse_classicalNagataMap`, `hasPolyInverse_classicalNagataMap`,
    `det_jacobianMatrix_classicalNagataMap`.
  - Definition 1 (`\eqref{eqnag}`) and Bass specialization: `nagataMap`, `nagataAlgHom`,
    `nagataMap_zero_eq_X`, `nagataAlgHom_zero`, `bassNagataPhi`, `isPolyInverse_bassNagataMap`,
    `hasPolyInverse_bassNagataMap`, `det_jacobianMatrix_bassNagataMap`.
  - Lemma 1: `mapMilnorNumber`, `ideal_span_nagataMap_eq`,
    `mapMilnorNumber_nagataMap`.
  - Remark 1: `eval_nagataMap_X_zero_collision`, `not_injective_eval_nagataMap_X_zero`,
    `not_hasPolyInverse_nagataMap_X_zero`, `eval_nagataMap_X_one_collision`,
    `not_injective_eval_nagataMap_X_one`, `not_hasPolyInverse_nagataMap_X_one`.
  - Proposition 1: `det_jacobianMatrix_nagataMap`,
    `exists_ne_zero_det_jacobianMatrix_nagataMap_iff`, `isUnit_det_jacobianMatrix_nagataMap_iff`.
  - Proposition 2 (`\label{automp}`, `\eqref{pinverse}`): `nagataInvMap`,
    `nagataInvMap_eq_nagataMap_neg`, `isPolyInverse_nagataMap_of_eq_aeval`, `nagataAlgEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_12523

open MvPolynomial

section NagataDefinition

/-- The Nagata polynomial map associated to `φ : MvPolynomial (Fin 3) R`, given in coordinates by
`(X 0 - 2 * X 1 * φ - X 2 * φ ^ 2, X 1 + X 2 * φ, X 2)`. -/
@[expose]
noncomputable def nagataMap {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    Fin 3 → MvPolynomial (Fin 3) R :=
  ![X 0 - 2 * X 1 * φ - X 2 * φ ^ 2, X 1 + X 2 * φ, X 2]

/-- Definitional expansion of `nagataMap`. -/
theorem nagataMap_def {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataMap φ = ![X 0 - 2 * X 1 * φ - X 2 * φ ^ 2, X 1 + X 2 * φ, X 2] := rfl

/-- The `0`-th coordinate of `nagataMap φ` is `X 0 - 2 * X 1 * φ - X 2 * φ ^ 2`. -/
@[simp, grind =]
theorem nagataMap_apply_zero {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataMap φ 0 = X 0 - 2 * X 1 * φ - X 2 * φ ^ 2 := rfl

/-- The `1`-st coordinate of `nagataMap φ` is `X 1 + X 2 * φ`. -/
@[simp, grind =]
theorem nagataMap_apply_one {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataMap φ 1 = X 1 + X 2 * φ := rfl

/-- The `2`-nd coordinate of `nagataMap φ` is `X 2`. -/
@[simp, grind =]
theorem nagataMap_apply_two {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataMap φ 2 = X 2 := rfl

/-- At `φ = 0`, `nagataMap 0` coincides with the identity polynomial map `X`. -/
@[simp]
theorem nagataMap_zero_eq_X {R : Type*} [CommRing R] :
    nagataMap (0 : MvPolynomial (Fin 3) R) = X := by
  refine _root_.funext fun i ↦ ?_
  fin_cases i <;> simp

/-- The `R`-algebra endomorphism of `MvPolynomial (Fin 3) R` induced by `nagataMap φ`. -/
@[expose]
noncomputable def nagataAlgHom {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (nagataMap φ)

/-- Definitional expansion of `nagataAlgHom`. -/
theorem nagataAlgHom_def {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataAlgHom φ = MvPolynomial.aeval (nagataMap φ) := rfl

/-- Action of `nagataAlgHom φ` on coordinate variables `X i`. -/
@[simp, grind =]
theorem nagataAlgHom_X {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) (i : Fin 3) :
    nagataAlgHom φ (X i) = nagataMap φ i := by
  simp [nagataAlgHom_def]

/-- At `φ = 0`, `nagataAlgHom 0` is the identity `R`-algebra endomorphism. -/
@[simp]
theorem nagataAlgHom_zero {R : Type*} [CommRing R] :
    nagataAlgHom (0 : MvPolynomial (Fin 3) R) = AlgHom.id R (MvPolynomial (Fin 3) R) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp

/-- The classical Nagata parameter `X 0 * X 2 + X 1 ^ 2` in `MvPolynomial (Fin 3) R`. -/
@[expose]
noncomputable def classicalNagataPhi {R : Type*} [CommRing R] : MvPolynomial (Fin 3) R :=
  X 0 * X 2 + X 1 ^ 2

/-- Definitional expansion of `classicalNagataPhi`. -/
theorem classicalNagataPhi_def {R : Type*} [CommRing R] :
    (classicalNagataPhi : MvPolynomial (Fin 3) R) = X 0 * X 2 + X 1 ^ 2 := rfl

/-- The Bass-type parameter `C r * (X 0 * X 2 + X 1 ^ 2)` in `MvPolynomial (Fin 3) R`. -/
@[expose]
noncomputable def bassNagataPhi {R : Type*} [CommRing R] (r : R) : MvPolynomial (Fin 3) R :=
  C r * (X 0 * X 2 + X 1 ^ 2)

/-- Definitional expansion of `bassNagataPhi`. -/
theorem bassNagataPhi_def {R : Type*} [CommRing R] (r : R) :
    bassNagataPhi r = C r * (X 0 * X 2 + X 1 ^ 2) := rfl

/-- At `r = 1`, `bassNagataPhi 1` coincides with `classicalNagataPhi`. -/
@[simp]
theorem bassNagataPhi_one {R : Type*} [CommRing R] :
    (bassNagataPhi (1 : R) : MvPolynomial (Fin 3) R) = classicalNagataPhi := by
  simp [bassNagataPhi_def, classicalNagataPhi_def]

/-- At `r = 0`, `bassNagataPhi 0` vanishes. -/
@[simp]
theorem bassNagataPhi_zero {R : Type*} [CommRing R] :
    (bassNagataPhi (0 : R) : MvPolynomial (Fin 3) R) = 0 := by
  simp [bassNagataPhi_def]

/-- The classical Nagata polynomial map `nagataMap classicalNagataPhi`. -/
@[expose]
noncomputable def classicalNagataMap {R : Type*} [CommRing R] : Fin 3 → MvPolynomial (Fin 3) R :=
  nagataMap classicalNagataPhi

/-- Definitional expansion of `classicalNagataMap`. -/
theorem classicalNagataMap_def {R : Type*} [CommRing R] :
    (classicalNagataMap : Fin 3 → MvPolynomial (Fin 3) R) = nagataMap classicalNagataPhi := rfl

end NagataDefinition

section MapMilnorNumber

/-- The map Milnor number of a polynomial map `P : Fin 3 → MvPolynomial (Fin 3) F` over a field
`F`, defined as the `F`-vector space dimension of the quotient `MvPolynomial (Fin 3) F ⧸
Ideal.span (Set.range P)`. -/
@[expose]
noncomputable def mapMilnorNumber {F : Type*} [Field F]
    (P : Fin 3 → MvPolynomial (Fin 3) F) : ℕ :=
  Module.finrank F (MvPolynomial (Fin 3) F ⧸ Ideal.span (Set.range P))

/-- Definitional expansion of `mapMilnorNumber`. -/
theorem mapMilnorNumber_def {F : Type*} [Field F] (P : Fin 3 → MvPolynomial (Fin 3) F) :
    mapMilnorNumber P =
      Module.finrank F (MvPolynomial (Fin 3) F ⧸ Ideal.span (Set.range P)) := rfl

/-- The ideal generated by the coordinates of `nagataMap φ` equals `Ideal.span {X 0, X 1, X 2}`
for every `φ : MvPolynomial (Fin 3) R`. -/
theorem ideal_span_nagataMap_eq {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    Ideal.span (Set.range (nagataMap φ)) =
      Ideal.span ({X 0, X 1, X 2} : Set (MvPolynomial (Fin 3) R)) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hx0 : (X 0 : MvPolynomial (Fin 3) R) ∈
        Ideal.span ({X 0, X 1, X 2} : Set (MvPolynomial (Fin 3) R)) :=
      Ideal.subset_span (by simp)
    have hx1 : (X 1 : MvPolynomial (Fin 3) R) ∈
        Ideal.span ({X 0, X 1, X 2} : Set (MvPolynomial (Fin 3) R)) :=
      Ideal.subset_span (by simp)
    have hx2 : (X 2 : MvPolynomial (Fin 3) R) ∈
        Ideal.span ({X 0, X 1, X 2} : Set (MvPolynomial (Fin 3) R)) :=
      Ideal.subset_span (by simp)
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, nagataMap_apply_zero]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ hx0 (Ideal.mul_mem_right _ _
        (Ideal.mul_mem_left _ _ hx1))) (Ideal.mul_mem_right _ _ hx2)
    · simp only [Fin.mk_one, Fin.isValue, nagataMap_apply_one]
      exact Ideal.add_mem _ hx1 (Ideal.mul_mem_right _ _ hx2)
    · simp only [Fin.reduceFinMk, Fin.isValue, nagataMap_apply_two]
      exact hx2
  · rw [Ideal.span_le]
    have h0 : nagataMap φ 0 ∈ Ideal.span (Set.range (nagataMap φ)) :=
      Ideal.subset_span ⟨0, rfl⟩
    have h1 : nagataMap φ 1 ∈ Ideal.span (Set.range (nagataMap φ)) :=
      Ideal.subset_span ⟨1, rfl⟩
    have h2 : nagataMap φ 2 ∈ Ideal.span (Set.range (nagataMap φ)) :=
      Ideal.subset_span ⟨2, rfl⟩
    have hx2 : (X 2 : MvPolynomial (Fin 3) R) ∈ Ideal.span (Set.range (nagataMap φ)) := by
      simpa using h2
    have hx1 : (X 1 : MvPolynomial (Fin 3) R) ∈ Ideal.span (Set.range (nagataMap φ)) := by
      have heq : (X 1 : MvPolynomial (Fin 3) R) = nagataMap φ 1 - φ * nagataMap φ 2 := by
        simp only [nagataMap_apply_one, nagataMap_apply_two]
        ring
      rw [heq]
      exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ h2)
    have hx0 : (X 0 : MvPolynomial (Fin 3) R) ∈ Ideal.span (Set.range (nagataMap φ)) := by
      have heq : (X 0 : MvPolynomial (Fin 3) R) =
          nagataMap φ 0 + 2 * φ * nagataMap φ 1 - φ ^ 2 * nagataMap φ 2 := by
        simp only [nagataMap_apply_zero, nagataMap_apply_one, nagataMap_apply_two]
        ring
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.add_mem _ h0 (Ideal.mul_mem_left _ _ h1))
        (Ideal.mul_mem_left _ _ h2)
    rintro p (rfl | rfl | rfl)
    · exact hx0
    · exact hx1
    · exact hx2

private lemma ker_aeval_zero_eq_span_X {R : Type*} [CommRing R] :
    RingHom.ker ((MvPolynomial.aeval (0 : Fin 3 → R) :
        MvPolynomial (Fin 3) R →ₐ[R] R) : MvPolynomial (Fin 3) R →+* R) =
      Ideal.span ({X 0, X 1, X 2} : Set (MvPolynomial (Fin 3) R)) := by
  apply le_antisymm
  · intro p hp
    have hp0 : eval (0 : Fin 3 → R) p = 0 := by
      simpa [RingHom.mem_ker, coe_aeval_eq_eval] using hp
    have hmem : ∀ q : MvPolynomial (Fin 3) R, q - C (eval 0 q) ∈
        Ideal.span ({X 0, X 1, X 2} : Set (MvPolynomial (Fin 3) R)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add q₁ q₂ hq₁ hq₂ =>
        have hsum : q₁ + q₂ - C (eval 0 (q₁ + q₂)) =
            (q₁ - C (eval 0 q₁)) + (q₂ - C (eval 0 q₂)) := by
          simp only [map_add]
          ring
        rw [hsum]
        exact Ideal.add_mem _ hq₁ hq₂
      | mul_X q i _ =>
        have hx : (X i : MvPolynomial (Fin 3) R) ∈
            Ideal.span ({X 0, X 1, X 2} : Set (MvPolynomial (Fin 3) R)) := by
          apply Ideal.subset_span
          fin_cases i <;> simp
        have heq : q * X i - C (eval 0 (q * X i)) = q * X i := by simp
        rw [heq]
        exact Ideal.mul_mem_left _ _ hx
    have hp_mem := hmem p
    rw [hp0, map_zero, sub_zero] at hp_mem
    exact hp_mem
  · rw [Ideal.span_le]
    rintro p (rfl | rfl | rfl) <;> simp [RingHom.mem_ker]

/-- Every Nagata map `nagataMap φ` over a field `F` has map Milnor number equal to `1`. -/
theorem mapMilnorNumber_nagataMap {F : Type*} [Field F] (φ : MvPolynomial (Fin 3) F) :
    mapMilnorNumber (nagataMap φ) = 1 := by
  have he : Nonempty ((MvPolynomial (Fin 3) F ⧸ Ideal.span (Set.range (nagataMap φ))) ≃ₐ[F] F) :=
    ⟨(Ideal.quotientEquivAlgOfEq F (ideal_span_nagataMap_eq φ)).trans
      ((Ideal.quotientEquivAlgOfEq F (ker_aeval_zero_eq_span_X (R := F)).symm).trans
        (Ideal.quotientKerAlgEquivOfRightInverse
          (f := (MvPolynomial.aeval (0 : Fin 3 → F) : MvPolynomial (Fin 3) F →ₐ[F] F))
          (g := MvPolynomial.C) fun r ↦ by simp))⟩
  obtain ⟨e⟩ := he
  rw [mapMilnorNumber_def, e.toLinearEquiv.finrank_eq, CommSemiring.finrank_self F]

end MapMilnorNumber

section NonAutomorphismExamples

private lemma injective_eval_of_hasPolyInverse {R σ : Type*} [CommRing R]
    {P : σ → MvPolynomial σ R} (hP : MvPolynomial.HasPolyInverse P) :
    Function.Injective (fun x : σ → R ↦ fun i ↦ MvPolynomial.eval x (P i)) := by
  rw [MvPolynomial.hasPolyInverse_def] at hP
  obtain ⟨Q, hQ⟩ := hP
  rw [MvPolynomial.isPolyInverse_def] at hQ
  obtain ⟨hQP, _⟩ := hQ
  intro x y hxy
  have hxy' : (fun j ↦ MvPolynomial.eval x (P j)) = (fun j ↦ MvPolynomial.eval y (P j)) := hxy
  ext i
  have hx : x i = MvPolynomial.eval (fun j ↦ MvPolynomial.eval x (P j)) (Q i) := by
    rw [← MvPolynomial.eval_compPoly, hQP, MvPolynomial.eval_X]
  have hy : y i = MvPolynomial.eval (fun j ↦ MvPolynomial.eval y (P j)) (Q i) := by
    rw [← MvPolynomial.eval_compPoly, hQP, MvPolynomial.eval_X]
  rw [hx, hy, hxy']

/-- For `φ = X 0`, `nagataMap (X 0)` evaluates both `![0, 0, 1]` and `![-1, 1, 1]` to
`![0, 0, 1]`. -/
theorem eval_nagataMap_X_zero_collision {R : Type*} [CommRing R] :
    (fun i ↦ MvPolynomial.eval ![0, 0, 1] (nagataMap (X 0 : MvPolynomial (Fin 3) R) i)) =
      ![0, 0, 1] ∧
    (fun i ↦ MvPolynomial.eval ![-1, 1, 1] (nagataMap (X 0 : MvPolynomial (Fin 3) R) i)) =
      ![0, 0, 1] := by
  constructor
  · refine _root_.funext fun i ↦ ?_
    fin_cases i <;> simp
  · refine _root_.funext fun i ↦ ?_
    fin_cases i <;> simp
    ring

/-- For `φ = X 0` over a field `F`, the polynomial evaluation map induced by `nagataMap (X 0)` is
not injective. -/
theorem not_injective_eval_nagataMap_X_zero {F : Type*} [Field F] :
    ¬ Function.Injective
      (fun x : Fin 3 → F ↦ fun i ↦ MvPolynomial.eval x (nagataMap (X 0) i)) := by
  intro hinj
  have heq :
      (fun i ↦ MvPolynomial.eval ![0, 0, 1] (nagataMap (X 0 : MvPolynomial (Fin 3) F) i)) =
      (fun i ↦ MvPolynomial.eval ![-1, 1, 1] (nagataMap (X 0 : MvPolynomial (Fin 3) F) i)) := by
    rw [eval_nagataMap_X_zero_collision.1, eval_nagataMap_X_zero_collision.2]
  have hpt : (![0, 0, 1] : Fin 3 → F) = ![-1, 1, 1] := hinj heq
  exact zero_ne_one (congrFun hpt 1)

/-- For `φ = X 0` over a field `F`, `nagataMap (X 0)` admits no polynomial inverse. -/
theorem not_hasPolyInverse_nagataMap_X_zero {F : Type*} [Field F] :
    ¬ MvPolynomial.HasPolyInverse (nagataMap (X 0 : MvPolynomial (Fin 3) F)) :=
  fun h ↦ not_injective_eval_nagataMap_X_zero (injective_eval_of_hasPolyInverse h)

/-- For `φ = X 1`, `nagataMap (X 1)` evaluates both `![0, 0, -1]` and `![1, 1, -1]` to
`![0, 0, -1]`. -/
theorem eval_nagataMap_X_one_collision {R : Type*} [CommRing R] :
    (fun i ↦ MvPolynomial.eval ![0, 0, -1] (nagataMap (X 1 : MvPolynomial (Fin 3) R) i)) =
      ![0, 0, -1] ∧
    (fun i ↦ MvPolynomial.eval ![1, 1, -1] (nagataMap (X 1 : MvPolynomial (Fin 3) R) i)) =
      ![0, 0, -1] := by
  constructor
  · refine _root_.funext fun i ↦ ?_
    fin_cases i <;> simp
  · refine _root_.funext fun i ↦ ?_
    fin_cases i <;> simp
    ring

/-- For `φ = X 1` over a field `F`, the polynomial evaluation map induced by `nagataMap (X 1)` is
not injective. -/
theorem not_injective_eval_nagataMap_X_one {F : Type*} [Field F] :
    ¬ Function.Injective
      (fun x : Fin 3 → F ↦ fun i ↦ MvPolynomial.eval x (nagataMap (X 1) i)) := by
  intro hinj
  have heq :
      (fun i ↦ MvPolynomial.eval ![0, 0, -1] (nagataMap (X 1 : MvPolynomial (Fin 3) F) i)) =
      (fun i ↦ MvPolynomial.eval ![1, 1, -1] (nagataMap (X 1 : MvPolynomial (Fin 3) F) i)) := by
    rw [eval_nagataMap_X_one_collision.1, eval_nagataMap_X_one_collision.2]
  have hpt : (![0, 0, -1] : Fin 3 → F) = ![1, 1, -1] := hinj heq
  exact zero_ne_one (congrFun hpt 0)

/-- For `φ = X 1` over a field `F`, `nagataMap (X 1)` admits no polynomial inverse. -/
theorem not_hasPolyInverse_nagataMap_X_one {F : Type*} [Field F] :
    ¬ MvPolynomial.HasPolyInverse (nagataMap (X 1 : MvPolynomial (Fin 3) F)) :=
  fun h ↦ not_injective_eval_nagataMap_X_one (injective_eval_of_hasPolyInverse h)

end NonAutomorphismExamples

section JacobianDeterminant

/-- The formal Jacobian determinant of `nagataMap φ` is
`1 - 2 * X 1 * pderiv 0 φ + X 2 * pderiv 1 φ`. -/
theorem det_jacobianMatrix_nagataMap {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    (MvPolynomial.jacobianMatrix (nagataMap φ)).det =
      1 - 2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ := by
  rw [Matrix.det_fin_three]
  simp only [MvPolynomial.jacobianMatrix_apply, nagataMap_apply_zero, nagataMap_apply_one,
    nagataMap_apply_two, map_sub, map_add, Derivation.leibniz, pderiv_X, Pi.single_apply,
    smul_eq_mul, sq]
  have h20 : MvPolynomial.pderiv (0 : Fin 3) (2 : MvPolynomial (Fin 3) R) = 0 := by
    rw [show (2 : MvPolynomial (Fin 3) R) = C 2 from rfl, pderiv_C]
  have h21 : MvPolynomial.pderiv (1 : Fin 3) (2 : MvPolynomial (Fin 3) R) = 0 := by
    rw [show (2 : MvPolynomial (Fin 3) R) = C 2 from rfl, pderiv_C]
  simp only [h20, h21]
  simp
  ring

/-- Over an integral domain `R`, the formal Jacobian determinant of `nagataMap φ` is a nonzero
constant polynomial `C c` if and only if `-2 * X 1 * pderiv 0 φ + X 2 * pderiv 1 φ = 0`. -/
theorem exists_ne_zero_det_jacobianMatrix_nagataMap_iff {R : Type*} [CommRing R] [IsDomain R]
    (φ : MvPolynomial (Fin 3) R) :
    (∃ c : R, c ≠ 0 ∧ (MvPolynomial.jacobianMatrix (nagataMap φ)).det = MvPolynomial.C c) ↔
      -2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ = 0 := by
  constructor
  · rintro ⟨c, _, hc⟩
    rw [det_jacobianMatrix_nagataMap] at hc
    have hc1 : (1 : R) = c := by
      have hev := congrArg (MvPolynomial.eval (0 : Fin 3 → R)) hc
      simpa using hev
    rw [← hc1, map_one] at hc
    calc
      -2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ
          = (1 - 2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ) - 1 := by ring
      _ = 1 - 1 := by rw [hc]
      _ = 0 := sub_self 1
  · intro hpde
    refine ⟨1, one_ne_zero, ?_⟩
    rw [det_jacobianMatrix_nagataMap, map_one]
    calc
      1 - 2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ
          = 1 + (-2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ) := by ring
      _ = 1 + 0 := by rw [hpde]
      _ = 1 := add_zero 1

/-- Over an integral domain `R`, the formal Jacobian determinant of `nagataMap φ` is a unit in
`MvPolynomial (Fin 3) R` if and only if `-2 * X 1 * pderiv 0 φ + X 2 * pderiv 1 φ = 0`. -/
theorem isUnit_det_jacobianMatrix_nagataMap_iff {R : Type*} [CommRing R] [IsDomain R]
    (φ : MvPolynomial (Fin 3) R) :
    IsUnit (MvPolynomial.jacobianMatrix (nagataMap φ)).det ↔
      -2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ = 0 := by
  constructor
  · intro hu
    obtain ⟨hC, hev⟩ := MvPolynomial.eq_C_of_isUnit hu
    exact (exists_ne_zero_det_jacobianMatrix_nagataMap_iff φ).mp ⟨_, hev.ne_zero, hC⟩
  · intro hpde
    have h1 : (MvPolynomial.jacobianMatrix (nagataMap φ)).det = 1 := by
      rw [det_jacobianMatrix_nagataMap]
      calc
        1 - 2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ
            = 1 + (-2 * X 1 * MvPolynomial.pderiv 0 φ + X 2 * MvPolynomial.pderiv 1 φ) := by ring
        _ = 1 + 0 := by rw [hpde]
        _ = 1 := add_zero 1
    rw [h1]
    exact isUnit_one

end JacobianDeterminant

section NagataAutomorphism

/-- The candidate inverse polynomial map of `nagataMap φ`, given in coordinates by
`(X 0 + 2 * X 1 * φ - X 2 * φ ^ 2, X 1 - X 2 * φ, X 2)`. -/
@[expose]
noncomputable def nagataInvMap {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    Fin 3 → MvPolynomial (Fin 3) R :=
  ![X 0 + 2 * X 1 * φ - X 2 * φ ^ 2, X 1 - X 2 * φ, X 2]

/-- Definitional expansion of `nagataInvMap`. -/
theorem nagataInvMap_def {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataInvMap φ = ![X 0 + 2 * X 1 * φ - X 2 * φ ^ 2, X 1 - X 2 * φ, X 2] := rfl

/-- The `0`-th coordinate of `nagataInvMap φ` is `X 0 + 2 * X 1 * φ - X 2 * φ ^ 2`. -/
@[simp, grind =]
theorem nagataInvMap_apply_zero {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataInvMap φ 0 = X 0 + 2 * X 1 * φ - X 2 * φ ^ 2 := rfl

/-- The `1`-st coordinate of `nagataInvMap φ` is `X 1 - X 2 * φ`. -/
@[simp, grind =]
theorem nagataInvMap_apply_one {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataInvMap φ 1 = X 1 - X 2 * φ := rfl

/-- The `2`-nd coordinate of `nagataInvMap φ` is `X 2`. -/
@[simp, grind =]
theorem nagataInvMap_apply_two {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataInvMap φ 2 = X 2 := rfl

/-- `nagataInvMap φ` coincides with `nagataMap (-φ)`. -/
theorem nagataInvMap_eq_nagataMap_neg {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 3) R) :
    nagataInvMap φ = nagataMap (-φ) := by
  refine _root_.funext fun i ↦ ?_
  fin_cases i <;> simp
  ring

private lemma aeval_nagataMap_aeval_invariant {R : Type*} [CommRing R]
    (ψ : MvPolynomial (Fin 3) R) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval (nagataMap ψ)
        (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p) =
      MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p := by
  have hcomp : (MvPolynomial.aeval (nagataMap ψ)).comp
      (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)) =
      MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i
    · simp
      ring
    · simp
  exact AlgHom.congr_fun hcomp p

private lemma compPoly_nagataInvMap_nagataMap_of_fixed {R : Type*} [CommRing R]
    {ψ : MvPolynomial (Fin 3) R} (hψ : MvPolynomial.aeval (nagataMap ψ) ψ = ψ) :
    MvPolynomial.compPoly (nagataInvMap ψ) (nagataMap ψ) = X := by
  refine _root_.funext fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, MvPolynomial.compPoly_apply, nagataInvMap_apply_zero,
      map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X, nagataMap_apply_zero,
      nagataMap_apply_one, nagataMap_apply_two, hψ]
    ring
  · simp only [Fin.mk_one, Fin.isValue, MvPolynomial.compPoly_apply, nagataInvMap_apply_one,
      map_sub, map_mul, aeval_X, nagataMap_apply_one, nagataMap_apply_two, hψ]
    ring
  · simp

/-- When `φ = MvPolynomial.aeval ![X 0 * X 2 + X 1 ^ 2, X 2] p` for `p : MvPolynomial (Fin 2) R`,
`nagataMap φ` and `nagataInvMap φ` are mutual two-sided polynomial inverses. -/
theorem isPolyInverse_nagataMap_of_eq_aeval {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.IsPolyInverse
      (nagataMap
        (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p))
      (nagataInvMap
        (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p)) := by
  set φ := MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p
  have hfwd : MvPolynomial.aeval (nagataMap φ) φ = φ :=
    aeval_nagataMap_aeval_invariant φ p
  have hbwd : MvPolynomial.aeval (nagataMap (-φ)) (-φ) = -φ := by
    rw [map_neg, aeval_nagataMap_aeval_invariant (-φ) p]
  rw [MvPolynomial.isPolyInverse_def]
  refine ⟨compPoly_nagataInvMap_nagataMap_of_fixed hfwd, ?_⟩
  have hrev := compPoly_nagataInvMap_nagataMap_of_fixed hbwd
  rw [nagataInvMap_eq_nagataMap_neg, neg_neg] at hrev
  rw [nagataInvMap_eq_nagataMap_neg]
  exact hrev

/-- The `R`-algebra automorphism of `MvPolynomial (Fin 3) R` induced by `nagataMap φ` when
`φ = MvPolynomial.aeval ![X 0 * X 2 + X 1 ^ 2, X 2] p`. -/
@[expose]
noncomputable def nagataAlgEquiv {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R :=
  (isPolyInverse_nagataMap_of_eq_aeval p).algEquiv

/-- Definitional expansion of `nagataAlgEquiv`. -/
theorem nagataAlgEquiv_def {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    nagataAlgEquiv p = (isPolyInverse_nagataMap_of_eq_aeval p).algEquiv := rfl

/-- Forward evaluation of `nagataAlgEquiv p` on a polynomial `f`. -/
@[simp]
theorem nagataAlgEquiv_apply {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (f : MvPolynomial (Fin 3) R) :
    nagataAlgEquiv p f =
      MvPolynomial.aeval
        (nagataMap (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p)) f :=
  rfl

/-- Inverse evaluation of `(nagataAlgEquiv p).symm` on a polynomial `f`. -/
@[simp]
theorem nagataAlgEquiv_symm_apply {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (f : MvPolynomial (Fin 3) R) :
    (nagataAlgEquiv p).symm f =
      MvPolynomial.aeval
        (nagataInvMap (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p)) f :=
  rfl

/-- Action of `nagataAlgEquiv p` on coordinate variables `X i`. -/
theorem nagataAlgEquiv_X {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) (i : Fin 3) :
    nagataAlgEquiv p (X i) =
      nagataMap (MvPolynomial.aeval
        (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p) i := by
  simp

/-- Action of `(nagataAlgEquiv p).symm` on coordinate variables `X i`. -/
theorem nagataAlgEquiv_symm_X {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (i : Fin 3) :
    (nagataAlgEquiv p).symm (X i) =
      nagataInvMap (MvPolynomial.aeval
        (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R) p) i := by
  simp

/-- `classicalNagataPhi` has the form `MvPolynomial.aeval ![X 0 * X 2 + X 1 ^ 2, X 2] (X 0)`. -/
theorem classicalNagataPhi_eq_aeval {R : Type*} [CommRing R] :
    (classicalNagataPhi : MvPolynomial (Fin 3) R) =
      MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
        (X (0 : Fin 2) : MvPolynomial (Fin 2) R) := by
  simp [classicalNagataPhi_def]

/-- `bassNagataPhi r` has the form
`MvPolynomial.aeval ![X 0 * X 2 + X 1 ^ 2, X 2] (C r * X 0)`. -/
theorem bassNagataPhi_eq_aeval {R : Type*} [CommRing R] (r : R) :
    bassNagataPhi r =
      MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) R)
        (C r * X 0) := by
  simp [bassNagataPhi_def]

/-- The classical Nagata map and `nagataInvMap classicalNagataPhi` are mutual polynomial
inverses. -/
theorem isPolyInverse_classicalNagataMap {R : Type*} [CommRing R] :
    MvPolynomial.IsPolyInverse (classicalNagataMap : Fin 3 → MvPolynomial (Fin 3) R)
      (nagataInvMap classicalNagataPhi) := by
  rw [classicalNagataMap_def, classicalNagataPhi_eq_aeval]
  exact isPolyInverse_nagataMap_of_eq_aeval (X 0)

/-- The classical Nagata map has a polynomial inverse. -/
theorem hasPolyInverse_classicalNagataMap {R : Type*} [CommRing R] :
    MvPolynomial.HasPolyInverse (classicalNagataMap : Fin 3 → MvPolynomial (Fin 3) R) :=
  (MvPolynomial.hasPolyInverse_def _).mpr ⟨_, isPolyInverse_classicalNagataMap⟩

/-- The formal Jacobian determinant of the classical Nagata map equals `1`. -/
theorem det_jacobianMatrix_classicalNagataMap {R : Type*} [CommRing R] :
    (MvPolynomial.jacobianMatrix (classicalNagataMap : Fin 3 → MvPolynomial (Fin 3) R)).det =
      1 := by
  rw [classicalNagataMap_def, det_jacobianMatrix_nagataMap, classicalNagataPhi_def]
  simp only [map_add, Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, sq]
  simp
  ring

/-- For every `r : R`, `nagataMap (bassNagataPhi r)` and `nagataInvMap (bassNagataPhi r)` are
mutual polynomial inverses. -/
theorem isPolyInverse_bassNagataMap {R : Type*} [CommRing R] (r : R) :
    MvPolynomial.IsPolyInverse (nagataMap (bassNagataPhi r))
      (nagataInvMap (bassNagataPhi r)) := by
  rw [bassNagataPhi_eq_aeval r]
  exact isPolyInverse_nagataMap_of_eq_aeval (C r * X 0)

/-- For every `r : R`, `nagataMap (bassNagataPhi r)` has a polynomial inverse. -/
theorem hasPolyInverse_bassNagataMap {R : Type*} [CommRing R] (r : R) :
    MvPolynomial.HasPolyInverse (nagataMap (bassNagataPhi r)) :=
  (MvPolynomial.hasPolyInverse_def _).mpr ⟨_, isPolyInverse_bassNagataMap r⟩

/-- For every `r : R`, the formal Jacobian determinant of `nagataMap (bassNagataPhi r)` equals
`1`. -/
theorem det_jacobianMatrix_bassNagataMap {R : Type*} [CommRing R] (r : R) :
    (MvPolynomial.jacobianMatrix (nagataMap (bassNagataPhi r))).det = 1 := by
  rw [det_jacobianMatrix_nagataMap, bassNagataPhi_def]
  simp only [map_add, Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, sq]
  simp
  ring

end NagataAutomorphism

end Papers.arxiv_2401_12523
