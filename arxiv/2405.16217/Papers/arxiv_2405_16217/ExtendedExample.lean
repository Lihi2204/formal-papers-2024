module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Lundgaard and Andreas Bøgh Poulsen,
   "Gröbner bases and final polynomials", arXiv:2405.16217 (v1),
   https://arxiv.org/abs/2405.16217v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Groebner.BlockElimination
public import Papers.arxiv_2405_16217.BerndCounterexample
public import Papers.arxiv_2405_16217.FinalPolynomials
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
public import Mathlib.Analysis.Complex.Polynomial.Basic

import PaperLib.RingTheory.Groebner.MinimalBasis

/-!
# Reduced Gröbner Basis of the Deformed Graph Ideal for the Lundgaard–Poulsen System

For $f_1 = x_2 + x_3$, $f_2 = x_2 x_3$, $f_3 = x_1 x_3 + 1$ in three variables (`Fin 3`), adjoining
the deformation variable $z$ (`Option.none` in `Option (Fin 3 ⊕ Fin 3)`) under the lexicographic
order $z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$
(`((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex`) yields a
five-element reduced Gröbner basis `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedBasis` of
$\widehat{I} = \langle y_1 - z f_1, y_2 - z f_2, y_3 - z f_3 \rangle$ containing the extended final
polynomial `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly`
($z + x_1^2 y_2 - x_1 x_2 y_3 + x_1 y_1 - y_3$), following Peter Lundgaard and Andreas Bøgh
Poulsen, *Gröbner bases and final polynomials* (`arXiv:2405.16217v1`).

## Main declarations

- `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly`,
  `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_lundgaardPoulsenExtendedPoly`,
  `Papers.arxiv_2405_16217.isFinalPolynomial_aeval_one_lundgaardPoulsenExtendedPoly`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedBasis`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly_mem_range_lundgaardPoulsenExtendedBasis`,
  `Papers.arxiv_2405_16217.span_range_lundgaardPoulsenExtendedBasis`.
- `Papers.arxiv_2405_16217.single_some_optionLex_lt_single_none`,
  `Papers.arxiv_2405_16217.single_some_inr_lt_single_some_inl_optionLex`,
  `Papers.arxiv_2405_16217.single_some_inl_lt_single_some_inl_optionLex`,
  `Papers.arxiv_2405_16217.single_some_inr_lt_single_some_inr_optionLex`,
  `Papers.arxiv_2405_16217.degree_X_chain_optionLex_sumLex_lex`,
  `Papers.arxiv_2405_16217.monic_lundgaardPoulsenExtendedPoly`,
  `Papers.arxiv_2405_16217.monic_lundgaardPoulsenExtendedBasis`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedBasis_ne_zero`,
  `Papers.arxiv_2405_16217.degree_lundgaardPoulsenExtendedPoly`,
  `Papers.arxiv_2405_16217.degree_lundgaardPoulsenExtendedBasis_one` .. `_four`,
  `Papers.arxiv_2405_16217.support_lundgaardPoulsenExtendedPoly`,
  `Papers.arxiv_2405_16217.support_lundgaardPoulsenExtendedBasis_one` .. `_four`.
- `Papers.arxiv_2405_16217.isGroebnerBasis_range_lundgaardPoulsenExtendedBasis`,
  `Papers.arxiv_2405_16217.isReducedGroebnerBasis_range_lundgaardPoulsenExtendedBasis`,
  `Papers.arxiv_2405_16217.eq_range_lundgaardPoulsenExtendedBasis_of_isReducedGroebnerBasis`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis`,
  `Papers.arxiv_2405_16217.isReducedGroebnerBasis_range_lundgaardPoulsenExtendedBasis_complex`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_complex`,
  `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_lundgaardPoulsenSystem`,
  `Papers.arxiv_2405_16217.isReducedGroebnerBasis_lundgaardPoulsenExtendedBasis_system`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_system`,
  `lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_system_complex`.

## Source correspondence

- Section 3, Example 3.4 (`kort.tex`,
  lines 251–253, `arXiv:2405.16217v1`): `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly`,
  `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_lundgaardPoulsenExtendedPoly`,
  `Papers.arxiv_2405_16217.isExtendedFinalPolynomial_lundgaardPoulsenSystem`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedBasis`,
  `Papers.arxiv_2405_16217.span_range_lundgaardPoulsenExtendedBasis`,
  `Papers.arxiv_2405_16217.degree_X_chain_optionLex_sumLex_lex`,
  `Papers.arxiv_2405_16217.isGroebnerBasis_range_lundgaardPoulsenExtendedBasis`,
  `Papers.arxiv_2405_16217.isReducedGroebnerBasis_range_lundgaardPoulsenExtendedBasis`,
  `Papers.arxiv_2405_16217.isReducedGroebnerBasis_lundgaardPoulsenExtendedBasis_system`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_system`,
  `Papers.arxiv_2405_16217.isReducedGroebnerBasis_range_lundgaardPoulsenExtendedBasis_complex`,
  `Papers.arxiv_2405_16217.lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_complex`,
  `lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_system_complex`.
-/

@[expose] public section

open scoped MonomialOrder

namespace Papers.arxiv_2405_16217

open MvPolynomial

private noncomputable def lpSys (R : Type*) [CommSemiring R] : Fin 3 → MvPolynomial (Fin 3) R
  | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1

private abbrev ExtVar : Type := Option (Fin 3 ⊕ Fin 3)

private noncomputable abbrev extOrder : MonomialOrder ExtVar :=
  ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex
    (MonomialOrder.lex : MonomialOrder (Fin 3))).optionLex

private abbrev vz : ExtVar := none
private abbrev vx1 : ExtVar := some (Sum.inl 0)
private abbrev vx2 : ExtVar := some (Sum.inl 1)
private abbrev vx3 : ExtVar := some (Sum.inl 2)
private abbrev vy1 : ExtVar := some (Sum.inr 0)
private abbrev vy2 : ExtVar := some (Sum.inr 1)
private abbrev vy3 : ExtVar := some (Sum.inr 2)

@[elab_as_elim]
private lemma fin2_cases {P : Fin 2 → Prop} (i : Fin 2) (h0 : P 0) (h1 : P 1) : P i :=
  match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, h⟩ => absurd h (by omega)

@[elab_as_elim]
private lemma fin3_cases {P : Fin 3 → Prop} (i : Fin 3) (h0 : P 0) (h1 : P 1) (h2 : P 2) : P i :=
  match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨_ + 3, h⟩ => absurd h (by omega)

@[elab_as_elim]
private lemma fin5_cases {P : Fin 5 → Prop} (i : Fin 5)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : P i :=
  match i with
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4
  | ⟨_ + 5, h⟩ => absurd h (by omega)

private lemma forall_extVar {P : ExtVar → Prop} (hz : P vz) (hx1 : P vx1) (hx2 : P vx2)
    (hx3 : P vx3) (hy1 : P vy1) (hy2 : P vy2) (hy3 : P vy3) : ∀ u : ExtVar, P u := by
  rintro (_ | (i | j))
  · exact hz
  · exact fin3_cases i hx1 hx2 hx3
  · exact fin3_cases j hy1 hy2 hy3

/-! ### Extended Final Polynomial and Five-Element Deformed Graph Basis -/

section Definitions

/-- The extended final polynomial
$z + x_1^2 y_2 - x_1 x_2 y_3 + x_1 y_1 - y_3 \in R[z, x_1, x_2, x_3, y_1, y_2, y_3]$
for the system $(x_2 + x_3, x_2 x_3, x_1 x_3 + 1)$. -/
noncomputable def lundgaardPoulsenExtendedPoly (R : Type*) [CommRing R] :
    MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R :=
  X none + X (some (Sum.inl 0)) ^ 2 * X (some (Sum.inr 1)) -
    X (some (Sum.inl 0)) * X (some (Sum.inl 1)) * X (some (Sum.inr 2)) +
    X (some (Sum.inl 0)) * X (some (Sum.inr 0)) - X (some (Sum.inr 2))

/-- Definitional expansion of `lundgaardPoulsenExtendedPoly`. -/
theorem lundgaardPoulsenExtendedPoly_def (R : Type*) [CommRing R] :
    lundgaardPoulsenExtendedPoly R =
      X none + X (some (Sum.inl 0)) ^ 2 * X (some (Sum.inr 1)) -
        X (some (Sum.inl 0)) * X (some (Sum.inl 1)) * X (some (Sum.inr 2)) +
        X (some (Sum.inl 0)) * X (some (Sum.inr 0)) - X (some (Sum.inr 2)) := rfl

@[simp, grind =]
theorem extendedFinalEval_lundgaardPoulsenExtendedPoly (R : Type*) [CommRing R] :
    extendedFinalEval
        (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
          Fin 3 → MvPolynomial (Fin 3) R)
        (lundgaardPoulsenExtendedPoly R) = 0 := by
  simp only [lundgaardPoulsenExtendedPoly_def, map_sub, map_add, map_mul, map_pow, map_one,
    extendedFinalEval_X_none, extendedFinalEval_X_some_inl, extendedFinalEval_X_some_inr, rename_X]
  ring

@[simp, grind =]
theorem extendedFinalZeroEval_lundgaardPoulsenExtendedPoly (R : Type*) [CommRing R] :
    extendedFinalZeroEval (lundgaardPoulsenExtendedPoly R) = X none := by
  simp [lundgaardPoulsenExtendedPoly_def]

/-- Specializing $z \mapsto 1$ in `lundgaardPoulsenExtendedPoly R` yields
$1 + x_1^2 y_2 - x_1 x_2 y_3 + x_1 y_1 - y_3$. -/
@[grind =]
theorem aeval_optionElim'_one_X_lundgaardPoulsenExtendedPoly (R : Type*) [CommRing R] :
    aeval (Option.elim' (1 : MvPolynomial (Fin 3 ⊕ Fin 3) R) X)
        (lundgaardPoulsenExtendedPoly R) =
      1 + X (Sum.inl 0) ^ 2 * X (Sum.inr 1) -
        X (Sum.inl 0) * X (Sum.inl 1) * X (Sum.inr 2) +
        X (Sum.inl 0) * X (Sum.inr 0) - X (Sum.inr 2) := by
  simp [lundgaardPoulsenExtendedPoly_def]

/-- Over any nontrivial commutative ring `R`, `lundgaardPoulsenExtendedPoly R` is an extended final
polynomial for the system $(x_2 + x_3, x_2 x_3, x_1 x_3 + 1)$. -/
theorem isExtendedFinalPolynomial_lundgaardPoulsenExtendedPoly (R : Type*) [CommRing R]
    [Nontrivial R] :
    IsExtendedFinalPolynomial
      (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
        Fin 3 → MvPolynomial (Fin 3) R)
      (lundgaardPoulsenExtendedPoly R) :=
  isExtendedFinalPolynomial_iff.mpr ⟨by simp, 1, one_ne_zero, by simp⟩

/-- Specializing $z \mapsto 1$ in `lundgaardPoulsenExtendedPoly R` produces a final polynomial for
the system $(x_2 + x_3, x_2 x_3, x_1 x_3 + 1)$ over any nontrivial commutative ring `R`. -/
theorem isFinalPolynomial_aeval_one_lundgaardPoulsenExtendedPoly (R : Type*) [CommRing R]
    [Nontrivial R] :
    IsFinalPolynomial
      (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
        Fin 3 → MvPolynomial (Fin 3) R)
      (aeval (Option.elim' (1 : MvPolynomial (Fin 3 ⊕ Fin 3) R) X)
        (lundgaardPoulsenExtendedPoly R)) :=
  (isExtendedFinalPolynomial_lundgaardPoulsenExtendedPoly R).isFinalPolynomial_aeval_one

/-- The five-element reduced Gröbner basis of the deformed graph ideal
$\widehat{I} = \langle y_1 - z(x_2 + x_3), y_2 - z x_2 x_3, y_3 - z(x_1 x_3 + 1) \rangle$
for the lexicographic order $z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$. -/
noncomputable def lundgaardPoulsenExtendedBasis (R : Type*) [CommRing R] :
    Fin 5 → MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R
  | 0 => lundgaardPoulsenExtendedPoly R
  | 1 => X (some (Sum.inl 0)) * X (some (Sum.inl 1)) * X (some (Sum.inr 1)) -
      X (some (Sum.inl 1)) ^ 2 * X (some (Sum.inr 2)) +
      X (some (Sum.inl 1)) * X (some (Sum.inr 0)) - X (some (Sum.inr 1))
  | 2 => X (some (Sum.inl 0)) * X (some (Sum.inl 2)) * X (some (Sum.inr 0)) -
      X (some (Sum.inl 1)) * X (some (Sum.inr 2)) -
      X (some (Sum.inl 2)) * X (some (Sum.inr 2)) + X (some (Sum.inr 0))
  | 3 => X (some (Sum.inl 0)) * X (some (Sum.inl 2)) * X (some (Sum.inr 1)) -
      X (some (Sum.inl 1)) * X (some (Sum.inl 2)) * X (some (Sum.inr 2)) + X (some (Sum.inr 1))
  | 4 => X (some (Sum.inl 1)) * X (some (Sum.inl 2)) * X (some (Sum.inr 0)) -
      X (some (Sum.inl 1)) * X (some (Sum.inr 1)) - X (some (Sum.inl 2)) * X (some (Sum.inr 1))

/-- Definitional expansion of `lundgaardPoulsenExtendedBasis`. -/
theorem lundgaardPoulsenExtendedBasis_def (R : Type*) [CommRing R] (i : Fin 5) :
    lundgaardPoulsenExtendedBasis R i =
      match i with
      | 0 => lundgaardPoulsenExtendedPoly R
      | 1 => X (some (Sum.inl 0)) * X (some (Sum.inl 1)) * X (some (Sum.inr 1)) -
          X (some (Sum.inl 1)) ^ 2 * X (some (Sum.inr 2)) +
          X (some (Sum.inl 1)) * X (some (Sum.inr 0)) - X (some (Sum.inr 1))
      | 2 => X (some (Sum.inl 0)) * X (some (Sum.inl 2)) * X (some (Sum.inr 0)) -
          X (some (Sum.inl 1)) * X (some (Sum.inr 2)) -
          X (some (Sum.inl 2)) * X (some (Sum.inr 2)) + X (some (Sum.inr 0))
      | 3 => X (some (Sum.inl 0)) * X (some (Sum.inl 2)) * X (some (Sum.inr 1)) -
          X (some (Sum.inl 1)) * X (some (Sum.inl 2)) * X (some (Sum.inr 2)) + X (some (Sum.inr 1))
      | 4 => X (some (Sum.inl 1)) * X (some (Sum.inl 2)) * X (some (Sum.inr 0)) -
          X (some (Sum.inl 1)) * X (some (Sum.inr 1)) -
          X (some (Sum.inl 2)) * X (some (Sum.inr 1)) := rfl

@[simp, grind =]
theorem lundgaardPoulsenExtendedBasis_zero (R : Type*) [CommRing R] :
    lundgaardPoulsenExtendedBasis R 0 = lundgaardPoulsenExtendedPoly R := rfl

@[simp, grind =]
theorem lundgaardPoulsenExtendedBasis_one (R : Type*) [CommRing R] :
    lundgaardPoulsenExtendedBasis R 1 =
      X (some (Sum.inl 0)) * X (some (Sum.inl 1)) * X (some (Sum.inr 1)) -
        X (some (Sum.inl 1)) ^ 2 * X (some (Sum.inr 2)) +
        X (some (Sum.inl 1)) * X (some (Sum.inr 0)) - X (some (Sum.inr 1)) := rfl

@[simp, grind =]
theorem lundgaardPoulsenExtendedBasis_two (R : Type*) [CommRing R] :
    lundgaardPoulsenExtendedBasis R 2 =
      X (some (Sum.inl 0)) * X (some (Sum.inl 2)) * X (some (Sum.inr 0)) -
        X (some (Sum.inl 1)) * X (some (Sum.inr 2)) -
        X (some (Sum.inl 2)) * X (some (Sum.inr 2)) + X (some (Sum.inr 0)) := rfl

@[simp, grind =]
theorem lundgaardPoulsenExtendedBasis_three (R : Type*) [CommRing R] :
    lundgaardPoulsenExtendedBasis R 3 =
      X (some (Sum.inl 0)) * X (some (Sum.inl 2)) * X (some (Sum.inr 1)) -
        X (some (Sum.inl 1)) * X (some (Sum.inl 2)) * X (some (Sum.inr 2)) +
        X (some (Sum.inr 1)) := rfl

@[simp, grind =]
theorem lundgaardPoulsenExtendedBasis_four (R : Type*) [CommRing R] :
    lundgaardPoulsenExtendedBasis R 4 =
      X (some (Sum.inl 1)) * X (some (Sum.inl 2)) * X (some (Sum.inr 0)) -
        X (some (Sum.inl 1)) * X (some (Sum.inr 1)) -
        X (some (Sum.inl 2)) * X (some (Sum.inr 1)) := rfl

/-- `lundgaardPoulsenExtendedPoly R` is the index-`0` member of the range of
`lundgaardPoulsenExtendedBasis R`. -/
theorem lundgaardPoulsenExtendedPoly_mem_range_lundgaardPoulsenExtendedBasis (R : Type*)
    [CommRing R] :
    lundgaardPoulsenExtendedPoly R ∈ Set.range (lundgaardPoulsenExtendedBasis R) := ⟨0, rfl⟩

@[simp, grind =]
theorem extendedFinalEval_lundgaardPoulsenExtendedBasis (R : Type*) [CommRing R] (i : Fin 5) :
    extendedFinalEval
        (fun j : Fin 3 ↦ match j with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
          Fin 3 → MvPolynomial (Fin 3) R)
        (lundgaardPoulsenExtendedBasis R i) = 0 := by
  refine fin5_cases i (extendedFinalEval_lundgaardPoulsenExtendedPoly R) ?_ ?_ ?_ ?_
  · simp only [lundgaardPoulsenExtendedBasis_one, map_sub, map_add, map_mul, map_pow, map_one,
      extendedFinalEval_X_some_inl, extendedFinalEval_X_some_inr, rename_X]; ring
  · simp only [lundgaardPoulsenExtendedBasis_two, map_sub, map_add, map_mul, map_one,
      extendedFinalEval_X_some_inl, extendedFinalEval_X_some_inr, rename_X]; ring
  · simp only [lundgaardPoulsenExtendedBasis_three, map_sub, map_add, map_mul, map_one,
      extendedFinalEval_X_some_inl, extendedFinalEval_X_some_inr, rename_X]; ring
  · simp only [lundgaardPoulsenExtendedBasis_four, map_sub, map_add, map_mul,
      extendedFinalEval_X_some_inl, extendedFinalEval_X_some_inr, rename_X]; ring

/-- Over any commutative ring `R`, the five polynomials in `lundgaardPoulsenExtendedBasis R`
generate the deformed graph ideal `extendedFinalGraphIdeal` of $(x_2 + x_3, x_2 x_3, x_1 x_3 + 1)$.
-/
theorem span_range_lundgaardPoulsenExtendedBasis (R : Type*) [CommRing R] :
    Ideal.span (Set.range (lundgaardPoulsenExtendedBasis R)) =
      extendedFinalGraphIdeal
        (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
          Fin 3 → MvPolynomial (Fin 3) R) := by
  let h := lundgaardPoulsenExtendedBasis R
  let S := Ideal.span (Set.range h)
  have hh (k : Fin 5) : h k ∈ S := Ideal.subset_span (Set.mem_range_self k)
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩
    exact mem_extendedFinalGraphIdeal_iff.mpr (extendedFinalEval_lundgaardPoulsenExtendedBasis R k)
  · rw [extendedFinalGraphIdeal_def, Ideal.span_le]; rintro _ ⟨j, rfl⟩; refine fin3_cases j ?_ ?_ ?_
    · have h0 : X vy1 - X vz * rename (Option.some ∘ Sum.inl) (X 1 + X 2 : MvPolynomial (Fin 3) R) =
          (-X vx2 - X vx3) * h 0 + X vx1 * h 1 + h 2 + X vx1 * h 3 := by
        simp only [h, lundgaardPoulsenExtendedBasis_zero, lundgaardPoulsenExtendedPoly_def,
          lundgaardPoulsenExtendedBasis_one, lundgaardPoulsenExtendedBasis_two,
          lundgaardPoulsenExtendedBasis_three, map_add, rename_X, Function.comp_apply]; ring
      change X vy1 - X vz * rename (Option.some ∘ Sum.inl) (X 1 + X 2) ∈ S; rw [h0]
      exact S.add_mem (S.add_mem (S.add_mem (S.mul_mem_left _ (hh 0)) (S.mul_mem_left _ (hh 1)))
        (hh 2)) (S.mul_mem_left _ (hh 3))
    · have h1 : X vy2 - X vz * rename (Option.some ∘ Sum.inl) (X 1 * X 2 : MvPolynomial (Fin 3) R) =
          (-X vx2 * X vx3) * h 0 + (X vx1 * X vx3) * h 1 + h 3 := by
        simp only [h, lundgaardPoulsenExtendedBasis_zero, lundgaardPoulsenExtendedPoly_def,
          lundgaardPoulsenExtendedBasis_one, lundgaardPoulsenExtendedBasis_three, map_mul,
          rename_X, Function.comp_apply]; ring
      change X vy2 - X vz * rename (Option.some ∘ Sum.inl) (X 1 * X 2) ∈ S; rw [h1]
      exact S.add_mem (S.add_mem (S.mul_mem_left _ (hh 0)) (S.mul_mem_left _ (hh 1))) (hh 3)
    · have h2 :
          X vy3 - X vz * rename (Option.some ∘ Sum.inl) (X 0 * X 2 + 1 : MvPolynomial (Fin 3) R) =
            (-X vx1 * X vx3 - 1) * h 0 + X vx1 * h 2 + X vx1 ^ 2 * h 3 := by
        simp only [h, lundgaardPoulsenExtendedBasis_zero, lundgaardPoulsenExtendedPoly_def,
          lundgaardPoulsenExtendedBasis_two, lundgaardPoulsenExtendedBasis_three, map_add, map_mul,
          map_one, rename_X, Function.comp_apply]; ring
      change X vy3 - X vz * rename (Option.some ∘ Sum.inl) (X 0 * X 2 + 1) ∈ S; rw [h2]
      exact S.add_mem (S.add_mem (S.mul_mem_left _ (hh 0)) (S.mul_mem_left _ (hh 2)))
        (S.mul_mem_left _ (hh 3))

end Definitions

/-! ### Lexicographic Ordering $z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$ and Leading Monomials -/

section MonomialOrderLemmas

private lemma extOrder_lt_inl {a b : ExtVar →₀ ℕ} (hz : a none = b none) (i : Fin 3)
    (heq : ∀ l : Fin 3, l < i → a (some (Sum.inl l)) = b (some (Sum.inl l)))
    (hlt : a (some (Sum.inl i)) < b (some (Sum.inl i))) : a ≺[extOrder] b := by
  refine MonomialOrder.optionLex_lt_iff.mpr
    (Or.inr ⟨hz, MonomialOrder.sumLex_lt_iff.mpr (Or.inl ?_)⟩)
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  exact ⟨i, fun l hl ↦ by simpa using heq l hl, by simpa using hlt⟩

private lemma extOrder_lt_inr {a b : ExtVar →₀ ℕ} (hz : a none = b none)
    (hx : ∀ l : Fin 3, a (some (Sum.inl l)) = b (some (Sum.inl l))) (j : Fin 3)
    (heq : ∀ l : Fin 3, l < j → a (some (Sum.inr l)) = b (some (Sum.inr l)))
    (hlt : a (some (Sum.inr j)) < b (some (Sum.inr j))) : a ≺[extOrder] b := by
  refine MonomialOrder.optionLex_lt_iff.mpr
    (Or.inr ⟨hz, MonomialOrder.sumLex_lt_iff.mpr (Or.inr ⟨?_, ?_⟩)⟩)
  · ext l; simpa using hx l
  · rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    exact ⟨j, fun l hl ↦ by simpa using heq l hl, by simpa using hlt⟩

private lemma lt_vz {a b : ExtVar →₀ ℕ} (h0 : a vz < b vz) : a ≺[extOrder] b :=
  MonomialOrder.optionLex_lt_iff.mpr (Or.inl h0)

private lemma lt_vx1 {a b : ExtVar →₀ ℕ} (hz : a vz = b vz) (h1 : a vx1 < b vx1) :
    a ≺[extOrder] b :=
  extOrder_lt_inl hz 0 (fun _ hl ↦ absurd hl (Nat.not_lt_zero _)) h1

private lemma lt_vx2 {a b : ExtVar →₀ ℕ} (hz : a vz = b vz) (h1 : a vx1 = b vx1)
    (h2 : a vx2 < b vx2) : a ≺[extOrder] b :=
  extOrder_lt_inl hz 1
    (fun l ↦ fin3_cases l (fun _ ↦ h1) (fun hl ↦ absurd hl (lt_irrefl 1)) (fun hl ↦ by omega)) h2

private lemma lt_vx3 {a b : ExtVar →₀ ℕ} (hz : a vz = b vz) (h1 : a vx1 = b vx1)
    (h2 : a vx2 = b vx2) (h3 : a vx3 < b vx3) : a ≺[extOrder] b :=
  extOrder_lt_inl hz 2
    (fun l ↦ fin3_cases l (fun _ ↦ h1) (fun _ ↦ h2) (fun hl ↦ absurd hl (lt_irrefl 2))) h3

/-- Under any `m.optionLex` elimination order on `Option σ`, the `none` variable strictly dominates
every `some u` variable. -/
theorem single_some_optionLex_lt_single_none {σ : Type*} (m : MonomialOrder σ) (u : σ) :
    Finsupp.single (some u) 1 ≺[m.optionLex] Finsupp.single none 1 := by
  rw [← Finsupp.mapDomain_single (f := Option.some)]
  exact MonomialOrder.mapDomain_some_optionLex_lt_of_none_ne_zero _ (by simp)

/-- Under `((MonomialOrder.lex).sumLex MonomialOrder.lex).optionLex` on `Option (Fin 3 ⊕ Fin 3)`,
every `x_i` (`some (Sum.inl i)`) strictly dominates every `y_j` (`some (Sum.inr j)`). -/
theorem single_some_inr_lt_single_some_inl_optionLex (i j : Fin 3) :
    Finsupp.single (some (Sum.inr j)) 1
      ≺[((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex
          (MonomialOrder.lex : MonomialOrder (Fin 3))).optionLex]
    Finsupp.single (some (Sum.inl i)) 1 := by
  refine extOrder_lt_inl (by simp) i (fun l hl ↦ ?_) (by simp)
  rw [Finsupp.single_eq_of_ne (by simp), Finsupp.single_eq_of_ne (by simp [hl.ne])]

/-- Under `((MonomialOrder.lex).sumLex MonomialOrder.lex).optionLex` on `Option (Fin 3 ⊕ Fin 3)`,
`i < j` implies `x_j ≺ x_i` (`some (Sum.inl j)` strictly below `some (Sum.inl i)`). -/
theorem single_some_inl_lt_single_some_inl_optionLex {i j : Fin 3} (h : i < j) :
    Finsupp.single (some (Sum.inl j)) 1
      ≺[((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex
          (MonomialOrder.lex : MonomialOrder (Fin 3))).optionLex]
    Finsupp.single (some (Sum.inl i)) 1 := by
  refine extOrder_lt_inl (by simp) i (fun l hl ↦ ?_) (by simp [h.ne])
  rw [Finsupp.single_eq_of_ne (by simp [(hl.trans h).ne]),
    Finsupp.single_eq_of_ne (by simp [hl.ne])]

/-- Under `((MonomialOrder.lex).sumLex MonomialOrder.lex).optionLex` on `Option (Fin 3 ⊕ Fin 3)`,
`i < j` implies `y_j ≺ y_i` (`some (Sum.inr j)` strictly below `some (Sum.inr i)`). -/
theorem single_some_inr_lt_single_some_inr_optionLex {i j : Fin 3} (h : i < j) :
    Finsupp.single (some (Sum.inr j)) 1
      ≺[((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex
          (MonomialOrder.lex : MonomialOrder (Fin 3))).optionLex]
    Finsupp.single (some (Sum.inr i)) 1 := by
  refine extOrder_lt_inr (by simp) (fun _ ↦ by simp) i (fun l hl ↦ ?_) (by simp [h.ne])
  rw [Finsupp.single_eq_of_ne (by simp [(hl.trans h).ne]),
    Finsupp.single_eq_of_ne (by simp [hl.ne])]

/-- Over any nontrivial commutative semiring `R`, the leading exponents of the seven variables in
`MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R` under
`((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex` satisfy the
strict lexicographic chain $y_3 < y_2 < y_1 < x_3 < x_2 < x_1 < z$. -/
theorem degree_X_chain_optionLex_sumLex_lex (R : Type*) [CommSemiring R] [Nontrivial R] :
    let m := ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex
      (MonomialOrder.lex : MonomialOrder (Fin 3))).optionLex
    m.degree (X (some (Sum.inr 2)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ≺[m]
        m.degree (X (some (Sum.inr 1)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ∧
      m.degree (X (some (Sum.inr 1)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ≺[m]
        m.degree (X (some (Sum.inr 0)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ∧
      m.degree (X (some (Sum.inr 0)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ≺[m]
        m.degree (X (some (Sum.inl 2)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ∧
      m.degree (X (some (Sum.inl 2)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ≺[m]
        m.degree (X (some (Sum.inl 1)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ∧
      m.degree (X (some (Sum.inl 1)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ≺[m]
        m.degree (X (some (Sum.inl 0)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ∧
      m.degree (X (some (Sum.inl 0)) : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) ≺[m]
        m.degree (X none : MvPolynomial (Option (Fin 3 ⊕ Fin 3)) R) := by
  intro m; simp only [m.degree_X]
  exact ⟨single_some_inr_lt_single_some_inr_optionLex (by decide),
    single_some_inr_lt_single_some_inr_optionLex (by decide),
    single_some_inr_lt_single_some_inl_optionLex 2 0,
    single_some_inl_lt_single_some_inl_optionLex (by decide),
    single_some_inl_lt_single_some_inl_optionLex (by decide),
    single_some_optionLex_lt_single_none _ _⟩

private lemma support_monomial_add_of_forall_lt {R : Type*} [CommRing R]
    {d : ExtVar →₀ ℕ} {c : R} {q : MvPolynomial ExtVar R}
    (hc : c ≠ 0) (hq : ∀ e ∈ q.support, e ≺[extOrder] d) :
    (monomial d c + q).support = insert d q.support := by
  ext a; rw [mem_support_iff, Finset.mem_insert, mem_support_iff]
  have hadd : (monomial d c + q).coeff a = (monomial d c).coeff a + q.coeff a := by simp
  rw [hadd, coeff_monomial]
  by_cases had : a = d
  · subst had; simp [notMem_support_iff.mp (fun ha ↦ (hq a ha).false), hc]
  · simp [Ne.symm had, had]

private def IsTailChain {R : Type*} [CommRing R] (d : ExtVar →₀ ℕ)
    (s : Finset (ExtVar →₀ ℕ)) (q : MvPolynomial ExtVar R) : Prop :=
  ∀ [Nontrivial R], q.support = insert d s ∧ ∀ e ∈ s, e ≺[extOrder] d

private lemma tailChain_single {R : Type*} [CommRing R] {d : ExtVar →₀ ℕ} {c : R} (hc : IsUnit c) :
    IsTailChain d ∅ (monomial d c) := fun [Nontrivial R] ↦ by
  classical exact ⟨by simp [support_monomial, hc.ne_zero], by simp⟩

private lemma tailChain_cons {R : Type*} [CommRing R] {d d' : ExtVar →₀ ℕ} {c : R}
    {s : Finset (ExtVar →₀ ℕ)} {q : MvPolynomial ExtVar R}
    (hc : IsUnit c) (hd : d' ≺[extOrder] d) (hq : IsTailChain d' s q) :
    IsTailChain d (insert d' s) (monomial d c + q) := fun [Nontrivial R] ↦ by
  obtain ⟨hsupp, hlt⟩ := hq
  have hq_lt : ∀ e ∈ q.support, e ≺[extOrder] d := fun e he ↦ by
    rw [hsupp, Finset.mem_insert] at he
    rcases he with rfl | hes; · exact hd
    exact (hlt e hes).trans hd
  refine ⟨by rw [support_monomial_add_of_forall_lt hc.ne_zero hq_lt, hsupp], fun e he ↦ ?_⟩
  rw [Finset.mem_insert] at he
  rcases he with rfl | hes; · exact hd
  exact (hlt e hes).trans hd

private lemma headChain_data {R : Type*} [CommRing R] {p : MvPolynomial ExtVar R}
    {d₀ d₁ : ExtVar →₀ ℕ} {s : Finset (ExtVar →₀ ℕ)} {q : MvPolynomial ExtVar R}
    (hp : p = monomial d₀ 1 + q) (hd : d₁ ≺[extOrder] d₀) (hq : IsTailChain d₁ s q) :
    extOrder.Monic p ∧ ([Nontrivial R] → extOrder.degree p = d₀) ∧
      ([Nontrivial R] → p.support = insert d₀ (insert d₁ s)) := by
  subst hp
  have hq_lt : ∀ [Nontrivial R], ∀ e ∈ q.support, e ≺[extOrder] d₀ := fun [Nontrivial R] e he ↦ by
    obtain ⟨hsupp, hlt⟩ := hq; rw [hsupp, Finset.mem_insert] at he
    rcases he with rfl | hes; · exact hd
    exact (hlt e hes).trans hd
  have hsupp_all : ∀ [Nontrivial R],
      (monomial d₀ (1 : R) + q).support = insert d₀ (insert d₁ s) := fun [Nontrivial R] ↦ by
    rw [support_monomial_add_of_forall_lt one_ne_zero hq_lt, hq.1]
  have hdeg : ∀ [Nontrivial R], extOrder.degree (monomial d₀ (1 : R) + q) = d₀ :=
    fun [Nontrivial R] ↦ extOrder.toSyn.injective
      (le_antisymm (extOrder.degree_le_iff.mpr fun e he ↦ by
        rw [support_monomial_add_of_forall_lt one_ne_zero hq_lt, Finset.mem_insert] at he
        rcases he with rfl | heq; · exact le_rfl
        exact (hq_lt e heq).le)
      (extOrder.le_degree (by rw [hsupp_all]; exact Finset.mem_insert_self d₀ _)))
  refine ⟨?_, hdeg, hsupp_all⟩
  nontriviality R
  have hadd : (monomial d₀ (1 : R) + q).coeff d₀ = (monomial d₀ (1 : R)).coeff d₀ + q.coeff d₀ := by
    simp
  rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hdeg, hadd, coeff_monomial,
    notMem_support_iff.mp (fun hd₀ ↦ (hq_lt d₀ hd₀).false)]; simp

private noncomputable abbrev basisDeg : Fin 5 → ExtVar →₀ ℕ
  | 0 => Finsupp.single vz 1
  | 1 => Finsupp.single vx1 1 + Finsupp.single vx2 1 + Finsupp.single vy2 1
  | 2 => Finsupp.single vx1 1 + Finsupp.single vx3 1 + Finsupp.single vy1 1
  | 3 => Finsupp.single vx1 1 + Finsupp.single vx3 1 + Finsupp.single vy2 1
  | 4 => Finsupp.single vx2 1 + Finsupp.single vx3 1 + Finsupp.single vy1 1

private noncomputable abbrev basisSupp : Fin 5 → Finset (ExtVar →₀ ℕ)
  | 0 => {Finsupp.single vz 1, Finsupp.single vx1 2 + Finsupp.single vy2 1,
      Finsupp.single vx1 1 + Finsupp.single vx2 1 + Finsupp.single vy3 1,
      Finsupp.single vx1 1 + Finsupp.single vy1 1, Finsupp.single vy3 1}
  | 1 => {Finsupp.single vx1 1 + Finsupp.single vx2 1 + Finsupp.single vy2 1,
      Finsupp.single vx2 2 + Finsupp.single vy3 1,
      Finsupp.single vx2 1 + Finsupp.single vy1 1, Finsupp.single vy2 1}
  | 2 => {Finsupp.single vx1 1 + Finsupp.single vx3 1 + Finsupp.single vy1 1,
      Finsupp.single vx2 1 + Finsupp.single vy3 1,
      Finsupp.single vx3 1 + Finsupp.single vy3 1, Finsupp.single vy1 1}
  | 3 => {Finsupp.single vx1 1 + Finsupp.single vx3 1 + Finsupp.single vy2 1,
      Finsupp.single vx2 1 + Finsupp.single vx3 1 + Finsupp.single vy3 1, Finsupp.single vy2 1}
  | 4 => {Finsupp.single vx2 1 + Finsupp.single vx3 1 + Finsupp.single vy1 1,
      Finsupp.single vx2 1 + Finsupp.single vy2 1, Finsupp.single vx3 1 + Finsupp.single vy2 1}

private lemma basis_chain (R : Type*) [CommRing R] (i : Fin 5) :
    extOrder.Monic (lundgaardPoulsenExtendedBasis R i) ∧
      ([Nontrivial R] → extOrder.degree (lundgaardPoulsenExtendedBasis R i) = basisDeg i) ∧
      ([Nontrivial R] → (lundgaardPoulsenExtendedBasis R i).support = basisSupp i) := by
  have u : IsUnit (1 : R) := isUnit_one
  refine fin5_cases i ?_ ?_ ?_ ?_ ?_
  · refine headChain_data ?_ (lt_vz (by simp)) (tailChain_cons u (lt_vx1 (by simp) (by simp))
      (tailChain_cons u.neg (lt_vx2 (by simp) (by simp) (by simp))
        (tailChain_cons u (lt_vx1 (by simp) (by simp)) (tailChain_single u.neg))))
    simp only [lundgaardPoulsenExtendedBasis_zero, lundgaardPoulsenExtendedPoly_def, sq, X,
      monomial_mul_monomial, mul_one, ← Finsupp.single_add, sub_eq_add_neg, ← map_neg, add_assoc]
  · refine headChain_data ?_ (lt_vx1 (by simp) (by simp))
      (tailChain_cons u.neg (lt_vx2 (by simp) (by simp) (by simp))
        (tailChain_cons u (lt_vx2 (by simp) (by simp) (by simp)) (tailChain_single u.neg)))
    simp only [lundgaardPoulsenExtendedBasis_one, sq, X, monomial_mul_monomial, mul_one,
      ← Finsupp.single_add, sub_eq_add_neg, ← map_neg, add_assoc]
  · refine headChain_data ?_ (lt_vx1 (by simp) (by simp))
      (tailChain_cons u.neg (lt_vx2 (by simp) (by simp) (by simp))
        (tailChain_cons u.neg (lt_vx3 (by simp) (by simp) (by simp) (by simp))
          (tailChain_single u)))
    simp only [lundgaardPoulsenExtendedBasis_two, X, monomial_mul_monomial, mul_one,
      sub_eq_add_neg, ← map_neg, add_assoc]
  · refine headChain_data ?_ (lt_vx1 (by simp) (by simp))
      (tailChain_cons u.neg (lt_vx2 (by simp) (by simp) (by simp)) (tailChain_single u))
    simp only [lundgaardPoulsenExtendedBasis_three, X, monomial_mul_monomial, mul_one,
      sub_eq_add_neg, ← map_neg, add_assoc]
  · refine headChain_data ?_ (lt_vx3 (by simp) (by simp) (by simp) (by simp))
      (tailChain_cons u.neg (lt_vx2 (by simp) (by simp) (by simp)) (tailChain_single u.neg))
    simp only [lundgaardPoulsenExtendedBasis_four, X, monomial_mul_monomial, mul_one,
      sub_eq_add_neg, ← map_neg, add_assoc]

/-- `lundgaardPoulsenExtendedPoly R` is monic with respect to
`((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex`. -/
theorem monic_lundgaardPoulsenExtendedPoly (R : Type*) [CommRing R] :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex.Monic
      (lundgaardPoulsenExtendedPoly R) := (basis_chain R 0).1

/-- Every polynomial in `lundgaardPoulsenExtendedBasis R` is monic with respect to
`((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex`. -/
theorem monic_lundgaardPoulsenExtendedBasis (R : Type*) [CommRing R] (i : Fin 5) :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex.Monic
      (lundgaardPoulsenExtendedBasis R i) := (basis_chain R i).1

/-- Over any nontrivial commutative ring `R`, every polynomial in `lundgaardPoulsenExtendedBasis R`
is nonzero. -/
theorem lundgaardPoulsenExtendedBasis_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (i : Fin 5) :
    lundgaardPoulsenExtendedBasis R i ≠ 0 := (monic_lundgaardPoulsenExtendedBasis R i).ne_zero

/-- Over a nontrivial commutative ring `R`, `lundgaardPoulsenExtendedPoly R` has leading exponent
`Finsupp.single none 1` ($z$). -/
@[simp, grind =]
theorem degree_lundgaardPoulsenExtendedPoly (R : Type*) [CommRing R] [Nontrivial R] :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex.degree
      (lundgaardPoulsenExtendedPoly R) = Finsupp.single none 1 := (basis_chain R 0).2.1

/-- Over a nontrivial commutative ring `R`, `lundgaardPoulsenExtendedBasis R 1` has leading
exponent $x_1 x_2 y_2$. -/
theorem degree_lundgaardPoulsenExtendedBasis_one (R : Type*) [CommRing R] [Nontrivial R] :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex.degree
      (lundgaardPoulsenExtendedBasis R 1) =
        Finsupp.single (some (Sum.inl 0)) 1 + Finsupp.single (some (Sum.inl 1)) 1 +
          Finsupp.single (some (Sum.inr 1)) 1 := (basis_chain R 1).2.1

/-- Over a nontrivial commutative ring `R`, `lundgaardPoulsenExtendedBasis R 2` has leading
exponent $x_1 x_3 y_1$. -/
theorem degree_lundgaardPoulsenExtendedBasis_two (R : Type*) [CommRing R] [Nontrivial R] :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex.degree
      (lundgaardPoulsenExtendedBasis R 2) =
        Finsupp.single (some (Sum.inl 0)) 1 + Finsupp.single (some (Sum.inl 2)) 1 +
          Finsupp.single (some (Sum.inr 0)) 1 := (basis_chain R 2).2.1

/-- Over a nontrivial commutative ring `R`, `lundgaardPoulsenExtendedBasis R 3` has leading
exponent $x_1 x_3 y_2$. -/
theorem degree_lundgaardPoulsenExtendedBasis_three (R : Type*) [CommRing R] [Nontrivial R] :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex.degree
      (lundgaardPoulsenExtendedBasis R 3) =
        Finsupp.single (some (Sum.inl 0)) 1 + Finsupp.single (some (Sum.inl 2)) 1 +
          Finsupp.single (some (Sum.inr 1)) 1 := (basis_chain R 3).2.1

/-- Over a nontrivial commutative ring `R`, `lundgaardPoulsenExtendedBasis R 4` has leading
exponent $x_2 x_3 y_1$. -/
theorem degree_lundgaardPoulsenExtendedBasis_four (R : Type*) [CommRing R] [Nontrivial R] :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex.degree
      (lundgaardPoulsenExtendedBasis R 4) =
        Finsupp.single (some (Sum.inl 1)) 1 + Finsupp.single (some (Sum.inl 2)) 1 +
          Finsupp.single (some (Sum.inr 0)) 1 := (basis_chain R 4).2.1

/-- Exact monomial support of `lundgaardPoulsenExtendedPoly R` over a nontrivial commutative
ring. -/
theorem support_lundgaardPoulsenExtendedPoly (R : Type*) [CommRing R] [Nontrivial R] :
    (lundgaardPoulsenExtendedPoly R).support =
      {Finsupp.single none 1,
        Finsupp.single (some (Sum.inl 0)) 2 + Finsupp.single (some (Sum.inr 1)) 1,
        Finsupp.single (some (Sum.inl 0)) 1 + Finsupp.single (some (Sum.inl 1)) 1 +
          Finsupp.single (some (Sum.inr 2)) 1,
        Finsupp.single (some (Sum.inl 0)) 1 + Finsupp.single (some (Sum.inr 0)) 1,
        Finsupp.single (some (Sum.inr 2)) 1} := (basis_chain R 0).2.2

/-- Exact monomial support of `lundgaardPoulsenExtendedBasis R 1` over a nontrivial commutative
ring. -/
theorem support_lundgaardPoulsenExtendedBasis_one (R : Type*) [CommRing R] [Nontrivial R] :
    (lundgaardPoulsenExtendedBasis R 1).support =
      {Finsupp.single (some (Sum.inl 0)) 1 + Finsupp.single (some (Sum.inl 1)) 1 +
          Finsupp.single (some (Sum.inr 1)) 1,
        Finsupp.single (some (Sum.inl 1)) 2 + Finsupp.single (some (Sum.inr 2)) 1,
        Finsupp.single (some (Sum.inl 1)) 1 + Finsupp.single (some (Sum.inr 0)) 1,
        Finsupp.single (some (Sum.inr 1)) 1} := (basis_chain R 1).2.2

/-- Exact monomial support of `lundgaardPoulsenExtendedBasis R 2` over a nontrivial commutative
ring. -/
theorem support_lundgaardPoulsenExtendedBasis_two (R : Type*) [CommRing R] [Nontrivial R] :
    (lundgaardPoulsenExtendedBasis R 2).support =
      {Finsupp.single (some (Sum.inl 0)) 1 + Finsupp.single (some (Sum.inl 2)) 1 +
          Finsupp.single (some (Sum.inr 0)) 1,
        Finsupp.single (some (Sum.inl 1)) 1 + Finsupp.single (some (Sum.inr 2)) 1,
        Finsupp.single (some (Sum.inl 2)) 1 + Finsupp.single (some (Sum.inr 2)) 1,
        Finsupp.single (some (Sum.inr 0)) 1} := (basis_chain R 2).2.2

/-- Exact monomial support of `lundgaardPoulsenExtendedBasis R 3` over a nontrivial commutative
ring. -/
theorem support_lundgaardPoulsenExtendedBasis_three (R : Type*) [CommRing R] [Nontrivial R] :
    (lundgaardPoulsenExtendedBasis R 3).support =
      {Finsupp.single (some (Sum.inl 0)) 1 + Finsupp.single (some (Sum.inl 2)) 1 +
          Finsupp.single (some (Sum.inr 1)) 1,
        Finsupp.single (some (Sum.inl 1)) 1 + Finsupp.single (some (Sum.inl 2)) 1 +
          Finsupp.single (some (Sum.inr 2)) 1,
        Finsupp.single (some (Sum.inr 1)) 1} := (basis_chain R 3).2.2

/-- Exact monomial support of `lundgaardPoulsenExtendedBasis R 4` over a nontrivial commutative
ring. -/
theorem support_lundgaardPoulsenExtendedBasis_four (R : Type*) [CommRing R] [Nontrivial R] :
    (lundgaardPoulsenExtendedBasis R 4).support =
      {Finsupp.single (some (Sum.inl 1)) 1 + Finsupp.single (some (Sum.inl 2)) 1 +
          Finsupp.single (some (Sum.inr 0)) 1,
        Finsupp.single (some (Sum.inl 1)) 1 + Finsupp.single (some (Sum.inr 1)) 1,
        Finsupp.single (some (Sum.inl 2)) 1 + Finsupp.single (some (Sum.inr 1)) 1} :=
  (basis_chain R 4).2.2

end MonomialOrderLemmas

/-! ### S-Polynomials, Reduced Gröbner Basis, and Uniqueness -/

section GroebnerBasis

private lemma sPol_basis_eq {R : Type*} [CommRing R] (i j : Fin 5) (ef eg : ExtVar →₀ ℕ)
    (heq : ef + extOrder.degree (lundgaardPoulsenExtendedBasis R i) =
      eg + extOrder.degree (lundgaardPoulsenExtendedBasis R j))
    (hor : ∀ u, ef u = 0 ∨ eg u = 0 := by
      exact forall_extVar (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) :
    extOrder.sPolynomial (lundgaardPoulsenExtendedBasis R i) (lundgaardPoulsenExtendedBasis R j) =
      monomial ef 1 * lundgaardPoulsenExtendedBasis R i -
        monomial eg 1 * lundgaardPoulsenExtendedBasis R j := by
  have hsup : extOrder.degree (lundgaardPoulsenExtendedBasis R i) ⊔
      extOrder.degree (lundgaardPoulsenExtendedBasis R j) =
        ef + extOrder.degree (lundgaardPoulsenExtendedBasis R i) := by
    ext u; have hu := congrArg (fun d : ExtVar →₀ ℕ ↦ d u) heq
    simp only [Finsupp.sup_apply, Finsupp.add_apply] at hu ⊢
    rcases hor u with h0 | h0 <;> omega
  rw [extOrder.sPolynomial_def, (monic_lundgaardPoulsenExtendedBasis R i).leadingCoeff_eq_one,
    (monic_lundgaardPoulsenExtendedBasis R j).leadingCoeff_eq_one, hsup, add_tsub_cancel_right,
    heq, add_tsub_cancel_right]

private lemma monomial_single_add_single_one {σ R : Type*} [CommSemiring R] (a b : σ) :
    monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : R) = X a * X b := by
  rw [X, X, monomial_mul_monomial, mul_one]

private lemma toWithBotSyn_add_le_of_degree_add_le {σ R : Type*} [CommSemiring R]
    {m : MonomialOrder σ} {g q f : MvPolynomial σ R} (hf : f ≠ 0)
    (hle : m.degree g + m.degree q ≼[m] m.degree f) :
    m.toWithBotSyn (m.withBotDegree g + m.withBotDegree q) ≤
      m.toWithBotSyn (m.withBotDegree f) := by
  rw [(m.withBotDegree_eq_coe_degree_iff f).mpr hf, m.toWithBotSyn_apply_coe]
  rcases eq_or_ne g 0 with rfl | hg; · simp
  rcases eq_or_ne q 0 with rfl | hq; · simp
  rw [(m.withBotDegree_eq_coe_degree_iff g).mpr hg, (m.withBotDegree_eq_coe_degree_iff q).mpr hq,
    ← WithBot.coe_add, m.toWithBotSyn_apply_coe, WithBot.coe_le_coe]; exact hle

private lemma degree_mul_of_monic {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {m : MonomialOrder σ} {f g : MvPolynomial σ R} (hf : m.Monic f) (hg : m.Monic g) :
    m.degree (f * g) = m.degree f + m.degree g := by
  refine m.degree_mul_of_mul_leadingCoeff_ne_zero ?_
  rw [hf.leadingCoeff_eq_one, hg.leadingCoeff_eq_one, mul_one]; exact one_ne_zero

private lemma degree_neg_X_mul_X_le {R : Type*} [CommRing R] :
    extOrder.degree (-X vx2 * X vy3 : MvPolynomial ExtVar R) ≼[extOrder]
      Finsupp.single vx2 1 + Finsupp.single vy3 1 := by
  rw [neg_mul, extOrder.degree_neg]; refine extOrder.degree_mul_le.trans ?_
  rw [map_add, map_add]; exact add_le_add extOrder.degree_X_le_single extOrder.degree_X_le_single

private lemma degree_neg_X_mul_X_add_X_le {R : Type*} [CommRing R] :
    extOrder.degree (-X vx2 * X vy3 + X vy1 : MvPolynomial ExtVar R) ≼[extOrder]
      Finsupp.single vx2 1 + Finsupp.single vy3 1 :=
  extOrder.degree_add_le.trans (max_le degree_neg_X_mul_X_le
    (extOrder.degree_X_le_single.trans (lt_vx2 (by simp) (by simp) (by simp)).le))

private lemma isRemainder_three_sum {R : Type*} [CommRing R] [Nontrivial R]
    {f q₃ : MvPolynomial ExtVar R}
    (hf : f = X vy2 * lundgaardPoulsenExtendedBasis R 1 +
      (X vy2 * lundgaardPoulsenExtendedBasis R 3 + q₃ * lundgaardPoulsenExtendedBasis R 4))
    (hq₃ : extOrder.degree q₃ ≼[extOrder] Finsupp.single vx2 1 + Finsupp.single vy3 1) :
    extOrder.IsRemainder f (Set.range (lundgaardPoulsenExtendedBasis R)) 0 := by
  let h := lundgaardPoulsenExtendedBasis R
  have hm1 : extOrder.Monic (X vy2 * h 1) :=
    extOrder.monic_X.mul (monic_lundgaardPoulsenExtendedBasis R 1)
  have hd1 : extOrder.degree (X vy2 * h 1) =
      Finsupp.single vy2 1 + (Finsupp.single vx1 1 + Finsupp.single vx2 1 + Finsupp.single vy2 1) :=
    by rw [degree_mul_of_monic extOrder.monic_X (monic_lundgaardPoulsenExtendedBasis R 1),
      extOrder.degree_X, degree_lundgaardPoulsenExtendedBasis_one]
  have hlt2 : extOrder.degree (X vy2 * h 3) ≺[extOrder] extOrder.degree (X vy2 * h 1) := by
    refine extOrder.degree_mul_le.trans_lt ?_
    rw [extOrder.degree_X, degree_lundgaardPoulsenExtendedBasis_three, hd1]
    exact lt_vx2 (by simp) (by simp) (by simp)
  have hlt3 : extOrder.degree (q₃ * h 4) ≺[extOrder] extOrder.degree (X vy2 * h 1) := by
    have hsum : extOrder.degree q₃ + extOrder.degree (h 4) ≼[extOrder]
        (Finsupp.single vx2 1 + Finsupp.single vy3 1) + extOrder.degree (h 4) := by
      rw [map_add, map_add]; exact add_le_add_left hq₃ _
    refine extOrder.degree_mul_le.trans_lt (hsum.trans_lt ?_)
    rw [degree_lundgaardPoulsenExtendedBasis_four, hd1]; exact lt_vx1 (by simp) (by simp)
  have hlt23 := extOrder.degree_add_le.trans_lt (max_lt hlt2 hlt3)
  have hmon_f : extOrder.Monic f := by rw [hf]; exact hm1.add_of_lt hlt23
  have hdeg_f : extOrder.degree f = extOrder.degree (X vy2 * h 1) := by
    rw [hf, extOrder.degree_add_of_lt hlt23]
  refine MonomialOrder.IsRemainder.zero_of_eq_finset_sum (Finset.univ : Finset (Fin 3))
    (fun k ↦ match k with | 0 => X vy2 | 1 => X vy2 | 2 => q₃)
    (fun k ↦ match k with | 0 => h 1 | 1 => h 3 | 2 => h 4)
    (fun k _ ↦ fin3_cases k (Set.mem_range_self 1) (Set.mem_range_self 3) (Set.mem_range_self 4))
    (by rw [Fin.sum_univ_three, hf]; ring)
    (fun k _ ↦ toWithBotSyn_add_le_of_degree_add_le hmon_f.ne_zero ?_)
  refine fin3_cases k ?_ ?_ ?_
  · rw [hdeg_f, hd1, extOrder.degree_X, degree_lundgaardPoulsenExtendedBasis_one, add_comm]
  · rw [hdeg_f, hd1, extOrder.degree_X, degree_lundgaardPoulsenExtendedBasis_three]
    exact (lt_vx2 (by simp) (by simp) (by simp)).le
  · rw [hdeg_f, hd1]
    have hsum : extOrder.degree (h 4) + extOrder.degree q₃ ≼[extOrder]
        extOrder.degree (h 4) + (Finsupp.single vx2 1 + Finsupp.single vy3 1) := by
      rw [map_add, map_add]; exact add_le_add_right hq₃ _
    refine hsum.trans ?_
    rw [degree_lundgaardPoulsenExtendedBasis_four]; exact (lt_vx1 (by simp) (by simp)).le

private lemma disjoint_support_zero_of_pos {R : Type*} [CommRing R] [Nontrivial R]
    {j : Fin 5} (hj : 0 < j) :
    Disjoint (extOrder.degree (lundgaardPoulsenExtendedBasis R 0)).support
      (extOrder.degree (lundgaardPoulsenExtendedBasis R j)).support := by
  rw [Finset.disjoint_left]; intro u hu0 huj
  rcases eq_or_ne u none with rfl | hne
  · revert hj huj; refine fin5_cases j (fun hj _ ↦ absurd hj (lt_irrefl 0)) ?_ ?_ ?_ ?_
    · intro _ huj; rw [degree_lundgaardPoulsenExtendedBasis_one] at huj; simp at huj
    · intro _ huj; rw [degree_lundgaardPoulsenExtendedBasis_two] at huj; simp at huj
    · intro _ huj; rw [degree_lundgaardPoulsenExtendedBasis_three] at huj; simp at huj
    · intro _ huj; rw [degree_lundgaardPoulsenExtendedBasis_four] at huj; simp at huj
  · rw [lundgaardPoulsenExtendedBasis_zero, degree_lundgaardPoulsenExtendedPoly,
      Finsupp.mem_support_iff] at hu0
    exact hu0 (Finsupp.single_eq_of_ne hne)

/-- Over any field `K`, `Set.range (lundgaardPoulsenExtendedBasis K)` is a Gröbner basis of the
deformed graph ideal `extendedFinalGraphIdeal` of $(x_2 + x_3, x_2 x_3, x_1 x_3 + 1)$ for the
lexicographic order $z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$. -/
theorem isGroebnerBasis_range_lundgaardPoulsenExtendedBasis (K : Type*) [Field K] :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex.IsGroebnerBasis
      (Set.range (lundgaardPoulsenExtendedBasis K))
      (extendedFinalGraphIdeal
        (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
          Fin 3 → MvPolynomial (Fin 3) K)) := by
  let h := lundgaardPoulsenExtendedBasis K
  have hu (k : Fin 5) : h k ≠ 0 → IsUnit (extOrder.leadingCoeff (h k)) :=
    fun hk ↦ extOrder.isUnit_leadingCoeff.mpr hk
  have nlt {i j : Fin 5} {P : Prop} (hij : j ≤ i) : i < j → P := fun hlt ↦ absurd hlt hij.not_gt
  refine span_range_lundgaardPoulsenExtendedBasis K ▸
    extOrder.isGroebnerBasis_span_range_of_lt h hu fun i j hij hnd ↦ ?_
  revert hij hnd; refine fin5_cases i ?_ ?_ ?_ ?_ ?_
  · exact fun hij hnd ↦ absurd (disjoint_support_zero_of_pos hij) hnd
  · refine fin5_cases j (fun h _ ↦ nlt (by decide) h) (fun h _ ↦ nlt (by decide) h) ?_ ?_ ?_
    · intro _ _
      have hsp : extOrder.sPolynomial (h 1) (h 2) = (-X vx2 * X vy3 + X vy1) * h 4 := by
        rw [sPol_basis_eq 1 2 (Finsupp.single vx3 1 + Finsupp.single vy1 1)
          (Finsupp.single vx2 1 + Finsupp.single vy2 1)
          (by rw [degree_lundgaardPoulsenExtendedBasis_one,
            degree_lundgaardPoulsenExtendedBasis_two]; abel),
          monomial_single_add_single_one, monomial_single_add_single_one]
        simp only [h, lundgaardPoulsenExtendedBasis_one, lundgaardPoulsenExtendedBasis_two,
          lundgaardPoulsenExtendedBasis_four]; ring
      rw [hsp]; exact MonomialOrder.IsRemainder.zero_of_mul_mem (Set.mem_range_self 4) (hu 4) _
    · intro _ _
      have hsp : extOrder.sPolynomial (h 1) (h 3) = h 4 := by
        rw [sPol_basis_eq 1 3 (Finsupp.single vx3 1) (Finsupp.single vx2 1)
          (by rw [degree_lundgaardPoulsenExtendedBasis_one,
            degree_lundgaardPoulsenExtendedBasis_three]; abel)]
        change X vx3 * h 1 - X vx2 * h 3 = h 4
        simp only [h, lundgaardPoulsenExtendedBasis_one, lundgaardPoulsenExtendedBasis_three,
          lundgaardPoulsenExtendedBasis_four]; ring
      rw [hsp]; exact MonomialOrder.IsRemainder.zero_of_mem (Set.mem_range_self 4)
    · intro _ _
      refine isRemainder_three_sum ?_ degree_neg_X_mul_X_add_X_le
      rw [sPol_basis_eq 1 4 (Finsupp.single vx3 1 + Finsupp.single vy1 1)
        (Finsupp.single vx1 1 + Finsupp.single vy2 1)
        (by rw [degree_lundgaardPoulsenExtendedBasis_one,
          degree_lundgaardPoulsenExtendedBasis_four]; abel),
        monomial_single_add_single_one, monomial_single_add_single_one]
      simp only [lundgaardPoulsenExtendedBasis_one, lundgaardPoulsenExtendedBasis_three,
        lundgaardPoulsenExtendedBasis_four]; ring
  · refine fin5_cases j (fun h _ ↦ nlt (by decide) h) (fun h _ ↦ nlt (by decide) h)
      (fun h _ ↦ nlt (by decide) h) ?_ ?_
    · intro _ _
      have hsp : extOrder.sPolynomial (h 2) (h 3) = X vy3 * h 4 := by
        rw [sPol_basis_eq 2 3 (Finsupp.single vy2 1) (Finsupp.single vy1 1)
          (by rw [degree_lundgaardPoulsenExtendedBasis_two,
            degree_lundgaardPoulsenExtendedBasis_three]; abel)]
        change X vy2 * h 2 - X vy1 * h 3 = X vy3 * h 4
        simp only [h, lundgaardPoulsenExtendedBasis_two, lundgaardPoulsenExtendedBasis_three,
          lundgaardPoulsenExtendedBasis_four]; ring
      rw [hsp]; exact MonomialOrder.IsRemainder.zero_of_mul_mem (Set.mem_range_self 4) (hu 4) _
    · intro _ _
      have hsp : extOrder.sPolynomial (h 2) (h 4) = h 1 + h 3 := by
        rw [sPol_basis_eq 2 4 (Finsupp.single vx2 1) (Finsupp.single vx1 1)
          (by rw [degree_lundgaardPoulsenExtendedBasis_two,
            degree_lundgaardPoulsenExtendedBasis_four]; abel)]
        change X vx2 * h 2 - X vx1 * h 4 = h 1 + h 3
        simp only [h, lundgaardPoulsenExtendedBasis_one, lundgaardPoulsenExtendedBasis_two,
          lundgaardPoulsenExtendedBasis_three, lundgaardPoulsenExtendedBasis_four]; ring
      have hlt31 : extOrder.degree (h 3) ≺[extOrder] extOrder.degree (h 1) := by
        rw [degree_lundgaardPoulsenExtendedBasis_three, degree_lundgaardPoulsenExtendedBasis_one]
        exact lt_vx2 (by simp) (by simp) (by simp)
      have hmon13 : extOrder.Monic (h 1 + h 3) :=
        (monic_lundgaardPoulsenExtendedBasis K 1).add_of_lt hlt31
      have hdeg13 : extOrder.degree (h 1 + h 3) = extOrder.degree (h 1) :=
        extOrder.degree_add_of_lt hlt31
      rw [hsp]
      refine MonomialOrder.IsRemainder.zero_of_eq_finset_sum (Finset.univ : Finset (Fin 2))
        (fun _ ↦ 1) (fun k ↦ match k with | 0 => h 1 | 1 => h 3)
        (fun k _ ↦ fin2_cases k (Set.mem_range_self 1) (Set.mem_range_self 3))
        (by rw [Fin.sum_univ_two]; ring)
        (fun k _ ↦ toWithBotSyn_add_le_of_degree_add_le hmon13.ne_zero ?_)
      refine fin2_cases k (by simp [hdeg13]) (by simpa [hdeg13] using hlt31.le)
  · refine fin5_cases j (fun h _ ↦ nlt (by decide) h) (fun h _ ↦ nlt (by decide) h)
      (fun h _ ↦ nlt (by decide) h) (fun h _ ↦ nlt (by decide) h) ?_
    intro _ _
    refine isRemainder_three_sum ?_ degree_neg_X_mul_X_le
    rw [sPol_basis_eq 3 4 (Finsupp.single vx2 1 + Finsupp.single vy1 1)
      (Finsupp.single vx1 1 + Finsupp.single vy2 1)
      (by rw [degree_lundgaardPoulsenExtendedBasis_three,
        degree_lundgaardPoulsenExtendedBasis_four]; abel),
      monomial_single_add_single_one, monomial_single_add_single_one]
    simp only [lundgaardPoulsenExtendedBasis_one, lundgaardPoulsenExtendedBasis_three,
      lundgaardPoulsenExtendedBasis_four]; ring
  · exact fun hij _ ↦ absurd hij (not_lt_of_ge (Fin.le_last j))

private lemma not_le_of_exists_var_lt {a b : ExtVar →₀ ℕ}
    (h : b vz < a vz ∨ b vx1 < a vx1 ∨ b vx2 < a vx2 ∨ b vx3 < a vx3 ∨
      b vy1 < a vy1 ∨ b vy2 < a vy2) : ¬ a ≤ b := by
  intro hab; rcases h with h | h | h | h | h | h <;> exact (hab _).not_gt h

private lemma not_degree_le_support_lundgaardPoulsenExtendedBasis {R : Type*} [CommRing R]
    [Nontrivial R] {i j : Fin 5} (hij : j ≠ i) {c : ExtVar →₀ ℕ}
    (hc : c ∈ (lundgaardPoulsenExtendedBasis R i).support) :
    ¬ extOrder.degree (lundgaardPoulsenExtendedBasis R j) ≤ c := by
  rw [(basis_chain R i).2.2] at hc; rw [(basis_chain R j).2.1]
  revert hij hc; refine fin5_cases i ?_ ?_ ?_ ?_ ?_ <;> intro hij hc <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  · revert hij; refine fin5_cases j (fun h ↦ absurd rfl h) ?_ ?_ ?_ ?_ <;> intro _ <;>
      (rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact not_le_of_exists_var_lt (by simp))
  · revert hij; refine fin5_cases j ?_ (fun h ↦ absurd rfl h) ?_ ?_ ?_ <;> intro _ <;>
      (rcases hc with rfl | rfl | rfl | rfl <;> exact not_le_of_exists_var_lt (by simp))
  · revert hij; refine fin5_cases j ?_ ?_ (fun h ↦ absurd rfl h) ?_ ?_ <;> intro _ <;>
      (rcases hc with rfl | rfl | rfl | rfl <;> exact not_le_of_exists_var_lt (by simp))
  · revert hij; refine fin5_cases j ?_ ?_ ?_ (fun h ↦ absurd rfl h) ?_ <;> intro _ <;>
      (rcases hc with rfl | rfl | rfl <;> exact not_le_of_exists_var_lt (by simp))
  · revert hij; refine fin5_cases j ?_ ?_ ?_ ?_ (fun h ↦ absurd rfl h) <;> intro _ <;>
      (rcases hc with rfl | rfl | rfl <;> exact not_le_of_exists_var_lt (by simp))

/-- Over any field `K`, `Set.range (lundgaardPoulsenExtendedBasis K)` is the reduced Gröbner basis
of the deformed graph ideal `extendedFinalGraphIdeal` of $(x_2 + x_3, x_2 x_3, x_1 x_3 + 1)$ for
the lexicographic order $z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$. -/
theorem isReducedGroebnerBasis_range_lundgaardPoulsenExtendedBasis (K : Type*) [Field K] :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex
      |>.IsReducedGroebnerBasis (Set.range (lundgaardPoulsenExtendedBasis K))
        (extendedFinalGraphIdeal
          (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
            Fin 3 → MvPolynomial (Fin 3) K)) := by
  refine ⟨isGroebnerBasis_range_lundgaardPoulsenExtendedBasis K, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact lundgaardPoulsenExtendedBasis_ne_zero K i
  · rintro _ ⟨i, rfl⟩; exact monic_lundgaardPoulsenExtendedBasis K i
  · rintro _ ⟨i, rfl⟩ c hc _ ⟨j, rfl⟩ hne
    exact not_degree_le_support_lundgaardPoulsenExtendedBasis (fun hji ↦ hne (congrArg _ hji)) hc

/-- By uniqueness of reduced Gröbner bases, every reduced Gröbner basis `G` of the deformed graph
ideal of $(x_2 + x_3, x_2 x_3, x_1 x_3 + 1)$ over a field `K` for the lexicographic order
$z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$ equals `Set.range (lundgaardPoulsenExtendedBasis K)`. -/
theorem eq_range_lundgaardPoulsenExtendedBasis_of_isReducedGroebnerBasis {K : Type*} [Field K]
    {G : Set (MvPolynomial (Option (Fin 3 ⊕ Fin 3)) K)}
    (hG : ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex
      |>.IsReducedGroebnerBasis G
        (extendedFinalGraphIdeal
          (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
            Fin 3 → MvPolynomial (Fin 3) K))) :
    G = Set.range (lundgaardPoulsenExtendedBasis K) :=
  hG.eq (isReducedGroebnerBasis_range_lundgaardPoulsenExtendedBasis K)

/-- Over any field `K`, every reduced Gröbner basis `G` of the deformed graph ideal of
$(x_2 + x_3, x_2 x_3, x_1 x_3 + 1)$ for the lexicographic order
$z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$ contains the extended final polynomial
`lundgaardPoulsenExtendedPoly K`. -/
theorem lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis {K : Type*} [Field K]
    {G : Set (MvPolynomial (Option (Fin 3 ⊕ Fin 3)) K)}
    (hG : ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex
      |>.IsReducedGroebnerBasis G
        (extendedFinalGraphIdeal
          (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
            Fin 3 → MvPolynomial (Fin 3) K))) :
    lundgaardPoulsenExtendedPoly K ∈ G := by
  rw [eq_range_lundgaardPoulsenExtendedBasis_of_isReducedGroebnerBasis hG]
  exact lundgaardPoulsenExtendedPoly_mem_range_lundgaardPoulsenExtendedBasis K

/-- Over `ℂ`, `Set.range (lundgaardPoulsenExtendedBasis ℂ)` is the reduced Gröbner basis of the
deformed graph ideal of $(x_2 + x_3, x_2 x_3, x_1 x_3 + 1)$ for the lexicographic order
$z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$. -/
theorem isReducedGroebnerBasis_range_lundgaardPoulsenExtendedBasis_complex :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex
      |>.IsReducedGroebnerBasis (Set.range (lundgaardPoulsenExtendedBasis ℂ))
        (extendedFinalGraphIdeal
          (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
            Fin 3 → MvPolynomial (Fin 3) ℂ)) :=
  isReducedGroebnerBasis_range_lundgaardPoulsenExtendedBasis ℂ

/-- Over `ℂ`, every reduced Gröbner basis `G` of the deformed graph ideal of
$(x_2 + x_3, x_2 x_3, x_1 x_3 + 1)$ for the lexicographic order
$z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$ contains the extended final polynomial
$z + x_1^2 y_2 - x_1 x_2 y_3 + x_1 y_1 - y_3$ (`lundgaardPoulsenExtendedPoly ℂ`), which is an
extended final polynomial for the system. -/
theorem lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_complex
    {G : Set (MvPolynomial (Option (Fin 3 ⊕ Fin 3)) ℂ)}
    (hG : ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex
      |>.IsReducedGroebnerBasis G
        (extendedFinalGraphIdeal
          (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
            Fin 3 → MvPolynomial (Fin 3) ℂ))) :
    lundgaardPoulsenExtendedPoly ℂ ∈ G ∧
      IsExtendedFinalPolynomial
        (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
          Fin 3 → MvPolynomial (Fin 3) ℂ)
        (lundgaardPoulsenExtendedPoly ℂ) :=
  ⟨lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis hG,
    isExtendedFinalPolynomial_lundgaardPoulsenExtendedPoly ℂ⟩

private lemma lpSys_eq_lundgaardPoulsenSystem (R : Type*) [CommSemiring R] :
    (fun i : Fin 3 ↦ match i with | 0 => X 1 + X 2 | 1 => X 1 * X 2 | 2 => X 0 * X 2 + 1 :
      Fin 3 → MvPolynomial (Fin 3) R) = lundgaardPoulsenSystem R :=
  funext fun i ↦ fin3_cases i rfl rfl rfl

/-- Over any nontrivial commutative ring `R`, `lundgaardPoulsenExtendedPoly R` is an extended final
polynomial for `lundgaardPoulsenSystem R`. -/
theorem isExtendedFinalPolynomial_lundgaardPoulsenSystem (R : Type*) [CommRing R] [Nontrivial R] :
    IsExtendedFinalPolynomial (lundgaardPoulsenSystem R) (lundgaardPoulsenExtendedPoly R) :=
  lpSys_eq_lundgaardPoulsenSystem R ▸ isExtendedFinalPolynomial_lundgaardPoulsenExtendedPoly R

/-- Over any field `K`, `Set.range (lundgaardPoulsenExtendedBasis K)` is the reduced Gröbner basis
of `extendedFinalGraphIdeal (lundgaardPoulsenSystem K)` for the lexicographic order
$z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$. -/
theorem isReducedGroebnerBasis_lundgaardPoulsenExtendedBasis_system (K : Type*) [Field K] :
    ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex
      |>.IsReducedGroebnerBasis (Set.range (lundgaardPoulsenExtendedBasis K))
        (extendedFinalGraphIdeal (lundgaardPoulsenSystem K)) :=
  lpSys_eq_lundgaardPoulsenSystem K ▸ isReducedGroebnerBasis_range_lundgaardPoulsenExtendedBasis K

/-- Over any field `K`, every reduced Gröbner basis `G` of
`extendedFinalGraphIdeal (lundgaardPoulsenSystem K)` for $z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$
contains the extended final polynomial `lundgaardPoulsenExtendedPoly K`. -/
theorem lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_system {K : Type*} [Field K]
    {G : Set (MvPolynomial (Option (Fin 3 ⊕ Fin 3)) K)}
    (hG : ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex
      |>.IsReducedGroebnerBasis G (extendedFinalGraphIdeal (lundgaardPoulsenSystem K))) :
    lundgaardPoulsenExtendedPoly K ∈ G ∧
      IsExtendedFinalPolynomial (lundgaardPoulsenSystem K) (lundgaardPoulsenExtendedPoly K) :=
  ⟨lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis
    (lpSys_eq_lundgaardPoulsenSystem K ▸ hG),
    isExtendedFinalPolynomial_lundgaardPoulsenSystem K⟩

/-- Over `ℂ`, every reduced Gröbner basis `G` of
`extendedFinalGraphIdeal (lundgaardPoulsenSystem ℂ)` for $z > x_1 > x_2 > x_3 > y_1 > y_2 > y_3$
contains the extended final polynomial `lundgaardPoulsenExtendedPoly ℂ`. -/
theorem lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_system_complex
    {G : Set (MvPolynomial (Option (Fin 3 ⊕ Fin 3)) ℂ)}
    (hG : ((MonomialOrder.lex : MonomialOrder (Fin 3)).sumLex MonomialOrder.lex).optionLex
      |>.IsReducedGroebnerBasis G (extendedFinalGraphIdeal (lundgaardPoulsenSystem ℂ))) :
    lundgaardPoulsenExtendedPoly ℂ ∈ G ∧
      IsExtendedFinalPolynomial (lundgaardPoulsenSystem ℂ) (lundgaardPoulsenExtendedPoly ℂ) :=
  lundgaardPoulsenExtendedPoly_mem_of_isReducedGroebnerBasis_system hG

end GroebnerBasis

end Papers.arxiv_2405_16217
