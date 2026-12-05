module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2403_12860.ProjectiveSmallExamples
public import Papers.arxiv_2403_12860.ProjectiveFiveFive
public import Papers.arxiv_2403_12860.ProjectiveThreeSeven
public import Papers.arxiv_2403_12860.ProjectiveFourSeven

/-!
# Large Sets of Mutually Orthogoval Projective Spaces (`\label{thm:big-sets-pg}`)

Combines all seven rows of `\label{thm:big-sets-pg}` (lines 365–395 of `higher-dimensions.tex`)
from `ProjectiveSmallExamples`, `ProjectiveFiveFive`, `ProjectiveThreeSeven`, and
`ProjectiveFourSeven` into unified universe-polymorphic and `GaloisField` theorem statements under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».exists_big_sets_pg_of_card`
- `Papers.«arxiv-2403.12860».exists_big_sets_pg_table_of_card`
- `Papers.«arxiv-2403.12860».exists_big_sets_pg`

## Source correspondence

- `higher-dimensions.tex`, Section 3 (`\label{thm:big-sets-pg}`,
  lines 365–395): unified existence statement and full `(q, r, w, n)` orthomorphism proof table.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_12860

open scoped LinearAlgebra.Projectivization

/-- **`\label{thm:big-sets-pg}` (lines 365–374, cardinality-polymorphic form)**: over arbitrary
finite fields `F₂`, `F₃`, `F₄`, `F₅` of cardinalities `2`, `3`, `4`, `5`, there exist sets of:
- `6` mutually orthogoval $\mathrm{PG}(4, F_2)$,
- `18` mutually orthogoval $\mathrm{PG}(6, F_2)$,
- `10` mutually orthogoval $\mathrm{PG}(4, F_3)$,
- `78` mutually orthogoval $\mathrm{PG}(6, F_3)$,
- `3` mutually orthogoval $\mathrm{PG}(4, F_4)$,
- `11` mutually orthogoval $\mathrm{PG}(6, F_4)$, and
- `7` mutually orthogoval $\mathrm{PG}(4, F_5)$. -/
theorem exists_big_sets_pg_of_card
    {F₂ F₃ F₄ F₅ : Type*} [Field F₂] [Finite F₂] [Field F₃] [Finite F₃]
    [Field F₄] [Finite F₄] [Field F₅] [Finite F₅]
    (hF₂ : Nat.card F₂ = 2) (hF₃ : Nat.card F₃ = 3)
    (hF₄ : Nat.card F₄ = 4) (hF₅ : Nat.card F₅ = 5) :
    (∃ calS : Finset (ProjectiveSpaceOn F₂ 4 (ℙ F₂ (Fin 5 → F₂))),
        calS.card = 6 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₂ 4 (ℙ F₂ (Fin 5 → F₂))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn F₂ 6 (ℙ F₂ (Fin 7 → F₂))),
        calS.card = 18 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₂ 6 (ℙ F₂ (Fin 7 → F₂))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn F₃ 4 (ℙ F₃ (Fin 5 → F₃))),
        calS.card = 10 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₃ 4 (ℙ F₃ (Fin 5 → F₃))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn F₃ 6 (ℙ F₃ (Fin 7 → F₃))),
        calS.card = 78 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₃ 6 (ℙ F₃ (Fin 7 → F₃))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn F₄ 4 (ℙ F₄ (Fin 5 → F₄))),
        calS.card = 3 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₄ 4 (ℙ F₄ (Fin 5 → F₄))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn F₄ 6 (ℙ F₄ (Fin 7 → F₄))),
        calS.card = 11 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₄ 6 (ℙ F₄ (Fin 7 → F₄))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn F₅ 4 (ℙ F₅ (Fin 5 → F₅))),
        calS.card = 7 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₅ 4 (ℙ F₅ (Fin 5 → F₅))))) :=
  ⟨exists_six_isMutuallyOrthogoval_pg_four_f2_of_card hF₂,
   exists_eighteen_isMutuallyOrthogoval_pg_six_f2_of_card hF₂,
   exists_ten_isMutuallyOrthogoval_pg_four_f3_of_card hF₃,
   exists_seventyEight_isMutuallyOrthogoval_pg_six_f3_of_card hF₃,
   exists_three_isMutuallyOrthogoval_pg_four_f4_of_card hF₄,
   exists_eleven_isMutuallyOrthogoval_pg_six_f4_of_card hF₄,
   exists_seven_isMutuallyOrthogoval_pg_four_f5_of_card hF₅⟩

/-- Full proof-table certificate for `\label{thm:big-sets-pg}` (lines 375–394): certifies both
the `n + 1` mutually orthogoval spaces and every tabulated `Φ_{w^i}` (`1 ≤ i ≤ n`)
orthomorphism across all seven rows `(q, r, w, n)`. -/
theorem exists_big_sets_pg_table_of_card
    {F₂ F₃ F₄ F₅ : Type*} [Field F₂] [Finite F₂] [Field F₃] [Finite F₃]
    [Field F₄] [Finite F₄] [Field F₅] [Finite F₅]
    (hF₂ : Nat.card F₂ = 2) (hF₃ : Nat.card F₃ = 3)
    (hF₄ : Nat.card F₄ = 4) (hF₅ : Nat.card F₅ = 5) :
    ((∃ calS : Finset (ProjectiveSpaceOn F₂ 4 (ℙ F₂ (Fin 5 → F₂))),
        calS.card = 6 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₂ 4 (ℙ F₂ (Fin 5 → F₂))))) ∧
      (∀ w ∈ ([3, 11, 13, 17] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F₂ L)
          (eV : (Fin 5 → F₂) ≃ₗ[F₂] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 5 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F₂ L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i))) ∧
    ((∃ calS : Finset (ProjectiveSpaceOn F₂ 6 (ℙ F₂ (Fin 7 → F₂))),
        calS.card = 18 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₂ 6 (ℙ F₂ (Fin 7 → F₂))))) ∧
      (∀ w ∈ ([3, 7] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F₂ L)
          (eV : (Fin 7 → F₂) ≃ₗ[F₂] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 17 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F₂ L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i))) ∧
    ((∃ calS : Finset (ProjectiveSpaceOn F₃ 4 (ℙ F₃ (Fin 5 → F₃))),
        calS.card = 10 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₃ 4 (ℙ F₃ (Fin 5 → F₃))))) ∧
      (∀ w ∈ ([17, 19] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F₃ L)
          (eV : (Fin 5 → F₃) ≃ₗ[F₃] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 9 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F₃ L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i))) ∧
    ((∃ calS : Finset (ProjectiveSpaceOn F₃ 6 (ℙ F₃ (Fin 7 → F₃))),
        calS.card = 78 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₃ 6 (ℙ F₃ (Fin 7 → F₃))))) ∧
      (∀ w ∈ ([25] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F₃ L)
          (eV : (Fin 7 → F₃) ≃ₗ[F₃] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 77 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F₃ L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i))) ∧
    ((∃ calS : Finset (ProjectiveSpaceOn F₄ 4 (ℙ F₄ (Fin 5 → F₄))),
        calS.card = 3 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₄ 4 (ℙ F₄ (Fin 5 → F₄))))) ∧
      (∀ w ∈ ([7] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F₄ L)
          (eV : (Fin 5 → F₄) ≃ₗ[F₄] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F₄ L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i))) ∧
    ((∃ calS : Finset (ProjectiveSpaceOn F₄ 6 (ℙ F₄ (Fin 7 → F₄))),
        calS.card = 11 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₄ 6 (ℙ F₄ (Fin 7 → F₄))))) ∧
      (∀ w ∈ ([23] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F₄ L)
          (eV : (Fin 7 → F₄) ≃ₗ[F₄] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 10 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F₄ L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i))) ∧
    ((∃ calS : Finset (ProjectiveSpaceOn F₅ 4 (ℙ F₅ (Fin 5 → F₅))),
        calS.card = 7 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F₅ 4 (ℙ F₅ (Fin 5 → F₅))))) ∧
      (∀ w ∈ ([3, 9] : List ℕ),
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F₅ L)
          (eV : (Fin 5 → F₅) ≃ₗ[F₅] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ 6 →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F₅ L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i))) :=
  ⟨exists_six_pg_four_f2_and_orths_of_card hF₂,
   exists_eighteen_pg_six_f2_and_orths_of_card hF₂,
   exists_ten_pg_four_f3_and_orths_of_card hF₃,
   exists_seventyEight_pg_six_f3_and_orths_of_card hF₃,
   exists_three_pg_four_f4_and_orths_of_card hF₄,
   exists_eleven_pg_six_f4_and_orths_of_card hF₄,
   exists_seven_pg_four_f5_and_orths_of_card hF₅⟩

section GaloisFieldBigSets

local instance instFactPrimeFiveBigSets : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **`\label{thm:big-sets-pg}` (lines 365–374, `GaloisField` form)**: existence of the seven
tabulated sets of mutually orthogoval projective spaces on `GaloisField 2 1`, `GaloisField 3 1`,
`GaloisField 2 2`, and `GaloisField 5 1`. -/
theorem exists_big_sets_pg :
    (∃ calS : Finset (ProjectiveSpaceOn (GaloisField 2 1) 4 (ℙ (GaloisField 2 1)
        (Fin 5 → GaloisField 2 1))),
        calS.card = 6 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn (GaloisField 2 1) 4 (ℙ (GaloisField 2 1)
            (Fin 5 → GaloisField 2 1))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn (GaloisField 2 1) 6 (ℙ (GaloisField 2 1)
        (Fin 7 → GaloisField 2 1))),
        calS.card = 18 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn (GaloisField 2 1) 6 (ℙ (GaloisField 2 1)
            (Fin 7 → GaloisField 2 1))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn (GaloisField 3 1) 4 (ℙ (GaloisField 3 1)
        (Fin 5 → GaloisField 3 1))),
        calS.card = 10 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn (GaloisField 3 1) 4 (ℙ (GaloisField 3 1)
            (Fin 5 → GaloisField 3 1))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn (GaloisField 3 1) 6 (ℙ (GaloisField 3 1)
        (Fin 7 → GaloisField 3 1))),
        calS.card = 78 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn (GaloisField 3 1) 6 (ℙ (GaloisField 3 1)
            (Fin 7 → GaloisField 3 1))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn (GaloisField 2 2) 4 (ℙ (GaloisField 2 2)
        (Fin 5 → GaloisField 2 2))),
        calS.card = 3 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn (GaloisField 2 2) 4 (ℙ (GaloisField 2 2)
            (Fin 5 → GaloisField 2 2))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn (GaloisField 2 2) 6 (ℙ (GaloisField 2 2)
        (Fin 7 → GaloisField 2 2))),
        calS.card = 11 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn (GaloisField 2 2) 6 (ℙ (GaloisField 2 2)
            (Fin 7 → GaloisField 2 2))))) ∧
      (∃ calS : Finset (ProjectiveSpaceOn (GaloisField 5 1) 4 (ℙ (GaloisField 5 1)
        (Fin 5 → GaloisField 5 1))),
        calS.card = 7 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn (GaloisField 5 1) 4 (ℙ (GaloisField 5 1)
            (Fin 5 → GaloisField 5 1))))) :=
  exists_big_sets_pg_of_card
    (by rw [GaloisField.card 2 1 one_ne_zero, pow_one])
    (by rw [GaloisField.card 3 1 one_ne_zero, pow_one])
    (by rw [GaloisField.card 2 2 (by omega)]; norm_num)
    (by rw [GaloisField.card 5 1 one_ne_zero, pow_one])

end GaloisFieldBigSets

end Papers.arxiv_2403_12860

end
