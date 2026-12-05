module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiyu Zhang, Yiwen Shi, Dajun Liu, Li Wang,
   Jiaqun Wei, "Quotients of extriangulated categories induced by selforthogonal subcategories",
   arXiv:2408.14098, https://arxiv.org/abs/2408.14098. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14098/README.md.
-/

public import Papers.arxiv_2408_14098.LeftQuotientEquiv
public import Papers.arxiv_2408_14098.RightQuotientEquiv

/-!
# Main Theorem (`Theorem 1.1`) of `arXiv:2408.14098`

This module formalizes Theorem 1.1 (`\label{Th0}`, `lines 129--135`) of Peiyu Zhang, Yiwen Shi,
Dajun Liu, Li Wang, and Jiaqun Wei, *Quotients of extriangulated categories induced by
selforthogonal subcategories* (`arXiv:2408.14098`), proved under standard Lean axioms.

## Source correspondence

Corresponds to Theorem 1.1 (`\label{Th0}`, `lines 129--135`) of
`main.tex` (`arXiv:2408.14098`):

- `Papers.arxiv_2408_14098.main_theorem_left`: Theorem 1.1(1)
  (`X^U_L / [X] ≃ mod (X / [U])`, using the repaired `U`-coexact definition of `X^U_L`).
- `Papers.arxiv_2408_14098.main_theorem_right`: Theorem 1.1(2)
  (`X^R_V / [Ω⁻¹_V X] ≃ mod (X / [V])`, using the repaired `V`-coexact and `V`-exact definition
  of `X^R_V`).
- `Papers.arxiv_2408_14098.main_theorem`: Combined Theorem 1.1(1)–(2).

Note: while the standing prose in the source assumes `(C, E)` has enough projective objects and
enough injective objects, Theorem 1.1(1) uses only `HasEnoughInjectives S` and Theorem 1.1(2) uses
neither; both standing assumptions hold jointly on non-degenerate examples (see
`standing_hypotheses_nonvacuous`).
-/

namespace Papers.arxiv_2408_14098

open CategoryTheory CategoryTheory.Extriangulated CategoryTheory.Limits

universe w v u

public section

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

/-- **Theorem 1.1(1) (`\label{Th0}`, `line 132`)**: for a selforthogonal subcategory `X` and a
strongly contravariantly finite subcategory `U ≤ X`, the functor
`𝔽 : X^U_L / [X] ⥤ mod (X / [U])` is an equivalence of categories. -/
theorem main_theorem_left {S : ExtriangulatedStructure.{w} C}
    {U X : ObjectProperty C} (hX : IsSelforthogonal S X) (hUX : U ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts] [X.ContainsZero] [X.IsClosedUnderBinaryProducts]
    (hU : IsStronglyContravariantlyFiniteIn S U X)
    (hInj : HasEnoughInjectives S) :
    (leftExtFunctorF S hX hUX).IsEquivalence :=
  isEquivalence_leftExtFunctorF hX hUX hU hInj

/-- **Theorem 1.1(2) (`\label{Th0}`, `line 134`)**: for a selforthogonal subcategory `X` and a
strongly covariantly finite subcategory `V ≤ X`, the functor
`𝔾 : X^R_V / [Ω⁻¹_V X] ⥤ mod (X / [V])` is an equivalence of categories. -/
theorem main_theorem_right {S : ExtriangulatedStructure.{w} C}
    {V X : ObjectProperty C} (hX : IsSelforthogonal S X) (hVX : V ≤ X)
    [V.Nonempty] [V.IsClosedUnderBinaryProducts] [X.IsClosedUnderBinaryProducts]
    (hV : IsStronglyCovariantlyFiniteIn S V X) :
    (rightHomFunctorG S V X hX hVX).IsEquivalence :=
  isEquivalence_rightHomFunctorG hX hVX hV

/-- **Theorem 1.1 (`\label{Th0}`, `lines 129--135`)**: combined statement of Theorem 1.1(1)–(2),
establishing that `𝔽 : X^U_L / [X] ⥤ mod (X / [U])` and
`𝔾 : X^R_V / [Ω⁻¹_V X] ⥤ mod (X / [V])` are equivalences of categories. -/
theorem main_theorem {S : ExtriangulatedStructure.{w} C}
    {U V X : ObjectProperty C} (hX : IsSelforthogonal S X)
    (hUX : U ≤ X) (hVX : V ≤ X)
    [U.Nonempty] [U.IsClosedUnderBinaryProducts]
    [V.Nonempty] [V.IsClosedUnderBinaryProducts]
    [X.ContainsZero] [X.IsClosedUnderBinaryProducts]
    (hU : IsStronglyContravariantlyFiniteIn S U X)
    (hV : IsStronglyCovariantlyFiniteIn S V X)
    (hInj : HasEnoughInjectives S) :
    (leftExtFunctorF S hX hUX).IsEquivalence ∧
      (rightHomFunctorG S V X hX hVX).IsEquivalence :=
  ⟨main_theorem_left hX hUX hU hInj, main_theorem_right hX hVX hV⟩

end

end Papers.arxiv_2408_14098
