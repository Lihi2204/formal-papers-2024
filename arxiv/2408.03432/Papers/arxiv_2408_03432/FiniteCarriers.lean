module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
   "Algebras and varieties where Sasaki operations form an adjoint pair",
   arXiv:2408.03432 (v1), https://arxiv.org/abs/2408.03432. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2408_03432.Defs

/-!
# Finite Algebraic Carriers for Examples and Counterexamples

This module defines the finite carrier types used in the concrete models and counterexamples of
Chajda and Länger, *Algebras and varieties where Sasaki operations form an adjoint pair*
(`arXiv:2408.03432v1`), together with their explicit `Fintype` and `Nontrivial` instances and the
algebraic operations of the 6-element non-associative orthomodular pseudoring `Ex45Elem`.

## Main declarations

- `Papers.arxiv_2408_03432.Fig1Elem`: 12-element complemented modular lattice `M_4 × 2` (Fig. 1).
- `Papers.arxiv_2408_03432.PentagonN5`: 5-element non-modular pentagon lattice `N_5` (Fig. 2).
- `Papers.arxiv_2408_03432.Fig3Elem`: 6-element non-lattice `λ`-lattice of Figure 3.
- `Papers.arxiv_2408_03432.Fig4Elem`: 10-element bounded poset with involution of Figure 4.
- `Papers.arxiv_2408_03432.Fig5Elem`: 10-element crown poset with involution of Figure 5.
- `Papers.arxiv_2408_03432.FanoPoint`, `Papers.arxiv_2408_03432.Fig6Elem`: 7-point Fano plane
  and 16-element Fano-plane `λ`-lattice of Figure 6.
- `Papers.arxiv_2408_03432.Fig7Elem`: 6-element non-lattice `λ`-lattice of Figure 7.
- `Papers.arxiv_2408_03432.Ex45Elem`,
  `Papers.arxiv_2408_03432.Ex45Elem.instOrthomodularPseudoring`,
  `Papers.arxiv_2408_03432.Ex45Elem.add_not_assoc`: 6-element non-associative
  orthomodular pseudoring from Example 4.5.

## Source correspondence

Corresponds to the finite structures of `main.tex`
(`arXiv:2408.03432v1`):

- Figure 1 (lines 141–204): `Fig1Elem`.
- Figure 2 (lines 362–417): `PentagonN5`.
- Figure 3 (lines 453–479, 619–667): `Fig3Elem`.
- Figure 4 (lines 523–577): `Fig4Elem`.
- Figure 5 (Example 3.4, lines 671–750): `Fig5Elem`.
- Figure 6 (Example 3.8, lines 803–886): `FanoPoint`, `Fig6Elem`.
- Figure 7 (Example 3.9, lines 892–964): `Fig7Elem`.
- Section 4 6-element orthomodular pseudoring (Example 4.5, lines 1076–1136): `Ex45Elem`,
  `Ex45Elem.instOrthomodularPseudoring`, `Ex45Elem.add_not_assoc`.
-/

@[expose] public section

namespace Papers.arxiv_2408_03432

/-- Carrier of the 12-element complemented modular lattice `L` of Figure 1 (`M_4 × 2`). -/
inductive Fig1Elem : Type | zero | a | b | c | d | e | f | g | h | i | j | one deriving DecidableEq
namespace Fig1Elem
/-- Explicit 12-element `Fintype` enumeration of `Fig1Elem`. -/
instance instFintype : Fintype Fig1Elem where
  elems := ⟨[zero, a, b, c, d, e, f, g, h, i, j, one], by decide⟩
  complete x := by cases x <;> decide
/-- `Fig1Elem` has at least two distinct elements. -/
instance instNontrivial : Nontrivial Fig1Elem := ⟨⟨zero, one, by decide⟩⟩
end Fig1Elem

/-- Carrier of the 5-element non-modular pentagon lattice `N_5` of Figure 2. -/
inductive PentagonN5 : Type | zero | a | b | c | one deriving DecidableEq
namespace PentagonN5
/-- Explicit 5-element `Fintype` enumeration of `PentagonN5`. -/
instance instFintype : Fintype PentagonN5 where
  elems := ⟨[zero, a, b, c, one], by decide⟩
  complete x := by cases x <;> decide
/-- `PentagonN5` has at least two distinct elements. -/
instance instNontrivial : Nontrivial PentagonN5 := ⟨⟨zero, one, by decide⟩⟩
end PentagonN5

/-- Carrier of the 6-element non-lattice `λ`-lattice of Figure 3 (`a ⊔ b = d`, `c ⊓ d = b`). -/
inductive Fig3Elem : Type | zero | a | b | c | d | one deriving DecidableEq
namespace Fig3Elem
/-- Explicit 6-element `Fintype` enumeration of `Fig3Elem`. -/
instance instFintype : Fintype Fig3Elem where
  elems := ⟨[zero, a, b, c, d, one], by decide⟩
  complete x := by cases x <;> decide
/-- `Fig3Elem` has at least two distinct elements. -/
instance instNontrivial : Nontrivial Fig3Elem := ⟨⟨zero, one, by decide⟩⟩
end Fig3Elem

/-- Carrier of the 10-element bounded poset with involution of Figure 4. -/
inductive Fig4Elem : Type
  | zero | a | b | c | d | aCompl | bCompl | cCompl | dCompl | one deriving DecidableEq
namespace Fig4Elem
/-- Explicit 10-element `Fintype` enumeration of `Fig4Elem`. -/
instance instFintype : Fintype Fig4Elem where
  elems := ⟨[zero, a, b, c, d, aCompl, bCompl, cCompl, dCompl, one], by decide⟩
  complete x := by cases x <;> decide
/-- `Fig4Elem` has at least two distinct elements. -/
instance instNontrivial : Nontrivial Fig4Elem := ⟨⟨zero, one, by decide⟩⟩
end Fig4Elem

/-- Carrier of the 10-element crown poset with involution of Figure 5. -/
inductive Fig5Elem : Type
  | zero | a | b | c | d | aCompl | bCompl | cCompl | dCompl | one deriving DecidableEq
namespace Fig5Elem
/-- Explicit 10-element `Fintype` enumeration of `Fig5Elem`. -/
instance instFintype : Fintype Fig5Elem where
  elems := ⟨[zero, a, b, c, d, aCompl, bCompl, cCompl, dCompl, one], by decide⟩
  complete x := by cases x <;> decide
/-- `Fig5Elem` has at least two distinct elements. -/
instance instNontrivial : Nontrivial Fig5Elem := ⟨⟨zero, one, by decide⟩⟩
end Fig5Elem

/-- The seven points `{a, b, c, d, e, f, g}` of the Fano plane of Figure 6. -/
inductive FanoPoint : Type | a | b | c | d | e | f | g deriving DecidableEq
namespace FanoPoint
/-- Explicit 7-element `Fintype` enumeration of `FanoPoint`. -/
instance instFintype : Fintype FanoPoint where
  elems := ⟨[a, b, c, d, e, f, g], by decide⟩
  complete p := by cases p <;> decide
/-- `FanoPoint` has at least two distinct points. -/
instance instNontrivial : Nontrivial FanoPoint := ⟨⟨a, b, by decide⟩⟩
end FanoPoint

/-- Carrier of the 16-element Fano-plane `λ`-lattice `B ∪ B' ∪ {0, 1}` associated with Figure 6. -/
inductive Fig6Elem : Type
  | bot | pt (p : FanoPoint) | co (p : FanoPoint) | top deriving DecidableEq
namespace Fig6Elem
/-- Explicit 16-element `Fintype` enumeration of `Fig6Elem`. -/
instance instFintype : Fintype Fig6Elem where
  elems := ⟨[bot, pt .a, pt .b, pt .c, pt .d, pt .e, pt .f, pt .g,
    co .a, co .b, co .c, co .d, co .e, co .f, co .g, top], by decide⟩
  complete x := by cases x with | bot | top => decide | pt p | co p => cases p <;> decide
/-- `Fig6Elem` has at least two distinct elements. -/
instance instNontrivial : Nontrivial Fig6Elem := ⟨⟨bot, top, by decide⟩⟩
end Fig6Elem

/-- Carrier of the 6-element non-lattice `λ`-lattice of Figure 7 (`a ⊔ b = 1`, `c ⊓ d = 0`) whose
Sasaki operations `(S2)` form an adjoint pair. -/
inductive Fig7Elem : Type | zero | a | b | c | d | one deriving DecidableEq
namespace Fig7Elem
/-- Explicit 6-element `Fintype` enumeration of `Fig7Elem`. -/
instance instFintype : Fintype Fig7Elem where
  elems := ⟨[zero, a, b, c, d, one], by decide⟩
  complete x := by cases x <;> decide
/-- `Fig7Elem` has at least two distinct elements. -/
instance instNontrivial : Nontrivial Fig7Elem := ⟨⟨zero, one, by decide⟩⟩
end Fig7Elem

/-- Carrier of the 6-element non-associative orthomodular pseudoring `{0, a, b, c, d, 1}` in
Section 4 (induced by the horizontal sum `MO_2`). -/
inductive Ex45Elem : Type | zero | a | b | c | d | one deriving DecidableEq
namespace Ex45Elem
/-- Explicit 6-element `Fintype` enumeration of `Ex45Elem`. -/
instance instFintype : Fintype Ex45Elem where
  elems := ⟨[zero, a, b, c, d, one], by decide⟩
  complete x := by cases x <;> decide
/-- `Ex45Elem` has at least two distinct elements. -/
instance instNontrivial : Nontrivial Ex45Elem := ⟨⟨zero, one, by decide⟩⟩
/-- Zero element `0` of `Ex45Elem`. -/
instance instZero : Zero Ex45Elem := ⟨zero⟩
/-- Unit element `1` of `Ex45Elem`. -/
instance instOne : One Ex45Elem := ⟨one⟩

/-- Binary addition on `Ex45Elem` given by the symmetric-difference operation table of Section 4. -/
instance instAdd : Add Ex45Elem where
  add
    | zero, y => y | x, zero => x
    | a, a | b, b | c, c | d, d | one, one => zero
    | a, c | c, a | b, d | d, b => one
    | a, one | one, a => c | b, one | one, b => d
    | c, one | one, c => a | d, one | one, d => b
    | a, b | b, a | a, d | d, a | b, c | c, b | c, d | d, c => zero

/-- Binary multiplication on `Ex45Elem` given by the `MO_2` meet table of Section 4. -/
instance instMul : Mul Ex45Elem where
  mul
    | zero, _ | _, zero => zero | one, y => y | x, one => x
    | a, a => a | b, b => b | c, c => c | d, d => d
    | a, b | a, c | a, d | b, a | b, c | b, d | c, a | c, b | c, d | d, a | d, b | d, c => zero

/-- Unary complementation `x'` on `Ex45Elem` (`0 ↔ 1`, `a ↔ c`, `b ↔ d`). -/
instance instCompl : Compl Ex45Elem where
  compl | zero => one | a => c | b => d | c => a | d => b | one => zero

lemma zero_def : (0 : Ex45Elem) = zero := rfl
lemma one_def : (1 : Ex45Elem) = one := rfl
@[simp, grind =] lemma compl_eq_one_add (x : Ex45Elem) : xᶜ = 1 + x := by cases x <;> rfl

/-- The 6-element algebra `Ex45Elem` forms an `OrthomodularPseudoring`. -/
instance instOrthomodularPseudoring : OrthomodularPseudoring Ex45Elem where
  add_comm x y := by cases x <;> cases y <;> rfl
  add_zero x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_idem x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  add_self x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl
  add_one_add x y := by cases x <;> cases y <;> rfl
  one_add_mul_mul x y := by cases x <;> cases y <;> rfl
  one_add_mul_one_add_mul x y := by cases x <;> cases y <;> rfl
  deMorgan_add x y := by cases x <;> cases y <;> rfl
  orthomodular_add x y := by cases x <;> cases y <;> rfl

/-- Addition on `Ex45Elem` is not associative (`(a + b) + c = c ≠ a = a + (b + c)`). -/
theorem add_not_assoc : ((a : Ex45Elem) + b) + c ≠ a + (b + c) := by decide
end Ex45Elem

end Papers.arxiv_2408_03432
