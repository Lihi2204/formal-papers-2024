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

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import Papers.arxiv_2408_03432.Defs
public import Papers.arxiv_2408_03432.FiniteCarriers

/-!
# Ordered Semirings with a Unary Operation and Orthomodular Pseudorings

This module formalizes Section 4 (*Ordered semirings and ring-like structures*) of Chajda and
Länger, *Algebras and varieties where Sasaki operations form an adjoint pair*
(`arXiv:2408.03432v1`).

We establish sufficient conditions `(3)`–`(6)` under which the semiring Sasaki operations `(S3)`
satisfy `(A1)`, `(A2)`, and adjointness on an ordered commutative semiring with a unary operation
(`OrderedUnarySemiring`), verify that every Boolean ring satisfies `(3)`–`(6)` under `xᶜ = x + 1`
and `x ≤ y ↔ x * y = x` (with concrete non-degenerate instantiations on `AsBoolRing (Bool × Bool)`
and `AsBoolRing (Set ℕ)`), construct the mutually inverse translations between orthomodular
lattices (`ComplOrthomodularLattice`) and Chajda's orthomodular pseudorings
(`OrthomodularPseudoring`) packaged as an explicit bijection `equivComplOrthomodularLattice`,
verify the 6-element `MO_2` pseudoring Sasaki tables `(S4)` on `Ex45Elem`, and prove that the
pseudoring Sasaki operations `(S4)` form an adjoint pair on every orthomodular pseudoring (with
concrete finite and Hilbert-subspace instantiations).

## Main declarations

- `Papers.arxiv_2408_03432.OrderedUnarySemiring.condA1_sasaki_of_cond3_cond4`,
  `Papers.arxiv_2408_03432.OrderedUnarySemiring.condA2_sasaki_of_cond5_cond6`,
  `Papers.arxiv_2408_03432.OrderedUnarySemiring.isAdjointPair_sasaki_of_cond3_to_cond6`:
  conditions `(3)`–`(6)` yield `(A1)`, `(A2)`, and adjointness of the semiring Sasaki operations
  `(S3)`.
- `Papers.arxiv_2408_03432.OrderedUnarySemiring.booleanRing_cond3`–`booleanRing_cond6`,
  `Papers.arxiv_2408_03432.OrderedUnarySemiring.booleanRing_isAdjointPair_sasaki`,
  `Papers.arxiv_2408_03432.OrderedUnarySemiring.asBoolRing_isAdjointPair_sasaki`,
  `Papers.arxiv_2408_03432.OrderedUnarySemiring.asBoolRing_boolProd_isAdjointPair_sasaki`,
  `Papers.arxiv_2408_03432.OrderedUnarySemiring.asBoolRing_setNat_isAdjointPair_sasaki`: every
  Boolean ring satisfies `(3)`–`(6)` and has adjoint Sasaki operations `(S3)`.
- `Papers.arxiv_2408_03432.OrthomodularPseudoring.ofComplOrthomodularLattice`,
  `Papers.arxiv_2408_03432.OrthomodularPseudoring.toComplOrthomodularLattice`,
  `Papers.arxiv_2408_03432.OrthomodularPseudoring.complOrthomodularLattice_ext`,
  `Papers.arxiv_2408_03432.OrthomodularPseudoring.equivComplOrthomodularLattice`: one-to-one
  correspondence between orthomodular lattices and orthomodular pseudorings.
- `Papers.arxiv_2408_03432.OrthomodularPseudoring.sasakiMul_eq_lattice_sasakiMul`,
  `Papers.arxiv_2408_03432.OrthomodularPseudoring.sasakiImp_eq_lattice_sasakiImp`: agreement of
  pseudoring Sasaki operations `(S4)` with lattice Sasaki operations `(S1)`.
- `Papers.arxiv_2408_03432.Ex45Elem.sasakiMul_table`,
  `Papers.arxiv_2408_03432.Ex45Elem.sasakiImp_table`,
  `Papers.arxiv_2408_03432.Ex45Elem.not_distrib_toComplOrthomodularLattice`,
  `Papers.arxiv_2408_03432.Ex45Elem.toComplOrthomodularLattice_compl`: explicit Sasaki `(S4)`
  tables and non-distributivity of the 6-element orthomodular pseudoring `Ex45Elem`.
- `Papers.arxiv_2408_03432.OrthomodularPseudoring.isAdjointPair_sasaki`,
  `Papers.arxiv_2408_03432.Ex45Elem.isAdjointPair_sasaki`,
  `Papers.arxiv_2408_03432.OrthomodularPseudoring.hilbertSubspacePseudoring_isAdjointPair_sasaki`:
  adjointness of Sasaki operations `(S4)` in every orthomodular pseudoring and concrete models.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2408.03432v1`):

- `\label{th1}`: `OrderedUnarySemiring.condA1_sasaki_of_cond3_cond4`,
  `OrderedUnarySemiring.condA2_sasaki_of_cond5_cond6`,
  `OrderedUnarySemiring.isAdjointPair_sasaki_of_cond3_to_cond6`.
- Section 4 Boolean ring example (lines 1023–1034): `OrderedUnarySemiring.booleanRing_cond3`,
  `OrderedUnarySemiring.booleanRing_cond4`, `OrderedUnarySemiring.booleanRing_cond5`,
  `OrderedUnarySemiring.booleanRing_cond6`, `OrderedUnarySemiring.booleanRing_isAdjointPair_sasaki`,
  `OrderedUnarySemiring.asBoolRing_isAdjointPair_sasaki`,
  `OrderedUnarySemiring.asBoolRing_boolProd_isAdjointPair_sasaki`,
  `OrderedUnarySemiring.asBoolRing_boolProd_nondegenerate`,
  `OrderedUnarySemiring.asBoolRing_setNat_isAdjointPair_sasaki`.
- `\label{th2}`: `OrthomodularPseudoring.ofComplOrthomodularLattice`,
  `OrthomodularPseudoring.toComplOrthomodularLattice`,
  `OrthomodularPseudoring.complOrthomodularLattice_ext`,
  `OrthomodularPseudoring.toComplOrthomodularLattice_ofComplOrthomodularLattice`,
  `OrthomodularPseudoring.ofComplOrthomodularLattice_toComplOrthomodularLattice`,
  `OrthomodularPseudoring.equivComplOrthomodularLattice`.
- Section 4 Sasaki translation `(S4)` and 6-element example (lines 1070–1136):
  `OrthomodularPseudoring.sasakiMul_eq_lattice_sasakiMul`,
  `OrthomodularPseudoring.sasakiImp_eq_lattice_sasakiImp`,
  `Ex45Elem.toComplOrthomodularLattice_compl`,
  `Ex45Elem.not_distrib_toComplOrthomodularLattice`,
  `Ex45Elem.sasakiMul_table`, `Ex45Elem.sasakiImp_table`.
- Section 4 pseudoring adjointness theorem (lines 1140–1142):
  `OrthomodularPseudoring.isAdjointPair_sasaki`, `Ex45Elem.isAdjointPair_sasaki`,
  `OrthomodularPseudoring.hilbertSubspacePseudoring_isAdjointPair_sasaki`,
  `OrthomodularPseudoring.hilbertSubspacePseudoring_isAdjointPair_inclusion`,
  `OrthomodularPseudoring.hilbertSubspacePseudoring_not_distrib`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_03432

/-! ### Ordered Semirings with a Unary Operation and Boolean Rings -/

namespace OrderedUnarySemiring

section Adjointness
variable {S : Type*} [OrderedUnarySemiring S]

/-- In an ordered commutative semiring `S` with unary operation `ᶜ`, if `S` satisfies condition
`(3)` (`x ≤ yᶜ + x * y * y`) and condition `(4)` (`x ≤ y → zᶜ + z * x ≤ zᶜ + z * y`), then the
Sasaki operations `(S3)` satisfy condition `(A1)` (`sasakiMul a b ≤ c → a ≤ sasakiImp b c`). -/
theorem condA1_sasaki_of_cond3_cond4 (h3 : Cond3 S) (h4 : Cond4 S) :
    CondA1 (sasakiMul (S := S)) sasakiImp := by
  rw [cond3_iff] at h3
  rw [cond4_iff] at h4
  rw [condA1_iff]
  intro a b c hab
  calc a
    _ ≤ bᶜ + a * b * b := h3 a b
    _ = bᶜ + b * sasakiMul a b := by rw [sasakiMul_eq_mul, mul_comm (a * b) b]
    _ ≤ bᶜ + b * c := h4 (sasakiMul a b) c b hab
    _ = sasakiImp b c := (sasakiImp_def b c).symm

/-- In an ordered commutative semiring `S` with unary operation `ᶜ`, if `S` satisfies condition
`(5)` (`x ≤ y → x * z ≤ y * z`) and condition `(6)` (`x * y ≤ x`), then the Sasaki operations
`(S3)` satisfy condition `(A2)` (`a ≤ sasakiImp b c → sasakiMul a b ≤ c`). -/
theorem condA2_sasaki_of_cond5_cond6 (h5 : Cond5 S) (h6 : Cond6 S) :
    CondA2 (sasakiMul (S := S)) sasakiImp := by
  rw [cond5_iff] at h5
  rw [cond6_iff] at h6
  rw [condA2_iff]
  intro a b c hab
  calc sasakiMul a b
    _ = a * b := sasakiMul_eq_mul a b
    _ ≤ sasakiImp b c * b := h5 a (sasakiImp b c) b hab
    _ = c * (b * b) := by
      rw [sasakiImp_def, add_mul, compl_mul_self, zero_add, mul_comm b c, mul_assoc]
    _ ≤ c := h6 c (b * b)

/-- In an ordered commutative semiring `S` with unary operation `ᶜ`, if `S` satisfies conditions
`(3)`, `(4)`, `(5)`, and `(6)`, then the Sasaki operations `(S3)` form an adjoint pair. -/
theorem isAdjointPair_sasaki_of_cond3_to_cond6
    (h3 : Cond3 S) (h4 : Cond4 S) (h5 : Cond5 S) (h6 : Cond6 S) :
    IsAdjointPair (sasakiMul (S := S)) sasakiImp :=
  isAdjointPair_iff.mpr ⟨condA1_sasaki_of_cond3_cond4 h3 h4, condA2_sasaki_of_cond5_cond6 h5 h6⟩

end Adjointness

section BooleanRingExample
attribute [local instance] OrderedUnarySemiring.ofBooleanRing

/-- Every Boolean ring `R`, viewed as an `OrderedUnarySemiring` via `xᶜ = x + 1` and
`x ≤ y ↔ x * y = x`, satisfies condition `(3)` (`a ≤ bᶜ + a * b * b`). -/
theorem booleanRing_cond3 (R : Type*) [BooleanRing R] : Cond3 R := by
  rw [cond3_iff]
  intro a b
  rw [ofBooleanRing_le_iff, ofBooleanRing_compl]
  calc a * ((b + 1) + a * b * b)
    _ = a * (b + 1) + a * (a * b * b) := mul_add a (b + 1) (a * b * b)
    _ = a * b + a + (a * a) * (b * b) := by
      rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, mul_assoc (a * a) b b]
    _ = a + (a * b + a * b) := by
      rw [BooleanRing.mul_self a, BooleanRing.mul_self b, add_comm (a * b) a, add_assoc]
    _ = a := by rw [BooleanRing.add_self, add_zero]

/-- Every Boolean ring `R`, viewed as an `OrderedUnarySemiring` via `xᶜ = x + 1` and
`x ≤ y ↔ x * y = x`, satisfies condition `(4)` (`a ≤ b → cᶜ + c * a ≤ cᶜ + c * b`). -/
theorem booleanRing_cond4 (R : Type*) [BooleanRing R] : Cond4 R := by
  rw [cond4_iff]
  intro a b c hab
  rw [ofBooleanRing_le_iff] at hab ⊢
  rw [ofBooleanRing_compl]
  have hc0 : (c + 1) * c = 0 := by
    rw [add_mul, one_mul, BooleanRing.mul_self, BooleanRing.add_self]
  have h0c : c * (c + 1) = 0 := by rw [mul_comm, hc0]
  have hub : (c + 1) * (c * b) = 0 := by rw [← mul_assoc, hc0, zero_mul]
  have hau : c * a * (c + 1) = 0 := by rw [mul_right_comm, h0c, zero_mul]
  have habc : c * a * (c * b) = c * a := by
    calc c * a * (c * b)
      _ = (c * c) * (a * b) := by rw [← mul_assoc, mul_right_comm c a c, mul_assoc]
      _ = c * a := by rw [BooleanRing.mul_self, hab]
  calc ((c + 1) + c * a) * ((c + 1) + c * b)
    _ = ((c + 1) * (c + 1) + (c + 1) * (c * b)) + (c * a * (c + 1) + c * a * (c * b)) := by
      rw [add_mul, mul_add (c + 1) (c + 1) (c * b), mul_add (c * a) (c + 1) (c * b)]
    _ = (c + 1) + c * a := by
      rw [BooleanRing.mul_self (c + 1), hub, hau, habc, add_zero, zero_add]

/-- Every Boolean ring `R`, viewed as an `OrderedUnarySemiring` via `xᶜ = x + 1` and
`x ≤ y ↔ x * y = x`, satisfies condition `(5)` (`a ≤ b → a * c ≤ b * c`). -/
theorem booleanRing_cond5 (R : Type*) [BooleanRing R] : Cond5 R := by
  rw [cond5_iff]
  intro a b c hab
  rw [ofBooleanRing_le_iff] at hab ⊢
  calc a * c * (b * c)
    _ = a * b * (c * c) := by rw [← mul_assoc, mul_right_comm a c b, mul_assoc]
    _ = a * c := by rw [hab, BooleanRing.mul_self]

/-- Every Boolean ring `R`, viewed as an `OrderedUnarySemiring` via `xᶜ = x + 1` and
`x ≤ y ↔ x * y = x`, satisfies condition `(6)` (`a * b ≤ a`). -/
theorem booleanRing_cond6 (R : Type*) [BooleanRing R] : Cond6 R := by
  rw [cond6_iff]
  intro a b
  rw [ofBooleanRing_le_iff, mul_right_comm, BooleanRing.mul_self]

/-- For every Boolean ring `R` equipped with `OrderedUnarySemiring.ofBooleanRing R`, the Sasaki
operations `(S3)` form an adjoint pair. -/
theorem booleanRing_isAdjointPair_sasaki (R : Type*) [BooleanRing R] :
    IsAdjointPair (sasakiMul (S := R)) sasakiImp :=
  isAdjointPair_sasaki_of_cond3_to_cond6 (booleanRing_cond3 R) (booleanRing_cond4 R)
    (booleanRing_cond5 R) (booleanRing_cond6 R)

end BooleanRingExample

/-- For every Boolean algebra `α`, the canonical `OrderedUnarySemiring` structure on `AsBoolRing α`
makes the Sasaki operations `(S3)` an adjoint pair. -/
theorem asBoolRing_isAdjointPair_sasaki (α : Type*) [BooleanAlgebra α] :
    IsAdjointPair (sasakiMul (S := AsBoolRing α)) sasakiImp :=
  booleanRing_isAdjointPair_sasaki (AsBoolRing α)

/-- Concrete non-degenerate finite Boolean-ring instantiation on `AsBoolRing (Bool × Bool)`: the
Sasaki operations `(S3)` form an adjoint pair. -/
theorem asBoolRing_boolProd_isAdjointPair_sasaki :
    IsAdjointPair (sasakiMul (S := AsBoolRing (Bool × Bool))) sasakiImp :=
  asBoolRing_isAdjointPair_sasaki (Bool × Bool)

/-- The 4-element Boolean ring `AsBoolRing (Bool × Bool)` has incomparable elements on which
`sasakiMul` and `sasakiImp` act non-trivially. -/
theorem asBoolRing_boolProd_nondegenerate :
    ∃ x y : AsBoolRing (Bool × Bool),
      ¬ x ≤ y ∧ ¬ y ≤ x ∧ sasakiMul x y ≠ x ∧ sasakiImp x y ≠ 1 := by
  refine ⟨toBoolRing (true, false), toBoolRing (false, true), ?_, ?_, ?_, ?_⟩
  · rw [le_asBoolRing_iff]
    intro h
    have hf := congrArg (Prod.fst ∘ ofBoolRing) h
    revert hf; decide
  · rw [le_asBoolRing_iff]
    intro h
    have hs := congrArg (Prod.snd ∘ ofBoolRing) h
    revert hs; decide
  · rw [sasakiMul_eq_mul]
    intro h
    have hf := congrArg (Prod.fst ∘ ofBoolRing) h
    revert hf; decide
  · rw [sasakiImp_def, compl_asBoolRing]
    intro h
    have hf := congrArg (Prod.fst ∘ ofBoolRing) h
    revert hf; decide

/-- Concrete infinite Boolean-ring instantiation on `AsBoolRing (Set ℕ)`: the Sasaki operations
`(S3)` form an adjoint pair. -/
theorem asBoolRing_setNat_isAdjointPair_sasaki :
    IsAdjointPair (sasakiMul (S := AsBoolRing (Set ℕ))) sasakiImp :=
  asBoolRing_isAdjointPair_sasaki (Set ℕ)

end OrderedUnarySemiring

/-! ### Orthomodular Pseudorings and One-to-One Correspondence with Orthomodular Lattices -/

namespace OrthomodularPseudoring

section FromOrthomodularLattice

private lemma symmDiff_top_right {L : Type*} [Ortholattice L] (x : L) :
    (x ⊓ (⊤ : L)ᶜ) ⊔ (xᶜ ⊓ ⊤) = xᶜ := by
  rw [Ortholattice.compl_top, inf_bot_eq, inf_top_eq, bot_sup_eq]

private lemma symmDiff_top_left {L : Type*} [Ortholattice L] (x : L) :
    ((⊤ : L) ⊓ xᶜ) ⊔ ((⊤ : L)ᶜ ⊓ x) = xᶜ := by
  rw [Ortholattice.compl_top, top_inf_eq, bot_inf_eq, sup_bot_eq]

private lemma symmDiff_of_le {L : Type*} [Ortholattice L] {x u : L} (hux : u ≤ x) :
    (x ⊓ uᶜ) ⊔ (xᶜ ⊓ u) = x ⊓ uᶜ := by
  have hbot : xᶜ ⊓ u = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left xᶜ hux).trans (Ortholattice.compl_inf_eq_bot x).le)
  rw [hbot, sup_bot_eq]

/-- Every orthomodular lattice `L` induces an `OrthomodularPseudoring` structure on `L` with
symmetric difference `x + y = (x ⊓ yᶜ) ⊔ (xᶜ ⊓ y)`, meet `x * y = x ⊓ y`, `0 = ⊥`, and `1 = ⊤`. -/
@[instance_reducible]
def ofComplOrthomodularLattice (L : Type*) [ComplOrthomodularLattice L] :
    OrthomodularPseudoring L where
  add x y := (x ⊓ yᶜ) ⊔ (xᶜ ⊓ y)
  mul x y := x ⊓ y
  zero := ⊥
  one := ⊤
  add_comm x y := by
    change (x ⊓ yᶜ) ⊔ (xᶜ ⊓ y) = (y ⊓ xᶜ) ⊔ (yᶜ ⊓ x)
    rw [sup_comm, inf_comm x yᶜ, inf_comm xᶜ y]
  add_zero x := by
    change (x ⊓ (⊥ : L)ᶜ) ⊔ (xᶜ ⊓ ⊥) = x
    rw [Ortholattice.compl_bot, inf_top_eq, inf_bot_eq, sup_bot_eq]
  mul_comm x y := by exact inf_comm x y
  mul_assoc x y z := by exact inf_assoc x y z
  mul_idem x := by exact inf_idem x
  mul_one x := by exact inf_top_eq x
  add_self x := by
    change (x ⊓ xᶜ) ⊔ (xᶜ ⊓ x) = ⊥
    rw [Ortholattice.inf_compl_eq_bot, Ortholattice.compl_inf_eq_bot, sup_idem]
  mul_zero x := by exact inf_bot_eq x
  add_one_add x y := by
    change (((x ⊓ (⊤ : L)ᶜ) ⊔ (xᶜ ⊓ ⊤)) ⊓ yᶜ) ⊔ (((x ⊓ (⊤ : L)ᶜ) ⊔ (xᶜ ⊓ ⊤))ᶜ ⊓ y) =
      (x ⊓ (((⊤ : L) ⊓ yᶜ) ⊔ ((⊤ : L)ᶜ ⊓ y))ᶜ) ⊔ (xᶜ ⊓ (((⊤ : L) ⊓ yᶜ) ⊔ ((⊤ : L)ᶜ ⊓ y)))
    rw [symmDiff_top_right x, symmDiff_top_left y, Ortholattice.compl_compl,
      Ortholattice.compl_compl, sup_comm]
  one_add_mul_mul x y := by
    change (((⊤ : L) ⊓ (x ⊓ y)ᶜ) ⊔ ((⊤ : L)ᶜ ⊓ (x ⊓ y))) ⊓ x =
      (x ⊓ (x ⊓ y ⊓ x)ᶜ) ⊔ (xᶜ ⊓ (x ⊓ y ⊓ x))
    have hux : x ⊓ y ≤ x := inf_le_left
    have hmul : x ⊓ y ⊓ x = x ⊓ y := inf_eq_left.mpr hux
    rw [symmDiff_top_left (x ⊓ y), hmul, symmDiff_of_le hux, inf_comm]
  one_add_mul_one_add_mul x y := by
    change (((⊤ : L) ⊓ xᶜ) ⊔ ((⊤ : L)ᶜ ⊓ x)) ⊓ (((⊤ : L) ⊓ (x ⊓ y)ᶜ) ⊔ ((⊤ : L)ᶜ ⊓ (x ⊓ y))) =
      ((⊤ : L) ⊓ xᶜ) ⊔ ((⊤ : L)ᶜ ⊓ x)
    rw [symmDiff_top_left x, symmDiff_top_left (x ⊓ y)]
    exact inf_eq_left.mpr (Ortholattice.compl_anti inf_le_left)
  deMorgan_add x y := by
    change (((⊤ : L) ⊓ (x ⊓ (((⊤ : L) ⊓ yᶜ) ⊔ ((⊤ : L)ᶜ ⊓ y)))ᶜ) ⊔
        ((⊤ : L)ᶜ ⊓ (x ⊓ (((⊤ : L) ⊓ yᶜ) ⊔ ((⊤ : L)ᶜ ⊓ y))))) ⊓
      (((⊤ : L) ⊓ (y ⊓ (((⊤ : L) ⊓ xᶜ) ⊔ ((⊤ : L)ᶜ ⊓ x)))ᶜ) ⊔
        ((⊤ : L)ᶜ ⊓ (y ⊓ (((⊤ : L) ⊓ xᶜ) ⊔ ((⊤ : L)ᶜ ⊓ x))))) =
      ((⊤ : L) ⊓ ((x ⊓ yᶜ) ⊔ (xᶜ ⊓ y))ᶜ) ⊔ ((⊤ : L)ᶜ ⊓ ((x ⊓ yᶜ) ⊔ (xᶜ ⊓ y)))
    rw [symmDiff_top_left y, symmDiff_top_left x, symmDiff_top_left (x ⊓ yᶜ),
      symmDiff_top_left (y ⊓ xᶜ), symmDiff_top_left ((x ⊓ yᶜ) ⊔ (xᶜ ⊓ y)),
      inf_comm y xᶜ, Ortholattice.compl_sup]
  orthomodular_add x y := by
    change (((x ⊓ (x ⊓ y)ᶜ) ⊔ (xᶜ ⊓ (x ⊓ y))) ⊓ (x ⊓ y)ᶜ) ⊔
        (((x ⊓ (x ⊓ y)ᶜ) ⊔ (xᶜ ⊓ (x ⊓ y)))ᶜ ⊓ (x ⊓ y)) = x
    have hux : x ⊓ y ≤ x := inf_le_left
    rw [symmDiff_of_le hux]
    have h1 : x ⊓ (x ⊓ y)ᶜ ⊓ (x ⊓ y)ᶜ = x ⊓ (x ⊓ y)ᶜ := by rw [inf_assoc, inf_idem]
    have h2 : (x ⊓ (x ⊓ y)ᶜ)ᶜ ⊓ (x ⊓ y) = x ⊓ y := by
      rw [Ortholattice.compl_inf, Ortholattice.compl_compl]
      exact inf_eq_right.mpr le_sup_right
    rw [h1, h2, sup_comm]
    exact (ComplOrthomodularLattice.orthomodular hux).symm

scoped[ComplOrthomodularLatticePseudoring] attribute [instance]
  Papers.arxiv_2408_03432.OrthomodularPseudoring.ofComplOrthomodularLattice

lemma ofComplOrthomodularLattice_add_def {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @Add.add L (ofComplOrthomodularLattice L).toAdd x y = (x ⊓ yᶜ) ⊔ (xᶜ ⊓ y) := rfl
lemma ofComplOrthomodularLattice_mul_def {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @Mul.mul L (ofComplOrthomodularLattice L).toMul x y = x ⊓ y := rfl
lemma ofComplOrthomodularLattice_zero_def (L : Type*) [ComplOrthomodularLattice L] :
    @Zero.zero L (ofComplOrthomodularLattice L).toZero = ⊥ := rfl
lemma ofComplOrthomodularLattice_one_def (L : Type*) [ComplOrthomodularLattice L] :
    @One.one L (ofComplOrthomodularLattice L).toOne = ⊤ := rfl

section OfComplEval
open scoped ComplOrthomodularLatticePseudoring
variable {L : Type*} [ComplOrthomodularLattice L]

@[simp, grind =] lemma ofComplOrthomodularLattice_add (x y : L) : x + y = (x ⊓ yᶜ) ⊔ (xᶜ ⊓ y) := rfl
@[simp, grind =] lemma ofComplOrthomodularLattice_mul (x y : L) : x * y = x ⊓ y := rfl
@[simp, grind =] lemma ofComplOrthomodularLattice_zero : (0 : L) = ⊥ := rfl
@[simp, grind =] lemma ofComplOrthomodularLattice_one : (1 : L) = ⊤ := rfl

/-- On `ofComplOrthomodularLattice L`, the induced pseudoring partial order `x * y = x` coincides
with the underlying lattice order `x ≤ y`. -/
theorem ofComplOrthomodularLattice_le_iff {x y : L} :
    @LE.le L (toPartialOrder L).toLE x y ↔ x ≤ y := by
  rw [le_iff_mul_eq, ofComplOrthomodularLattice_mul, inf_eq_left]

end OfComplEval

end FromOrthomodularLattice

section ToOrthomodularLattice

section Helpers
open scoped OrthomodularPseudoringOrder
variable {R : Type*} [OrthomodularPseudoring R]

private lemma mul_le_left (x y : R) : x * y ≤ x := by
  rw [le_iff_mul_eq, mul_comm x y, mul_assoc, mul_idem, mul_comm]

private lemma mul_le_right (x y : R) : x * y ≤ y := by
  rw [le_iff_mul_eq, mul_assoc, mul_idem]

private lemma le_mul_iff {x y z : R} : x ≤ y * z ↔ x ≤ y ∧ x ≤ z := by
  rw [le_iff_mul_eq, le_iff_mul_eq, le_iff_mul_eq]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hxy, hxz⟩ ↦ by rw [← mul_assoc, hxy, hxz]⟩
  · calc x * y
      _ = x * (y * z) * y := by rw [h]
      _ = x * (z * (y * y)) := by rw [mul_assoc, mul_comm y z, mul_assoc]
      _ = x * (y * z) := by rw [mul_idem, mul_comm z y]
      _ = x := h
  · calc x * z
      _ = x * (y * z) * z := by rw [h]
      _ = x * (y * (z * z)) := by rw [mul_assoc, mul_assoc]
      _ = x * (y * z) := by rw [mul_idem]
      _ = x := h

private lemma one_add_anti {x y : R} (hxy : x ≤ y) : 1 + y ≤ 1 + x := by
  rw [le_iff_mul_eq] at hxy ⊢
  have hyx : y * x = x := by rw [mul_comm, hxy]
  rw [← hyx, one_add_mul_one_add_mul]

private lemma one_add_le_one_add_iff {x y : R} : 1 + x ≤ 1 + y ↔ y ≤ x :=
  ⟨fun h ↦ by simpa only [one_add_one_add] using one_add_anti h, one_add_anti⟩

end Helpers

/-- In any `OrthomodularPseudoring`, addition is recovered from `1 + ·` and `*` via
`x + y = 1 + (1 + x * (1 + y)) * (1 + (1 + x) * y)`. -/
theorem add_eq_symmDiff {R : Type*} [OrthomodularPseudoring R] (x y : R) :
    x + y = 1 + (1 + x * (1 + y)) * (1 + (1 + x) * y) := by
  rw [mul_comm (1 + x) y, deMorgan_add, one_add_one_add]

/-- Every `OrthomodularPseudoring` `R` induces a `ComplOrthomodularLattice` structure on `R` with
`x ≤ y ↔ x * y = x`, `x ⊔ y = 1 + (1 + x) * (1 + y)`, `x ⊓ y = x * y`, `⊥ = 0`, `⊤ = 1`, and
`xᶜ = 1 + x`. -/
@[instance_reducible]
def toComplOrthomodularLattice (R : Type*) [OrthomodularPseudoring R] :
    ComplOrthomodularLattice R where
  toPartialOrder := toPartialOrder R
  sup x y := 1 + (1 + x) * (1 + y)
  inf x y := x * y
  top := 1
  bot := 0
  compl x := 1 + x
  le_sup_left x y := by
    rw [← one_add_le_one_add_iff, one_add_one_add]
    exact mul_le_left (1 + x) (1 + y)
  le_sup_right x y := by
    rw [← one_add_le_one_add_iff, one_add_one_add]
    exact mul_le_right (1 + x) (1 + y)
  sup_le x y z hxz hyz := by
    rw [← one_add_le_one_add_iff, one_add_one_add, le_mul_iff]
    exact ⟨one_add_anti hxz, one_add_anti hyz⟩
  inf_le_left x y := by exact mul_le_left x y
  inf_le_right x y := by exact mul_le_right x y
  le_inf x y z hxy hxz := by exact (le_mul_iff (x := x) (y := y) (z := z)).mpr ⟨hxy, hxz⟩
  le_top x := by rw [le_iff_mul_eq, mul_one]
  bot_le x := by rw [le_iff_mul_eq, zero_mul]
  compl_compl x := by exact one_add_one_add x
  compl_anti hxy := by exact one_add_anti hxy
  inf_compl_eq_bot x := by exact mul_one_add_self x
  sup_compl_eq_top x := by
    change 1 + (1 + x) * (1 + (1 + x)) = 1
    rw [one_add_one_add, one_add_mul_self, add_zero]
  orthomodular {u x} hux := by
    change x = 1 + (1 + u) * (1 + x * (1 + u))
    rw [le_iff_mul_eq] at hux
    have hxu : x * u = u := by rw [mul_comm, hux]
    have hx_add_u : x + u = x * (1 + u) := by
      have h1 := one_add_mul_mul x u
      rwa [hxu, hux, mul_comm (1 + u) x, eq_comm] at h1
    have ha_add_u : x * (1 + u) + u = x := by
      have h2 := orthomodular_add x u
      rwa [hxu, hx_add_u] at h2
    let a : R := x * (1 + u)
    have ha_mul : a * (1 + u) = a := by rw [mul_assoc, mul_idem]
    have hu_mul : u * (1 + a) = u := by
      simpa only [a, one_add_one_add, mul_comm (1 + u) x] using
        one_add_mul_one_add_mul (1 + u) x
    have hdm := deMorgan_add a u
    rw [ha_mul, hu_mul, ha_add_u, mul_comm (1 + a) (1 + u)] at hdm
    have hjoin := congrArg (1 + ·) hdm
    rwa [one_add_one_add, eq_comm] at hjoin

@[simp, grind =] lemma toComplOrthomodularLattice_sup {R : Type*} [OrthomodularPseudoring R]
    (x y : R) : @Max.max R (toComplOrthomodularLattice R).toMax x y = 1 + (1 + x) * (1 + y) := rfl
@[simp, grind =] lemma toComplOrthomodularLattice_inf {R : Type*} [OrthomodularPseudoring R]
    (x y : R) : @Min.min R (toComplOrthomodularLattice R).toMin x y = x * y := rfl
@[simp, grind =] lemma toComplOrthomodularLattice_bot (R : Type*) [OrthomodularPseudoring R] :
    @Bot.bot R (toComplOrthomodularLattice R).toBot = 0 := rfl
@[simp, grind =] lemma toComplOrthomodularLattice_top (R : Type*) [OrthomodularPseudoring R] :
    @Top.top R (toComplOrthomodularLattice R).toTop = 1 := rfl
@[simp, grind =] lemma toComplOrthomodularLattice_compl {R : Type*} [OrthomodularPseudoring R]
    (x : R) : @Compl.compl R (toComplOrthomodularLattice R).toCompl x = 1 + x := rfl
lemma toComplOrthomodularLattice_le_iff {R : Type*} [OrthomodularPseudoring R] {x y : R} :
    @LE.le R (toComplOrthomodularLattice R).toLE x y ↔ x * y = x := Iff.rfl

end ToOrthomodularLattice

section Bijection

/-- Two `ComplOrthomodularLattice` structures on `α` with the same join, meet, complement, bottom,
and top coincide (since `≤` and `<` are uniquely determined by meet via `x ≤ y ↔ x ⊓ y = x`). -/
theorem complOrthomodularLattice_ext {α : Type*}
    {inst1 inst2 : ComplOrthomodularLattice α}
    (hsup : ∀ x y : α, @Max.max α inst1.toMax x y = @Max.max α inst2.toMax x y)
    (hinf : ∀ x y : α, @Min.min α inst1.toMin x y = @Min.min α inst2.toMin x y)
    (hcompl : ∀ x : α, @Compl.compl α inst1.toCompl x = @Compl.compl α inst2.toCompl x)
    (hbot : @Bot.bot α inst1.toBot = @Bot.bot α inst2.toBot)
    (htop : @Top.top α inst1.toTop = @Top.top α inst2.toTop) :
    inst1 = inst2 := by
  have hle : ∀ x y : α, @LE.le α inst1.toLE x y ↔ @LE.le α inst2.toLE x y := fun x y ↦ by
    rw [← @inf_eq_left α inst1.toSemilatticeInf x y,
      ← @inf_eq_left α inst2.toSemilatticeInf x y, hinf x y]
  have hlt : ∀ x y : α, @LT.lt α inst1.toLT x y ↔ @LT.lt α inst2.toLT x y := fun x y ↦ by
    rw [@lt_iff_le_not_ge α inst1.toPreorder x y,
      @lt_iff_le_not_ge α inst2.toPreorder x y, hle x y, hle y x]
  cases inst1 with | @mk o1 _ => cases inst2 with | @mk o2 _ =>
  cases o1 with | @mk lat1 bo1 compl1 _ _ _ _ => cases o2 with | @mk lat2 bo2 compl2 _ _ _ _ =>
  cases bo1 with | @mk otop1 obot1 => cases bo2 with | @mk otop2 obot2 =>
  cases otop1 with | @mk top1 _ => cases otop2 with | @mk top2 _ =>
  cases obot1 with | @mk bot1 _ => cases obot2 with | @mk bot2 _ =>
  cases lat1 with | @mk ssup1 min1 _ _ _ => cases lat2 with | @mk ssup2 min2 _ _ _ =>
  cases ssup1 with | @mk po1 max1 _ _ _ => cases ssup2 with | @mk po2 max2 _ _ _ =>
  cases po1 with | @mk pre1 _ => cases po2 with | @mk pre2 _ =>
  cases pre1 with | @mk le1 lt1 _ _ _ => cases pre2 with | @mk le2 lt2 _ _ _ =>
  cases top1 with | @mk t1 => cases top2 with | @mk t2 =>
  cases bot1 with | @mk b1 => cases bot2 with | @mk b2 =>
  cases compl1 with | @mk c1 => cases compl2 with | @mk c2 =>
  have eq_le : le1 = le2 := congrArg LE.mk (funext fun x ↦ funext fun y ↦ propext (hle x y))
  have eq_lt : lt1 = lt2 := congrArg LT.mk (funext fun x ↦ funext fun y ↦ propext (hlt x y))
  have eq_sup : max1 = max2 := funext fun x ↦ funext (hsup x)
  have eq_inf : min1 = min2 := funext fun x ↦ funext (hinf x)
  have eq_compl : c1 = c2 := funext hcompl
  have eq_bot : b1 = b2 := hbot
  have eq_top : t1 = t2 := htop
  cases eq_le; cases eq_lt
  subst eq_sup eq_inf eq_compl eq_bot eq_top
  rfl

/-- Converting an orthomodular lattice to an orthomodular pseudoring and back recovers the exact
orthomodular lattice structure. -/
theorem toComplOrthomodularLattice_ofComplOrthomodularLattice
    (α : Type*) (inst : ComplOrthomodularLattice α) :
    @toComplOrthomodularLattice α (@ofComplOrthomodularLattice α inst) = inst := by
  open scoped ComplOrthomodularLatticePseudoring in
  refine complOrthomodularLattice_ext (fun x y ↦ ?_) (fun x y ↦ rfl) (fun x ↦ ?_) rfl rfl
  · simp only [toComplOrthomodularLattice_sup, ofComplOrthomodularLattice_one,
      ofComplOrthomodularLattice_add, ofComplOrthomodularLattice_mul,
      Ortholattice.compl_inf, Ortholattice.compl_compl, Ortholattice.compl_top,
      top_inf_eq, bot_inf_eq, sup_bot_eq]
  · exact symmDiff_top_left x

/-- Converting an orthomodular pseudoring to an orthomodular lattice and back recovers the exact
orthomodular pseudoring structure. -/
theorem ofComplOrthomodularLattice_toComplOrthomodularLattice
    (α : Type*) (inst : OrthomodularPseudoring α) :
    @ofComplOrthomodularLattice α (@toComplOrthomodularLattice α inst) = inst := by
  refine ext (fun x y ↦ ?_) (fun x y ↦ rfl) rfl rfl
  change 1 + (1 + x * (1 + y)) * (1 + (1 + x) * y) = x + y
  exact (add_eq_symmDiff x y).symm

/-- The canonical one-to-one correspondence between orthomodular lattice structures and
orthomodular pseudoring structures on any carrier `α`. -/
def equivComplOrthomodularLattice (α : Type*) :
    ComplOrthomodularLattice α ≃ OrthomodularPseudoring α where
  toFun inst := @ofComplOrthomodularLattice α inst
  invFun inst := @toComplOrthomodularLattice α inst
  left_inv := toComplOrthomodularLattice_ofComplOrthomodularLattice α
  right_inv := ofComplOrthomodularLattice_toComplOrthomodularLattice α

lemma equivComplOrthomodularLattice_def (α : Type*) :
    equivComplOrthomodularLattice α =
      ⟨fun inst ↦ @ofComplOrthomodularLattice α inst,
       fun inst ↦ @toComplOrthomodularLattice α inst,
       toComplOrthomodularLattice_ofComplOrthomodularLattice α,
       ofComplOrthomodularLattice_toComplOrthomodularLattice α⟩ := rfl

@[simp, grind =] lemma equivComplOrthomodularLattice_apply
    (α : Type*) (inst : ComplOrthomodularLattice α) :
    equivComplOrthomodularLattice α inst = @ofComplOrthomodularLattice α inst := rfl

@[simp, grind =] lemma equivComplOrthomodularLattice_symm_apply
    (α : Type*) (inst : OrthomodularPseudoring α) :
    (equivComplOrthomodularLattice α).symm inst = @toComplOrthomodularLattice α inst := rfl

end Bijection

/-! ### Sasaki Operations `(S4)`, Bridge to `(S1)`, and Adjointness -/

section SasakiBridge

/-- On any `OrthomodularPseudoring` `R`, the pseudoring Sasaki product `(S4)` agrees with the
lattice Sasaki product `(S1)` of `toComplOrthomodularLattice R`. -/
theorem sasakiMul_eq_lattice_sasakiMul {R : Type*} [OrthomodularPseudoring R] (x y : R) :
    sasakiMul x y =
      @Papers.arxiv_2408_03432.sasakiMul R (toComplOrthomodularLattice R).toLattice
        (toComplOrthomodularLattice R).toCompl x y := by
  rw [@Papers.arxiv_2408_03432.sasakiMul_def R (toComplOrthomodularLattice R).toLattice
      (toComplOrthomodularLattice R).toCompl x y,
    toComplOrthomodularLattice_compl, toComplOrthomodularLattice_sup,
    toComplOrthomodularLattice_inf, one_add_one_add, sasakiMul_def]

/-- On any `OrthomodularPseudoring` `R`, the pseudoring Sasaki implication `(S4)` agrees with the
lattice Sasaki implication `(S1)` of `toComplOrthomodularLattice R`. -/
theorem sasakiImp_eq_lattice_sasakiImp {R : Type*} [OrthomodularPseudoring R] (x y : R) :
    sasakiImp x y =
      @Papers.arxiv_2408_03432.sasakiImp R (toComplOrthomodularLattice R).toLattice
        (toComplOrthomodularLattice R).toCompl x y := by
  rw [@Papers.arxiv_2408_03432.sasakiImp_def R (toComplOrthomodularLattice R).toLattice
      (toComplOrthomodularLattice R).toCompl x y,
    toComplOrthomodularLattice_compl, toComplOrthomodularLattice_inf,
    toComplOrthomodularLattice_sup, one_add_one_add, sasakiImp_def]

/-- On `ofComplOrthomodularLattice L`, the pseudoring Sasaki product `(S4)` coincides with the
lattice Sasaki product `(S1)` on `L`. -/
theorem ofComplOrthomodularLattice_sasakiMul {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @sasakiMul L (ofComplOrthomodularLattice L) x y =
      Papers.arxiv_2408_03432.sasakiMul x y := by
  have hL : @toComplOrthomodularLattice L (ofComplOrthomodularLattice L) =
      ‹ComplOrthomodularLattice L› :=
    toComplOrthomodularLattice_ofComplOrthomodularLattice L ‹ComplOrthomodularLattice L›
  rw [@sasakiMul_eq_lattice_sasakiMul L (ofComplOrthomodularLattice L) x y, hL]

/-- On `ofComplOrthomodularLattice L`, the pseudoring Sasaki implication `(S4)` coincides with the
lattice Sasaki implication `(S1)` on `L`. -/
theorem ofComplOrthomodularLattice_sasakiImp {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @sasakiImp L (ofComplOrthomodularLattice L) x y =
      Papers.arxiv_2408_03432.sasakiImp x y := by
  have hL : @toComplOrthomodularLattice L (ofComplOrthomodularLattice L) =
      ‹ComplOrthomodularLattice L› :=
    toComplOrthomodularLattice_ofComplOrthomodularLattice L ‹ComplOrthomodularLattice L›
  rw [@sasakiImp_eq_lattice_sasakiImp L (ofComplOrthomodularLattice L) x y, hL]

private lemma complOrthomodularLattice_sasakiMul_le_iff
    {L : Type*} [ComplOrthomodularLattice L] (x y z : L) :
    Papers.arxiv_2408_03432.sasakiMul x y ≤ z ↔
      x ≤ Papers.arxiv_2408_03432.sasakiImp y z := by
  rw [Papers.arxiv_2408_03432.sasakiMul_def, Papers.arxiv_2408_03432.sasakiImp_def,
    sup_comm x yᶜ, inf_comm, ← Ortholattice.sasakiProj_def, ← Ortholattice.sasakiHook_def]
  exact Ortholattice.sasakiProj_le_iff

section AdjointnessTheorem
open scoped OrthomodularPseudoringOrder

/-- In every orthomodular pseudoring `R` ordered by `x ≤ y ↔ x * y = x`, the Sasaki operations
`(S4)` form an adjoint pair. -/
theorem isAdjointPair_sasaki {R : Type*} [OrthomodularPseudoring R] :
    IsAdjointPair (sasakiMul (R := R)) sasakiImp := by
  rw [isAdjointPair_iff_le_iff]
  intro x y z
  rw [sasakiMul_eq_lattice_sasakiMul, sasakiImp_eq_lattice_sasakiImp]
  exact @complOrthomodularLattice_sasakiMul_le_iff R (toComplOrthomodularLattice R) x y z

end AdjointnessTheorem

section HilbertSubspace
open scoped ComplOrthomodularLatticePseudoring

/-- On the orthomodular pseudoring of closed subspaces of the real Hilbert plane
`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`, the Sasaki operations `(S4)` form an adjoint pair
with respect to the induced pseudoring partial order. -/
theorem hilbertSubspacePseudoring_isAdjointPair_sasaki :
    @IsAdjointPair (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (toPartialOrder (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))).toPreorder
      sasakiMul sasakiImp :=
  isAdjointPair_sasaki

/-- On `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` equipped with `ofComplOrthomodularLattice`,
the pseudoring Sasaki operations `(S4)` form an adjoint pair under subspace inclusion `≤`. -/
theorem hilbertSubspacePseudoring_isAdjointPair_inclusion :
    IsAdjointPair
      (sasakiMul (R := ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) sasakiImp := by
  rw [isAdjointPair_iff_le_iff]
  intro X Y Z
  rw [ofComplOrthomodularLattice_sasakiMul, ofComplOrthomodularLattice_sasakiImp]
  exact complOrthomodularLattice_sasakiMul_le_iff X Y Z

/-- The orthomodular lattice recovered via `toComplOrthomodularLattice` from the real Hilbert-plane
subspace pseudoring is not distributive (confirming that this pseudoring is non-Boolean). -/
theorem hilbertSubspacePseudoring_not_distrib :
    ∃ X Y Z : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)),
      @Min.min (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
        (toComplOrthomodularLattice (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))).toMin X
        (@Max.max (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
          (toComplOrthomodularLattice (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))).toMax Y Z) ≠
      @Max.max (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
        (toComplOrthomodularLattice (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))).toMax
        (@Min.min (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
          (toComplOrthomodularLattice (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))).toMin X Y)
        (@Min.min (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
          (toComplOrthomodularLattice (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))).toMin X Z) :=
  by
  rw [toComplOrthomodularLattice_ofComplOrthomodularLattice]
  exact ClosedSubmodule.not_distrib_closedSubmodule_euclideanFin2

end HilbertSubspace

end SasakiBridge

end OrthomodularPseudoring

/-! ### Concrete 6-Element Orthomodular Pseudoring `Ex45Elem` -/

namespace Ex45Elem

/-- On `Ex45Elem`, the orthocomplementation `1 + x` of `toComplOrthomodularLattice Ex45Elem`
coincides with the explicit complement table `xᶜ`. -/
@[simp, grind =]
theorem toComplOrthomodularLattice_compl (x : Ex45Elem) :
    @Compl.compl Ex45Elem
      (OrthomodularPseudoring.toComplOrthomodularLattice Ex45Elem).toCompl x = xᶜ := by
  rw [OrthomodularPseudoring.toComplOrthomodularLattice_compl, compl_eq_one_add]

/-- The orthomodular lattice `toComplOrthomodularLattice Ex45Elem` (`MO_2`) is not distributive
(`a ⊓ (b ⊔ c) = a ≠ 0 = (a ⊓ b) ⊔ (a ⊓ c)`), confirming `Ex45Elem` is non-Boolean. -/
theorem not_distrib_toComplOrthomodularLattice :
    ∃ x y z : Ex45Elem,
      @Min.min Ex45Elem (OrthomodularPseudoring.toComplOrthomodularLattice Ex45Elem).toMin x
        (@Max.max Ex45Elem
          (OrthomodularPseudoring.toComplOrthomodularLattice Ex45Elem).toMax y z) ≠
      @Max.max Ex45Elem (OrthomodularPseudoring.toComplOrthomodularLattice Ex45Elem).toMax
        (@Min.min Ex45Elem (OrthomodularPseudoring.toComplOrthomodularLattice Ex45Elem).toMin x y)
        (@Min.min Ex45Elem
          (OrthomodularPseudoring.toComplOrthomodularLattice Ex45Elem).toMin x z) :=
  ⟨a, b, c, by decide⟩

/-- Complete 6×6 operation table of the pseudoring Sasaki product `OrthomodularPseudoring.sasakiMul`
on `[zero, a, b, c, d, one]` in `Ex45Elem`. -/
theorem sasakiMul_table :
    ([zero, a, b, c, d, one].map fun x : Ex45Elem ↦
      [zero, a, b, c, d, one].map fun y : Ex45Elem ↦
        OrthomodularPseudoring.sasakiMul x y) =
    [[zero, zero, zero, zero, zero, zero],
     [zero, a,    b,    zero, d,    a   ],
     [zero, a,    b,    c,    zero, b   ],
     [zero, zero, b,    c,    d,    c   ],
     [zero, a,    zero, c,    d,    d   ],
     [zero, a,    b,    c,    d,    one ]] := rfl

/-- Complete 6×6 operation table of the pseudoring Sasaki implication
`OrthomodularPseudoring.sasakiImp` on `[zero, a, b, c, d, one]` in `Ex45Elem`. -/
theorem sasakiImp_table :
    ([zero, a, b, c, d, one].map fun x : Ex45Elem ↦
      [zero, a, b, c, d, one].map fun y : Ex45Elem ↦
        OrthomodularPseudoring.sasakiImp x y) =
    [[one,  one, one, one, one, one],
     [c,    one, c,   c,   c,   one],
     [d,    d,   one, d,   d,   one],
     [a,    a,   a,   one, a,   one],
     [b,    b,   b,   b,   one, one],
     [zero, a,   b,   c,   d,   one]] := rfl

section Adjointness
open scoped OrthomodularPseudoringOrder

/-- The Sasaki operations `(S4)` on the 6-element non-associative orthomodular pseudoring `Ex45Elem`
form an adjoint pair. -/
theorem isAdjointPair_sasaki :
    IsAdjointPair (OrthomodularPseudoring.sasakiMul (R := Ex45Elem))
      OrthomodularPseudoring.sasakiImp :=
  OrthomodularPseudoring.isAdjointPair_sasaki

end Adjointness

end Ex45Elem

end Papers.arxiv_2408_03432
