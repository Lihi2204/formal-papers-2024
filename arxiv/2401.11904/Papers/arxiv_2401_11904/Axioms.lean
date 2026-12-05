module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Boutry, Stéphane Kastenbaum, Clément
   Saintier, "Towards an Independent Version of Tarski's System of Geometry", arXiv:2401.11904,
   https://arxiv.org/abs/2401.11904, DOI: https://doi.org/10.4204/EPTCS.398.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tarski's System of Geometry, Variants, and Ordered-Field Preliminaries

This module formalizes Section 2 and Section 3.1 of Boutry, Kastenbaum, and
Saintier (`arXiv:2401.11904`):

- Table 1: Tarski's axiom system (`A1`–`A11`) for planar
  Euclidean geometry in terms of a primitive point type, congruence `Cong`, and betweenness `Bet`.
- Table 2: Added and modified axioms (`A0`, `A2'`, `A7'`, `A9'`,
  `A10'`, `A11'`, `A14`, `A15`), together with the SST definitions of collinearity (`Col`),
  coplanarity (`Coplanar`), strict parallelism (`ParStrict`), and parallelism (`Par`).
- Section 5 (`main.tex:470`): Givant's $n$-dimensional upper dimension axiom `UpperDimN`
  ($A9^{(n)}$).
- Section 2.2–2.3 synthetic derivations between Table 1 and Table 2 axioms, including the
  derivation of betweenness identity `A6` from `{A1, A2', A3, A4, A5, A8, A14, A15}`, the
  derivations of `A14` and `A15` from `{A3, A4, A6, A7}`, and the equivalences `A2 ↔ A2'`,
  `A9 ↔ A9'`, and `A11 ↔ A11'`.
- Section 3.1 (Table 3): verification of the MathComp *real field*
  axioms on any linearly ordered field, and the `IsPythagorean` predicate implied by
  `IsRealClosed` (with `¬ IsPythagorean ℚ` demonstrating strictness).

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_11904

section GeometricPredicates

variable {Point : Type*}

/-- Collinearity of three points in Tarski's geometry (SST; footnote `main.tex:191`). -/
@[expose] def Col (Bet : Point → Point → Point → Prop) (a b c : Point) : Prop :=
  Bet a b c ∨ Bet b c a ∨ Bet c a b

/-- Coplanarity of four points in Tarski's geometry (SST / GeoCoq definition). -/
@[expose] def Coplanar (Bet : Point → Point → Point → Prop) (a b c d : Point) : Prop :=
  ∃ x : Point,
    (Col Bet a b x ∧ Col Bet c d x) ∨
    (Col Bet a c x ∧ Col Bet b d x) ∨
    (Col Bet a d x ∧ Col Bet b c x)

/-- Strict parallelism of lines `ab` and `cd` in Tarski's geometry (SST). -/
@[expose] def ParStrict (Bet : Point → Point → Point → Prop) (a b c d : Point) : Prop :=
  a ≠ b ∧ c ≠ d ∧ Coplanar Bet a b c d ∧ ¬ ∃ x : Point, Col Bet x a b ∧ Col Bet x c d

/-- Parallelism of lines `ab` and `cd` in Tarski's geometry (SST; footnote `main.tex:191`). -/
@[expose] def Par (Bet : Point → Point → Point → Prop) (a b c d : Point) : Prop :=
  ParStrict Bet a b c d ∨ (a ≠ b ∧ c ≠ d ∧ Col Bet a c d ∧ Col Bet b c d)

end GeometricPredicates

section AxiomDefinitions

variable {Point : Type*}

/-- Axiom `A0` (Table 2, `main.tex:162`): decidability of point equality. -/
@[expose] def PointEqDec (Point : Type*) : Prop :=
  ∀ x y : Point, x = y ∨ x ≠ y

/-- Axiom `A1` (Table 1, `main.tex:123`): symmetry of congruence (`ab ≡ ba`). -/
@[expose] def CongSymm (Cong : Point → Point → Point → Point → Prop) : Prop :=
  ∀ a b : Point, Cong a b b a

/-- Axiom `A2` (Table 1, `main.tex:124`): pseudo-transitivity of congruence. -/
@[expose] def CongPseudoTrans (Cong : Point → Point → Point → Point → Prop) : Prop :=
  ∀ a b c d e f : Point, Cong a b c d → Cong a b e f → Cong c d e f

/-- Axiom `A2'` (Table 2, `main.tex:163`): Gupta's variant of pseudo-transitivity. -/
@[expose] def CongPseudoTrans' (Cong : Point → Point → Point → Point → Prop) : Prop :=
  ∀ a b c d e f : Point, Cong a b e f → Cong c d e f → Cong a b c d

/-- Axiom `A3` (Table 1, `main.tex:125`): identity of congruence (`ab ≡ cc → a = b`). -/
@[expose] def CongId (Cong : Point → Point → Point → Point → Prop) : Prop :=
  ∀ a b c : Point, Cong a b c c → a = b

/-- Axiom `A4` (Table 1, `main.tex:126`): segment construction. -/
@[expose] def SegmentConstruction
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop :=
  ∀ a b c d : Point, ∃ e : Point, Bet a b e ∧ Cong b e c d

/-- Axiom `A5` (Table 1, `main.tex:127-129`): five-segment axiom. -/
@[expose] def FiveSegment
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop :=
  ∀ a b c d a' b' c' d' : Point,
    Cong a b a' b' → Cong b c b' c' → Cong a d a' d' → Cong b d b' d' →
    Bet a b c → Bet a' b' c' → a ≠ b → Cong c d c' d'

/-- Axiom `A6` (Table 1, `main.tex:130`): identity of betweenness (`a-b-a → a = b`). -/
@[expose] def BetId (Bet : Point → Point → Point → Prop) : Prop :=
  ∀ a b : Point, Bet a b a → a = b

/-- Axiom `A7` (Table 1, `main.tex:131`): inner Pasch axiom. -/
@[expose] def InnerPasch (Bet : Point → Point → Point → Prop) : Prop :=
  ∀ a b c p q : Point, Bet a p c → Bet b q c → ∃ x : Point, Bet p x b ∧ Bet q x a

/-- Axiom `A7'` (Table 2, `main.tex:164-167`): non-degenerate inner Pasch axiom. -/
@[expose] def InnerPasch' (Bet : Point → Point → Point → Prop) : Prop :=
  ∀ a b c p q : Point,
    Bet a p c → Bet b q c →
    a ≠ p → p ≠ c → b ≠ q → q ≠ c →
    ¬ (Bet a b c ∨ Bet b c a ∨ Bet c a b) →
    ∃ x : Point, Bet p x b ∧ Bet q x a

/-- Axiom `A8` (Table 1, `main.tex:132`): lower 2-dimensional axiom. -/
@[expose] def LowerDim (Bet : Point → Point → Point → Prop) : Prop :=
  ∃ a b c : Point, ¬ Bet a b c ∧ ¬ Bet b c a ∧ ¬ Bet c a b

/-- Axiom `A9` (Table 1, `main.tex:133-134`): upper 2-dimensional axiom. -/
@[expose] def UpperDim
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop :=
  ∀ a b c p q : Point,
    Cong a p a q → Cong b p b q → Cong c p c q → p ≠ q →
    Bet a b c ∨ Bet b c a ∨ Bet c a b

/-- Axiom `A9'` (Table 2, `main.tex:168-170`): Gupta's upper 2-dimensional axiom. -/
@[expose] def UpperDim'
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop :=
  ∀ a b c p q : Point,
    Cong a p a q → Cong b p b q → Cong c p c q →
    p ≠ q → a ≠ b → a ≠ c → b ≠ c →
    Bet a b c ∨ Bet b c a ∨ Bet c a b

/-- Axiom `A10` (Table 1, `main.tex:135-136`): Euclid's parallel postulate (Tarski form). -/
@[expose] def EuclidAxiom (Bet : Point → Point → Point → Prop) : Prop :=
  ∀ a b c d t : Point,
    Bet a d t → Bet b d c → a ≠ d →
    ∃ x y : Point, Bet a b x ∧ Bet a c y ∧ Bet x t y

/-- Axiom `A10'` (Table 2, `main.tex:171-172`): Proclus' parallel postulate. -/
@[expose] def ProclusAxiom (Bet : Point → Point → Point → Prop) : Prop :=
  ∀ a b c d p q : Point,
    Par Bet a b c d → Col Bet a b p → ¬ Col Bet a b q →
    ∃ y : Point, Col Bet c d y ∧ Col Bet p q y

/-- Axiom `A11` (Table 1, `main.tex:137-138`): second-order continuity axiom. -/
@[expose] def ContinuityAxiom (Bet : Point → Point → Point → Prop) : Prop :=
  ∀ (Ξ Υ : Point → Prop),
    (∃ a : Point, ∀ x y : Point, Ξ x → Υ y → Bet a x y) →
    ∃ b : Point, ∀ x y : Point, Ξ x → Υ y → Bet x b y

/-- Axiom `A11'` (Table 2, `main.tex:173-175`): Gupta's variant of continuity. -/
@[expose] def ContinuityAxiom' (Bet : Point → Point → Point → Prop) : Prop :=
  ∀ (Ξ Υ : Point → Prop),
    (∃ a : Point, ∀ x y : Point, Ξ x → Υ y → Bet a x y) →
    ∃ b : Point, ∀ x y : Point, Ξ x → Υ y → (x = b ∨ b = y ∨ Bet x b y)

/-- Axiom `A14` (Table 2, `main.tex:176`): symmetry of betweenness. -/
@[expose] def BetSymm (Bet : Point → Point → Point → Prop) : Prop :=
  ∀ a b c : Point, Bet a b c → Bet c b a

/-- Axiom `A15` (Table 2, `main.tex:177`): inner transitivity of betweenness. -/
@[expose] def BetInnerTrans (Bet : Point → Point → Point → Prop) : Prop :=
  ∀ a b c d : Point, Bet a b d → Bet b c d → Bet a b c

/-- Givant's $n$-dimensional upper dimension axiom $A9^{(n)}$ (`main.tex:470`), using pairwise
distinct points $P_1, \dots, P_n$ ($1 \le i < j \le n$; see `README.md` `## Formalization Notes`
regarding the subscript typography $1 \le i \le j \le n$ in `main.tex:470`). -/
@[expose] def UpperDimN (n : ℕ) (hn : 0 < n)
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop :=
  ∀ (P : Fin n → Point) (a b c : Point),
    (∀ i j : Fin n, i < j → P i ≠ P j) →
    (∀ i : Fin n, 1 ≤ i.val → Cong a (P ⟨0, hn⟩) a (P i)) →
    (∀ i : Fin n, 1 ≤ i.val → Cong b (P ⟨0, hn⟩) b (P i)) →
    (∀ i : Fin n, 1 ≤ i.val → Cong c (P ⟨0, hn⟩) c (P i)) →
    Col Bet a b c

end AxiomDefinitions

section BundledSystems

/-- Planar 2D neutral Tarski geometry (`A0`–`A9`; `Tarski_2D` in `main.tex:382`, footnote
`main.tex:440`). -/
structure TarskiNeutral (Point : Type*)
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop where
  /-- Axiom `A0`: point equality decidability. -/
  point_eq_dec : PointEqDec Point
  /-- Axiom `A1`: congruence symmetry. -/
  cong_symm : CongSymm Cong
  /-- Axiom `A2`: congruence pseudo-transitivity. -/
  cong_pseudo_trans : CongPseudoTrans Cong
  /-- Axiom `A3`: congruence identity. -/
  cong_id : CongId Cong
  /-- Axiom `A4`: segment construction. -/
  segment_construction : SegmentConstruction Bet Cong
  /-- Axiom `A5`: five-segment axiom. -/
  five_segment : FiveSegment Bet Cong
  /-- Axiom `A6`: betweenness identity. -/
  bet_id : BetId Bet
  /-- Axiom `A7`: inner Pasch axiom. -/
  inner_pasch : InnerPasch Bet
  /-- Axiom `A8`: lower 2-dimensional axiom. -/
  lower_dim : LowerDim Bet
  /-- Axiom `A9`: upper 2-dimensional axiom. -/
  upper_dim : UpperDim Bet Cong

/-- Planar 2D Euclidean Tarski geometry (`A0`–`A10`; `Tarski_euclidean` in `main.tex:379,384`). -/
structure TarskiEuclidean (Point : Type*)
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop
    extends TarskiNeutral Point Bet Cong where
  /-- Axiom `A10`: Euclid's parallel postulate. -/
  euclid : EuclidAxiom Bet

/-- Full planar Tarski geometry with continuity (`A0`–`A11`; Table 1, `main.tex:120-143`). -/
structure TarskiSystem (Point : Type*)
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop
    extends TarskiEuclidean Point Bet Cong where
  /-- Axiom `A11`: second-order continuity. -/
  continuity : ContinuityAxiom Bet

/-- Gupta's independent axiom system (`A1, A2', A3–A5, A7, A8, A9', A10, A11', A15`;
`main.tex:153`). -/
structure GuptaSystem (Point : Type*)
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop where
  /-- Axiom `A1`: congruence symmetry. -/
  cong_symm : CongSymm Cong
  /-- Axiom `A2'`: Gupta's pseudo-transitivity. -/
  cong_pseudo_trans' : CongPseudoTrans' Cong
  /-- Axiom `A3`: congruence identity. -/
  cong_id : CongId Cong
  /-- Axiom `A4`: segment construction. -/
  segment_construction : SegmentConstruction Bet Cong
  /-- Axiom `A5`: five-segment axiom. -/
  five_segment : FiveSegment Bet Cong
  /-- Axiom `A7`: inner Pasch axiom. -/
  inner_pasch : InnerPasch Bet
  /-- Axiom `A8`: lower 2-dimensional axiom. -/
  lower_dim : LowerDim Bet
  /-- Axiom `A9'`: Gupta's upper 2-dimensional axiom. -/
  upper_dim' : UpperDim' Bet Cong
  /-- Axiom `A10`: Euclid's parallel postulate. -/
  euclid : EuclidAxiom Bet
  /-- Axiom `A11'`: Gupta's continuity axiom. -/
  continuity' : ContinuityAxiom' Bet
  /-- Axiom `A15`: betweenness inner transitivity. -/
  bet_inner_trans : BetInnerTrans Bet

/-- Neutral fragment of the Boutry–Kastenbaum–Saintier variant system (`A0, A1, A2', A3–A5,
A7', A8, A9', A14, A15`; Section 2.3, `main.tex:196`). -/
structure VariantNeutral (Point : Type*)
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop where
  /-- Axiom `A0`: point equality decidability. -/
  point_eq_dec : PointEqDec Point
  /-- Axiom `A1`: congruence symmetry. -/
  cong_symm : CongSymm Cong
  /-- Axiom `A2'`: Gupta's pseudo-transitivity. -/
  cong_pseudo_trans' : CongPseudoTrans' Cong
  /-- Axiom `A3`: congruence identity. -/
  cong_id : CongId Cong
  /-- Axiom `A4`: segment construction. -/
  segment_construction : SegmentConstruction Bet Cong
  /-- Axiom `A5`: five-segment axiom. -/
  five_segment : FiveSegment Bet Cong
  /-- Axiom `A7'`: non-degenerate inner Pasch axiom. -/
  inner_pasch' : InnerPasch' Bet
  /-- Axiom `A8`: lower 2-dimensional axiom. -/
  lower_dim : LowerDim Bet
  /-- Axiom `A9'`: Gupta's upper 2-dimensional axiom. -/
  upper_dim' : UpperDim' Bet Cong
  /-- Axiom `A14`: betweenness symmetry. -/
  bet_symm : BetSymm Bet
  /-- Axiom `A15`: betweenness inner transitivity. -/
  bet_inner_trans : BetInnerTrans Bet

/-- Euclidean fragment of the Boutry–Kastenbaum–Saintier variant system (adding `A10'` Proclus
to `VariantNeutral`). -/
structure VariantEuclidean (Point : Type*)
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop
    extends VariantNeutral Point Bet Cong where
  /-- Axiom `A10'`: Proclus' parallel postulate. -/
  proclus : ProclusAxiom Bet

/-- Full Boutry–Kastenbaum–Saintier variant system (`A0, A1, A2', A3–A5, A7', A8, A9', A10',
A11', A14, A15`; Section 2.3, `main.tex:196`). -/
structure VariantSystem (Point : Type*)
    (Bet : Point → Point → Point → Prop)
    (Cong : Point → Point → Point → Point → Prop) : Prop
    extends VariantEuclidean Point Bet Cong where
  /-- Axiom `A11'`: Gupta's continuity axiom. -/
  continuity' : ContinuityAxiom' Bet

end BundledSystems

section SyntheticDerivations

variable {Point : Type*} {Bet : Point → Point → Point → Prop}
  {Cong : Point → Point → Point → Point → Prop}

/-- Under `A1`, `A2` and `A2'` are equivalent. -/
theorem congPseudoTrans_iff_congPseudoTrans' (hA1 : CongSymm Cong) :
    CongPseudoTrans Cong ↔ CongPseudoTrans' Cong := by
  constructor
  · intro hA2 a b c d e f hab hcd
    have hrefl : ∀ x y : Point, Cong x y x y := fun x y ↦ hA2 y x x y x y (hA1 y x) (hA1 y x)
    have hsymm : ∀ x y z w : Point, Cong x y z w → Cong z w x y :=
      fun x y z w h ↦ hA2 x y z w x y h (hrefl x y)
    exact hA2 e f a b c d (hsymm a b e f hab) (hsymm c d e f hcd)
  · intro hA2' a b c d e f hab hef
    have hrefl : ∀ x y : Point, Cong x y x y := fun x y ↦ hA2' x y x y y x (hA1 x y) (hA1 x y)
    have hsymm : ∀ x y z w : Point, Cong x y z w → Cong z w x y :=
      fun x y z w h ↦ hA2' z w x y z w (hrefl z w) h
    exact hA2' c d e f a b (hsymm a b c d hab) (hsymm a b e f hef)

/-- Congruence reflexivity from `A1` and `A2'`. -/
theorem cong_refl_of_axioms (hA1 : CongSymm Cong) (hA2' : CongPseudoTrans' Cong)
    (a b : Point) : Cong a b a b :=
  hA2' a b a b b a (hA1 a b) (hA1 a b)

/-- Congruence symmetry from `A1` and `A2'`. -/
theorem cong_symm_of_axioms (hA1 : CongSymm Cong) (hA2' : CongPseudoTrans' Cong)
    {a b c d : Point} (h : Cong a b c d) : Cong c d a b :=
  hA2' c d a b c d (cong_refl_of_axioms hA1 hA2' c d) h

/-- Congruence transitivity from `A1` and `A2'`. -/
theorem cong_trans_of_axioms (hA1 : CongSymm Cong) (hA2' : CongPseudoTrans' Cong)
    {a b c d e f : Point} (h₁ : Cong a b c d) (h₂ : Cong c d e f) : Cong a b e f :=
  hA2' a b e f c d h₁ (cong_symm_of_axioms hA1 hA2' h₂)

/-- Degenerate segments are always congruent (`aa ≡ bb`) from `A3` and `A4`. -/
theorem cong_trivial_of_axioms (hA3 : CongId Cong)
    (hA4 : SegmentConstruction Bet Cong) (a b : Point) : Cong a a b b := by
  obtain ⟨e, _, he⟩ := hA4 a a b b
  have hae : a = e := hA3 a e b he
  simpa [hae] using he

/-- Right triviality of betweenness (`a-b-b`) from `A3` and `A4`. -/
theorem bet_trivial_right_of_axioms (hA3 : CongId Cong)
    (hA4 : SegmentConstruction Bet Cong) (a b : Point) : Bet a b b := by
  obtain ⟨e, hbet, hcong⟩ := hA4 a b b b
  have hbe : b = e := hA3 b e b hcong
  simpa [hbe] using hbet

/-- Left triviality of betweenness (`a-a-b`) from `A3`, `A4`, and `A14`. -/
theorem bet_trivial_left_of_axioms (hA3 : CongId Cong)
    (hA4 : SegmentConstruction Bet Cong) (hA14 : BetSymm Bet) (a b : Point) : Bet a a b :=
  hA14 b a a (bet_trivial_right_of_axioms hA3 hA4 b a)

/-- Derivation of betweenness identity `A6` (`a-b-a → a = b`) from the neutral axioms
`A1, A2', A3, A4, A5, A8, A14, A15` of the Section 2.3 variant system (reflecting Gupta's
elimination of `A6` via `A15`, `main.tex:151`). -/
theorem betId_of_variant_axioms
    (hA1 : CongSymm Cong) (hA2' : CongPseudoTrans' Cong) (hA3 : CongId Cong)
    (hA4 : SegmentConstruction Bet Cong) (hA5 : FiveSegment Bet Cong)
    (hA8 : LowerDim Bet) (hA14 : BetSymm Bet) (hA15 : BetInnerTrans Bet) :
    BetId Bet := by
  intro b₀ c₀ hbet0
  by_contra hne
  have hrefl : ∀ x y, Cong x y x y := cong_refl_of_axioms hA1 hA2'
  have hsymm : ∀ {x y z w}, Cong x y z w → Cong z w x y := cong_symm_of_axioms hA1 hA2'
  have htrans : ∀ {x y z w u v}, Cong x y z w → Cong z w u v → Cong x y u v :=
    cong_trans_of_axioms hA1 hA2'
  have htriv : ∀ x y, Cong x x y y := cong_trivial_of_axioms hA3 hA4
  -- Step 1: any segment congruent to `b₀ c₀` satisfies `Bet x y x`.
  have hloop : ∀ x y : Point, Cong x y b₀ c₀ → Bet x y x := by
    intro x y hxy
    obtain ⟨e, hxye, hye⟩ := hA4 x y c₀ b₀
    have h1 : Cong b₀ c₀ x y := hsymm hxy
    have h2 : Cong c₀ b₀ y e := hsymm hye
    have h3 : Cong b₀ b₀ x x := htriv b₀ x
    have h4 : Cong c₀ b₀ y x := htrans (hA1 c₀ b₀) (htrans h1 (hA1 x y))
    have hex : Cong b₀ b₀ e x := hA5 b₀ c₀ b₀ b₀ x y e x h1 h2 h3 h4 hbet0 hxye hne
    have hxeq : e = x := hA3 e x b₀ (hsymm hex)
    simpa [hxeq] using hxye
  -- Step 2: every sphere collapses to a single point (`Cong x p x q → p = q`).
  have hsphere : ∀ x p q : Point, Cong x p x q → p = q := by
    intro x p q hpq
    obtain ⟨y, _, hxy⟩ := hA4 x x b₀ c₀
    have hxyx : Bet x y x := hloop x y hxy
    have hyxne : y ≠ x := by
      intro hyx
      subst hyx
      exact hne (hA3 b₀ c₀ y (hsymm hxy))
    have hall : ∀ r : Point, Bet y x r := by
      intro r
      have hrx : Bet r x x := bet_trivial_right_of_axioms hA3 hA4 r x
      exact hA14 r x y (hA15 r x y x hrx hxyx)
    have hqp : Cong p p q p :=
      hA5 y x p p y x q p (hrefl y x) hpq (hrefl y p) (hrefl x p) (hall p) (hall q) hyxne
    exact (hA3 q p p (hsymm hqp)).symm
  -- Step 3: every triple of points is in betweenness, contradicting `A8`.
  obtain ⟨a, b, c, hnot, _, _⟩ := hA8
  obtain ⟨e, habe, hbe⟩ := hA4 a b b c
  have hec : e = c := hsphere b e c hbe
  exact hnot (hec ▸ habe)

/-- Derivation of betweenness symmetry `A14` from `A3`, `A4`, `A6`, and `A7` (SST Satz 3.2). -/
theorem betSymm_of_tarski_axioms
    (hA3 : CongId Cong) (hA4 : SegmentConstruction Bet Cong)
    (hA6 : BetId Bet) (hA7 : InnerPasch Bet) :
    BetSymm Bet := by
  intro a b c habc
  have hbcc : Bet b c c := bet_trivial_right_of_axioms hA3 hA4 b c
  obtain ⟨x, hbxb, hcxa⟩ := hA7 a b c b c habc hbcc
  have hbx : b = x := hA6 b x hbxb
  simpa [hbx] using hcxa

/-- Derivation of betweenness inner transitivity `A15` from `A3`, `A4`, `A6`, and `A7`
(SST Satz 3.6a). -/
theorem betInnerTrans_of_tarski_axioms
    (hA3 : CongId Cong) (hA4 : SegmentConstruction Bet Cong)
    (hA6 : BetId Bet) (hA7 : InnerPasch Bet) :
    BetInnerTrans Bet := by
  intro a b c d habd hbcd
  have hsymm : BetSymm Bet := betSymm_of_tarski_axioms hA3 hA4 hA6 hA7
  obtain ⟨x, hcxa, hbxb⟩ := hA7 b a d c b hbcd habd
  have hbx : b = x := hA6 b x hbxb
  exact hsymm c b a (hbx ▸ hcxa)

/-- `A7` immediately implies its non-degenerate restriction `A7'`. -/
theorem innerPasch'_of_innerPasch (hA7 : InnerPasch Bet) : InnerPasch' Bet :=
  fun a b c p q hapc hbqc _ _ _ _ _ ↦ hA7 a b c p q hapc hbqc

/-- Equivalence of `A9` and `A9'` in the presence of trivial betweenness. -/
theorem upperDim_iff_upperDim'
    (hleft : ∀ a b : Point, Bet a a b) (hright : ∀ a b : Point, Bet a b b) :
    UpperDim Bet Cong ↔ UpperDim' Bet Cong := by
  constructor
  · intro hA9 a b c p q hap hbp hcp hpq _ _ _
    exact hA9 a b c p q hap hbp hcp hpq
  · intro hA9' a b c p q hap hbp hcp hpq
    by_cases hab : a = b
    · left; subst hab; exact hleft a c
    · by_cases hac : a = c
      · right; right; subst hac; exact hleft a b
      · by_cases hbc : b = c
        · left; subst hbc; exact hright a b
        · exact hA9' a b c p q hap hbp hcp hpq hab hac hbc

/-- Equivalence of `A11` and `A11'` in the presence of trivial betweenness. -/
theorem continuity_iff_continuity'
    (hleft : ∀ a b : Point, Bet a a b) (hright : ∀ a b : Point, Bet a b b) :
    ContinuityAxiom Bet ↔ ContinuityAxiom' Bet := by
  constructor
  · intro hA11 Ξ Υ h
    obtain ⟨b, hb⟩ := hA11 Ξ Υ h
    exact ⟨b, fun x y hx hy ↦ Or.inr (Or.inr (hb x y hx hy))⟩
  · intro hA11' Ξ Υ h
    obtain ⟨b, hb⟩ := hA11' Ξ Υ h
    refine ⟨b, fun x y hx hy ↦ ?_⟩
    rcases hb x y hx hy with rfl | rfl | hbet
    · exact hleft x y
    · exact hright x b
    · exact hbet

/-- Every model of Tarski's system (Table 1) satisfies Gupta's system (`main.tex:153`). -/
theorem tarskiSystem_to_guptaSystem
    (h : TarskiSystem Point Bet Cong) : GuptaSystem Point Bet Cong where
  cong_symm := h.cong_symm
  cong_pseudo_trans' := (congPseudoTrans_iff_congPseudoTrans' h.cong_symm).mp h.cong_pseudo_trans
  cong_id := h.cong_id
  segment_construction := h.segment_construction
  five_segment := h.five_segment
  inner_pasch := h.inner_pasch
  lower_dim := h.lower_dim
  upper_dim' :=
    (upperDim_iff_upperDim'
      (bet_trivial_left_of_axioms h.cong_id h.segment_construction
        (betSymm_of_tarski_axioms h.cong_id h.segment_construction h.bet_id h.inner_pasch))
      (bet_trivial_right_of_axioms h.cong_id h.segment_construction)).mp h.upper_dim
  euclid := h.euclid
  continuity' :=
    (continuity_iff_continuity'
      (bet_trivial_left_of_axioms h.cong_id h.segment_construction
        (betSymm_of_tarski_axioms h.cong_id h.segment_construction h.bet_id h.inner_pasch))
      (bet_trivial_right_of_axioms h.cong_id h.segment_construction)).mp h.continuity
  bet_inner_trans :=
    betInnerTrans_of_tarski_axioms h.cong_id h.segment_construction h.bet_id h.inner_pasch

/-- Every model of Tarski's neutral planar geometry satisfies the neutral axioms of the
Section 2.3 variant system. -/
theorem tarskiNeutral_to_variantNeutral
    (h : TarskiNeutral Point Bet Cong) : VariantNeutral Point Bet Cong where
  point_eq_dec := h.point_eq_dec
  cong_symm := h.cong_symm
  cong_pseudo_trans' := (congPseudoTrans_iff_congPseudoTrans' h.cong_symm).mp h.cong_pseudo_trans
  cong_id := h.cong_id
  segment_construction := h.segment_construction
  five_segment := h.five_segment
  inner_pasch' := innerPasch'_of_innerPasch h.inner_pasch
  lower_dim := h.lower_dim
  upper_dim' :=
    (upperDim_iff_upperDim'
      (bet_trivial_left_of_axioms h.cong_id h.segment_construction
        (betSymm_of_tarski_axioms h.cong_id h.segment_construction h.bet_id h.inner_pasch))
      (bet_trivial_right_of_axioms h.cong_id h.segment_construction)).mp h.upper_dim
  bet_symm := betSymm_of_tarski_axioms h.cong_id h.segment_construction h.bet_id h.inner_pasch
  bet_inner_trans :=
    betInnerTrans_of_tarski_axioms h.cong_id h.segment_construction h.bet_id h.inner_pasch

end SyntheticDerivations

section RealFieldAndPythagorean

/-- Table 3 (`\label{real-field-axioms}`, `main.tex:222-237`): the seven axioms of the MathComp
*real field* structure plus comparability to zero hold in every linearly ordered field. -/
theorem orderedField_realFieldAxioms {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (∀ x y : R, |x + y| ≤ |x| + |y|) ∧
    (∀ x y : R, 0 < x ∧ 0 < y → 0 < x + y) ∧
    (∀ x : R, |x| = 0 → x = 0) ∧
    (∀ x y : R, 0 ≤ x ∧ 0 ≤ y → x ≤ y ∨ y ≤ x) ∧
    (∀ x y : R, |x * y| = |x| * |y|) ∧
    (∀ x y : R, x ≤ y ↔ |y - x| = y - x) ∧
    (∀ x y : R, x < y ↔ y ≠ x ∧ x ≤ y) ∧
    (∀ x : R, x ≤ 0 ∨ 0 ≤ x) := by
  refine ⟨abs_add_le, fun x y ⟨hx, hy⟩ ↦ add_pos hx hy, fun x ↦ abs_eq_zero.mp,
    fun x y _ ↦ le_total x y, abs_mul, ?_, ?_, fun x ↦ le_total x 0⟩
  · intro x y
    rw [abs_eq_self, sub_nonneg]
  · intro x y
    rw [lt_iff_le_and_ne]
    exact ⟨fun ⟨hle, hne⟩ ↦ ⟨hne.symm, hle⟩, fun ⟨hne, hle⟩ ↦ ⟨hle, hne.symm⟩⟩

/-- A field `R` is *Pythagorean* if every sum of two squares in `R` is a square
(Section 3, `main.tex:201,212-218`). -/
class IsPythagorean (R : Type*) [Field R] : Prop where
  /-- Every sum of two squares is a square. -/
  isSquare_add_sq (x y : R) : IsSquare (x ^ 2 + y ^ 2)

/-- Every real closed field is Pythagorean (`main.tex:216-218`). -/
theorem isPythagorean_of_isRealClosed (R : Type*)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    IsPythagorean R where
  isSquare_add_sq x y := by
    rw [← IsRealClosed.nonneg_iff_isSquare]
    exact add_nonneg (sq_nonneg x) (sq_nonneg y)

/-- `ℝ` is a Pythagorean ordered field (concrete non-degenerate instance of `IsPythagorean`). -/
instance instIsPythagoreanReal : IsPythagorean ℝ :=
  isPythagorean_of_isRealClosed ℝ

/-- Sharpness witness (`main.tex:212`): not every linearly ordered field is Pythagorean
(`1^2 + 1^2 = 2` has no rational square root). -/
theorem not_isPythagorean_rat : ¬ IsPythagorean ℚ := by
  intro h
  obtain ⟨r, hr⟩ := h.isSquare_add_sq 1 1
  have hr2 : r ^ 2 = 2 := by
    have : (1 : ℚ) ^ 2 + 1 ^ 2 = 2 := by norm_num
    linarith [sq r]
  have hnum : (r.num : ℤ) ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hmul : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
      have hrq : (r.num : ℚ) / (r.den : ℚ) = r := r.num_div_den
      rw [← hrq, div_pow] at hr2
      field_simp [hden0] at hr2
      linarith
    exact_mod_cast hmul
  have heven_num : Even r.num := by
    rw [← Int.even_pow' (by decide : 2 ≠ 0), hnum]
    exact even_two_mul _
  obtain ⟨k, hk⟩ := heven_num
  have hden2 : (r.den : ℤ) ^ 2 = 2 * k ^ 2 := by
    have h1 : (2 * k) ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
      have : r.num = 2 * k := by omega
      rw [← this]
      exact hnum
    linarith
  have heven_den : Even (r.den : ℤ) := by
    rw [← Int.even_pow' (by decide : 2 ≠ 0), hden2]
    exact even_two_mul _
  have hdvd_num : (2 : ℕ) ∣ r.num.natAbs := by
    rw [← Int.natCast_dvd]
    exact ⟨k, by omega⟩
  have hdvd_den : (2 : ℕ) ∣ r.den := by
    obtain ⟨m, hm⟩ := heven_den
    exact ⟨m.natAbs, by omega⟩
  have hgcd : (2 : ℕ) ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hdvd_num hdvd_den
  rw [r.reduced] at hgcd
  omega

end RealFieldAndPythagorean

end Papers.arxiv_2401_11904
