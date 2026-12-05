module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v1), https://arxiv.org/abs/2404.19305v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Positive.Field
public import Papers.arxiv_2404_19305.ScalarQuantities
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axiomatic Characterization of Positive Ranges

This module formalizes the axiomatic characterization of one-dimensional positive ranges and their
canonical Grothendieck difference-space embedding into one-dimensional real ordered vector spaces
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_19305.PosReal`: strictly positive real numbers `{c : ℝ // 0 < c}`.
* `Papers.arxiv_2404_19305.PositiveRange`: axiomatic class of one-dimensional positive ranges.
* `Papers.arxiv_2404_19305.literal_ax6_false_on_posReal` and
  `Papers.arxiv_2404_19305.literal_ax6_inconsistent`: disproofs of the literal typographical
  form of the right-distributivity axiom in the compiled source.
* `Papers.arxiv_2404_19305.posRangeRatio`, `Papers.arxiv_2404_19305.posRangeLT`,
  `Papers.arxiv_2404_19305.posRangeLinearOrder`, and
  `Papers.arxiv_2404_19305.posRange_add_right_cancel`: unique coordinate ratios, intrinsic strict
  total order, and the additive shortening rule on a positive range.
* `Papers.arxiv_2404_19305.GrothendieckDiff`: Grothendieck difference space `(P × P)_~` equipped
  with `AddCommGroup`, `Module ℝ`, `LinearOrder`, and `IsOneDimOrderedSpace`.
* `Papers.arxiv_2404_19305.PosRangeIso`, `Papers.arxiv_2404_19305.embedPosRange`,
  `Papers.arxiv_2404_19305.embedPosRange_lt_iff`, and
  `Papers.arxiv_2404_19305.prop_positiveRange_embedding`: positive-range isomorphisms and the
  canonical ordered isomorphism `P ≃ (GrothendieckDiff P)_{>0}`.
* `Papers.arxiv_2404_19305.liftGrothendieckDual` and
  `Papers.arxiv_2404_19305.positiveRange_witness`: canonical linear extension of an additive
  positively homogeneous functional `P → PosReal` to `dualPos (posRay (GrothendieckDiff P))` and
  non-vacuous positive-range witness.

## Source correspondence

* `SSPDRevision.tex` (`arXiv:2404.19305v1`), Appendix B, Section `sec:ACP` (lines 1887–2015):
  positive-range axioms `ax1`–`ax7`, intrinsic order and shortening rule `shortrule`, equivalence
  relation `defsim`, quotient space `defR`, algebraic and order operations `defplusR`, `defmultR`,
  and `deforder`, canonical embedding `defembed`, and embedding theorem `P1`.

## Formalization Notes

* In `SSPDRevision.tex` (`arXiv:2404.19305v1`, line 1909), right distributivity of
  scalar addition is printed as `(\lambda + \mu) \cdot p = \lambda \cdot p + \mu \cdot q` with a
  free variable `q` on the right-hand side, whereas lines 1932 and 2004 apply the intended form
  `(\lambda + \mu) \cdot p = \lambda \cdot p + \mu \cdot p`. The literal equation fails on
  `PosReal` (`literal_ax6_false_on_posReal`) and is inconsistent on every nonempty carrier
  satisfying commutativity, scalar associativity, and unit faithfulness
  (`literal_ax6_inconsistent`). `PositiveRange.add_smul_pos` uses `p` on both sides.
-/

public section

namespace Papers.arxiv_2404_19305

universe u v

/-! ### Positive scalars and axiomatic positive ranges -/

/-- Strictly positive real numbers `{c : ℝ // 0 < c}` acting as scalars on positive ranges. -/
abbrev PosReal : Type := {c : ℝ // 0 < c}

/-- Axiomatic characterization of a one-dimensional positive range equipped with commutative,
associative addition and a faithful, distributive, transitive action of `PosReal`. -/
class PositiveRange (P : Type u) [Add P] [SMul PosReal P] : Prop where
  /-- A positive range has at least one element. -/
  nonempty : Nonempty P
  /-- Commutativity of addition on `P`. -/
  add_comm : ∀ p q : P, p + q = q + p
  /-- Associativity of addition on `P`. -/
  add_assoc : ∀ p q r : P, (p + q) + r = p + (q + r)
  /-- Compatibility of `PosReal` scalar multiplication with multiplication in `PosReal`. -/
  mul_smul_pos : ∀ (a b : PosReal) (p : P), a • (b • p) = (a * b) • p
  /-- Only the unit scalar `1 : PosReal` fixes an element of `P`. -/
  smul_eq_self_iff : ∀ (a : PosReal) (p : P), a • p = p ↔ a = 1
  /-- Distributivity of `PosReal` scalar multiplication over addition in `P`. -/
  smul_add_pos : ∀ (a : PosReal) (p q : P), a • (p + q) = a • p + a • q
  /-- Distributivity of `PosReal` scalar addition over scalar action on a single element of `P`. -/
  add_smul_pos : ∀ (a b : PosReal) (p : P), (a + b) • p = a • p + b • p
  /-- One-dimensionality: any element is a positive real scalar multiple of any other element. -/
  exists_pos_smul : ∀ p q : P, ∃ a : PosReal, p = a • q

local instance instCommutativeAddPositiveRange {P : Type u} [Add P] [SMul PosReal P]
    [PositiveRange P] : Std.Commutative (α := P) (· + ·) :=
  ⟨PositiveRange.add_comm⟩

local instance instAssociativeAddPositiveRange {P : Type u} [Add P] [SMul PosReal P]
    [PositiveRange P] : Std.Associative (α := P) (· + ·) :=
  ⟨PositiveRange.add_assoc⟩

section BasicPositiveRange

variable {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]

@[simp]
theorem one_smul_pos (p : P) : (1 : PosReal) • p = p :=
  (PositiveRange.smul_eq_self_iff 1 p).mpr rfl

/-- Scalar action on a fixed element of a positive range is injective in the scalar. -/
theorem posRange_smul_left_injective (p : P) : Function.Injective (fun a : PosReal ↦ a • p) := by
  intro a b hab
  dsimp only at hab
  have h1 : (b⁻¹ * a) • p = p := by
    rw [← PositiveRange.mul_smul_pos, hab, PositiveRange.mul_smul_pos, inv_mul_cancel,
      one_smul_pos]
  have h2 : b⁻¹ * a = 1 := (PositiveRange.smul_eq_self_iff (b⁻¹ * a) p).mp h1
  calc
    a = 1 * a := (one_mul a).symm
    _ = (b * b⁻¹) * a := by rw [mul_inv_cancel]
    _ = b * (b⁻¹ * a) := mul_assoc b b⁻¹ a
    _ = b * 1 := by rw [h2]
    _ = b := mul_one b

/-- Scalar multiplication by a fixed `a : PosReal` on a positive range is injective. -/
theorem posRange_smul_right_injective (a : PosReal) : Function.Injective (fun p : P ↦ a • p) := by
  intro p q hpq
  dsimp only at hpq
  calc
    p = (a⁻¹ * a) • p := by rw [inv_mul_cancel, one_smul_pos]
    _ = a⁻¹ • (a • q) := by rw [← PositiveRange.mul_smul_pos, hpq]
    _ = q := by rw [PositiveRange.mul_smul_pos, inv_mul_cancel, one_smul_pos]

end BasicPositiveRange

/-! ### Canonical positive-range instances from positive rays -/

/-- The strictly positive real numbers `PosReal` form a canonical positive range. -/
instance instPositiveRangePosReal : PositiveRange PosReal where
  nonempty := ⟨1⟩
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  mul_smul_pos a b c := Subtype.ext (mul_assoc a.1 b.1 c.1).symm
  smul_eq_self_iff a p :=
    ⟨fun h ↦ Subtype.ext <| mul_right_cancel₀ p.2.ne' <| by
      simpa [one_mul, Positive.val_mul] using congrArg Subtype.val h,
     by rintro rfl; exact Subtype.ext (one_mul p.1)⟩
  smul_add_pos a p q := Subtype.ext (mul_add a.1 p.1 q.1)
  add_smul_pos a b p := Subtype.ext (add_mul a.1 b.1 p.1)
  exists_pos_smul p q :=
    ⟨p * q⁻¹, Subtype.ext (show p.1 = p.1 * q.1⁻¹ * q.1 from
      (inv_mul_cancel_right₀ q.2.ne' p.1).symm)⟩

/-- Addition on the subtype of a one-dimensional positive ray `S ⊆ W`. -/
@[instance_reducible]
def isOneDimPosRayAdd {W : Type u} [AddCommGroup W] [Module ℝ W] {S : Set W}
    (hS : IsOneDimPosRay S) : Add {w : W // w ∈ S} where
  add x y := ⟨x.1 + y.1, hS.add_mem x.2 y.2⟩

/-- `PosReal`-scalar multiplication on the subtype of a one-dimensional positive ray `S ⊆ W`. -/
@[instance_reducible]
def isOneDimPosRaySMul {W : Type u} [AddCommGroup W] [Module ℝ W] {S : Set W}
    (hS : IsOneDimPosRay S) : SMul PosReal {w : W // w ∈ S} where
  smul a x := ⟨a.1 • x.1, hS.smul_mem a.2 x.2⟩

/-- Every one-dimensional positive ray `IsOneDimPosRay S` canonically forms a `PositiveRange`. -/
theorem positiveRange_of_isOneDimPosRay {W : Type u} [AddCommGroup W] [Module ℝ W] {S : Set W}
    (hS : IsOneDimPosRay S) :
    @PositiveRange {w : W // w ∈ S} (isOneDimPosRayAdd hS) (isOneDimPosRaySMul hS) := by
  let _ : Add {w : W // w ∈ S} := isOneDimPosRayAdd hS
  let _ : SMul PosReal {w : W // w ∈ S} := isOneDimPosRaySMul hS
  refine
    { nonempty := let ⟨e, he⟩ := hS.nonempty; ⟨⟨e, he⟩⟩
      add_comm := fun p q ↦ Subtype.ext (add_comm p.1 q.1)
      add_assoc := fun p q r ↦ Subtype.ext (add_assoc p.1 q.1 r.1)
      mul_smul_pos := fun a b p ↦ Subtype.ext (smul_smul a.1 b.1 p.1)
      smul_eq_self_iff := fun a p ↦ ⟨fun h ↦ Subtype.ext <|
        smul_left_injective ℝ (hS.ne_zero_of_mem p.2) ((congrArg Subtype.val h).trans
          (one_smul ℝ p.1).symm),
        by rintro rfl; exact Subtype.ext (one_smul ℝ p.1)⟩
      smul_add_pos := fun a p q ↦ Subtype.ext (smul_add a.1 p.1 q.1)
      add_smul_pos := fun a b p ↦ Subtype.ext (add_smul a.1 b.1 p.1)
      exists_pos_smul := fun p q ↦
        let ⟨c, hc, hcp⟩ := (hS.mem_iff_exists_pos_smul q.2 p.1).mp p.2
        ⟨⟨c, hc⟩, Subtype.ext hcp⟩ }

/-- Addition on `{r : R // r ∈ posRay R}` for a one-dimensional real ordered vector space `R`. -/
instance instAddPosRay (R : Type u) [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] : Add {r : R // r ∈ posRay R} :=
  isOneDimPosRayAdd (isOneDimPosRay_posRay R)

/-- `PosReal`-scalar multiplication on `{r : R // r ∈ posRay R}` for a one-dimensional real ordered
vector space `R`. -/
instance instSMulPosRealPosRay (R : Type u) [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] : SMul PosReal {r : R // r ∈ posRay R} :=
  isOneDimPosRaySMul (isOneDimPosRay_posRay R)

@[simp]
theorem coe_add_posRay {R : Type u} [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] (x y : {r : R // r ∈ posRay R}) :
    ((x + y : {r : R // r ∈ posRay R}) : R) = x.1 + y.1 := by
  unfold instAddPosRay isOneDimPosRayAdd; rfl

@[simp]
theorem coe_smul_posRay {R : Type u} [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] (a : PosReal) (x : {r : R // r ∈ posRay R}) :
    ((a • x : {r : R // r ∈ posRay R}) : R) = a.1 • x.1 := by
  unfold instSMulPosRealPosRay isOneDimPosRaySMul; rfl

/-- The positive ray `{r : R // r ∈ posRay R}` of any `IsOneDimOrderedSpace` is a `PositiveRange`.
-/
instance instPositiveRangePosRay (R : Type u) [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] : PositiveRange {r : R // r ∈ posRay R} :=
  positiveRange_of_isOneDimPosRay (isOneDimPosRay_posRay R)

/-! ### Source discrepancy counterexamples -/

/-- Counterexample on `PosReal` to the literal printed equation `(a + b) • p = a • p + b • q` with
an unconstrained `q` on the right-hand side. -/
theorem literal_ax6_false_on_posReal :
    ¬ ∀ (a b : PosReal) (p q : PosReal), (a + b) • p = a • p + b • q := by
  intro h
  have h12 := congrArg Subtype.val (h 1 1 1 ⟨2, two_pos⟩)
  change ((1 : ℝ) + 1) * 1 = 1 * 1 + 1 * 2 at h12
  norm_num at h12

/-- On any nonempty carrier `P`, the literal printed equation `(a + b) • p = a • p + b • q` is
mutually inconsistent with additive commutativity, scalar associativity, and unit faithfulness. -/
theorem literal_ax6_inconsistent {P : Type u} [Add P] [SMul PosReal P] [Nonempty P]
    (hcomm : ∀ p q : P, p + q = q + p)
    (hmul : ∀ (a b : PosReal) (p : P), a • (b • p) = (a * b) • p)
    (hfix : ∀ (a : PosReal) (p : P), a • p = p ↔ a = 1)
    (hlit6 : ∀ (a b : PosReal) (p q : P), (a + b) • p = a • p + b • q) :
    False := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let two : PosReal := ⟨2, two_pos⟩
  have htwo : (1 : PosReal) + 1 = two := Subtype.ext (by norm_num [two])
  have hconst : ∀ p q : P, two • p = two • q := fun p q ↦ by
    rw [← htwo, hlit6 1 1 p q, hcomm, ← hlit6 1 1 q p]
  have hcollapse : two • p₀ = p₀ := by
    calc
      two • p₀ = two⁻¹ • (two • (two • p₀)) := by
        rw [hmul, inv_mul_cancel, (hfix 1 _).mpr rfl]
      _ = two⁻¹ • (two • p₀) := by rw [hconst (two • p₀) p₀]
      _ = p₀ := by rw [hmul, inv_mul_cancel, (hfix 1 _).mpr rfl]
  have hval : (2 : ℝ) = 1 := congrArg Subtype.val ((hfix two p₀).mp hcollapse)
  norm_num at hval

/-! ### Unique ratios, intrinsic strict order, and shortening rule -/

theorem partialOrderLawsOfInjMap {α : Type u} {f : α → ℝ} (hf : Function.Injective f)
    {ltRel : α → α → Prop} (hlt : ∀ x y, ltRel x y ↔ f x < f y) :
    (∀ a b c, (a = b ∨ ltRel a b) → (b = c ∨ ltRel b c) → (a = c ∨ ltRel a c)) ∧
    (∀ a b, ltRel a b ↔ (a = b ∨ ltRel a b) ∧ ¬(b = a ∨ ltRel b a)) ∧
    (∀ a b, (a = b ∨ ltRel a b) → (b = a ∨ ltRel b a) → a = b) ∧
    (∀ a b, (a = b ∨ ltRel a b) ∨ (b = a ∨ ltRel b a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a b c (rfl | hab) (rfl | hbc)
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr ((hlt a c).mpr (lt_trans ((hlt a b).mp hab) ((hlt b c).mp hbc)))
  · intro a b
    simp only [hlt]
    refine ⟨fun h ↦ ⟨Or.inr h, fun hba ↦ ?_⟩, fun ⟨hab, hnot⟩ ↦ ?_⟩
    · rcases hba with heq | hba
      · subst heq; exact lt_irrefl _ h
      · linarith
    · rcases hab with rfl | h
      · exact (hnot (Or.inl rfl)).elim
      · exact h
  · rintro a b (rfl | hab) (heq | hba)
    · rfl
    · rfl
    · exact heq.symm
    · exfalso; linarith [(hlt a b).mp hab, (hlt b a).mp hba]
  · intro a b
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · exact Or.inl (Or.inr ((hlt a b).mpr h))
    · exact Or.inl (Or.inl (hf h))
    · exact Or.inr (Or.inr ((hlt b a).mpr h))

section RatioAndOrder

variable {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]

/-- Unique scalar `a : PosReal` satisfying `p = a • q` in a positive range `P`. -/
noncomputable def posRangeRatio (p q : P) : PosReal :=
  Classical.choose (PositiveRange.exists_pos_smul p q)

@[simp]
theorem posRangeRatio_smul (p q : P) : posRangeRatio p q • q = p :=
  (Classical.choose_spec (PositiveRange.exists_pos_smul p q)).symm

theorem posRangeRatio_eq_iff {p q : P} {a : PosReal} :
    posRangeRatio p q = a ↔ p = a • q :=
  ⟨by rintro rfl; exact (posRangeRatio_smul p q).symm,
   fun hp ↦ posRange_smul_left_injective q (by dsimp only; rw [posRangeRatio_smul, hp])⟩

@[simp]
theorem posRangeRatio_self (p : P) : posRangeRatio p p = 1 :=
  posRangeRatio_eq_iff.mpr (one_smul_pos p).symm

@[simp]
theorem posRangeRatio_smul_left (a : PosReal) (p q : P) :
    posRangeRatio (a • p) q = a * posRangeRatio p q := by
  rw [posRangeRatio_eq_iff, ← PositiveRange.mul_smul_pos, posRangeRatio_smul]

@[simp]
theorem posRangeRatio_add_left (p₁ p₂ q : P) :
    posRangeRatio (p₁ + p₂) q = posRangeRatio p₁ q + posRangeRatio p₂ q := by
  rw [posRangeRatio_eq_iff, PositiveRange.add_smul_pos, posRangeRatio_smul, posRangeRatio_smul]

theorem posRangeRatio_mul (p q r : P) :
    posRangeRatio p q * posRangeRatio q r = posRangeRatio p r := by
  symm
  rw [posRangeRatio_eq_iff, ← PositiveRange.mul_smul_pos, posRangeRatio_smul, posRangeRatio_smul]

/-- Shortening rule on a positive range: right addition by `q : P` is cancellative. -/
theorem posRange_add_right_cancel {p₁ p₂ q : P} (h : p₁ + q = p₂ + q) : p₁ = p₂ := by
  let a₁ := posRangeRatio p₁ q
  let a₂ := posRangeRatio p₂ q
  have h1 : (a₁ + 1) • q = (a₂ + 1) • q := by
    rw [PositiveRange.add_smul_pos, PositiveRange.add_smul_pos, posRangeRatio_smul,
      posRangeRatio_smul, one_smul_pos, h]
  have hv := congrArg Subtype.val (posRange_smul_left_injective q h1)
  simp only [Positive.coe_add, Positive.val_one] at hv
  have ha : a₁ = a₂ := Subtype.ext (by linarith)
  rw [← posRangeRatio_smul p₁ q, show posRangeRatio p₁ q = a₂ from ha, posRangeRatio_smul]

/-- Left addition by `q : P` on a positive range is cancellative. -/
theorem posRange_add_left_cancel {p₁ p₂ q : P} (h : q + p₁ = q + p₂) : p₁ = p₂ :=
  posRange_add_right_cancel (by rw [PositiveRange.add_comm p₁ q, h, PositiveRange.add_comm q p₂])

/-- Intrinsic strict order on a positive range: `p < q` iff `p = a • q` for some `0 < a < 1`. -/
def posRangeLT (p q : P) : Prop :=
  (posRangeRatio p q).1 < 1

theorem posRangeLT_def (p q : P) : posRangeLT p q = ((posRangeRatio p q).1 < 1) := by
  unfold posRangeLT; rfl

@[simp]
theorem posRangeLT_iff_ratio_lt_one {p q : P} :
    posRangeLT p q ↔ (posRangeRatio p q).1 < 1 := by
  unfold posRangeLT; rfl

/-- `posRangeLT p q` holds iff `p = a • q` for some `a : PosReal` with `a < 1`. -/
theorem posRangeLT_iff_exists_lt_one_smul {p q : P} :
    posRangeLT p q ↔ ∃ a : PosReal, a.1 < 1 ∧ p = a • q := by
  rw [posRangeLT_iff_ratio_lt_one]
  exact ⟨fun h ↦ ⟨posRangeRatio p q, h, (posRangeRatio_smul p q).symm⟩,
    fun ⟨a, ha, hp⟩ ↦ by rwa [posRangeRatio_eq_iff.mpr hp]⟩

/-- `posRangeLT p q` is equivalent to the additive order characterization `∃ r : P, q = p + r`. -/
theorem posRangeLT_iff_exists_add {p q : P} :
    posRangeLT p q ↔ ∃ r : P, q = p + r := by
  rw [posRangeLT_iff_ratio_lt_one]
  constructor
  · intro h
    let b : PosReal := ⟨1 - (posRangeRatio p q).1, sub_pos.mpr h⟩
    have hab : posRangeRatio p q + b = 1 := Subtype.ext (by simp [b])
    exact ⟨b • q, by
      rw [← posRangeRatio_smul p q, ← PositiveRange.add_smul_pos, hab, one_smul_pos]⟩
  · rintro ⟨r, rfl⟩
    have hv := congrArg Subtype.val
      ((posRangeRatio_add_left p r (p + r)).symm.trans (posRangeRatio_self (p + r)))
    simp only [Positive.coe_add, Positive.val_one] at hv
    linarith [(posRangeRatio r (p + r)).2]

/-- Relative to any reference unit `u : P`, `posRangeLT p q` compares coordinates `posRangeRatio`.
-/
theorem posRangeLT_iff_ratio_lt_ratio (u p q : P) :
    posRangeLT p q ↔ (posRangeRatio p u).1 < (posRangeRatio q u).1 := by
  rw [posRangeLT_iff_ratio_lt_one]
  have hmul := congrArg Subtype.val (posRangeRatio_mul p q u)
  simp only [Positive.val_mul] at hmul
  rw [← hmul]
  constructor <;> intro h <;> nlinarith [(posRangeRatio q u).2]

/-- Intrinsic `LinearOrder` structure on any positive range `P` whose `<` is `posRangeLT`. -/
@[instance_reducible]
noncomputable def posRangeLinearOrder : LinearOrder P :=
  let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
  have hinj : Function.Injective (fun p : P ↦ (posRangeRatio p u₀).1) := fun p q hpq ↦ by
    rw [← posRangeRatio_smul p u₀, Subtype.ext hpq, posRangeRatio_smul]
  have hlaws := partialOrderLawsOfInjMap hinj (posRangeLT_iff_ratio_lt_ratio u₀)
  { le p q := p = q ∨ posRangeLT p q
    lt := posRangeLT
    le_refl p := Or.inl rfl
    le_trans := hlaws.1
    lt_iff_le_not_ge := hlaws.2.1
    le_antisymm := hlaws.2.2.1
    le_total := hlaws.2.2.2
    toDecidableLE := Classical.decRel _ }

/-- On the positive ray of any `IsOneDimOrderedSpace`, `posRangeLT` agrees with the ambient `<`. -/
theorem posRangeLT_posRay_iff {R : Type u} [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] (x y : {r : R // r ∈ posRay R}) :
    posRangeLT x y ↔ x < y := by
  rw [posRangeLT_iff_exists_lt_one_smul]
  have hy : 0 < y.1 := mem_posRay_iff.mp y.2
  constructor
  · rintro ⟨a, ha, rfl⟩
    change a.1 • y.1 < y.1
    simpa [one_smul] using smul_lt_smul_of_pos_right ha hy
  · intro hxy
    obtain ⟨a, ha, hax⟩ := ((isOneDimPosRay_posRay R).mem_iff_exists_pos_smul y.2 x.1).mp x.2
    refine ⟨⟨a, ha⟩, lt_of_not_ge fun h1 ↦ (not_le_of_gt hxy) ?_, Subtype.ext hax⟩
    change y.1 ≤ x.1
    rw [hax]
    simpa [one_smul] using (smul_le_smul_iff_of_pos_right hy).mpr h1

end RatioAndOrder

/-! ### Grothendieck difference space and Proposition 2 -/

/-- Equivalence relation `(p₁, q₁) ≈ (p₂, q₂) ↔ p₁ + q₂ = q₁ + p₂` on `P × P`. -/
def grothendieckSetoid (P : Type u) [Add P] [SMul PosReal P] [PositiveRange P] :
    Setoid (P × P) where
  r x y := x.1 + y.2 = x.2 + y.1
  iseqv :=
    { refl := fun x ↦ PositiveRange.add_comm x.1 x.2
      symm := fun {x y} h ↦ by
        rw [PositiveRange.add_comm y.1 x.2, ← h, PositiveRange.add_comm x.1 y.2]
      trans := fun {x y z} hxy hyz ↦ posRange_add_right_cancel (q := y.2 + y.1) <| calc
        (x.1 + z.2) + (y.2 + y.1) = (x.1 + y.2) + (y.1 + z.2) := by ac_rfl
        _ = (x.2 + y.1) + (y.2 + z.1) := by rw [hxy, hyz]
        _ = (x.2 + z.1) + (y.2 + y.1) := by ac_rfl }

@[simp]
theorem grothendieckSetoid_rel {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    {x y : P × P} :
    @HasEquiv.Equiv (P × P) (@instHasEquivOfSetoid (P × P) (grothendieckSetoid P)) x y ↔
      x.1 + y.2 = x.2 + y.1 := by
  unfold grothendieckSetoid; rfl

/-- Grothendieck difference space `(P × P)_~` embedding a positive range `P` into a signed
one-dimensional real ordered vector space. -/
structure GrothendieckDiff (P : Type u) [Add P] [SMul PosReal P] [PositiveRange P] : Type u where
  /-- Underlying equivalence class in `Quotient (grothendieckSetoid P)`. -/
  toQuot : Quotient (grothendieckSetoid P)

section GrothendieckSpace

variable {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]

/-- Equivalence class `[p, q]` in `GrothendieckDiff P` representing the formal difference `p - q`.
-/
def grothendieckMk (p q : P) : GrothendieckDiff P :=
  ⟨Quotient.mk (grothendieckSetoid P) (p, q)⟩

@[simp]
theorem grothendieckMk_eq_iff {p₁ q₁ p₂ q₂ : P} :
    grothendieckMk p₁ q₁ = grothendieckMk p₂ q₂ ↔ p₁ + q₂ = q₁ + p₂ := by
  unfold grothendieckMk
  rw [GrothendieckDiff.mk.injEq, Quotient.eq]
  rfl

/-- Quotient induction principle for `GrothendieckDiff P`. -/
theorem GrothendieckDiff.inductionOn {motive : GrothendieckDiff P → Prop} (x : GrothendieckDiff P)
    (h : ∀ p q : P, motive (grothendieckMk p q)) : motive x := by
  rcases x with ⟨q⟩
  exact Quotient.inductionOn q (fun pq ↦ h pq.1 pq.2)

/-- Addition `[p₁, q₁] + [p₂, q₂] = [p₁ + p₂, q₁ + q₂]` on `GrothendieckDiff P`. -/
instance instAddGrothendieckDiff : Add (GrothendieckDiff P) where
  add x y :=
    ⟨Quotient.map₂ (sa := grothendieckSetoid P) (sb := grothendieckSetoid P)
      (sc := grothendieckSetoid P) (fun a b : P × P ↦ (a.1 + b.1, a.2 + b.2))
      (fun a₁ a₂ ha b₁ b₂ hb ↦ by
        rw [grothendieckSetoid_rel] at ha hb ⊢
        calc
          (a₁.1 + b₁.1) + (a₂.2 + b₂.2) = (a₁.1 + a₂.2) + (b₁.1 + b₂.2) := by ac_rfl
          _ = (a₁.2 + a₂.1) + (b₁.2 + b₂.1) := by rw [ha, hb]
          _ = (a₁.2 + b₁.2) + (a₂.1 + b₂.1) := by ac_rfl)
      x.toQuot y.toQuot⟩

@[simp]
theorem grothendieckMk_add (p₁ q₁ p₂ q₂ : P) :
    grothendieckMk p₁ q₁ + grothendieckMk p₂ q₂ = grothendieckMk (p₁ + p₂) (q₁ + q₂) := by
  unfold instAddGrothendieckDiff grothendieckMk; rfl

/-- Zero element `0 = [u₀, u₀]` of `GrothendieckDiff P`. -/
noncomputable instance instZeroGrothendieckDiff : Zero (GrothendieckDiff P) where
  zero :=
    let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
    grothendieckMk u₀ u₀

@[simp]
theorem grothendieckMk_self (p : P) : grothendieckMk p p = 0 := by
  change grothendieckMk p p =
    let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
    grothendieckMk u₀ u₀
  rw [grothendieckMk_eq_iff, PositiveRange.add_comm]

/-- Negation `-[p, q] = [q, p]` on `GrothendieckDiff P`. -/
instance instNegGrothendieckDiff : Neg (GrothendieckDiff P) where
  neg x :=
    ⟨Quotient.map (sa := grothendieckSetoid P) (sb := grothendieckSetoid P)
      (fun a : P × P ↦ (a.2, a.1))
      (fun a b hab ↦ by rw [grothendieckSetoid_rel] at hab ⊢; exact hab.symm)
      x.toQuot⟩

@[simp]
theorem neg_grothendieckMk (p q : P) : -grothendieckMk p q = grothendieckMk q p := by
  unfold instNegGrothendieckDiff grothendieckMk; rfl

/-- Subtraction `x - y = x + (-y)` on `GrothendieckDiff P`. -/
instance instSubGrothendieckDiff : Sub (GrothendieckDiff P) where
  sub x y := x + -y

/-- Real scalar multiplication on `GrothendieckDiff P`, defined piecewise for `0 < c`, `c < 0`,
and `c = 0`. -/
noncomputable instance instSMulRealGrothendieckDiff : SMul ℝ (GrothendieckDiff P) where
  smul c x := by
    classical
    exact Quotient.lift (s := grothendieckSetoid P) (fun a : P × P ↦
      if hc : 0 < c then
        grothendieckMk ((⟨c, hc⟩ : PosReal) • a.1) ((⟨c, hc⟩ : PosReal) • a.2)
      else if hneg : c < 0 then
        let posAbs : PosReal := ⟨|c|, abs_pos.mpr hneg.ne⟩
        grothendieckMk (posAbs • a.2) (posAbs • a.1)
      else
        grothendieckMk a.1 a.1)
      (fun a b hab ↦ by
        rw [grothendieckSetoid_rel] at hab
        split_ifs with hc hneg
        · rw [grothendieckMk_eq_iff, ← PositiveRange.smul_add_pos, hab,
            PositiveRange.smul_add_pos]
        · rw [grothendieckMk_eq_iff, ← PositiveRange.smul_add_pos, ← PositiveRange.smul_add_pos]
          congr 1
          exact hab.symm
        · rw [grothendieckMk_self, grothendieckMk_self])
      x.toQuot

theorem smul_grothendieckMk_of_pos {c : ℝ} (hc : 0 < c) (p q : P) :
    c • grothendieckMk p q =
      grothendieckMk ((⟨c, hc⟩ : PosReal) • p) ((⟨c, hc⟩ : PosReal) • q) := by
  change instSMulRealGrothendieckDiff.smul c ⟨Quotient.mk (grothendieckSetoid P) (p, q)⟩ = _
  unfold instSMulRealGrothendieckDiff
  dsimp only [Quotient.lift_mk]
  split_ifs
  rfl

theorem smul_grothendieckMk_of_neg {c : ℝ} (hc : c < 0) (p q : P) :
    c • grothendieckMk p q =
      grothendieckMk ((⟨|c|, abs_pos.mpr hc.ne⟩ : PosReal) • q)
        ((⟨|c|, abs_pos.mpr hc.ne⟩ : PosReal) • p) := by
  change instSMulRealGrothendieckDiff.smul c ⟨Quotient.mk (grothendieckSetoid P) (p, q)⟩ = _
  unfold instSMulRealGrothendieckDiff
  dsimp only [Quotient.lift_mk]
  split_ifs with h1
  · exact (not_lt_of_gt hc h1).elim
  · rfl

theorem zero_smul_grothendieckMk (p q : P) : (0 : ℝ) • grothendieckMk p q = 0 := by
  change instSMulRealGrothendieckDiff.smul 0 ⟨Quotient.mk (grothendieckSetoid P) (p, q)⟩ = _
  unfold instSMulRealGrothendieckDiff
  dsimp only [Quotient.lift_mk]
  split_ifs with h1
  · exact (lt_irrefl 0 h1).elim
  · exact grothendieckMk_self p

private def liftGrothendieckRaw (φ : P → PosReal)
    (hadd : ∀ p₁ p₂ : P, φ (p₁ + p₂) = φ p₁ + φ p₂) (x : GrothendieckDiff P) : ℝ :=
  Quotient.lift (s := grothendieckSetoid P) (fun a : P × P ↦ (φ a.1).1 - (φ a.2).1)
    (fun a b hab ↦ by
      rw [grothendieckSetoid_rel] at hab
      have hv := congrArg (fun z ↦ (φ z).1) hab
      simp only [hadd, Positive.coe_add] at hv
      linarith)
    x.toQuot

private theorem liftGrothendieckRaw_mk (φ : P → PosReal)
    (hadd : ∀ p₁ p₂ : P, φ (p₁ + p₂) = φ p₁ + φ p₂) (p q : P) :
    liftGrothendieckRaw φ hadd (grothendieckMk p q) = (φ p).1 - (φ q).1 :=
  rfl

private theorem liftGrothendieckRaw_zero (φ : P → PosReal)
    (hadd : ∀ p₁ p₂ : P, φ (p₁ + p₂) = φ p₁ + φ p₂) :
    liftGrothendieckRaw φ hadd 0 = 0 := by
  let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
  rw [← grothendieckMk_self u₀, liftGrothendieckRaw_mk, sub_self]

private theorem liftGrothendieckRaw_add (φ : P → PosReal)
    (hadd : ∀ p₁ p₂ : P, φ (p₁ + p₂) = φ p₁ + φ p₂) (x y : GrothendieckDiff P) :
    liftGrothendieckRaw φ hadd (x + y) =
      liftGrothendieckRaw φ hadd x + liftGrothendieckRaw φ hadd y := by
  induction x using GrothendieckDiff.inductionOn with | h p₁ q₁ =>
  induction y using GrothendieckDiff.inductionOn with | h p₂ q₂ =>
  rw [grothendieckMk_add]
  simp only [liftGrothendieckRaw_mk, hadd, Positive.coe_add]
  ring

private theorem liftGrothendieckRaw_neg (φ : P → PosReal)
    (hadd : ∀ p₁ p₂ : P, φ (p₁ + p₂) = φ p₁ + φ p₂) (x : GrothendieckDiff P) :
    liftGrothendieckRaw φ hadd (-x) = -liftGrothendieckRaw φ hadd x := by
  induction x using GrothendieckDiff.inductionOn with | h p q =>
  rw [neg_grothendieckMk, liftGrothendieckRaw_mk, liftGrothendieckRaw_mk]
  ring

private theorem liftGrothendieckRaw_smul (φ : P → PosReal)
    (hadd : ∀ p₁ p₂ : P, φ (p₁ + p₂) = φ p₁ + φ p₂)
    (hsmul : ∀ (a : PosReal) (p : P), φ (a • p) = a * φ p) (c : ℝ) (x : GrothendieckDiff P) :
    liftGrothendieckRaw φ hadd (c • x) = c * liftGrothendieckRaw φ hadd x := by
  induction x using GrothendieckDiff.inductionOn with | h p q =>
  rcases lt_trichotomy 0 c with hc | rfl | hneg
  · rw [smul_grothendieckMk_of_pos hc, liftGrothendieckRaw_mk, liftGrothendieckRaw_mk,
      hsmul, hsmul, Positive.val_mul, Positive.val_mul]
    ring
  · rw [zero_smul_grothendieckMk, liftGrothendieckRaw_zero, zero_mul]
  · rw [smul_grothendieckMk_of_neg hneg, liftGrothendieckRaw_mk, liftGrothendieckRaw_mk,
      hsmul, hsmul, Positive.val_mul, Positive.val_mul]
    change |c| * (φ q).1 - |c| * (φ p).1 = _
    rw [abs_of_neg hneg]
    ring

/-- Real coordinate `[p, q] ↦ (p : u) - (q : u)` on `GrothendieckDiff P` relative to `u : P`. -/
noncomputable def grothendieckCoord (u : P) (x : GrothendieckDiff P) : ℝ :=
  liftGrothendieckRaw (fun p ↦ posRangeRatio p u) (fun p₁ p₂ ↦ posRangeRatio_add_left p₁ p₂ u) x

private theorem grothendieckCoord_zero (u : P) : grothendieckCoord u 0 = 0 :=
  liftGrothendieckRaw_zero _ _

private theorem grothendieckCoord_add (u : P) (x y : GrothendieckDiff P) :
    grothendieckCoord u (x + y) = grothendieckCoord u x + grothendieckCoord u y :=
  liftGrothendieckRaw_add _ _ x y

private theorem grothendieckCoord_neg (u : P) (x : GrothendieckDiff P) :
    grothendieckCoord u (-x) = -grothendieckCoord u x :=
  liftGrothendieckRaw_neg _ _ x

private theorem grothendieckCoord_smul (u : P) (c : ℝ) (x : GrothendieckDiff P) :
    grothendieckCoord u (c • x) = c * grothendieckCoord u x :=
  liftGrothendieckRaw_smul _ _ (fun a p ↦ posRangeRatio_smul_left a p u) c x

private theorem grothendieckCoord_injective (u : P) :
    Function.Injective (grothendieckCoord u) := by
  intro x y hxy
  induction x using GrothendieckDiff.inductionOn with | h p₁ q₁ =>
  induction y using GrothendieckDiff.inductionOn with | h p₂ q₂ =>
  rw [grothendieckMk_eq_iff]
  simp only [grothendieckCoord, liftGrothendieckRaw_mk] at hxy
  have hsum : (posRangeRatio (p₁ + q₂) u).1 = (posRangeRatio (q₁ + p₂) u).1 := by
    simp only [posRangeRatio_add_left, Positive.coe_add]; linarith
  rw [← posRangeRatio_smul (p₁ + q₂) u, Subtype.ext hsum, posRangeRatio_smul]

private theorem grothendieckCoord_surjective (u : P) :
    Function.Surjective (grothendieckCoord u) := by
  intro r
  let a : PosReal := ⟨max r 0 + 1, by positivity⟩
  let b : PosReal := ⟨max (-r) 0 + 1, by positivity⟩
  refine ⟨grothendieckMk (a • u) (b • u), ?_⟩
  simp only [grothendieckCoord, liftGrothendieckRaw_mk, posRangeRatio_smul_left,
    posRangeRatio_self, mul_one]
  change (max r 0 + 1) - (max (-r) 0 + 1) = r
  rcases le_total 0 r with hr | hr
  · simp [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
  · simp [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]

theorem grothendieckDiff_eq_of_coord {x y : GrothendieckDiff P}
    (h : ∀ u : P, grothendieckCoord u x = grothendieckCoord u y) : x = y :=
  let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
  grothendieckCoord_injective u₀ (h u₀)

/-- Additive commutative group structure on `GrothendieckDiff P`. -/
noncomputable instance instAddCommGroupGrothendieckDiff : AddCommGroup (GrothendieckDiff P) where
  add_assoc a b c := grothendieckDiff_eq_of_coord fun u ↦ by
    simp only [grothendieckCoord_add, add_assoc]
  zero_add a := grothendieckDiff_eq_of_coord fun u ↦ by
    simp only [grothendieckCoord_add, grothendieckCoord_zero, zero_add]
  add_zero a := grothendieckDiff_eq_of_coord fun u ↦ by
    simp only [grothendieckCoord_add, grothendieckCoord_zero, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := grothendieckDiff_eq_of_coord fun u ↦ by
    simp only [grothendieckCoord_add, grothendieckCoord_neg, grothendieckCoord_zero,
      neg_add_cancel]
  add_comm a b := grothendieckDiff_eq_of_coord fun u ↦ by
    simp only [grothendieckCoord_add, add_comm]
  sub_eq_add_neg _ _ := rfl

/-- Real vector space structure on `GrothendieckDiff P`. -/
noncomputable instance instModuleGrothendieckDiff : Module ℝ (GrothendieckDiff P) where
  one_smul x := grothendieckDiff_eq_of_coord fun u ↦ by
    rw [grothendieckCoord_smul, one_mul]
  mul_smul c d x := grothendieckDiff_eq_of_coord fun u ↦ by
    simp only [grothendieckCoord_smul, mul_assoc]
  smul_zero c := grothendieckDiff_eq_of_coord fun u ↦ by
    rw [grothendieckCoord_smul, grothendieckCoord_zero, mul_zero]
  smul_add c x y := grothendieckDiff_eq_of_coord fun u ↦ by
    simp only [grothendieckCoord_smul, grothendieckCoord_add, mul_add]
  add_smul c d x := grothendieckDiff_eq_of_coord fun u ↦ by
    simp only [grothendieckCoord_smul, grothendieckCoord_add, add_mul]
  zero_smul x := grothendieckDiff_eq_of_coord fun u ↦ by
    rw [grothendieckCoord_smul, grothendieckCoord_zero, zero_mul]

/-- Strict order `[p₁, q₁] < [p₂, q₂] ↔ p₁ + q₂ < q₁ + p₂` on `GrothendieckDiff P`. -/
def grothendieckLT (x y : GrothendieckDiff P) : Prop :=
  Quotient.lift₂ (s₁ := grothendieckSetoid P) (s₂ := grothendieckSetoid P)
    (fun a b : P × P ↦ posRangeLT (a.1 + b.2) (a.2 + b.1))
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
      have ha' : grothendieckCoord u₀ ⟨⟦a₁⟧⟩ = grothendieckCoord u₀ ⟨⟦a₂⟧⟩ :=
        congrArg (fun q ↦ grothendieckCoord u₀ ⟨q⟩) (Quotient.sound ha)
      have hb' : grothendieckCoord u₀ ⟨⟦b₁⟧⟩ = grothendieckCoord u₀ ⟨⟦b₂⟧⟩ :=
        congrArg (fun q ↦ grothendieckCoord u₀ ⟨q⟩) (Quotient.sound hb)
      simp only [grothendieckCoord, liftGrothendieckRaw, Quotient.lift_mk] at ha' hb'
      simp only [posRangeLT_iff_ratio_lt_ratio u₀, posRangeRatio_add_left, Positive.coe_add]
      exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    x.toQuot y.toQuot

private theorem grothendieckLT_iff_coord_lt (u : P) (x y : GrothendieckDiff P) :
    grothendieckLT x y ↔ grothendieckCoord u x < grothendieckCoord u y := by
  induction x using GrothendieckDiff.inductionOn with | h p₁ q₁ =>
  induction y using GrothendieckDiff.inductionOn with | h p₂ q₂ =>
  change posRangeLT (p₁ + q₂) (q₁ + p₂) ↔ _
  rw [posRangeLT_iff_ratio_lt_ratio u]
  simp only [grothendieckCoord, liftGrothendieckRaw_mk, posRangeRatio_add_left, Positive.coe_add]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Linear order on `GrothendieckDiff P` induced by `grothendieckLT`. -/
@[instance_reducible]
noncomputable def grothendieckDiffLinearOrder : LinearOrder (GrothendieckDiff P) :=
  let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
  have hlaws := partialOrderLawsOfInjMap (grothendieckCoord_injective u₀)
    (grothendieckLT_iff_coord_lt u₀)
  { le x y := x = y ∨ grothendieckLT x y
    lt := grothendieckLT
    le_refl x := Or.inl rfl
    le_trans := hlaws.1
    lt_iff_le_not_ge := hlaws.2.1
    le_antisymm := hlaws.2.2.1
    le_total := hlaws.2.2.2
    toDecidableLE := Classical.decRel _ }

noncomputable instance instLinearOrderGrothendieckDiff : LinearOrder (GrothendieckDiff P) :=
  grothendieckDiffLinearOrder

@[simp]
theorem grothendieckMk_lt_iff {p₁ q₁ p₂ q₂ : P} :
    grothendieckMk p₁ q₁ < grothendieckMk p₂ q₂ ↔ posRangeLT (p₁ + q₂) (q₁ + p₂) := by
  change grothendieckLT (grothendieckMk p₁ q₁) (grothendieckMk p₂ q₂) ↔ _
  unfold grothendieckLT grothendieckMk; rfl

private noncomputable def grothendieckCoordLinearEquiv (u : P) : GrothendieckDiff P ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective
    { toFun := grothendieckCoord u
      map_add' := liftGrothendieckRaw_add _ _
      map_smul' := liftGrothendieckRaw_smul _ _ (fun a p ↦ posRangeRatio_smul_left a p u) }
    ⟨grothendieckCoord_injective u, grothendieckCoord_surjective u⟩

/-- `GrothendieckDiff P` is a one-dimensional real ordered vector space. -/
instance instIsOneDimOrderedSpaceGrothendieckDiff : IsOneDimOrderedSpace (GrothendieckDiff P) where
  add_le_add_left a b hab c := by
    let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
    have hle : ∀ x y : GrothendieckDiff P,
        x ≤ y ↔ grothendieckCoord u₀ x ≤ grothendieckCoord u₀ y := fun x y ↦ by
      rw [le_iff_eq_or_lt, le_iff_eq_or_lt, (grothendieckCoord_injective u₀).eq_iff]
      exact or_congr_right (grothendieckLT_iff_coord_lt u₀ x y)
    rw [hle, grothendieckCoord_add, grothendieckCoord_add]
    exact add_le_add_left ((hle a b).mp hab) _
  smul_lt_smul_of_pos_left a hc b₁ b₂ hb := by
    let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
    change grothendieckLT _ _
    rw [grothendieckLT_iff_coord_lt u₀, grothendieckCoord_smul, grothendieckCoord_smul]
    exact mul_lt_mul_of_pos_left ((grothendieckLT_iff_coord_lt u₀ b₁ b₂).mp hb) hc
  smul_lt_smul_of_pos_right b hb c₁ c₂ hc := by
    let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
    change grothendieckLT _ _
    rw [grothendieckLT_iff_coord_lt u₀, grothendieckCoord_smul, grothendieckCoord_smul]
    have hb0 : 0 < grothendieckCoord u₀ b := by
      simpa [grothendieckCoord_zero] using (grothendieckLT_iff_coord_lt u₀ 0 b).mp hb
    exact mul_lt_mul_of_pos_right hc hb0
  finrank_eq_one := by
    let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
    rw [LinearEquiv.finrank_eq (grothendieckCoordLinearEquiv u₀)]
    exact Module.finrank_self ℝ

end GrothendieckSpace

/-! ### Positive-range isomorphisms, canonical embedding, and dual lifting -/

/-- Isomorphism of positive ranges: a bijection preserving addition and `PosReal`-scalar action. -/
structure PosRangeIso (P : Type u) (Q : Type v) [Add P] [SMul PosReal P] [Add Q]
    [SMul PosReal Q] extends P ≃ Q where
  /-- Preservation of addition. -/
  map_add' : ∀ p₁ p₂ : P, toFun (p₁ + p₂) = toFun p₁ + toFun p₂
  /-- Preservation of `PosReal` scalar multiplication. -/
  map_smul' : ∀ (a : PosReal) (p : P), toFun (a • p) = a • toFun p

namespace PosRangeIso

section IsoAPI

variable {P : Type u} {Q : Type v} [Add P] [SMul PosReal P] [Add Q] [SMul PosReal Q]

/-- Coercion of a `PosRangeIso` to its underlying function. -/
instance instFunLike : FunLike (PosRangeIso P Q) P Q :=
  DFunLike.mk (fun e ↦ e.toFun) (fun e₁ e₂ h ↦ by
    cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h))

@[simp]
theorem map_add (e : PosRangeIso P Q) (p₁ p₂ : P) : e (p₁ + p₂) = e p₁ + e p₂ :=
  e.map_add' p₁ p₂

@[simp]
theorem map_smul (e : PosRangeIso P Q) (a : PosReal) (p : P) : e (a • p) = a • e p :=
  e.map_smul' a p

/-- Inverse positive-range isomorphism. -/
def symm (e : PosRangeIso P Q) : PosRangeIso Q P where
  toEquiv := e.toEquiv.symm
  map_add' q₁ q₂ := e.toEquiv.injective <| by
    change e (e.toEquiv.symm (q₁ + q₂)) = e (e.toEquiv.symm q₁ + e.toEquiv.symm q₂)
    rw [e.map_add]
    exact (e.toEquiv.apply_symm_apply (q₁ + q₂)).trans
      (congrArg₂ (· + ·) (e.toEquiv.apply_symm_apply q₁).symm
        (e.toEquiv.apply_symm_apply q₂).symm)
  map_smul' a q := e.toEquiv.injective <| by
    change e (e.toEquiv.symm (a • q)) = e (a • e.toEquiv.symm q)
    rw [e.map_smul]
    exact (e.toEquiv.apply_symm_apply (a • q)).trans
      (congrArg (a • ·) (e.toEquiv.apply_symm_apply q).symm)

@[simp]
theorem symm_apply_apply (e : PosRangeIso P Q) (p : P) : e.symm (e p) = p :=
  e.toEquiv.symm_apply_apply p

@[simp]
theorem apply_symm_apply (e : PosRangeIso P Q) (q : Q) : e (e.symm q) = q :=
  e.toEquiv.apply_symm_apply q

end IsoAPI

end PosRangeIso

section EmbeddingAndDualLift

/-- Underlying Grothendieck difference element `ȷ(p) = [q + p, q]` of `p : P`. -/
noncomputable def grothendieckEmbedVal {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    (p : P) : GrothendieckDiff P :=
  let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
  grothendieckMk (u₀ + p) u₀

/-- Independence of `grothendieckEmbedVal p = [q + p, q]` from the reference element `q : P`. -/
theorem grothendieckEmbedVal_eq {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    (p q : P) : grothendieckEmbedVal p = grothendieckMk (q + p) q := by
  unfold grothendieckEmbedVal
  rw [grothendieckMk_eq_iff]; ac_rfl

/-- Injectivity of the canonical Grothendieck embedding `p ↦ [q + p, q]`. -/
theorem grothendieckEmbedVal_injective {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P] :
    Function.Injective (grothendieckEmbedVal (P := P)) := by
  intro p₁ p₂ h
  let q : P := Classical.choice (PositiveRange.nonempty (P := P))
  rw [grothendieckEmbedVal_eq p₁ q, grothendieckEmbedVal_eq p₂ q, grothendieckMk_eq_iff] at h
  apply posRange_add_left_cancel (q := q + q)
  calc
    (q + q) + p₁ = (q + p₁) + q := by ac_rfl
    _ = q + (q + p₂) := h
    _ = (q + q) + p₂ := by ac_rfl

theorem grothendieckEmbedVal_mem_posRay {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    (p : P) : grothendieckEmbedVal p ∈ posRay (GrothendieckDiff P) := by
  let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
  rw [mem_posRay_iff, ← grothendieckMk_self u₀, grothendieckEmbedVal_eq p u₀, grothendieckMk_lt_iff,
    posRangeLT_iff_exists_add]
  exact ⟨p, by ac_rfl⟩

/-- Canonical isomorphism `ȷ : P ≃ (GrothendieckDiff P)_{>0}` sending `p` to `[q + p, q]`. -/
noncomputable def embedPosRange (P : Type u) [Add P] [SMul PosReal P] [PositiveRange P] :
    PosRangeIso P {r : GrothendieckDiff P // r ∈ posRay (GrothendieckDiff P)} where
  toFun p := ⟨grothendieckEmbedVal p, grothendieckEmbedVal_mem_posRay p⟩
  invFun r := by
    classical
    have hex : ∃ p : P, grothendieckEmbedVal p = r.1 := by
      obtain ⟨x, hx⟩ := r
      change ∃ p : P, grothendieckEmbedVal p = x
      induction x using GrothendieckDiff.inductionOn with | h p q =>
      rw [mem_posRay_iff, ← grothendieckMk_self q, grothendieckMk_lt_iff,
        posRangeLT_iff_exists_add] at hx
      obtain ⟨d, hd⟩ := hx
      have hpqd : p = q + d :=
        posRange_add_left_cancel (q := q) (by rwa [← PositiveRange.add_assoc])
      exact ⟨d, by rw [grothendieckEmbedVal_eq d q, hpqd]⟩
    exact Classical.choose hex
  left_inv p := by
    classical
    dsimp only
    generalize_proofs hex
    exact grothendieckEmbedVal_injective (Classical.choose_spec hex)
  right_inv r := by
    classical
    ext
    dsimp only
    generalize_proofs hex
    exact Classical.choose_spec hex
  map_add' p₁ p₂ := by
    let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
    ext
    rw [coe_add_posRay]
    change grothendieckEmbedVal (p₁ + p₂) = grothendieckEmbedVal p₁ + grothendieckEmbedVal p₂
    rw [grothendieckEmbedVal_eq (p₁ + p₂) (u₀ + u₀), grothendieckEmbedVal_eq p₁ u₀,
      grothendieckEmbedVal_eq p₂ u₀, grothendieckMk_add, grothendieckMk_eq_iff]
    ac_rfl
  map_smul' a p := by
    let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
    ext
    rw [coe_smul_posRay]
    change grothendieckEmbedVal (a • p) = a.1 • grothendieckEmbedVal p
    rw [grothendieckEmbedVal_eq p u₀, smul_grothendieckMk_of_pos a.2, PositiveRange.smul_add_pos,
      ← grothendieckEmbedVal_eq (a • p) (a • u₀)]

@[simp]
theorem embedPosRange_coe {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P] (p : P) :
    ((embedPosRange P p) : GrothendieckDiff P) = grothendieckEmbedVal p := by
  unfold embedPosRange; rfl

/-- The canonical embedding `embedPosRange P : P ≃ (GrothendieckDiff P)_{>0}` is an order
embedding with respect to `posRangeLT`. -/
theorem embedPosRange_lt_iff {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    (p q : P) :
    (embedPosRange P p).1 < (embedPosRange P q).1 ↔ posRangeLT p q := by
  let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
  rw [embedPosRange_coe, embedPosRange_coe, grothendieckEmbedVal_eq p u₀,
    grothendieckEmbedVal_eq q u₀, grothendieckMk_lt_iff, posRangeLT_iff_ratio_lt_ratio u₀,
    posRangeLT_iff_ratio_lt_ratio u₀]
  simp only [posRangeRatio_add_left, Positive.coe_add]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every Grothendieck difference `[p, q]` decomposes as `ȷ(p) - ȷ(q)`. -/
theorem grothendieckMk_eq_sub_embed {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    (p q : P) :
    grothendieckMk p q = (embedPosRange P p).1 - (embedPosRange P q).1 := by
  let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
  rw [embedPosRange_coe, embedPosRange_coe, grothendieckEmbedVal_eq p u₀,
    grothendieckEmbedVal_eq q u₀, sub_eq_add_neg, neg_grothendieckMk, grothendieckMk_add,
    grothendieckMk_eq_iff]
  ac_rfl

/-- Two real linear functionals on `GrothendieckDiff P` are equal iff they agree on the image of
`embedPosRange P`. -/
theorem grothendieckDual_ext {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    {L₁ L₂ : Module.Dual ℝ (GrothendieckDiff P)}
    (h : ∀ p : P, L₁ (embedPosRange P p).1 = L₂ (embedPosRange P p).1) : L₁ = L₂ := by
  ext x
  induction x using GrothendieckDiff.inductionOn with | h p q =>
  rw [grothendieckMk_eq_sub_embed p q, map_sub, map_sub, h p, h q]

/-- Every positive range embeds canonically as the positive ray of a one-dimensional real ordered
vector space. -/
theorem prop_positiveRange_embedding (P : Type u) [Add P] [SMul PosReal P] [PositiveRange P] :
    ∃ (R : Type u) (_ : AddCommGroup R) (_ : Module ℝ R) (_ : LinearOrder R)
      (_ : IsOneDimOrderedSpace R), Nonempty (PosRangeIso P {r : R // r ∈ posRay R}) :=
  ⟨GrothendieckDiff P, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨embedPosRange P⟩⟩

/-- Canonical extension of an additive, `PosReal`-homogeneous map `φ : P → PosReal` to a strictly
positive linear functional in `dualPos (posRay (GrothendieckDiff P))`. -/
noncomputable def liftGrothendieckDual {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    (φ : P → PosReal)
    (hadd : ∀ p₁ p₂ : P, φ (p₁ + p₂) = φ p₁ + φ p₂)
    (hsmul : ∀ (a : PosReal) (p : P), φ (a • p) = a * φ p) :
    Module.Dual ℝ (GrothendieckDiff P) where
  toFun x := Quotient.lift (s := grothendieckSetoid P) (fun a : P × P ↦ (φ a.1).1 - (φ a.2).1)
    (fun a b hab ↦ by
      rw [grothendieckSetoid_rel] at hab
      have hv := congrArg (fun z ↦ (φ z).1) hab
      simp only [hadd, Positive.coe_add] at hv; linarith)
    x.toQuot
  map_add' := liftGrothendieckRaw_add φ hadd
  map_smul' := liftGrothendieckRaw_smul φ hadd hsmul

@[simp]
theorem liftGrothendieckDual_apply_embedVal {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    (φ : P → PosReal)
    (hadd : ∀ p₁ p₂ : P, φ (p₁ + p₂) = φ p₁ + φ p₂)
    (hsmul : ∀ (a : PosReal) (p : P), φ (a • p) = a * φ p) (p : P) :
    liftGrothendieckDual φ hadd hsmul (grothendieckEmbedVal p) = (φ p).1 := by
  let u₀ : P := Classical.choice (PositiveRange.nonempty (P := P))
  rw [grothendieckEmbedVal_eq p u₀]
  unfold liftGrothendieckDual grothendieckMk
  change (φ (u₀ + p)).1 - (φ u₀).1 = (φ p).1
  simp only [hadd, Positive.coe_add]; ring

theorem liftGrothendieckDual_apply_embed {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    (φ : P → PosReal)
    (hadd : ∀ p₁ p₂ : P, φ (p₁ + p₂) = φ p₁ + φ p₂)
    (hsmul : ∀ (a : PosReal) (p : P), φ (a • p) = a * φ p) (p : P) :
    liftGrothendieckDual φ hadd hsmul (embedPosRange P p).1 = (φ p).1 := by
  rw [embedPosRange_coe, liftGrothendieckDual_apply_embedVal]

theorem liftGrothendieckDual_mem_dualPos {P : Type u} [Add P] [SMul PosReal P] [PositiveRange P]
    (φ : P → PosReal)
    (hadd : ∀ p₁ p₂ : P, φ (p₁ + p₂) = φ p₁ + φ p₂)
    (hsmul : ∀ (a : PosReal) (p : P), φ (a • p) = a * φ p) :
    liftGrothendieckDual φ hadd hsmul ∈ dualPos (posRay (GrothendieckDiff P)) := by
  rw [mem_dualPos_iff]
  intro x hx
  let r : {r : GrothendieckDiff P // r ∈ posRay (GrothendieckDiff P)} := ⟨x, hx⟩
  have hr : (embedPosRange P ((embedPosRange P).symm r)).1 = x :=
    congrArg Subtype.val ((embedPosRange P).apply_symm_apply r)
  rw [← hr, liftGrothendieckDual_apply_embed]
  exact (φ ((embedPosRange P).symm r)).2

end EmbeddingAndDualLift

/-- Non-vacuous witness instantiating `PositiveRange` on the positive ray of `Fin 1 → ℝ` (a
carrier distinct from `PosReal`), verifying `posRange_add_right_cancel`, `embedPosRange`, and
`embedPosRange_lt_iff`. -/
theorem positiveRange_witness :
    ∃ (P : Type) (_ : Add P) (_ : SMul PosReal P) (_ : PositiveRange P) (p₁ p₂ q : P),
      p₁ ≠ p₂ ∧ posRangeLT p₁ p₂ ∧ (embedPosRange P p₁).1 < (embedPosRange P p₂).1 ∧
      (∀ x y : P, x + q = y + q → x = y) ∧
      embedPosRange P (p₁ + p₂) = embedPosRange P p₁ + embedPosRange P p₂ ∧
      (embedPosRange P).symm (embedPosRange P p₁) = p₁ := by
  let S : Set (Fin 1 → ℝ) := {v | 0 < v 0}
  have hS : IsOneDimPosRay S :=
    { finrank_eq_one := Module.finrank_fin_fun ℝ
      exists_generator := ⟨fun _ ↦ 1, by simp [S],
        fun h ↦ by simpa using congrFun h 0, fun w ↦
          ⟨fun hw ↦ ⟨w 0, hw, funext fun i ↦ by rw [Fin.eq_zero i]; simp⟩,
           fun ⟨c, hc, hwc⟩ ↦ by subst hwc; simpa [S] using hc⟩⟩ }
  let _ : Add {v : Fin 1 → ℝ // v ∈ S} := isOneDimPosRayAdd hS
  let _ : SMul PosReal {v : Fin 1 → ℝ // v ∈ S} := isOneDimPosRaySMul hS
  let _ : PositiveRange {v : Fin 1 → ℝ // v ∈ S} := positiveRange_of_isOneDimPosRay hS
  let p₁ : {v : Fin 1 → ℝ // v ∈ S} := ⟨fun _ ↦ 2, by simp [S]⟩
  let p₂ : {v : Fin 1 → ℝ // v ∈ S} := ⟨fun _ ↦ 3, by simp [S]⟩
  let q : {v : Fin 1 → ℝ // v ∈ S} := ⟨fun _ ↦ 5, by simp [S]⟩
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    have hv := congrFun (congrArg Subtype.val h) 0
    norm_num [p₁, p₂] at hv
  have hlt : posRangeLT p₁ p₂ := by
    rw [posRangeLT_iff_exists_add]
    refine ⟨⟨fun _ ↦ 1, by simp [S]⟩, Subtype.ext (funext fun i ↦ by
      rw [Fin.eq_zero i]; change (3 : ℝ) = 2 + 1; norm_num)⟩
  exact ⟨{v : Fin 1 → ℝ // v ∈ S}, inferInstance, inferInstance, inferInstance, p₁, p₂, q,
    hp12, hlt, (embedPosRange_lt_iff p₁ p₂).mpr hlt,
    fun x y hxy ↦ posRange_add_right_cancel hxy,
    (embedPosRange _).map_add p₁ p₂, (embedPosRange _).symm_apply_apply p₁⟩

end Papers.arxiv_2404_19305
