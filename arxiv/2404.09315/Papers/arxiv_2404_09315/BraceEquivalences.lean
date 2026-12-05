module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Civino and Valerio Fedele, "Binary bi-braces and applications to cryptography",
arXiv:2404.09315 (v1), https://arxiv.org/abs/2404.09315. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.GroupTheory.Holomorph.Basic
public import Papers.arxiv_2404_09315.Foundations

import Mathlib.Algebra.QuadraticAlgebra.Basic

open scoped NonUnitalAlgEquiv

/-!
# Equivalences Between Braces, Radical Algebras, and Regular Subgroups

This module formalizes the correspondences linking circle groups and regular subgroups, Rump's
correspondence between two-sided braces and radical rings/algebras, the Catino--Rizzo and
Caranti--Dalla Volta--Sala correspondences for $F$-braces, commutative radical $F$-algebras, and
regular subgroups of $\mathrm{AGL}(R)$, Caranti's holomorph characterization of bi-skew braces, and
the Stefanello--Trappeniers and Childs characterizations of bi-skew radical and nilpotent rings.

## Main declarations

- **Regular circle-group base**: `regPerm`, `CircGroupOn`, `circGroupOfRegularSubgroup`,
  `circGroupEquivRegularSubgroup`, `leftTransSubgroup_circGroupOfRegularSubgroup`.
- **Rump correspondence & scalar laws**: `TwoSidedBraceOn`, `RadicalRingOn`,
  `twoSidedBraceEquivRadicalRing`, `BraceRing`, `CircleBrace`,
  `smul_circ_right_iff_mul_smul`, `smul_circ_left_iff_smul_mul`, `TwoSidedFieldBraceOn`,
  `RadicalAlgebraOn`, `twoSidedFieldBraceEquivRadicalAlgebra`,
  `exists_twoSidedBrace_smul_right_not_smul_left`.
- **Catino--Rizzo & Caranti--Dalla Volta--Sala**: `RegularAGLSubgroup`, `FieldBraceOn`,
  `fieldBraceEquivRegularAGL`, `fieldBrace_iso_iff_gl_conj`, `RightFieldBraceOn`,
  `rightFieldBraceEquivFieldBrace`, `rightFieldBraceEquivRegularAGL`, `f2NonTwoSidedCirc`,
  `nonTwoSidedLeftF2Brace`, `nonTwoSidedLeftF2Brace_not_rightBrace`,
  `nonTwoSidedLeftF2Brace_rightTrans_not_mem_agl`, `nonTwoSidedLeftF2Brace_not_from_radicalRing`,
  `CommRadicalAlgebraOn`, `AbelianRegularAGLSubgroup`, `commAlgOfAbelianRegularAGL`,
  `commRadicalAlgebraEquivAbelianRegularAGL`, `commRadicalAlgebra_iso_iff_gl_conj`.
- **Holomorph & bi-skew radical rings**: `leftAddTranslation`, `leftAddTranslationGroup`,
  `leftAddTranslationGroup_eq_addTranslationGroup`, `holSubgroup`,
  `holomorphMulEquivHolSubgroup`, `holSubgroup_eq_normalizer_leftAddTranslationGroup`,
  `BiSkewBraceOn`, `NormRegularHolSubgroup`,
  `biSkewBraceEquivNormRegularHol`, `isBiSkewBrace_circleBrace_iff`, `powSucc`, `tupleMul`,
  `IsNilpotentRing`, `IsNilpotentRing.toIsRadicalRing`,
  `isBiSkewBrace_circleBrace_of_isNilpotentRing`.

## Source correspondence

- `arXiv:2404.09315v1`, `AutBiMinimalU.tex`: `tca05`, `Rump`,
  `thm:CR`, `Tcaranti`, `Tchilds`, and `theoremST23`.
-/

@[expose] public section

namespace Papers.arxiv_2404_09315

/-! ### 0. Helpers and regular circle-group base -/

private lemma add_self_zero {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (x : R) :
    x + x = 0 := by
  simpa [add_smul] using (show ((1 : ZMod 2) + 1) • x = 0 from zero_smul (ZMod 2) x)
private lemma perm_apply_inv {X : Type*} (f : Equiv.Perm X) (x : X) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x
private lemma perm_inv_apply {X : Type*} (f : Equiv.Perm X) (x : X) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x
private lemma add_sub_cancel_circ {G : Type*} [AddCommGroup G] (x y u : G) :
    x + y + (u - x - y) = u := by abel
private lemma add_sub_cancel_mul {G : Type*} [AddCommGroup G] (x y u : G) :
    x + y + u - x - y = u := by abel

section RegPerm
variable {R : Type*} [Zero R] {T : Subgroup (Equiv.Perm R)} (hreg : IsRegularSubgroup T)
/-- The unique permutation $\sigma_a \in T$ mapping $0 \mapsto a$ for a regular subgroup `T`. -/
noncomputable def regPerm (a : R) : Equiv.Perm R := (Classical.choose (hreg 0 a)).1
/-- Membership of `regPerm hreg a` in `T`. -/
theorem regPerm_mem (a : R) : regPerm hreg a ∈ T := (Classical.choose (hreg 0 a)).2
@[simp, grind =] theorem regPerm_zero_apply (a : R) : regPerm hreg a 0 = a :=
  (Classical.choose_spec (hreg 0 a)).1
/-- Uniqueness characterization of `regPerm`. -/
theorem regPerm_eq_of_mem_of_apply_zero {σ : Equiv.Perm R} {a : R} (hmem : σ ∈ T) (h0 : σ 0 = a) :
    σ = regPerm hreg a := congrArg Subtype.val ((Classical.choose_spec (hreg 0 a)).2 ⟨σ, hmem⟩ h0)
@[simp, grind =] theorem regPerm_zero : regPerm hreg 0 = 1 :=
  (regPerm_eq_of_mem_of_apply_zero hreg T.one_mem rfl).symm
/-- Every permutation $\sigma$ in a regular subgroup equals `regPerm hreg (σ 0)`. -/
theorem eq_regPerm_apply_zero {σ : Equiv.Perm R} (hmem : σ ∈ T) :
    σ = regPerm hreg (σ 0) := regPerm_eq_of_mem_of_apply_zero hreg hmem rfl
end RegPerm

/-- A group operation `circ` with identity `0` on a pointed type `(B, 0)`. -/
@[ext] structure CircGroupOn (B : Type*) [Zero B] where
  /-- Circle operation $\circ$. -/ circ : B → B → B
  /-- Associativity. -/ circ_assoc : ∀ a b c : B, circ (circ a b) c = circ a (circ b c)
  /-- Left identity. -/ zero_circ : ∀ a : B, circ 0 a = a
  /-- Right identity. -/ circ_zero : ∀ a : B, circ a 0 = a
  /-- Two-sided $\circ$-inverses. -/ exists_circ_inv : ∀ a : B, ∃ b : B, circ a b = 0 ∧ circ b a = 0

namespace CircGroupOn
variable {B : Type*} [Zero B] (s : CircGroupOn B)
/-- The unique $\circ$-inverse of `a` in `CircGroupOn B`. -/
noncomputable def circInv (a : B) : B := Classical.choose (s.exists_circ_inv a)
@[simp, grind =] theorem circ_circInv (a : B) : s.circ a (s.circInv a) = 0 :=
  (Classical.choose_spec (s.exists_circ_inv a)).1
@[simp, grind =] theorem circInv_circ (a : B) : s.circ (s.circInv a) a = 0 :=
  (Classical.choose_spec (s.exists_circ_inv a)).2
/-- Left circle translation $\sigma_a : x \mapsto a \circ x$. -/
noncomputable def leftTrans (a : B) : Equiv.Perm B where
  toFun x := s.circ a x; invFun x := s.circ (s.circInv a) x
  left_inv x := by dsimp only; rw [← s.circ_assoc, s.circInv_circ, s.zero_circ]
  right_inv x := by dsimp only; rw [← s.circ_assoc, s.circ_circInv, s.zero_circ]
@[simp, grind =] theorem leftTrans_apply (a x : B) : s.leftTrans a x = s.circ a x := rfl
/-- The regular subgroup $\{x \mapsto a \circ x \mid a \in B\} \le \mathrm{Sym}(B)$. -/
noncomputable def leftTransSubgroup : Subgroup (Equiv.Perm B) where
  carrier := {σ | ∃ a : B, σ = s.leftTrans a}
  one_mem' := ⟨0, by ext x; simp [s.zero_circ]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨s.circ a b, by ext x; simp [Equiv.Perm.mul_apply, s.circ_assoc]⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩; exact ⟨s.circInv a, by
      ext x; apply (s.leftTrans a).injective
      change s.circ a ((s.leftTrans a)⁻¹ x) = s.circ a (s.circ (s.circInv a) x)
      rw [← s.circ_assoc, s.circ_circInv, s.zero_circ]; exact perm_apply_inv (s.leftTrans a) x⟩
@[simp, grind =] theorem mem_leftTransSubgroup_iff {σ : Equiv.Perm B} :
    σ ∈ s.leftTransSubgroup ↔ ∃ a : B, σ = s.leftTrans a := Iff.rfl
/-- `s.leftTransSubgroup` acts regularly on `B`. -/
theorem leftTransSubgroup_isRegular : IsRegularSubgroup s.leftTransSubgroup := by
  intro x y; refine ⟨⟨s.leftTrans (s.circ y (s.circInv x)), ⟨_, rfl⟩⟩, ?_, ?_⟩
  · change s.circ (s.circ y (s.circInv x)) x = y; rw [s.circ_assoc, s.circInv_circ, s.circ_zero]
  · rintro ⟨_, ⟨a, rfl⟩⟩ ha; apply Subtype.ext
    have hax : s.circ a x = y := ha
    rw [show a = s.circ y (s.circInv x) by rw [← hax, s.circ_assoc, s.circ_circInv, s.circ_zero]]
end CircGroupOn

/-- Circle group structure reconstructed from a regular subgroup of $\mathrm{Sym}(B)$. -/
noncomputable def circGroupOfRegularSubgroup {B : Type*} [Zero B] {T : Subgroup (Equiv.Perm B)}
    (hreg : IsRegularSubgroup T) : CircGroupOn B where
  circ a b := regPerm hreg a b
  circ_assoc a b c := by
    have hmul : regPerm hreg a * regPerm hreg b = regPerm hreg (regPerm hreg a b) :=
      regPerm_eq_of_mem_of_apply_zero hreg (T.mul_mem (regPerm_mem hreg a) (regPerm_mem hreg b))
        (by simp [Equiv.Perm.mul_apply])
    rw [← hmul]; rfl
  zero_circ a := by simp
  circ_zero a := regPerm_zero_apply hreg a
  exists_circ_inv a := by
    let b := (regPerm hreg a)⁻¹ 0
    have hb : (regPerm hreg a)⁻¹ = regPerm hreg b :=
      regPerm_eq_of_mem_of_apply_zero hreg (T.inv_mem (regPerm_mem hreg a)) rfl
    refine ⟨b, perm_apply_inv (regPerm hreg a) 0, ?_⟩
    rw [← hb]; nth_rw 2 [← regPerm_zero_apply hreg a]; exact perm_inv_apply (regPerm hreg a) 0
@[simp, grind =] theorem circGroupOfRegularSubgroup_circ {B : Type*} [Zero B]
    {T : Subgroup (Equiv.Perm B)} (hreg : IsRegularSubgroup T) (a b : B) :
    (circGroupOfRegularSubgroup hreg).circ a b = regPerm hreg a b := rfl

/-- Canonical bijection between group structures with identity `0` on `B` and regular subgroups
of $\mathrm{Sym}(B)$. -/
noncomputable def circGroupEquivRegularSubgroup (B : Type*) [Zero B] :
    CircGroupOn B ≃ {T : Subgroup (Equiv.Perm B) // IsRegularSubgroup T} where
  toFun s := ⟨s.leftTransSubgroup, s.leftTransSubgroup_isRegular⟩
  invFun T := circGroupOfRegularSubgroup T.2
  left_inv s := by
    ext a b
    exact (congrArg (fun f : Equiv.Perm B ↦ f b)
      (regPerm_eq_of_mem_of_apply_zero s.leftTransSubgroup_isRegular
        ⟨a, rfl⟩ (by simp [s.circ_zero]))).symm
  right_inv T := by
    apply Subtype.ext; ext σ; rw [CircGroupOn.mem_leftTransSubgroup_iff]; constructor
    · rintro ⟨a, rfl⟩; exact (show (circGroupOfRegularSubgroup T.2).leftTrans a = regPerm T.2 a by
        ext x; rfl) ▸ regPerm_mem T.2 a
    · intro hσ; refine ⟨σ 0, ?_⟩; ext x
      change σ x = regPerm T.2 (σ 0) x
      exact congrArg (fun f : Equiv.Perm B ↦ f x) (eq_regPerm_apply_zero T.2 hσ)

/-- Reconstructing `leftTransSubgroup` from `circGroupOfRegularSubgroup` recovers `T`. -/
theorem leftTransSubgroup_circGroupOfRegularSubgroup {B : Type*} [Zero B]
    {T : Subgroup (Equiv.Perm B)} (hreg : IsRegularSubgroup T) :
    (circGroupOfRegularSubgroup hreg).leftTransSubgroup = T :=
  congrArg Subtype.val ((circGroupEquivRegularSubgroup B).apply_symm_apply ⟨T, hreg⟩)

/-! ### 1. Rump's correspondence between two-sided braces and radical rings -/

section RumpCorrespondence

/-- A **two-sided brace** structure on a fixed abelian group `(B, +)`. -/
@[ext] structure TwoSidedBraceOn (B : Type*) [AddCommGroup B] extends CircGroupOn B where
  /-- Left brace law. -/ circ_add_add_self : ∀ a b c : B, circ a (b + c) + a = circ a b + circ a c
  /-- Right brace law. -/ add_circ : ∀ a b c : B, circ (a + b) c = circ a c - c + circ b c

/-- A **radical ring** structure on a fixed abelian group `(B, +)`. -/
@[ext] structure RadicalRingOn (B : Type*) [AddCommGroup B] where
  /-- Ring multiplication $\cdot$. -/ mul : B → B → B
  /-- Left distributivity. -/ mul_add : ∀ a b c : B, mul a (b + c) = mul a b + mul a c
  /-- Right distributivity. -/ add_mul : ∀ a b c : B, mul (a + b) c = mul a c + mul b c
  /-- Associativity. -/ mul_assoc : ∀ a b c : B, mul (mul a b) c = mul a (mul b c)
  /-- Two-sided circle inverses. -/
  exists_circleInv : ∀ a : B, ∃ b : B, a + b + mul a b = 0 ∧ b + a + mul b a = 0

namespace RadicalRingOn
variable {B : Type*} [AddCommGroup B] (A : RadicalRingOn B)
@[simp, grind =] theorem zero_mul (b : B) : A.mul 0 b = 0 :=
  add_left_cancel (a := A.mul 0 b) (by simpa [add_zero] using (A.add_mul 0 0 b).symm)
@[simp, grind =] theorem mul_zero (a : B) : A.mul a 0 = 0 :=
  add_left_cancel (a := A.mul a 0) (by simpa [add_zero] using (A.mul_add a 0 0).symm)
/-- Wrapper equipping `B` with the `NonUnitalRing` and `IsRadicalRing` instances of `A`. -/
structure WithRing (A : RadicalRingOn B) where
  /-- Wrap an element of `B` into `WithRing A`. -/ ofB ::
  /-- Unwrap an element of `WithRing A` to `B`. -/ toB : B
namespace WithRing
variable {A : RadicalRingOn B}
@[ext] theorem ext {x y : A.WithRing} (h : x.toB = y.toB) : x = y := by cases x; cases y; congr
/-- `NonUnitalRing` structure on `WithRing A`. -/
instance instNonUnitalRing : NonUnitalRing A.WithRing where
  zero := ofB 0; add x y := ofB (x.toB + y.toB); neg x := ofB (-x.toB)
  sub x y := ofB (x.toB - y.toB); nsmul n x := ofB (n • x.toB); zsmul n x := ofB (n • x.toB)
  mul x y := ofB (A.mul x.toB y.toB); add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _); add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ n _ := ext (succ_nsmul _ n)
  zsmul_zero' _ := ext (zero_zsmul _); zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _); zero_mul _ := ext (A.zero_mul _)
  left_distrib _ _ _ := ext (A.mul_add _ _ _); right_distrib _ _ _ := ext (A.add_mul _ _ _)
  mul_zero _ := ext (A.mul_zero _); mul_assoc _ _ _ := ext (A.mul_assoc _ _ _)
/-- `IsRadicalRing` instance on `WithRing A`. -/
instance instIsRadicalRing : IsRadicalRing A.WithRing where
  exists_circleInv x := let ⟨y, h₁, h₂⟩ := A.exists_circleInv x.toB; ⟨ofB y, ext h₁, ext h₂⟩
end WithRing
end RadicalRingOn

/-- Rump's mutual bijection between two-sided braces and radical rings on `(B, +)`. -/
def twoSidedBraceEquivRadicalRing (B : Type*) [AddCommGroup B] :
    TwoSidedBraceOn B ≃ RadicalRingOn B where
  toFun s :=
    { mul := fun x y ↦ s.circ x y - x - y
      mul_add := fun a b c ↦ by rw [eq_sub_of_add_eq (s.circ_add_add_self a b c)]; abel
      add_mul := fun a b c ↦ by rw [s.add_circ]; abel
      mul_assoc := fun a b c ↦ by
        have hma : ∀ x y z, s.circ x (y + z) - x - (y + z) =
            (s.circ x y - x - y) + (s.circ x z - x - z) := fun x y z ↦ by
          rw [eq_sub_of_add_eq (s.circ_add_add_self x y z)]; abel
        have ham : ∀ x y z, s.circ (x + y) z - (x + y) - z =
            (s.circ x z - x - z) + (s.circ y z - y - z) := fun x y z ↦ by rw [s.add_circ]; abel
        have hrec : ∀ x y, s.circ x y = x + y + (s.circ x y - x - y) := fun x y ↦
          (add_sub_cancel_circ x y (s.circ x y)).symm
        have hl : s.circ (s.circ a b) c = a + b + c + (s.circ a b - a - b) + (s.circ a c - a - c) +
            (s.circ b c - b - c) + (s.circ (s.circ a b - a - b) c - (s.circ a b - a - b) - c) := by
          rw [hrec (s.circ a b) c, hrec a b, ham (a + b) (s.circ a b - a - b) c, ham a b c]; abel_nf
        have hr : s.circ a (s.circ b c) = a + b + c + (s.circ a b - a - b) + (s.circ a c - a - c) +
            (s.circ b c - b - c) + (s.circ a (s.circ b c - b - c) - a - (s.circ b c - b - c)) := by
          rw [hrec a (s.circ b c), hrec b c, hma a (b + c) (s.circ b c - b - c), hma a b c]; abel_nf
        exact add_left_cancel (hl.symm.trans ((s.circ_assoc a b c).trans hr))
      exists_circleInv := fun a ↦ by
        obtain ⟨b, h₁, h₂⟩ := s.exists_circ_inv a
        exact ⟨b, (add_sub_cancel_circ a b (s.circ a b)).trans h₁,
          (add_sub_cancel_circ b a (s.circ b a)).trans h₂⟩ }
  invFun A :=
    { circ := fun x y ↦ x + y + A.mul x y
      circ_assoc := fun a b c ↦ by simp only [A.add_mul, A.mul_add, A.mul_assoc]; abel
      zero_circ := fun a ↦ by rw [zero_add, A.zero_mul, add_zero]
      circ_zero := fun a ↦ by rw [add_zero, A.mul_zero, add_zero]
      exists_circ_inv := A.exists_circleInv
      circ_add_add_self := fun a b c ↦ by rw [A.mul_add]; abel
      add_circ := fun a b c ↦ by rw [A.add_mul]; abel }
  left_inv s := by ext x y; exact add_sub_cancel_circ x y (s.circ x y)
  right_inv A := by ext x y; exact add_sub_cancel_mul x y (A.mul x y)

@[simp, grind =] theorem twoSidedBraceEquivRadicalRing_apply_mul {B : Type*} [AddCommGroup B]
    (s : TwoSidedBraceOn B) (x y : B) :
    (twoSidedBraceEquivRadicalRing B s).mul x y = s.circ x y - x - y := rfl
@[simp, grind =] theorem twoSidedBraceEquivRadicalRing_symm_apply_circ {B : Type*} [AddCommGroup B]
    (A : RadicalRingOn B) (x y : B) :
    ((twoSidedBraceEquivRadicalRing B).symm A).circ x y = x + y + A.mul x y := rfl

/-- Type wrapper equipping any two-sided brace `[LeftBrace B] [IsTwoSidedBrace B]` with its Rump
radical ring product $x \cdot y = x \circ y - x - y$. -/
structure BraceRing (B : Type*) where
  /-- Wrap an element of `B` into `BraceRing B`. -/ ofBrace ::
  /-- Unwrap an element of `BraceRing B` to `B`. -/ toBrace : B

namespace BraceRing
variable {B : Type*}

/-- Extensionality for `BraceRing`. -/
@[ext] theorem ext {x y : BraceRing B} (h : x.toBrace = y.toBrace) : x = y := by
  cases x; cases y; congr

/-- Equivalence between `BraceRing B` and `B`. -/
def equiv (B : Type*) : BraceRing B ≃ B := ⟨toBrace, ofBrace, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional formula for `BraceRing.equiv`. -/
theorem equiv_def (B : Type*) : equiv B = ⟨toBrace, ofBrace, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : BraceRing B) : equiv B x = x.toBrace := rfl
@[simp, grind =] theorem equiv_symm_apply (x : B) : (equiv B).symm x = ofBrace x := rfl

/-- Associated `NonUnitalRing` instance on `BraceRing B` with $x \cdot y = x \circ y - x - y$. -/
instance instNonUnitalRing [LeftBrace B] [IsTwoSidedBrace B] :
    NonUnitalRing (BraceRing B) where
  zero := ofBrace 0; add x y := ofBrace (x.toBrace + y.toBrace); neg x := ofBrace (-x.toBrace)
  sub x y := ofBrace (x.toBrace - y.toBrace); nsmul n x := ofBrace (n • x.toBrace)
  zsmul n x := ofBrace (n • x.toBrace)
  mul x y := ofBrace (x.toBrace * y.toBrace - x.toBrace - y.toBrace)
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ n _ := ext (succ_nsmul _ n); zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _); add_comm _ _ := ext (add_comm _ _)
  left_distrib x y z := ext (by
    change x.toBrace * (y.toBrace + z.toBrace) - x.toBrace - (y.toBrace + z.toBrace) =
      (x.toBrace * y.toBrace - x.toBrace - y.toBrace) +
        (x.toBrace * z.toBrace - x.toBrace - z.toBrace); rw [LeftBrace.mul_add]; abel)
  right_distrib x y z := ext (by
    change (x.toBrace + y.toBrace) * z.toBrace - (x.toBrace + y.toBrace) - z.toBrace =
      (x.toBrace * z.toBrace - x.toBrace - z.toBrace) +
        (y.toBrace * z.toBrace - y.toBrace - z.toBrace); rw [IsRightBrace.add_mul_right]; abel)
  zero_mul x := ext (by
    change (0 : B) * x.toBrace - 0 - x.toBrace = 0; rw [LeftBrace.zero_mul]; abel)
  mul_zero x := ext (by
    change x.toBrace * (0 : B) - x.toBrace - 0 = 0; rw [LeftBrace.mul_zero]; abel)
  mul_assoc x y z := ext (by
    let s : TwoSidedBraceOn B :=
      { circ := (· * ·), circ_assoc := mul_assoc, zero_circ := LeftBrace.zero_mul,
        circ_zero := LeftBrace.mul_zero,
        exists_circ_inv := fun a ↦ ⟨a⁻¹, by rw [mul_inv_cancel, LeftBrace.one_eq_zero],
          by rw [inv_mul_cancel, LeftBrace.one_eq_zero]⟩,
        circ_add_add_self := LeftBrace.mul_add_add_self, add_circ := IsRightBrace.add_mul_right }
    exact (twoSidedBraceEquivRadicalRing B s).mul_assoc x.toBrace y.toBrace z.toBrace)

@[simp, grind =] theorem toBrace_zero [LeftBrace B] [IsTwoSidedBrace B] :
    (0 : BraceRing B).toBrace = 0 := rfl
@[simp, grind =] theorem toBrace_add [LeftBrace B] [IsTwoSidedBrace B] (x y : BraceRing B) :
    (x + y).toBrace = x.toBrace + y.toBrace := rfl
@[simp, grind =] theorem toBrace_neg [LeftBrace B] [IsTwoSidedBrace B] (x : BraceRing B) :
    (-x).toBrace = -x.toBrace := rfl
@[simp, grind =] theorem toBrace_sub [LeftBrace B] [IsTwoSidedBrace B] (x y : BraceRing B) :
    (x - y).toBrace = x.toBrace - y.toBrace := rfl
@[simp, grind =] theorem toBrace_mul [LeftBrace B] [IsTwoSidedBrace B] (x y : BraceRing B) :
    (x * y).toBrace = x.toBrace * y.toBrace - x.toBrace - y.toBrace := rfl

/-- Recovery of the brace circle operation from `BraceRing` multiplication. -/
theorem mul_toBrace_eq_add [LeftBrace B] [IsTwoSidedBrace B] (x y : BraceRing B) :
    x.toBrace * y.toBrace = x.toBrace + y.toBrace + (x * y).toBrace := by
  rw [toBrace_mul]; abel

/-- `IsRadicalRing` instance on `BraceRing B`. -/
instance instIsRadicalRing [LeftBrace B] [IsTwoSidedBrace B] :
    IsRadicalRing (BraceRing B) where
  exists_circleInv x := ⟨ofBrace x.toBrace⁻¹, ext (by
    change x.toBrace + x.toBrace⁻¹ + (x.toBrace * x.toBrace⁻¹ - x.toBrace - x.toBrace⁻¹) = 0
    rw [mul_inv_cancel, LeftBrace.one_eq_zero]; abel), ext (by
    change x.toBrace⁻¹ + x.toBrace + (x.toBrace⁻¹ * x.toBrace - x.toBrace⁻¹ - x.toBrace) = 0
    rw [inv_mul_cancel, LeftBrace.one_eq_zero]; abel)⟩
end BraceRing

/-- Wrapper equipping any `[NonUnitalRing R] [IsRadicalRing R]` with its two-sided brace. -/
structure CircleBrace (R : Type*) where
  /-- Wrap an element of `R` into `CircleBrace R`. -/ ofRing ::
  /-- Unwrap an element of `CircleBrace R` to `R`. -/ toRing : R

namespace CircleBrace
variable {R : Type*}
@[ext] theorem ext {x y : CircleBrace R} (h : x.toRing = y.toRing) : x = y := by
  cases x; cases y; congr
/-- Additive commutative group structure on `CircleBrace R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (CircleBrace R) where
  zero := ofRing 0; add x y := ofRing (x.toRing + y.toRing); neg x := ofRing (-x.toRing)
  sub x y := ofRing (x.toRing - y.toRing); nsmul n x := ofRing (n • x.toRing)
  zsmul n x := ofRing (n • x.toRing); add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _); add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ n _ := ext (succ_nsmul _ n)
  zsmul_zero' _ := ext (zero_zsmul _); zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
/-- Circle group structure on `CircleBrace R`. -/
noncomputable instance instGroup [NonUnitalRing R] [IsRadicalRing R] : Group (CircleBrace R) where
  one := ofRing 0; mul x y := ofRing (circleMul x.toRing y.toRing)
  inv x := ofRing (circleInv x.toRing); mul_assoc _ _ _ := ext (circleMul_assoc _ _ _)
  one_mul _ := ext (zero_circleMul _); mul_one _ := ext (circleMul_zero _)
  inv_mul_cancel _ := ext (circleInv_circleMul _)
@[simp, grind =] theorem toRing_zero [AddCommGroup R] : (0 : CircleBrace R).toRing = 0 := rfl
@[simp, grind =] theorem toRing_add [AddCommGroup R] (x y : CircleBrace R) :
    (x + y).toRing = x.toRing + y.toRing := rfl
@[simp, grind =] theorem toRing_mul [NonUnitalRing R] [IsRadicalRing R] (x y : CircleBrace R) :
    (x * y).toRing = circleMul x.toRing y.toRing := rfl
@[simp, grind =] theorem toRing_inv [NonUnitalRing R] [IsRadicalRing R] (x : CircleBrace R) :
    x⁻¹.toRing = circleInv x.toRing := rfl
/-- Left brace structure on `CircleBrace R`. -/
noncomputable instance instLeftBrace [NonUnitalRing R] [IsRadicalRing R] :
    LeftBrace (CircleBrace R) where
  mul_add_add_self x y z :=
    ext (by simp only [toRing_add, toRing_mul, circleMul_apply, mul_add]; abel)
/-- Two-sided brace property of `CircleBrace R`. -/
instance instIsTwoSidedBrace [NonUnitalRing R] [IsRadicalRing R] :
    IsTwoSidedBrace (CircleBrace R) where
  add_mul_right x y z := ext (by
    change circleMul (x.toRing + y.toRing) z.toRing =
      circleMul x.toRing z.toRing - z.toRing + circleMul y.toRing z.toRing
    simp only [circleMul_apply, add_mul]; abel)
/-- Scalar module structure on `CircleBrace R`. -/
instance instModule {F : Type*} [Semiring F] [AddCommGroup R] [Module F R] :
    Module F (CircleBrace R) where
  smul δ x := ofRing (δ • x.toRing); one_smul _ := ext (one_smul F _)
  mul_smul _ _ _ := ext (smul_smul _ _ _).symm; smul_zero δ := ext (smul_zero δ)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul F _)
/-- Every radical `F`-algebra induces an `F`-brace structure on `CircleBrace R`. -/
instance instIsFieldBrace {F : Type*} [Field F] [NonUnitalRing R] [IsRadicalRing R]
    [Module F R] [SMulCommClass F R R] : IsFieldBrace F (CircleBrace R) where
  smul_mul δ a b := ext (by
    change δ • circleMul a.toRing b.toRing = circleMul a.toRing (δ • b.toRing) + (δ - 1) • a.toRing
    simp only [circleMul_apply, smul_add, mul_smul_comm, sub_smul, one_smul]; abel)
end CircleBrace

/-- For any two-sided brace `s` on an `F`-vector space `R`, the left `F`-brace scalar law is
equivalent to right $F$-linearity $a \cdot (\delta b) = \delta(a \cdot b)$. -/
theorem smul_circ_right_iff_mul_smul {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    (s : TwoSidedBraceOn R) :
    (∀ (δ : F) (a b : R), δ • s.circ a b = s.circ a (δ • b) + (δ - 1) • a) ↔
      (∀ (δ : F) (a b : R), (twoSidedBraceEquivRadicalRing R s).mul a (δ • b) =
        δ • (twoSidedBraceEquivRadicalRing R s).mul a b) := by
  simp only [twoSidedBraceEquivRadicalRing_apply_mul, smul_sub, sub_smul, one_smul]
  refine ⟨fun h δ a b ↦ by rw [h δ a b]; abel, fun h δ a b ↦ ?_⟩
  rw [← add_sub_cancel_circ (δ • a) (δ • b) (δ • s.circ a b), ← h δ a b]; abel

/-- For any two-sided brace `s` on an `F`-vector space `R`, the right `F`-brace scalar law is
equivalent to left $F$-linearity $(\delta a) \cdot b = \delta(a \cdot b)$. -/
theorem smul_circ_left_iff_smul_mul {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    (s : TwoSidedBraceOn R) :
    (∀ (δ : F) (a b : R), δ • s.circ a b = s.circ (δ • a) b + (δ - 1) • b) ↔
      (∀ (δ : F) (a b : R), (twoSidedBraceEquivRadicalRing R s).mul (δ • a) b =
        δ • (twoSidedBraceEquivRadicalRing R s).mul a b) := by
  simp only [twoSidedBraceEquivRadicalRing_apply_mul, smul_sub, sub_smul, one_smul]
  refine ⟨fun h δ a b ↦ by rw [h δ a b]; abel, fun h δ a b ↦ ?_⟩
  rw [← add_sub_cancel_circ (δ • a) (δ • b) (δ • s.circ a b), ← h δ a b]; abel

/-- A **two-sided `F`-brace** structure on an `F`-vector space `R`. -/
@[ext] structure TwoSidedFieldBraceOn (F R : Type*) [Field F] [AddCommGroup R] [Module F R] extends
    TwoSidedBraceOn R where
  /-- Left scalar law. -/
  smul_circ_right : ∀ (δ : F) (a b : R), δ • circ a b = circ a (δ • b) + (δ - 1) • a
  /-- Right scalar law. -/
  smul_circ_left : ∀ (δ : F) (a b : R), δ • circ a b = circ (δ • a) b + (δ - 1) • b

/-- An associative **radical `F`-algebra** structure on an `F`-vector space `R`. -/
@[ext] structure RadicalAlgebraOn (F R : Type*) [Field F] [AddCommGroup R] [Module F R] extends
    RadicalRingOn R where
  /-- Left $F$-linearity. -/ smul_mul : ∀ (δ : F) (a b : R), mul (δ • a) b = δ • mul a b
  /-- Right $F$-linearity. -/ mul_smul : ∀ (δ : F) (a b : R), mul a (δ • b) = δ • mul a b

/-- Mutual bijection between two-sided `F`-braces and associative radical `F`-algebras on `R`. -/
def twoSidedFieldBraceEquivRadicalAlgebra (F R : Type*) [Field F] [AddCommGroup R] [Module F R] :
    TwoSidedFieldBraceOn F R ≃ RadicalAlgebraOn F R where
  toFun s :=
    { toRadicalRingOn := twoSidedBraceEquivRadicalRing R s.toTwoSidedBraceOn
      smul_mul := (smul_circ_left_iff_smul_mul s.toTwoSidedBraceOn).mp s.smul_circ_left
      mul_smul := (smul_circ_right_iff_mul_smul s.toTwoSidedBraceOn).mp s.smul_circ_right }
  invFun A :=
    { toTwoSidedBraceOn := (twoSidedBraceEquivRadicalRing R).symm A.toRadicalRingOn
      smul_circ_right := (smul_circ_right_iff_mul_smul _).mpr (by simpa using A.mul_smul)
      smul_circ_left := (smul_circ_left_iff_smul_mul _).mpr (by simpa using A.smul_mul) }
  left_inv s := by
    apply TwoSidedFieldBraceOn.ext; ext x y; exact add_sub_cancel_circ x y (s.circ x y)
  right_inv A := by
    apply RadicalAlgebraOn.ext; ext x y; exact add_sub_cancel_mul x y (A.mul x y)

@[simp, grind =] theorem twoSidedFieldBraceEquivRadicalAlgebra_apply_mul {F R : Type*}
    [Field F] [AddCommGroup R] [Module F R] (s : TwoSidedFieldBraceOn F R) (x y : R) :
    (twoSidedFieldBraceEquivRadicalAlgebra F R s).mul x y = s.circ x y - x - y := rfl
@[simp, grind =] theorem twoSidedFieldBraceEquivRadicalAlgebra_symm_apply_circ {F R : Type*}
    [Field F] [AddCommGroup R] [Module F R] (A : RadicalAlgebraOn F R) (x y : R) :
    ((twoSidedFieldBraceEquivRadicalAlgebra F R).symm A).circ x y = x + y + A.mul x y := rfl

/-- Counterexample over $\mathbb{F}_4$ showing that the left $F$-brace scalar law on a two-sided
brace does not automatically imply left $F$-linearity of the associated radical ring product. -/
theorem exists_twoSidedBrace_smul_right_not_smul_left :
    ∃ (F : Type) (_ : Field F) (R : Type) (_ : AddCommGroup R) (_ : Module F R)
      (s : TwoSidedBraceOn R),
      (∀ (δ : F) (a b : R), δ • s.circ a b = s.circ a (δ • b) + (δ - 1) • a) ∧
      ¬ (∀ (δ : F) (a b : R), (twoSidedBraceEquivRadicalRing R s).mul (δ • a) b =
        δ • (twoSidedBraceEquivRadicalRing R s).mul a b) := by
  have hF4 : Fact (∀ r : ZMod 2, r ^ 2 ≠ (1 : ZMod 2) + 1 * r) := ⟨by decide⟩
  let F := QuadraticAlgebra (ZMod 2) 1 1; let R := Fin 3 → F
  let A : RadicalRingOn R :=
    { mul := fun x y i ↦ if i = 2 then star (x 0) * y 1 else 0
      mul_add := fun a b c ↦ funext fun i ↦ by
        change (if i = 2 then star (a 0) * (b 1 + c 1) else 0) = _ + _
        by_cases hi : i = 2 <;> simp [hi, mul_add]
      add_mul := fun a b c ↦ funext fun i ↦ by
        change (if i = 2 then star (a 0 + b 0) * c 1 else 0) = _ + _
        by_cases hi : i = 2 <;> simp [hi, star_add, add_mul]
      mul_assoc := fun a b c ↦ funext fun i ↦ by
        by_cases hi : i = 2 <;> simp [hi, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide]
      exists_circleInv := fun x ↦ ⟨fun i ↦ -x i + if i = 2 then star (x 0) * x 1 else 0,
        funext fun i ↦ by
          by_cases hi : i = 2
          · subst hi; change x 2 + (-x 2 + star (x 0) * x 1) +
              star (x 0) * (-x 1 + if (1 : Fin 3) = 2 then star (x 0) * x 1 else 0) = 0
            simp only [show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, add_zero]; ring
          · change x i + (-x i + if i = 2 then _ else 0) + (if i = 2 then _ else 0) = 0
            simp [hi],
        funext fun i ↦ by
          by_cases hi : i = 2
          · subst hi; change (-x 2 + star (x 0) * x 1) + x 2 +
              star (-x 0 + if (0 : Fin 3) = 2 then star (x 0) * x 1 else 0) * x 1 = 0
            simp only [show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, add_zero, star_neg]; ring
          · change (-x i + if i = 2 then _ else 0) + x i + (if i = 2 then _ else 0) = 0
            simp [hi]⟩ }
  refine ⟨F, inferInstance, R, inferInstance, inferInstance,
    (twoSidedBraceEquivRadicalRing R).symm A, ?_, ?_⟩
  · rw [smul_circ_right_iff_mul_smul]; intro δ a b; rw [Equiv.apply_symm_apply]
    exact funext fun i ↦ by
      change (if i = 2 then star (a 0) * (δ * b 1) else 0) =
        δ * (if i = 2 then star (a 0) * b 1 else 0); by_cases hi : i = 2 <;> simp [hi]; ring
  · intro h; let ω : F := ⟨0, 1⟩; have h2 := congrFun (h ω ![1, 0, 0] ![0, 1, 0]) 2
    rw [Equiv.apply_symm_apply] at h2
    have hω : star ω = ω := by
      change star (ω * 1) * 1 = ω * (star (1 : F) * 1) at h2; simpa using h2
    have hre := congrArg QuadraticAlgebra.re hω
    change (0 + 1 * 1 : ZMod 2) = 0 at hre; simp at hre

end RumpCorrespondence

/-! ### 2. Regular subgroups of `AGL(R)`: Catino--Rizzo and Caranti--Dalla Volta--Sala -/

section RegularAGL

/-- The family of regular subgroups of $\mathrm{AGL}_F(R)$. -/
abbrev RegularAGLSubgroup (F R : Type*) [Field F] [AddCommGroup R] [Module F R] :=
  {T : Subgroup (Equiv.Perm R) // T ≤ aglSubgroup F R ∧ IsRegularSubgroup T}

/-- A **(left) `F`-brace** structure on an `F`-vector space `R`. -/
@[ext] structure FieldBraceOn (F R : Type*) [Field F] [AddCommGroup R] [Module F R] extends
    CircGroupOn R where
  /-- Left brace law. -/ circ_add_add_self : ∀ a b c : R, circ a (b + c) + a = circ a b + circ a c
  /-- Left scalar law. -/
  smul_circ : ∀ (δ : F) (a b : R), δ • circ a b = circ a (δ • b) + (δ - 1) • a

namespace FieldBraceOn
variable {F R : Type*} [Field F] [AddCommGroup R] [Module F R] (s : FieldBraceOn F R)
private lemma lambda_comp (a b c : R) :
    s.circ (s.circ a b) c - s.circ a b = s.circ a (s.circ b c - b) - a := by
  have h1 := eq_sub_of_add_eq (s.circ_add_add_self a b (s.circ b c - b))
  rw [add_sub_cancel] at h1; rw [s.circ_assoc, h1]; abel
/-- The $F$-linear automorphism $\lambda_a : x \mapsto a \circ x - a$. -/
noncomputable def lambdaLinEquiv (a : R) : R ≃ₗ[F] R where
  toFun x := s.circ a x - a; invFun x := s.circ (s.circInv a) x - s.circInv a
  map_add' x y := by rw [eq_sub_of_add_eq (s.circ_add_add_self a x y)]; abel
  map_smul' δ x := by
    simp only [RingHom.id_apply]; have h := s.smul_circ δ a x; rw [sub_smul, one_smul] at h
    calc s.circ a (δ • x) - a = (s.circ a (δ • x) + (δ • a - a)) - δ • a := by abel
      _ = δ • s.circ a x - δ • a := by rw [← h]
      _ = δ • (s.circ a x - a) := (smul_sub δ (s.circ a x) a).symm
  left_inv x := by dsimp only; rw [← s.lambda_comp, s.circInv_circ, s.zero_circ, sub_zero]
  right_inv x := by dsimp only; rw [← s.lambda_comp, s.circ_circInv, s.zero_circ, sub_zero]
/-- Regular subgroup $\{x \mapsto a \circ x \mid a \in R\} \le \mathrm{AGL}_F(R)$ of `s`. -/
noncomputable def toRegularAGL : RegularAGLSubgroup F R :=
  ⟨s.leftTransSubgroup,
   by rintro _ ⟨a, rfl⟩; exact ⟨s.lambdaLinEquiv a, a, fun x ↦ by
        change s.circ a x = (s.circ a x - a) + a; abel⟩,
   s.leftTransSubgroup_isRegular⟩
end FieldBraceOn

/-- Catino--Rizzo bijection between left `F`-braces on `R` and regular subgroups of
$\mathrm{AGL}_F(R)$, via left circle translations $\sigma_a : x \mapsto a \circ x$. -/
noncomputable def fieldBraceEquivRegularAGL (F R : Type*) [Field F] [AddCommGroup R] [Module F R] :
    FieldBraceOn F R ≃ RegularAGLSubgroup F R where
  toFun s := s.toRegularAGL
  invFun T :=
    { toCircGroupOn := circGroupOfRegularSubgroup T.2.2
      circ_add_add_self := fun a b c ↦ by
        obtain ⟨L, d, hL⟩ := T.2.1 (regPerm_mem T.2.2 a)
        rw [show d = a by simpa [hL] using regPerm_zero_apply T.2.2 a] at hL
        simp only [circGroupOfRegularSubgroup_circ, hL, map_add]; abel
      smul_circ := fun δ a b ↦ by
        obtain ⟨L, d, hL⟩ := T.2.1 (regPerm_mem T.2.2 a)
        rw [show d = a by simpa [hL] using regPerm_zero_apply T.2.2 a] at hL
        simp only [circGroupOfRegularSubgroup_circ, hL, smul_add, map_smul, sub_smul, one_smul]
        abel }
  left_inv s := FieldBraceOn.ext <|
    congrArg CircGroupOn.circ ((circGroupEquivRegularSubgroup R).left_inv s.toCircGroupOn)
  right_inv T := Subtype.ext (leftTransSubgroup_circGroupOfRegularSubgroup T.2.2)

@[simp, grind =] theorem fieldBraceEquivRegularAGL_apply {F R : Type*} [Field F] [AddCommGroup R]
    [Module F R] (s : FieldBraceOn F R) : fieldBraceEquivRegularAGL F R s = s.toRegularAGL := rfl
@[simp, grind =] theorem fieldBraceEquivRegularAGL_symm_circ {F R : Type*} [Field F]
    [AddCommGroup R] [Module F R] (T : RegularAGLSubgroup F R) (a b : R) :
    ((fieldBraceEquivRegularAGL F R).symm T).circ a b = regPerm T.2.2 a b := rfl

/-- Under the Catino--Rizzo correspondence, two left `F`-braces on `R` are isomorphic via an
`F`-linear automorphism if and only if their regular subgroups are `GL_F(R)`-conjugate. -/
theorem fieldBrace_iso_iff_gl_conj {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    (s₁ s₂ : FieldBraceOn F R) :
    (∃ β : R ≃ₗ[F] R, ∀ a b : R, β (s₁.circ a b) = s₂.circ (β a) (β b)) ↔
      ∃ g ∈ glSubgroup F R,
        (fieldBraceEquivRegularAGL F R s₁).1.map (MulAut.conj g).toMonoidHom =
          (fieldBraceEquivRegularAGL F R s₂).1 := by
  change _ ↔ ∃ g ∈ glSubgroup F R,
    s₁.leftTransSubgroup.map (MulAut.conj g).toMonoidHom = s₂.leftTransSubgroup
  constructor
  · rintro ⟨β, hβ⟩; refine ⟨β.toEquiv, ⟨β, fun _ ↦ rfl⟩, ?_⟩
    ext σ; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      CircGroupOn.mem_leftTransSubgroup_iff]; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; refine ⟨β a, ?_⟩; ext x
      change β (s₁.circ a (β.symm x)) = s₂.circ (β a) x; rw [hβ, β.apply_symm_apply]
    · rintro ⟨b, rfl⟩; refine ⟨s₁.leftTrans (β.symm b), ⟨β.symm b, rfl⟩, ?_⟩; ext x
      change β (s₁.circ (β.symm b) (β.symm x)) = s₂.circ b x; simp [hβ]
  · rintro ⟨g, ⟨β, hg⟩, hmap⟩
    have hginv : ∀ x, g⁻¹ x = β.symm x := fun x ↦
      g.injective (by rw [perm_apply_inv, hg, β.apply_symm_apply])
    refine ⟨β, fun a b ↦ ?_⟩
    have hmem : g * s₁.leftTrans a * g⁻¹ ∈ s₂.leftTransSubgroup := by
      rw [← hmap]; exact ⟨s₁.leftTrans a, ⟨a, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := (CircGroupOn.mem_leftTransSubgroup_iff s₂.toCircGroupOn).mp hmem
    have hc0 : c = β a := by
      have h0 := congrArg (fun f : Equiv.Perm R ↦ f 0) hc
      change g (s₁.circ a (g⁻¹ 0)) = s₂.circ c 0 at h0
      rwa [hginv, map_zero, s₁.circ_zero, hg, s₂.circ_zero, eq_comm] at h0
    subst hc0; have hb := congrArg (fun f : Equiv.Perm R ↦ f (β b)) hc
    change g (s₁.circ a (g⁻¹ (β b))) = s₂.circ (β a) (β b) at hb
    rwa [hginv, β.symm_apply_apply, hg] at hb

/-- A **right `F`-brace** structure on `R`, for which right translations lie in `AGL_F(R)`. -/
@[ext] structure RightFieldBraceOn (F R : Type*) [Field F] [AddCommGroup R] [Module F R] extends
    CircGroupOn R where
  /-- Right brace law. -/ add_circ : ∀ a b c : R, circ (a + b) c = circ a c - c + circ b c
  /-- Right scalar law. -/
  smul_circ_left : ∀ (δ : F) (a b : R), δ • circ a b = circ (δ • a) b + (δ - 1) • b

/-- Opposite bijection between right `F`-braces and left `F`-braces on `R`. -/
def rightFieldBraceEquivFieldBrace (F R : Type*) [Field F] [AddCommGroup R] [Module F R] :
    RightFieldBraceOn F R ≃ FieldBraceOn F R where
  toFun s :=
    { circ := fun a b ↦ s.circ b a, circ_assoc := fun a b c ↦ (s.circ_assoc c b a).symm,
      zero_circ := s.circ_zero, circ_zero := s.zero_circ,
      exists_circ_inv := fun a ↦ by obtain ⟨b, h₁, h₂⟩ := s.exists_circ_inv a; exact ⟨b, h₂, h₁⟩,
      circ_add_add_self := fun a b c ↦ by rw [s.add_circ]; abel,
      smul_circ := fun δ a b ↦ s.smul_circ_left δ b a }
  invFun s :=
    { circ := fun a b ↦ s.circ b a, circ_assoc := fun a b c ↦ (s.circ_assoc c b a).symm,
      zero_circ := s.circ_zero, circ_zero := s.zero_circ,
      exists_circ_inv := fun a ↦ by obtain ⟨b, h₁, h₂⟩ := s.exists_circ_inv a; exact ⟨b, h₂, h₁⟩,
      add_circ := fun a b c ↦ by rw [eq_sub_of_add_eq (s.circ_add_add_self c a b)]; abel,
      smul_circ_left := fun δ a b ↦ s.smul_circ δ b a }
  left_inv _ := rfl; right_inv _ := rfl

/-- Bijection between right `F`-braces on `R` and regular subgroups of $\mathrm{AGL}_F(R)$,
sending $s$ to $\{x \mapsto x \circ y \mid y \in R\}$. -/
noncomputable def rightFieldBraceEquivRegularAGL (F R : Type*) [Field F] [AddCommGroup R]
    [Module F R] : RightFieldBraceOn F R ≃ RegularAGLSubgroup F R :=
  (rightFieldBraceEquivFieldBrace F R).trans (fieldBraceEquivRegularAGL F R)

/-! #### Concrete counterexample on $\mathbb{F}_2^3$: non-two-sided left $\mathbb{F}_2$-brace -/

/-- Explicit non-two-sided left $\mathbb{F}_2$-brace operation on $\mathbb{F}_2^3$. -/
def f2NonTwoSidedCirc (a b : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![a 0 + b 0 + a 2 * b 1 + (a 1 + a 0 * a 2) * b 2,
    a 1 + b 1 + (a 0 + a 1 + a 1 * a 2) * b 2, a 2 + b 2]

/-- A concrete left $\mathbb{F}_2$-brace on $\mathbb{F}_2^3$ whose left translations form a regular
subgroup of $\mathrm{AGL}(\mathbb{F}_2^3)$, while its right translations do not lie in
$\mathrm{AGL}(\mathbb{F}_2^3)$ and its star product is not a radical ring product. -/
def nonTwoSidedLeftF2Brace : FieldBraceOn (ZMod 2) (Fin 3 → ZMod 2) where
  circ := f2NonTwoSidedCirc
  circ_assoc a b c := by
    have hc0 : ∀ a0 a1 a2 b0 b1 b2 : ZMod 2,
        (a1 + b1 + (a0 + a1 + a1 * a2) * b2) +
            (a0 + b0 + a2 * b1 + (a1 + a0 * a2) * b2) * (a2 + b2) =
          (b1 + b0 * b2) + a2 * (b0 + b1 + b1 * b2) + (a1 + a0 * a2) := by decide
    have hc1 : ∀ a0 a1 a2 b0 b1 b2 : ZMod 2,
        (a0 + b0 + a2 * b1 + (a1 + a0 * a2) * b2) + (a1 + b1 + (a0 + a1 + a1 * a2) * b2) +
            (a1 + b1 + (a0 + a1 + a1 * a2) * b2) * (a2 + b2) =
          (b0 + b1 + b1 * b2) + (a0 + a1 + a1 * a2) := by decide
    ext i; fin_cases i
    · dsimp [f2NonTwoSidedCirc]; rw [hc0 (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)]; ring
    · dsimp [f2NonTwoSidedCirc]; rw [hc1 (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)]; ring
    · dsimp [f2NonTwoSidedCirc]; ring
  zero_circ a := by ext i; fin_cases i <;> simp [f2NonTwoSidedCirc]
  circ_zero a := by ext i; fin_cases i <;> simp [f2NonTwoSidedCirc]
  exists_circ_inv a := by
    let b : Fin 3 → ZMod 2 := ![a 0 + a 1 * a 2 + a 0 * a 2 + a 2 * (a 1 + a 0 * a 2),
      a 1 + (a 0 + a 1 + a 1 * a 2) * a 2, a 2]
    have hl0 : ∀ x y z : ZMod 2, x + (x + y * z + x * z + z * (y + x * z)) +
        z * (y + (x + y + y * z) * z) + (y + x * z) * z = 0 := by decide
    have hl1 : ∀ x y z : ZMod 2, y + (y + (x + y + y * z) * z) + (x + y + y * z) * z = 0 := by
      decide
    have hr0 : ∀ x y z : ZMod 2, (x + y * z + x * z + z * (y + x * z)) + x + z * y +
        ((y + (x + y + y * z) * z) + (x + y * z + x * z + z * (y + x * z)) * z) * z = 0 := by
      decide
    have hr1 : ∀ x y z : ZMod 2, (y + (x + y + y * z) * z) + y +
        ((x + y * z + x * z + z * (y + x * z)) + (y + (x + y + y * z) * z) +
          (y + (x + y + y * z) * z) * z) * z = 0 := by decide
    refine ⟨b, by ext i; fin_cases i
                  · exact hl0 (a 0) (a 1) (a 2)
                  · exact hl1 (a 0) (a 1) (a 2)
                  · exact add_self_zero (a 2),
      by ext i; fin_cases i
         · exact hr0 (a 0) (a 1) (a 2)
         · exact hr1 (a 0) (a 1) (a 2)
         · exact add_self_zero (a 2)⟩
  circ_add_add_self a b c := by ext i; fin_cases i <;> (dsimp [f2NonTwoSidedCirc]; ring)
  smul_circ δ a b := by
    fin_cases δ
    · change (0 : ZMod 2) • f2NonTwoSidedCirc a b =
        f2NonTwoSidedCirc a ((0 : ZMod 2) • b) + ((0 : ZMod 2) - 1) • a
      rw [zero_smul, zero_smul, show ((0 : ZMod 2) - 1) = 1 from rfl, one_smul,
        show f2NonTwoSidedCirc a 0 = a by ext i; fin_cases i <;> simp [f2NonTwoSidedCirc],
        add_self_zero]
    · change (1 : ZMod 2) • f2NonTwoSidedCirc a b =
        f2NonTwoSidedCirc a ((1 : ZMod 2) • b) + ((1 : ZMod 2) - 1) • a
      rw [one_smul, one_smul, sub_self, zero_smul, add_zero]

/-- Right brace distributivity fails for `nonTwoSidedLeftF2Brace`. -/
theorem nonTwoSidedLeftF2Brace_not_rightBrace :
    ∃ a b c : Fin 3 → ZMod 2, nonTwoSidedLeftF2Brace.circ (a + b) c ≠
      nonTwoSidedLeftF2Brace.circ a c - c + nonTwoSidedLeftF2Brace.circ b c :=
  ⟨![1, 0, 0], ![0, 0, 1], ![0, 0, 1], fun h ↦ zero_ne_one (congrFun h 0)⟩

/-- The right translation $x \mapsto x \circ (0, 0, 1)$ of `nonTwoSidedLeftF2Brace` is not in
$\mathrm{AGL}(\mathbb{F}_2^3)$. -/
theorem nonTwoSidedLeftF2Brace_rightTrans_not_mem_agl :
    ¬ ∃ f ∈ aglSubgroup (ZMod 2) (Fin 3 → ZMod 2),
      ∀ x : Fin 3 → ZMod 2, f x = nonTwoSidedLeftF2Brace.circ x ![0, 0, 1] := by
  rintro ⟨f, ⟨L, d, hf⟩, hcirc⟩
  have hd : d = ![0, 0, 1] := by
    simpa [nonTwoSidedLeftF2Brace, f2NonTwoSidedCirc] using (hf 0).symm.trans (hcirc 0)
  subst hd
  have hadd : ∀ a b : Fin 3 → ZMod 2, nonTwoSidedLeftF2Brace.circ (a + b) ![0, 0, 1] =
      nonTwoSidedLeftF2Brace.circ a ![0, 0, 1] - ![0, 0, 1] +
        nonTwoSidedLeftF2Brace.circ b ![0, 0, 1] := fun a b ↦ by
    rw [← hcirc (a + b), ← hcirc a, ← hcirc b, hf, hf, hf, map_add]; abel
  exact zero_ne_one (congrFun (hadd ![1, 0, 0] ![0, 0, 1]) 0)

/-- `nonTwoSidedLeftF2Brace` does not arise from any associative radical ring product. -/
theorem nonTwoSidedLeftF2Brace_not_from_radicalRing :
    ¬ ∃ A : RadicalRingOn (Fin 3 → ZMod 2),
      ∀ a b : Fin 3 → ZMod 2, nonTwoSidedLeftF2Brace.circ a b = a + b + A.mul a b := by
  rintro ⟨A, hA⟩; obtain ⟨a, b, c, hne⟩ := nonTwoSidedLeftF2Brace_not_rightBrace
  apply hne; rw [hA (a + b) c, hA a c, hA b c, A.add_mul]; abel

/-! #### Commutative radical $F$-algebras and abelian regular subgroups of $\mathrm{AGL}(R)$ -/

/-- A **commutative associative radical `F`-algebra** structure on `R`. -/
@[ext] structure CommRadicalAlgebraOn (F R : Type*) [Field F] [AddCommGroup R] [Module F R] extends
    RadicalAlgebraOn F R where
  /-- Commutativity of multiplication. -/ mul_comm : ∀ a b : R, mul a b = mul b a

namespace CommRadicalAlgebraOn
variable {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
/-- Wrapper equipping `R` with `NonUnitalCommRing`, `Module F`, and `IsRadicalRing` of `A`. -/
structure WithAlg (A : CommRadicalAlgebraOn F R) where
  /-- Wrap an element of `R` into `WithAlg A`. -/ ofR ::
  /-- Unwrap an element of `WithAlg A` to `R`. -/ toR : R
namespace WithAlg
variable {A : CommRadicalAlgebraOn F R}
@[ext] theorem ext {x y : A.WithAlg} (h : x.toR = y.toR) : x = y := by cases x; cases y; congr
/-- `NonUnitalCommRing` instance on `CommRadicalAlgebraOn.WithAlg A`. -/
instance instNonUnitalCommRing : NonUnitalCommRing A.WithAlg where
  zero := ofR 0; add x y := ofR (x.toR + y.toR); neg x := ofR (-x.toR)
  sub x y := ofR (x.toR - y.toR); nsmul n x := ofR (n • x.toR); zsmul n x := ofR (n • x.toR)
  mul x y := ofR (A.mul x.toR y.toR); add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _); add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ n _ := ext (succ_nsmul _ n)
  zsmul_zero' _ := ext (zero_zsmul _); zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _); zero_mul _ := ext (A.zero_mul _)
  left_distrib _ _ _ := ext (A.mul_add _ _ _); right_distrib _ _ _ := ext (A.add_mul _ _ _)
  mul_zero _ := ext (A.mul_zero _); mul_assoc _ _ _ := ext (A.mul_assoc _ _ _)
  mul_comm _ _ := ext (A.mul_comm _ _)
/-- `Module F` instance on `CommRadicalAlgebraOn.WithAlg A`. -/
instance instModule : Module F A.WithAlg where
  smul δ x := ofR (δ • x.toR); one_smul _ := ext (one_smul F _)
  mul_smul _ _ _ := ext (smul_smul _ _ _).symm; smul_zero δ := ext (smul_zero δ)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul F _)
/-- `IsScalarTower` instance on `CommRadicalAlgebraOn.WithAlg A`. -/
instance instIsScalarTower : IsScalarTower F A.WithAlg A.WithAlg where
  smul_assoc δ x y := ext (A.smul_mul δ x.toR y.toR)
/-- `SMulCommClass` instance on `CommRadicalAlgebraOn.WithAlg A`. -/
instance instSMulCommClass : SMulCommClass F A.WithAlg A.WithAlg where
  smul_comm δ x y := ext (A.mul_smul δ x.toR y.toR).symm
/-- `IsRadicalRing` instance on `CommRadicalAlgebraOn.WithAlg A`. -/
instance instIsRadicalRing : IsRadicalRing A.WithAlg where
  exists_circleInv x := let ⟨y, h₁, h₂⟩ := A.exists_circleInv x.toR; ⟨ofR y, ext h₁, ext h₂⟩
end WithAlg
/-- Underlying left `F`-brace of a commutative radical `F`-algebra `A`. -/
def toFieldBraceOn (A : CommRadicalAlgebraOn F R) : FieldBraceOn F R where
  circ x y := x + y + A.mul x y
  circ_assoc a b c := by simp only [A.add_mul, A.mul_add, A.mul_assoc]; abel
  zero_circ a := by rw [zero_add, A.zero_mul, add_zero]
  circ_zero a := by rw [add_zero, A.mul_zero, add_zero]
  exists_circ_inv := A.exists_circleInv
  circ_add_add_self a b c := by rw [A.mul_add]; abel
  smul_circ δ a b := by simp only [smul_add, A.mul_smul, sub_smul, one_smul]; abel
@[simp, grind =] theorem toFieldBraceOn_circ (A : CommRadicalAlgebraOn F R) (x y : R) :
    A.toFieldBraceOn.circ x y = x + y + A.mul x y := rfl
end CommRadicalAlgebraOn

/-- The family of abelian regular subgroups of $\mathrm{AGL}_F(R)$. -/
abbrev AbelianRegularAGLSubgroup (F R : Type*) [Field F] [AddCommGroup R] [Module F R] :=
  {T : Subgroup (Equiv.Perm R) //
    T ≤ aglSubgroup F R ∧ IsRegularSubgroup T ∧ ∀ g h : T, g * h = h * g}

/-- Commutative radical `F`-algebra reconstructed from an abelian regular subgroup of `AGL`. -/
noncomputable def commAlgOfAbelianRegularAGL {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    (T : AbelianRegularAGLSubgroup F R) : CommRadicalAlgebraOn F R :=
  let s := (fieldBraceEquivRegularAGL F R).symm ⟨T.1, T.2.1, T.2.2.1⟩
  have hcomm : ∀ a b : R, s.circ a b = s.circ b a := fun a b ↦ by
    have hab := congrArg Subtype.val
      (T.2.2.2 ⟨regPerm T.2.2.1 a, regPerm_mem T.2.2.1 a⟩
        ⟨regPerm T.2.2.1 b, regPerm_mem T.2.2.1 b⟩)
    simpa [s, Equiv.Perm.mul_apply] using congrArg (fun f : Equiv.Perm R ↦ f 0) hab
  let ts : TwoSidedFieldBraceOn F R :=
    { toCircGroupOn := s.toCircGroupOn, circ_add_add_self := s.circ_add_add_self,
      add_circ := fun a b c ↦ by
        rw [hcomm (a + b) c, eq_sub_of_add_eq (s.circ_add_add_self c a b), hcomm c a, hcomm c b]
        abel
      smul_circ_right := s.smul_circ
      smul_circ_left := fun δ a b ↦ by rw [hcomm a b, s.smul_circ, hcomm b (δ • a)] }
  { toRadicalAlgebraOn := twoSidedFieldBraceEquivRadicalAlgebra F R ts
    mul_comm := fun a b ↦ by change s.circ a b - a - b = s.circ b a - b - a; rw [hcomm]; abel }

@[simp, grind =] theorem commAlgOfAbelianRegularAGL_mul {F R : Type*} [Field F] [AddCommGroup R]
    [Module F R] (T : AbelianRegularAGLSubgroup F R) (a b : R) :
    (commAlgOfAbelianRegularAGL T).mul a b = regPerm T.2.2.1 a b - a - b := rfl

/-- Bijection between commutative associative radical `F`-algebras on `R` and abelian regular
subgroups of $\mathrm{AGL}_F(R)$, via $\tau_y(x) = x + y + x \cdot y$. -/
noncomputable def commRadicalAlgebraEquivAbelianRegularAGL (F R : Type*) [Field F]
    [AddCommGroup R] [Module F R] :
    CommRadicalAlgebraOn F R ≃ AbelianRegularAGLSubgroup F R where
  toFun A :=
    let T := A.toFieldBraceOn.toRegularAGL
    ⟨T.1, T.2.1, T.2.2, by
      rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩; apply Subtype.ext; ext x
      change A.toFieldBraceOn.circ a (A.toFieldBraceOn.circ b x) =
        A.toFieldBraceOn.circ b (A.toFieldBraceOn.circ a x)
      rw [← A.toFieldBraceOn.circ_assoc, ← A.toFieldBraceOn.circ_assoc]
      rw [show A.toFieldBraceOn.circ a b = A.toFieldBraceOn.circ b a by
        change a + b + A.mul a b = b + a + A.mul b a; rw [add_comm a b, A.mul_comm]]⟩
  invFun := commAlgOfAbelianRegularAGL
  left_inv A := by
    apply CommRadicalAlgebraOn.ext; funext x y
    have hcirc : regPerm A.toFieldBraceOn.toRegularAGL.2.2 x y = x + y + A.mul x y :=
      congrArg (fun s ↦ s.circ x y)
        (Equiv.symm_apply_apply (fieldBraceEquivRegularAGL F R) A.toFieldBraceOn)
    rw [commAlgOfAbelianRegularAGL_mul, hcirc]; exact add_sub_cancel_mul x y (A.mul x y)
  right_inv T := by
    apply Subtype.ext
    have heq : (commAlgOfAbelianRegularAGL T).toFieldBraceOn =
        (fieldBraceEquivRegularAGL F R).symm ⟨T.1, T.2.1, T.2.2.1⟩ := by
      apply FieldBraceOn.ext; funext x y
      rw [CommRadicalAlgebraOn.toFieldBraceOn_circ, commAlgOfAbelianRegularAGL_mul,
        fieldBraceEquivRegularAGL_symm_circ]
      exact add_sub_cancel_circ x y (regPerm T.2.2.1 x y)
    exact (congrArg (fun s ↦ (fieldBraceEquivRegularAGL F R s).1) heq).trans
      (congrArg Subtype.val ((fieldBraceEquivRegularAGL F R).apply_symm_apply
        ⟨T.1, T.2.1, T.2.2.1⟩))

@[simp, grind =] theorem commRadicalAlgebraEquivAbelianRegularAGL_val {F R : Type*} [Field F]
    [AddCommGroup R] [Module F R] (A : CommRadicalAlgebraOn F R) :
    (commRadicalAlgebraEquivAbelianRegularAGL F R A).1 =
      (fieldBraceEquivRegularAGL F R A.toFieldBraceOn).1 := rfl

/-- Under `commRadicalAlgebraEquivAbelianRegularAGL`, two commutative associative radical
`F`-algebras on `R` are isomorphic iff their abelian regular subgroups are `GL_F(R)`-conjugate. -/
theorem commRadicalAlgebra_iso_iff_gl_conj {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    (A₁ A₂ : CommRadicalAlgebraOn F R) :
    Nonempty (A₁.WithAlg ≃ₙₐ[F] A₂.WithAlg) ↔
      ∃ g ∈ glSubgroup F R,
        (commRadicalAlgebraEquivAbelianRegularAGL F R A₁).1.map (MulAut.conj g).toMonoidHom =
          (commRadicalAlgebraEquivAbelianRegularAGL F R A₂).1 := by
  rw [commRadicalAlgebraEquivAbelianRegularAGL_val, commRadicalAlgebraEquivAbelianRegularAGL_val,
    ← fieldBrace_iso_iff_gl_conj A₁.toFieldBraceOn A₂.toFieldBraceOn]; constructor
  · rintro ⟨e⟩
    have hadd : ∀ u v : R, (e (.ofR (u + v))).toR = (e (.ofR u)).toR + (e (.ofR v)).toR :=
      fun u v ↦ congrArg CommRadicalAlgebraOn.WithAlg.toR (map_add e (.ofR u) (.ofR v))
    have hmul :
        ∀ u v : R, (e (.ofR (A₁.mul u v))).toR = A₂.mul (e (.ofR u)).toR (e (.ofR v)).toR :=
      fun u v ↦ congrArg CommRadicalAlgebraOn.WithAlg.toR (map_mul e (.ofR u) (.ofR v))
    refine ⟨{ toFun := fun x ↦ (e (.ofR x)).toR, invFun := fun y ↦ (e.symm (.ofR y)).toR,
              left_inv := fun _ ↦ congrArg CommRadicalAlgebraOn.WithAlg.toR (e.symm_apply_apply _),
              right_inv := fun _ ↦ congrArg CommRadicalAlgebraOn.WithAlg.toR (e.apply_symm_apply _),
              map_add' := hadd,
              map_smul' := fun δ x ↦
                congrArg CommRadicalAlgebraOn.WithAlg.toR (map_smul e δ (.ofR x)) },
      fun a b ↦ by
        change (e (.ofR (a + b + A₁.mul a b))).toR =
          (e (.ofR a)).toR + (e (.ofR b)).toR + A₂.mul (e (.ofR a)).toR (e (.ofR b)).toR
        rw [hadd, hadd, hmul]⟩
  · rintro ⟨β, hβ⟩
    refine ⟨{ toFun := fun x ↦ .ofR (β x.toR), invFun := fun y ↦ .ofR (β.symm y.toR),
              left_inv := fun x ↦ CommRadicalAlgebraOn.WithAlg.ext (β.symm_apply_apply x.toR),
              right_inv := fun y ↦ CommRadicalAlgebraOn.WithAlg.ext (β.apply_symm_apply y.toR),
              map_add' := fun x y ↦ CommRadicalAlgebraOn.WithAlg.ext (map_add β x.toR y.toR),
              map_smul' := fun δ x ↦ CommRadicalAlgebraOn.WithAlg.ext (map_smul β δ x.toR),
              map_mul' := fun x y ↦ CommRadicalAlgebraOn.WithAlg.ext ?_ }⟩
    have h := hβ x.toR y.toR
    change β (x.toR + y.toR + A₁.mul x.toR y.toR) =
      β x.toR + β y.toR + A₂.mul (β x.toR) (β y.toR) at h
    rw [map_add, map_add] at h; exact add_left_cancel h

end RegularAGL

/-! ### 3. Caranti's holomorph characterization of bi-skew braces -/

section HolomorphBiSkew

/-- Left additive translation $x \mapsto a + x$ on an additive group `B`. -/
def leftAddTranslation {B : Type*} [AddGroup B] (a : B) : Equiv.Perm B := Equiv.addLeft a
theorem leftAddTranslation_def {B : Type*} [AddGroup B] (a : B) :
    leftAddTranslation a = Equiv.addLeft a := rfl
@[simp, grind =] theorem leftAddTranslation_apply {B : Type*} [AddGroup B] (a x : B) :
    leftAddTranslation a x = a + x := rfl
@[simp, grind =] theorem leftAddTranslation_inv_apply {B : Type*} [AddGroup B] (a x : B) :
    (leftAddTranslation a)⁻¹ x = -a + x := rfl

/-- Left additive translation subgroup $\{x \mapsto a + x \mid a \in B\} \le \mathrm{Sym}(B)$. -/
def leftAddTranslationGroup (B : Type*) [AddGroup B] : Subgroup (Equiv.Perm B) where
  carrier := {σ | ∃ a : B, σ = leftAddTranslation a}
  one_mem' := ⟨0, by ext x; simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by ext x; simp [Equiv.Perm.mul_apply, add_assoc]⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, by ext x; simp⟩
@[simp, grind =] theorem mem_leftAddTranslationGroup_iff {B : Type*} [AddGroup B]
    {σ : Equiv.Perm B} : σ ∈ leftAddTranslationGroup B ↔ ∃ a : B, σ = leftAddTranslation a :=
  Iff.rfl

/-- For an abelian group `B`, `leftAddTranslationGroup B` equals `addTranslationGroup B`. -/
theorem leftAddTranslationGroup_eq_addTranslationGroup {B : Type*} [AddCommGroup B] :
    leftAddTranslationGroup B = addTranslationGroup B := by
  ext σ; constructor <;> (rintro ⟨a, rfl⟩; exact ⟨a, by ext x; simp [add_comm]⟩)

/-- The holomorph $\mathrm{Hol}(B, +) \le \mathrm{Sym}(B)$ of an additive group `B`. -/
def holSubgroup (B : Type*) [AddGroup B] : Subgroup (Equiv.Perm B) where
  carrier := {f | ∃ (a : B) (α : AddAut B), ∀ x : B, f x = a + α x}
  one_mem' := ⟨0, AddEquiv.refl B, fun x ↦ by simp⟩
  mul_mem' := by
    rintro f g ⟨a₁, α₁, hf⟩ ⟨a₂, α₂, hg⟩
    exact ⟨a₁ + α₁ a₂, α₂.trans α₁, fun x ↦ by
      simp [Equiv.Perm.mul_apply, hf, hg, map_add, add_assoc]⟩
  inv_mem' := by
    rintro f ⟨a, α, hf⟩; refine ⟨α.symm (-a), α.symm, fun x ↦ f.injective ?_⟩
    rw [perm_apply_inv, hf, map_add, α.apply_symm_apply, α.apply_symm_apply, add_neg_cancel_left]
@[simp, grind =] theorem mem_holSubgroup_iff {B : Type*} [AddGroup B] {f : Equiv.Perm B} :
    f ∈ holSubgroup B ↔ ∃ (a : B) (α : AddAut B), ∀ x : B, f x = a + α x := Iff.rfl

/-- Group isomorphism between `Holomorph (Multiplicative B)` and `holSubgroup B` for any additive
group `(B, +)`. -/
def holomorphMulEquivHolSubgroup (B : Type*) [AddGroup B] :
    Holomorph (Multiplicative B) ≃* holSubgroup B where
  toFun z := ⟨Multiplicative.ofAdd.symm.permCongr (Holomorph.toPerm z),
    ⟨Multiplicative.toAdd z.left, MulEquiv.toAdditive z.right, fun x ↦ by
      rw [Equiv.permCongr_apply, Holomorph.toPerm_apply]; rfl⟩⟩
  invFun f :=
    let α : AddAut B :=
      { toFun := fun x ↦ -f.1 0 + f.1 x
        invFun := fun y ↦ f.1.symm (f.1 0 + y)
        left_inv := fun x ↦ by dsimp only; rw [add_neg_cancel_left, f.1.symm_apply_apply]
        right_inv := fun y ↦ by dsimp only; rw [f.1.apply_symm_apply, neg_add_cancel_left]
        map_add' := fun x y ↦ by
          obtain ⟨a, β, hf⟩ := f.2
          simp only [hf, map_zero, add_zero, neg_add_cancel_left, map_add] }
    ⟨Multiplicative.ofAdd (f.1 0), AddEquiv.toMultiplicative α⟩
  left_inv z := by
    ext : 1
    · simp [Equiv.permCongr_apply, Holomorph.toPerm_apply]
    · ext u
      simp [Equiv.permCongr_apply, Holomorph.toPerm_apply]
  right_inv f := by
    apply Subtype.ext; ext x
    change Multiplicative.toAdd (Holomorph.toPerm _ (Multiplicative.ofAdd x)) = f.1 x
    rw [Holomorph.toPerm_apply]
    exact add_neg_cancel_left (f.1 0) (f.1 x)
  map_mul' z₁ z₂ := by
    apply Subtype.ext; ext x
    simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, map_mul]

/-- Evaluation of `holomorphMulEquivHolSubgroup` on `x : B`. -/
@[simp] theorem holomorphMulEquivHolSubgroup_apply {B : Type*} [AddGroup B]
    (z : Holomorph (Multiplicative B)) (x : B) :
    (holomorphMulEquivHolSubgroup B z : Equiv.Perm B) x =
      Multiplicative.toAdd z.left + Multiplicative.toAdd (z.right (Multiplicative.ofAdd x)) := by
  simp [holomorphMulEquivHolSubgroup, Equiv.permCongr_apply, Holomorph.toPerm_apply]

/-- `holSubgroup B` equals the normalizer in $\mathrm{Sym}(B)$ of `leftAddTranslationGroup B`. -/
theorem holSubgroup_eq_normalizer_leftAddTranslationGroup (B : Type*) [AddGroup B] :
    holSubgroup B = Subgroup.normalizer (leftAddTranslationGroup B) := by
  ext f; constructor
  · rintro ⟨c, α, hf⟩
    have hinv : ∀ u, f⁻¹ u = α.symm (-c + u) := fun u ↦ f.injective (by
      rw [perm_apply_inv, hf, α.apply_symm_apply, add_neg_cancel_left])
    rw [Subgroup.mem_normalizer_iff]; intro σ; constructor
    · rintro ⟨a, rfl⟩; refine ⟨c + α a - c, ?_⟩; ext x
      change f (a + f⁻¹ x) = (c + α a - c) + x
      rw [hf, map_add, hinv, α.apply_symm_apply]; simp [sub_eq_add_neg, add_assoc]
    · rintro ⟨b, hb⟩
      rw [show σ = f⁻¹ * leftAddTranslation b * f by calc
        σ = f⁻¹ * (f * σ * f⁻¹) * f := by group
        _ = f⁻¹ * leftAddTranslation b * f := by rw [hb]]
      refine ⟨α.symm (-c + b + c), ?_⟩; ext x
      change f⁻¹ (b + f x) = α.symm (-c + b + c) + x
      rw [hinv, hf, ← add_assoc, ← add_assoc, map_add, α.symm_apply_apply]
  · intro hf
    have hconj : ∀ a : B, ∃ g : B, f * leftAddTranslation a * f⁻¹ = leftAddTranslation g :=
      fun a ↦ (Subgroup.mem_normalizer_iff.mp hf (leftAddTranslation a)).mp ⟨a, rfl⟩
    let αfun : B → B := fun x ↦ -f 0 + f x
    have hα_add : ∀ x y : B, αfun (x + y) = αfun x + αfun y := fun x y ↦ by
      obtain ⟨g, hg⟩ := hconj x
      have h0 : g + f 0 = f x := by
        simpa [Equiv.Perm.mul_apply] using (congrArg (fun p : Equiv.Perm B ↦ p (f 0)) hg).symm
      have hy : g + f y = f (x + y) := by
        simpa [Equiv.Perm.mul_apply] using (congrArg (fun p : Equiv.Perm B ↦ p (f y)) hg).symm
      rw [eq_sub_of_add_eq h0] at hy; dsimp [αfun]; rw [← hy, sub_eq_add_neg, add_assoc, add_assoc]
    let α : AddAut B :=
      { toFun := αfun, invFun := fun y ↦ f.symm (f 0 + y), map_add' := hα_add,
        left_inv := fun x ↦ by dsimp [αfun]; rw [add_neg_cancel_left, f.symm_apply_apply],
        right_inv := fun y ↦ by dsimp [αfun]; rw [f.apply_symm_apply, neg_add_cancel_left] }
    exact ⟨f 0, α, fun x ↦ by change f x = f 0 + (-f 0 + f x); rw [add_neg_cancel_left]⟩

/-- A **bi-skew brace** structure on an arbitrary (possibly non-abelian) additive group `(B, +)`. -/
@[ext] structure BiSkewBraceOn (B : Type*) [AddGroup B] extends CircGroupOn B where
  /-- Skew left distributivity. -/ circ_add : ∀ a b c : B, circ a (b + c) = circ a b - a + circ a c
  /-- Dual skew distributivity. -/
  add_circ_dual : ∀ a b c a_inv : B, circ a a_inv = 0 →
    a + circ b c = circ (circ (a + b) a_inv) (a + c)

/-- Regular subgroups of $\mathrm{Hol}(B, +)$ normalized by `leftAddTranslationGroup B`. -/
abbrev NormRegularHolSubgroup (B : Type*) [AddGroup B] :=
  {N : Subgroup (Equiv.Perm B) //
    N ≤ holSubgroup B ∧ IsRegularSubgroup N ∧ leftAddTranslationGroup B ≤ Subgroup.normalizer N}

namespace BiSkewBraceOn
variable {B : Type*} [AddGroup B] (s : BiSkewBraceOn B)
private lemma lambda_comp (a b c : B) :
    -s.circ a b + s.circ (s.circ a b) c = -a + s.circ a (-b + s.circ b c) := by
  have h1 := s.circ_add a b (-b + s.circ b c); rw [add_neg_cancel_left] at h1
  rw [s.circ_assoc, h1, sub_eq_add_neg, add_assoc, neg_add_cancel_left]
/-- Additive automorphism $\lambda_a : x \mapsto -a + a \circ x$ of a bi-skew brace. -/
noncomputable def lambdaAddAut (a : B) : AddAut B where
  toFun x := -a + s.circ a x; invFun x := -s.circInv a + s.circ (s.circInv a) x
  map_add' x y := by rw [s.circ_add]; simp [sub_eq_add_neg, add_assoc]
  left_inv x := by dsimp only; rw [← s.lambda_comp, s.circInv_circ, s.zero_circ, neg_zero, zero_add]
  right_inv x := by
    dsimp only; rw [← s.lambda_comp, s.circ_circInv, s.zero_circ, neg_zero, zero_add]
/-- Regular subgroup $\{x \mapsto a \circ x \mid a \in B\} \le \mathrm{Hol}(B, +)$ normalized by
`leftAddTranslationGroup B`. -/
noncomputable def toNormRegularHol : NormRegularHolSubgroup B :=
  ⟨s.leftTransSubgroup,
   by rintro _ ⟨a, rfl⟩; exact ⟨a, s.lambdaAddAut a, fun x ↦ by
        change s.circ a x = a + (-a + s.circ a x); rw [add_neg_cancel_left]⟩,
   s.leftTransSubgroup_isRegular,
   by
     rintro _ ⟨a, rfl⟩; rw [Subgroup.mem_normalizer_iff]; intro σ
     have hconj : ∀ u b : B, leftAddTranslation u * s.leftTrans b * (leftAddTranslation u)⁻¹ =
         s.leftTrans (s.circ (u + b) (s.circInv u)) := fun u b ↦ by
       ext x; change u + s.circ b (-u + x) = s.circ (s.circ (u + b) (s.circInv u)) x
       simpa [add_neg_cancel_left] using
         s.add_circ_dual u b (-u + x) (s.circInv u) (s.circ_circInv u)
     refine ⟨fun ⟨b, hb⟩ ↦ ⟨s.circ (a + b) (s.circInv a), hb ▸ hconj a b⟩, fun ⟨c, hc⟩ ↦ ?_⟩
     have hinv : (leftAddTranslation a)⁻¹ = leftAddTranslation (-a) := by ext x; simp
     have hinv' : (leftAddTranslation (-a))⁻¹ = leftAddTranslation a := by rw [← hinv, inv_inv]
     rw [show σ = leftAddTranslation (-a) * s.leftTrans c * (leftAddTranslation (-a))⁻¹ by calc
       σ = (leftAddTranslation a)⁻¹ * (leftAddTranslation a * σ * (leftAddTranslation a)⁻¹) *
           leftAddTranslation a := by group
       _ = _ := by rw [hc, hinv, hinv'], hconj (-a) c]
     exact ⟨_, rfl⟩⟩
end BiSkewBraceOn

/-- Caranti's bijection between bi-skew brace structures on `(B, +)` and regular subgroups of
$\mathrm{Hol}(B, +)$ normalized by `leftAddTranslationGroup B`. -/
noncomputable def biSkewBraceEquivNormRegularHol (B : Type*) [AddGroup B] :
    BiSkewBraceOn B ≃ NormRegularHolSubgroup B where
  toFun s := s.toNormRegularHol
  invFun N :=
    { toCircGroupOn := circGroupOfRegularSubgroup N.2.2.1
      circ_add := fun a b c ↦ by
        obtain ⟨d, α, hα⟩ := N.2.1 (regPerm_mem N.2.2.1 a)
        rw [show d = a by simpa [hα] using regPerm_zero_apply N.2.2.1 a] at hα
        simp only [circGroupOfRegularSubgroup_circ, hα, map_add, sub_eq_add_neg, add_assoc,
          neg_add_cancel_left]
      add_circ_dual := fun a b c a_inv ha_inv ↦ by
        have hnorm := (Subgroup.mem_normalizer_iff.mp (N.2.2.2 ⟨a, rfl⟩)
          (regPerm N.2.2.1 b)).mp (regPerm_mem N.2.2.1 b)
        let τ := leftAddTranslation a * regPerm N.2.2.1 b * (leftAddTranslation a)⁻¹
        have hτ : τ = regPerm N.2.2.1 (τ 0) := eq_regPerm_apply_zero N.2.2.1 hnorm
        have hτ_apply : ∀ x, a + regPerm N.2.2.1 b x = regPerm N.2.2.1 (τ 0) (a + x) := fun x ↦ by
          simpa [τ, Equiv.Perm.mul_apply] using congrArg (fun p : Equiv.Perm B ↦ p (a + x)) hτ
        have h0 : a + b = regPerm N.2.2.1 (τ 0) a := by simpa [add_zero] using hτ_apply 0
        have hτ0 : regPerm N.2.2.1 (a + b) a_inv = τ 0 := by
          have hmul : regPerm N.2.2.1 (τ 0) * regPerm N.2.2.1 a = regPerm N.2.2.1 (a + b) :=
            regPerm_eq_of_mem_of_apply_zero N.2.2.1
              (N.1.mul_mem (regPerm_mem N.2.2.1 (τ 0)) (regPerm_mem N.2.2.1 a))
              (by simpa [Equiv.Perm.mul_apply] using h0.symm)
          simpa [Equiv.Perm.mul_apply, show regPerm N.2.2.1 a a_inv = 0 from ha_inv] using
            congrArg (fun p : Equiv.Perm B ↦ p a_inv) hmul.symm
        change a + regPerm N.2.2.1 b c = regPerm N.2.2.1 (regPerm N.2.2.1 (a + b) a_inv) (a + c)
        exact hτ0.symm ▸ hτ_apply c }
  left_inv s := BiSkewBraceOn.ext <|
    congrArg CircGroupOn.circ ((circGroupEquivRegularSubgroup B).left_inv s.toCircGroupOn)
  right_inv N := Subtype.ext (leftTransSubgroup_circGroupOfRegularSubgroup N.2.2.1)
end HolomorphBiSkew

/-! ### 4. Stefanello--Trappeniers and Childs characterizations of bi-skew radical rings -/

section RadicalBiSkew

/-- Stefanello--Trappeniers characterization: for any radical ring `R`, its Rump two-sided brace
`CircleBrace R` is a bi-skew brace if and only if $R^3 = 0$. -/
theorem isBiSkewBrace_circleBrace_iff {R : Type*} [NonUnitalRing R] [IsRadicalRing R] :
    IsBiSkewBrace (CircleBrace R) ↔ ∀ x y z : R, x * y * z = 0 := by
  rw [isBiSkewBrace_iff]; constructor
  · intro h y w z
    let x := circleInv w
    have hbi := congrArg CircleBrace.toRing (h (.ofRing x) (.ofRing y) (.ofRing z))
    change x + circleMul y z = circleMul (circleMul (x + y) (circleInv x)) (x + z) at hbi
    rw [circleInv_eq_of_circleMul_eq_zero (circleInv_circleMul w)] at hbi
    have h1 : circleMul (x + y) w = y + y * w := by
      have hxw : x + w + x * w = 0 := circleInv_circleMul w
      calc circleMul (x + y) w = (x + w + x * w) + y + y * w := by
            simp only [circleMul_apply, add_mul]; abel
        _ = y + y * w := by rw [hxw, zero_add]
    have h2 : circleMul (y + y * w) (x + z) = x + circleMul y z + y * w * z := by
      have hwx : w + x + w * x = 0 := circleMul_circleInv w
      have hzero : y * w + y * x + (y * w) * x = 0 := by
        rw [show y * w + y * x + (y * w) * x = y * (w + x + w * x) by simp [mul_add, mul_assoc],
          hwx, mul_zero]
      calc circleMul (y + y * w) (x + z)
          = (x + y + z + y * z) + (y * w + y * x + (y * w) * x) + y * w * z := by
            simp only [circleMul_apply, add_mul, mul_add]; abel
        _ = x + circleMul y z + y * w * z := by
            rw [hzero, add_zero]; simp only [circleMul_apply]; abel
    rw [h1, h2] at hbi
    exact (add_left_cancel (a := x + circleMul y z) (by simpa [add_zero] using hbi)).symm
  · intro h3 a b c
    apply CircleBrace.ext; set x := a.toRing; set y := b.toRing; set z := c.toRing
    change x + circleMul y z = circleMul (circleMul (x + y) (circleInv x)) (x + z)
    have h3' : ∀ u v w : R, u * (v * w) = 0 := fun u v w ↦ by rw [← mul_assoc, h3]
    rw [circleInv_eq_of_circleMul_eq_zero (y := -x + x * x)
      (by simp only [circleMul_apply, mul_add, mul_neg, h3']; abel)]
    rw [show circleMul (x + y) (-x + x * x) = y - y * x by
      simp only [circleMul_apply, add_mul, mul_add, mul_neg, h3']; abel]
    simp only [circleMul_apply, sub_mul, mul_add, h3]; abel

/-- Shift-indexed positive power $x^{k+1}$ in a magma. -/
def powSucc {R : Type*} [Mul R] (x : R) : ℕ → R | 0 => x | k + 1 => powSucc x k * x

/-- Product of a nonempty finite tuple `Fin (n + 1) → R` associated to the left. -/
def tupleMul {R : Type*} [Mul R] : {n : ℕ} → (Fin (n + 1) → R) → R
  | 0, f => f 0 | _ + 1, f => tupleMul (fun i ↦ f i.castSucc) * f (Fin.last _)

/-- A non-unital ring `R` is **nilpotent** if all `(c + 1)`-fold products vanish for some `c`. -/
class IsNilpotentRing (R : Type*) [NonUnitalRing R] : Prop where
  /-- Vanishing of all `(c + 1)`-fold products for some `c : ℕ`. -/
  exists_nilpotency : ∃ c : ℕ, ∀ f : Fin (c + 1) → R, tupleMul f = 0

/-- Every ring of nilpotency class at most two is nilpotent (with $c = 2$). -/
instance IsNilpotentClassAtMostTwo.toIsNilpotentRing {R : Type*} [NonUnitalRing R]
    [IsNilpotentClassAtMostTwo R] : IsNilpotentRing R where
  exists_nilpotency := ⟨2, fun f ↦ by
    change (f 0 * f 1) * f 2 = 0
    exact IsNilpotentClassAtMostTwo.mul_mul_eq_zero (f 0) (f 1) (f 2)⟩

private lemma tupleMul_const {R : Type*} [Mul R] (x : R) :
    ∀ n : ℕ, tupleMul (fun _ : Fin (n + 1) ↦ x) = powSucc x n
  | 0 => rfl | n + 1 => by simp [tupleMul, powSucc, tupleMul_const x n]
private def altPowSum {R : Type*} [NonUnitalRing R] (x : R) : ℕ → R
  | 0 => -x | k + 1 => -x - altPowSum x k * x
private lemma altPowSum_comm {R : Type*} [NonUnitalRing R] (x : R) :
    ∀ k : ℕ, x * altPowSum x k = altPowSum x k * x
  | 0 => by simp [altPowSum]
  | k + 1 => by
    simp only [altPowSum, mul_sub, sub_mul, mul_neg, neg_mul]; rw [← mul_assoc, altPowSum_comm x k]
private lemma circleMul_altPowSum_eq_zero {R : Type*} [NonUnitalRing R] (x : R) :
    ∀ k : ℕ, powSucc x (k + 1) = 0 → circleMul (altPowSum x k) x = 0 := by
  have hrec : ∀ k : ℕ, circleMul (altPowSum x k) x = powSucc x (k + 1) ∨
      circleMul (altPowSum x k) x = -powSucc x (k + 1) := fun k ↦ by
    induction k with
    | zero => right; simp [altPowSum, circleMul_apply, powSucc]
    | succ k ih =>
      have hstep : circleMul (altPowSum x (k + 1)) x = -(circleMul (altPowSum x k) x * x) := by
        simp only [altPowSum, circleMul_apply, sub_mul, neg_mul, add_mul]; abel
      rcases ih with h | h <;> [right; left] <;> simp [hstep, h, powSucc]
  intro k hk; rcases hrec k with h | h <;> simp [h, hk]

/-- Every nilpotent ring is a radical ring. -/
instance IsNilpotentRing.toIsRadicalRing {R : Type*} [NonUnitalRing R] [IsNilpotentRing R] :
    IsRadicalRing R where
  exists_circleInv x := by
    obtain ⟨c, hc⟩ := IsNilpotentRing.exists_nilpotency (R := R)
    have hpow : powSucc x (c + 1) = 0 := by
      simp [powSucc, (tupleMul_const x c).symm.trans (hc fun _ ↦ x)]
    refine ⟨altPowSum x c, ?_, circleMul_altPowSum_eq_zero x c hpow⟩
    rw [show circleMul x (altPowSum x c) = circleMul (altPowSum x c) x by
      simp only [circleMul_apply, add_comm x, altPowSum_comm x c]]
    exact circleMul_altPowSum_eq_zero x c hpow

/-- Childs's characterization for nilpotent rings and $\mathbb{F}_p$-algebras. -/
theorem isBiSkewBrace_circleBrace_of_isNilpotentRing {R : Type*} [NonUnitalRing R]
    [IsNilpotentRing R] :
    IsBiSkewBrace (CircleBrace R) ↔ ∀ x y z : R, x * y * z = 0 :=
  isBiSkewBrace_circleBrace_iff

end RadicalBiSkew
end Papers.arxiv_2404_09315
