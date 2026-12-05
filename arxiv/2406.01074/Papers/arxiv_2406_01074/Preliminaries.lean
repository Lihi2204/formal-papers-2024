module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Seiichi Kamada,
   Jin Kosaka and Hirotake Kurihara, "Classification of generalized Alexander quandles",
   arXiv:2406.01074v1 (2024-06-03), https://arxiv.org/abs/2406.01074v1. Original paper copyright
   (c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Subrack
public import PaperLib.Algebra.Quandle.QuandleRing.Basic

/-!
# Preliminaries on Generalized Alexander Quandles

This module formalizes Section 2, Remark 2.1, and Proposition 3.2 of Higashitani, Kamada, Kosaka,
and Kurihara, *Classification of generalized Alexander quandles* (`arXiv:2406.01074v1`).

## Main declarations

* `Papers.arxiv_2406_01074.rightMagma_mul_self`,
  `Papers.arxiv_2406_01074.rightMagma_mulRight_bijective`,
  `Papers.arxiv_2406_01074.rightMagma_mul_right_distrib`,
  `Papers.arxiv_2406_01074.rightMagma_joyceCoset_mul`: right-action quandle axioms `(Q1)`–`(Q3)`
  on `Shelf.RightMagma Q` and the coset multiplication formula on `Quandle.JoyceCoset H ψ`.
* `Papers.arxiv_2406_01074.gaqOp`, `Papers.arxiv_2406_01074.gaqOp_def`,
  `Papers.arxiv_2406_01074.gaqOp_self`, `Papers.arxiv_2406_01074.gaqOp_one_left`,
  `Papers.arxiv_2406_01074.gaqOp_one_right`, `Papers.arxiv_2406_01074.gaqOp_eq_one_left_mul_map`,
  `Papers.arxiv_2406_01074.gaqOp_one`, `Papers.arxiv_2406_01074.gaqOp_symm_gaqOp`,
  `Papers.arxiv_2406_01074.gaqOp_gaqOp_symm`, `Papers.arxiv_2406_01074.gaqOp_right_bijective`,
  `Papers.arxiv_2406_01074.gaqOp_right_inj`, `Papers.arxiv_2406_01074.gaqOp_right_distrib`,
  `Papers.arxiv_2406_01074.gaqOp_mul_right`, `Papers.arxiv_2406_01074.gaqOp_mul_mul_left`: the
  generalized Alexander operation `x * y = y * ψ (y⁻¹ * x)` and its algebraic API.
* `Papers.arxiv_2406_01074.joyceCosetBotEquiv`, `Papers.arxiv_2406_01074.joyceCosetBotEquiv_mk`,
  `Papers.arxiv_2406_01074.joyceCosetBotEquiv_symm_apply`,
  `Papers.arxiv_2406_01074.mk_bot_injective`, `Papers.arxiv_2406_01074.mk_bot_bijective`,
  `Papers.arxiv_2406_01074.mk_bot_inj`, `Papers.arxiv_2406_01074.mk_bot_act_mk_bot`,
  `Papers.arxiv_2406_01074.rightMagma_mk_bot_mul`,
  `Papers.arxiv_2406_01074.joyceCosetBotEquivGenAlexander`,
  `Papers.arxiv_2406_01074.joyceCosetBotEquivGenAlexander_mk`,
  `Papers.arxiv_2406_01074.joyceCosetBotEquivGenAlexander_symm_apply`: canonical identification of
  `Quandle.JoyceCoset (⊥ : Subgroup G) ψ` with `G` and with `Quandle.GenAlexander G ψ`.
* `Papers.arxiv_2406_01074.mem_innerAutSubgroup_iff_word`,
  `Papers.arxiv_2406_01074.mem_innerAutSubgroup_iff_pos_word_of_finite`: explicit word
  characterizations of the inner automorphism group `Rack.innerAutSubgroup Q` in general and in
  the finite case.
* `Papers.arxiv_2406_01074.orbitSubquandle`,
  `Papers.arxiv_2406_01074.orbit_innerAutSubgroup_isSubquandle`,
  `Papers.arxiv_2406_01074.orbit_innerAutSubgroup_isHomogeneous`: `Inn(Q)`-orbits as homogeneous
  subquandles.
* `Papers.arxiv_2406_01074.isHomogeneous_exists_equiv_at`,
  `Papers.arxiv_2406_01074.joyceCosetBot_exists_equiv_one`,
  `Papers.arxiv_2406_01074.isHomogeneous_genAlexander`,
  `Papers.arxiv_2406_01074.genAlexander_exists_equiv_one`: basepoint-fixing quandle isomorphisms
  between homogeneous and generalized Alexander quandles.
* `Papers.arxiv_2406_01074.joyceCosetBot_equiv_of_isConj`,
  `Papers.arxiv_2406_01074.genAlexander_equiv_of_isConj`: conjugacy of automorphisms in `MulAut G`
  implies isomorphism of the associated generalized Alexander quandles.
* `Papers.arxiv_2406_01074.fixSubgroup`, `Papers.arxiv_2406_01074.mem_fixSubgroup_iff`,
  `Papers.arxiv_2406_01074.instIsJoycePairFixSubgroup`,
  `Papers.arxiv_2406_01074.isJoycePair_iff_le_fixSubgroup`: fixed-point subgroup `Fix(ψ, G)` of
  `ψ : MulAut G`.

## Source correspondence

`main.tex` (Section 2, Remark 2.1, Section 3):
- Section 2.1 (lines 130–140): `Papers.arxiv_2406_01074.rightMagma_mul_self`,
  `Papers.arxiv_2406_01074.rightMagma_mulRight_bijective`,
  `Papers.arxiv_2406_01074.rightMagma_mul_right_distrib`.
- Section 2.2 (lines 141–160, Definition 2.1): `Papers.arxiv_2406_01074.rightMagma_joyceCoset_mul`,
  `Papers.arxiv_2406_01074.gaqOp`, `Papers.arxiv_2406_01074.joyceCosetBotEquiv`,
  `Papers.arxiv_2406_01074.joyceCosetBotEquivGenAlexander`.
- Section 2.3 (lines 161–208): `Papers.arxiv_2406_01074.mem_innerAutSubgroup_iff_word`,
  `Papers.arxiv_2406_01074.mem_innerAutSubgroup_iff_pos_word_of_finite`,
  `Papers.arxiv_2406_01074.orbitSubquandle`,
  `Papers.arxiv_2406_01074.orbit_innerAutSubgroup_isSubquandle`,
  `Papers.arxiv_2406_01074.orbit_innerAutSubgroup_isHomogeneous`,
  Remark 2.1 (lines 186–195: `Papers.arxiv_2406_01074.isHomogeneous_exists_equiv_at`,
  `Papers.arxiv_2406_01074.joyceCosetBot_exists_equiv_one`,
  `Papers.arxiv_2406_01074.genAlexander_exists_equiv_one`), and
  `Papers.arxiv_2406_01074.fixSubgroup`.
- Section 3, Proposition 3.2 (lines 270–273): `joyceCosetBot_equiv_of_isConj`,
  `Papers.arxiv_2406_01074.genAlexander_equiv_of_isConj`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01074

open Quandle
open scoped Quandles

/-! ### Right-Action Quandle Axioms and Coset Multiplication -/

section RightMagma

/-- Wrapper equipping a `Shelf` with its opposite (right-action) multiplication
`x * y = y ◃ x`. -/
@[ext]
structure Shelf.RightMagma (Q : Type*) where
  /-- The underlying element of `Q`. -/
  val : Q

instance {Q : Type*} [Shelf Q] : Mul (Shelf.RightMagma Q) where
  mul x y := ⟨y.val ◃ x.val⟩

@[simp] theorem Shelf.RightMagma.val_mul {Q : Type*} [Shelf Q] (x y : Shelf.RightMagma Q) :
    (x * y).val = y.val ◃ x.val := rfl

/-- Right-action idempotence `(Q1)` on `Shelf.RightMagma Q` for a quandle `Q`: `x * x = x`. -/
@[simp, grind =] theorem rightMagma_mul_self {Q : Type*} [Quandle Q] (x : Shelf.RightMagma Q) :
    x * x = x :=
  Shelf.RightMagma.ext Quandle.fix

/-- Right-action point symmetry bijectivity `(Q2)` on `Shelf.RightMagma Q` for a rack `Q`:
right multiplication `(· * x)` is bijective for every `x`. -/
theorem rightMagma_mulRight_bijective {Q : Type*} [Rack Q] (x : Shelf.RightMagma Q) :
    Function.Bijective (· * x) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun y ↦ ⟨x.val ◃⁻¹ y.val⟩,
      fun y ↦ Shelf.RightMagma.ext <| by
        simp only [Shelf.RightMagma.val_mul, Rack.invAct_act_eq],
      fun y ↦ Shelf.RightMagma.ext <| by
        simp only [Shelf.RightMagma.val_mul, Rack.act_invAct_eq]⟩

/-- Right-action self-distributivity `(Q3)` on `Shelf.RightMagma Q` for a shelf `Q`:
`(x * y) * z = (x * z) * (y * z)`. -/
theorem rightMagma_mul_right_distrib {Q : Type*} [Shelf Q] (x y z : Shelf.RightMagma Q) :
    (x * y) * z = (x * z) * (y * z) :=
  Shelf.RightMagma.ext <| by
    simp only [Shelf.RightMagma.val_mul]
    exact Shelf.self_distrib

/-- Right-action multiplication formula on Joyce's homogeneous coset quandle `Quandle.JoyceCoset`:
`(xH) * (yH) = (y * ψ (y⁻¹ * x))H`. -/
theorem rightMagma_joyceCoset_mul {G : Type*} [Group G] (H : Subgroup G) (ψ : MulAut G)
    [IsJoycePair H ψ] (x y : G) :
    (⟨JoyceCoset.mk H ψ x⟩ : Shelf.RightMagma (JoyceCoset H ψ)) *
        ⟨JoyceCoset.mk H ψ y⟩ =
      ⟨JoyceCoset.mk H ψ (y * ψ (y⁻¹ * x))⟩ :=
  Shelf.RightMagma.ext <| by
    simp only [Shelf.RightMagma.val_mul, JoyceCoset.mk_act_mk]

end RightMagma

/-! ### Generalized Alexander Operation `gaqOp` -/

section GaqOp

variable {G : Type*} [Group G]

/-- Right-action generalized Alexander quandle operation on a group `G` associated to
`ψ : MulAut G`: `gaqOp ψ x y = y * ψ (y⁻¹ * x)`. -/
def gaqOp (ψ : MulAut G) (x y : G) : G := y * ψ (y⁻¹ * x)

/-- Definitional unfolding of `Quandle.gaqOp`. -/
theorem gaqOp_def (ψ : MulAut G) (x y : G) : gaqOp ψ x y = y * ψ (y⁻¹ * x) := rfl

/-- Idempotence of the generalized Alexander operation: `gaqOp ψ x x = x`. -/
@[simp, grind =] theorem gaqOp_self (ψ : MulAut G) (x : G) : gaqOp ψ x x = x := by
  rw [gaqOp_def, inv_mul_cancel, map_one, mul_one]

/-- Left-unit evaluation of `Quandle.gaqOp`: `gaqOp ψ 1 y = y * ψ y⁻¹`. -/
@[simp, grind =] theorem gaqOp_one_left (ψ : MulAut G) (y : G) : gaqOp ψ 1 y = y * ψ y⁻¹ := by
  rw [gaqOp_def, mul_one]

/-- Right-unit evaluation of `Quandle.gaqOp`: `gaqOp ψ x 1 = ψ x`. -/
@[simp, grind =] theorem gaqOp_one_right (ψ : MulAut G) (x : G) : gaqOp ψ x 1 = ψ x := by
  rw [gaqOp_def, inv_one, one_mul, one_mul]

/-- Factorization of `gaqOp ψ x y` through `gaqOp ψ 1 y` and `ψ x`:
`gaqOp ψ x y = gaqOp ψ 1 y * ψ x`. -/
theorem gaqOp_eq_one_left_mul_map (ψ : MulAut G) (x y : G) :
    gaqOp ψ x y = gaqOp ψ 1 y * ψ x := by
  rw [gaqOp_def, gaqOp_one_left, map_mul, map_inv, mul_assoc]

/-- The generalized Alexander operation for the identity automorphism is first projection. -/
@[simp, grind =] theorem gaqOp_one (x y : G) : gaqOp (1 : MulAut G) x y = x := by
  rw [gaqOp_def, MulAut.one_apply, mul_inv_cancel_left]

/-- Left cancellation between `gaqOp ψ.symm` and `gaqOp ψ`. -/
@[simp, grind =] theorem gaqOp_symm_gaqOp (ψ : MulAut G) (x y : G) :
    gaqOp ψ.symm (gaqOp ψ x y) y = x := by
  rw [gaqOp_def, gaqOp_def, inv_mul_cancel_left, ψ.symm_apply_apply, mul_inv_cancel_left]

/-- Right cancellation between `gaqOp ψ` and `gaqOp ψ.symm`. -/
@[simp, grind =] theorem gaqOp_gaqOp_symm (ψ : MulAut G) (x y : G) :
    gaqOp ψ (gaqOp ψ.symm x y) y = x := by
  rw [gaqOp_def, gaqOp_def, inv_mul_cancel_left, ψ.apply_symm_apply, mul_inv_cancel_left]

/-- Right translation `x ↦ gaqOp ψ x y` is bijective for every `y : G`. -/
theorem gaqOp_right_bijective (ψ : MulAut G) (y : G) :
    Function.Bijective (fun x ↦ gaqOp ψ x y) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ gaqOp ψ.symm z y, fun x ↦ gaqOp_symm_gaqOp ψ x y, fun z ↦ gaqOp_gaqOp_symm ψ z y⟩

/-- Injectivity of right translation `x ↦ gaqOp ψ x y`. -/
@[simp] theorem gaqOp_right_inj (ψ : MulAut G) {x₁ x₂ y : G} :
    gaqOp ψ x₁ y = gaqOp ψ x₂ y ↔ x₁ = x₂ :=
  (gaqOp_right_bijective ψ y).injective.eq_iff

/-- Right self-distributivity of `Quandle.gaqOp`. -/
theorem gaqOp_right_distrib (ψ : MulAut G) (x y z : G) :
    gaqOp ψ (gaqOp ψ x y) z = gaqOp ψ (gaqOp ψ x z) (gaqOp ψ y z) := by
  rw [gaqOp_def, gaqOp_def, gaqOp_def, gaqOp_def, gaqOp_def]
  have hinner : (z * ψ (z⁻¹ * y))⁻¹ * (z * ψ (z⁻¹ * x)) = ψ (y⁻¹ * x) := by
    calc (z * ψ (z⁻¹ * y))⁻¹ * (z * ψ (z⁻¹ * x))
        = (ψ (z⁻¹ * y))⁻¹ * ψ (z⁻¹ * x) := by group
      _ = ψ ((z⁻¹ * y)⁻¹ * (z⁻¹ * x)) := by rw [← map_inv, ← map_mul]
      _ = ψ (y⁻¹ * x) := by congr 1; group
  rw [hinner, mul_assoc z, ← map_mul, ← mul_assoc z⁻¹ y]

/-- Right-multiplicative shift in the first argument of `Quandle.gaqOp`. -/
theorem gaqOp_mul_right (ψ : MulAut G) (x y z : G) :
    gaqOp ψ (x * z) y = gaqOp ψ x y * ψ z := by
  rw [gaqOp_def, gaqOp_def, ← mul_assoc y⁻¹ x z, map_mul, mul_assoc]

/-- Left-translation equivariance of `Quandle.gaqOp`. -/
theorem gaqOp_mul_mul_left (ψ : MulAut G) (z x y : G) :
    gaqOp ψ (z * x) (z * y) = z * gaqOp ψ x y := by
  rw [gaqOp_def, gaqOp_def, show (z * y)⁻¹ * (z * x) = y⁻¹ * x by group, mul_assoc]

end GaqOp

/-! ### Canonical Identification of `JoyceCoset ⊥ ψ`, `G`, and `GenAlexander G ψ` -/

section JoyceCosetBot

variable {G : Type*} [Group G]

variable (G) in
/-- Canonical bijection identifying `Quandle.JoyceCoset (⊥ : Subgroup G) ψ` with `G`. -/
def joyceCosetBotEquiv (ψ : MulAut G) : JoyceCoset (⊥ : Subgroup G) ψ ≃ G :=
  (JoyceCoset.equivQuotient (⊥ : Subgroup G) ψ).trans QuotientGroup.quotientBot.toEquiv

/-- Definitional unfolding of `Quandle.joyceCosetBotEquiv`. -/
theorem joyceCosetBotEquiv_def (ψ : MulAut G) :
    joyceCosetBotEquiv G ψ =
      (JoyceCoset.equivQuotient (⊥ : Subgroup G) ψ).trans QuotientGroup.quotientBot.toEquiv :=
  rfl

/-- Evaluation of `Quandle.joyceCosetBotEquiv G ψ` on a representative `JoyceCoset.mk ⊥ ψ g`. -/
@[simp, grind =] theorem joyceCosetBotEquiv_mk (ψ : MulAut G) (g : G) :
    joyceCosetBotEquiv G ψ (JoyceCoset.mk (⊥ : Subgroup G) ψ g) = g := rfl

/-- Evaluation of `(Quandle.joyceCosetBotEquiv G ψ).symm` on `g : G`. -/
@[simp, grind =] theorem joyceCosetBotEquiv_symm_apply (ψ : MulAut G) (g : G) :
    (joyceCosetBotEquiv G ψ).symm g = JoyceCoset.mk (⊥ : Subgroup G) ψ g := rfl

/-- Injectivity of `JoyceCoset.mk (⊥ : Subgroup G) ψ`. -/
theorem mk_bot_injective (ψ : MulAut G) : Function.Injective (JoyceCoset.mk (⊥ : Subgroup G) ψ) :=
  fun a b h ↦ by simpa only [joyceCosetBotEquiv_mk] using congrArg (joyceCosetBotEquiv G ψ) h

/-- Bijectivity of `JoyceCoset.mk (⊥ : Subgroup G) ψ`. -/
theorem mk_bot_bijective (ψ : MulAut G) : Function.Bijective (JoyceCoset.mk (⊥ : Subgroup G) ψ) :=
  ⟨mk_bot_injective ψ, fun x ↦ by
    induction x using JoyceCoset.ind with | h g => exact ⟨g, rfl⟩⟩

/-- Equality criterion for representatives in `JoyceCoset (⊥ : Subgroup G) ψ`. -/
@[simp] theorem mk_bot_inj (ψ : MulAut G) {a b : G} :
    JoyceCoset.mk (⊥ : Subgroup G) ψ a = JoyceCoset.mk (⊥ : Subgroup G) ψ b ↔ a = b :=
  (mk_bot_injective ψ).eq_iff

/-- Left-action quandle formula on `JoyceCoset (⊥ : Subgroup G) ψ` via `Quandle.gaqOp`. -/
theorem mk_bot_act_mk_bot (ψ : MulAut G) (x y : G) :
    JoyceCoset.mk (⊥ : Subgroup G) ψ x ◃ JoyceCoset.mk (⊥ : Subgroup G) ψ y =
      JoyceCoset.mk (⊥ : Subgroup G) ψ (gaqOp ψ y x) := by
  rw [JoyceCoset.mk_act_mk, gaqOp_def]

/-- Right-action magma multiplication on `JoyceCoset (⊥ : Subgroup G) ψ` via `Quandle.gaqOp`. -/
theorem rightMagma_mk_bot_mul (ψ : MulAut G) (x y : G) :
    (⟨JoyceCoset.mk (⊥ : Subgroup G) ψ x⟩ : Shelf.RightMagma (JoyceCoset (⊥ : Subgroup G) ψ)) *
        ⟨JoyceCoset.mk (⊥ : Subgroup G) ψ y⟩ =
      ⟨JoyceCoset.mk (⊥ : Subgroup G) ψ (gaqOp ψ x y)⟩ := by
  rw [rightMagma_joyceCoset_mul, gaqOp_def]

variable (G) in
/-- Canonical quandle isomorphism `Quandle.JoyceCoset (⊥ : Subgroup G) ψ ≃◃ GenAlexander G ψ`
sending `mk ⊥ ψ g` to `GenAlexander.ofVal g⁻¹`. -/
def joyceCosetBotEquivGenAlexander (ψ : MulAut G) :
    JoyceCoset (⊥ : Subgroup G) ψ ≃◃ GenAlexander G ψ where
  toFun x := GenAlexander.ofVal (joyceCosetBotEquiv G ψ x)⁻¹
  invFun y := (joyceCosetBotEquiv G ψ).symm y.val⁻¹
  left_inv x := by
    change (joyceCosetBotEquiv G ψ).symm ((joyceCosetBotEquiv G ψ x)⁻¹)⁻¹ = x
    rw [inv_inv, Equiv.symm_apply_apply]
  right_inv y := by
    change GenAlexander.ofVal (joyceCosetBotEquiv G ψ ((joyceCosetBotEquiv G ψ).symm y.val⁻¹))⁻¹ =
      y
    rw [Equiv.apply_symm_apply, inv_inv, GenAlexander.ofVal_val]
  map_act' {u v} := by
    induction u using JoyceCoset.ind with | h a =>
    induction v using JoyceCoset.ind with | h b =>
    refine GenAlexander.ext ?_
    simp only [JoyceCoset.mk_act_mk, joyceCosetBotEquiv_mk, GenAlexander.act_eq,
      mul_inv_rev, ← map_inv, inv_inv]

/-- Evaluation of `Quandle.joyceCosetBotEquivGenAlexander G ψ` on `JoyceCoset.mk ⊥ ψ g`. -/
@[simp, grind =] theorem joyceCosetBotEquivGenAlexander_mk (ψ : MulAut G) (g : G) :
    joyceCosetBotEquivGenAlexander G ψ (JoyceCoset.mk (⊥ : Subgroup G) ψ g) =
      GenAlexander.ofVal g⁻¹ := rfl

/-- Evaluation of `(Quandle.joyceCosetBotEquivGenAlexander G ψ).symm` on `y : GenAlexander G ψ`.
-/
@[simp, grind =] theorem joyceCosetBotEquivGenAlexander_symm_apply (ψ : MulAut G)
    (y : GenAlexander G ψ) :
    (joyceCosetBotEquivGenAlexander G ψ).symm y = JoyceCoset.mk (⊥ : Subgroup G) ψ y.val⁻¹ := rfl

end JoyceCosetBot

/-! ### Inner Automorphism Group Word Characterizations -/

section InnerAutWords

/-- Explicit word characterization of `Rack.innerAutSubgroup Q` for any nonempty rack `Q`: an
automorphism belongs to `Inn(Q)` iff it is a nonempty finite composition of `Rack.innerAut x` and
`(Rack.innerAut x)⁻¹`. -/
theorem mem_innerAutSubgroup_iff_word {Q : Type*} [Rack Q] [Nonempty Q] {α : Q ≃◃ Q} :
    α ∈ Rack.innerAutSubgroup Q ↔
      ∃ (n : ℕ) (_ : 0 < n) (x : Fin n → Q) (s : Fin n → Bool),
        α = (List.ofFn fun i ↦
          if s i then Rack.innerAut (x i) else (Rack.innerAut (x i))⁻¹).prod := by
  constructor
  · intro hα
    have hlist : ∃ l : List (Q × Bool),
        α = (l.map fun p ↦ if p.2 then Rack.innerAut p.1 else (Rack.innerAut p.1)⁻¹).prod := by
      rw [Rack.innerAutSubgroup_def] at hα
      induction hα using Subgroup.closure_induction with
      | mem u hu =>
        obtain ⟨x, rfl⟩ := hu
        exact ⟨[(x, true)], by simp⟩
      | one => exact ⟨[], rfl⟩
      | mul u v _ _ ihu ihv =>
        obtain ⟨lu, rfl⟩ := ihu
        obtain ⟨lv, rfl⟩ := ihv
        exact ⟨lu ++ lv, by simp only [List.map_append, List.prod_append]⟩
      | inv u _ ihu =>
        obtain ⟨lu, rfl⟩ := ihu
        refine ⟨(lu.map fun p ↦ (p.1, !p.2)).reverse, ?_⟩
        rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
        congr 1
        refine congrArg List.reverse (List.map_congr_left fun p _ ↦ ?_)
        rcases p with ⟨q, b⟩
        cases b <;> simp
    obtain ⟨l, rfl⟩ := hlist
    cases l with
    | nil =>
      obtain ⟨q₀⟩ := ‹Nonempty Q›
      refine ⟨2, by decide, fun _ ↦ q₀, ![true, false], ?_⟩
      simp [List.ofFn_succ]
    | cons hd tl =>
      let l' := hd :: tl
      refine ⟨l'.length, Nat.succ_pos tl.length, fun i ↦ (l'.get i).1, fun i ↦ (l'.get i).2, ?_⟩
      have hmap :
          (List.ofFn fun i : Fin l'.length ↦
            if (l'.get i).2 then Rack.innerAut (l'.get i).1
            else (Rack.innerAut (l'.get i).1)⁻¹) =
            l'.map fun p ↦ if p.2 then Rack.innerAut p.1 else (Rack.innerAut p.1)⁻¹ := by
        rw [List.ofFn_comp' l'.get
          (fun p : Q × Bool ↦ if p.2 then Rack.innerAut p.1 else (Rack.innerAut p.1)⁻¹),
          List.ofFn_get]
      rw [hmap]
  · rintro ⟨n, _, x, s, rfl⟩
    refine Subgroup.list_prod_mem _ fun u hu ↦ ?_
    rw [List.mem_ofFn] at hu
    obtain ⟨i, rfl⟩ := hu
    cases s i
    · exact Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup (x i))
    · exact Rack.innerAut_mem_innerAutSubgroup (x i)

private lemma prod_map_innerAut_inv {Q : Type*} [Rack Q] [Finite Q] (l : List Q) :
    ∃ l' : List Q, (l.map Rack.innerAut).prod⁻¹ = (l'.map Rack.innerAut).prod := by
  have hfin : Finite (Q ≃◃ Q) :=
    Finite.of_injective (ShelfEquiv.toPermHom Q) (ShelfEquiv.toPermHom_injective Q)
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a tl ih =>
    obtain ⟨l', hl'⟩ := ih
    refine ⟨l' ++ List.replicate (orderOf (Rack.innerAut a) - 1) a, ?_⟩
    rw [List.map_cons, List.prod_cons, mul_inv_rev, hl', List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate]
    congr 1
    have hpos : 0 < orderOf (Rack.innerAut a) :=
      (isOfFinOrder_of_finite (Rack.innerAut a)).orderOf_pos
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]

/-- Positive-word characterization of `Rack.innerAutSubgroup Q` for any finite rack `Q`: every
element of `Inn(Q)` is either `1` or a nonempty finite product of `Rack.innerAut x` without
inverses. -/
theorem mem_innerAutSubgroup_iff_pos_word_of_finite {Q : Type*} [Rack Q] [Finite Q]
    {α : Q ≃◃ Q} :
    α ∈ Rack.innerAutSubgroup Q ↔
      α = 1 ∨ ∃ (n : ℕ) (_ : 0 < n) (x : Fin n → Q),
        α = (List.ofFn fun i ↦ Rack.innerAut (x i)).prod := by
  constructor
  · intro hα
    have hlist : ∃ l : List Q, α = (l.map Rack.innerAut).prod := by
      rw [Rack.innerAutSubgroup_def] at hα
      induction hα using Subgroup.closure_induction with
      | mem u hu =>
        obtain ⟨x, rfl⟩ := hu
        exact ⟨[x], by simp⟩
      | one => exact ⟨[], rfl⟩
      | mul u v _ _ ihu ihv =>
        obtain ⟨lu, rfl⟩ := ihu
        obtain ⟨lv, rfl⟩ := ihv
        exact ⟨lu ++ lv, by simp only [List.map_append, List.prod_append]⟩
      | inv u _ ihu =>
        obtain ⟨lu, rfl⟩ := ihu
        exact prod_map_innerAut_inv lu
    obtain ⟨l, rfl⟩ := hlist
    cases l with
    | nil => exact Or.inl rfl
    | cons hd tl =>
      let l' := hd :: tl
      refine Or.inr ⟨l'.length, Nat.succ_pos tl.length, l'.get, ?_⟩
      symm
      rw [List.ofFn_comp' l'.get Rack.innerAut, List.ofFn_get]
  · rintro (rfl | ⟨n, _, x, rfl⟩)
    · exact Subgroup.one_mem _
    · refine Subgroup.list_prod_mem _ fun u hu ↦ ?_
      rw [List.mem_ofFn] at hu
      obtain ⟨i, rfl⟩ := hu
      exact Rack.innerAut_mem_innerAutSubgroup (x i)

end InnerAutWords

/-! ### Orbit Decomposition into Homogeneous Subquandles -/

section Orbits

variable {Q : Type*} [Quandle Q]

/-- The `Inn(Q)`-orbit of `x₀ : Q` as a `Subquandle Q`. -/
def orbitSubquandle (x₀ : Q) : Subquandle Q where
  carrier := MulAction.orbit (Rack.innerAutSubgroup Q) x₀
  act_mem' {y z} _ hz := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hz
    refine ⟨⟨Rack.innerAut y, Rack.innerAut_mem_innerAutSubgroup y⟩ * g, ?_⟩
    change Rack.innerAut y (g • x₀) = y ◃ z
    rw [hg, Rack.innerAut_apply]
  invAct_mem' {y z} _ hz := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hz
    refine ⟨⟨Rack.innerAut y, Rack.innerAut_mem_innerAutSubgroup y⟩⁻¹ * g, ?_⟩
    change (Rack.innerAut y)⁻¹ (g • x₀) = y ◃⁻¹ z
    rw [hg, Rack.innerAut_inv_apply]

/-- Underlying set of `Quandle.orbitSubquandle x₀` is
`MulAction.orbit (Rack.innerAutSubgroup Q) x₀`. -/
theorem coe_orbitSubquandle (x₀ : Q) :
    (orbitSubquandle x₀ : Set Q) = MulAction.orbit (Rack.innerAutSubgroup Q) x₀ := rfl

/-- Membership characterization for `Quandle.orbitSubquandle x₀`. -/
@[simp, grind =] theorem mem_orbitSubquandle {x₀ y : Q} :
    y ∈ orbitSubquandle x₀ ↔ y ∈ MulAction.orbit (Rack.innerAutSubgroup Q) x₀ := Iff.rfl

/-- Every element `x₀` belongs to its own `Inn(Q)`-orbit subquandle `orbitSubquandle x₀`. -/
theorem self_mem_orbitSubquandle (x₀ : Q) : x₀ ∈ orbitSubquandle x₀ :=
  MulAction.mem_orbit_self x₀

/-- For any quandle `Q` and `x₀ : Q`, the orbit `MulAction.orbit (Rack.innerAutSubgroup Q) x₀`
is a subquandle of `Q`. -/
theorem orbit_innerAutSubgroup_isSubquandle (x₀ : Q) :
    ∃ U : Subquandle Q, (U : Set Q) = MulAction.orbit (Rack.innerAutSubgroup Q) x₀ :=
  ⟨orbitSubquandle x₀, rfl⟩

/-- Every `Inn(Q)`-orbit subquandle `Quandle.orbitSubquandle x₀` is homogeneous
(`Rack.IsHomogeneous`). -/
theorem orbit_innerAutSubgroup_isHomogeneous (x₀ : Q) :
    Rack.IsHomogeneous (orbitSubquandle x₀) := by
  rw [Rack.isHomogeneous_iff]
  refine ⟨⟨⟨x₀, self_mem_orbitSubquandle x₀⟩⟩, fun u v ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := MulAction.mem_orbit_iff.mp u.2
  obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp v.2
  let g : Rack.innerAutSubgroup Q := g₂ * g₁⁻¹
  have hmem : ∀ z : orbitSubquandle x₀, g.1 z.1 ∈ orbitSubquandle x₀ := fun z ↦ by
    obtain ⟨gz, hgz⟩ := MulAction.mem_orbit_iff.mp z.2
    refine ⟨g * gz, ?_⟩
    change (g * gz) • x₀ = g.1 z.1
    rw [mul_smul, hgz]
    rfl
  have hmem_inv : ∀ z : orbitSubquandle x₀, g.1.symm z.1 ∈ orbitSubquandle x₀ := fun z ↦ by
    obtain ⟨gz, hgz⟩ := MulAction.mem_orbit_iff.mp z.2
    refine ⟨g⁻¹ * gz, ?_⟩
    change (g⁻¹ * gz) • x₀ = g.1.symm z.1
    rw [mul_smul, hgz]
    rfl
  refine ⟨{ toFun := fun z ↦ ⟨g.1 z.1, hmem z⟩
            invFun := fun z ↦ ⟨g.1.symm z.1, hmem_inv z⟩
            left_inv := fun z ↦ Subtype.ext (g.1.symm_apply_apply z.1)
            right_inv := fun z ↦ Subtype.ext (g.1.apply_symm_apply z.1)
            map_act' := fun {a b} ↦ Subtype.ext <| by
              simp only [Subrack.coe_act, g.1.map_act] }, ?_⟩
  apply Subtype.ext
  have hu : g₁.1 x₀ = u.1 := hg₁
  have hv : g₂.1 x₀ = v.1 := hg₂
  change g₂.1 (g₁.1⁻¹ u.1) = v.1
  rw [← hu, ShelfEquiv.inv_apply_self, hv]

end Orbits

/-! ### Basepoint-Preserving Isomorphisms of Homogeneous and Generalized Alexander Quandles -/

section BasepointEquiv

/-- Given two isomorphic homogeneous racks `Q` and `Q'`, and arbitrary elements `x : Q` and
`x' : Q'`, there exists a rack isomorphism `f : Q ≃◃ Q'` satisfying `f x = x'`. -/
theorem isHomogeneous_exists_equiv_at {Q Q' : Type*} [Rack Q] [Rack Q']
    (hQ : Rack.IsHomogeneous Q) (hQ' : Rack.IsHomogeneous Q')
    (hne : Nonempty (Q ≃◃ Q')) (x : Q) (x' : Q') :
    ∃ f : Q ≃◃ Q', f x = x' := by
  obtain ⟨f₀⟩ := hne
  obtain ⟨g₁, hg₁⟩ := (Rack.isHomogeneous_iff.mp hQ).2 x x
  obtain ⟨g₂, hg₂⟩ := (Rack.isHomogeneous_iff.mp hQ').2 (f₀ x) x'
  refine ⟨(g₁.trans f₀).trans g₂, ?_⟩
  simp only [ShelfEquiv.trans_apply, hg₁, hg₂]

/-- If two generalized Alexander quandles `JoyceCoset (⊥ : Subgroup G) ψ` and
`JoyceCoset (⊥ : Subgroup G') ψ'` are isomorphic, then there exists a quandle isomorphism
sending the identity coset of `G` to the identity coset of `G'`. -/
theorem joyceCosetBot_exists_equiv_one {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ')) :
    ∃ f : JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ',
      f (JoyceCoset.mk (⊥ : Subgroup G) ψ 1) = JoyceCoset.mk (⊥ : Subgroup G') ψ' 1 :=
  isHomogeneous_exists_equiv_at
    (Rack.isHomogeneous_joyceCoset (⊥ : Subgroup G) ψ)
    (Rack.isHomogeneous_joyceCoset (⊥ : Subgroup G') ψ') h _ _

/-- Every generalized Alexander quandle `Quandle.GenAlexander G ψ` is homogeneous. -/
theorem isHomogeneous_genAlexander {G : Type*} [Group G] (ψ : MulAut G) :
    Rack.IsHomogeneous (GenAlexander G ψ) :=
  (Rack.isHomogeneous_congr (joyceCosetBotEquivGenAlexander G ψ)).mp
    (Rack.isHomogeneous_joyceCoset (⊥ : Subgroup G) ψ)

/-- If `GenAlexander G ψ` and `GenAlexander G' ψ'` are isomorphic, then there exists a quandle
isomorphism sending `GenAlexander.ofVal 1` to `GenAlexander.ofVal 1`. -/
theorem genAlexander_exists_equiv_one {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : Nonempty (GenAlexander G ψ ≃◃ GenAlexander G' ψ')) :
    ∃ f : GenAlexander G ψ ≃◃ GenAlexander G' ψ',
      f (GenAlexander.ofVal 1) = GenAlexander.ofVal 1 :=
  isHomogeneous_exists_equiv_at (isHomogeneous_genAlexander ψ) (isHomogeneous_genAlexander ψ') h _ _

end BasepointEquiv

/-! ### Conjugacy of Automorphisms and Isomorphism of Generalized Alexander Quandles -/

section IsConj

/-- If two automorphisms `ψ, ψ' : MulAut G` are conjugate in `MulAut G`, then the corresponding
generalized Alexander quandles `GenAlexander G ψ` and `GenAlexander G ψ'` are isomorphic. -/
theorem genAlexander_equiv_of_isConj {G : Type*} [Group G] {ψ ψ' : MulAut G} (h : IsConj ψ ψ') :
    Nonempty (GenAlexander G ψ ≃◃ GenAlexander G ψ') := by
  obtain ⟨φ, hφ⟩ := isConj_iff.mp h
  have hcomm : ∀ g : G, φ (ψ g) = ψ' (φ g) := fun g ↦ by
    have hmul : φ * ψ = ψ' * φ := by rw [← hφ]; group
    exact DFunLike.congr_fun hmul g
  exact ⟨GenAlexander.mapEquiv ψ ψ' φ hcomm⟩

/-- If two automorphisms `ψ, ψ' : MulAut G` are conjugate in `MulAut G`, then the corresponding
coset quandles `JoyceCoset (⊥ : Subgroup G) ψ` and `JoyceCoset (⊥ : Subgroup G) ψ'` are
isomorphic. -/
theorem joyceCosetBot_equiv_of_isConj {G : Type*} [Group G] {ψ ψ' : MulAut G} (h : IsConj ψ ψ') :
    Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G) ψ') := by
  obtain ⟨e⟩ := genAlexander_equiv_of_isConj h
  exact ⟨((joyceCosetBotEquivGenAlexander G ψ).trans e).trans
    (joyceCosetBotEquivGenAlexander G ψ').symm⟩

end IsConj

/-! ### Fixed-Point Subgroup -/

section FixSubgroup

/-- The fixed-point subgroup `Fix(ψ, G) = {g : G | ψ g = g}` of an automorphism `ψ : MulAut G`. -/
def fixSubgroup {G : Type*} [Group G] (ψ : MulAut G) : Subgroup G where
  carrier := {g : G | ψ g = g}
  mul_mem' {a b} ha hb := by change ψ (a * b) = a * b; rw [map_mul, ha, hb]
  one_mem' := map_one ψ
  inv_mem' {a} ha := by change ψ a⁻¹ = a⁻¹; rw [map_inv, ha]

/-- Definitional unfolding of the underlying set of `Quandle.fixSubgroup`. -/
theorem fixSubgroup_def {G : Type*} [Group G] (ψ : MulAut G) :
    (fixSubgroup ψ : Set G) = {g : G | ψ g = g} := rfl

/-- Membership characterization for `Quandle.fixSubgroup ψ`: `g ∈ fixSubgroup ψ ↔ ψ g = g`. -/
@[simp, grind =] theorem mem_fixSubgroup_iff {G : Type*} [Group G] {ψ : MulAut G} {g : G} :
    g ∈ fixSubgroup ψ ↔ ψ g = g := Iff.rfl

/-- Every automorphism `ψ : MulAut G` fixes `fixSubgroup ψ` pointwise, forming a Joyce pair. -/
instance instIsJoycePairFixSubgroup {G : Type*} [Group G] (ψ : MulAut G) :
    IsJoycePair (fixSubgroup ψ) ψ := ⟨fun _ hg ↦ hg⟩

/-- A subgroup `H ≤ G` forms a Joyce pair with `ψ` iff `H ≤ fixSubgroup ψ`. -/
theorem isJoycePair_iff_le_fixSubgroup {G : Type*} [Group G] {H : Subgroup G} {ψ : MulAut G} :
    IsJoycePair H ψ ↔ H ≤ fixSubgroup ψ :=
  ⟨fun h _ hg ↦ mem_fixSubgroup_iff.mpr (h.fix_mem hg), fun h ↦ ⟨fun _ hg ↦ h hg⟩⟩

end FixSubgroup

end Papers.arxiv_2406_01074

end
