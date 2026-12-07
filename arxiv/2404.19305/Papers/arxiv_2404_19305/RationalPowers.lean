module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v3), https://arxiv.org/abs/2404.19305v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19305.PositiveRanges
public import Papers.arxiv_2404_19305.TensorPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational Powers of Physical Quantities

This module formalizes rational powers `R^q` (`q = m / n > 0`) of one-dimensional real quantity
spaces via positive homogeneous functions `HomogeneousPos R q`, their Grothendieck difference
space `SignedHomogeneous R q`, the dual space `RatPower R q := (SignedHomogeneous R q)*`, the
unit-independent canonical isomorphism `R^m ≃ₗ[ℝ] (R^(m/n))^n` (and its dual isomorphism), and the
specialization `q = 1 / 2` recovering `sqrtQuantity` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_19305.HomogeneousPos`: positive homogeneous functions `f : R_{>0} → ℝ_{>0}`
  of degree `q`, forming a `PositiveRange`.
* `Papers.arxiv_2404_19305.SignedHomogeneous`: Grothendieck difference space
  `GrothendieckDiff (HomogeneousPos R q)` equipped with `IsOneDimOrderedSpace`.
* `Papers.arxiv_2404_19305.RatPower`: rational-power quantity space `(SignedHomogeneous R q)*`
  equipped with `AddCommGroup`, `Module ℝ`, `LinearOrder`, and `IsOneDimOrderedSpace`.
* `Papers.arxiv_2404_19305.hatUnit` and `Papers.arxiv_2404_19305.hatUnit_smul`: canonical unit
  assignment `R_0 ↦ R̂_0 ∈ (R^q)_{>0}` and scaling law `(κ • R_0)^ = κ^q • R̂_0`.
* `Papers.arxiv_2404_19305.ratPowerCancelIso`,
  `Papers.arxiv_2404_19305.ratPowerCancelIso_lt_iff`,
  `Papers.arxiv_2404_19305.ratPowerDualCancelIso`,
  `Papers.arxiv_2404_19305.ratPowerDualCancelIso_lt_iff`, and
  `Papers.arxiv_2404_19305.ratPowerDualCancelIsoOrderIso`: unit-independent canonical linear
  and order isomorphisms `R^m ≃ₗ[ℝ] (R^(m/n))^n` and `(R^m)* ≃ₗ[ℝ] ((R^(m/n))^n)*`.
* `Papers.arxiv_2404_19305.ratHalfSquareEquiv`,
  `Papers.arxiv_2404_19305.sqrtQuantity_ratHalfSquareEquiv`, and
  `Papers.arxiv_2404_19305.ratPower_two_thirds_witness`: compatibility at `q = 1 / 2` with
  `sqrtQuantity` and concrete `q = 2 / 3` and `q = 1 / 2` witness.

## Source correspondence

* `SSPDRevision.tex` (`arXiv:2404.19305v3`), Appendix C, Section `sec:RE` (lines 2017–2098):
  equations `defMq`, `defQ`, `defRhat`, `canonicaliso`, `R1R0`, and `hatR1`, and specialization
  to `q = 1 / 2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

universe u

open Module TensorProduct

section HomogeneousFunctions

variable (R : Type u) [AddCommGroup R] [Module ℝ R] [LinearOrder R] [IsOneDimOrderedSpace R]

/-- Positive homogeneous functions `f : R_{>0} → PosReal` of degree `q : ℝ`, satisfying
`f (κ • r) = κ ^ q * f r` for all `κ ∈ ℝ_{>0}` and `r ∈ R_{>0}`. -/
@[ext]
structure HomogeneousPos (q : ℝ) : Type u where
  /-- Underlying positive-valued function on `posRay R`. -/
  toFun : {r : R // r ∈ posRay R} → PosReal
  /-- Positive homogeneity of degree `q`. -/
  map_smul_pos' : ∀ (κ : PosReal) (r : {r : R // r ∈ posRay R}),
    toFun (κ • r) = ⟨κ.1 ^ q, Real.rpow_pos_of_pos κ.2 q⟩ * toFun r

namespace HomogeneousPos

variable {R}

/-- Coercion of a homogeneous function to its underlying map `posRay R → PosReal`. -/
instance instFunLike (q : ℝ) : FunLike (HomogeneousPos R q) {r : R // r ∈ posRay R} PosReal :=
  DFunLike.mk (fun f ↦ f.toFun) (fun f₁ f₂ h ↦ by cases f₁; cases f₂; congr)

@[simp]
theorem map_smul_pos {q : ℝ} (f : HomogeneousPos R q) (κ : PosReal)
    (r : {r : R // r ∈ posRay R}) :
    f (κ • r) = ⟨κ.1 ^ q, Real.rpow_pos_of_pos κ.2 q⟩ * f r :=
  f.map_smul_pos' κ r

/-- Pointwise addition of homogeneous functions of degree `q`. -/
instance instAdd (q : ℝ) : Add (HomogeneousPos R q) where
  add f₁ f₂ :=
    { toFun := fun r ↦ f₁ r + f₂ r
      map_smul_pos' := fun κ r ↦ by
        rw [f₁.map_smul_pos, f₂.map_smul_pos, ← mul_add] }

@[simp]
theorem add_apply {q : ℝ} (f₁ f₂ : HomogeneousPos R q) (r : {r : R // r ∈ posRay R}) :
    (f₁ + f₂) r = f₁ r + f₂ r :=
  rfl

/-- Pointwise `PosReal`-scalar multiplication of homogeneous functions of degree `q`. -/
instance instSMulPosReal (q : ℝ) : SMul PosReal (HomogeneousPos R q) where
  smul a f :=
    { toFun := fun r ↦ a * f r
      map_smul_pos' := fun κ r ↦ by
        rw [f.map_smul_pos, ← mul_assoc, mul_comm a, mul_assoc] }

@[simp]
theorem smul_apply {q : ℝ} (a : PosReal) (f : HomogeneousPos R q)
    (r : {r : R // r ∈ posRay R}) :
    (a • f) r = a * f r :=
  rfl

/-- Canonical homogeneous function of degree `q` taking value `c : PosReal` at the reference unit
`u : posRay R`. -/
noncomputable def ofUnit (q : ℝ) (u : {r : R // r ∈ posRay R}) (c : PosReal) :
    HomogeneousPos R q where
  toFun r :=
    let ratio : ℝ := rayRatio (isOneDimPosRay_posRay R) u.2 r.1
    have hratio : 0 < ratio := rayRatio_pos (isOneDimPosRay_posRay R) r.2 u.2
    ⟨ratio ^ q, Real.rpow_pos_of_pos hratio q⟩ * c
  map_smul_pos' κ r := by
    ext
    change (rayRatio (isOneDimPosRay_posRay R) u.2 (κ • r).1) ^ q * c.1 =
      κ.1 ^ q * ((rayRatio (isOneDimPosRay_posRay R) u.2 r.1) ^ q * c.1)
    rw [coe_smul_posRay, rayRatio_smul_left,
      Real.mul_rpow κ.2.le (rayRatio_pos (isOneDimPosRay_posRay R) r.2 u.2).le, mul_assoc]

private theorem ofUnit_apply (q : ℝ) (u r : {r : R // r ∈ posRay R}) (c : PosReal) :
    (ofUnit q u c r).1 = (rayRatio (isOneDimPosRay_posRay R) u.2 r.1) ^ q * c.1 :=
  rfl

@[simp]
theorem ofUnit_apply_self (q : ℝ) (u : {r : R // r ∈ posRay R}) (c : PosReal) :
    ofUnit q u c u = c := by
  ext
  rw [ofUnit_apply, rayRatio_self, Real.one_rpow, one_mul]

/-- Every homogeneous function `f` of degree `q` equals `ofUnit q u (f u)` for any `u ∈ posRay R`.
-/
theorem eq_ofUnit {q : ℝ} (f : HomogeneousPos R q) (u : {r : R // r ∈ posRay R}) :
    f = ofUnit q u (f u) := by
  ext r
  let hP := isOneDimPosRay_posRay R
  let ratio : ℝ := rayRatio hP u.2 r.1
  have hratio : 0 < ratio := rayRatio_pos hP r.2 u.2
  have hru : (⟨ratio, hratio⟩ : PosReal) • u = r := by
    ext
    rw [coe_smul_posRay]
    exact rayRatio_smul_right hP u.2 r.1
  calc
    (f r).1 = (f ((⟨ratio, hratio⟩ : PosReal) • u)).1 := by rw [hru]
    _ = ratio ^ q * (f u).1 := congrArg Subtype.val (f.map_smul_pos ⟨ratio, hratio⟩ u)
    _ = (ofUnit q u (f u) r).1 := rfl

private theorem smul_ofUnit_one (q : ℝ) (u : {r : R // r ∈ posRay R}) (c : PosReal) :
    c • ofUnit q u 1 = ofUnit q u c := by
  ext r
  change c.1 * (ofUnit q u 1 r).1 = (ofUnit q u c r).1
  rw [ofUnit_apply, ofUnit_apply, Positive.val_one, mul_one, mul_comm]

/-- `HomogeneousPos R q` forms a one-dimensional positive range under pointwise addition and
`PosReal`-scalar action. -/
noncomputable instance instPositiveRange (q : ℝ) : PositiveRange (HomogeneousPos R q) where
  nonempty :=
    let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
    ⟨ofUnit q u₀ 1⟩
  add_comm f₁ f₂ := by ext r; exact add_comm (f₁ r).1 (f₂ r).1
  add_assoc f₁ f₂ f₃ := by ext r; exact add_assoc (f₁ r).1 (f₂ r).1 (f₃ r).1
  mul_smul_pos a b f := by ext r; exact (mul_assoc a.1 b.1 (f r).1).symm
  smul_eq_self_iff a f := by
    let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
    constructor
    · intro h
      have hu : a * f u₀ = f u₀ := DFunLike.congr_fun h u₀
      exact (PositiveRange.smul_eq_self_iff a (f u₀)).mp hu
    · rintro rfl
      ext r
      exact one_mul (f r).1
  smul_add_pos a f₁ f₂ := by ext r; exact mul_add a.1 (f₁ r).1 (f₂ r).1
  add_smul_pos a b f := by ext r; exact add_mul a.1 b.1 (f r).1
  exists_pos_smul f₁ f₂ := by
    let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
    refine ⟨f₁ u₀ * (f₂ u₀)⁻¹, ?_⟩
    conv_lhs => rw [eq_ofUnit f₁ u₀]
    conv_rhs => rw [eq_ofUnit f₂ u₀]
    rw [ofUnit_apply_self]
    ext r
    change (ofUnit q u₀ (f₁ u₀) r).1 = ((f₁ u₀).1 * (f₂ u₀).1⁻¹) * (ofUnit q u₀ (f₂ u₀) r).1
    rw [ofUnit_apply, ofUnit_apply, mul_left_comm, inv_mul_cancel_right₀ (f₂ u₀).2.ne']

end HomogeneousPos

/-! ### Signed homogeneous space and rational-power space `R^q` -/

/-- Signed homogeneous space `S^q := GrothendieckDiff (HomogeneousPos R q)`. -/
abbrev SignedHomogeneous (q : ℝ) : Type u :=
  GrothendieckDiff (HomogeneousPos R q)

/-- Rational power `R^q := (S^q)*` of a one-dimensional real ordered quantity space `R`. -/
@[ext]
structure RatPower (q : ℝ) : Type u where
  /-- Underlying linear functional on `SignedHomogeneous R q`. -/
  toDual : Module.Dual ℝ (SignedHomogeneous R q)

namespace RatPower

variable {R}

theorem toDual_injective {q : ℝ} : Function.Injective (RatPower.toDual (R := R) (q := q)) :=
  fun _ _ h ↦ RatPower.ext h

noncomputable instance instAdd (q : ℝ) : Add (RatPower R q) := ⟨fun x y ↦ ⟨x.toDual + y.toDual⟩⟩
noncomputable instance instZero (q : ℝ) : Zero (RatPower R q) := ⟨⟨0⟩⟩
noncomputable instance instNeg (q : ℝ) : Neg (RatPower R q) := ⟨fun x ↦ ⟨-x.toDual⟩⟩
noncomputable instance instSub (q : ℝ) : Sub (RatPower R q) := ⟨fun x y ↦ ⟨x.toDual - y.toDual⟩⟩
noncomputable instance instSMulNat (q : ℝ) : SMul ℕ (RatPower R q) := ⟨fun n x ↦ ⟨n • x.toDual⟩⟩
noncomputable instance instSMulInt (q : ℝ) : SMul ℤ (RatPower R q) := ⟨fun n x ↦ ⟨n • x.toDual⟩⟩
noncomputable instance instSMulReal (q : ℝ) : SMul ℝ (RatPower R q) := ⟨fun c x ↦ ⟨c • x.toDual⟩⟩

@[simp] theorem toDual_add {q : ℝ} (x y : RatPower R q) :
    (x + y).toDual = x.toDual + y.toDual := rfl
@[simp] theorem toDual_zero {q : ℝ} : (0 : RatPower R q).toDual = 0 := rfl
@[simp] theorem toDual_neg {q : ℝ} (x : RatPower R q) : (-x).toDual = -x.toDual := rfl
@[simp] theorem toDual_sub {q : ℝ} (x y : RatPower R q) :
    (x - y).toDual = x.toDual - y.toDual := rfl
@[simp] theorem toDual_smul {q : ℝ} (c : ℝ) (x : RatPower R q) :
    (c • x).toDual = c • x.toDual := rfl

/-- Additive commutative group structure on `RatPower R q`. -/
noncomputable instance instAddCommGroup (q : ℝ) : AddCommGroup (RatPower R q) :=
  toDual_injective.addCommGroup RatPower.toDual rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `RatPower R q`. -/
noncomputable instance instModule (q : ℝ) : Module ℝ (RatPower R q) :=
  Function.Injective.module ℝ
    { toFun := RatPower.toDual, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    toDual_injective (fun _ _ ↦ rfl)

variable (R)

/-- Canonical linear equivalence `RatPower R q ≃ₗ[ℝ] Module.Dual ℝ (SignedHomogeneous R q)`. -/
noncomputable def toDualLinearEquiv (q : ℝ) :
    RatPower R q ≃ₗ[ℝ] Module.Dual ℝ (SignedHomogeneous R q) where
  toFun := RatPower.toDual
  invFun := RatPower.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R}

private noncomputable def refBasisElem (q : ℝ) : SignedHomogeneous R q :=
  let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
  (embedPosRange (HomogeneousPos R q) (HomogeneousPos.ofUnit q u₀ 1)).1

private theorem refBasisElem_mem_posRay (q : ℝ) :
    refBasisElem (R := R) q ∈ posRay (SignedHomogeneous R q) :=
  let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
  (embedPosRange (HomogeneousPos R q) (HomogeneousPos.ofUnit q u₀ 1)).2

private theorem embed_eq_smul_refBasis (q : ℝ) (f : HomogeneousPos R q) :
    let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
    (embedPosRange (HomogeneousPos R q) f).1 = (f u₀).1 • refBasisElem (R := R) q := by
  dsimp only
  let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
  have hf : f = (f u₀) • HomogeneousPos.ofUnit q u₀ 1 :=
    (HomogeneousPos.eq_ofUnit f u₀).trans (HomogeneousPos.smul_ofUnit_one q u₀ (f u₀)).symm
  have hsm := congrArg Subtype.val
    ((embedPosRange (HomogeneousPos R q)).map_smul (f u₀) (HomogeneousPos.ofUnit q u₀ 1))
  rw [coe_smul_posRay] at hsm
  conv_lhs => rw [hf]
  exact hsm

private theorem toDual_eq_of_eval_ref {q : ℝ} {x y : RatPower R q}
    (h : x.toDual (refBasisElem q) = y.toDual (refBasisElem q)) : x = y := by
  apply RatPower.ext
  apply grothendieckDual_ext
  intro f
  rw [embed_eq_smul_refBasis q f, map_smul, map_smul, h]

private theorem dualPos_iff_eval_ref_pos {q : ℝ} (ρ : Module.Dual ℝ (SignedHomogeneous R q)) :
    ρ ∈ dualPos (posRay (SignedHomogeneous R q)) ↔ 0 < ρ (refBasisElem q) := by
  rw [mem_dualPos_iff]
  refine ⟨fun hρ ↦ hρ _ (refBasisElem_mem_posRay q), fun hpos s hs ↦ ?_⟩
  let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
  let f : HomogeneousPos R q := (embedPosRange (HomogeneousPos R q)).symm ⟨s, hs⟩
  have hfs : (embedPosRange (HomogeneousPos R q) f).1 = s :=
    congrArg Subtype.val ((embedPosRange (HomogeneousPos R q)).apply_symm_apply ⟨s, hs⟩)
  rw [← hfs, embed_eq_smul_refBasis q f, map_smul, smul_eq_mul]
  exact mul_pos (f u₀).2 hpos

/-- Strict order on `RatPower R q` induced by `dualPos (posRay (SignedHomogeneous R q))`. -/
def ratPowerLT {q : ℝ} (x y : RatPower R q) : Prop :=
  y.toDual - x.toDual ∈ dualPos (posRay (SignedHomogeneous R q))

private theorem ratPowerLT_iff_eval_ref {q : ℝ} (x y : RatPower R q) :
    ratPowerLT x y ↔ x.toDual (refBasisElem q) < y.toDual (refBasisElem q) := by
  unfold ratPowerLT
  rw [dualPos_iff_eval_ref_pos, LinearMap.sub_apply, sub_pos]

/-- Linear order on `RatPower R q` induced by the dual orientation of `SignedHomogeneous R q`. -/
@[instance_reducible]
noncomputable def ratPowerLinearOrder (q : ℝ) : LinearOrder (RatPower R q) :=
  have hinj : Function.Injective (fun x : RatPower R q ↦ x.toDual (refBasisElem q)) :=
    fun _ _ h ↦ toDual_eq_of_eval_ref h
  have hlaws := partialOrderLawsOfInjMap hinj ratPowerLT_iff_eval_ref
  { le x y := x = y ∨ ratPowerLT x y
    lt := ratPowerLT
    le_refl _ := Or.inl rfl
    le_trans := hlaws.1
    lt_iff_le_not_ge := hlaws.2.1
    le_antisymm := hlaws.2.2.1
    le_total := hlaws.2.2.2
    toDecidableLE := Classical.decRel _ }

noncomputable instance instLinearOrder (q : ℝ) : LinearOrder (RatPower R q) :=
  ratPowerLinearOrder q

/-- An element `x : RatPower R q` lies in `posRay (RatPower R q)` iff `x.toDual` lies in
`dualPos (posRay (SignedHomogeneous R q))`. -/
theorem mem_posRay_iff {q : ℝ} (x : RatPower R q) :
    x ∈ posRay (RatPower R q) ↔ x.toDual ∈ dualPos (posRay (SignedHomogeneous R q)) := by
  rw [Papers.arxiv_2404_19305.mem_posRay_iff]
  change ratPowerLT 0 x ↔ _
  unfold ratPowerLT
  rw [toDual_zero, sub_zero]

/-- `RatPower R q` is a one-dimensional real ordered vector space. -/
instance instIsOneDimOrderedSpace (q : ℝ) : IsOneDimOrderedSpace (RatPower R q) where
  add_le_add_left a b hab c := by
    have hle : ∀ x y : RatPower R q,
        x ≤ y ↔ x.toDual (refBasisElem q) ≤ y.toDual (refBasisElem q) := fun x y ↦ by
      rw [le_iff_eq_or_lt, le_iff_eq_or_lt]
      exact or_congr ⟨fun h ↦ by rw [h], fun h ↦ toDual_eq_of_eval_ref h⟩
        (ratPowerLT_iff_eval_ref x y)
    rw [hle, toDual_add, toDual_add, LinearMap.add_apply, LinearMap.add_apply]
    exact add_le_add_left ((hle a b).mp hab) _
  smul_lt_smul_of_pos_left a hc b₁ b₂ hb := by
    change ratPowerLT _ _
    rw [ratPowerLT_iff_eval_ref, toDual_smul, toDual_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_lt_mul_of_pos_left ((ratPowerLT_iff_eval_ref b₁ b₂).mp hb) hc
  smul_lt_smul_of_pos_right b hb c₁ c₂ hc := by
    change ratPowerLT _ _
    rw [ratPowerLT_iff_eval_ref, toDual_smul, toDual_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have hb0 : 0 < b.toDual (refBasisElem q) := by
      simpa using (ratPowerLT_iff_eval_ref 0 b).mp hb
    exact mul_lt_mul_of_pos_right hc hb0
  finrank_eq_one := by
    rw [LinearEquiv.finrank_eq (toDualLinearEquiv R q), Subspace.dual_finrank_eq]
    exact IsOneDimOrderedSpace.finrank_eq_one

end RatPower

variable {R}

/-! ### Canonical unit assignment `hatUnit` and scaling laws -/

/-- Canonical unit `R̂_0 ∈ (R^q)_{>0}` assigned to `R_0 ∈ R_{>0}`, defined on `S^q_{>0} = H^q` by
`R̂_0(f) = f(R_0)`. -/
noncomputable def hatUnit (q : ℝ) (r₀ : {r : R // r ∈ posRay R}) : RatPower R q :=
  ⟨liftGrothendieckDual (fun f : HomogeneousPos R q ↦ f r₀)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩

@[simp]
theorem hatUnit_apply_embedVal (q : ℝ) (r₀ : {r : R // r ∈ posRay R})
    (f : HomogeneousPos R q) :
    (hatUnit q r₀).toDual (grothendieckEmbedVal f) = (f r₀).1 :=
  liftGrothendieckDual_apply_embedVal _ _ _ f

theorem hatUnit_apply_embed (q : ℝ) (r₀ : {r : R // r ∈ posRay R})
    (f : HomogeneousPos R q) :
    (hatUnit q r₀).toDual (embedPosRange (HomogeneousPos R q) f).1 = (f r₀).1 := by
  rw [embedPosRange_coe, hatUnit_apply_embedVal]

/-- For every `R_0 ∈ R_{>0}`, `hatUnit q R_0` lies in the positive ray of `RatPower R q`. -/
theorem hatUnit_mem_posRay (q : ℝ) (r₀ : {r : R // r ∈ posRay R}) :
    hatUnit q r₀ ∈ posRay (RatPower R q) := by
  rw [RatPower.mem_posRay_iff]
  exact liftGrothendieckDual_mem_dualPos _ _ _

/-- Two elements of `RatPower R q` coincide iff they agree on the image of `HomogeneousPos R q`. -/
theorem hatUnit_eq_iff (q : ℝ) (r₀ : {r : R // r ∈ posRay R}) (x : RatPower R q) :
    x = hatUnit q r₀ ↔
      ∀ f : HomogeneousPos R q,
        x.toDual (embedPosRange (HomogeneousPos R q) f).1 = (f r₀).1 := by
  refine ⟨?_, fun h ↦ RatPower.ext (grothendieckDual_ext fun f ↦ by
    rw [h f, hatUnit_apply_embed])⟩
  rintro rfl f
  exact hatUnit_apply_embed q r₀ f

/-- Scaling law `(κ • R_0)^ = κ^q • R̂_0` for `κ ∈ ℝ_{>0}` and `R_0 ∈ R_{>0}`. -/
theorem hatUnit_smul (q : ℝ) (κ : PosReal) (r₀ : {r : R // r ∈ posRay R}) :
    hatUnit q (κ • r₀) = (κ.1 ^ q) • hatUnit q r₀ := by
  symm
  rw [hatUnit_eq_iff]
  intro f
  rw [RatPower.toDual_smul, LinearMap.smul_apply, smul_eq_mul, hatUnit_apply_embed,
    f.map_smul_pos, Positive.val_mul]

/-- Inverse scaling law `R̂_0 = κ^(-q) • (κ • R_0)^` for `κ ∈ ℝ_{>0}` and `R_0 ∈ R_{>0}`. -/
theorem hatUnit_inv_smul (q : ℝ) (κ : PosReal) (r₀ : {r : R // r ∈ posRay R}) :
    hatUnit q r₀ = (κ.1 ^ (-q)) • hatUnit q (κ • r₀) := by
  rw [hatUnit_smul, smul_smul, ← Real.rpow_add κ.2, neg_add_cancel, Real.rpow_zero, one_smul]

/-! ### Canonical cancellation isomorphism `R^m ≃ₗ[ℝ] (R^(m/n))^n` and dual -/

section CanonicalIsomorphism

variable (R)

/-- Canonical linear isomorphism `R^m ≃ₗ[ℝ] (R^(m/n))^n` for integers `m : ℕ` and `n > 0`. -/
noncomputable def ratPowerCancelIso (m n : ℕ) (_hn : 0 < n) :
    intTensorPow R m ≃ₗ[ℝ] intTensorPow (RatPower R ((m : ℝ) / (n : ℝ))) n :=
  let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
  let hu₀ : u₀.1 ≠ 0 := (isOneDimPosRay_posRay R).ne_zero_of_mem u₀.2
  let hq₀ : hatUnit ((m : ℝ) / (n : ℝ)) u₀ ≠ 0 :=
    (isOneDimPosRay_posRay _).ne_zero_of_mem (hatUnit_mem_posRay _ u₀)
  (basisIntTensorPow IsOneDimOrderedSpace.finrank_eq_one hu₀ m).equiv
    (basisIntTensorPow IsOneDimOrderedSpace.finrank_eq_one hq₀ n) (Equiv.refl Unit)

/-- Unit-independence of `ratPowerCancelIso`: for EVERY positive unit `r₀ ∈ R_{>0}`,
`ratPowerCancelIso` sends `r₀^m` to `r̂₀^n`. -/
theorem ratPowerCancelIso_zpowQuantity (m n : ℕ) (hn : 0 < n)
    (r₀ : {r : R // r ∈ posRay R}) (hr₀ : r₀.1 ≠ 0)
    (hqr₀ : hatUnit ((m : ℝ) / (n : ℝ)) r₀ ≠ 0) :
    ratPowerCancelIso R m n hn
        (zpowQuantity IsOneDimOrderedSpace.finrank_eq_one r₀.1 hr₀ m) =
      zpowQuantity IsOneDimOrderedSpace.finrank_eq_one
        (hatUnit ((m : ℝ) / (n : ℝ)) r₀) hqr₀ n := by
  let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
  let hu₀ : u₀.1 ≠ 0 := (isOneDimPosRay_posRay R).ne_zero_of_mem u₀.2
  let hq₀ : hatUnit ((m : ℝ) / (n : ℝ)) u₀ ≠ 0 :=
    (isOneDimPosRay_posRay _).ne_zero_of_mem (hatUnit_mem_posRay _ u₀)
  have hbase :
      ratPowerCancelIso R m n hn
          (zpowQuantity IsOneDimOrderedSpace.finrank_eq_one u₀.1 hu₀ m) =
        zpowQuantity IsOneDimOrderedSpace.finrank_eq_one
          (hatUnit ((m : ℝ) / (n : ℝ)) u₀) hq₀ n := by
    unfold ratPowerCancelIso
    dsimp only
    rw [← basisIntTensorPow_apply IsOneDimOrderedSpace.finrank_eq_one hu₀ m,
      Basis.equiv_apply, Equiv.refl_apply,
      basisIntTensorPow_apply IsOneDimOrderedSpace.finrank_eq_one hq₀ n]
  obtain ⟨c, hc, hrc⟩ := ((isOneDimPosRay_posRay R).mem_iff_exists_pos_smul u₀.2 r₀.1).mp r₀.2
  let κ : PosReal := ⟨c, hc⟩
  have hr₀_eq : r₀ = κ • u₀ := Subtype.ext (by rw [coe_smul_posRay]; exact hrc)
  have hhat : hatUnit ((m : ℝ) / (n : ℝ)) r₀ =
      (κ.1 ^ ((m : ℝ) / (n : ℝ))) • hatUnit ((m : ℝ) / (n : ℝ)) u₀ := by
    rw [hr₀_eq, hatUnit_smul]
  have hexp : (κ.1 ^ ((m : ℝ) / (n : ℝ))) ^ (n : ℤ) = κ.1 ^ (m : ℤ) := by
    rw [zpow_natCast, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hleft :
      zpowQuantity IsOneDimOrderedSpace.finrank_eq_one r₀.1 hr₀ m =
        (κ.1 ^ (m : ℤ)) • zpowQuantity IsOneDimOrderedSpace.finrank_eq_one u₀.1 hu₀ m := by
    have hsm := zpowQuantity_smul (IsOneDimOrderedSpace.finrank_eq_one (R := R)) hu₀ hc.ne' m
    simpa [hrc] using hsm
  have hright :
      zpowQuantity IsOneDimOrderedSpace.finrank_eq_one
          (hatUnit ((m : ℝ) / (n : ℝ)) r₀) hqr₀ n =
        (κ.1 ^ (m : ℤ)) • zpowQuantity IsOneDimOrderedSpace.finrank_eq_one
          (hatUnit ((m : ℝ) / (n : ℝ)) u₀) hq₀ n := by
    have hq_ne : κ.1 ^ ((m : ℝ) / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have hsm := zpowQuantity_smul
      (IsOneDimOrderedSpace.finrank_eq_one (R := RatPower R ((m : ℝ) / (n : ℝ)))) hq₀ hq_ne n
    have hsm' :
        zpowQuantity IsOneDimOrderedSpace.finrank_eq_one
            (hatUnit ((m : ℝ) / (n : ℝ)) r₀) hqr₀ n =
          ((κ.1 ^ ((m : ℝ) / (n : ℝ))) ^ (n : ℤ)) • zpowQuantity IsOneDimOrderedSpace.finrank_eq_one
            (hatUnit ((m : ℝ) / (n : ℝ)) u₀) hq₀ n := by
      simpa [hhat] using hsm
    rwa [hexp] at hsm'
  rw [hleft, map_smul, hbase, hright]

/-- `ratPowerCancelIso` preserves and reflects the positive rays `(R^m)_{>0}` and
`((R^(m/n))^n)_{>0}`. -/
theorem ratPowerCancelIso_mem_intPowPos_iff (m n : ℕ) (hn : 0 < n) (z : intTensorPow R m) :
    z ∈ intPowPos (posRay R) m ↔
      ratPowerCancelIso R m n hn z ∈
        intPowPos (posRay (RatPower R ((m : ℝ) / (n : ℝ)))) n := by
  let u₀ : {r : R // r ∈ posRay R} := Classical.choice (PositiveRange.nonempty (P := _))
  let hu₀ : u₀.1 ≠ 0 := (isOneDimPosRay_posRay R).ne_zero_of_mem u₀.2
  let hq₀ : hatUnit ((m : ℝ) / (n : ℝ)) u₀ ≠ 0 :=
    (isOneDimPosRay_posRay _).ne_zero_of_mem (hatUnit_mem_posRay _ u₀)
  let hPm := isOneDimPosRay_intPowPos (isOneDimPosRay_posRay R) m
  let hPn := isOneDimPosRay_intPowPos
    (isOneDimPosRay_posRay (RatPower R ((m : ℝ) / (n : ℝ)))) n
  let em := zpowQuantity IsOneDimOrderedSpace.finrank_eq_one u₀.1 hu₀ m
  let en := zpowQuantity IsOneDimOrderedSpace.finrank_eq_one
    (hatUnit ((m : ℝ) / (n : ℝ)) u₀) hq₀ n
  have hem : em ∈ intPowPos (posRay R) m :=
    zpowQuantity_mem_intPowPos (isOneDimPosRay_posRay R) u₀.2 m
  have hen : en ∈ intPowPos (posRay (RatPower R ((m : ℝ) / (n : ℝ)))) n :=
    zpowQuantity_mem_intPowPos (isOneDimPosRay_posRay _) (hatUnit_mem_posRay _ u₀) n
  have hmap : ratPowerCancelIso R m n hn em = en :=
    ratPowerCancelIso_zpowQuantity R m n hn u₀ hu₀ hq₀
  refine ⟨fun hz ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := (hPm.mem_iff_exists_pos_smul hem z).mp hz
    rw [map_smul, hmap]
    exact hPn.smul_mem hc hen
  · obtain ⟨c, hc, hwc⟩ := (hPn.mem_iff_exists_pos_smul hen _).mp hw
    have hzeq : z = c • em := (ratPowerCancelIso R m n hn).injective (by
      rw [map_smul, hmap, hwc])
    rw [hzeq]
    exact hPm.smul_mem hc hem

/-- Canonical dual cancellation isomorphism `(R^m)* ≃ₗ[ℝ] ((R^(m/n))^n)*` characterized by
`f (R_0^m) = g (R̂_0^n)` for every `R_0 ∈ R_{>0}`. -/
noncomputable def ratPowerDualCancelIso (m n : ℕ) (hn : 0 < n) :
    Module.Dual ℝ (intTensorPow R m) ≃ₗ[ℝ]
      Module.Dual ℝ (intTensorPow (RatPower R ((m : ℝ) / (n : ℝ))) n) :=
  (ratPowerCancelIso R m n hn).symm.dualMap

/-- Defining equation `g (R̂_0^n) = f (R_0^m)` of `ratPowerDualCancelIso`, holding simultaneously
for all positive units `R_0 ∈ R_{>0}`. -/
theorem ratPowerDualCancelIso_apply_zpowQuantity (m n : ℕ) (hn : 0 < n)
    (φ : Module.Dual ℝ (intTensorPow R m)) (r₀ : {r : R // r ∈ posRay R})
    (hr₀ : r₀.1 ≠ 0) (hqr₀ : hatUnit ((m : ℝ) / (n : ℝ)) r₀ ≠ 0) :
    ratPowerDualCancelIso R m n hn φ
        (zpowQuantity IsOneDimOrderedSpace.finrank_eq_one
          (hatUnit ((m : ℝ) / (n : ℝ)) r₀) hqr₀ n) =
      φ (zpowQuantity IsOneDimOrderedSpace.finrank_eq_one r₀.1 hr₀ m) := by
  unfold ratPowerDualCancelIso
  rw [LinearEquiv.dualMap_apply]
  exact congrArg φ ((ratPowerCancelIso R m n hn).symm_apply_eq.mpr
    (ratPowerCancelIso_zpowQuantity R m n hn r₀ hr₀ hqr₀).symm)

/-- `ratPowerDualCancelIso` preserves and reflects the dual positive rays on `(R^m)*` and
`((R^(m/n))^n)*`. -/
theorem ratPowerDualCancelIso_mem_dualPos_iff (m n : ℕ) (hn : 0 < n)
    (φ : Module.Dual ℝ (intTensorPow R m)) :
    φ ∈ dualPos (intPowPos (posRay R) m) ↔
      ratPowerDualCancelIso R m n hn φ ∈
        dualPos (intPowPos (posRay (RatPower R ((m : ℝ) / (n : ℝ)))) n) := by
  simp only [mem_dualPos_iff]
  refine ⟨fun hφ w hw ↦ ?_, fun hψ z hz ↦ ?_⟩
  · have hpre : (ratPowerCancelIso R m n hn).symm w ∈ intPowPos (posRay R) m := by
      rw [ratPowerCancelIso_mem_intPowPos_iff R m n hn, LinearEquiv.apply_symm_apply]
      exact hw
    exact hφ _ hpre
  · have hfwd := (ratPowerCancelIso_mem_intPowPos_iff R m n hn z).mp hz
    have hev := hψ _ hfwd
    unfold ratPowerDualCancelIso at hev
    simpa [LinearEquiv.dualMap_apply] using hev

/-- Linear order on a one-dimensional real vector space induced by a positive ray `Q`, with strict
order `x < y ↔ y - x ∈ Q`. -/
@[instance_reducible]
noncomputable def coneLinearOrder {E : Type u} [AddCommGroup E] [Module ℝ E] {Q : Set E}
    (hQ : IsOneDimPosRay Q) : LinearOrder E :=
  let e : E := Classical.choose hQ.nonempty
  have he : e ∈ Q := Classical.choose_spec hQ.nonempty
  have hinj : Function.Injective (rayRatio hQ he) := fun x y hxy ↦ by
    rw [← rayRatio_smul_right hQ he x, hxy, rayRatio_smul_right]
  have hlt : ∀ x y : E, y - x ∈ Q ↔ rayRatio hQ he x < rayRatio hQ he y := fun x y ↦ by
    rw [← rayRatio_pos_iff hQ he]
    have h := rayRatio_add hQ he (y - x) x
    rw [sub_add_cancel] at h
    constructor <;> intro <;> linarith
  have hlaws := partialOrderLawsOfInjMap hinj hlt
  { le x y := x = y ∨ y - x ∈ Q
    lt x y := y - x ∈ Q
    le_refl _ := Or.inl rfl
    le_trans := hlaws.1
    lt_iff_le_not_ge := hlaws.2.1
    le_antisymm := hlaws.2.2.1
    le_total := hlaws.2.2.2
    toDecidableLE := Classical.decRel _ }

theorem coneLinearOrder_lt_iff {E : Type u} [AddCommGroup E] [Module ℝ E] {Q : Set E}
    (hQ : IsOneDimPosRay Q) (x y : E) :
    @LT.lt E (coneLinearOrder hQ).toLT x y ↔ y - x ∈ Q :=
  Iff.rfl

theorem coneLinearOrder_le_iff {E : Type u} [AddCommGroup E] [Module ℝ E] {Q : Set E}
    (hQ : IsOneDimPosRay Q) (x y : E) :
    @LE.le E (coneLinearOrder hQ).toLE x y ↔ x = y ∨ y - x ∈ Q :=
  Iff.rfl

/-- `ratPowerCancelIso` preserves and reflects the strict cone order induced by `intPowPos`. -/
theorem ratPowerCancelIso_lt_iff (m n : ℕ) (hn : 0 < n) (x y : intTensorPow R m) :
    y - x ∈ intPowPos (posRay R) m ↔
      ratPowerCancelIso R m n hn y - ratPowerCancelIso R m n hn x ∈
        intPowPos (posRay (RatPower R ((m : ℝ) / (n : ℝ)))) n := by
  rw [← map_sub]
  exact ratPowerCancelIso_mem_intPowPos_iff R m n hn (y - x)

/-- Canonical linear order isomorphism `R^m ≃o (R^(m/n))^n` induced by `intPowPos`. -/
noncomputable def ratPowerCancelIsoOrderIso (m n : ℕ) (hn : 0 < n) :
    @OrderIso (intTensorPow R m) (intTensorPow (RatPower R ((m : ℝ) / (n : ℝ))) n)
      (coneLinearOrder (isOneDimPosRay_intPowPos (isOneDimPosRay_posRay R) m)).toLE
      (coneLinearOrder (isOneDimPosRay_intPowPos
        (isOneDimPosRay_posRay (RatPower R ((m : ℝ) / (n : ℝ)))) n)).toLE where
  toEquiv := (ratPowerCancelIso R m n hn).toEquiv
  map_rel_iff' {x y} := by
    rw [coneLinearOrder_le_iff, coneLinearOrder_le_iff]
    exact or_congr (ratPowerCancelIso R m n hn).injective.eq_iff
      (ratPowerCancelIso_lt_iff R m n hn x y).symm

/-- `ratPowerDualCancelIso` preserves and reflects the dual cone order induced by
`dualPos (intPowPos ...)` (`canonicaliso`, lines 2063–2065). -/
theorem ratPowerDualCancelIso_lt_iff (m n : ℕ) (hn : 0 < n)
    (φ₁ φ₂ : Module.Dual ℝ (intTensorPow R m)) :
    φ₂ - φ₁ ∈ dualPos (intPowPos (posRay R) m) ↔
      ratPowerDualCancelIso R m n hn φ₂ - ratPowerDualCancelIso R m n hn φ₁ ∈
        dualPos (intPowPos (posRay (RatPower R ((m : ℝ) / (n : ℝ)))) n) := by
  rw [← map_sub]
  exact ratPowerDualCancelIso_mem_dualPos_iff R m n hn (φ₂ - φ₁)

/-- Canonical linear order isomorphism `(R^m)* ≃o ((R^(m/n))^n)*` between the one-dimensional
real ordered dual spaces (`canonicaliso`, lines 2063–2065). -/
noncomputable def ratPowerDualCancelIsoOrderIso (m n : ℕ) (hn : 0 < n) :
    @OrderIso (Module.Dual ℝ (intTensorPow R m))
      (Module.Dual ℝ (intTensorPow (RatPower R ((m : ℝ) / (n : ℝ))) n))
      (coneLinearOrder (isOneDimPosRay_dualPos
        (isOneDimPosRay_intPowPos (isOneDimPosRay_posRay R) m))).toLE
      (coneLinearOrder (isOneDimPosRay_dualPos (isOneDimPosRay_intPowPos
        (isOneDimPosRay_posRay (RatPower R ((m : ℝ) / (n : ℝ)))) n))).toLE where
  toEquiv := (ratPowerDualCancelIso R m n hn).toEquiv
  map_rel_iff' {φ₁ φ₂} := by
    rw [coneLinearOrder_le_iff, coneLinearOrder_le_iff]
    exact or_congr (ratPowerDualCancelIso R m n hn).injective.eq_iff
      (ratPowerDualCancelIso_lt_iff R m n hn φ₁ φ₂).symm

/-- Compatibility of `ratPowerDualCancelIso_lt_iff` with any `IsOneDimOrderedSpace` structures
on `(R^m)*` and `((R^(m/n))^n)*` whose positive rays equal `dualPos (intPowPos ...)` (such as
dual linear orders induced by positive cones). -/
theorem ratPowerDualCancelIso_lt_iff_of_ordered (m n : ℕ) (hn : 0 < n)
    [LinearOrder (Module.Dual ℝ (intTensorPow R m))]
    [IsOneDimOrderedSpace (Module.Dual ℝ (intTensorPow R m))]
    [LinearOrder (Module.Dual ℝ (intTensorPow (RatPower R ((m : ℝ) / (n : ℝ))) n))]
    [IsOneDimOrderedSpace (Module.Dual ℝ (intTensorPow (RatPower R ((m : ℝ) / (n : ℝ))) n))]
    (hpos₁ : posRay (Module.Dual ℝ (intTensorPow R m)) = dualPos (intPowPos (posRay R) m))
    (hpos₂ : posRay (Module.Dual ℝ (intTensorPow (RatPower R ((m : ℝ) / (n : ℝ))) n)) =
      dualPos (intPowPos (posRay (RatPower R ((m : ℝ) / (n : ℝ)))) n))
    (φ₁ φ₂ : Module.Dual ℝ (intTensorPow R m)) :
    φ₁ < φ₂ ↔ ratPowerDualCancelIso R m n hn φ₁ < ratPowerDualCancelIso R m n hn φ₂ := by
  rw [← sub_pos, ← mem_posRay_iff, hpos₁, ratPowerDualCancelIso_lt_iff R m n hn φ₁ φ₂,
    ← hpos₂, mem_posRay_iff, sub_pos]

/-! ### Compatibility at `q = 1 / 2` with `sqrtQuantity` -/

/-- Canonical linear equivalence `intTensorPow W 2 ≃ₗ[ℝ] W ⊗[ℝ] W` on a one-dimensional real
vector space. -/
noncomputable def intPowTwoEquiv {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) : intTensorPow W 2 ≃ₗ[ℝ] (W ⊗[ℝ] W) :=
  (cancelPow hdim 1 1).symm.trans
    (TensorProduct.congr (intPowOneEquiv W) (intPowOneEquiv W))

@[simp]
theorem intPowTwoEquiv_zpowQuantity {W : Type u} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (hw : w ≠ 0) :
    intPowTwoEquiv hdim (zpowQuantity hdim w hw 2) = w ⊗ₜ[ℝ] w := by
  unfold intPowTwoEquiv
  have h11 : (cancelPow hdim 1 1).symm (zpowQuantity hdim w hw 2) =
      zpowQuantity hdim w hw 1 ⊗ₜ[ℝ] zpowQuantity hdim w hw 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact (cancelPow_zpowQuantity hdim hw 1 1).symm
  rw [LinearEquiv.trans_apply, h11, TensorProduct.congr_tmul, intPowOneEquiv_zpowQuantity]

private noncomputable def ratHalfPowTwoEquiv (q : ℝ) (hq : q = 1 / 2) :
    intTensorPow (RatPower R q) 2 ≃ₗ[ℝ] (RatPower R (1 / 2) ⊗[ℝ] RatPower R (1 / 2)) := by
  subst hq
  exact intPowTwoEquiv (W := RatPower R (1 / 2)) IsOneDimOrderedSpace.finrank_eq_one

/-- Canonical linear equivalence `R ≃ₗ[ℝ] RatPower R (1 / 2) ⊗[ℝ] RatPower R (1 / 2)`
specializing `ratPowerCancelIso` to `m = 1, n = 2`. -/
noncomputable def ratHalfSquareEquiv :
    R ≃ₗ[ℝ] (RatPower R (1 / 2) ⊗[ℝ] RatPower R (1 / 2)) :=
  (intPowOneEquiv R).symm.trans
    ((ratPowerCancelIso R 1 2 two_pos).trans (ratHalfPowTwoEquiv R _ (by norm_num)))

/-- For every `R_0 ∈ R_{>0}`, `ratHalfSquareEquiv` maps `R_0` to `R̂_0 ⊗ₜ R̂_0` in
`(R^(1/2) ⊗[ℝ] R^(1/2))_{>0}`. -/
theorem ratHalfSquareEquiv_apply_posRay (r₀ : {r : R // r ∈ posRay R}) :
    ratHalfSquareEquiv R r₀.1 =
      hatUnit (1 / 2) r₀ ⊗ₜ[ℝ] hatUnit (1 / 2) r₀ := by
  have hr₀ : r₀.1 ≠ 0 := (isOneDimPosRay_posRay R).ne_zero_of_mem r₀.2
  have hq : hatUnit (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) r₀ ≠ 0 :=
    (isOneDimPosRay_posRay _).ne_zero_of_mem (hatUnit_mem_posRay _ r₀)
  have h1 : (intPowOneEquiv R).symm r₀.1 =
      zpowQuantity IsOneDimOrderedSpace.finrank_eq_one r₀.1 hr₀ (1 : ℕ) :=
    (intPowOneEquiv R).injective (by simp)
  have hq_id : ∀ (q : ℝ) (h : q = 1 / 2) (hne : hatUnit q r₀ ≠ 0),
      ratHalfPowTwoEquiv R q h
        (zpowQuantity IsOneDimOrderedSpace.finrank_eq_one (hatUnit q r₀) hne 2) =
      hatUnit (1 / 2) r₀ ⊗ₜ[ℝ] hatUnit (1 / 2) r₀ := by
    rintro q rfl hne
    exact intPowTwoEquiv_zpowQuantity IsOneDimOrderedSpace.finrank_eq_one _ hne
  unfold ratHalfSquareEquiv
  simp only [LinearEquiv.trans_apply]
  rw [h1, ratPowerCancelIso_zpowQuantity R 1 2 two_pos r₀ hr₀ hq]
  exact hq_id _ _ hq

/-- Applying `sqrtQuantity` to `ratHalfSquareEquiv R r₀.1` recovers the canonical half-power unit
`hatUnit (1 / 2) r₀`, confirming that `sqrtQuantity` is the `q = 1 / 2` specialization of `R^q`. -/
theorem sqrtQuantity_ratHalfSquareEquiv (r₀ : {r : R // r ∈ posRay R}) :
    sqrtQuantity (isOneDimPosRay_posRay (RatPower R (1 / 2))) (ratHalfSquareEquiv R r₀.1)
        (by
          rw [ratHalfSquareEquiv_apply_posRay]
          exact tmul_mem_tensorPos (hatUnit_mem_posRay (1 / 2) r₀)
            (hatUnit_mem_posRay (1 / 2) r₀)) =
      hatUnit (1 / 2) r₀ :=
  sqrtQuantity_eq_of_tmul_self (isOneDimPosRay_posRay _) _ (hatUnit_mem_posRay (1 / 2) r₀)
    (ratHalfSquareEquiv_apply_posRay R r₀).symm

/-- Scaling compatibility at `q = 1 / 2`: `(κ • R_0)^ = √κ • R̂_0`. -/
theorem hatUnit_half_smul_eq_sqrt (u₀ : {r : R // r ∈ posRay R}) {c : ℝ} (hc : 0 < c) :
    hatUnit (1 / 2) ((⟨c, hc⟩ : PosReal) • u₀) = Real.sqrt c • hatUnit (1 / 2) u₀ := by
  rw [hatUnit_smul, Real.sqrt_eq_rpow]

end CanonicalIsomorphism

end HomogeneousFunctions

/-- Non-vacuous witness instantiating `R = ℝ`, `m = 2`, `n = 3`, `q = 2 / 3`, and `q = 1 / 2`,
verifying `HomogeneousPos`, `RatPower`, `hatUnit`, `ratPowerCancelIso`, `ratPowerCancelIso_lt_iff`,
and `sqrtQuantity_ratHalfSquareEquiv`. -/
theorem ratPower_two_thirds_witness :
    let u₀ : {r : ℝ // r ∈ posRay ℝ} := ⟨8, by norm_num⟩
    let κ : PosReal := ⟨8, by norm_num⟩
    let f : HomogeneousPos ℝ (2 / 3) := HomogeneousPos.ofUnit (2 / 3) u₀ ⟨4, by norm_num⟩
    let q23 : ℝ := ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)
    let hq23 : hatUnit q23 u₀ ≠ 0 :=
      (isOneDimPosRay_posRay _).ne_zero_of_mem (hatUnit_mem_posRay q23 u₀)
    let v₀ : {r : ℝ // r ∈ posRay ℝ} := ⟨9, by norm_num⟩
    (f u₀).1 = 4 ∧
    (f (κ • u₀)).1 = (8 : ℝ) ^ ((2 : ℝ) / 3) * 4 ∧
    hatUnit (2 / 3) u₀ ∈ posRay (RatPower ℝ (2 / 3)) ∧
    (hatUnit (2 / 3) u₀).toDual (embedPosRange (HomogeneousPos ℝ (2 / 3)) f).1 = 4 ∧
    hatUnit (2 / 3) (κ • u₀) = ((8 : ℝ) ^ ((2 : ℝ) / 3)) • hatUnit (2 / 3) u₀ ∧
    ratPowerCancelIso ℝ 2 3 (by decide)
        (zpowQuantity IsOneDimOrderedSpace.finrank_eq_one u₀.1 (by norm_num) 2) =
      zpowQuantity IsOneDimOrderedSpace.finrank_eq_one (hatUnit q23 u₀) hq23 3 ∧
    sqrtQuantity (isOneDimPosRay_posRay (RatPower ℝ (1 / 2))) (ratHalfSquareEquiv ℝ v₀.1)
        (by
          rw [ratHalfSquareEquiv_apply_posRay]
          exact tmul_mem_tensorPos (hatUnit_mem_posRay (1 / 2) v₀)
            (hatUnit_mem_posRay (1 / 2) v₀)) =
      hatUnit (1 / 2) v₀ ∧
    hatUnit (1 / 2) ((⟨4, by norm_num⟩ : PosReal) • v₀) =
      (2 : ℝ) • hatUnit (1 / 2) v₀ := by
  intro u₀ κ f q23 hq23 v₀
  have hf0 : (f u₀).1 = 4 := congrArg Subtype.val (HomogeneousPos.ofUnit_apply_self _ _ _)
  have hfκ : (f (κ • u₀)).1 = (8 : ℝ) ^ ((2 : ℝ) / 3) * 4 := by
    rw [f.map_smul_pos, Positive.val_mul, hf0]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hf0, hfκ, hatUnit_mem_posRay (2 / 3) u₀, ?_, hatUnit_smul (2 / 3) κ u₀,
    ratPowerCancelIso_zpowQuantity ℝ 2 3 (by decide) u₀ (by norm_num) hq23,
    sqrtQuantity_ratHalfSquareEquiv ℝ v₀, ?_⟩
  · rw [hatUnit_apply_embed, hf0]
  · rw [hatUnit_half_smul_eq_sqrt ℝ v₀ (by norm_num : (0 : ℝ) < 4), hsqrt4]

end Papers.arxiv_2404_19305
