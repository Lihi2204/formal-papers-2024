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

public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fundamental Scalar Quantities, Dual Orientations, and Square Roots

This module develops the foundational linear-algebraic calculus of fundamental scalar physical
quantities over real one-dimensional ordered vector spaces under standard Lean axioms: positive
rays, coordinate ratios, dual spaces and dual orientations, unique dual inverses, the canonical
elementary cancellation isomorphism, binary tensor positive cones, and canonical square roots of
positive tensor-square quantities.

## Main declarations

* `Papers.arxiv_2404_19305.IsOneDimOrderedSpace`: mixin characterizing a one-dimensional real
  ordered vector space.
* `Papers.arxiv_2404_19305.IsOneDimPosRay`: predicate characterizing an open positive ray on a
  one-dimensional real vector space.
* `Papers.arxiv_2404_19305.rayRatio`: unique positive ratio `c` with `w₁ = c • w₂` along a
  one-dimensional positive ray.
* `Papers.arxiv_2404_19305.dualPos`: dual positive ray on `Module.Dual ℝ W`.
* `Papers.arxiv_2404_19305.dualInv`: unique dual inverse functional of a nonzero vector in a
  one-dimensional real vector space.
* `Papers.arxiv_2404_19305.cancelSingle` and `Papers.arxiv_2404_19305.cancelSingleEquiv`:
  canonical cancellation map and linear equivalence `W ⊗[ℝ] Module.Dual ℝ W ≃ₗ[ℝ] ℝ`.
* `Papers.arxiv_2404_19305.tensorPos`: positive cone on a binary tensor product `W₁ ⊗[ℝ] W₂`.
* `Papers.arxiv_2404_19305.sqrtQuantity`: canonical square root mapping `(W ⊗[ℝ] W)_{>0}` onto
  `W_{>0}`.

## Source correspondence

* `SSPDRevision.tex`, Section `sec:SQ` (lines 461–526 and 611–625): equations `defdualorient`,
  `defiso`, `definvfund`, `defsqr`, and `defsqrt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

open Module TensorProduct FiniteDimensional

private noncomputable def chooseNonzero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) : {w : W // w ≠ 0} :=
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hdim
  ⟨Classical.choose (exists_ne (0 : W)), Classical.choose_spec (exists_ne (0 : W))⟩

/-! ### One-dimensional real ordered vector spaces and positive rays -/

/-- A real vector space equipped with a compatible strict linear order of dimension one. -/
class IsOneDimOrderedSpace (R : Type*) [AddCommGroup R] [Module ℝ R] [LinearOrder R] : Prop
    extends IsOrderedAddMonoid R, IsStrictOrderedModule ℝ R where
  /-- The real vector space has dimension equal to `1`. -/
  finrank_eq_one : Module.finrank ℝ R = 1

/-- Any one-dimensional real ordered vector space is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalOfOneDimOrderedSpace (R : Type*) [AddCommGroup R] [Module ℝ R]
    [LinearOrder R] [IsOneDimOrderedSpace R] : FiniteDimensional ℝ R :=
  FiniteDimensional.of_finrank_eq_succ IsOneDimOrderedSpace.finrank_eq_one

/-- The field `ℝ` is a one-dimensional real ordered vector space. -/
instance instIsOneDimOrderedSpaceReal : IsOneDimOrderedSpace ℝ where
  finrank_eq_one := Module.finrank_self ℝ

/-- The subset of strictly positive elements of an ordered type with zero. -/
def posRay (R : Type*) [Zero R] [LT R] : Set R :=
  {r : R | 0 < r}

theorem posRay_def (R : Type*) [Zero R] [LT R] :
    posRay R = {r : R | 0 < r} := by
  unfold posRay
  rfl

@[simp]
theorem mem_posRay_iff {R : Type*} [Zero R] [LT R] {r : R} :
    r ∈ posRay R ↔ 0 < r := by
  unfold posRay
  rfl

/-- Every one-dimensional real ordered vector space contains a strictly positive element. -/
theorem exists_pos_of_oneDim (R : Type*) [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] : ∃ u : R, 0 < u := by
  obtain ⟨v, hv⟩ := chooseNonzero (W := R) IsOneDimOrderedSpace.finrank_eq_one
  rcases lt_trichotomy 0 v with hpos | rfl | hneg
  · exact ⟨v, hpos⟩
  · exact (hv rfl).elim
  · exact ⟨-v, neg_pos.mpr hneg⟩

/-- Unique real coordinate of `w` relative to a nonzero generator `e` in a one-dimensional real
vector space. -/
noncomputable def coordOfNonzero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {e : W} (he : e ≠ 0) : W →ₗ[ℝ] ℝ :=
  have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_eq_succ hdim
  (FiniteDimensional.basisSingleton Unit hdim e he).coord ()

@[simp]
theorem coordOfNonzero_self {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {e : W} (he : e ≠ 0) :
    coordOfNonzero hdim he e = 1 := by
  have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_eq_succ hdim
  simp [coordOfNonzero, he]

@[simp]
theorem coordOfNonzero_smul_gen {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {e : W} (he : e ≠ 0) (w : W) :
    coordOfNonzero hdim he w • e = w := by
  have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_eq_succ hdim
  have hb := (FiniteDimensional.basisSingleton Unit hdim e he).sum_repr w
  simpa [coordOfNonzero] using hb

theorem coordOfNonzero_eq_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {e : W} (he : e ≠ 0) {w : W} {c : ℝ} :
    coordOfNonzero hdim he w = c ↔ w = c • e := by
  constructor
  · rintro rfl
    exact (coordOfNonzero_smul_gen hdim he w).symm
  · rintro rfl
    simp

@[simp]
theorem coordOfNonzero_eq_zero_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {e : W} (he : e ≠ 0) {w : W} :
    coordOfNonzero hdim he w = 0 ↔ w = 0 := by
  rw [coordOfNonzero_eq_iff hdim he, zero_smul]

/-- Linear equivalence `ℝ ≃ₗ[ℝ] W` determined by a nonzero vector `e` in a one-dimensional real
vector space. -/
noncomputable def lineLinearEquiv {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {e : W} (he : e ≠ 0) : ℝ ≃ₗ[ℝ] W :=
  LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton ℝ W e) (coordOfNonzero hdim he)
    (LinearMap.ext fun w ↦ by simp)
    (LinearMap.ext fun c ↦ by simp)

@[simp]
theorem lineLinearEquiv_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {e : W} (he : e ≠ 0) (c : ℝ) :
    lineLinearEquiv hdim he c = c • e := by
  unfold lineLinearEquiv
  rfl

@[simp]
theorem lineLinearEquiv_symm_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {e : W} (he : e ≠ 0) (w : W) :
    (lineLinearEquiv hdim he).symm w = coordOfNonzero hdim he w := by
  unfold lineLinearEquiv
  rfl

/-- Order isomorphism `ℝ ≃o R` determined by a positive unit `u` in a one-dimensional real ordered
vector space. -/
noncomputable def unitOrderIso {R : Type*} [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] {u : R} (hu : 0 < u) : ℝ ≃o R where
  toEquiv := (lineLinearEquiv IsOneDimOrderedSpace.finrank_eq_one hu.ne').toEquiv
  map_rel_iff' {a b} := by
    change lineLinearEquiv IsOneDimOrderedSpace.finrank_eq_one hu.ne' a ≤
      lineLinearEquiv IsOneDimOrderedSpace.finrank_eq_one hu.ne' b ↔ a ≤ b
    simp [smul_le_smul_iff_of_pos_right hu]

@[simp]
theorem unitOrderIso_apply {R : Type*} [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] {u : R} (hu : 0 < u) (c : ℝ) :
    unitOrderIso hu c = c • u := by
  unfold unitOrderIso
  exact lineLinearEquiv_apply IsOneDimOrderedSpace.finrank_eq_one hu.ne' c

@[simp]
theorem unitOrderIso_symm_apply {R : Type*} [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] {u : R} (hu : 0 < u) (w : R) :
    (unitOrderIso hu).symm w = coordOfNonzero IsOneDimOrderedSpace.finrank_eq_one hu.ne' w := by
  unfold unitOrderIso
  exact lineLinearEquiv_symm_apply IsOneDimOrderedSpace.finrank_eq_one hu.ne' w

/-- An open positive ray generating a one-dimensional real vector space, modeling the positive
values of a fundamental or derived scalar physical quantity. -/
structure IsOneDimPosRay {W : Type*} [AddCommGroup W] [Module ℝ W] (P : Set W) : Prop where
  /-- The real dimension of the ambient vector space equals `1`. -/
  finrank_eq_one : Module.finrank ℝ W = 1
  /-- Existence of a nonzero generator whose positive real multiples form `P`. -/
  exists_generator : ∃ e ∈ P, e ≠ 0 ∧ ∀ w : W, w ∈ P ↔ ∃ c : ℝ, 0 < c ∧ w = c • e

namespace IsOneDimPosRay

section Basic

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}

/-- Finite-dimensionality of a space carrying `IsOneDimPosRay`. -/
theorem finiteDimensional (hP : IsOneDimPosRay P) : FiniteDimensional ℝ W :=
  FiniteDimensional.of_finrank_eq_succ hP.finrank_eq_one

/-- Every one-dimensional positive ray is nonempty. -/
theorem nonempty (hP : IsOneDimPosRay P) : P.Nonempty := by
  obtain ⟨e, heP, _, _⟩ := hP.exists_generator
  exact ⟨e, heP⟩

/-- Zero does not belong to a positive ray. -/
theorem zero_not_mem (hP : IsOneDimPosRay P) : (0 : W) ∉ P := by
  obtain ⟨e, _, he0, hgen⟩ := hP.exists_generator
  rw [hgen]
  rintro ⟨c, hc, hce⟩
  exact smul_ne_zero hc.ne' he0 hce.symm

/-- Every element of a positive ray is nonzero. -/
theorem ne_zero_of_mem (hP : IsOneDimPosRay P) {w : W} (hw : w ∈ P) : w ≠ 0 := by
  rintro rfl
  exact hP.zero_not_mem hw

/-- Positive rays are closed under addition. -/
theorem add_mem (hP : IsOneDimPosRay P) {w₁ w₂ : W} (hw₁ : w₁ ∈ P) (hw₂ : w₂ ∈ P) :
    w₁ + w₂ ∈ P := by
  obtain ⟨e, _, _, hgen⟩ := hP.exists_generator
  obtain ⟨c₁, hc₁, rfl⟩ := (hgen w₁).mp hw₁
  obtain ⟨c₂, hc₂, rfl⟩ := (hgen w₂).mp hw₂
  exact (hgen _).mpr ⟨c₁ + c₂, add_pos hc₁ hc₂, (add_smul c₁ c₂ e).symm⟩

/-- Positive rays are closed under multiplication by positive real scalars. -/
theorem smul_mem (hP : IsOneDimPosRay P) {c : ℝ} (hc : 0 < c) {w : W} (hw : w ∈ P) :
    c • w ∈ P := by
  obtain ⟨e, _, _, hgen⟩ := hP.exists_generator
  obtain ⟨d, hd, rfl⟩ := (hgen w).mp hw
  exact (hgen _).mpr ⟨c * d, mul_pos hc hd, smul_smul c d e⟩

theorem smul_mem_iff_pos (hP : IsOneDimPosRay P) {c : ℝ} {w : W} (hw : w ∈ P) :
    c • w ∈ P ↔ 0 < c := by
  obtain ⟨e, _, he0, hgen⟩ := hP.exists_generator
  obtain ⟨d, hd, rfl⟩ := (hgen w).mp hw
  rw [hgen]
  constructor
  · rintro ⟨a, ha, hcw⟩
    rw [smul_smul] at hcw
    have hcd : c * d = a := smul_left_injective ℝ he0 hcw
    exact pos_of_mul_pos_left (hcd.symm ▸ ha) hd.le
  · exact fun hc ↦ ⟨c * d, mul_pos hc hd, smul_smul c d e⟩

/-- Every nonzero vector lies either in `P` or in `-P`. -/
theorem mem_or_neg_mem_of_ne_zero (hP : IsOneDimPosRay P) {w : W} (hw : w ≠ 0) :
    w ∈ P ∨ -w ∈ P := by
  obtain ⟨e, _, he0, hgen⟩ := hP.exists_generator
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hP.finrank_eq_one he0 w
  have hc0 : c ≠ 0 := fun hc ↦ hw (by simp [hc])
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · right
    exact (hgen _).mpr ⟨-c, neg_pos.mpr hneg, by simp⟩
  · left
    exact (hgen _).mpr ⟨c, hpos, rfl⟩

/-- Any element of `P` generates `P` by positive real scalar multiples. -/
theorem mem_iff_exists_pos_smul (hP : IsOneDimPosRay P) {u : W} (hu : u ∈ P) (w : W) :
    w ∈ P ↔ ∃ c : ℝ, 0 < c ∧ w = c • u := by
  obtain ⟨e, _, _, hgen⟩ := hP.exists_generator
  obtain ⟨d, hd, rfl⟩ := (hgen u).mp hu
  rw [hgen]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c / d, div_pos hc hd, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hd.ne']
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c * d, mul_pos hc hd, smul_smul c d e⟩

end Basic

end IsOneDimPosRay

/-- The positive elements of any `IsOneDimOrderedSpace` form a one-dimensional positive ray. -/
theorem isOneDimPosRay_posRay (R : Type*) [AddCommGroup R] [Module ℝ R] [LinearOrder R]
    [IsOneDimOrderedSpace R] : IsOneDimPosRay (posRay R) := by
  obtain ⟨u, hu⟩ := exists_pos_of_oneDim R
  refine ⟨IsOneDimOrderedSpace.finrank_eq_one, u, hu, hu.ne', fun w ↦ ?_⟩
  constructor
  · intro hw
    refine ⟨(unitOrderIso hu).symm w, ?_, ?_⟩
    · have h0 : (unitOrderIso hu).symm 0 < (unitOrderIso hu).symm w :=
        (unitOrderIso hu).symm.lt_iff_lt.mpr hw
      have hz0 : (unitOrderIso hu).symm 0 = 0 := by
        apply (unitOrderIso hu).injective
        simp
      rwa [hz0] at h0
    · exact ((unitOrderIso hu).apply_symm_apply w).symm
  · rintro ⟨c, hc, rfl⟩
    exact smul_pos hc hu

/-- Unique positive scalar `c` satisfying `w₁ = c • w₂` for `w₁, w₂` in a one-dimensional positive
ray `P`. -/
noncomputable def rayRatio {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w₂ : W} (hw₂ : w₂ ∈ P) (w₁ : W) : ℝ :=
  coordOfNonzero hP.finrank_eq_one (hP.ne_zero_of_mem hw₂) w₁

@[simp]
theorem rayRatio_smul_right {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w₂ : W} (hw₂ : w₂ ∈ P) (w₁ : W) :
    rayRatio hP hw₂ w₁ • w₂ = w₁ :=
  coordOfNonzero_smul_gen hP.finrank_eq_one (hP.ne_zero_of_mem hw₂) w₁

@[simp]
theorem rayRatio_self {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w : W} (hw : w ∈ P) :
    rayRatio hP hw w = 1 :=
  coordOfNonzero_self hP.finrank_eq_one (hP.ne_zero_of_mem hw)

@[simp]
theorem rayRatio_smul_left {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w₂ : W} (hw₂ : w₂ ∈ P) (c : ℝ) (w₁ : W) :
    rayRatio hP hw₂ (c • w₁) = c * rayRatio hP hw₂ w₁ :=
  map_smul (coordOfNonzero hP.finrank_eq_one (hP.ne_zero_of_mem hw₂)) c w₁

theorem rayRatio_add {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w₂ : W} (hw₂ : w₂ ∈ P) (x y : W) :
    rayRatio hP hw₂ (x + y) = rayRatio hP hw₂ x + rayRatio hP hw₂ y :=
  map_add (coordOfNonzero hP.finrank_eq_one (hP.ne_zero_of_mem hw₂)) x y

theorem rayRatio_eq_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w₂ : W} (hw₂ : w₂ ∈ P) {w₁ : W} {c : ℝ} :
    rayRatio hP hw₂ w₁ = c ↔ w₁ = c • w₂ :=
  coordOfNonzero_eq_iff hP.finrank_eq_one (hP.ne_zero_of_mem hw₂)

theorem rayRatio_pos {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w₁ w₂ : W} (hw₁ : w₁ ∈ P) (hw₂ : w₂ ∈ P) :
    0 < rayRatio hP hw₂ w₁ := by
  obtain ⟨c, hc, rfl⟩ := (hP.mem_iff_exists_pos_smul hw₂ w₁).mp hw₁
  simpa using hc

theorem rayRatio_pos_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w₁ w₂ : W} (hw₂ : w₂ ∈ P) :
    0 < rayRatio hP hw₂ w₁ ↔ w₁ ∈ P := by
  constructor
  · intro hc
    rw [← rayRatio_smul_right hP hw₂ w₁]
    exact hP.smul_mem hc hw₂
  · exact fun hw₁ ↦ rayRatio_pos hP hw₁ hw₂

theorem rayRatio_smul_base {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w₂ : W} (hw₂ : w₂ ∈ P) {c : ℝ} (hc : 0 < c) (w₁ : W) :
    rayRatio hP (hP.smul_mem hc hw₂) w₁ = rayRatio hP hw₂ w₁ / c := by
  rw [rayRatio, coordOfNonzero_eq_iff hP.finrank_eq_one (hP.ne_zero_of_mem (hP.smul_mem hc hw₂))]
  rw [smul_smul, div_mul_cancel₀ _ hc.ne', rayRatio_smul_right]

/-! ### Linear order induced by a one-dimensional positive ray -/

private noncomputable def posRayCoord {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) : W →ₗ[ℝ] ℝ :=
  coordOfNonzero hP.finrank_eq_one (hP.ne_zero_of_mem (Classical.choose_spec hP.nonempty))

private theorem posRayCoord_injective {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) : Function.Injective (posRayCoord hP) :=
  (lineLinearEquiv hP.finrank_eq_one
    (hP.ne_zero_of_mem (Classical.choose_spec hP.nonempty))).symm.injective

private theorem posRayCoord_pos_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w : W} : 0 < posRayCoord hP w ↔ w ∈ P :=
  rayRatio_pos_iff hP (Classical.choose_spec hP.nonempty)

private theorem posRayCoord_eq_zero_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w : W} : posRayCoord hP w = 0 ↔ w = 0 :=
  coordOfNonzero_eq_zero_iff hP.finrank_eq_one
    (hP.ne_zero_of_mem (Classical.choose_spec hP.nonempty))

/-- Linear order on a one-dimensional real vector space `W` induced by a positive ray `P`,
satisfying `0 < w ↔ w ∈ P`. -/
@[instance_reducible]
noncomputable def posRayLinearOrder {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) : LinearOrder W :=
  LinearOrder.lift' (posRayCoord hP) (posRayCoord_injective hP)

private theorem posRayLinearOrder_le_iff_coord {W : Type*} [AddCommGroup W] [Module ℝ W]
    {P : Set W} (hP : IsOneDimPosRay P) {x y : W} :
    (let _ : LinearOrder W := posRayLinearOrder hP; x ≤ y) ↔
      posRayCoord hP x ≤ posRayCoord hP y :=
  Iff.rfl

private theorem posRayLinearOrder_lt_iff_coord {W : Type*} [AddCommGroup W] [Module ℝ W]
    {P : Set W} (hP : IsOneDimPosRay P) {x y : W} :
    (let _ : LinearOrder W := posRayLinearOrder hP; x < y) ↔
      posRayCoord hP x < posRayCoord hP y :=
  Iff.rfl

/-- Strict positivity under `posRayLinearOrder hP` characterizes membership in `P`. -/
theorem posRayLinearOrder_pos_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w : W} :
    (let _ : LinearOrder W := posRayLinearOrder hP; 0 < w) ↔ w ∈ P := by
  rw [posRayLinearOrder_lt_iff_coord hP, map_zero, posRayCoord_pos_iff]

/-- Strict inequality `x < y` under `posRayLinearOrder hP` means `y - x ∈ P`. -/
theorem posRayLinearOrder_lt_iff_sub_mem {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {x y : W} :
    (let _ : LinearOrder W := posRayLinearOrder hP; x < y) ↔ y - x ∈ P := by
  rw [posRayLinearOrder_lt_iff_coord hP, ← sub_pos, ← map_sub, posRayCoord_pos_iff]

/-- Inequality `x ≤ y` under `posRayLinearOrder hP` means `y - x = 0 ∨ y - x ∈ P`. -/
theorem posRayLinearOrder_le_iff_sub_mem {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {x y : W} :
    (let _ : LinearOrder W := posRayLinearOrder hP; x ≤ y) ↔ y - x = 0 ∨ y - x ∈ P := by
  rw [posRayLinearOrder_le_iff_coord hP, le_iff_eq_or_lt, eq_comm (a := posRayCoord hP x),
    ← sub_eq_zero (a := posRayCoord hP y) (b := posRayCoord hP x), ← sub_pos, ← map_sub,
    posRayCoord_eq_zero_iff, posRayCoord_pos_iff]

/-- The positive ray of `posRayLinearOrder hP` recovers `P`. -/
theorem posRay_posRayLinearOrder {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) :
    (let _ : LinearOrder W := posRayLinearOrder hP; posRay W) = P := by
  ext w
  exact posRayLinearOrder_pos_iff hP

/-- Any one-dimensional real vector space with positive ray `P` is an `IsOneDimOrderedSpace`
under `posRayLinearOrder hP`. -/
theorem isOneDimOrderedSpace_posRay {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) :
    let _ : LinearOrder W := posRayLinearOrder hP
    IsOneDimOrderedSpace W := by
  let _ : LinearOrder W := posRayLinearOrder hP
  refine
    { add_le_add_left := fun a b hab c ↦ ?_
      smul_lt_smul_of_pos_left := fun c hc a b hab ↦ ?_
      smul_lt_smul_of_pos_right := fun b hb c₁ c₂ hc ↦ ?_
      finrank_eq_one := hP.finrank_eq_one }
  · rw [posRayLinearOrder_le_iff_coord hP] at hab ⊢
    rw [map_add, map_add]
    exact add_le_add_left hab (posRayCoord hP c)
  · rw [posRayLinearOrder_lt_iff_coord hP] at hab ⊢
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_lt_mul_of_pos_left hab hc
  · rw [posRayLinearOrder_lt_iff_coord hP] at hb ⊢
    rw [map_zero] at hb
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_lt_mul_of_pos_right hc hb

/-! ### Dual orientation, dual inverse, and elementary cancellation -/

/-- Dual positive ray on `Module.Dual ℝ W`: functionals taking strictly positive values on every
element of `P`. -/
def dualPos {W : Type*} [AddCommGroup W] [Module ℝ W] (P : Set W) : Set (Module.Dual ℝ W) :=
  {ρ | ∀ w ∈ P, 0 < ρ w}

theorem dualPos_def {W : Type*} [AddCommGroup W] [Module ℝ W] (P : Set W) :
    dualPos P = {ρ | ∀ w ∈ P, 0 < ρ w} := by
  unfold dualPos
  rfl

@[simp]
theorem mem_dualPos_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    {ρ : Module.Dual ℝ W} :
    ρ ∈ dualPos P ↔ ∀ w ∈ P, 0 < ρ w := by
  unfold dualPos
  rfl

/-- Unique dual inverse `w⁻¹ ∈ Module.Dual ℝ W` of a nonzero element `w` in a one-dimensional
real vector space, characterized by `w⁻¹(w) = 1`. -/
noncomputable def dualInv {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (hw : w ≠ 0) : Module.Dual ℝ W :=
  coordOfNonzero hdim hw

theorem dualInv_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (hw : w ≠ 0) (x : W) :
    dualInv hdim w hw x = coordOfNonzero hdim hw x := by
  unfold dualInv
  rfl

@[simp]
theorem dualInv_apply_self {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (hw : w ≠ 0) :
    dualInv hdim w hw w = 1 :=
  coordOfNonzero_self hdim hw

theorem dualInv_apply_smul_self {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (hw : w ≠ 0) (c : ℝ) :
    dualInv hdim w hw (c • w) = c := by
  simp

theorem dualInv_ne_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (hw : w ≠ 0) :
    dualInv hdim w hw ≠ 0 := by
  intro h0
  have : dualInv hdim w hw w = 0 := by simp [h0]
  simp at this

/-- Uniqueness of the dual inverse functional `ρ(w) = 1` in dimension one. -/
theorem dualInv_unique {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) {ρ : Module.Dual ℝ W}
    (hρ : ρ w = 1) : ρ = dualInv hdim w hw := by
  ext x
  have hx := (coordOfNonzero_smul_gen hdim hw x).symm
  calc
    ρ x = ρ (coordOfNonzero hdim hw x • w) := congrArg ρ hx
    _ = coordOfNonzero hdim hw x * ρ w := by rw [map_smul, smul_eq_mul]
    _ = dualInv hdim w hw x := by simp [dualInv, hρ]

theorem dualInv_smul {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) {w : W} (hw : w ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    dualInv hdim (c • w) (smul_ne_zero hc hw) = c⁻¹ • dualInv hdim w hw := by
  symm
  apply dualInv_unique hdim (smul_ne_zero hc hw)
  simp [hc]

theorem dualInv_mem_dualPos {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {w : W} (hw : w ∈ P) :
    dualInv hP.finrank_eq_one w (hP.ne_zero_of_mem hw) ∈ dualPos P := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := (hP.mem_iff_exists_pos_smul hw x).mp hx
  simpa using hc

/-- The dual positive ray of a one-dimensional positive ray is again a one-dimensional positive
ray. -/
theorem isOneDimPosRay_dualPos {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) : IsOneDimPosRay (dualPos P) := by
  have : FiniteDimensional ℝ W := hP.finiteDimensional
  have hdim_dual : Module.finrank ℝ (Module.Dual ℝ W) = 1 := by
    rw [Subspace.dual_finrank_eq, hP.finrank_eq_one]
  obtain ⟨e, heP, he0, _⟩ := hP.exists_generator
  let eDual := dualInv hP.finrank_eq_one e he0
  have heDualP : eDual ∈ dualPos P := dualInv_mem_dualPos hP heP
  have heDual0 : eDual ≠ 0 := dualInv_ne_zero hP.finrank_eq_one e he0
  refine ⟨hdim_dual, eDual, heDualP, heDual0, fun ρ ↦ ?_⟩
  constructor
  · intro hρ
    refine ⟨ρ e, hρ e heP, ?_⟩
    ext x
    have hx := (coordOfNonzero_smul_gen hP.finrank_eq_one he0 x).symm
    calc
      ρ x = ρ (coordOfNonzero hP.finrank_eq_one he0 x • e) := congrArg ρ hx
      _ = ρ e * coordOfNonzero hP.finrank_eq_one he0 x := by rw [map_smul, smul_eq_mul, mul_comm]
      _ = (ρ e • eDual) x := by simp [eDual, dualInv_apply]
  · rintro ⟨c, hc, rfl⟩
    intro x hx
    exact mul_pos hc (heDualP x hx)

/-- Dual linear order on `Module.Dual ℝ W` induced by `dualPos P` (kept as an explicit
`@[instance_reducible]` definition rather than a global instance on `Module.Dual ℝ W`). -/
@[instance_reducible]
noncomputable def dualLinearOrder {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) : LinearOrder (Module.Dual ℝ W) :=
  posRayLinearOrder (isOneDimPosRay_dualPos hP)

/-- Dual orientation axiom: `0 < ρ` in `dualLinearOrder hP` iff `ρ ∈ dualPos P`. -/
theorem dualLinearOrder_pos_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {ρ : Module.Dual ℝ W} :
    (let _ : LinearOrder (Module.Dual ℝ W) := dualLinearOrder hP; 0 < ρ) ↔ ρ ∈ dualPos P :=
  posRayLinearOrder_pos_iff (isOneDimPosRay_dualPos hP)

/-- Explicit dual orientation characterization: `0 < ρ` iff `∀ w ∈ P, 0 < ρ w`. -/
theorem dualLinearOrder_pos_iff_forall {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {ρ : Module.Dual ℝ W} :
    (let _ : LinearOrder (Module.Dual ℝ W) := dualLinearOrder hP; 0 < ρ) ↔ ∀ w ∈ P, 0 < ρ w :=
  (dualLinearOrder_pos_iff hP).trans mem_dualPos_iff

/-- Strict inequality on `Module.Dual ℝ W` under `dualLinearOrder hP` agrees with pointwise strict
inequality on `P`. -/
theorem dualLinearOrder_lt_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {ρ₁ ρ₂ : Module.Dual ℝ W} :
    (let _ : LinearOrder (Module.Dual ℝ W) := dualLinearOrder hP; ρ₁ < ρ₂) ↔
      ∀ w ∈ P, ρ₁ w < ρ₂ w := by
  rw [posRayLinearOrder_lt_iff_sub_mem (isOneDimPosRay_dualPos hP), mem_dualPos_iff]
  simp [sub_pos]

/-- Inequality on `Module.Dual ℝ W` under `dualLinearOrder hP` agrees with pointwise inequality on
`P`. -/
theorem dualLinearOrder_le_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {ρ₁ ρ₂ : Module.Dual ℝ W} :
    (let _ : LinearOrder (Module.Dual ℝ W) := dualLinearOrder hP; ρ₁ ≤ ρ₂) ↔
      ∀ w ∈ P, ρ₁ w ≤ ρ₂ w := by
  rw [posRayLinearOrder_le_iff_sub_mem (isOneDimPosRay_dualPos hP), mem_dualPos_iff]
  constructor
  · rintro (h0 | hpos) w hw
    · have : ρ₂ = ρ₁ := eq_of_sub_eq_zero h0
      simp [this]
    · exact (sub_pos.mp (hpos w hw)).le
  · intro hle
    by_cases heq : ρ₂ - ρ₁ = 0
    · exact Or.inl heq
    · right
      intro w hw
      have hne : (ρ₂ - ρ₁) w ≠ 0 := by
        intro hw0
        apply heq
        ext x
        obtain ⟨e, heP, he0, _⟩ := hP.exists_generator
        obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hP.finrank_eq_one he0 x
        have he_sub : (ρ₂ - ρ₁) e = 0 := by
          obtain ⟨d, hd, rfl⟩ := (hP.mem_iff_exists_pos_smul heP w).mp hw
          rw [map_smul, smul_eq_mul, mul_eq_zero] at hw0
          exact hw0.resolve_left hd.ne'
        simp [map_smul, he_sub]
      exact lt_of_le_of_ne (sub_nonneg.mpr (hle w hw)) hne.symm

/-- The positive ray of `dualLinearOrder hP` is `dualPos P`. -/
theorem posRay_dualLinearOrder {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) :
    (let _ : LinearOrder (Module.Dual ℝ W) := dualLinearOrder hP; posRay (Module.Dual ℝ W)) =
      dualPos P :=
  posRay_posRayLinearOrder (isOneDimPosRay_dualPos hP)

/-- The dual space `Module.Dual ℝ W` equipped with `dualLinearOrder hP` is a one-dimensional real
ordered vector space. -/
theorem isOneDimOrderedSpace_dual {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) :
    let _ : LinearOrder (Module.Dual ℝ W) := dualLinearOrder hP
    IsOneDimOrderedSpace (Module.Dual ℝ W) :=
  isOneDimOrderedSpace_posRay (isOneDimPosRay_dualPos hP)

/-- Canonical elementary cancellation map `W ⊗[ℝ] Module.Dual ℝ W →ₗ[ℝ] ℝ` sending `w ⊗ₜ ρ` to
`ρ(w)`. -/
def cancelSingle (W : Type*) [AddCommGroup W] [Module ℝ W] :
    W ⊗[ℝ] Module.Dual ℝ W →ₗ[ℝ] ℝ :=
  (contractLeft ℝ W).comp (TensorProduct.comm ℝ W (Module.Dual ℝ W)).toLinearMap

@[simp]
theorem cancelSingle_tmul {W : Type*} [AddCommGroup W] [Module ℝ W] (w : W)
    (ρ : Module.Dual ℝ W) :
    cancelSingle W (w ⊗ₜ[ℝ] ρ) = ρ w := by
  unfold cancelSingle
  rfl

/-- Scale invariance of elementary cancellation: `(c • w) ⊗ₜ (c⁻¹ • ρ)` and `w ⊗ₜ ρ` cancel to
the same real number for `c ≠ 0`. -/
theorem cancelSingle_scale_inv {W : Type*} [AddCommGroup W] [Module ℝ W] (w : W)
    (ρ : Module.Dual ℝ W) {c : ℝ} (hc : c ≠ 0) :
    cancelSingle W ((c • w) ⊗ₜ[ℝ] (c⁻¹ • ρ)) = cancelSingle W (w ⊗ₜ[ℝ] ρ) := by
  rw [cancelSingle_tmul, cancelSingle_tmul]
  simp [mul_inv_cancel_left₀ hc]

/-- Canonical cancellation linear isomorphism `W ⊗[ℝ] Module.Dual ℝ W ≃ₗ[ℝ] ℝ` when `dim W = 1`. -/
noncomputable def cancelSingleEquiv {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) : (W ⊗[ℝ] Module.Dual ℝ W) ≃ₗ[ℝ] ℝ := by
  have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_eq_succ hdim
  let ⟨e, he⟩ := chooseNonzero hdim
  refine LinearEquiv.ofLinearMap (cancelSingle W)
    (LinearMap.toSpanSingleton ℝ _ (e ⊗ₜ[ℝ] dualInv hdim e he))
    (LinearMap.ext fun c ↦ by simp)
    (LinearMap.ext fun z ↦ TensorProduct.inductionOn z
      (fun w ρ ↦ ?_) (fun x y hx hy ↦ by simp [map_add, hx, hy]))
  have hw := (coordOfNonzero_smul_gen hdim he w).symm
  have hρ : ρ = (ρ e) • dualInv hdim e he := by
    ext x
    have hx := (coordOfNonzero_smul_gen hdim he x).symm
    calc
      ρ x = ρ (coordOfNonzero hdim he x • e) := congrArg ρ hx
      _ = ρ e * coordOfNonzero hdim he x := by rw [map_smul, smul_eq_mul, mul_comm]
      _ = ((ρ e) • dualInv hdim e he) x := by simp [dualInv_apply]
  change (ρ w) • (e ⊗ₜ[ℝ] dualInv hdim e he) = w ⊗ₜ[ℝ] ρ
  conv_rhs => rw [hw, hρ]
  rw [smul_tmul_smul]
  have hρw : ρ w = coordOfNonzero hdim he w * ρ e := by
    conv_lhs => rw [hw]
    rw [map_smul, smul_eq_mul]
  rw [hρw]

@[simp]
theorem cancelSingleEquiv_tmul {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w : W) (ρ : Module.Dual ℝ W) :
    cancelSingleEquiv hdim (w ⊗ₜ[ℝ] ρ) = ρ w := by
  unfold cancelSingleEquiv
  exact cancelSingle_tmul w ρ

/-! ### Binary tensor positive cone and square root of positive quantities -/

/-- Positive cone on a binary tensor product `W₁ ⊗[ℝ] W₂` generated by pure tensors of positive
elements. -/
def tensorPos {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (P₁ : Set W₁) (P₂ : Set W₂) : Set (W₁ ⊗[ℝ] W₂) :=
  {z | ∃ w₁ ∈ P₁, ∃ w₂ ∈ P₂, z = w₁ ⊗ₜ[ℝ] w₂}

@[simp]
theorem mem_tensorPos_iff {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂]
    [Module ℝ W₂] {P₁ : Set W₁} {P₂ : Set W₂} {z : W₁ ⊗[ℝ] W₂} :
    z ∈ tensorPos P₁ P₂ ↔ ∃ w₁ ∈ P₁, ∃ w₂ ∈ P₂, z = w₁ ⊗ₜ[ℝ] w₂ := by
  unfold tensorPos
  rfl

theorem tmul_mem_tensorPos {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂]
    [Module ℝ W₂] {P₁ : Set W₁} {P₂ : Set W₂} {w₁ : W₁} {w₂ : W₂}
    (hw₁ : w₁ ∈ P₁) (hw₂ : w₂ ∈ P₂) : w₁ ⊗ₜ[ℝ] w₂ ∈ tensorPos P₁ P₂ :=
  ⟨w₁, hw₁, w₂, hw₂, rfl⟩

/-- The tensor product of two one-dimensional positive rays is a one-dimensional positive ray. -/
theorem isOneDimPosRay_tensorPos {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] {P₁ : Set W₁} {P₂ : Set W₂}
    (hP₁ : IsOneDimPosRay P₁) (hP₂ : IsOneDimPosRay P₂) :
    IsOneDimPosRay (tensorPos P₁ P₂) := by
  have := hP₁.finiteDimensional
  have := hP₂.finiteDimensional
  have hdim : Module.finrank ℝ (W₁ ⊗[ℝ] W₂) = 1 := by
    rw [Module.finrank_tensorProduct, hP₁.finrank_eq_one, hP₂.finrank_eq_one, mul_one]
  obtain ⟨e₁, he₁P, he₁0, hgen₁⟩ := hP₁.exists_generator
  obtain ⟨e₂, he₂P, he₂0, hgen₂⟩ := hP₂.exists_generator
  let hb := (FiniteDimensional.basisSingleton Unit hP₁.finrank_eq_one e₁ he₁0).tensorProduct
    (FiniteDimensional.basisSingleton Unit hP₂.finrank_eq_one e₂ he₂0)
  have he12_ne : (e₁ ⊗ₜ[ℝ] e₂ : W₁ ⊗[ℝ] W₂) ≠ 0 := by
    have : hb ((), ()) = e₁ ⊗ₜ[ℝ] e₂ := by simp [hb]
    rw [← this]
    exact hb.ne_zero ((), ())
  refine ⟨hdim, e₁ ⊗ₜ[ℝ] e₂, tmul_mem_tensorPos he₁P he₂P, he12_ne, fun z ↦ ?_⟩
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    obtain ⟨c₁, hc₁, rfl⟩ := (hgen₁ w₁).mp hw₁
    obtain ⟨c₂, hc₂, rfl⟩ := (hgen₂ w₂).mp hw₂
    exact ⟨c₁ * c₂, mul_pos hc₁ hc₂, by rw [smul_tmul_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c • e₁, hP₁.smul_mem hc he₁P, e₂, he₂P, (smul_tmul' c e₁ e₂).symm⟩

/-- Canonical square root `√z ∈ P` of an element `z ∈ tensorPos P P` in `(W ⊗[ℝ] W)_{>0}`. -/
noncomputable def sqrtQuantity {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) (z : W ⊗[ℝ] W) (_hz : z ∈ tensorPos P P) : W :=
  let u := Classical.choose hP.nonempty
  have hu : u ∈ P := Classical.choose_spec hP.nonempty
  have hPP : IsOneDimPosRay (tensorPos P P) := isOneDimPosRay_tensorPos hP hP
  Real.sqrt (rayRatio hPP (tmul_mem_tensorPos hu hu) z) • u

theorem sqrtQuantity_mem {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {z : W ⊗[ℝ] W} (hz : z ∈ tensorPos P P) :
    sqrtQuantity hP z hz ∈ P := by
  unfold sqrtQuantity
  set u := Classical.choose hP.nonempty
  have hu : u ∈ P := Classical.choose_spec hP.nonempty
  have hPP := isOneDimPosRay_tensorPos hP hP
  exact hP.smul_mem (Real.sqrt_pos.mpr (rayRatio_pos hPP hz (tmul_mem_tensorPos hu hu))) hu

/-- Squaring `sqrtQuantity` via `⊗ₜ` recovers the original element of `(W ⊗[ℝ] W)_{>0}`. -/
@[simp]
theorem sqrtQuantity_tmul_self {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {z : W ⊗[ℝ] W} (hz : z ∈ tensorPos P P) :
    sqrtQuantity hP z hz ⊗ₜ[ℝ] sqrtQuantity hP z hz = z := by
  unfold sqrtQuantity
  set u := Classical.choose hP.nonempty
  have hu : u ∈ P := Classical.choose_spec hP.nonempty
  have hPP := isOneDimPosRay_tensorPos hP hP
  have hpos := (rayRatio_pos hPP hz (tmul_mem_tensorPos hu hu)).le
  rw [smul_tmul_smul, Real.mul_self_sqrt hpos, rayRatio_smul_right]

/-- Uniqueness of the positive square root: if `w ∈ P` satisfies `w ⊗ₜ w = z`, then
`sqrtQuantity hP z hz = w`. -/
theorem sqrtQuantity_eq_of_tmul_self {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {z : W ⊗[ℝ] W} (hz : z ∈ tensorPos P P) {w : W} (hw : w ∈ P)
    (hwz : w ⊗ₜ[ℝ] w = z) : sqrtQuantity hP z hz = w := by
  have hsq : sqrtQuantity hP z hz ⊗ₜ[ℝ] sqrtQuantity hP z hz = w ⊗ₜ[ℝ] w := by
    rw [sqrtQuantity_tmul_self, hwz]
  have hsP : sqrtQuantity hP z hz ∈ P := sqrtQuantity_mem hP hz
  obtain ⟨c, hc, hcw⟩ := (hP.mem_iff_exists_pos_smul hw (sqrtQuantity hP z hz)).mp hsP
  rw [hcw, smul_tmul_smul] at hsq
  have hPP := isOneDimPosRay_tensorPos hP hP
  have hww_ne : (w ⊗ₜ[ℝ] w : W ⊗[ℝ] W) ≠ 0 := hPP.ne_zero_of_mem (tmul_mem_tensorPos hw hw)
  have hc2 : c * c = 1 := by
    apply smul_left_injective ℝ hww_ne
    simpa [one_smul] using hsq
  have hc1 : c = 1 := by nlinarith
  rw [hcw, hc1, one_smul]

/-- Evaluation of `sqrtQuantity` on `(λ • q₁) ⊗ₜ q₁` for `q₁ ∈ P` and `λ > 0`:
`√((λ • q₁) ⊗ₜ q₁) = √λ • q₁`. -/
theorem sqrtQuantity_smul_tmul_self {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {q : W} (hq : q ∈ P) {c : ℝ} (hc : 0 < c) :
    sqrtQuantity hP ((c • q) ⊗ₜ[ℝ] q) (tmul_mem_tensorPos (hP.smul_mem hc hq) hq) =
      Real.sqrt c • q := by
  apply sqrtQuantity_eq_of_tmul_self hP _ (hP.smul_mem (Real.sqrt_pos.mpr hc) hq)
  rw [smul_tmul_smul, Real.mul_self_sqrt hc.le, ← smul_tmul']

/-- Evaluation of `sqrtQuantity` on `q₁ ⊗ₜ q₂` when `q₂ = lam • q₁` (`lam > 0`):
`√(q₁ ⊗ q₂) = √lam • q₁`. -/
theorem sqrtQuantity_mul_tmul {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {q₁ q₂ : W} (hq₁ : q₁ ∈ P) (hq₂ : q₂ ∈ P) {lam : ℝ}
    (hlam : 0 < lam) (hq₂_eq : q₂ = lam • q₁) :
    sqrtQuantity hP (q₁ ⊗ₜ[ℝ] q₂) (tmul_mem_tensorPos hq₁ hq₂) = Real.sqrt lam • q₁ := by
  apply sqrtQuantity_eq_of_tmul_self hP _ (hP.smul_mem (Real.sqrt_pos.mpr hlam) hq₁)
  rw [smul_tmul_smul, Real.mul_self_sqrt hlam.le, hq₂_eq, ← tmul_smul]

/-- Evaluation of `sqrtQuantity` on `q₁ ⊗ₜ q₂` in terms of `rayRatio hP hq₁ q₂`. -/
theorem sqrtQuantity_eq_sqrt_rayRatio {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {q₁ q₂ : W} (hq₁ : q₁ ∈ P) (hq₂ : q₂ ∈ P) :
    sqrtQuantity hP (q₁ ⊗ₜ[ℝ] q₂) (tmul_mem_tensorPos hq₁ hq₂) =
      Real.sqrt (rayRatio hP hq₁ q₂) • q₁ :=
  sqrtQuantity_mul_tmul hP hq₁ hq₂ (rayRatio_pos hP hq₂ hq₁) (rayRatio_smul_right hP hq₁ q₂).symm

@[simp]
theorem sqrtQuantity_tmul_diag {W : Type*} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) {q : W} (hq : q ∈ P) :
    sqrtQuantity hP (q ⊗ₜ[ℝ] q) (tmul_mem_tensorPos hq hq) = q :=
  sqrtQuantity_eq_of_tmul_self hP _ hq rfl

/-! ### Non-vacuous witness -/

/-- Canonical positive ray `{v | 0 < v 0}` on the nontrivial non-`ℝ` one-dimensional space
`Fin 1 → ℝ`. -/
def finOnePosRay : Set (Fin 1 → ℝ) :=
  {v | 0 < v 0}

@[simp]
theorem mem_finOnePosRay_iff {v : Fin 1 → ℝ} : v ∈ finOnePosRay ↔ 0 < v 0 :=
  Iff.rfl

/-- `finOnePosRay` is a genuine one-dimensional positive ray on `Fin 1 → ℝ`. -/
theorem isOneDimPosRay_finOnePosRay : IsOneDimPosRay finOnePosRay := by
  let e : Fin 1 → ℝ := fun _ ↦ 1
  have heP : e ∈ finOnePosRay := by simp [e]
  have he0 : e ≠ 0 := fun h ↦ by simpa [e] using congrFun h 0
  refine ⟨Module.finrank_fin_fun ℝ, e, heP, he0, fun w ↦ ?_⟩
  constructor
  · intro hw
    refine ⟨w 0, hw, funext fun i ↦ ?_⟩
    fin_cases i
    simp [e]
  · rintro ⟨c, hc, rfl⟩
    simpa [e] using hc

/-- Non-vacuous witness on `Fin 1 → ℝ` exhibiting `IsOneDimPosRay`, `dualLinearOrder`,
`isOneDimOrderedSpace_dual`, `dualInv`, `cancelSingle`, and `sqrtQuantity`. -/
theorem scalarQuantities_witness :
    ∃ (P : Set (Fin 1 → ℝ)) (hP : IsOneDimPosRay P) (u : Fin 1 → ℝ) (hu : u ∈ P),
      (let _ : LinearOrder (Module.Dual ℝ (Fin 1 → ℝ)) := dualLinearOrder hP
      IsOneDimOrderedSpace (Module.Dual ℝ (Fin 1 → ℝ)) ∧
        posRay (Module.Dual ℝ (Fin 1 → ℝ)) = dualPos P) ∧
        dualInv hP.finrank_eq_one u (hP.ne_zero_of_mem hu) ∈ dualPos P ∧
        cancelSingle (Fin 1 → ℝ)
          (((2 : ℝ) • u) ⊗ₜ[ℝ] dualInv hP.finrank_eq_one u (hP.ne_zero_of_mem hu)) = 2 ∧
        sqrtQuantity hP (u ⊗ₜ[ℝ] ((4 : ℝ) • u))
          (tmul_mem_tensorPos hu (hP.smul_mem (by norm_num) hu)) = (2 : ℝ) • u := by
  let u : Fin 1 → ℝ := fun _ ↦ 1
  have hu : u ∈ finOnePosRay := by simp [u]
  refine ⟨finOnePosRay, isOneDimPosRay_finOnePosRay, u, hu,
    ⟨isOneDimOrderedSpace_dual isOneDimPosRay_finOnePosRay,
      posRay_dualLinearOrder isOneDimPosRay_finOnePosRay⟩,
    dualInv_mem_dualPos isOneDimPosRay_finOnePosRay hu, ?_, ?_⟩
  · rw [cancelSingle_tmul, map_smul, dualInv_apply_self, smul_eq_mul, mul_one]
  · rw [sqrtQuantity_mul_tmul isOneDimPosRay_finOnePosRay hu
      (isOneDimPosRay_finOnePosRay.smul_mem (by norm_num) hu) (by norm_num) rfl,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Papers.arxiv_2404_19305
