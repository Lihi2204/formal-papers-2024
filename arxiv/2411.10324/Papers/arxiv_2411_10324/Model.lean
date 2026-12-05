module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.CrossProduct

/-!
# One-Dimensional Four-Particle Inelastic Hard Sphere Model

Formalization of the one-dimensional four-particle inelastic hard sphere system with fixed
restitution coefficient `r`, covering absolute coordinates `Fin 4 → ℝ`, relative coordinates in
`EuclideanSpace ℝ (Fin 3)`, collision matrices, the Euclidean 3D cross product, collision steps,
inelastic collapse, collision patterns, scaling invariance, and non-vacuity witnesses.

## Main declarations

- **Collision types**: `CollisionType`, `pairIndex`, `ofFin3`, `equivFin3`, `basisVec`.
- **Absolute dynamics**: `IsOrderedParticles`, `IsStrictlySeparated`, `freePosition`,
  `collideVelocities`, `collideVelocities_add`, `collideVelocities_sub`,
  `existsUnique_collideVelocities`, `collideVelocities_rel_pos_of_rel_neg`,
  `isOrderedParticles_freePosition_iff`, `shiftedRelativeVec`, `shiftedRelativeVec_freePosition`.
- **Relative coordinates & matrices**: `relativeVec`, `relativeLinearMap`, `collisionMatrixA`,
  `collisionMatrixB`, `collisionMatrixC`, `collisionMatrix`, `collisionOp`,
  `relativeVec_collideVelocities`, `det_collisionMatrix`, `det_collisionOp`,
  `bijective_collisionOp`, `collisionMatrixA_mul_collisionMatrixC`, `collisionOp_a_comp_c`,
  `collisionMatrixA_mul_collisionMatrixB_ne`, `collisionMatrixB_mul_collisionMatrixC_ne`,
  `collisionOp_eq_self_of_apply_eq_zero`, `collisionOp_ac_eq_self_of_apply_eq_zero`.
- **Euclidean cross product**: `euclidCross`, `euclidCross_add_left`, `euclidCross_add_right`,
  `euclidCross_smul_left`, `euclidCross_smul_right`, `euclidCross_self`, `euclidCross_anticomm`,
  `inner_self_euclidCross`, `inner_euclidCross_self`, `norm_euclidCross_sq`,
  `euclidCross_euclidCross`, `inner_euclidCross_eq_zero_iff_mem_span`.
- **Trajectories, collapse, patterns & scalings**: `InFirstOctant`, `InStrictFirstOctant`,
  `HasNoTripleContact`, `HasContact`, `IsCollisionStep`, `IsBinaryCollisionStep`,
  `isBinaryCollisionStep_iff`, `IsInfiniteCollisionTrajectory`, `HasInelasticCollapse`,
  `GeneratesCollisionPattern`, `generatesCollisionPattern_of_binary`,
  `IsEventuallyPeriodicPattern`, scaling lemmas (`*.smul`, `div_smul_collisionTime_eq`), and
  witnesses (`exists_ordering_and_octant_witnesses`, `exists_collisionStep_witnesses`,
  `exists_collapse_and_pattern_witnesses`).

## Source correspondence

`main.tex` (`arXiv:2411.10324`) Section 2
(`\eqref{EQUATFree_TrnspVariable_v}`–`\eqref{EQUATFree_TrnspVariable_x}`,
`\eqref{EQUAT_Law_ColliCnsrvMomnt}`–`\eqref{EQUAT_Law_ColliNormalComp}`,
`\eqref{EQUATConventionPostC_Velo}`, `\eqref{EQUATFree_TrnspVariable_q}`–
`\eqref{eq: update q vector}`,
`AC = CA`, finite-radius shift, inelastic collapse, and patterns) and Section 3 scaling
preliminaries.

## Formalization Notes

None.
-/

public section

open Matrix WithLp
open scoped Matrix RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2411_10324

/-! ### Collision types -/

section CollisionTypes

/-- Adjacent particle pair in a binary collision: `a` for `(0, 1)`, `b` for `(1, 2)`,
`c` for `(2, 3)`. -/
inductive CollisionType | a | b | c deriving DecidableEq, Repr, Inhabited

/-- Finite enumeration of the three adjacent collision pairs. -/
instance : Fintype CollisionType where
  elems := {.a, .b, .c}
  complete ct := by cases ct <;> simp

/-- Index in `Fin 3` corresponding to an adjacent collision pair (`a ↦ 0`, `b ↦ 1`, `c ↦ 2`). -/
def CollisionType.pairIndex : CollisionType → Fin 3 | .a => 0 | .b => 1 | .c => 2
@[simp, grind =] theorem CollisionType.pairIndex_a : CollisionType.a.pairIndex = 0 := by rfl
@[simp, grind =] theorem CollisionType.pairIndex_b : CollisionType.b.pairIndex = 1 := by rfl
@[simp, grind =] theorem CollisionType.pairIndex_c : CollisionType.c.pairIndex = 2 := by rfl
/-- Injectivity of `CollisionType.pairIndex`. -/
theorem CollisionType.pairIndex_injective : Function.Injective CollisionType.pairIndex := by
  intro ct₁ ct₂ h; cases ct₁ <;> cases ct₂ <;> simp_all
/-- Collision pair corresponding to an index in `Fin 3` (`0 ↦ a`, `1 ↦ b`, `2 ↦ c`). -/
def CollisionType.ofFin3 : Fin 3 → CollisionType | 0 => .a | 1 => .b | 2 => .c
@[simp, grind =] theorem CollisionType.ofFin3_zero : CollisionType.ofFin3 0 = .a := by rfl
@[simp, grind =] theorem CollisionType.ofFin3_one : CollisionType.ofFin3 1 = .b := by rfl
@[simp, grind =] theorem CollisionType.ofFin3_two : CollisionType.ofFin3 2 = .c := by rfl
@[simp, grind =] theorem CollisionType.ofFin3_pairIndex (ct : CollisionType) :
    CollisionType.ofFin3 ct.pairIndex = ct := by cases ct <;> rfl
@[simp, grind =] theorem CollisionType.pairIndex_ofFin3 (i : Fin 3) :
    (CollisionType.ofFin3 i).pairIndex = i := by fin_cases i <;> rfl
/-- Equivalence between `CollisionType` and `Fin 3`. -/
def CollisionType.equivFin3 : CollisionType ≃ Fin 3 where
  toFun := CollisionType.pairIndex; invFun := CollisionType.ofFin3
  left_inv := CollisionType.ofFin3_pairIndex; right_inv := CollisionType.pairIndex_ofFin3
@[simp] theorem CollisionType.equivFin3_apply (ct : CollisionType) :
    CollisionType.equivFin3 ct = ct.pairIndex := by rfl
@[simp] theorem CollisionType.equivFin3_symm_apply (i : Fin 3) :
    CollisionType.equivFin3.symm i = CollisionType.ofFin3 i := by rfl
/-- Standard unit basis vector in `EuclideanSpace ℝ (Fin 3)` associated with a collision type. -/
noncomputable def CollisionType.basisVec (ct : CollisionType) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single ct.pairIndex 1
theorem CollisionType.basisVec_def (ct : CollisionType) :
    ct.basisVec = EuclideanSpace.single ct.pairIndex 1 := by rfl
@[simp, grind =] theorem CollisionType.basisVec_apply (ct : CollisionType) (i : Fin 3) :
    ct.basisVec i = if i = ct.pairIndex then 1 else 0 := by
  rw [CollisionType.basisVec_def, PiLp.single_apply]
@[simp] theorem CollisionType.norm_basisVec (ct : CollisionType) : ‖ct.basisVec‖ = 1 := by
  rw [CollisionType.basisVec_def]
  exact (EuclideanSpace.orthonormal_single (ι := Fin 3) (𝕜 := ℝ)).norm_eq_one ct.pairIndex
theorem CollisionType.inner_basisVec_self (ct : CollisionType) :
    ⟪ct.basisVec, ct.basisVec⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, ct.norm_basisVec, one_pow]
/-- The collision basis vectors form an orthonormal family in `EuclideanSpace ℝ (Fin 3)`. -/
theorem CollisionType.orthonormal_basisVec : Orthonormal ℝ CollisionType.basisVec := by
  rw [orthonormal_iff_ite]; intro ct₁ ct₂
  rw [CollisionType.basisVec_def, CollisionType.basisVec_def,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  by_cases h : ct₁ = ct₂
  · subst h; simp
  · have hne : ct₁.pairIndex ≠ ct₂.pairIndex := fun heq ↦ h (CollisionType.pairIndex_injective heq)
    simp [h, hne]

end CollisionTypes

/-! ### Four-particle absolute dynamics -/

section AbsoluteDynamics

/-- Four particles on the real line are ordered from left to right. -/
def IsOrderedParticles (x : Fin 4 → ℝ) : Prop := Monotone x
theorem isOrderedParticles_def (x : Fin 4 → ℝ) : IsOrderedParticles x ↔ Monotone x := by
  exact Iff.rfl
@[simp, grind =] theorem isOrderedParticles_iff (x : Fin 4 → ℝ) :
    IsOrderedParticles x ↔ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 := by
  refine ⟨fun h ↦ ⟨h (by decide), h (by decide), h (by decide)⟩, fun ⟨h01, h12, h23⟩ i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Four particles on the real line are strictly separated in increasing order. -/
def IsStrictlySeparated (x : Fin 4 → ℝ) : Prop := StrictMono x
theorem isStrictlySeparated_def (x : Fin 4 → ℝ) : IsStrictlySeparated x ↔ StrictMono x := by
  exact Iff.rfl
@[simp, grind =] theorem isStrictlySeparated_iff (x : Fin 4 → ℝ) :
    IsStrictlySeparated x ↔ x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3 := by
  refine ⟨fun h ↦ ⟨h (by decide), h (by decide), h (by decide)⟩, fun ⟨h01, h12, h23⟩ i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Strictly separated particles are ordered. -/
theorem IsStrictlySeparated.isOrderedParticles {x : Fin 4 → ℝ} (hx : IsStrictlySeparated x) :
    IsOrderedParticles x := hx.monotone
/-- Free inertial transport of four particle positions over elapsed time `t`. -/
def freePosition (x v : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ := x + t • v
theorem freePosition_def (x v : Fin 4 → ℝ) (t : ℝ) : freePosition x v t = x + t • v := by rfl
@[simp, grind =] theorem freePosition_apply (x v : Fin 4 → ℝ) (t : ℝ) (i : Fin 4) :
    freePosition x v t i = x i + t * v i := by rfl
/-- Post-collisional velocity update for four unit-mass particles undergoing a collision of
type `ct` with restitution coefficient `r`. -/
noncomputable def collideVelocities (r : ℝ) (ct : CollisionType) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k ↦ if k = ct.pairIndex.castSucc then
    ((1 - r) / 2) * v ct.pairIndex.castSucc + ((1 + r) / 2) * v ct.pairIndex.succ
  else if k = ct.pairIndex.succ then
    ((1 + r) / 2) * v ct.pairIndex.castSucc + ((1 - r) / 2) * v ct.pairIndex.succ else v k
theorem collideVelocities_def (r : ℝ) (ct : CollisionType) (v : Fin 4 → ℝ) :
    collideVelocities r ct v = fun k ↦ if k = ct.pairIndex.castSucc then
      ((1 - r) / 2) * v ct.pairIndex.castSucc + ((1 + r) / 2) * v ct.pairIndex.succ
    else if k = ct.pairIndex.succ then
      ((1 + r) / 2) * v ct.pairIndex.castSucc + ((1 - r) / 2) * v ct.pairIndex.succ else v k := by
        rfl
@[simp, grind =] theorem collideVelocities_castSucc (r : ℝ) (ct : CollisionType)
    (v : Fin 4 → ℝ) : collideVelocities r ct v ct.pairIndex.castSucc =
      ((1 - r) / 2) * v ct.pairIndex.castSucc + ((1 + r) / 2) * v ct.pairIndex.succ := by
  simp [collideVelocities_def]
@[simp, grind =] theorem collideVelocities_succ (r : ℝ) (ct : CollisionType) (v : Fin 4 → ℝ) :
    collideVelocities r ct v ct.pairIndex.succ =
      ((1 + r) / 2) * v ct.pairIndex.castSucc + ((1 - r) / 2) * v ct.pairIndex.succ := by
  simp [collideVelocities_def, (Fin.castSucc_lt_succ (i := ct.pairIndex)).ne']
/-- Non-colliding particles retain their velocities under `collideVelocities`. -/
theorem collideVelocities_of_ne (r : ℝ) (ct : CollisionType) (v : Fin 4 → ℝ) {k : Fin 4}
    (hk₁ : k ≠ ct.pairIndex.castSucc) (hk₂ : k ≠ ct.pairIndex.succ) :
    collideVelocities r ct v k = v k := by simp [collideVelocities_def, hk₁, hk₂]
/-- Conservation of momentum for the colliding pair under `collideVelocities`. -/
theorem collideVelocities_add (r : ℝ) (ct : CollisionType) (v : Fin 4 → ℝ) :
    collideVelocities r ct v ct.pairIndex.castSucc + collideVelocities r ct v ct.pairIndex.succ =
      v ct.pairIndex.castSucc + v ct.pairIndex.succ := by
  simp only [collideVelocities_castSucc, collideVelocities_succ]; ring
/-- Restitution law for the relative velocity under `collideVelocities`. -/
theorem collideVelocities_sub (r : ℝ) (ct : CollisionType) (v : Fin 4 → ℝ) :
    collideVelocities r ct v ct.pairIndex.castSucc - collideVelocities r ct v ct.pairIndex.succ =
      -r * (v ct.pairIndex.castSucc - v ct.pairIndex.succ) := by
  simp only [collideVelocities_castSucc, collideVelocities_succ]; ring
/-- Uniqueness of `collideVelocities` from momentum conservation, restitution, and
spectator invariance. -/
theorem collideVelocities_eq_of_laws (r : ℝ) (ct : CollisionType) (v w : Fin 4 → ℝ)
    (hmom : w ct.pairIndex.castSucc + w ct.pairIndex.succ =
      v ct.pairIndex.castSucc + v ct.pairIndex.succ)
    (hrest : w ct.pairIndex.castSucc - w ct.pairIndex.succ =
      -r * (v ct.pairIndex.castSucc - v ct.pairIndex.succ))
    (hspec : ∀ k, k ≠ ct.pairIndex.castSucc → k ≠ ct.pairIndex.succ → w k = v k) :
    w = collideVelocities r ct v := by
  ext k; by_cases hk₁ : k = ct.pairIndex.castSucc
  · subst hk₁; rw [collideVelocities_castSucc]; linarith
  · by_cases hk₂ : k = ct.pairIndex.succ
    · subst hk₂; rw [collideVelocities_succ]; linarith
    · rw [collideVelocities_of_ne r ct v hk₁ hk₂]; exact hspec k hk₁ hk₂
/-- Existence and uniqueness of the post-collisional velocity vector satisfying momentum
conservation, restitution with coefficient `r`, and spectator invariance. -/
theorem existsUnique_collideVelocities (r : ℝ) (ct : CollisionType) (v : Fin 4 → ℝ) :
    ∃! w : Fin 4 → ℝ, w ct.pairIndex.castSucc + w ct.pairIndex.succ =
        v ct.pairIndex.castSucc + v ct.pairIndex.succ ∧
      w ct.pairIndex.castSucc - w ct.pairIndex.succ =
        -r * (v ct.pairIndex.castSucc - v ct.pairIndex.succ) ∧
      ∀ k, k ≠ ct.pairIndex.castSucc → k ≠ ct.pairIndex.succ → w k = v k :=
  ⟨collideVelocities r ct v, ⟨collideVelocities_add r ct v, collideVelocities_sub r ct v,
      fun _ hk₁ hk₂ ↦ collideVelocities_of_ne r ct v hk₁ hk₂⟩,
    fun w ⟨hmom, hrest, hspec⟩ ↦ collideVelocities_eq_of_laws r ct v w hmom hrest hspec⟩
/-- For `0 < r`, an approaching colliding pair separates strictly after the collision. -/
theorem collideVelocities_rel_pos_of_rel_neg {r : ℝ} (hr : 0 < r) (ct : CollisionType)
    {v : Fin 4 → ℝ} (hv : v ct.pairIndex.succ - v ct.pairIndex.castSucc < 0) :
    0 < collideVelocities r ct v ct.pairIndex.succ -
      collideVelocities r ct v ct.pairIndex.castSucc := by
  have hsub : collideVelocities r ct v ct.pairIndex.succ -
      collideVelocities r ct v ct.pairIndex.castSucc =
      r * (v ct.pairIndex.castSucc - v ct.pairIndex.succ) := by
    simp only [collideVelocities_castSucc, collideVelocities_succ]; ring
  rw [hsub]; exact mul_pos hr (sub_pos.mpr (sub_neg.mp hv))
/-- Free transport preserves particle ordering at time `t` iff each adjacent gap remains `≥ 0`. -/
theorem isOrderedParticles_freePosition_iff (x v : Fin 4 → ℝ) (t : ℝ) :
    IsOrderedParticles (freePosition x v t) ↔
      ∀ i : Fin 3, 0 ≤ x i.succ - x i.castSucc + t * (v i.succ - v i.castSucc) := by
  rw [isOrderedParticles_iff]; refine ⟨fun ⟨h0, h1, h2⟩ i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> simp only [freePosition_apply] at h0 h1 h2
    · change 0 ≤ x 1 - x 0 + t * (v 1 - v 0); linarith
    · change 0 ≤ x 2 - x 1 + t * (v 2 - v 1); linarith
    · change 0 ≤ x 3 - x 2 + t * (v 3 - v 2); linarith
  · have h0 : 0 ≤ x 1 - x 0 + t * (v 1 - v 0) := h 0
    have h1 : 0 ≤ x 2 - x 1 + t * (v 2 - v 1) := h 1
    have h2 : 0 ≤ x 3 - x 2 + t * (v 3 - v 2) := h 2
    simp only [freePosition_apply]; exact ⟨by linarith, by linarith, by linarith⟩
/-- Adjacent gaps in `EuclideanSpace ℝ (Fin 3)` for four particles of radii `rad : Fin 4 → ℝ`. -/
noncomputable def shiftedRelativeVec (rad x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ x i.succ - x i.castSucc - (rad i.castSucc + rad i.succ)
theorem shiftedRelativeVec_def (rad x : Fin 4 → ℝ) : shiftedRelativeVec rad x =
    WithLp.toLp 2 fun i : Fin 3 ↦ x i.succ - x i.castSucc - (rad i.castSucc + rad i.succ) := by rfl
@[simp, grind =] theorem shiftedRelativeVec_apply (rad x : Fin 4 → ℝ) (i : Fin 3) :
    shiftedRelativeVec rad x i = x i.succ - x i.castSucc - (rad i.castSucc + rad i.succ) := by rfl
/-- Contact between finite-radius particles reduces to vanishing of `shiftedRelativeVec`. -/
theorem shiftedRelativeVec_apply_eq_zero_iff (rad x : Fin 4 → ℝ) (i : Fin 3) :
    shiftedRelativeVec rad x i = 0 ↔
      x i.succ - x i.castSucc - (rad i.castSucc + rad i.succ) = 0 := by exact Iff.rfl

end AbsoluteDynamics

/-! ### Relative coordinates and collision matrices -/

section RelativeCoordinates

/-- Relative distance or velocity vector `w (i + 1) - w i` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def relativeVec (w : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ w i.succ - w i.castSucc
theorem relativeVec_def (w : Fin 4 → ℝ) :
    relativeVec w = WithLp.toLp 2 fun i : Fin 3 ↦ w i.succ - w i.castSucc := by rfl
@[simp, grind =] theorem relativeVec_apply (w : Fin 4 → ℝ) (i : Fin 3) :
    relativeVec w i = w i.succ - w i.castSucc := by rfl

/-- `relativeVec` as an `ℝ`-linear map `(Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def relativeLinearMap : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := relativeVec
  map_add' x y := by ext i; simp; ring
  map_smul' a x := by ext i; simp; ring
@[simp, grind =] theorem relativeLinearMap_apply (w : Fin 4 → ℝ) :
    relativeLinearMap w = relativeVec w := by rfl

/-- Surjectivity of `relativeLinearMap`. -/
theorem surjective_relativeLinearMap : Function.Surjective relativeLinearMap := by
  intro p; refine ⟨![0, p 0, p 0 + p 1, p 0 + p 1 + p 2], ?_⟩; ext i; fin_cases i <;> simp

/-- Free transport of relative positions in `EuclideanSpace ℝ (Fin 3)`. -/
theorem relativeVec_freePosition (x v : Fin 4 → ℝ) (t : ℝ) :
    relativeVec (freePosition x v t) = relativeVec x + t • relativeVec v := by
  ext i; simp [freePosition_apply]; ring

/-- Free transport of finite-radius relative gaps agrees with point-particle free transport. -/
theorem shiftedRelativeVec_freePosition (rad x v : Fin 4 → ℝ) (t : ℝ) :
    shiftedRelativeVec rad (freePosition x v t) =
      shiftedRelativeVec rad x + t • relativeVec v := by
  ext i; simp [shiftedRelativeVec_apply, freePosition_apply]; ring

/-- At zero radii, `shiftedRelativeVec` equals `relativeVec`. -/
theorem shiftedRelativeVec_zero (x : Fin 4 → ℝ) :
    shiftedRelativeVec 0 x = relativeVec x := by ext i; simp

/-- Collision matrix `A` for a collision of type `a` between particles `0` and `1`. -/
noncomputable def collisionMatrixA (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-r, 0, 0], ![(1 + r) / 2, 1, 0], ![0, 0, 1]]
theorem collisionMatrixA_def (r : ℝ) :
    collisionMatrixA r = Matrix.of ![![-r, 0, 0], ![(1 + r) / 2, 1, 0], ![0, 0, 1]] := by rfl

/-- Collision matrix `B` for a collision of type `b` between particles `1` and `2`. -/
noncomputable def collisionMatrixB (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, (1 + r) / 2, 0], ![0, -r, 0], ![0, (1 + r) / 2, 1]]
theorem collisionMatrixB_def (r : ℝ) :
    collisionMatrixB r = Matrix.of ![![1, (1 + r) / 2, 0], ![0, -r, 0], ![0, (1 + r) / 2, 1]] := by
      rfl

/-- Collision matrix `C` for a collision of type `c` between particles `2` and `3`. -/
noncomputable def collisionMatrixC (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, (1 + r) / 2], ![0, 0, -r]]
theorem collisionMatrixC_def (r : ℝ) :
    collisionMatrixC r = Matrix.of ![![1, 0, 0], ![0, 1, (1 + r) / 2], ![0, 0, -r]] := by rfl

/-- Collision matrix in `Matrix (Fin 3) (Fin 3) ℝ` associated with collision type `ct`. -/
noncomputable def collisionMatrix (r : ℝ) : CollisionType → Matrix (Fin 3) (Fin 3) ℝ
  | .a => collisionMatrixA r | .b => collisionMatrixB r | .c => collisionMatrixC r
@[simp, grind =] theorem collisionMatrix_a (r : ℝ) :
    collisionMatrix r .a = collisionMatrixA r := by rfl
@[simp, grind =] theorem collisionMatrix_b (r : ℝ) :
    collisionMatrix r .b = collisionMatrixB r := by rfl
@[simp, grind =] theorem collisionMatrix_c (r : ℝ) :
    collisionMatrix r .c = collisionMatrixC r := by rfl

/-- Linear collision operator on `EuclideanSpace ℝ (Fin 3)` associated with `ct` and `r`. -/
noncomputable def collisionOp (r : ℝ) (ct : CollisionType) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin (collisionMatrix r ct)
theorem collisionOp_def (r : ℝ) (ct : CollisionType) :
    collisionOp r ct = Matrix.toEuclideanLin (collisionMatrix r ct) := by rfl

private theorem op3 (r : ℝ) (ct : CollisionType) (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    collisionOp r ct q i = collisionMatrix r ct i 0 * q 0 +
      collisionMatrix r ct i 1 * q 1 + collisionMatrix r ct i 2 * q 2 := by
  simp [collisionOp_def, toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem collisionOp_a_zero (r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    collisionOp r .a q 0 = -r * q 0 := by simp [op3, collisionMatrixA_def]
@[simp, grind =] theorem collisionOp_a_one (r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    collisionOp r .a q 1 = (1 + r) / 2 * q 0 + q 1 := by simp [op3, collisionMatrixA_def]
@[simp, grind =] theorem collisionOp_a_two (r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    collisionOp r .a q 2 = q 2 := by simp [op3, collisionMatrixA_def]
@[simp, grind =] theorem collisionOp_b_zero (r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    collisionOp r .b q 0 = q 0 + (1 + r) / 2 * q 1 := by simp [op3, collisionMatrixB_def]
@[simp, grind =] theorem collisionOp_b_one (r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    collisionOp r .b q 1 = -r * q 1 := by simp [op3, collisionMatrixB_def]
@[simp, grind =] theorem collisionOp_b_two (r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    collisionOp r .b q 2 = (1 + r) / 2 * q 1 + q 2 := by simp [op3, collisionMatrixB_def]
@[simp, grind =] theorem collisionOp_c_zero (r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    collisionOp r .c q 0 = q 0 := by simp [op3, collisionMatrixC_def]
@[simp, grind =] theorem collisionOp_c_one (r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    collisionOp r .c q 1 = q 1 + (1 + r) / 2 * q 2 := by simp [op3, collisionMatrixC_def]
@[simp, grind =] theorem collisionOp_c_two (r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    collisionOp r .c q 2 = -r * q 2 := by simp [op3, collisionMatrixC_def]

/-- Bridge between `collideVelocities` and `collisionOp`. -/
theorem relativeVec_collideVelocities (r : ℝ) (ct : CollisionType) (v : Fin 4 → ℝ) :
    relativeVec (collideVelocities r ct v) = collisionOp r ct (relativeVec v) := by
  ext i; cases ct <;> fin_cases i <;> simp [relativeVec_apply, collideVelocities_def] <;> ring
@[simp] theorem det_collisionMatrixA (r : ℝ) : (collisionMatrixA r).det = -r := by
  rw [collisionMatrixA_def, Matrix.det_fin_three]; simp
@[simp] theorem det_collisionMatrixB (r : ℝ) : (collisionMatrixB r).det = -r := by
  rw [collisionMatrixB_def, Matrix.det_fin_three]; simp
@[simp] theorem det_collisionMatrixC (r : ℝ) : (collisionMatrixC r).det = -r := by
  rw [collisionMatrixC_def, Matrix.det_fin_three]; simp
@[simp] theorem det_collisionMatrix (r : ℝ) (ct : CollisionType) :
    (collisionMatrix r ct).det = -r := by cases ct <;> simp
@[simp] theorem det_collisionOp (r : ℝ) (ct : CollisionType) : (collisionOp r ct).det = -r := by
  rw [collisionOp_def, LinearMap.det_toLpLin, det_collisionMatrix]
/-- For nonzero restitution coefficient `r`, `collisionOp r ct` is bijective. -/
theorem bijective_collisionOp {r : ℝ} (hr : r ≠ 0) (ct : CollisionType) :
    Function.Bijective (collisionOp r ct) := by
  have hunit : IsUnit (collisionMatrix r ct).det := by
    rw [det_collisionMatrix, isUnit_iff_ne_zero]; exact neg_ne_zero.mpr hr
  let invOp := Matrix.toEuclideanLin (collisionMatrix r ct)⁻¹
  refine ⟨Function.LeftInverse.injective (g := invOp) fun x ↦ ?_,
      Function.RightInverse.surjective (g := invOp) fun x ↦ ?_⟩
  · rw [show invOp (collisionOp r ct x) = (invOp ∘ₗ collisionOp r ct) x from rfl,
      collisionOp_def, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hunit,
      Matrix.toLpLin_one, LinearMap.id_apply]
  · rw [show collisionOp r ct (invOp x) = (collisionOp r ct ∘ₗ invOp) x from rfl,
      collisionOp_def, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hunit,
      Matrix.toLpLin_one, LinearMap.id_apply]
/-- The collision matrices `A` and `C` commute for every restitution coefficient `r`. -/
theorem collisionMatrixA_mul_collisionMatrixC (r : ℝ) :
    collisionMatrixA r * collisionMatrixC r = collisionMatrixC r * collisionMatrixA r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [collisionMatrixA_def, collisionMatrixC_def, Matrix.mul_apply, Fin.sum_univ_three]
/-- The collision operators for types `a` and `c` commute for every restitution coefficient `r`. -/
theorem collisionOp_a_comp_c (r : ℝ) :
    collisionOp r .a ∘ₗ collisionOp r .c = collisionOp r .c ∘ₗ collisionOp r .a := by
  rw [collisionOp_def, collisionOp_def, collisionMatrix_a, collisionMatrix_c,
    ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, collisionMatrixA_mul_collisionMatrixC]
/-- The collision matrices `A` and `B` do not commute whenever `r ≠ -1`. -/
theorem collisionMatrixA_mul_collisionMatrixB_ne {r : ℝ} (hr : r ≠ -1) :
    collisionMatrixA r * collisionMatrixB r ≠ collisionMatrixB r * collisionMatrixA r := by
  intro h; have h01 := congrFun (congrFun h 0) 1
  simp [collisionMatrixA_def, collisionMatrixB_def, Matrix.mul_apply, Fin.sum_univ_three] at h01
  exact hr (by linarith [sq_eq_zero_iff.mp (show (r + 1) ^ 2 = 0 by linarith)])
/-- The collision matrices `B` and `C` do not commute whenever `r ≠ -1`. -/
theorem collisionMatrixB_mul_collisionMatrixC_ne {r : ℝ} (hr : r ≠ -1) :
    collisionMatrixB r * collisionMatrixC r ≠ collisionMatrixC r * collisionMatrixB r := by
  intro h; have h12 := congrFun (congrFun h 1) 2
  simp [collisionMatrixB_def, collisionMatrixC_def, Matrix.mul_apply, Fin.sum_univ_three] at h12
  exact hr (by linarith [sq_eq_zero_iff.mp (show (r + 1) ^ 2 = 0 by linarith)])
/-- Hyperplane fixation: if `p ct.pairIndex = 0`, then `collisionOp r ct p = p`. -/
theorem collisionOp_eq_self_of_apply_eq_zero (r : ℝ) (ct : CollisionType)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ct.pairIndex = 0) : collisionOp r ct p = p := by
  ext i; cases ct <;> fin_cases i <;> simp_all
/-- Simultaneous `ac` hyperplane fixation: if `p 0 = 0` and `p 2 = 0`, then
`collisionOp r .a (Dynamics.collisionOp r .c p) = p`. -/
theorem collisionOp_ac_eq_self_of_apply_eq_zero (r : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp₀ : p 0 = 0) (hp₂ : p 2 = 0) : collisionOp r .a (collisionOp r .c p) = p := by
  rw [collisionOp_eq_self_of_apply_eq_zero r .c hp₂,
    collisionOp_eq_self_of_apply_eq_zero r .a hp₀]

end RelativeCoordinates

/-! ### Euclidean 3D cross product -/

section EuclidCross

/-- Cross product on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def euclidCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)
theorem euclidCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by rfl
@[simp, grind =] theorem euclidCross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 0 = u 1 * v 2 - u 2 * v 1 := by simp [euclidCross_def, cross_apply]
@[simp, grind =] theorem euclidCross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 1 = u 2 * v 0 - u 0 * v 2 := by simp [euclidCross_def, cross_apply]
@[simp, grind =] theorem euclidCross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 2 = u 0 * v 1 - u 1 * v 0 := by simp [euclidCross_def, cross_apply]
/-- Left additivity of `euclidCross`. -/
theorem euclidCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ + u₂) v = euclidCross u₁ v + euclidCross u₂ v := by
  ext i; fin_cases i <;> simp <;> ring
/-- Right additivity of `euclidCross`. -/
theorem euclidCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ + v₂) = euclidCross u v₁ + euclidCross u v₂ := by
  ext i; fin_cases i <;> simp <;> ring
/-- Left homogeneity of `euclidCross`. -/
theorem euclidCross_smul_left (a : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (a • u) v = a • euclidCross u v := by ext i; fin_cases i <;> simp <;> ring
/-- Right homogeneity of `euclidCross`. -/
theorem euclidCross_smul_right (a : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (a • v) = a • euclidCross u v := by ext i; fin_cases i <;> simp <;> ring
@[simp] theorem euclidCross_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross 0 v = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem euclidCross_zero_right (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem euclidCross_self (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u u = 0 := by ext i; fin_cases i <;> simp <;> ring
/-- Antisymmetry of `euclidCross`. -/
theorem euclidCross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = -euclidCross v u := by ext i; fin_cases i <;> simp <;> ring
@[simp] theorem neg_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    -euclidCross u v = euclidCross v u := by rw [euclidCross_anticomm u v, neg_neg]
@[simp] theorem inner_self_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclidCross u v⟫_ℝ = 0 := by
  simp only [euclidCross_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm]; exact dot_self_cross (WithLp.ofLp u) (WithLp.ofLp v)
@[simp] theorem inner_euclidCross_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, euclidCross u v⟫_ℝ = 0 := by
  rw [← neg_euclidCross, inner_neg_right, inner_self_euclidCross, neg_zero]
/-- Lagrange norm-squared identity for `euclidCross`. -/
theorem norm_euclidCross_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  simp only [euclidCross_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [cross_dot_cross, dotProduct_comm (WithLp.ofLp v) (WithLp.ofLp u), sq]
/-- Vector triple product identity for `euclidCross`. -/
theorem euclidCross_euclidCross (u v w : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (euclidCross v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  ext i; fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring
/-- Two vectors in `EuclideanSpace ℝ (Fin 3)` have nonzero cross product iff they are linearly
independent. -/
theorem euclidCross_ne_zero_iff_linearIndependent {u v : EuclideanSpace ℝ (Fin 3)} :
    euclidCross u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hcomp : e ∘ ![u, v] = ![WithLp.ofLp u, WithLp.ofLp v] := by ext i j; fin_cases i <;> rfl
  have hzero : euclidCross u v = 0 ↔ WithLp.ofLp u ⨯₃ WithLp.ofLp v = 0 :=
    ⟨fun h ↦ by simpa [euclidCross_def] using congrArg WithLp.ofLp h,
      fun h ↦ by simp [euclidCross_def, h]⟩
  rw [ne_eq, hzero, ← ne_eq, crossProduct_ne_zero_iff_linearIndependent, ← hcomp]
  exact ⟨fun h ↦ h.of_comp e.toLinearMap, fun h ↦ h.map' e.toLinearMap (LinearEquiv.ker e)⟩
/-- For linearly independent `u, v : EuclideanSpace ℝ (Fin 3)`, `x` lies in
`Submodule.span ℝ {u, v}` if and only if `⟪x, euclidCross u v⟫_ℝ = 0`. -/
theorem inner_euclidCross_eq_zero_iff_mem_span {u v x : EuclideanSpace ℝ (Fin 3)}
    (huv : LinearIndependent ℝ ![u, v]) :
    ⟪x, euclidCross u v⟫_ℝ = 0 ↔ x ∈ Submodule.span ℝ {u, v} := by
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hcomp : e ∘ ![u, v] = ![WithLp.ofLp u, WithLp.ofLp v] := by ext i j; fin_cases i <;> rfl
  have huv' : LinearIndependent ℝ ![WithLp.ofLp u, WithLp.ofLp v] := by
    rw [← hcomp]; exact huv.map' e.toLinearMap (LinearEquiv.ker e)
  have hinner : ⟪x, euclidCross u v⟫_ℝ = WithLp.ofLp x ⬝ᵥ (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
    simp only [euclidCross_def, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
  rw [hinner, TauCeti.triple_product_eq_zero_iff_mem_span_pair huv',
    Submodule.mem_span_pair, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, by ext i; simpa using congrFun hab i⟩,
    fun ⟨a, b, hx⟩ ↦ ⟨a, b, by subst hx; rfl⟩⟩

end EuclidCross

/-! ### Collision steps, trajectories, inelastic collapse, patterns, and scalings -/

section CollisionDynamics

/-- A vector in `EuclideanSpace ℝ (Fin 3)` lies in the closed first octant. -/
def InFirstOctant (p : EuclideanSpace ℝ (Fin 3)) : Prop := ∀ i, 0 ≤ p i
theorem inFirstOctant_def (p : EuclideanSpace ℝ (Fin 3)) :
    InFirstOctant p ↔ ∀ i, 0 ≤ p i := by exact Iff.rfl
@[simp, grind =] theorem inFirstOctant_iff (p : EuclideanSpace ℝ (Fin 3)) :
    InFirstOctant p ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
/-- A vector in `EuclideanSpace ℝ (Fin 3)` lies in the open first octant. -/
def InStrictFirstOctant (p : EuclideanSpace ℝ (Fin 3)) : Prop := ∀ i, 0 < p i
theorem inStrictFirstOctant_def (p : EuclideanSpace ℝ (Fin 3)) :
    InStrictFirstOctant p ↔ ∀ i, 0 < p i := by exact Iff.rfl
@[simp, grind =] theorem inStrictFirstOctant_iff (p : EuclideanSpace ℝ (Fin 3)) :
    InStrictFirstOctant p ↔ 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
/-- Any vector in the open first octant lies in the closed first octant. -/
theorem InStrictFirstOctant.inFirstOctant {p : EuclideanSpace ℝ (Fin 3)}
    (hp : InStrictFirstOctant p) : InFirstOctant p := fun i ↦ (hp i).le
/-- Ordering of four absolute positions is equivalent to `InFirstOctant` on `relativeVec`. -/
theorem isOrderedParticles_iff_inFirstOctant (x : Fin 4 → ℝ) :
    IsOrderedParticles x ↔ InFirstOctant (relativeVec x) := by
  simp [isOrderedParticles_iff, inFirstOctant_iff, sub_nonneg]
/-- Strict separation of four positions is equivalent to `InStrictFirstOctant` on `relativeVec`. -/
theorem isStrictlySeparated_iff_inStrictFirstOctant (x : Fin 4 → ℝ) :
    IsStrictlySeparated x ↔ InStrictFirstOctant (relativeVec x) := by
  simp [isStrictlySeparated_iff, inStrictFirstOctant_iff, sub_pos]
/-- Absence of triple contacts: no two adjacent relative distances vanish simultaneously. -/
def HasNoTripleContact (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ¬ (p 0 = 0 ∧ p 1 = 0) ∧ ¬ (p 1 = 0 ∧ p 2 = 0)
@[simp, grind =] theorem hasNoTripleContact_iff (p : EuclideanSpace ℝ (Fin 3)) :
    HasNoTripleContact p ↔ ¬ (p 0 = 0 ∧ p 1 = 0) ∧ ¬ (p 1 = 0 ∧ p 2 = 0) := by exact Iff.rfl
/-- At least one pair of adjacent particles is in contact (`p i = 0` for some `i`). -/
def HasContact (p : EuclideanSpace ℝ (Fin 3)) : Prop := ∃ i, p i = 0
theorem hasContact_def (p : EuclideanSpace ℝ (Fin 3)) : HasContact p ↔ ∃ i, p i = 0 := by
  exact Iff.rfl
@[simp, grind =] theorem hasContact_iff (p : EuclideanSpace ℝ (Fin 3)) :
    HasContact p ↔ p 0 = 0 ∨ p 1 = 0 ∨ p 2 = 0 := by
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto, ?_⟩
  rintro (h | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
/-- Well-posed non-triple collision step of duration `dt` from `(p, q)` to `(p', q')` with
restitution coefficient `r`, allowing binary collisions and simultaneous `ac` collisions. -/
def IsCollisionStep (r : ℝ) (p q p' q' : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : Prop :=
  0 < dt ∧ InFirstOctant p ∧ (∀ i, p i = 0 → 0 < q i) ∧
  (∀ t ∈ Set.Ioo 0 dt, InStrictFirstOctant (p + t • q)) ∧
  p' = p + dt • q ∧ HasContact p' ∧ HasNoTripleContact p' ∧
  ((p' 0 = 0 ∧ p' 1 ≠ 0 ∧ p' 2 ≠ 0 ∧ q' = collisionOp r .a q) ∨
    (p' 0 ≠ 0 ∧ p' 1 = 0 ∧ p' 2 ≠ 0 ∧ q' = collisionOp r .b q) ∨
    (p' 0 ≠ 0 ∧ p' 1 ≠ 0 ∧ p' 2 = 0 ∧ q' = collisionOp r .c q) ∨
    (p' 0 = 0 ∧ p' 1 ≠ 0 ∧ p' 2 = 0 ∧ q' = collisionOp r .a (collisionOp r .c q)))
theorem isCollisionStep_def (r : ℝ) (p q p' q' : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    IsCollisionStep r p q p' q' dt ↔ 0 < dt ∧ InFirstOctant p ∧ (∀ i, p i = 0 → 0 < q i) ∧
      (∀ t ∈ Set.Ioo 0 dt, InStrictFirstOctant (p + t • q)) ∧ p' = p + dt • q ∧
      HasContact p' ∧ HasNoTripleContact p' ∧
      ((p' 0 = 0 ∧ p' 1 ≠ 0 ∧ p' 2 ≠ 0 ∧ q' = collisionOp r .a q) ∨
        (p' 0 ≠ 0 ∧ p' 1 = 0 ∧ p' 2 ≠ 0 ∧ q' = collisionOp r .b q) ∨
        (p' 0 ≠ 0 ∧ p' 1 ≠ 0 ∧ p' 2 = 0 ∧ q' = collisionOp r .c q) ∨
        (p' 0 = 0 ∧ p' 1 ≠ 0 ∧ p' 2 = 0 ∧ q' = collisionOp r .a (collisionOp r .c q))) := by
  exact Iff.rfl
/-- Post-collision positions in `IsCollisionStep` lie in the closed first octant. -/
theorem IsCollisionStep.inFirstOctant_right {r : ℝ} {p q p' q' : EuclideanSpace ℝ (Fin 3)}
    {dt : ℝ} (h : IsCollisionStep r p q p' q' dt) : InFirstOctant p' := by
  rcases h with ⟨hdt, hp, _, hIoo, hp', _⟩
  intro i; by_contra hlt; push Not at hlt
  have hpi : p' i = p i + dt * q i := by simp [hp']
  have hmid : 0 < p i + (dt / 2) * q i := hIoo (dt / 2) ⟨half_pos hdt, half_lt_self hdt⟩ i
  have hneg : 0 < -q i := neg_pos.mpr (by nlinarith)
  set t := (dt * (-q i) + (p i + dt * q i) / 2) / (-q i)
  have hp0 := hp i
  have hpos : 0 < p i + t * q i :=
    hIoo t ⟨div_pos (by linarith) hneg, (div_lt_iff₀ hneg).mpr (by linarith)⟩ i
  have ht_mul : t * (-q i) = dt * (-q i) + (p i + dt * q i) / 2 := div_mul_cancel₀ _ hneg.ne'
  linarith
/-- Any contacting coordinate `p' i = 0` at the end of a `IsCollisionStep` started
positive (`0 < p i`), had negative velocity (`q i < 0`), and hit at `dt = -p i / q i`. -/
theorem IsCollisionStep.pos_neg_dt_of_eq_zero {r : ℝ} {p q p' q' : EuclideanSpace ℝ (Fin 3)}
    {dt : ℝ} (h : IsCollisionStep r p q p' q' dt) {i : Fin 3} (hpi' : p' i = 0) :
    0 < p i ∧ q i < 0 ∧ dt = -p i / q i := by
  rcases h with ⟨hdt, hp, hq_out, _, hp', _⟩
  have heq : p i + dt * q i = 0 := by
    simpa [hpi'] using (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hp').symm
  have hpi_ne : p i ≠ 0 := by
    intro h0; have hqpos := hq_out i h0; have hpos : 0 < p i + dt * q i := by nlinarith
    linarith
  have hpi_pos : 0 < p i := lt_of_le_of_ne (hp i) hpi_ne.symm
  have hqi_neg : q i < 0 := by nlinarith
  exact ⟨hpi_pos, hqi_neg, (eq_div_iff hqi_neg.ne).mpr (by linarith)⟩
/-- Single-pair binary collision step of type `ct` and duration `dt` from `(p, q)` to
`(p', q')`. -/
def IsBinaryCollisionStep (r : ℝ) (ct : CollisionType)
    (p q p' q' : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) : Prop :=
  0 < dt ∧ InFirstOctant p ∧ (∀ i, p i = 0 → 0 < q i) ∧
  (∀ t ∈ Set.Ioo 0 dt, InStrictFirstOctant (p + t • q)) ∧ p' = p + dt • q ∧
  p' ct.pairIndex = 0 ∧ (∀ j ≠ ct.pairIndex, 0 < p' j) ∧ q' = collisionOp r ct q
/-- A binary collision step is a well-posed collision step. -/
theorem IsBinaryCollisionStep.isCollisionStep {r : ℝ} {ct : CollisionType}
    {p q p' q' : EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (h : IsBinaryCollisionStep r ct p q p' q' dt) : IsCollisionStep r p q p' q' dt := by
  rcases h with ⟨hdt, hp, hq_out, hIoo, hp', hzero, hpos, hq'⟩
  refine ⟨hdt, hp, hq_out, hIoo, hp', ⟨ct.pairIndex, hzero⟩, ?_, ?_⟩
  · cases ct
    · exact ⟨fun ⟨_, h1⟩ ↦ (hpos 1 (by decide)).ne' h1, fun ⟨h1, _⟩ ↦ (hpos 1 (by decide)).ne' h1⟩
    · exact ⟨fun ⟨h0, _⟩ ↦ (hpos 0 (by decide)).ne' h0, fun ⟨_, h2⟩ ↦ (hpos 2 (by decide)).ne' h2⟩
    · exact ⟨fun ⟨_, h1⟩ ↦ (hpos 1 (by decide)).ne' h1, fun ⟨h1, _⟩ ↦ (hpos 1 (by decide)).ne' h1⟩
  · cases ct
    · exact Or.inl ⟨hzero, (hpos 1 (by decide)).ne', (hpos 2 (by decide)).ne', hq'⟩
    · exact Or.inr <| Or.inl ⟨(hpos 0 (by decide)).ne', hzero, (hpos 2 (by decide)).ne', hq'⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨(hpos 0 (by decide)).ne',
        (hpos 1 (by decide)).ne', hzero, hq'⟩
/-- Explicit algebraic characterization of `IsBinaryCollisionStep`. -/
theorem isBinaryCollisionStep_iff (r : ℝ) (ct : CollisionType)
    (p q p' q' : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    IsBinaryCollisionStep r ct p q p' q' dt ↔
      InFirstOctant p ∧ (∀ i, p i = 0 → 0 < q i) ∧
      0 < p ct.pairIndex ∧ q ct.pairIndex < 0 ∧ dt = -p ct.pairIndex / q ct.pairIndex ∧
      p' = p + dt • q ∧ (∀ j ≠ ct.pairIndex, 0 < p' j) ∧ q' = collisionOp r ct q := by
  constructor
  · intro h; obtain ⟨hpi_pos, hqi_neg, hdt_eq⟩ :=
      h.isCollisionStep.pos_neg_dt_of_eq_zero h.2.2.2.2.2.1
    rcases h with ⟨_, hp, hq_out, _, hp', _, hpos, hq'⟩
    exact ⟨hp, hq_out, hpi_pos, hqi_neg, hdt_eq, hp', hpos, hq'⟩
  · rintro ⟨hp, hq_out, hpi_pos, hqi_neg, hdt_eq, hp', hpos, hq'⟩
    have hdt_pos : 0 < dt := hdt_eq ▸ div_pos_of_neg_of_neg (neg_neg_of_pos hpi_pos) hqi_neg
    have hzero : p' ct.pairIndex = 0 := by
      simp only [hp', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdt_eq]
      have hne : q ct.pairIndex ≠ 0 := hqi_neg.ne; field_simp; ring
    refine ⟨hdt_pos, hp, hq_out, ?_, hp', hzero, hpos, hq'⟩
    intro t ⟨ht0, htdt⟩ i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : i = ct.pairIndex
    · subst hi; have hmul := mul_lt_mul_of_neg_right htdt hqi_neg
      have hdt_mul : dt * q ct.pairIndex = -p ct.pairIndex := by
        rw [hdt_eq, div_mul_cancel₀ _ hqi_neg.ne]
      linarith
    · have hp'i : p' i = p i + dt * q i := by simp [hp']
      have hconv : p i + t * q i = (1 - t / dt) * p i + (t / dt) * (p i + dt * q i) := by
        field_simp [hdt_pos.ne']; ring
      have h1 : 0 ≤ (1 - t / dt) * p i :=
        mul_nonneg (sub_nonneg.mpr ((div_lt_one hdt_pos).mpr htdt).le) (hp i)
      have h2 : 0 < (t / dt) * (p i + dt * q i) :=
        mul_pos (div_pos ht0 hdt_pos) (hp'i ▸ hpos i hi)
      linarith
/-- Infinite well-posed collision trajectory starting from a non-triple contact configuration. -/
def IsInfiniteCollisionTrajectory (r : ℝ) (p q : ℕ → EuclideanSpace ℝ (Fin 3))
    (dt : ℕ → ℝ) : Prop :=
  HasContact (p 0) ∧ HasNoTripleContact (p 0) ∧
  ∀ k, IsCollisionStep r (p k) (q k) (p (k + 1)) (q (k + 1)) (dt k)
theorem isInfiniteCollisionTrajectory_def (r : ℝ) (p q : ℕ → EuclideanSpace ℝ (Fin 3))
    (dt : ℕ → ℝ) : IsInfiniteCollisionTrajectory r p q dt ↔
      HasContact (p 0) ∧ HasNoTripleContact (p 0) ∧
      ∀ k, IsCollisionStep r (p k) (q k) (p (k + 1)) (q (k + 1)) (dt k) := by exact Iff.rfl
/-- Every position along an infinite collision trajectory lies in the closed first octant. -/
theorem IsInfiniteCollisionTrajectory.inFirstOctant {r : ℝ}
    {p q : ℕ → EuclideanSpace ℝ (Fin 3)} {dt : ℕ → ℝ}
    (h : IsInfiniteCollisionTrajectory r p q dt) (k : ℕ) : InFirstOctant (p k) := by
  cases k with | zero => exact (h.2.2 0).2.1 | succ k => exact (h.2.2 k).inFirstOctant_right
/-- Inelastic collapse occurs when an infinite collision trajectory has summable time steps. -/
def HasInelasticCollapse (r : ℝ) (p q : ℕ → EuclideanSpace ℝ (Fin 3)) (dt : ℕ → ℝ) : Prop :=
  IsInfiniteCollisionTrajectory r p q dt ∧ Summable dt
theorem hasInelasticCollapse_def (r : ℝ) (p q : ℕ → EuclideanSpace ℝ (Fin 3)) (dt : ℕ → ℝ) :
    HasInelasticCollapse r p q dt ↔
      IsInfiniteCollisionTrajectory r p q dt ∧ Summable dt := by exact Iff.rfl
/-- An infinite trajectory generates `seq : ℕ → CollisionType` if matching steps advance the
pattern index by `1` on binary steps (`p (k + 1) (seq (idx k)).pairIndex = 0`) and by `2` on
simultaneous `ac` steps (allowing `a, c` or `c, a`). -/
def GeneratesCollisionPattern (r : ℝ) (p q : ℕ → EuclideanSpace ℝ (Fin 3))
    (dt : ℕ → ℝ) (seq : ℕ → CollisionType) : Prop :=
  IsInfiniteCollisionTrajectory r p q dt ∧ ∃ idx : ℕ → ℕ, idx 0 = 0 ∧ ∀ k,
    (¬ (p (k + 1) 0 = 0 ∧ p (k + 1) 2 = 0) →
      p (k + 1) (seq (idx k)).pairIndex = 0 ∧ idx (k + 1) = idx k + 1) ∧
    (p (k + 1) 0 = 0 ∧ p (k + 1) 2 = 0 →
      ((seq (idx k) = .a ∧ seq (idx k + 1) = .c) ∨
        (seq (idx k) = .c ∧ seq (idx k + 1) = .a)) ∧ idx (k + 1) = idx k + 2)
theorem generatesCollisionPattern_def (r : ℝ) (p q : ℕ → EuclideanSpace ℝ (Fin 3))
    (dt : ℕ → ℝ) (seq : ℕ → CollisionType) : GeneratesCollisionPattern r p q dt seq ↔
      IsInfiniteCollisionTrajectory r p q dt ∧ ∃ idx : ℕ → ℕ, idx 0 = 0 ∧ ∀ k,
        (¬ (p (k + 1) 0 = 0 ∧ p (k + 1) 2 = 0) →
          p (k + 1) (seq (idx k)).pairIndex = 0 ∧ idx (k + 1) = idx k + 1) ∧
        (p (k + 1) 0 = 0 ∧ p (k + 1) 2 = 0 →
          ((seq (idx k) = .a ∧ seq (idx k + 1) = .c) ∨
            (seq (idx k) = .c ∧ seq (idx k + 1) = .a)) ∧ idx (k + 1) = idx k + 2) := by
              exact Iff.rfl
/-- If every step `k` is a binary collision of type `seq k`, the trajectory generates `seq`. -/
theorem generatesCollisionPattern_of_binary {r : ℝ} {p q : ℕ → EuclideanSpace ℝ (Fin 3)}
    {dt : ℕ → ℝ} {seq : ℕ → CollisionType}
    (hp₀ : HasContact (p 0)) (hnt₀ : HasNoTripleContact (p 0))
    (hstep : ∀ k, IsBinaryCollisionStep r (seq k) (p k) (q k) (p (k + 1)) (q (k + 1)) (dt k)) :
    GeneratesCollisionPattern r p q dt seq := by
  refine ⟨⟨hp₀, hnt₀, fun k ↦ (hstep k).isCollisionStep⟩, id, rfl, fun k ↦ ?_⟩
  have hk := hstep k; have hpos := hk.2.2.2.2.2.2.1
  have hnot_ac : ¬ (p (k + 1) 0 = 0 ∧ p (k + 1) 2 = 0) := by
    rintro ⟨h0, h2⟩; cases hseq : seq k
    · exact (hpos 2 (by simp [hseq])).ne' h2
    · exact (hpos 0 (by simp [hseq])).ne' h0
    · exact (hpos 0 (by simp [hseq])).ne' h0
  exact ⟨fun _ ↦ ⟨hk.2.2.2.2.2.1, rfl⟩, fun hac ↦ False.elim (hnot_ac hac)⟩
/-- A collision sequence `seq` is eventually periodic with period `L > 0` from index `i₀`. -/
def IsEventuallyPeriodicPattern (seq : ℕ → CollisionType) (L i₀ : ℕ) : Prop :=
  0 < L ∧ ∀ i ≥ i₀, seq (i + L) = seq i
theorem isEventuallyPeriodicPattern_def (seq : ℕ → CollisionType) (L i₀ : ℕ) :
    IsEventuallyPeriodicPattern seq L i₀ ↔ 0 < L ∧ ∀ i ≥ i₀, seq (i + L) = seq i := by
      exact Iff.rfl

/-! ### Scaling invariance -/

section Scaling

private theorem collisionOp_smul_eq {r β : ℝ} {q q' : EuclideanSpace ℝ (Fin 3)}
    (ct : CollisionType) (h : q' = collisionOp r ct q) :
    β • q' = collisionOp r ct (β • q) := by rw [h, map_smul]
private theorem hasNoTripleContact_smul {α : ℝ} (hα : α ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hnt : HasNoTripleContact p) : HasNoTripleContact (α • p) := by
  rcases hnt with ⟨h01, h12⟩; refine ⟨?_, ?_⟩ <;> intro ⟨ha, hb⟩
  · exact h01 ⟨(mul_eq_zero.mp ha).resolve_left hα, (mul_eq_zero.mp hb).resolve_left hα⟩
  · exact h12 ⟨(mul_eq_zero.mp ha).resolve_left hα, (mul_eq_zero.mp hb).resolve_left hα⟩
/-- Scaling invariance of `IsCollisionStep`: rescaling `p` by `α > 0` and `q` by
`β > 0` rescales the collision time by `α / β`. -/
theorem IsCollisionStep.smul {r α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p q p' q' : EuclideanSpace ℝ (Fin 3)} {dt : ℝ} (h : IsCollisionStep r p q p' q' dt) :
    IsCollisionStep r (α • p) (β • q) (α • p') (β • q') ((α / β) * dt) := by
  rcases h with ⟨hdt, hp, hq_out, hIoo, hp', hcon, hnt, hcases⟩
  refine ⟨mul_pos (div_pos hα hβ) hdt, fun i ↦ mul_nonneg hα.le (hp i),
    fun i hi ↦ mul_pos hβ (hq_out i ((mul_eq_zero.mp hi).resolve_left hα.ne')), ?_, ?_,
    ⟨hcon.choose, by simp [hcon.choose_spec]⟩, hasNoTripleContact_smul hα.ne' hnt, ?_⟩
  · intro t ⟨ht0, htdt⟩ i
    have hsdt : (β / α) * t < dt :=
      (mul_lt_mul_of_pos_left htdt (div_pos hβ hα)).trans_eq (by field_simp [hα.ne', hβ.ne'])
    have heq : (α • p + t • (β • q)) i = α * (p + ((β / α) * t) • q) i := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hα.ne']
    rw [heq]; exact mul_pos hα (hIoo ((β / α) * t) ⟨mul_pos (div_pos hβ hα) ht0, hsdt⟩ i)
  · ext i; simp only [hp', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hβ.ne']
  · have hz : ∀ i : Fin 3, (α • p') i = 0 ↔ p' i = 0 := fun i ↦ by simp [hα.ne']
    rcases hcases with ⟨h0, h1, h2, hq'⟩ | ⟨h0, h1, h2, hq'⟩ |
        ⟨h0, h1, h2, hq'⟩ | ⟨h0, h1, h2, hq'⟩
    · exact Or.inl ⟨(hz 0).mpr h0, mt (hz 1).mp h1, mt (hz 2).mp h2, collisionOp_smul_eq .a hq'⟩
    · exact Or.inr <| Or.inl
        ⟨mt (hz 0).mp h0, (hz 1).mpr h1, mt (hz 2).mp h2, collisionOp_smul_eq .b hq'⟩
    · exact Or.inr <| Or.inr <| Or.inl
        ⟨mt (hz 0).mp h0, mt (hz 1).mp h1, (hz 2).mpr h2, collisionOp_smul_eq .c hq'⟩
    · exact Or.inr <| Or.inr <| Or.inr
        ⟨(hz 0).mpr h0, mt (hz 1).mp h1, (hz 2).mpr h2, by rw [hq', map_smul, map_smul]⟩
/-- Equivalence form of scaling invariance for `IsCollisionStep`. -/
theorem isCollisionStep_smul_iff {r α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (p q p' q' : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    IsCollisionStep r (α • p) (β • q) (α • p') (β • q') ((α / β) * dt) ↔
      IsCollisionStep r p q p' q' dt := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hα hβ⟩
  have hinv := h.smul (inv_pos.mpr hα) (inv_pos.mpr hβ)
  have hdt : (α⁻¹ / β⁻¹) * ((α / β) * dt) = dt := by field_simp [hα.ne', hβ.ne']
  simpa only [smul_smul, inv_mul_cancel₀ hα.ne', inv_mul_cancel₀ hβ.ne', one_smul, hdt] using hinv
/-- Scaling invariance of `IsBinaryCollisionStep`. -/
theorem IsBinaryCollisionStep.smul {r α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ct : CollisionType)
    {p q p' q' : EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (h : IsBinaryCollisionStep r ct p q p' q' dt) :
    IsBinaryCollisionStep r ct (α • p) (β • q) (α • p') (β • q') ((α / β) * dt) := by
  rcases h.isCollisionStep.smul hα hβ with ⟨hdt, hp, hq_out, hIoo, hp', _⟩
  exact ⟨hdt, hp, hq_out, hIoo, hp', by simp [h.2.2.2.2.2.1],
    fun j hj ↦ mul_pos hα (h.2.2.2.2.2.2.1 j hj), collisionOp_smul_eq ct h.2.2.2.2.2.2.2⟩
/-- Equivalence form of scaling invariance for `IsBinaryCollisionStep`. -/
theorem isBinaryCollisionStep_smul_iff {r α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ct : CollisionType)
    (p q p' q' : EuclideanSpace ℝ (Fin 3)) (dt : ℝ) :
    IsBinaryCollisionStep r ct (α • p) (β • q) (α • p') (β • q') ((α / β) * dt) ↔
      IsBinaryCollisionStep r ct p q p' q' dt := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hα hβ ct⟩
  have hinv := h.smul (inv_pos.mpr hα) (inv_pos.mpr hβ) ct
  have hdt : (α⁻¹ / β⁻¹) * ((α / β) * dt) = dt := by field_simp [hα.ne', hβ.ne']
  simpa only [smul_smul, inv_mul_cancel₀ hα.ne', inv_mul_cancel₀ hβ.ne', one_smul, hdt] using hinv
/-- Scaling invariance of `IsInfiniteCollisionTrajectory`. -/
theorem IsInfiniteCollisionTrajectory.smul {r α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p q : ℕ → EuclideanSpace ℝ (Fin 3)} {dt : ℕ → ℝ}
    (h : IsInfiniteCollisionTrajectory r p q dt) :
    IsInfiniteCollisionTrajectory r (fun k ↦ α • p k) (fun k ↦ β • q k)
      (fun k ↦ (α / β) * dt k) :=
  ⟨⟨h.1.choose, by simp [h.1.choose_spec]⟩, hasNoTripleContact_smul hα.ne' h.2.1,
    fun k ↦ (h.2.2 k).smul hα hβ⟩
/-- Scaling invariance of `HasInelasticCollapse`. -/
theorem HasInelasticCollapse.smul {r α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p q : ℕ → EuclideanSpace ℝ (Fin 3)} {dt : ℕ → ℝ} (h : HasInelasticCollapse r p q dt) :
    HasInelasticCollapse r (fun k ↦ α • p k) (fun k ↦ β • q k) (fun k ↦ (α / β) * dt k) :=
  ⟨h.1.smul hα hβ, h.2.mul_left (α / β)⟩
/-- Preservation of consecutive collision time ratios under positive rescalings. -/
theorem div_smul_collisionTime_eq {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (dt : ℕ → ℝ) (k : ℕ) :
    ((α / β) * dt (k + 1)) / ((α / β) * dt k) = dt (k + 1) / dt k :=
  mul_div_mul_left (dt (k + 1)) (dt k) (div_ne_zero hα hβ)
/-- Scaling invariance of `GeneratesCollisionPattern`. -/
theorem GeneratesCollisionPattern.smul {r α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p q : ℕ → EuclideanSpace ℝ (Fin 3)} {dt : ℕ → ℝ} {seq : ℕ → CollisionType}
    (h : GeneratesCollisionPattern r p q dt seq) :
    GeneratesCollisionPattern r (fun k ↦ α • p k) (fun k ↦ β • q k)
      (fun k ↦ (α / β) * dt k) seq := by
  rcases h with ⟨htraj, idx, h0, hstep⟩
  refine ⟨htraj.smul hα hβ, idx, h0, fun k ↦ ?_⟩
  have heq : ∀ i : Fin 3, (α • p (k + 1)) i = 0 ↔ p (k + 1) i = 0 := fun i ↦ by simp [hα.ne']
  constructor
  · intro hnot; have hk := (hstep k).1 fun ⟨h0', h2'⟩ ↦ hnot ⟨(heq 0).mpr h0', (heq 2).mpr h2'⟩
    exact ⟨(heq _).mpr hk.1, hk.2⟩
  · intro hboth; exact (hstep k).2 ⟨(heq 0).mp hboth.1, (heq 2).mp hboth.2⟩

end Scaling

end CollisionDynamics

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsOrderedParticles`,
`IsStrictlySeparated`, `InFirstOctant`, `InStrictFirstOctant`,
`HasNoTripleContact`, and `HasContact`. -/
theorem exists_ordering_and_octant_witnesses :
    ((∃ x : Fin 4 → ℝ, IsStrictlySeparated x ∧ IsOrderedParticles x) ∧
      (∃ x : Fin 4 → ℝ, IsOrderedParticles x ∧ ¬ IsStrictlySeparated x) ∧
      (∃ x : Fin 4 → ℝ, ¬ IsOrderedParticles x)) ∧
    ((∃ p : EuclideanSpace ℝ (Fin 3),
        InStrictFirstOctant p ∧ InFirstOctant p ∧ HasNoTripleContact p ∧ ¬ HasContact p) ∧
      (∃ p : EuclideanSpace ℝ (Fin 3),
        InFirstOctant p ∧ ¬ InStrictFirstOctant p ∧ HasNoTripleContact p ∧ HasContact p) ∧
      (∃ p : EuclideanSpace ℝ (Fin 3), ¬ InFirstOctant p) ∧
      (∃ p : EuclideanSpace ℝ (Fin 3), ¬ HasNoTripleContact p)) :=
  ⟨⟨⟨![0, 1, 2, 3], by simp [isStrictlySeparated_iff]; norm_num,
      by simp [isOrderedParticles_iff]; norm_num⟩,
    ⟨![0, 0, 1, 2], by simp [isOrderedParticles_iff], by simp [isStrictlySeparated_iff]⟩,
    ⟨![1, 0, 2, 3], by simp [isOrderedParticles_iff]⟩⟩,
  ⟨⟨!₂[1, 2, 3], by simp [inStrictFirstOctant_iff, inFirstOctant_iff,
      hasNoTripleContact_iff, hasContact_iff]⟩,
    ⟨!₂[0, 1, 0], by simp [inStrictFirstOctant_iff, inFirstOctant_iff,
      hasNoTripleContact_iff, hasContact_iff]⟩,
    ⟨!₂[-1, 1, 2], by simp [inFirstOctant_iff]⟩, ⟨!₂[0, 0, 1], by simp [hasNoTripleContact_iff]⟩⟩⟩

/-- Positive binary, positive simultaneous-`ac`, and negative witnesses for
`IsBinaryCollisionStep` and `IsCollisionStep`. -/
theorem exists_collisionStep_witnesses :
    (∃ ct p q p' q' dt, IsBinaryCollisionStep (1 / 2) ct p q p' q' dt ∧
      IsCollisionStep (1 / 2) p q p' q' dt) ∧
    (∃ p q p' q' dt, IsCollisionStep (1 / 2) p q p' q' dt ∧
      ∀ ct, ¬ IsBinaryCollisionStep (1 / 2) ct p q p' q' dt) ∧
    (∃ p q p' q' dt, ¬ IsCollisionStep (1 / 2) p q p' q' dt) := by
  have hb : IsBinaryCollisionStep (1 / 2) .b !₂[0, 1, 1] !₂[1, -1, 1] !₂[1, 0, 2]
      (collisionOp (1 / 2) .b !₂[1, -1, 1]) 1 := by
    rw [isBinaryCollisionStep_iff]
    exact ⟨by simp, fun i hi ↦ by fin_cases i <;> simp at hi ⊢, by simp, by norm_num,
      by norm_num, by ext i; fin_cases i <;> simp; norm_num,
      fun j hj ↦ by fin_cases j <;> simp at hj ⊢, rfl⟩
  refine ⟨⟨.b, !₂[0, 1, 1], !₂[1, -1, 1], !₂[1, 0, 2],
      collisionOp (1 / 2) .b !₂[1, -1, 1], 1, hb, hb.isCollisionStep⟩,
    ⟨!₂[1, 1, 1], !₂[-1, 1, -1], !₂[0, 2, 0],
      collisionOp (1 / 2) .a (collisionOp (1 / 2) .c !₂[-1, 1, -1]), 1, ?_, ?_⟩,
    ⟨!₂[1, 1, 1], !₂[0, 0, 0], !₂[1, 1, 1], !₂[0, 0, 0], 0, fun h ↦ by linarith [h.1]⟩⟩
  · exact ⟨one_pos, by simp, fun i hi ↦ by fin_cases i <;> simp at hi,
      fun t ⟨ht0, ht1⟩ i ↦ by fin_cases i <;> simp <;> linarith,
      by ext i; fin_cases i <;> simp; norm_num, by simp [hasContact_iff],
      by simp [hasNoTripleContact_iff], Or.inr <| Or.inr <| Or.inr ⟨by simp, by norm_num,
      by simp, rfl⟩⟩
  · intro ct hct; have hpos := hct.2.2.2.2.2.2.1; cases ct
    · exact (hpos 2 (by decide)).ne' (by simp)
    · have h1 : (!₂[0, 2, 0] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := hct.2.2.2.2.2.1; norm_num at h1
    · exact (hpos 0 (by decide)).ne' (by simp)

private noncomputable def cQ2 (k : ℕ) : ℝ :=
  if Even k then (2 : ℝ) / 5 + (3 / 5) * ((1 : ℝ) / 3) ^ k
  else (2 : ℝ) / 5 + (1 / 5) * ((1 : ℝ) / 3) ^ k
private noncomputable def cP2 : ℕ → ℝ
  | 0 => 1 | k + 1 => cP2 k + ((3 : ℝ) / 5) ^ k * cQ2 k
private noncomputable def cP (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  if Even k then !₂[0, ((1 : ℝ) / 5) ^ k, cP2 k] else !₂[((1 : ℝ) / 5) ^ k, 0, cP2 k]
private noncomputable def cQ (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  if Even k then !₂[((1 : ℝ) / 5) * ((1 : ℝ) / 3) ^ k, -(((1 : ℝ) / 3) ^ k), cQ2 k]
  else !₂[-(((1 : ℝ) / 3) ^ k), ((1 : ℝ) / 5) * ((1 : ℝ) / 3) ^ k, cQ2 k]
private def cSeq (k : ℕ) : CollisionType := if Even k then .b else .a

private theorem one_le_cP2 (k : ℕ) : 1 ≤ cP2 k := by
  induction k with
  | zero => simp [cP2]
  | succ k ih =>
    have hq : 0 < cQ2 k := by
      by_cases hk : Even k <;> [simp only [cQ2, hk, ↓reduceIte];
        simp only [cQ2, hk, ↓reduceIte]] <;> positivity
    have hstep : 0 ≤ ((3 : ℝ) / 5) ^ k * cQ2 k := mul_nonneg (by positivity) hq.le
    simp only [cP2]; linarith

private theorem collapse_step (k : ℕ) :
    IsBinaryCollisionStep ((1 : ℝ) / 15) (cSeq k) (cP k) (cQ k) (cP (k + 1)) (cQ (k + 1))
      (((3 : ℝ) / 5) ^ k) := by
  rw [isBinaryCollisionStep_iff]
  have hp2_pos : 0 < cP2 k := lt_of_lt_of_le one_pos (one_le_cP2 k)
  have hp2_succ : 0 < cP2 (k + 1) := lt_of_lt_of_le one_pos (one_le_cP2 (k + 1))
  have h0 : ((3 : ℝ) / 5) ^ k * ((3 ^ k : ℝ)⁻¹) = (5 ^ k : ℝ)⁻¹ := by
    rw [← inv_pow, ← inv_pow, ← mul_pow]; norm_num
  have h1 : (5 ^ k : ℝ)⁻¹ * 5⁻¹ = ((3 : ℝ) / 5) ^ k * (5⁻¹ * (3 ^ k : ℝ)⁻¹) := by
    linear_combination -5⁻¹ * h0
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
    refine ⟨by simp [cP, hk, inFirstOctant_iff, hp2_pos.le],
      fun i hi ↦ by fin_cases i <;> simp [cP, cQ, hk, hp2_pos.ne'] at hi ⊢,
      by simp [cSeq, cP, hk], by simp [cSeq, cQ, hk], ?_,
      by ext i; fin_cases i <;> simp [cP, cQ, cP2, hk, hk1, pow_succ, h0, h1],
      fun j hj ↦ by fin_cases j <;> simp [cSeq, cP, hk, hk1, hp2_succ] at hj ⊢,
      by ext i; fin_cases i <;> simp [cSeq, cQ, cQ2, hk, hk1, pow_succ] <;> ring⟩
    simp only [cSeq, cP, cQ, hk, ↓reduceIte, CollisionType.pairIndex_b, PiLp.toLp_apply,
      cons_val_one, cons_val_zero]; rw [neg_div_neg_eq, ← div_pow]; norm_num
  · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
    refine ⟨by simp [cP, hk, inFirstOctant_iff, hp2_pos.le],
      fun i hi ↦ by fin_cases i <;> simp [cP, cQ, hk, hp2_pos.ne'] at hi ⊢,
      by simp [cSeq, cP, hk], by simp [cSeq, cQ, hk], ?_,
      by ext i; fin_cases i <;> simp [cP, cQ, cP2, hk, hk1, pow_succ, h0, h1],
      fun j hj ↦ by fin_cases j <;> simp [cSeq, cP, hk, hk1, hp2_succ] at hj ⊢,
      by ext i; fin_cases i <;> simp [cSeq, cQ, cQ2, hk, hk1, pow_succ] <;> ring⟩
    simp only [cSeq, cP, cQ, hk, ↓reduceIte, CollisionType.pairIndex_a, PiLp.toLp_apply,
      cons_val_zero]; rw [neg_div_neg_eq, ← div_pow]; norm_num

/-- Explicit positive and negative witnesses for `IsInfiniteCollisionTrajectory`,
`HasInelasticCollapse`, `GeneratesCollisionPattern`, and
`IsEventuallyPeriodicPattern`. -/
theorem exists_collapse_and_pattern_witnesses :
    (∃ r p q dt seq, 0 < r ∧ r < 1 ∧ IsInfiniteCollisionTrajectory r p q dt ∧
      HasInelasticCollapse r p q dt ∧ GeneratesCollisionPattern r p q dt seq ∧
      IsEventuallyPeriodicPattern seq 2 0) ∧
    (∃ r p q dt, ¬ IsInfiniteCollisionTrajectory r p q dt ∧ ¬ HasInelasticCollapse r p q dt) ∧
    (∃ r p q dt seq, IsInfiniteCollisionTrajectory r p q dt ∧
      ¬ GeneratesCollisionPattern r p q dt seq) ∧
    (∃ seq, ∀ L i₀, ¬ IsEventuallyPeriodicPattern seq L i₀) := by
  let dt : ℕ → ℝ := fun k ↦ ((3 : ℝ) / 5) ^ k
  have hpat : GeneratesCollisionPattern ((1 : ℝ) / 15) cP cQ dt cSeq :=
    generatesCollisionPattern_of_binary ⟨0, by simp [cP]⟩
      (by simp [cP, hasNoTripleContact_iff]) collapse_step
  have htraj := hpat.1
  refine ⟨⟨1 / 15, cP, cQ, dt, cSeq, by norm_num, by norm_num, htraj,
      ⟨htraj, summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩, hpat,
      ⟨two_pos, fun i _ ↦ by simp [cSeq, Nat.even_add]⟩⟩,
    ⟨1 / 2, fun _ ↦ !₂[1, 1, 1], fun _ ↦ 0, fun _ ↦ 1,
      fun h ↦ by simp [isInfiniteCollisionTrajectory_def, hasContact_iff] at h,
      fun h ↦ by simp [hasInelasticCollapse_def, isInfiniteCollisionTrajectory_def,
        hasContact_iff] at h⟩,
    ⟨1 / 15, cP, cQ, dt, fun _ ↦ .c, htraj, ?_⟩,
    ⟨fun n ↦ if Nat.sqrt n * Nat.sqrt n = n then .a else .b, ?_⟩⟩
  · rintro ⟨_, idx, _, hidx⟩; have hk0 := (hidx 0).1 (by simp [cP])
    have hp1 : cP 1 2 = 0 := by simpa using hk0.1
    linarith [one_le_cP2 1, show cP 1 2 = cP2 1 by simp [cP]]
  · intro L i₀ ⟨hL, hper'⟩; set m := max i₀ L + 1
    have hge : i₀ ≤ m * m :=
      (le_trans (le_max_left i₀ L) (Nat.le_succ _)).trans (Nat.le_mul_self m)
    have hnot : Nat.sqrt (m * m + L) * Nat.sqrt (m * m + L) ≠ m * m + L := by
      intro heq; set s := Nat.sqrt (m * m + L); have h1 : m * m < s * s := by omega
      have h2 : s * s < (m + 1) * (m + 1) := by
        have hm : L < m := lt_of_le_of_lt (le_max_right i₀ L) (Nat.lt_succ_self _); linarith
      have hms : m < s := by
        by_contra hle; exact absurd (Nat.mul_le_mul (not_lt.mp hle) (not_lt.mp hle)) h1.not_ge
      exact absurd (Nat.mul_le_mul hms hms) h2.not_ge
    have heq := hper' (m * m) hge; simp only [Nat.sqrt_eq, ↓reduceIte, hnot] at heq
    exact CollisionType.noConfusion heq

end Witnesses

end Papers.arxiv_2411_10324
