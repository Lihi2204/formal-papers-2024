module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Properties of some dynamical systems for three collapsing inelastic particles",
   arXiv:2403.16905, https://arxiv.org/abs/2403.16905, DOI:
   https://doi.org/10.1016/j.physd.2024.134477. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16905.BinaryCollisionLaw

/-!
# Complete One-Collision Mapping for Three Hard Spheres

This module formalizes the relative-coordinate collision-frame state space and the complete
one-collision mapping $\mathfrak{C}$ for three unit-diameter inelastic hard spheres in
$\mathbb{R}^{\mathrm{dim}}$ from Section 2.2 of Théophile Dolmaire and Juan J. L. Velázquez,
*Properties of some dynamical systems for three collapsing inelastic particles*
(`arXiv:2403.16905v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16905.CollisionFrameState`,
  `Papers.arxiv_2403_16905.swapParticles`,
  `Papers.arxiv_2403_16905.IsAdmissibleCollisionState`,
  `Papers.arxiv_2403_16905.IsWeaklyAdmissibleCollisionState`,
  `Papers.arxiv_2403_16905.exampleAdmissibleCollisionState`: relative-coordinate phase space on
  `S^{dim-1} × ℝ^dim × ℝ × S^{dim-1} × ℝ^dim`, external-particle relabelling involution,
  admissibility predicates, and a concrete planar state with nonzero tangential velocities.
* `Papers.arxiv_2403_16905.completeCollisionMap`: the sphere-preserving complete one-collision
  mapping `Cc`, its physical derivation from three-particle free flight plus the binary collision
  law (`completeCollisionMap_derivation`), positivity preservation of the separation gap
  (`completeCollisionMap_d_pos`), and all component evolution identities.

## Source correspondence

* Section 2.2 (`\label{SSECTI02.2ParamColli}`, `Article_formel.tex:243-308`), Definition 2,
  equations `\label{EQUATSS2.2IterationSystm1}` and `\label{EQUATSS2.2CosinAngleVers1}`, and
  Remark 1: `CollisionFrameState`, `IsAdmissibleCollisionState`, `IsWeaklyAdmissibleCollisionState`,
  `nextGap`, `nextDirOne`, `nextDirTwo`, `nextVelOne`, `nextVelTwo`, `completeCollisionMap`,
  `completeCollisionMap_derivation`, `completeCollisionMap_d_pos`, and the component identities
  `completeCollisionMap_ω₁_eq`, `inner_completeCollisionMap_W₁_ω₁`,
  `tangentialPart_completeCollisionMap_W₁_eq_first`,
  `tangentialPart_completeCollisionMap_W₁_eq_second`, `completeCollisionMap_d_eq`,
  `completeCollisionMap_ω₂_eq`, `inner_completeCollisionMap_W₂_ω₂`,
  `tangentialPart_completeCollisionMap_W₂_eq_first`,
  `tangentialPart_completeCollisionMap_W₂_eq_second`,
  `inner_completeCollisionMap_ω₁_ω₂_eq_factored`, and `inner_completeCollisionMap_ω₁_ω₂`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_16905

/-! ### Collision-frame state space and complete one-collision mapping -/

/-- Relative-coordinate state `(ω₁, W₁, d, ω₂, W₂)` of a three-sphere configuration centered on
particle `0`: particle `1` lies at unit contact vector `ω₁` with relative velocity `W₁`, while
particle `2` lies at distance `1 + d` along unit direction `ω₂` with relative velocity `W₂`. -/
@[ext]
structure CollisionFrameState (dim : ℕ) where
  /-- Unit contact vector `x₁ - x₀` from particle `0` to particle `1`. -/
  ω₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin dim)) 1
  /-- Relative velocity `v₁ - v₀` of particle `1` with respect to particle `0`. -/
  W₁ : EuclideanSpace ℝ (Fin dim)
  /-- Surface-to-surface separation gap `‖x₂ - x₀‖ - 1` between particles `0` and `2`. -/
  d : ℝ
  /-- Unit direction vector `(x₂ - x₀) / ‖x₂ - x₀‖` from particle `0` to particle `2`. -/
  ω₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin dim)) 1
  /-- Relative velocity `v₂ - v₀` of particle `2` with respect to particle `0`. -/
  W₂ : EuclideanSpace ℝ (Fin dim)

section CompleteCollisionMapping

variable {dim : ℕ}

/-- The contact vector `s.ω₁` of a `CollisionFrameState` has unit Euclidean norm. -/
theorem CollisionFrameState.norm_ω₁ (s : CollisionFrameState dim) :
    ‖(s.ω₁ : EuclideanSpace ℝ (Fin dim))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp s.ω₁.2

/-- The direction vector `s.ω₂` of a `CollisionFrameState` has unit Euclidean norm. -/
theorem CollisionFrameState.norm_ω₂ (s : CollisionFrameState dim) :
    ‖(s.ω₂ : EuclideanSpace ℝ (Fin dim))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp s.ω₂.2

/-- Exchanges the labels of external particles `1` and `2` in a `CollisionFrameState`, converting
the post-impact state of a `0`–`2` collision into the initial frame of the following `0`–`1`
collision. -/
def swapParticles (s : CollisionFrameState dim) : CollisionFrameState dim :=
  ⟨s.ω₂, s.W₂, s.d, s.ω₁, s.W₁⟩

theorem swapParticles_def (s : CollisionFrameState dim) :
    swapParticles s = ⟨s.ω₂, s.W₂, s.d, s.ω₁, s.W₁⟩ := by rfl

@[simp, grind =]
theorem swapParticles_ω₁ (s : CollisionFrameState dim) : (swapParticles s).ω₁ = s.ω₂ := by rfl

@[simp, grind =]
theorem swapParticles_W₁ (s : CollisionFrameState dim) : (swapParticles s).W₁ = s.W₂ := by rfl

@[simp, grind =]
theorem swapParticles_d (s : CollisionFrameState dim) : (swapParticles s).d = s.d := by rfl

@[simp, grind =]
theorem swapParticles_ω₂ (s : CollisionFrameState dim) : (swapParticles s).ω₂ = s.ω₁ := by rfl

@[simp, grind =]
theorem swapParticles_W₂ (s : CollisionFrameState dim) : (swapParticles s).W₂ = s.W₁ := by rfl

@[simp, grind =]
theorem swapParticles_swapParticles (s : CollisionFrameState dim) :
    swapParticles (swapParticles s) = s := by rfl

/-- Strict admissibility of a collision-frame state: positive gap `0 < s.d`, separating `0`–`1`
normal velocity `0 < ⟪s.W₁, s.ω₁⟫`, approaching `0`–`2` normal velocity `⟪s.W₂, s.ω₂⟫ < 0`, and
transverse non-grazing Zhou–Kadanoff parameter `zkParam s.d s.ω₂ s.W₂ < 1`. -/
def IsAdmissibleCollisionState (s : CollisionFrameState dim) : Prop :=
  0 < s.d ∧ 0 < inner ℝ s.W₁ s.ω₁.1 ∧ inner ℝ s.W₂ s.ω₂.1 < 0 ∧
    zkParam s.d s.ω₂.1 s.W₂ < 1

theorem isAdmissibleCollisionState_def (s : CollisionFrameState dim) :
    IsAdmissibleCollisionState s =
      (0 < s.d ∧ 0 < inner ℝ s.W₁ s.ω₁.1 ∧ inner ℝ s.W₂ s.ω₂.1 < 0 ∧
        zkParam s.d s.ω₂.1 s.W₂ < 1) := by rfl

@[simp, grind =]
theorem isAdmissibleCollisionState_iff (s : CollisionFrameState dim) :
    IsAdmissibleCollisionState s ↔
      0 < s.d ∧ 0 < inner ℝ s.W₁ s.ω₁.1 ∧ inner ℝ s.W₂ s.ω₂.1 < 0 ∧
        zkParam s.d s.ω₂.1 s.W₂ < 1 := by rfl

/-- Weak admissibility of a collision-frame state, allowing grazing contact
`zkParam s.d s.ω₂ s.W₂ ≤ 1` in addition to strictly transverse impacts. -/
def IsWeaklyAdmissibleCollisionState (s : CollisionFrameState dim) : Prop :=
  0 < s.d ∧ 0 < inner ℝ s.W₁ s.ω₁.1 ∧ inner ℝ s.W₂ s.ω₂.1 < 0 ∧
    zkParam s.d s.ω₂.1 s.W₂ ≤ 1

theorem isWeaklyAdmissibleCollisionState_def (s : CollisionFrameState dim) :
    IsWeaklyAdmissibleCollisionState s =
      (0 < s.d ∧ 0 < inner ℝ s.W₁ s.ω₁.1 ∧ inner ℝ s.W₂ s.ω₂.1 < 0 ∧
        zkParam s.d s.ω₂.1 s.W₂ ≤ 1) := by rfl

@[simp, grind =]
theorem isWeaklyAdmissibleCollisionState_iff (s : CollisionFrameState dim) :
    IsWeaklyAdmissibleCollisionState s ↔
      0 < s.d ∧ 0 < inner ℝ s.W₁ s.ω₁.1 ∧ inner ℝ s.W₂ s.ω₂.1 < 0 ∧
        zkParam s.d s.ω₂.1 s.W₂ ≤ 1 := by rfl

/-- Positivity of the separation gap `s.d` for a weakly admissible state. -/
theorem IsWeaklyAdmissibleCollisionState.d_pos {s : CollisionFrameState dim}
    (hs : IsWeaklyAdmissibleCollisionState s) : 0 < s.d :=
  hs.1

/-- Separating `0`–`1` normal velocity `0 < ⟪s.W₁, s.ω₁⟫` for a weakly admissible state. -/
theorem IsWeaklyAdmissibleCollisionState.inner_one_pos {s : CollisionFrameState dim}
    (hs : IsWeaklyAdmissibleCollisionState s) : 0 < inner ℝ s.W₁ s.ω₁.1 :=
  hs.2.1

/-- Approaching `0`–`2` normal velocity `⟪s.W₂, s.ω₂⟫ < 0` for a weakly admissible state. -/
theorem IsWeaklyAdmissibleCollisionState.inner_two_neg {s : CollisionFrameState dim}
    (hs : IsWeaklyAdmissibleCollisionState s) : inner ℝ s.W₂ s.ω₂.1 < 0 :=
  hs.2.2.1

/-- Bound `zkParam s.d s.ω₂ s.W₂ ≤ 1` for a weakly admissible state. -/
theorem IsWeaklyAdmissibleCollisionState.zkParam_le_one {s : CollisionFrameState dim}
    (hs : IsWeaklyAdmissibleCollisionState s) : zkParam s.d s.ω₂.1 s.W₂ ≤ 1 :=
  hs.2.2.2

/-- Positivity of the separation gap `s.d` for a strictly admissible state. -/
theorem IsAdmissibleCollisionState.d_pos {s : CollisionFrameState dim}
    (hs : IsAdmissibleCollisionState s) : 0 < s.d :=
  hs.1

/-- Separating `0`–`1` normal velocity `0 < ⟪s.W₁, s.ω₁⟫` for a strictly admissible state. -/
theorem IsAdmissibleCollisionState.inner_one_pos {s : CollisionFrameState dim}
    (hs : IsAdmissibleCollisionState s) : 0 < inner ℝ s.W₁ s.ω₁.1 :=
  hs.2.1

/-- Approaching `0`–`2` normal velocity `⟪s.W₂, s.ω₂⟫ < 0` for a strictly admissible state. -/
theorem IsAdmissibleCollisionState.inner_two_neg {s : CollisionFrameState dim}
    (hs : IsAdmissibleCollisionState s) : inner ℝ s.W₂ s.ω₂.1 < 0 :=
  hs.2.2.1

/-- Strict bound `zkParam s.d s.ω₂ s.W₂ < 1` for a strictly admissible state. -/
theorem IsAdmissibleCollisionState.zkParam_lt_one {s : CollisionFrameState dim}
    (hs : IsAdmissibleCollisionState s) : zkParam s.d s.ω₂.1 s.W₂ < 1 :=
  hs.2.2.2

/-- Every strictly admissible collision-frame state is weakly admissible. -/
theorem IsAdmissibleCollisionState.isWeaklyAdmissible {s : CollisionFrameState dim}
    (hs : IsAdmissibleCollisionState s) : IsWeaklyAdmissibleCollisionState s :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.le⟩

/-- Concrete non-degenerate planar collision-frame state with `d = 1 / 4`, opposite horizontal
unit directions `ω₁ = (-1, 0)` and `ω₂ = (1, 0)`, and non-collinear relative velocities
`W₁ = W₂ = (-1, 1)` possessing nonzero tangential components. -/
noncomputable def exampleAdmissibleCollisionState : CollisionFrameState 2 where
  ω₁ := ⟨!₂[-1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩
  W₁ := !₂[-1, 1]
  d := 1 / 4
  ω₂ := ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩
  W₂ := !₂[-1, 1]

/-- `exampleAdmissibleCollisionState` satisfies all strict admissibility conditions, with
Zhou–Kadanoff parameter `18 / 25 < 1`. -/
theorem isAdmissibleCollisionState_exampleAdmissibleCollisionState :
    IsAdmissibleCollisionState exampleAdmissibleCollisionState := by
  rw [isAdmissibleCollisionState_iff]
  refine ⟨by norm_num [exampleAdmissibleCollisionState], ?_, ?_, ?_⟩
  · rw [exampleAdmissibleCollisionState, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  · rw [exampleAdmissibleCollisionState, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  · rw [zkParam_def, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
    simp [exampleAdmissibleCollisionState, Fin.sum_univ_two]
    norm_num

/-- Both relative velocities in `exampleAdmissibleCollisionState` have nonzero tangential
components, witnessing the non-vanishing tangential velocity regime in dimension `2`. -/
theorem tangentialPart_exampleAdmissibleCollisionState_ne_zero :
    tangentialPart exampleAdmissibleCollisionState.W₁ exampleAdmissibleCollisionState.ω₁.1 ≠ 0 ∧
      tangentialPart exampleAdmissibleCollisionState.W₂
        exampleAdmissibleCollisionState.ω₂.1 ≠ 0 := by
  constructor
  · intro h
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp [tangentialPart_def, exampleAdmissibleCollisionState, PiLp.inner_apply,
      Fin.sum_univ_two] at h1
  · intro h
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp [tangentialPart_def, exampleAdmissibleCollisionState, PiLp.inner_apply,
      Fin.sum_univ_two] at h1

/-- Post-step separation gap `d' = √(1 + 2 ⟪W₁, ω₁⟫ τ + ‖W₁‖² τ²) - 1` between particles `0` and
`1` at the moment `τ = collisionTime d ω₂ W₂` when particles `0` and `2` collide. -/
noncomputable def nextGap (d : ℝ) (ω₁ W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) : ℝ :=
  Real.sqrt (1 + 2 * inner ℝ W₁ ω₁ * collisionTime d ω₂ W₂ +
    ‖W₁‖ ^ 2 * collisionTime d ω₂ W₂ ^ 2) - 1

theorem nextGap_def (d : ℝ) (ω₁ W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    nextGap d ω₁ W₁ ω₂ W₂ =
      Real.sqrt (1 + 2 * inner ℝ W₁ ω₁ * collisionTime d ω₂ W₂ +
        ‖W₁‖ ^ 2 * collisionTime d ω₂ W₂ ^ 2) - 1 := by
  rfl

@[simp, grind =]
theorem nextGap_zero_gap (ω₁ W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    nextGap 0 ω₁ W₁ ω₂ W₂ = 0 := by
  simp [nextGap]

/-- For a unit contact vector `ω₁`, `1 + nextGap d ω₁ W₁ ω₂ W₂` equals the Euclidean distance
`‖ω₁ + collisionTime d ω₂ W₂ • W₁‖` between particles `0` and `1` at impact time `τ`. -/
theorem one_add_nextGap_eq_norm (d : ℝ) {ω₁ : EuclideanSpace ℝ (Fin dim)} (hω₁ : ‖ω₁‖ = 1)
    (W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    1 + nextGap d ω₁ W₁ ω₂ W₂ = ‖ω₁ + collisionTime d ω₂ W₂ • W₁‖ := by
  have hsq :
      1 + 2 * inner ℝ W₁ ω₁ * collisionTime d ω₂ W₂ +
          ‖W₁‖ ^ 2 * collisionTime d ω₂ W₂ ^ 2 =
        ‖ω₁ + collisionTime d ω₂ W₂ • W₁‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hω₁, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm W₁ ω₁]
    ring
  rw [nextGap_def, hsq, Real.sqrt_sq (norm_nonneg _)]
  ring

/-- Strict positivity of `nextGap` whenever `d > 0`, `0 < ⟪W₁, ω₁⟫`, `⟪W₂, ω₂⟫ < 0`, and
`zkParam d ω₂ W₂ ≤ 1`. -/
theorem nextGap_pos {d : ℝ} (hd : 0 < d) {ω₁ W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)}
    (hη₁ : 0 < inner ℝ W₁ ω₁) (hη₂ : inner ℝ W₂ ω₂ < 0) (hζ : zkParam d ω₂ W₂ ≤ 1) :
    0 < nextGap d ω₁ W₁ ω₂ W₂ := by
  rw [nextGap_def, sub_pos]
  have hτ : 0 < collisionTime d ω₂ W₂ := collisionTime_pos hd hη₂ hζ
  have hgt :
      1 < 1 + 2 * inner ℝ W₁ ω₁ * collisionTime d ω₂ W₂ +
        ‖W₁‖ ^ 2 * collisionTime d ω₂ W₂ ^ 2 := by
    nlinarith [sq_nonneg (‖W₁‖ * collisionTime d ω₂ W₂)]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (1 + 2 * inner ℝ W₁ ω₁ * collisionTime d ω₂ W₂ +
          ‖W₁‖ ^ 2 * collisionTime d ω₂ W₂ ^ 2) := Real.sqrt_lt_sqrt zero_le_one hgt

/-- Elementary quadratic upper bound on `nextGap` obtained from `√(1 + u) ≤ 1 + u / 2` whenever
`u ≥ 0`. -/
theorem nextGap_le {d : ℝ} (hd : 0 < d) {ω₁ W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)}
    (hη₁ : 0 ≤ inner ℝ W₁ ω₁) (hη₂ : inner ℝ W₂ ω₂ < 0) (hζ : zkParam d ω₂ W₂ ≤ 1) :
    nextGap d ω₁ W₁ ω₂ W₂ ≤
      inner ℝ W₁ ω₁ * collisionTime d ω₂ W₂ + 1 / 2 * ‖W₁‖ ^ 2 * collisionTime d ω₂ W₂ ^ 2 := by
  have hτ : 0 < collisionTime d ω₂ W₂ := collisionTime_pos hd hη₂ hζ
  let u := 2 * inner ℝ W₁ ω₁ * collisionTime d ω₂ W₂ + ‖W₁‖ ^ 2 * collisionTime d ω₂ W₂ ^ 2
  have hu : 0 ≤ u := by positivity
  have hsqrt_le : Real.sqrt (1 + u) ≤ 1 + u / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg u]
  have heq :
      1 + 2 * inner ℝ W₁ ω₁ * collisionTime d ω₂ W₂ + ‖W₁‖ ^ 2 * collisionTime d ω₂ W₂ ^ 2 =
        1 + u := by
    dsimp only [u]
    ring
  rw [nextGap_def, heq]
  dsimp only [u] at hsqrt_le
  linarith

/-- Post-step unit direction vector `ω₁' = (1 + d')⁻¹ • (ω₁ + τ • W₁)` from particle `0` to
particle `1` at impact time `τ`. -/
noncomputable def nextDirOne (d : ℝ) (ω₁ W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    EuclideanSpace ℝ (Fin dim) :=
  (1 / (1 + nextGap d ω₁ W₁ ω₂ W₂)) • (ω₁ + collisionTime d ω₂ W₂ • W₁)

theorem nextDirOne_def (d : ℝ) (ω₁ W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    nextDirOne d ω₁ W₁ ω₂ W₂ =
      (1 / (1 + nextGap d ω₁ W₁ ω₂ W₂)) • (ω₁ + collisionTime d ω₂ W₂ • W₁) := by
  rfl

@[simp, grind =]
theorem nextDirOne_zero_gap (ω₁ W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    nextDirOne 0 ω₁ W₁ ω₂ W₂ = ω₁ := by
  simp [nextDirOne]

/-- `nextDirOne` lies on the unit sphere whenever `‖ω₁‖ = 1` and the collision configuration is
weakly admissible. -/
theorem norm_nextDirOne {d : ℝ} (hd : 0 < d) {ω₁ : EuclideanSpace ℝ (Fin dim)} (hω₁ : ‖ω₁‖ = 1)
    {W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)} (hη₁ : 0 < inner ℝ W₁ ω₁)
    (hη₂ : inner ℝ W₂ ω₂ < 0) (hζ : zkParam d ω₂ W₂ ≤ 1) :
    ‖nextDirOne d ω₁ W₁ ω₂ W₂‖ = 1 := by
  have hd'_pos : 0 < nextGap d ω₁ W₁ ω₂ W₂ := nextGap_pos hd hη₁ hη₂ hζ
  have hone_add_pos : 0 < 1 + nextGap d ω₁ W₁ ω₂ W₂ := by linarith
  have hnorm_eq := (one_add_nextGap_eq_norm d hω₁ W₁ ω₂ W₂).symm
  rw [nextDirOne_def, norm_smul, hnorm_eq, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hone_add_pos), one_div_mul_cancel hone_add_pos.ne']

/-- Post-step unit contact vector `ω₂' = (1 + d) • ω₂ + τ • W₂` from particle `0` to particle `2`
at impact time `τ`. -/
noncomputable def nextDirTwo (d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    EuclideanSpace ℝ (Fin dim) :=
  (1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂

theorem nextDirTwo_def (d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    nextDirTwo d ω₂ W₂ = (1 + d) • ω₂ + collisionTime d ω₂ W₂ • W₂ := by
  rfl

@[simp, grind =]
theorem nextDirTwo_zero_gap (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    nextDirTwo 0 ω₂ W₂ = ω₂ := by
  simp [nextDirTwo]

/-- `nextDirTwo` lies on the unit sphere whenever `‖ω₂‖ = 1` and `d > 0`, `⟪W₂, ω₂⟫ < 0`,
`zkParam d ω₂ W₂ ≤ 1`. -/
theorem norm_nextDirTwo {d : ℝ} (hd : 0 < d) {ω₂ : EuclideanSpace ℝ (Fin dim)} (hω₂ : ‖ω₂‖ = 1)
    {W₂ : EuclideanSpace ℝ (Fin dim)} (hη₂ : inner ℝ W₂ ω₂ < 0) (hζ : zkParam d ω₂ W₂ ≤ 1) :
    ‖nextDirTwo d ω₂ W₂‖ = 1 :=
  norm_freeFlight_collisionTime hd hω₂ hη₂ hζ

/-- Post-collision relative velocity `W₁' = v₁' - v₀'` of spectator particle `1` with respect to
central particle `0` immediately after the `0`–`2` collision. -/
noncomputable def nextVelOne (r d : ℝ) (W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    EuclideanSpace ℝ (Fin dim) :=
  W₁ - ((1 + r) / 2 * inner ℝ W₂ (nextDirTwo d ω₂ W₂)) • nextDirTwo d ω₂ W₂

theorem nextVelOne_def (r d : ℝ) (W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    nextVelOne r d W₁ ω₂ W₂ =
      W₁ - ((1 + r) / 2 * inner ℝ W₂ (nextDirTwo d ω₂ W₂)) • nextDirTwo d ω₂ W₂ := by
  rfl

@[simp, grind =]
theorem nextVelOne_zero_vel_two (r d : ℝ) (W₁ ω₂ : EuclideanSpace ℝ (Fin dim)) :
    nextVelOne r d W₁ ω₂ 0 = W₁ := by
  simp [nextVelOne, nextDirTwo]

/-- Post-collision relative velocity `W₂' = v₂' - v₀'` of colliding particle `2` with respect to
central particle `0` immediately after the `0`–`2` collision. -/
noncomputable def nextVelTwo (r d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    EuclideanSpace ℝ (Fin dim) :=
  W₂ - ((1 + r) * inner ℝ W₂ (nextDirTwo d ω₂ W₂)) • nextDirTwo d ω₂ W₂

theorem nextVelTwo_def (r d : ℝ) (ω₂ W₂ : EuclideanSpace ℝ (Fin dim)) :
    nextVelTwo r d ω₂ W₂ =
      W₂ - ((1 + r) * inner ℝ W₂ (nextDirTwo d ω₂ W₂)) • nextDirTwo d ω₂ W₂ := by
  rfl

@[simp, grind =]
theorem nextVelTwo_zero_vel (r d : ℝ) (ω₂ : EuclideanSpace ℝ (Fin dim)) :
    nextVelTwo r d ω₂ 0 = 0 := by
  simp [nextVelTwo, nextDirTwo]

/-- Complete one-collision mapping `Cc` evolving a weakly admissible collision-frame state `s`
across free flight of duration `τ = collisionTime s.d s.ω₂ s.W₂` followed by the `r`-inelastic
binary collision between particles `0` and `2`. -/
noncomputable def completeCollisionMap (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) : CollisionFrameState dim where
  ω₁ := ⟨nextDirOne s.d s.ω₁.1 s.W₁ s.ω₂.1 s.W₂,
    mem_sphere_zero_iff_norm.mpr
      (norm_nextDirOne hs.d_pos s.norm_ω₁ hs.inner_one_pos hs.inner_two_neg hs.zkParam_le_one)⟩
  W₁ := nextVelOne r s.d s.W₁ s.ω₂.1 s.W₂
  d := nextGap s.d s.ω₁.1 s.W₁ s.ω₂.1 s.W₂
  ω₂ := ⟨nextDirTwo s.d s.ω₂.1 s.W₂,
    mem_sphere_zero_iff_norm.mpr
      (norm_nextDirTwo hs.d_pos s.norm_ω₂ hs.inner_two_neg hs.zkParam_le_one)⟩
  W₂ := nextVelTwo r s.d s.ω₂.1 s.W₂

theorem completeCollisionMap_def (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    completeCollisionMap r s hs =
      { ω₁ := ⟨nextDirOne s.d s.ω₁.1 s.W₁ s.ω₂.1 s.W₂,
          mem_sphere_zero_iff_norm.mpr (norm_nextDirOne hs.d_pos s.norm_ω₁ hs.inner_one_pos
            hs.inner_two_neg hs.zkParam_le_one)⟩
        W₁ := nextVelOne r s.d s.W₁ s.ω₂.1 s.W₂
        d := nextGap s.d s.ω₁.1 s.W₁ s.ω₂.1 s.W₂
        ω₂ := ⟨nextDirTwo s.d s.ω₂.1 s.W₂,
          mem_sphere_zero_iff_norm.mpr (norm_nextDirTwo hs.d_pos s.norm_ω₂ hs.inner_two_neg
            hs.zkParam_le_one)⟩
        W₂ := nextVelTwo r s.d s.ω₂.1 s.W₂ } := by
  rfl

@[simp, grind =]
theorem completeCollisionMap_coe_ω₁ (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    ((completeCollisionMap r s hs).ω₁ : EuclideanSpace ℝ (Fin dim)) =
      nextDirOne s.d s.ω₁.1 s.W₁ s.ω₂.1 s.W₂ := by
  rfl

@[simp, grind =]
theorem completeCollisionMap_W₁ (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    (completeCollisionMap r s hs).W₁ = nextVelOne r s.d s.W₁ s.ω₂.1 s.W₂ := by
  rfl

@[simp, grind =]
theorem completeCollisionMap_d (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    (completeCollisionMap r s hs).d = nextGap s.d s.ω₁.1 s.W₁ s.ω₂.1 s.W₂ := by
  rfl

@[simp, grind =]
theorem completeCollisionMap_coe_ω₂ (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    ((completeCollisionMap r s hs).ω₂ : EuclideanSpace ℝ (Fin dim)) =
      nextDirTwo s.d s.ω₂.1 s.W₂ := by
  rfl

@[simp, grind =]
theorem completeCollisionMap_W₂ (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    (completeCollisionMap r s hs).W₂ = nextVelTwo r s.d s.ω₂.1 s.W₂ := by
  rfl

/-- `completeCollisionMap` preserves positivity of the separation gap `d' > 0`. -/
theorem completeCollisionMap_d_pos (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    0 < (completeCollisionMap r s hs).d :=
  nextGap_pos hs.d_pos hs.inner_one_pos hs.inner_two_neg hs.zkParam_le_one

/-- Physical derivation of `completeCollisionMap` from three-sphere Cartesian dynamics: starting
from any positions `(x₀, x₁, x₂)` and velocities `(v₀, v₁, v₂)` realizing `s`, free evolution for
time `τ = collisionTime s.d s.ω₂ s.W₂` keeps particles `0` and `1` strictly separated, brings
particles `0` and `2` into first contact with normalized contact vector
`(x₀(τ) - x₂(τ)) / ‖x₀(τ) - x₂(τ)‖ = -s'.ω₂`, and applying the binary collision law between
particles `0` and `2` produces post-collision relative positions and velocities matching
`s' = completeCollisionMap r s hs`. -/
theorem completeCollisionMap_derivation (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s)
    {x₀ x₁ x₂ v₀ v₁ v₂ : EuclideanSpace ℝ (Fin dim)}
    (hx₁ : x₁ - x₀ = s.ω₁.1) (hv₁ : v₁ - v₀ = s.W₁)
    (hx₂ : x₂ - x₀ = (1 + s.d) • s.ω₂.1) (hv₂ : v₂ - v₀ = s.W₂) :
    let τ := collisionTime s.d s.ω₂.1 s.W₂
    let x₀' := x₀ + τ • v₀
    let x₁' := x₁ + τ • v₁
    let x₂' := x₂ + τ • v₂
    let ω₀₂ := (1 / ‖x₀' - x₂'‖) • (x₀' - x₂')
    let v₀' := postCollisionVelLeft r v₀ v₂ ω₀₂
    let v₁' := v₁
    let v₂' := postCollisionVelRight r v₀ v₂ ω₀₂
    let s' := completeCollisionMap r s hs
    ‖x₂' - x₀'‖ = 1 ∧
      (∀ t ∈ Set.Ioo 0 τ, 1 < ‖(x₂ + t • v₂) - (x₀ + t • v₀)‖) ∧
      (∀ t ∈ Set.Ioc 0 τ, 1 < ‖(x₁ + t • v₁) - (x₀ + t • v₀)‖) ∧
      ω₀₂ = -s'.ω₂.1 ∧
      x₁' - x₀' = (1 + s'.d) • s'.ω₁.1 ∧
      v₁' - v₀' = s'.W₁ ∧
      x₂' - x₀' = s'.ω₂.1 ∧
      v₂' - v₀' = s'.W₂ := by
  intro τ x₀' x₁' x₂' ω₀₂ v₀' v₁' v₂' s'
  have hrel₂ : ∀ t : ℝ, (x₂ + t • v₂) - (x₀ + t • v₀) = (1 + s.d) • s.ω₂.1 + t • s.W₂ := by
    intro t
    calc
      (x₂ + t • v₂) - (x₀ + t • v₀) = (x₂ - x₀) + t • (v₂ - v₀) := by module
      _ = (1 + s.d) • s.ω₂.1 + t • s.W₂ := by rw [hx₂, hv₂]
  have hrel₁ : ∀ t : ℝ, (x₁ + t • v₁) - (x₀ + t • v₀) = s.ω₁.1 + t • s.W₁ := by
    intro t
    calc
      (x₁ + t • v₁) - (x₀ + t • v₀) = (x₁ - x₀) + t • (v₁ - v₀) := by module
      _ = s.ω₁.1 + t • s.W₁ := by rw [hx₁, hv₁]
  have hx₂'_sub : x₂' - x₀' = s'.ω₂.1 := by
    change (x₂ + τ • v₂) - (x₀ + τ • v₀) = (completeCollisionMap r s hs).ω₂.1
    rw [hrel₂ τ, completeCollisionMap_coe_ω₂, nextDirTwo_def]
  have hnorm₂' : ‖x₂' - x₀'‖ = 1 := by
    rw [hx₂'_sub]
    exact s'.norm_ω₂
  have hω₀₂ : ω₀₂ = -s'.ω₂.1 := by
    dsimp only [ω₀₂]
    have hx₀'_sub : x₀' - x₂' = -s'.ω₂.1 := by
      rw [← neg_sub x₂' x₀', hx₂'_sub]
    rw [hx₀'_sub, norm_neg, s'.norm_ω₂, div_one, one_smul]
  have hx₁'_sub : x₁' - x₀' = (1 + s'.d) • s'.ω₁.1 := by
    change (x₁ + τ • v₁) - (x₀ + τ • v₀) =
      (1 + (completeCollisionMap r s hs).d) • (completeCollisionMap r s hs).ω₁.1
    rw [hrel₁ τ, completeCollisionMap_d, completeCollisionMap_coe_ω₁, nextDirOne_def, smul_smul]
    have hd'_pos : 0 < 1 + nextGap s.d s.ω₁.1 s.W₁ s.ω₂.1 s.W₂ := by
      linarith [nextGap_pos hs.d_pos hs.inner_one_pos hs.inner_two_neg hs.zkParam_le_one]
    rw [mul_one_div_cancel hd'_pos.ne', one_smul]
  have hv₁'_sub : v₁' - v₀' = s'.W₁ := by
    dsimp only [v₁', v₀', s']
    rw [hω₀₂, postCollisionVelLeft_def, completeCollisionMap_W₁, nextVelOne_def,
      ← completeCollisionMap_coe_ω₂ r s hs]
    have hv₀₂ : v₀ - v₂ = -s.W₂ := by rw [← neg_sub v₂ v₀, hv₂]
    rw [hv₀₂, inner_neg_left, inner_neg_right, neg_neg, smul_neg]
    calc
      v₁ - (v₀ - -(((1 + r) / 2 * inner ℝ s.W₂ (completeCollisionMap r s hs).ω₂.1) •
          (completeCollisionMap r s hs).ω₂.1))
          = (v₁ - v₀) - ((1 + r) / 2 * inner ℝ s.W₂ (completeCollisionMap r s hs).ω₂.1) •
              (completeCollisionMap r s hs).ω₂.1 := by abel
      _ = s.W₁ - ((1 + r) / 2 * inner ℝ s.W₂ (completeCollisionMap r s hs).ω₂.1) •
            (completeCollisionMap r s hs).ω₂.1 := by rw [hv₁]
  have hv₂'_sub : v₂' - v₀' = s'.W₂ := by
    dsimp only [v₂', v₀', s']
    rw [hω₀₂, ← neg_sub (postCollisionVelLeft r v₀ v₂ _) (postCollisionVelRight r v₀ v₂ _),
      postCollisionVelLeft_sub_right, completeCollisionMap_W₂, nextVelTwo_def,
      ← completeCollisionMap_coe_ω₂ r s hs]
    have hv₀₂ : v₀ - v₂ = -s.W₂ := by rw [← neg_sub v₂ v₀, hv₂]
    rw [hv₀₂, inner_neg_left, inner_neg_right, neg_neg, smul_neg]
    abel
  refine ⟨hnorm₂', ?_, ?_, hω₀₂, hx₁'_sub, hv₁'_sub, hx₂'_sub, hv₂'_sub⟩
  · intro t ht
    rw [hrel₂ t]
    exact one_lt_norm_freeFlight_of_lt hs.d_pos s.norm_ω₂ hs.inner_two_neg hs.zkParam_le_one ht
  · intro t ht
    rw [hrel₁ t]
    have hsq :
        ‖s.ω₁.1 + t • s.W₁‖ ^ 2 =
          1 + 2 * inner ℝ s.W₁ s.ω₁.1 * t + ‖s.W₁‖ ^ 2 * t ^ 2 := by
      rw [norm_add_sq_real, norm_smul, s.norm_ω₁, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm s.W₁ s.ω₁.1]
      ring
    have ht_pos : 0 < t := ht.1
    have hη₁ : 0 < inner ℝ s.W₁ s.ω₁.1 := hs.inner_one_pos
    have hgt : 1 < ‖s.ω₁.1 + t • s.W₁‖ ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg (‖s.W₁‖ * t), ht.2]
    nlinarith [norm_nonneg (s.ω₁.1 + t • s.W₁)]

/-! ### Component evolution equations of the complete one-collision mapping -/

/-- Evolution equation for the unit direction `ω₁'` of particle `1` under `completeCollisionMap`. -/
theorem completeCollisionMap_ω₁_eq (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    ((completeCollisionMap r s hs).ω₁ : EuclideanSpace ℝ (Fin dim)) =
      (1 / (1 + (completeCollisionMap r s hs).d)) •
        (s.ω₁.1 + collisionTime s.d s.ω₂.1 s.W₂ • s.W₁) := by
  rfl

/-- Evolution equation for the separation gap `d'` under `completeCollisionMap`. -/
theorem completeCollisionMap_d_eq (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    (completeCollisionMap r s hs).d =
      Real.sqrt (1 + 2 * inner ℝ s.W₁ s.ω₁.1 * collisionTime s.d s.ω₂.1 s.W₂ +
        ‖s.W₁‖ ^ 2 * collisionTime s.d s.ω₂.1 s.W₂ ^ 2) - 1 :=
  nextGap_def s.d s.ω₁.1 s.W₁ s.ω₂.1 s.W₂

/-- Evolution equation for the unit contact direction `ω₂'` of particle `2` under
`completeCollisionMap`. -/
theorem completeCollisionMap_ω₂_eq (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    ((completeCollisionMap r s hs).ω₂ : EuclideanSpace ℝ (Fin dim)) =
      (1 + s.d) • s.ω₂.1 + collisionTime s.d s.ω₂.1 s.W₂ • s.W₂ :=
  nextDirTwo_def s.d s.ω₂.1 s.W₂

/-- Helper identity for the projection `⟪s.W₁, ω₁'⟫` along the post-step direction `ω₁'`. -/
theorem inner_W₁_completeCollisionMap_ω₁ (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    inner ℝ s.W₁ (completeCollisionMap r s hs).ω₁.1 =
      (inner ℝ s.W₁ s.ω₁.1 + collisionTime s.d s.ω₂.1 s.W₂ * ‖s.W₁‖ ^ 2) /
        (1 + (completeCollisionMap r s hs).d) := by
  rw [completeCollisionMap_ω₁_eq, inner_smul_right, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- Evolution equation for the normal velocity component `η₁' = ⟪W₁', ω₁'⟫` under
`completeCollisionMap`. -/
theorem inner_completeCollisionMap_W₁_ω₁ (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    inner ℝ (completeCollisionMap r s hs).W₁ (completeCollisionMap r s hs).ω₁.1 =
      1 / (1 + (completeCollisionMap r s hs).d) *
          (inner ℝ s.W₁ s.ω₁.1 + collisionTime s.d s.ω₂.1 s.W₂ * ‖s.W₁‖ ^ 2) -
        (1 + r) / 2 *
          inner ℝ (completeCollisionMap r s hs).ω₁.1 (completeCollisionMap r s hs).ω₂.1 *
          ((1 + s.d) * inner ℝ s.W₂ s.ω₂.1 + collisionTime s.d s.ω₂.1 s.W₂ * ‖s.W₂‖ ^ 2) := by
  have h₁ := inner_W₁_completeCollisionMap_ω₁ r s hs
  have h₂ :
      inner ℝ s.W₂ (completeCollisionMap r s hs).ω₂.1 =
        (1 + s.d) * inner ℝ s.W₂ s.ω₂.1 + collisionTime s.d s.ω₂.1 s.W₂ * ‖s.W₂‖ ^ 2 := by
    rw [completeCollisionMap_ω₂_eq]
    exact inner_freeFlight_dir s.d s.ω₂.1 s.W₂
  rw [completeCollisionMap_W₁, nextVelOne_def, ← completeCollisionMap_coe_ω₂ r s hs,
    inner_sub_left, inner_smul_left,
    real_inner_comm (completeCollisionMap r s hs).ω₁.1 (completeCollisionMap r s hs).ω₂.1, h₁, h₂]
  simp only [conj_trivial]
  ring

/-- First form of the evolution equation for the tangential velocity `(W₁^⊥)'` under
`completeCollisionMap`. -/
theorem tangentialPart_completeCollisionMap_W₁_eq_first (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    tangentialPart (completeCollisionMap r s hs).W₁ (completeCollisionMap r s hs).ω₁.1 =
      s.W₁ - inner ℝ s.W₁ (completeCollisionMap r s hs).ω₁.1 • (completeCollisionMap r s hs).ω₁.1 +
        ((1 + r) / 2 * inner ℝ s.W₂ (completeCollisionMap r s hs).ω₂.1) •
          (inner ℝ (completeCollisionMap r s hs).ω₁.1 (completeCollisionMap r s hs).ω₂.1 •
            (completeCollisionMap r s hs).ω₁.1 -
            (completeCollisionMap r s hs).ω₂.1) := by
  rw [tangentialPart_def, completeCollisionMap_W₁, nextVelOne_def,
    ← completeCollisionMap_coe_ω₂ r s hs, inner_sub_left, inner_smul_left,
    real_inner_comm (completeCollisionMap r s hs).ω₁.1 (completeCollisionMap r s hs).ω₂.1]
  simp only [conj_trivial]
  ext k
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Second (expanded) form of the evolution equation for the tangential velocity `(W₁^⊥)'` under
`completeCollisionMap`. -/
theorem tangentialPart_completeCollisionMap_W₁_eq_second (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    tangentialPart (completeCollisionMap r s hs).W₁ (completeCollisionMap r s hs).ω₁.1 =
      s.W₁ -
        ((inner ℝ s.W₁ s.ω₁.1 + collisionTime s.d s.ω₂.1 s.W₂ * ‖s.W₁‖ ^ 2) /
          (1 + (completeCollisionMap r s hs).d)) • (completeCollisionMap r s hs).ω₁.1 +
        ((1 + r) / 2 *
          ((1 + s.d) * inner ℝ s.W₂ s.ω₂.1 + collisionTime s.d s.ω₂.1 s.W₂ * ‖s.W₂‖ ^ 2)) •
          (inner ℝ (completeCollisionMap r s hs).ω₁.1 (completeCollisionMap r s hs).ω₂.1 •
            (completeCollisionMap r s hs).ω₁.1 -
            (completeCollisionMap r s hs).ω₂.1) := by
  rw [tangentialPart_completeCollisionMap_W₁_eq_first, inner_W₁_completeCollisionMap_ω₁,
    completeCollisionMap_ω₂_eq, inner_freeFlight_dir, ← completeCollisionMap_ω₂_eq r s hs]

/-- Evolution equation for the normal velocity component `η₂' = ⟪W₂', ω₂'⟫` under
`completeCollisionMap`. -/
theorem inner_completeCollisionMap_W₂_ω₂ (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    inner ℝ (completeCollisionMap r s hs).W₂ (completeCollisionMap r s hs).ω₂.1 =
      -r * (1 + s.d) * inner ℝ s.W₂ s.ω₂.1 -
        r * collisionTime s.d s.ω₂.1 s.W₂ * ‖s.W₂‖ ^ 2 := by
  have hnorm : ‖(completeCollisionMap r s hs).ω₂.1‖ = 1 := (completeCollisionMap r s hs).norm_ω₂
  rw [completeCollisionMap_W₂, nextVelTwo_def, ← completeCollisionMap_coe_ω₂ r s hs,
    inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hnorm, completeCollisionMap_ω₂_eq,
    inner_freeFlight_dir]
  simp only [conj_trivial, one_pow, mul_one]
  ring

/-- Factored Zhou–Kadanoff expression for `η₂' = ⟪W₂', ω₂'⟫` under `completeCollisionMap`. -/
theorem inner_completeCollisionMap_W₂_ω₂_eq_mul_sqrt (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    inner ℝ (completeCollisionMap r s hs).W₂ (completeCollisionMap r s hs).ω₂.1 =
      r * (1 + s.d) * (-inner ℝ s.W₂ s.ω₂.1) * Real.sqrt (1 - zkParam s.d s.ω₂.1 s.W₂) := by
  rw [inner_completeCollisionMap_W₂_ω₂]
  have hmul :
      r * collisionTime s.d s.ω₂.1 s.W₂ * ‖s.W₂‖ ^ 2 =
        r * (collisionTime s.d s.ω₂.1 s.W₂ * ‖s.W₂‖ ^ 2) := by ring
  rw [hmul, collisionTime_mul_norm_sq]
  ring

/-- For `r > 0` and a strictly admissible pre-impact state `s`, the post-collision normal component
`η₂' = ⟪W₂', ω₂'⟫` is strictly positive (particles `0` and `2` are in a separating post-collisional
configuration). -/
theorem inner_completeCollisionMap_W₂_ω₂_pos {r : ℝ} (hr : 0 < r) (s : CollisionFrameState dim)
    (hs : IsAdmissibleCollisionState s) :
    0 < inner ℝ (completeCollisionMap r s hs.isWeaklyAdmissible).W₂
      (completeCollisionMap r s hs.isWeaklyAdmissible).ω₂.1 := by
  rw [inner_completeCollisionMap_W₂_ω₂_eq_mul_sqrt]
  have hd1 : 0 < 1 + s.d := by linarith [hs.d_pos]
  have hneg : 0 < -inner ℝ s.W₂ s.ω₂.1 := neg_pos.mpr hs.inner_two_neg
  have hsqrt : 0 < Real.sqrt (1 - zkParam s.d s.ω₂.1 s.W₂) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hs.zkParam_lt_one)
  positivity

/-- First form of the evolution equation for the tangential velocity `(W₂^⊥)'` under
`completeCollisionMap`. -/
theorem tangentialPart_completeCollisionMap_W₂_eq_first (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    tangentialPart (completeCollisionMap r s hs).W₂ (completeCollisionMap r s hs).ω₂.1 =
      s.W₂ - inner ℝ s.W₂ (completeCollisionMap r s hs).ω₂.1 •
        (completeCollisionMap r s hs).ω₂.1 := by
  have hnorm : ‖(completeCollisionMap r s hs).ω₂.1‖ = 1 := (completeCollisionMap r s hs).norm_ω₂
  rw [tangentialPart_def, completeCollisionMap_W₂, nextVelTwo_def,
    ← completeCollisionMap_coe_ω₂ r s hs, inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, hnorm]
  simp only [conj_trivial, one_pow, mul_one]
  ext k
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Second (expanded) form of the evolution equation for the tangential velocity `(W₂^⊥)'` under
`completeCollisionMap`. -/
theorem tangentialPart_completeCollisionMap_W₂_eq_second (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    tangentialPart (completeCollisionMap r s hs).W₂ (completeCollisionMap r s hs).ω₂.1 =
      s.W₂ -
        ((1 + s.d) * inner ℝ s.W₂ s.ω₂.1 + collisionTime s.d s.ω₂.1 s.W₂ * ‖s.W₂‖ ^ 2) •
          ((1 + s.d) • s.ω₂.1 + collisionTime s.d s.ω₂.1 s.W₂ • s.W₂) := by
  rw [tangentialPart_completeCollisionMap_W₂_eq_first, completeCollisionMap_ω₂_eq,
    inner_freeFlight_dir]

/-- Factored inner-product expression for the post-step angular cosine `⟪ω₁', ω₂'⟫` under
`completeCollisionMap`. -/
theorem inner_completeCollisionMap_ω₁_ω₂_eq_factored (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    inner ℝ (completeCollisionMap r s hs).ω₁.1 (completeCollisionMap r s hs).ω₂.1 =
      inner ℝ
        ((1 / (1 + (completeCollisionMap r s hs).d)) •
          (s.ω₁.1 + collisionTime s.d s.ω₂.1 s.W₂ • s.W₁))
        ((1 + s.d) • s.ω₂.1 + collisionTime s.d s.ω₂.1 s.W₂ • s.W₂) := by
  rw [completeCollisionMap_ω₁_eq, completeCollisionMap_ω₂_eq]

/-- Expanded quadratic-in-`τ` expression for the post-step angular cosine `⟪ω₁', ω₂'⟫` under
`completeCollisionMap`. -/
theorem inner_completeCollisionMap_ω₁_ω₂ (r : ℝ) (s : CollisionFrameState dim)
    (hs : IsWeaklyAdmissibleCollisionState s) :
    inner ℝ (completeCollisionMap r s hs).ω₁.1 (completeCollisionMap r s hs).ω₂.1 =
      (1 + s.d) / (1 + (completeCollisionMap r s hs).d) * inner ℝ s.ω₁.1 s.ω₂.1 +
        (1 / (1 + (completeCollisionMap r s hs).d) * inner ℝ s.ω₁.1 s.W₂ +
          (1 + s.d) / (1 + (completeCollisionMap r s hs).d) * inner ℝ s.ω₂.1 s.W₁) *
          collisionTime s.d s.ω₂.1 s.W₂ +
        inner ℝ s.W₁ s.W₂ / (1 + (completeCollisionMap r s hs).d) *
          collisionTime s.d s.ω₂.1 s.W₂ ^ 2 := by
  rw [inner_completeCollisionMap_ω₁_ω₂_eq_factored]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, conj_trivial]
  rw [real_inner_comm s.ω₂.1 s.W₁]
  ring

end CompleteCollisionMapping

end Papers.arxiv_2403_16905
