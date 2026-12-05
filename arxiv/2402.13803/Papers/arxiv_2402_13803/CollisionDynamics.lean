module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13803.Model

/-!
# Contact Geometry, Binary Collisions, and Kinetic-Energy Dissipation

Formalization of contact vectors, normal/tangential velocity decomposition, free flight, binary
inelastic collision laws, and exact kinetic-energy dissipation from Section 2.1 of
Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension
$d \geq 2$* (`arXiv:2402.13803`).

## Main declarations

- `Papers.arxiv_2402_13803.contactDir`, `normalVel`, `tangVel`, `inner_tangVel_contactDir`,
  `relVel_eq_normalVel_add_tangVel`, `norm_sq_relVel_eq_sq_normalVel_add_norm_sq_tangVel`.
- `Papers.arxiv_2402_13803.freeFlow`, `freeFlow_add`, `continuous_freeFlow`, `freeFlow_perm`.
- `Papers.arxiv_2402_13803.binaryCollision`, `binaryCollision_symm`,
  `binaryCollision_momentum`, `binaryCollision_normalVel`, `binaryCollision_tangVel`,
  `binaryCollision_inv`, `binaryCollision_perm`, `continuousOn_binaryCollision`.
- `Papers.arxiv_2402_13803.pairKineticEnergy`, `totalKineticEnergy`,
  `pairKineticEnergy_binaryCollision_decomp`, `pairKineticEnergy_binaryCollision`,
  `totalKineticEnergy_binaryCollision`, `totalKineticEnergy_binaryCollision_le`.

## Source correspondence

Corresponds to `main.tex`, Section 2.1:
- Free transport (`\eqref{EQUATSS2.1_Loi_de_Newton_}`): `freeFlow`, `freeFlow_zero`,
  `freeFlow_add`.
- Post-collisional velocity law (`\eqref{EQUATSS2.1VitesPost-Colli}`): `binaryCollision`,
  `binaryCollision_momentum`.
- Normal/tangential decomposition: `contactDir`,
  `normalVel`, `tangVel`, `inner_tangVel_contactDir`, `relVel_eq_normalVel_add_tangVel`,
  `norm_sq_relVel_eq_sq_normalVel_add_norm_sq_tangVel`.
- Normal dissipation: `binaryCollision_normalVel`,
  `binaryCollision_tangVel`.
- Kinetic-energy dissipation (`\label{LEMMESS2.1DissiEnergCinet}`,
  `\eqref{EQUATSS2.1DissiEnergCinet}`): `pairKineticEnergy`, `totalKineticEnergy`,
  `pairKineticEnergy_binaryCollision`, `pairKineticEnergy_binaryCollision_decomp`,
  `totalKineticEnergy_binaryCollision`, `totalKineticEnergy_binaryCollision_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

/-! ### 1. Contact geometry and normal–tangential decomposition -/

section ContactGeometry

variable {d : ℕ}

/-- Unit contact vector $\omega_{i,j} = (x_j - x_i) / |x_j - x_i|$ pointing from `i` to `j`
(totalized to `0` when `x j = x i`). -/
noncomputable def contactDir (x : Fin 3 → EuclideanSpace ℝ (Fin d)) (i j : Fin 3) :
    EuclideanSpace ℝ (Fin d) := ‖x j - x i‖⁻¹ • (x j - x i)

theorem contactDir_def (x : Fin 3 → EuclideanSpace ℝ (Fin d)) (i j : Fin 3) :
    contactDir x i j = ‖x j - x i‖⁻¹ • (x j - x i) := rfl

@[simp, grind =] theorem contactDir_self (x : Fin 3 → EuclideanSpace ℝ (Fin d)) (i : Fin 3) :
    contactDir x i i = 0 := by simp [contactDir_def]

/-- When `x j ≠ x i`, `contactDir x i j` has Euclidean norm `1`. -/
theorem norm_contactDir_of_ne {x : Fin 3 → EuclideanSpace ℝ (Fin d)} {i j : Fin 3}
    (h : x j ≠ x i) : ‖contactDir x i j‖ = 1 := by
  have hne : ‖x j - x i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [contactDir_def, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hne]

/-- At unit separation `‖x j - x i‖ = 1`, `contactDir x i j` equals `x j - x i`. -/
theorem contactDir_eq_sub_of_norm_eq_one {x : Fin 3 → EuclideanSpace ℝ (Fin d)} {i j : Fin 3}
    (h : ‖x j - x i‖ = 1) : contactDir x i j = x j - x i := by
  rw [contactDir_def, h, inv_one, one_smul]

/-- Swapping `i` and `j` negates `contactDir x i j`. -/
theorem contactDir_swap (x : Fin 3 → EuclideanSpace ℝ (Fin d)) (i j : Fin 3) :
    contactDir x j i = -contactDir x i j := by
  rw [contactDir_def, contactDir_def, norm_sub_rev, ← smul_neg, neg_sub]

/-- Continuity of `fun y ↦ contactDir y i j` at any configuration with `x j ≠ x i`. -/
theorem continuousAt_contactDir {x : Fin 3 → EuclideanSpace ℝ (Fin d)} {i j : Fin 3}
    (h : x j ≠ x i) : ContinuousAt (fun y ↦ contactDir y i j) x := by
  have hdiff : Continuous (fun y : Fin 3 → EuclideanSpace ℝ (Fin d) ↦ y j - y i) :=
    (continuous_apply j).sub (continuous_apply i)
  exact (hdiff.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))).smul
    hdiff.continuousAt

@[simp, grind =]
theorem contactDir_perm (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) (i j : Fin 3) :
    contactDir (z.perm σ).pos (σ i) (σ j) = contactDir z.pos i j := by simp [contactDir_def]

/-- Normal component $\eta_{i,j} = \langle v_j - v_i, \omega_{i,j} \rangle$ of relative velocity. -/
noncomputable def normalVel (z : ThreeBodyState d) (i j : Fin 3) : ℝ :=
  ⟪z.vel j - z.vel i, contactDir z.pos i j⟫

theorem normalVel_def (z : ThreeBodyState d) (i j : Fin 3) :
    normalVel z i j = ⟪z.vel j - z.vel i, contactDir z.pos i j⟫ := rfl

@[simp, grind =] theorem normalVel_self (z : ThreeBodyState d) (i : Fin 3) :
    normalVel z i i = 0 := by simp [normalVel_def]

/-- `normalVel` is symmetric under swapping `i` and `j`. -/
theorem normalVel_swap (z : ThreeBodyState d) (i j : Fin 3) :
    normalVel z j i = normalVel z i j := by
  rw [normalVel_def, normalVel_def, contactDir_swap, ← neg_sub (z.vel j) (z.vel i),
    inner_neg_left, inner_neg_right, neg_neg]

/-- At unit separation, `normalVel z i j` is `⟪z.vel j - z.vel i, z.pos j - z.pos i⟫`. -/
theorem normalVel_eq_inner_of_norm_eq_one {z : ThreeBodyState d} {i j : Fin 3}
    (h : ‖z.pos j - z.pos i‖ = 1) :
    normalVel z i j = ⟪z.vel j - z.vel i, z.pos j - z.pos i⟫ := by
  rw [normalVel_def, contactDir_eq_sub_of_norm_eq_one h]

@[simp, grind =]
theorem normalVel_perm (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) (i j : Fin 3) :
    normalVel (z.perm σ) (σ i) (σ j) = normalVel z i j := by simp [normalVel_def]

@[simp, grind =]
theorem normalVel_perm_pair (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) (p : Pair) :
    normalVel (z.perm σ) (p.mapPerm σ).fst (p.mapPerm σ).snd = normalVel z p.fst p.snd := by
  rcases p.fst_snd_mapPerm σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, normalVel_perm]
  · rw [h1, h2, normalVel_swap, normalVel_perm]

/-- Continuity of `fun w ↦ normalVel w i j` at any state with `z.pos j ≠ z.pos i`. -/
theorem continuousAt_normalVel {z : ThreeBodyState d} {i j : Fin 3} (h : z.pos j ≠ z.pos i) :
    ContinuousAt (fun w ↦ normalVel w i j) z :=
  (((continuous_apply j).comp ThreeBodyState.continuous_vel).sub
    ((continuous_apply i).comp ThreeBodyState.continuous_vel)).continuousAt.inner
    ((continuousAt_contactDir h).comp ThreeBodyState.continuous_pos.continuousAt)

/-- Tangential component $W_{i,j}^\perp = (v_j - v_i) - \eta_{i,j} \omega_{i,j}$ of relative
velocity. -/
noncomputable def tangVel (z : ThreeBodyState d) (i j : Fin 3) : EuclideanSpace ℝ (Fin d) :=
  (z.vel j - z.vel i) - normalVel z i j • contactDir z.pos i j

theorem tangVel_def (z : ThreeBodyState d) (i j : Fin 3) :
    tangVel z i j = (z.vel j - z.vel i) - normalVel z i j • contactDir z.pos i j := rfl

@[simp, grind =] theorem tangVel_self (z : ThreeBodyState d) (i : Fin 3) :
    tangVel z i i = 0 := by simp [tangVel_def]

/-- When `z.pos j ≠ z.pos i`, `tangVel z i j` is orthogonal to `contactDir z.pos i j`. -/
theorem inner_tangVel_contactDir {z : ThreeBodyState d} {i j : Fin 3} (h : z.pos j ≠ z.pos i) :
    ⟪tangVel z i j, contactDir z.pos i j⟫ = 0 := by
  rw [tangVel_def, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq, norm_contactDir_of_ne h, one_pow, mul_one, ← normalVel_def,
    sub_self]

/-- Decomposition of the relative velocity into its normal and tangential parts. -/
theorem relVel_eq_normalVel_add_tangVel (z : ThreeBodyState d) (i j : Fin 3) :
    z.vel j - z.vel i = normalVel z i j • contactDir z.pos i j + tangVel z i j := by
  rw [tangVel_def]; abel

/-- Pythagorean identity `‖v_j - v_i‖ ^ 2 = normalVel z i j ^ 2 + ‖tangVel z i j‖ ^ 2` when
`z.pos j ≠ z.pos i`. -/
theorem norm_sq_relVel_eq_sq_normalVel_add_norm_sq_tangVel {z : ThreeBodyState d} {i j : Fin 3}
    (h : z.pos j ≠ z.pos i) :
    ‖z.vel j - z.vel i‖ ^ 2 = normalVel z i j ^ 2 + ‖tangVel z i j‖ ^ 2 := by
  conv_lhs => rw [relVel_eq_normalVel_add_tangVel z i j]
  rw [norm_add_sq_real, norm_smul, norm_contactDir_of_ne h, Real.norm_eq_abs, mul_one, sq_abs,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm,
    inner_tangVel_contactDir h]
  ring

/-- Swapping `i` and `j` negates `tangVel z i j`. -/
theorem tangVel_swap (z : ThreeBodyState d) (i j : Fin 3) : tangVel z j i = -tangVel z i j := by
  rw [tangVel_def, tangVel_def, normalVel_swap, contactDir_swap]; module

end ContactGeometry

/-! ### 2. Free flow, binary collisions, and kinetic energy -/

section DynamicsAndEnergy

variable {d : ℕ}

/-- Free-flight evolution over time `t : ℝ` with constant velocities. -/
def freeFlow (t : ℝ) (z : ThreeBodyState d) : ThreeBodyState d where
  pos i := z.pos i + t • z.vel i
  vel := z.vel

theorem freeFlow_def (t : ℝ) (z : ThreeBodyState d) :
    freeFlow t z = ⟨fun i ↦ z.pos i + t • z.vel i, z.vel⟩ := rfl

@[simp, grind =] theorem freeFlow_pos (t : ℝ) (z : ThreeBodyState d) (i : Fin 3) :
    (freeFlow t z).pos i = z.pos i + t • z.vel i := rfl
@[simp, grind =] theorem freeFlow_vel (t : ℝ) (z : ThreeBodyState d) :
    (freeFlow t z).vel = z.vel := rfl
@[simp, grind =] theorem freeFlow_zero (z : ThreeBodyState d) : freeFlow 0 z = z :=
  ThreeBodyState.ext (funext fun i ↦ by simp) rfl

/-- Group composition property for `freeFlow`. -/
theorem freeFlow_add (s t : ℝ) (z : ThreeBodyState d) :
    freeFlow (s + t) z = freeFlow s (freeFlow t z) :=
  ThreeBodyState.ext (funext fun i ↦ by simp only [freeFlow_pos, freeFlow_vel]; module) rfl

/-- Joint continuity of `freeFlow` in `(t, z) : ℝ × ThreeBodyState d`. -/
theorem continuous_freeFlow : Continuous (fun p : ℝ × ThreeBodyState d ↦ freeFlow p.1 p.2) :=
  ThreeBodyState.continuous_mk
    (continuous_pi fun i ↦
      ((continuous_apply i).comp (ThreeBodyState.continuous_pos.comp continuous_snd)).add
        (continuous_fst.smul
          ((continuous_apply i).comp (ThreeBodyState.continuous_vel.comp continuous_snd))))
    (ThreeBodyState.continuous_vel.comp continuous_snd)

/-- Equivariance of `freeFlow` under particle permutations. -/
theorem freeFlow_perm (σ : Equiv.Perm (Fin 3)) (t : ℝ) (z : ThreeBodyState d) :
    freeFlow t (z.perm σ) = (freeFlow t z).perm σ :=
  ThreeBodyState.ext (funext fun i ↦ by simp) rfl

/-- Binary inelastic collision map with restitution coefficient `r : ℝ` between `i` and `j`. -/
noncomputable def binaryCollision (r : ℝ) (i j : Fin 3) (z : ThreeBodyState d) :
    ThreeBodyState d where
  pos := z.pos
  vel k :=
    let impulse := ((1 + r) / 2 * normalVel z i j) • contactDir z.pos i j
    if k = i then z.vel i + impulse else if k = j then z.vel j - impulse else z.vel k

theorem binaryCollision_def (r : ℝ) (i j : Fin 3) (z : ThreeBodyState d) :
    binaryCollision r i j z =
      ⟨z.pos, fun k ↦
        let impulse := ((1 + r) / 2 * normalVel z i j) • contactDir z.pos i j
        if k = i then z.vel i + impulse else if k = j then z.vel j - impulse else z.vel k⟩ := rfl

@[simp, grind =] theorem binaryCollision_pos (r : ℝ) (i j : Fin 3) (z : ThreeBodyState d) :
    (binaryCollision r i j z).pos = z.pos := rfl

@[simp, grind =] theorem binaryCollision_vel_fst (r : ℝ) (i j : Fin 3) (z : ThreeBodyState d) :
    (binaryCollision r i j z).vel i =
      z.vel i + ((1 + r) / 2 * normalVel z i j) • contactDir z.pos i j := by
  simp [binaryCollision_def]

/-- Post-collisional velocity of particle `j` when `i ≠ j`. -/
theorem binaryCollision_vel_snd (r : ℝ) {i j : Fin 3} (hij : i ≠ j) (z : ThreeBodyState d) :
    (binaryCollision r i j z).vel j =
      z.vel j - ((1 + r) / 2 * normalVel z i j) • contactDir z.pos i j := by
  simp [binaryCollision_def, hij.symm]

/-- Post-collisional velocity of any particle `k` distinct from `i` and `j`. -/
theorem binaryCollision_vel_of_ne (r : ℝ) {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j)
    (z : ThreeBodyState d) : (binaryCollision r i j z).vel k = z.vel k := by
  simp [binaryCollision_def, hki, hkj]

/-- Equivalence of `binaryCollision` with `v_i - ((1 + r) / 2) * ⟪v_i - v_j, ω_{i,j}⟫ • ω_{i,j}`.
-/
theorem binaryCollision_vel_fst_eq_sub (r : ℝ) (i j : Fin 3) (z : ThreeBodyState d) :
    (binaryCollision r i j z).vel i =
      z.vel i - ((1 + r) / 2 * ⟪z.vel i - z.vel j, contactDir z.pos i j⟫) •
        contactDir z.pos i j := by
  rw [binaryCollision_vel_fst, normalVel_def, ← neg_sub (z.vel i) (z.vel j), inner_neg_left]
  simp only [mul_neg, neg_smul, sub_eq_add_neg]

private theorem binaryCollision_self (r : ℝ) (i : Fin 3) (z : ThreeBodyState d) :
    binaryCollision r i i z = z := by
  refine ThreeBodyState.ext rfl (funext fun k ↦ ?_)
  simp only [binaryCollision_def, normalVel_self, mul_zero, zero_smul, add_zero, sub_zero]
  split_ifs with h <;> simp [h]

private theorem binaryCollision_of_pos_eq (r : ℝ) {i j : Fin 3} (z : ThreeBodyState d)
    (h : z.pos j = z.pos i) : binaryCollision r i j z = z := by
  have hω : contactDir z.pos i j = 0 := by simp [contactDir_def, h]
  refine ThreeBodyState.ext rfl (funext fun k ↦ ?_)
  simp only [binaryCollision_def, hω, smul_zero, add_zero, sub_zero]
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all

/-- Symmetry of `binaryCollision r i j` under swapping distinct indices `i ≠ j`. -/
theorem binaryCollision_symm (r : ℝ) {i j : Fin 3} (hij : i ≠ j) (z : ThreeBodyState d) :
    binaryCollision r i j z = binaryCollision r j i z := by
  refine ThreeBodyState.ext rfl (funext fun k ↦ ?_)
  by_cases hki : k = i
  · subst hki
    rw [binaryCollision_vel_fst, binaryCollision_vel_snd r hij.symm,
      normalVel_swap, contactDir_swap]; module
  · by_cases hkj : k = j
    · subst hkj
      rw [binaryCollision_vel_snd r hij, binaryCollision_vel_fst, normalVel_swap, contactDir_swap]
      module
    · rw [binaryCollision_vel_of_ne r hki hkj, binaryCollision_vel_of_ne r hkj hki]

/-- Conservation of linear momentum for a colliding pair `i ≠ j`. -/
theorem binaryCollision_momentum (r : ℝ) {i j : Fin 3} (hij : i ≠ j) (z : ThreeBodyState d) :
    (binaryCollision r i j z).vel i + (binaryCollision r i j z).vel j = z.vel i + z.vel j := by
  rw [binaryCollision_vel_fst, binaryCollision_vel_snd r hij]; module

/-- Dissipation of the normal relative velocity component: `normalVel (binaryCollision r i j z) i j
= -r * normalVel z i j`. -/
theorem binaryCollision_normalVel (r : ℝ) (i j : Fin 3) (z : ThreeBodyState d) :
    normalVel (binaryCollision r i j z) i j = -r * normalVel z i j := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hpos : z.pos j = z.pos i
    · have hω : contactDir z.pos i j = 0 := by simp [contactDir_def, hpos]
      rw [binaryCollision_of_pos_eq r z hpos]; simp [normalVel_def, hω]
    · have hvel : (binaryCollision r i j z).vel j - (binaryCollision r i j z).vel i =
          (z.vel j - z.vel i) - ((1 + r) * normalVel z i j) • contactDir z.pos i j := by
        rw [binaryCollision_vel_snd r hij, binaryCollision_vel_fst]; module
      rw [normalVel_def, binaryCollision_pos, hvel, inner_sub_left, inner_smul_left,
        starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
        norm_contactDir_of_ne hpos, one_pow, mul_one, ← normalVel_def]
      ring

/-- Preservation of the tangential relative velocity component under `binaryCollision`. -/
theorem binaryCollision_tangVel (r : ℝ) (i j : Fin 3) (z : ThreeBodyState d) :
    tangVel (binaryCollision r i j z) i j = tangVel z i j := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [tangVel_def, tangVel_def, binaryCollision_pos, binaryCollision_normalVel,
      binaryCollision_vel_snd r hij, binaryCollision_vel_fst]; module

/-- Invertibility of `binaryCollision r i j` for nonzero restitution coefficient `r ≠ 0`. -/
theorem binaryCollision_inv {r : ℝ} (hr : r ≠ 0) (i j : Fin 3) (z : ThreeBodyState d) :
    binaryCollision r⁻¹ i j (binaryCollision r i j z) = z := by
  by_cases hij : i = j
  · subst hij; simp [binaryCollision_self]
  · have hsum : (1 + r⁻¹) / 2 * (-r) + (1 + r) / 2 = 0 := by field_simp [hr]; ring
    have hcoeff : (1 + r⁻¹) / 2 * normalVel (binaryCollision r i j z) i j +
        (1 + r) / 2 * normalVel z i j = 0 := by
      rw [binaryCollision_normalVel]
      calc (1 + r⁻¹) / 2 * (-r * normalVel z i j) + (1 + r) / 2 * normalVel z i j
          = ((1 + r⁻¹) / 2 * (-r) + (1 + r) / 2) * normalVel z i j := by ring
        _ = 0 := by rw [hsum, zero_mul]
    refine ThreeBodyState.ext rfl (funext fun k ↦ ?_)
    by_cases hki : k = i
    · subst hki
      rw [binaryCollision_vel_fst, binaryCollision_pos, binaryCollision_vel_fst]
      calc z.vel k + ((1 + r) / 2 * normalVel z k j) • contactDir z.pos k j +
            ((1 + r⁻¹) / 2 * normalVel (binaryCollision r k j z) k j) • contactDir z.pos k j
          = z.vel k + ((1 + r⁻¹) / 2 * normalVel (binaryCollision r k j z) k j +
              (1 + r) / 2 * normalVel z k j) • contactDir z.pos k j := by module
        _ = z.vel k := by rw [hcoeff, zero_smul, add_zero]
    · by_cases hkj : k = j
      · subst hkj
        rw [binaryCollision_vel_snd r⁻¹ hij, binaryCollision_pos, binaryCollision_vel_snd r hij]
        calc z.vel k - ((1 + r) / 2 * normalVel z i k) • contactDir z.pos i k -
              ((1 + r⁻¹) / 2 * normalVel (binaryCollision r i k z) i k) • contactDir z.pos i k
            = z.vel k - ((1 + r⁻¹) / 2 * normalVel (binaryCollision r i k z) i k +
                (1 + r) / 2 * normalVel z i k) • contactDir z.pos i k := by module
          _ = z.vel k := by rw [hcoeff, zero_smul, sub_zero]
      · rw [binaryCollision_vel_of_ne r⁻¹ hki hkj, binaryCollision_vel_of_ne r hki hkj]

/-- Equivariance of `binaryCollision` under particle permutations. -/
theorem binaryCollision_perm (r : ℝ) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3)
    (z : ThreeBodyState d) :
    binaryCollision r (σ i) (σ j) (z.perm σ) = (binaryCollision r i j z).perm σ := by
  refine ThreeBodyState.ext rfl (funext fun k ↦ ?_)
  have hki : k = σ i ↔ σ⁻¹ k = i := (Equiv.symm_apply_eq σ).symm
  have hkj : k = σ j ↔ σ⁻¹ k = j := (Equiv.symm_apply_eq σ).symm
  simp [binaryCollision_def, hki, hkj]

/-- Continuity of `binaryCollision r i j` at any state with `z.pos j ≠ z.pos i`. -/
theorem continuousAt_binaryCollision {r : ℝ} {i j : Fin 3} {z : ThreeBodyState d}
    (h : z.pos j ≠ z.pos i) : ContinuousAt (binaryCollision r i j) z := by
  have himp : ContinuousAt
      (fun w : ThreeBodyState d ↦
        ((1 + r) / 2 * normalVel w i j) • contactDir w.pos i j) z :=
    (continuousAt_const.mul (continuousAt_normalVel h)).smul
      ((continuousAt_contactDir h).comp ThreeBodyState.continuous_pos.continuousAt)
  refine ThreeBodyState.continuousAt_mk ThreeBodyState.continuous_pos.continuousAt ?_
  rw [continuousAt_pi]
  intro k
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte]
    exact ((continuous_apply k).comp ThreeBodyState.continuous_vel).continuousAt.add himp
  · by_cases hkj : k = j
    · subst hkj; simp only [hki, ↓reduceIte]
      exact ((continuous_apply k).comp ThreeBodyState.continuous_vel).continuousAt.sub himp
    · simp only [hki, hkj, ↓reduceIte]
      exact ((continuous_apply k).comp ThreeBodyState.continuous_vel).continuousAt

/-- Continuity of `binaryCollision r i j` on `{z | z.pos j ≠ z.pos i}`. -/
theorem continuousOn_binaryCollision (r : ℝ) (i j : Fin 3) :
    ContinuousOn (binaryCollision r i j) {z : ThreeBodyState d | z.pos j ≠ z.pos i} :=
  fun _ h ↦ (continuousAt_binaryCollision h).continuousWithinAt

/-- Kinetic energy $\frac{1}{2}(|v_i|^2 + |v_j|^2)$ of a pair of particles `i` and `j`. -/
noncomputable def pairKineticEnergy (z : ThreeBodyState d) (i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (‖z.vel i‖ ^ 2 + ‖z.vel j‖ ^ 2)

theorem pairKineticEnergy_def (z : ThreeBodyState d) (i j : Fin 3) :
    pairKineticEnergy z i j = (1 / 2 : ℝ) * (‖z.vel i‖ ^ 2 + ‖z.vel j‖ ^ 2) := rfl

/-- Total kinetic energy $\frac{1}{2} \sum_i |v_i|^2$ of the three-particle system. -/
noncomputable def totalKineticEnergy (z : ThreeBodyState d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ‖z.vel i‖ ^ 2

theorem totalKineticEnergy_def (z : ThreeBodyState d) :
    totalKineticEnergy z = (1 / 2 : ℝ) * ∑ i : Fin 3, ‖z.vel i‖ ^ 2 := rfl

/-- Nonnegativity of `pairKineticEnergy`. -/
theorem pairKineticEnergy_nonneg (z : ThreeBodyState d) (i j : Fin 3) :
    0 ≤ pairKineticEnergy z i j := by rw [pairKineticEnergy_def]; positivity

/-- Nonnegativity of `totalKineticEnergy`. -/
theorem totalKineticEnergy_nonneg (z : ThreeBodyState d) : 0 ≤ totalKineticEnergy z := by
  rw [totalKineticEnergy_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =] theorem totalKineticEnergy_freeFlow (t : ℝ) (z : ThreeBodyState d) :
    totalKineticEnergy (freeFlow t z) = totalKineticEnergy z := by simp [totalKineticEnergy_def]

@[simp, grind =] theorem totalKineticEnergy_perm (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) :
    totalKineticEnergy (z.perm σ) = totalKineticEnergy z := by
  simp only [totalKineticEnergy_def, ThreeBodyState.perm_vel]
  congr 1; exact Equiv.sum_comp σ⁻¹ (fun k ↦ ‖z.vel k‖ ^ 2)

private lemma pairKineticEnergy_eq_decomp (z : ThreeBodyState d) {i j : Fin 3}
    (h : z.pos j ≠ z.pos i) :
    pairKineticEnergy z i j =
      (1 / 4 : ℝ) * ‖z.vel i + z.vel j‖ ^ 2 + (1 / 4 : ℝ) * ‖tangVel z i j‖ ^ 2 +
        (1 / 4 : ℝ) * normalVel z i j ^ 2 := by
  have hpar : ‖z.vel i‖ ^ 2 + ‖z.vel j‖ ^ 2 =
      (1 / 2 : ℝ) * (‖z.vel i + z.vel j‖ ^ 2 + ‖z.vel j - z.vel i‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm (z.vel j) (z.vel i)]; ring
  rw [pairKineticEnergy_def, hpar, norm_sq_relVel_eq_sq_normalVel_add_norm_sq_tangVel h]; ring

/-- Center-of-mass / normal–tangential decomposition of post-collisional pair kinetic energy for
all `r : ℝ`, `z.pos j ≠ z.pos i`, and `i ≠ j`. -/
theorem pairKineticEnergy_binaryCollision_decomp (r : ℝ) {i j : Fin 3} {z : ThreeBodyState d}
    (h : z.pos j ≠ z.pos i) (hij : i ≠ j) :
    pairKineticEnergy (binaryCollision r i j z) i j =
      (1 / 4 : ℝ) * ‖z.vel i + z.vel j‖ ^ 2 + (1 / 4 : ℝ) * ‖tangVel z i j‖ ^ 2 +
        (r ^ 2 / 4) * normalVel z i j ^ 2 := by
  have hpos : (binaryCollision r i j z).pos j ≠ (binaryCollision r i j z).pos i := by simpa using h
  rw [pairKineticEnergy_eq_decomp (binaryCollision r i j z) hpos,
    binaryCollision_momentum r hij z, binaryCollision_tangVel, binaryCollision_normalVel]; ring

/-- Exact pair kinetic-energy dissipation during a binary collision for all `r : ℝ`,
`z.pos j ≠ z.pos i`, and `i ≠ j`. -/
theorem pairKineticEnergy_binaryCollision (r : ℝ) {i j : Fin 3} {z : ThreeBodyState d}
    (h : z.pos j ≠ z.pos i) (hij : i ≠ j) :
    pairKineticEnergy (binaryCollision r i j z) i j =
      pairKineticEnergy z i j - ((1 - r ^ 2) / 4) * normalVel z i j ^ 2 := by
  rw [pairKineticEnergy_binaryCollision_decomp r h hij, pairKineticEnergy_eq_decomp z h]; ring

private lemma totalKineticEnergy_split (z : ThreeBodyState d) {i j : Fin 3} (hij : i ≠ j) :
    totalKineticEnergy z =
      pairKineticEnergy z i j + (1 / 2 : ℝ) * ‖z.vel (Pair.ofNe hij).other‖ ^ 2 := by
  rw [totalKineticEnergy_def, (Pair.ofNe hij).sum_fin_three]
  rcases Pair.fst_snd_ofNe hij with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;>
    · rw [hf, hs, pairKineticEnergy_def]; ring

/-- Exact total kinetic-energy change during a binary collision for all `r : ℝ`. -/
theorem totalKineticEnergy_binaryCollision (r : ℝ) (i j : Fin 3) (z : ThreeBodyState d) :
    totalKineticEnergy (binaryCollision r i j z) =
      totalKineticEnergy z - ((1 - r ^ 2) / 4) * normalVel z i j ^ 2 := by
  by_cases hij : i = j
  · subst hij; simp [binaryCollision_self]
  · by_cases hpos : z.pos j = z.pos i
    · have hω : contactDir z.pos i j = 0 := by simp [contactDir_def, hpos]
      rw [binaryCollision_of_pos_eq r z hpos]; simp [normalVel_def, hω]
    · let p := Pair.ofNe hij
      have hother : (binaryCollision r i j z).vel p.other = z.vel p.other := by
        rcases Pair.fst_snd_ofNe hij with ⟨hf, hs⟩ | ⟨hf, hs⟩
        · exact binaryCollision_vel_of_ne r
            (by rw [← hf]; exact p.other_ne_fst) (by rw [← hs]; exact p.other_ne_snd) z
        · exact binaryCollision_vel_of_ne r
            (by rw [← hs]; exact p.other_ne_snd) (by rw [← hf]; exact p.other_ne_fst) z
      rw [totalKineticEnergy_split (binaryCollision r i j z) hij,
        totalKineticEnergy_split z hij, hother, pairKineticEnergy_binaryCollision r hpos hij]; ring

/-- Total kinetic energy does not increase under `binaryCollision` when `r ∈ Set.Icc (-1) 1`. -/
theorem totalKineticEnergy_binaryCollision_le {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (i j : Fin 3) (z : ThreeBodyState d) :
    totalKineticEnergy (binaryCollision r i j z) ≤ totalKineticEnergy z := by
  rw [totalKineticEnergy_binaryCollision]
  have hrSq : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hdiss : 0 ≤ ((1 - r ^ 2) / 4) * normalVel z i j ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hrSq) (by norm_num)) (sq_nonneg _)
  linarith

end DynamicsAndEnergy

end Papers.arxiv_2402_13803
