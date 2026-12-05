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

public import Papers.arxiv_2411_10324.SphericalReduction.PlaneAndCoordinates

/-!
# Explicit Six-Branch Trigonometric and Vectorial Trilinear Spherical Reduction Maps

Second part of Section 4 of Dolmaire & Hübner-Rosenau (`arXiv:2411.10324`), covering:

- **Trigonometric invariance & 6-branch update (`SSectSpherReducTrigo`)**:
  `ab_invariance_inner_eq_zero`, `ac_invariance_inner_eq_zero`, `bc_invariance_inner_eq_zero`,
  `sphTrigPos`, `sphTrigProj`, `sphTrigVel`, `sphTrigStep`, normalization/orthogonality lemmas,
  `sphTrigStep_matches_collisionStep`, and `existsUnique_next_angles_of_sphTrig`.
- **Vectorial trilinear mapping (`\eqref{EQUATTriliSpherMappi}`)**: `sphNormal`,
  `trilinear_ab_aligned`, `trilinear_ac_aligned` (using `u(0) ∧ e_z` rather than the
  `u(0) ∧ e_y` misprint in the `a → c` display), and `trilinear_ac_wrong_eY_counterexample`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2411_10324

open Matrix WithLp Real
open scoped RealInnerProductSpace InnerProductSpace

private theorem euclidInner_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three]; ring
private theorem sin_pos_half {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) : 0 < sin θ :=
  sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
private theorem cos_pos_half {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) : 0 < cos θ :=
  cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
private theorem mem_Ioo_pi_of {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    φ ∈ Set.Ioo 0 π :=
  hφ.elim (fun h ↦ ⟨h.1, by linarith [h.2, pi_pos]⟩) (fun h ↦ ⟨by linarith [h.1, pi_pos], h.2⟩)

private theorem span_pair_eq_of_nonzero_shear {α β γ : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (p q p' q' : EuclideanSpace ℝ (Fin 3)) (hp' : p' = α • p) (hq' : q' = β • q + γ • p) :
    Submodule.span ℝ {p, q} = Submodule.span ℝ {p', q'} := by
  have hmem (u v : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
      a • u + b • v ∈ Submodule.span ℝ {u, v} :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> rintro x (rfl | rfl)
  · rw [show x = α⁻¹ • p' + (0 : ℝ) • q' by simp [hp', smul_smul, inv_mul_cancel₀ hα]]
    exact hmem _ _ _ _
  · rw [show x = (-(γ * β⁻¹ * α⁻¹)) • p' + β⁻¹ • q' by
      rw [hp', hq']; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hα, hβ]; ring]; exact hmem _ _ _ _
  · rw [hp', show α • p = α • p + (0 : ℝ) • q by simp]; exact hmem _ _ _ _
  · rw [hq', add_comm]; exact hmem _ _ _ _

private theorem exists_angle_of_pos_second {c₁ c₂ R : ℝ} (hR : 0 < R) (hc₂ : 0 < c₂)
    (hsq : c₁ ^ 2 + c₂ ^ 2 = R ^ 2) :
    ∃ φ ∈ Set.Ioo 0 π, cos φ = c₁ / R ∧ sin φ = c₂ / R := by
  have hlt : |c₁ / R| < 1 := by
    rw [abs_div, abs_of_pos hR, div_lt_one hR]
    have : |c₁| ^ 2 < R ^ 2 := by rw [← hsq, sq_abs]; linarith [sq_pos_of_pos hc₂]
    nlinarith [abs_nonneg c₁]
  obtain ⟨hn, hp⟩ := abs_lt.mp hlt
  refine ⟨arccos (c₁ / R), ⟨arccos_pos.mpr hp, arccos_lt_pi.mpr hn⟩, cos_arccos hn.le hp.le, ?_⟩
  rw [sin_arccos, show 1 - (c₁ / R) ^ 2 = (c₂ / R) ^ 2 by field_simp [hR.ne']; linarith,
    sqrt_sq (div_pos hc₂ hR).le]

/-! ### Explicit trigonometric invariance identities & 6-branch map -/

section TrigonometricUpdateMap

/-- Trigonometric plane-invariance identity for `a → b`. -/
theorem ab_invariance_inner_eq_zero (r θ φ : ℝ) :
    ⟪collisionOp r .b (sphPos .a θ),
      euclidCross !₂[sin φ * cos θ, 0, cos φ] (collisionOp r .b (sphVel .a θ φ 0))⟫_ℝ = 0 := by
  rw [euclidInner_eq]; simp; linear_combination r * cos φ * sin φ * cos θ * sin_sq_add_cos_sq θ
/-- Trigonometric plane-invariance identity for `a → c`. -/
theorem ac_invariance_inner_eq_zero (r θ φ : ℝ) :
    ⟪collisionOp r .c (sphPos .a θ),
      euclidCross !₂[-sin φ * sin θ, cos φ, 0] (collisionOp r .c (sphVel .a θ φ 0))⟫_ℝ = 0 := by
  rw [euclidInner_eq]; simp; linear_combination -r * cos φ * sin φ * sin θ * sin_sq_add_cos_sq θ
/-- Trigonometric plane-invariance identity for `b → c`. -/
theorem bc_invariance_inner_eq_zero (r θ φ : ℝ) :
    ⟪collisionOp r .c (sphPos .b θ),
      euclidCross !₂[cos φ, sin φ * cos θ, 0] (collisionOp r .c (sphVel .b θ φ 0))⟫_ℝ = 0 := by
  rw [euclidInner_eq]; simp; linear_combination r * cos φ * sin φ * cos θ * sin_sq_add_cos_sq θ

/-- Normalized post-collision spherical position vector for all six transition branches. -/
noncomputable def sphTrigPos (ct : CollisionType) (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  match ct with
  | .a => if 0 < cos φ then
      (1 / √(cos θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)) • !₂[cos θ * sin φ, 0, cos φ]
    else (1 / √(sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)) • !₂[sin θ * sin φ, -cos φ, 0]
  | .b => if 0 < cos φ then
      (1 / √(cos φ ^ 2 + cos θ ^ 2 * sin φ ^ 2)) • !₂[cos φ, cos θ * sin φ, 0]
    else (1 / √(sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)) • !₂[0, sin θ * sin φ, -cos φ]
  | .c => if 0 < cos φ then
      (1 / √(cos φ ^ 2 + cos θ ^ 2 * sin φ ^ 2)) • !₂[0, cos φ, cos θ * sin φ]
    else (1 / √(cos φ ^ 2 + sin θ ^ 2 * sin φ ^ 2)) • !₂[-cos φ, 0, sin θ * sin φ]
theorem sphTrigPos_def (ct : CollisionType) (θ φ : ℝ) : sphTrigPos ct θ φ = match ct with
    | .a => if 0 < cos φ then
        (1 / √(cos θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)) • !₂[cos θ * sin φ, 0, cos φ]
      else (1 / √(sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)) • !₂[sin θ * sin φ, -cos φ, 0]
    | .b => if 0 < cos φ then
        (1 / √(cos φ ^ 2 + cos θ ^ 2 * sin φ ^ 2)) • !₂[cos φ, cos θ * sin φ, 0]
      else (1 / √(sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)) • !₂[0, sin θ * sin φ, -cos φ]
    | .c => if 0 < cos φ then
        (1 / √(cos φ ^ 2 + cos θ ^ 2 * sin φ ^ 2)) • !₂[0, cos φ, cos θ * sin φ]
      else (1 / √(cos φ ^ 2 + sin θ ^ 2 * sin φ ^ 2)) • !₂[-cos φ, 0, sin θ * sin φ] := by rfl
@[simp] theorem sphTrigPos_ab {θ φ : ℝ} (hφ : 0 < cos φ) : sphTrigPos .a θ φ =
    (1 / √(cos θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)) • !₂[cos θ * sin φ, 0, cos φ] := by
  simp [sphTrigPos_def, hφ]
@[simp] theorem sphTrigPos_ac {θ φ : ℝ} (hφ : cos φ < 0) : sphTrigPos .a θ φ =
    (1 / √(sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)) • !₂[sin θ * sin φ, -cos φ, 0] := by
  simp [sphTrigPos_def, hφ.not_gt]
@[simp] theorem sphTrigPos_bc {θ φ : ℝ} (hφ : 0 < cos φ) : sphTrigPos .b θ φ =
    (1 / √(cos φ ^ 2 + cos θ ^ 2 * sin φ ^ 2)) • !₂[cos φ, cos θ * sin φ, 0] := by
  simp [sphTrigPos_def, hφ]
@[simp] theorem sphTrigPos_ba {θ φ : ℝ} (hφ : cos φ < 0) : sphTrigPos .b θ φ =
    (1 / √(sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)) • !₂[0, sin θ * sin φ, -cos φ] := by
  simp [sphTrigPos_def, hφ.not_gt]
@[simp] theorem sphTrigPos_ca {θ φ : ℝ} (hφ : 0 < cos φ) : sphTrigPos .c θ φ =
    (1 / √(cos φ ^ 2 + cos θ ^ 2 * sin φ ^ 2)) • !₂[0, cos φ, cos θ * sin φ] := by
  simp [sphTrigPos_def, hφ]
@[simp] theorem sphTrigPos_cb {θ φ : ℝ} (hφ : cos φ < 0) : sphTrigPos .c θ φ =
    (1 / √(cos φ ^ 2 + sin θ ^ 2 * sin φ ^ 2)) • !₂[-cos φ, 0, sin θ * sin φ] := by
  simp [sphTrigPos_def, hφ.not_gt]

/-- Unnormalized tangent projection `K q(0) - ⟪K q(0), p(t₁)⟫ • p(t₁)` onto `p(t₁)⊥`. -/
noncomputable def sphTrigProj (r : ℝ) (ct : CollisionType) (θ φ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let v := collisionOp r (sphNextType ct φ) (sphVel ct θ φ 0)
  v - ⟪v, sphTrigPos ct θ φ⟫_ℝ • sphTrigPos ct θ φ
theorem sphTrigProj_def (r : ℝ) (ct : CollisionType) (θ φ : ℝ) : sphTrigProj r ct θ φ =
    collisionOp r (sphNextType ct φ) (sphVel ct θ φ 0) -
      ⟪collisionOp r (sphNextType ct φ) (sphVel ct θ φ 0), sphTrigPos ct θ φ⟫_ℝ •
        sphTrigPos ct θ φ := by rfl
/-- Normalized post-collision tangent velocity vector `q(t₁)` of the trigonometric map. -/
noncomputable def sphTrigVel (r : ℝ) (ct : CollisionType) (θ φ : ℝ) :
    EuclideanSpace ℝ (Fin 3) := (1 / ‖sphTrigProj r ct θ φ‖) • sphTrigProj r ct θ φ
theorem sphTrigVel_def (r : ℝ) (ct : CollisionType) (θ φ : ℝ) :
    sphTrigVel r ct θ φ = (1 / ‖sphTrigProj r ct θ φ‖) • sphTrigProj r ct θ φ := by rfl
/-- Explicit 6-branch trigonometric spherical step `(c_k, θ_k, φ_k) ↦ (c_{k+1}, p₁, q₁)`. -/
noncomputable def sphTrigStep (r : ℝ) (ct : CollisionType) (θ φ : ℝ) :
    CollisionType × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (sphNextType ct φ, sphTrigPos ct θ φ, sphTrigVel r ct θ φ)
theorem sphTrigStep_def (r : ℝ) (ct : CollisionType) (θ φ : ℝ) :
    sphTrigStep r ct θ φ = (sphNextType ct φ, sphTrigPos ct θ φ, sphTrigVel r ct θ φ) := by rfl

@[simp] theorem norm_sphTrigPos (ct : CollisionType) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    ‖sphTrigPos ct θ φ‖ = 1 := by
  have hcosθ := cos_pos_half hθ; have hsinθ := sin_pos_half hθ
  have hsinφ := sin_pos_of_mem_Ioo (mem_Ioo_pi_of hφ)
  have hnorm (x y z : ℝ) (hp : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
      ‖(1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]‖ = 1 := by
    have hs : 0 < √(x ^ 2 + y ^ 2 + z ^ 2) := sqrt_pos.mpr hp
    have hv : ‖(!₂[x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = √(x ^ 2 + y ^ 2 + z ^ 2) :=
      (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
        (by rw [← real_inner_self_eq_norm_sq, sq_sqrt hp.le, euclidInner_eq]; simp; ring)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hs), hv,
      one_div_mul_cancel hs.ne']
  rcases hφ with hφ_p | hφ_n
  · have hcφ := cos_pos_half hφ_p; cases ct
    · simpa [sphTrigPos_ab hcφ, mul_pow] using hnorm (cos θ * sin φ) 0 (cos φ) (by positivity)
    · simpa [sphTrigPos_bc hcφ, mul_pow, add_comm] using
        hnorm (cos φ) (cos θ * sin φ) 0 (by positivity)
    · simpa [sphTrigPos_ca hcφ, mul_pow] using hnorm 0 (cos φ) (cos θ * sin φ) (by positivity)
  · have hcφ := cos_neg_of_mem_Ioo_half_pi_pi hφ_n; have hcs : 0 < cos φ ^ 2 := sq_pos_of_neg hcφ
    cases ct
    · simpa [sphTrigPos_ac hcφ, mul_pow] using hnorm (sin θ * sin φ) (-cos φ) 0 (by positivity)
    · simpa [sphTrigPos_ba hcφ, mul_pow] using hnorm 0 (sin θ * sin φ) (-cos φ) (by positivity)
    · simpa [sphTrigPos_cb hcφ, mul_pow, add_comm] using
        hnorm (-cos φ) 0 (sin θ * sin φ) (by positivity)

theorem sphTrigPos_contact (ct : CollisionType) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    sphTrigPos ct θ φ (sphNextType ct φ).pairIndex = 0 ∧
      ∀ j ≠ (sphNextType ct φ).pairIndex, 0 < sphTrigPos ct θ φ j := by
  have hcosθ := cos_pos_half hθ; have hsinθ := sin_pos_half hθ
  have hsinφ := sin_pos_of_mem_Ioo (mem_Ioo_pi_of hφ)
  rcases hφ with hφ_p | hφ_n
  · have hcφ := cos_pos_half hφ_p
    cases ct <;>
      simp only [sphNextType_of_cos_pos _ hcφ, nextTypePos_a, nextTypePos_b, nextTypePos_c,
        CollisionType.pairIndex_a, CollisionType.pairIndex_b, CollisionType.pairIndex_c,
        sphTrigPos_ab hcφ, sphTrigPos_bc hcφ, sphTrigPos_ca hcφ] <;>
      refine ⟨by simp, fun j hj ↦ ?_⟩ <;> fin_cases j <;> (try exact absurd rfl hj) <;>
      simp only [one_div, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply,
        cons_val_zero, cons_val_one, cons_val, smul_eq_mul] <;> positivity
  · have hcφ := cos_neg_of_mem_Ioo_half_pi_pi hφ_n
    have hneg : 0 < -cos φ := neg_pos.mpr hcφ; have hcs : 0 < cos φ ^ 2 := sq_pos_of_neg hcφ
    cases ct <;>
      simp only [sphNextType_of_cos_neg _ hcφ, nextTypeNeg_a, nextTypeNeg_b, nextTypeNeg_c,
        CollisionType.pairIndex_a, CollisionType.pairIndex_b, CollisionType.pairIndex_c,
        sphTrigPos_ac hcφ, sphTrigPos_ba hcφ, sphTrigPos_cb hcφ] <;>
      refine ⟨by simp, fun j hj ↦ ?_⟩ <;> fin_cases j <;> (try exact absurd rfl hj) <;>
      simp only [one_div, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply,
        cons_val_zero, cons_val_one, cons_val, smul_eq_mul] <;> positivity

@[simp] theorem inner_sphTrigProj_sphTrigPos (r : ℝ) (ct : CollisionType) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    ⟪sphTrigProj r ct θ φ, sphTrigPos ct θ φ⟫_ℝ = 0 := by
  rw [sphTrigProj_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_sphTrigPos ct hθ hφ, one_pow, mul_one, sub_self]

theorem sphTrigProj_pos_at_contact {r : ℝ} (hr : 0 < r) (ct : CollisionType) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    0 < sphTrigProj r ct θ φ (sphNextType ct φ).pairIndex := by
  have hcosθ := cos_pos_half hθ; have hsinθ := sin_pos_half hθ
  rw [sphTrigProj_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    (sphTrigPos_contact ct hθ hφ).1, mul_zero, sub_zero]
  rcases hφ with hφ_p | hφ_n
  · have hcφ := cos_pos_half hφ_p; rw [sphNextType_of_cos_pos ct hcφ]
    have hop : collisionOp r (nextTypePos ct) (sphVel ct θ φ 0) (nextTypePos ct).pairIndex =
        -r * sphVel ct θ φ 0 (nextTypePos ct).pairIndex := by cases ct <;> simp
    rw [hop, sphVel_nextTypePos, zero_mul, add_zero]; nlinarith [mul_pos hr (mul_pos hsinθ hcφ)]
  · have hcφ := cos_neg_of_mem_Ioo_half_pi_pi hφ_n; rw [sphNextType_of_cos_neg ct hcφ]
    have hop : collisionOp r (nextTypeNeg ct) (sphVel ct θ φ 0) (nextTypeNeg ct).pairIndex =
        -r * sphVel ct θ φ 0 (nextTypeNeg ct).pairIndex := by cases ct <;> simp
    rw [hop, sphVel_nextTypeNeg, zero_mul, add_zero]
    nlinarith [mul_pos hr (mul_pos hcosθ (neg_pos.mpr hcφ))]

theorem sphTrigProj_ne_zero {r : ℝ} (hr : 0 < r) (ct : CollisionType) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    sphTrigProj r ct θ φ ≠ 0 := fun heq ↦ by
  have hpos := sphTrigProj_pos_at_contact hr ct hθ hφ; rw [heq] at hpos; simp at hpos
theorem norm_sphTrigVel {r : ℝ} (hr : 0 < r) (ct : CollisionType) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    ‖sphTrigVel r ct θ φ‖ = 1 := by
  have hpos : 0 < ‖sphTrigProj r ct θ φ‖ := norm_pos_iff.mpr (sphTrigProj_ne_zero hr ct hθ hφ)
  rw [sphTrigVel_def, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos),
    one_div_mul_cancel hpos.ne']
theorem inner_sphTrigVel_sphTrigPos (r : ℝ) (ct : CollisionType) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    ⟪sphTrigVel r ct θ φ, sphTrigPos ct θ φ⟫_ℝ = 0 := by
  rw [sphTrigVel_def, real_inner_smul_left, inner_sphTrigProj_sphTrigPos r ct hθ hφ, mul_zero]
theorem sphTrigVel_pos_at_contact {r : ℝ} (hr : 0 < r) (ct : CollisionType) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    0 < sphTrigVel r ct θ φ (sphNextType ct φ).pairIndex := by
  have hn : 0 < ‖sphTrigProj r ct θ φ‖ := norm_pos_iff.mpr (sphTrigProj_ne_zero hr ct hθ hφ)
  rw [sphTrigVel_def, PiLp.smul_apply, smul_eq_mul]
  exact mul_pos (one_div_pos.mpr hn) (sphTrigProj_pos_at_contact hr ct hθ hφ)

private theorem ray_eq_norm_smul_of_scaled {p v : EuclideanSpace ℝ (Fin 3)} {d s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hv : ‖v‖ = 1) (heq : d • p = s • v) : p = ‖p‖ • v := by
  have hp : p = (s / d) • v := by
    rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  have hn : ‖p‖ = s / d := by
    rw [hp, norm_smul, hv, Real.norm_eq_abs, abs_of_pos (div_pos hs hd), mul_one]
  rwa [hn]

private theorem sphTrigPos_ray_eq_zero {ct : CollisionType} {θ φ dt₀ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π)
    (hdt₀ : dt₀ = -sphPos ct θ (sphNextType ct φ).pairIndex /
      sphVel ct θ φ 0 (sphNextType ct φ).pairIndex) :
    sphPos ct θ + dt₀ • sphVel ct θ φ 0 =
      ‖sphPos ct θ + dt₀ • sphVel ct θ φ 0‖ • sphTrigPos ct θ φ := by
  have hcosθ := cos_pos_half hθ; have hsinθ := sin_pos_half hθ
  rcases hφ with hφ_p | hφ_n
  · have hcφ := cos_pos_half hφ_p; have hden : 0 < sin θ * cos φ := mul_pos hsinθ hcφ
    set s := √(cos θ ^ 2 * sin φ ^ 2 + cos φ ^ 2); have hs : 0 < s := sqrt_pos.mpr (by positivity)
    have hdt_v : dt₀ = cos θ / (sin θ * cos φ) := by
      rw [hdt₀, sphNextType_of_cos_pos ct hcφ, sphPos_nextTypePos, sphVel_nextTypePos]; simp
    refine ray_eq_norm_smul_of_scaled hden hs (norm_sphTrigPos ct hθ (Or.inl hφ_p)) ?_
    rw [hdt_v, smul_add, smul_smul, mul_div_cancel₀ _ hden.ne']
    cases ct <;>
      simp only [sphTrigPos_ab hcφ, sphTrigPos_bc hcφ, sphTrigPos_ca hcφ, smul_smul,
        show √(cos θ ^ 2 * sin φ ^ 2 + cos φ ^ 2) = s from rfl,
        show √(cos φ ^ 2 + cos θ ^ 2 * sin φ ^ 2) = s by rw [add_comm],
        mul_one_div_cancel hs.ne', one_smul] <;>
      ext i <;> fin_cases i <;>
      simp only [sphPos_a, sphPos_b, sphPos_c, sphVel_a, sphVel_b, sphVel_c,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, cons_val_zero, cons_val_one, cons_val, zero_mul,
        mul_zero, add_zero, zero_add] <;>
      (first | ring1 | linear_combination cos φ * sin_sq_add_cos_sq θ)
  · have hcφ := cos_neg_of_mem_Ioo_half_pi_pi hφ_n; have hden : 0 < -cos θ * cos φ := by nlinarith
    set s := √(sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2); have hcs : 0 < cos φ ^ 2 := sq_pos_of_neg hcφ
    have hs : 0 < s := sqrt_pos.mpr (by positivity)
    have hdt_v : dt₀ = sin θ / (-cos θ * cos φ) := by
      rw [hdt₀, sphNextType_of_cos_neg ct hcφ, sphPos_nextTypeNeg, sphVel_nextTypeNeg]
      simp only [zero_mul, add_zero]; field_simp [hcosθ.ne', hcφ.ne]
    refine ray_eq_norm_smul_of_scaled hden hs (norm_sphTrigPos ct hθ (Or.inr hφ_n)) ?_
    rw [hdt_v, smul_add, smul_smul, mul_div_cancel₀ _ hden.ne']
    cases ct <;>
      simp only [sphTrigPos_ac hcφ, sphTrigPos_ba hcφ, sphTrigPos_cb hcφ, smul_smul,
        show √(sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2) = s from rfl,
        show √(cos φ ^ 2 + sin θ ^ 2 * sin φ ^ 2) = s by rw [add_comm],
        mul_one_div_cancel hs.ne', one_smul] <;>
      ext i <;> fin_cases i <;>
      simp only [sphPos_a, sphPos_b, sphPos_c, sphVel_a, sphVel_b, sphVel_c,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, cons_val_zero, cons_val_one, cons_val, zero_mul,
        mul_zero, add_zero, zero_add] <;>
      (first | ring1 | linear_combination -cos φ * sin_sq_add_cos_sq θ)

/-- Equivalence between a physical `IsCollisionStep` from `(sphPos ct θ, sphVel ct θ φ lam)`
and the normalized trigonometric map `(sphTrigPos ct θ φ, sphTrigVel r ct θ φ)`. -/
theorem sphTrigStep_matches_collisionStep {r : ℝ} (hr : 0 < r) {ct : CollisionType}
    {θ φ lam : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2))
    (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π)
    {p₁ q₁ : EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (hstep : IsCollisionStep r (sphPos ct θ) (sphVel ct θ φ lam) p₁ q₁ dt) :
    p₁ = ‖p₁‖ • sphTrigPos ct θ φ ∧ 0 < ‖p₁‖ ∧
      Submodule.span ℝ {p₁, q₁} = Submodule.span ℝ {sphTrigPos ct θ φ, sphTrigVel r ct θ φ} := by
  obtain ⟨p₀, q₀, dt₀, hstep₀⟩ := exists_isBinaryCollisionStep_sphVel_zero r ct hθ hφ
  obtain ⟨hpos_c, _, hp₁_eq, _, _, hspan_eq⟩ := collisionStep_ray_and_span_invariant
    (γ := lam) hstep₀.isCollisionStep hstep one_pos (by simp) one_pos
    (by simp [sphVel_def, add_assoc])
  obtain ⟨_, _, _, _, hdt₀_eq, hp₀_def, hpos₀, hq₀_def⟩ :=
    (isBinaryCollisionStep_iff _ _ _ _ _ _ _).mp hstep₀
  have hp₀_eq : p₀ = ‖p₀‖ • sphTrigPos ct θ φ := hp₀_def ▸ sphTrigPos_ray_eq_zero hθ hφ hdt₀_eq
  have hnp₀ : 0 < ‖p₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := hpos₀ ct.pairIndex
      fun heq ↦ (sphNextType_ne ct φ).symm (CollisionType.pairIndex_injective heq)
    rw [h0] at this; simp at this
  have hnp₁ : 0 < ‖p₁‖ := by
    rw [hp₁_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos_c]; exact mul_pos hpos_c hnp₀
  have hp₁_trig : p₁ = ‖p₁‖ • sphTrigPos ct θ φ := by
    have hnorm : (1 + lam * dt) * ‖p₀‖ = ‖p₁‖ := by
      rw [hp₁_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos_c]
    conv_lhs => rw [hp₁_eq, hp₀_eq, smul_smul, hnorm]
  have hproj_ne : ‖sphTrigProj r ct θ φ‖ ≠ 0 :=
    (norm_pos_iff.mpr (sphTrigProj_ne_zero hr ct hθ hφ)).ne'
  have hq_rel : sphTrigVel r ct θ φ = (1 / ‖sphTrigProj r ct θ φ‖) • q₀ +
      (-(⟪q₀, sphTrigPos ct θ φ⟫_ℝ / ‖sphTrigProj r ct θ φ‖)) • sphTrigPos ct θ φ := by
    rw [sphTrigVel_def, sphTrigProj_def, ← hq₀_def, smul_sub, smul_smul, sub_eq_add_neg, neg_smul]
    ring_nf
  have hspan_trig := (span_pair_eq_of_nonzero_shear (inv_ne_zero hnp₀.ne') one_ne_zero
    p₀ q₀ (sphTrigPos ct θ φ) q₀ ((inv_smul_eq_iff₀ hnp₀.ne').mpr hp₀_eq).symm
    (by rw [one_smul, zero_smul, add_zero])).trans
    (span_pair_eq_of_nonzero_shear one_ne_zero (one_div_ne_zero hproj_ne)
      (sphTrigPos ct θ φ) q₀ (sphTrigPos ct θ φ) (sphTrigVel r ct θ φ) (by rw [one_smul]) hq_rel)
  exact ⟨hp₁_trig, hnp₁, hspan_eq.symm.trans hspan_trig⟩

/-- Every trigonometric update defines unique angles `θ' ∈ (0, π/2)` and `φ' ∈ (0, π)`. -/
theorem existsUnique_next_angles_of_sphTrig {r : ℝ} (hr : 0 < r) (ct : CollisionType)
    {θ φ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2))
    (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    ∃! p : ℝ × ℝ, p.1 ∈ Set.Ioo 0 (π / 2) ∧ p.2 ∈ Set.Ioo 0 π ∧
      sphPos (sphNextType ct φ) p.1 = sphTrigPos ct θ φ ∧
      sphVel (sphNextType ct φ) p.1 p.2 0 = sphTrigVel r ct θ φ := by
  set ct' := sphNextType ct φ; obtain ⟨hp0, hp_pos⟩ := sphTrigPos_contact ct hθ hφ
  obtain ⟨θ', ⟨hθ'_m, hθ'_eq⟩, hθ'_u⟩ := existsUnique_sphPos_of_contact ct'
    (by simp [norm_sphTrigPos ct hθ hφ]) hp0 hp_pos
  have hq_perp : ⟪sphTrigVel r ct θ φ, sphPos ct' θ'⟫_ℝ = 0 := by
    rw [hθ'_eq]; exact inner_sphTrigVel_sphTrigPos r ct hθ hφ
  set c₁ := ⟪sphTrigVel r ct θ φ, sphTanE1 ct' θ'⟫_ℝ
  set c₂ := ⟪sphTrigVel r ct θ φ, sphTanE2 ct'⟫_ℝ
  have hc₂ : 0 < c₂ := by simpa [c₂, inner_sphTanE2] using sphTrigVel_pos_at_contact hr ct hθ hφ
  have hdec := eq_sum_sphBasis ct' θ' (sphTrigVel r ct θ φ)
  rw [hq_perp, zero_smul, add_zero] at hdec
  have hnorm_d : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    have h12 : ⟪sphTanE2 ct', sphTanE1 ct' θ'⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_sphTanE1_sphTanE2]
    have h1 : ‖sphTrigVel r ct θ φ‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
      conv_lhs => rw [hdec]; rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_sphTanE1_self, inner_sphTanE2_self, inner_sphTanE1_sphTanE2, h12]; ring
    rw [norm_sphTrigVel hr ct hθ hφ, one_pow] at h1; exact h1.symm
  obtain ⟨φ', hφ'_m, hcos_φ', hsin_φ'⟩ :=
    exists_angle_of_pos_second one_pos hc₂ (by simpa using hnorm_d)
  have hφ'_eq : sphVel ct' θ' φ' 0 = sphTrigVel r ct θ φ := by
    rw [sphVel_def, zero_smul, add_zero, hcos_φ', hsin_φ']; simp only [div_one]; exact hdec.symm
  refine ⟨(θ', φ'), ⟨hθ'_m, hφ'_m, hθ'_eq, hφ'_eq⟩, fun ⟨θ'', φ''⟩ ⟨hθ'', hφ'', hp, hq⟩ ↦ ?_⟩
  have hs := hθ'_u θ'' ⟨hθ'', hp⟩; subst hs
  exact Prod.ext rfl (sphVel_zero_injOn ct' θ'' ⟨hφ''.1.le, hφ''.2.le⟩
    ⟨hφ'_m.1.le, hφ'_m.2.le⟩ (hq.trans hφ'_eq.symm))

end TrigonometricUpdateMap

/-! ### Vectorial trilinear spherical reduction mapping -/

section VectorialTrilinearMapping

/-- Oriented unit normal `u(0) = p(0) ∧ q(0)` to the conserved plane `P(0)`. -/
noncomputable def sphNormal (ct : CollisionType) (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  euclidCross (sphPos ct θ) (sphVel ct θ φ 0)
theorem sphNormal_def (ct : CollisionType) (θ φ : ℝ) :
    sphNormal ct θ φ = euclidCross (sphPos ct θ) (sphVel ct θ φ 0) := by rfl
theorem sphNormal_eq (ct : CollisionType) (θ φ : ℝ) :
    sphNormal ct θ φ = cos φ • sphTanE2 ct - sin φ • sphTanE1 ct θ := by
  rw [sphNormal_def, sphVel_def, zero_smul, add_zero, euclidCross_add_right,
    euclidCross_smul_right, euclidCross_smul_right, euclidCross_sphPos_sphTanE1,
    euclidCross_anticomm (sphPos ct θ), euclidCross_sphTanE2_sphPos, smul_neg, sub_eq_add_neg]
@[simp] theorem sphNormal_a_eq (θ φ : ℝ) :
    sphNormal .a θ φ = !₂[cos φ, sin θ * sin φ, -cos θ * sin φ] := by
  rw [sphNormal_eq]; ext i; fin_cases i <;> simp <;> ring
theorem inner_sphTanE2_nextTypePos_sphNormal (ct : CollisionType) (θ φ : ℝ) :
    ⟪sphTanE2 (nextTypePos ct), sphNormal ct θ φ⟫_ℝ = sin θ * sin φ := by
  rw [sphNormal_eq, euclidInner_eq]; cases ct <;> simp <;> ring
theorem euclidCross_sphTanE2_a_sphNormal (θ φ : ℝ) :
    euclidCross (sphTanE2 .a) (sphNormal .a θ φ) = sin φ • sphPos .a θ := by
  ext i; fin_cases i <;> simp <;> ring
theorem euclidCross_sphNormal_sphPos (ct : CollisionType) (θ φ : ℝ) :
    euclidCross (sphNormal ct θ φ) (sphPos ct θ) = sphVel ct θ φ 0 := by
  rw [sphNormal_eq, sub_eq_add_neg, ← neg_smul, euclidCross_add_left, euclidCross_smul_left,
    euclidCross_smul_left, euclidCross_sphTanE2_sphPos, euclidCross_anticomm (sphTanE1 ct θ),
    euclidCross_sphPos_sphTanE1, smul_neg, neg_smul, neg_neg, sphVel_def, zero_smul, add_zero]
theorem euclidCross_sphNormal_a_eY (θ φ : ℝ) :
    euclidCross (sphNormal .a θ φ) (sphTanE2 .b) = !₂[cos θ * sin φ, 0, cos φ] := by
  ext i; fin_cases i <;> simp
theorem euclidCross_sphNormal_a_eZ (θ φ : ℝ) :
    euclidCross (sphNormal .a θ φ) (sphTanE2 .c) = !₂[sin θ * sin φ, -cos φ, 0] := by
  ext i; fin_cases i <;> simp

private theorem trilinear_aligned_common {r s : ℝ} (hr : 0 < r) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π)
    (hs : 0 < s) (pTilde : EuclideanSpace ℝ (Fin 3)) (hpTilde : pTilde = s • sphTrigPos .a θ φ) :
    let u₀ := sphNormal .a θ φ
    let qTilde :=
      collisionOp r (sphNextType .a φ) (euclidCross u₀ (euclidCross (sphTanE2 .a) u₀))
    ∃ c : ℝ, 0 < c ∧ euclidCross pTilde qTilde =
      c • euclidCross (sphTrigPos .a θ φ) (sphTrigVel r .a θ φ) := by
  have hsinφ := sin_pos_of_mem_Ioo (mem_Ioo_pi_of hφ)
  have hq_rec : euclidCross (sphNormal .a θ φ)
      (euclidCross (sphTanE2 .a) (sphNormal .a θ φ)) = sin φ • sphVel .a θ φ 0 := by
    rw [euclidCross_sphTanE2_a_sphNormal, euclidCross_smul_right, euclidCross_sphNormal_sphPos]
  have hproj_pos : 0 < ‖sphTrigProj r .a θ φ‖ :=
    norm_pos_iff.mpr (sphTrigProj_ne_zero hr .a hθ hφ)
  have hdecomp : collisionOp r (sphNextType .a φ) (sphVel .a θ φ 0) =
      ‖sphTrigProj r .a θ φ‖ • sphTrigVel r .a θ φ +
        ⟪collisionOp r (sphNextType .a φ) (sphVel .a θ φ 0), sphTrigPos .a θ φ⟫_ℝ •
          sphTrigPos .a θ φ := by
    rw [sphTrigVel_def, smul_smul, mul_one_div_cancel hproj_pos.ne', one_smul, sphTrigProj_def,
      sub_add_cancel]
  refine ⟨s * sin φ * ‖sphTrigProj r .a θ φ‖, mul_pos (mul_pos hs hsinφ) hproj_pos, ?_⟩
  rw [hpTilde, hq_rec, map_smul, hdecomp, euclidCross_smul_left, euclidCross_smul_right,
    euclidCross_add_right, euclidCross_smul_right, euclidCross_smul_right, euclidCross_self,
    smul_zero, add_zero, smul_smul, smul_smul]

/-- Vectorial trilinear update for `a → b` (`0 < cos φ`). -/
theorem trilinear_ab_aligned {r : ℝ} (hr : 0 < r) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2)) :
    let u₀ := sphNormal .a θ φ
    let pTilde := euclidCross u₀ (sphTanE2 .b)
    let qTilde := collisionOp r .b (euclidCross u₀ (euclidCross (sphTanE2 .a) u₀))
    ∃ c : ℝ, 0 < c ∧ euclidCross pTilde qTilde =
      c • euclidCross (sphTrigPos .a θ φ) (sphTrigVel r .a θ φ) := by
  have hcosφ := cos_pos_half hφ
  set s := √(cos θ ^ 2 * sin φ ^ 2 + cos φ ^ 2); have hs : 0 < s := sqrt_pos.mpr (by positivity)
  simpa [sphNextType_of_cos_pos .a hcosφ] using trilinear_aligned_common hr hθ (Or.inl hφ) hs
    (euclidCross (sphNormal .a θ φ) (sphTanE2 .b)) (by
      rw [euclidCross_sphNormal_a_eY, sphTrigPos_ab hcosφ, smul_smul, mul_one_div_cancel hs.ne',
        one_smul])

/-- Vectorial trilinear update for `a → c` (`cos φ < 0`, using `u(0) ∧ e_z` rather than the
`u(0) ∧ e_y` misprint in the source display). -/
theorem trilinear_ac_aligned {r : ℝ} (hr : 0 < r) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo (π / 2) π) :
    let u₀ := sphNormal .a θ φ
    let pTilde := euclidCross u₀ (sphTanE2 .c)
    let qTilde := collisionOp r .c (euclidCross u₀ (euclidCross (sphTanE2 .a) u₀))
    ∃ c : ℝ, 0 < c ∧ euclidCross pTilde qTilde =
      c • euclidCross (sphTrigPos .a θ φ) (sphTrigVel r .a θ φ) := by
  have hcosφ := cos_neg_of_mem_Ioo_half_pi_pi hφ
  set s := √(sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)
  have hcs : 0 < cos φ ^ 2 := sq_pos_of_neg hcosφ; have hs : 0 < s := sqrt_pos.mpr (by positivity)
  simpa [sphNextType_of_cos_neg .a hcosφ] using trilinear_aligned_common hr hθ (Or.inr hφ) hs
    (euclidCross (sphNormal .a θ φ) (sphTanE2 .c)) (by
      rw [euclidCross_sphNormal_a_eZ, sphTrigPos_ac hcosφ, smul_smul, mul_one_div_cancel hs.ne',
        one_smul])

/-- Counterexample showing that using `u(0) ∧ e_y` instead of `u(0) ∧ e_z` in the `a → c`
trilinear display yields a negative `z`-component whereas `sphTrigPos .a θ φ 2 = 0`, so the
vectors are not collinear. -/
theorem trilinear_ac_wrong_eY_counterexample :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo 0 (π / 2), ∃ φ ∈ Set.Ioo (π / 2) π,
      let u₀ := sphNormal .a θ φ
      let pWrong := euclidCross u₀ (sphTanE2 .b)
      let pTrue := sphTrigPos .a θ φ
      pWrong 2 < 0 ∧ pTrue 2 = 0 ∧ ¬ ∃ c : ℝ, pWrong = c • pTrue := by
  have hθ : π / 4 ∈ Set.Ioo 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  have hφ : 3 * π / 4 ∈ Set.Ioo (π / 2) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hcos : cos (3 * π / 4) < 0 := cos_neg_of_mem_Ioo_half_pi_pi hφ
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, π / 4, hθ, 3 * π / 4, hφ, ?_, ?_, ?_⟩
  · simp [hcos]
  · simp [sphTrigPos_ac hcos]
  · rintro ⟨c, hc⟩
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
    simp only [euclidCross_sphNormal_a_eY, sphTrigPos_ac hcos, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp, Fin.isValue, cons_val, mul_zero] at h2
    linarith [hcos]

/-- Non-associativity of the 3D cross product (`main.tex:803-805`). -/
theorem euclidCross_not_assoc :
    ∃ u v w : EuclideanSpace ℝ (Fin 3),
      euclidCross (euclidCross u v) w ≠ euclidCross u (euclidCross v w) := by
  refine ⟨!₂[1, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], fun h ↦ ?_⟩
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
  simp at h1

/-- Concrete trilinear-map non-associativity witness (`main.tex:803-805`): reassociating
`[u(0) ∧ e_y] ∧ qTilde` as `u(0) ∧ [e_y ∧ qTilde]` produces a different vector. -/
theorem trilinear_ab_reassociated_ne :
    let u₀ := sphNormal .a (π / 4) (π / 4)
    let qTilde := collisionOp (1 / 2) .b (euclidCross u₀ (euclidCross (sphTanE2 .a) u₀))
    euclidCross (euclidCross u₀ (sphTanE2 .b)) qTilde ≠
      euclidCross u₀ (euclidCross (sphTanE2 .b) qTilde) := by
  intro u₀ qTilde h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
  have h5 : (√2 : ℝ) ^ 5 = 4 * √2 := by
    calc (√2 : ℝ) ^ 5 = (√2 ^ 2) ^ 2 * √2 := by ring
      _ = 4 * √2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  simp [u₀, qTilde, cos_pi_div_four, sin_pi_div_four] at h2
  ring_nf at h2
  rw [h5] at h2
  linarith [sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end VectorialTrilinearMapping

end Papers.arxiv_2411_10324
