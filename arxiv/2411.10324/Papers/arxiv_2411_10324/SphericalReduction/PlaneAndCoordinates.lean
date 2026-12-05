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

public import Papers.arxiv_2411_10324.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Conserved-Plane Spherical Reduction and Angle Parameterization

First part of Section 4 of Dolmaire & Hübner-Rosenau (`arXiv:2411.10324`):

- **Conserved-plane spherical reduction (`THEORSpherical_Reduc`)**:
  `collisionStep_ray_and_span_invariant`, `unitSphere_initial_alignment`, and
  `spherical_billiard_reduction`.
- **Spherical angle coordinates & binary step reduction**: `sphPos`, `sphTanE1`, `sphTanE2`,
  `sphVel`, `nextTypePos`, `nextTypeNeg`, `sphNextType`, orthonormal-basis and cross-product
  identities, inverse angle recovery (`existsUnique_sphPos_of_contact`,
  `exists_sphPos_sphVel_of_contact`), collision-time comparison `collisionTime_diff_formula`,
  `isBinaryCollisionStep_of_sphStep`, and `exists_isBinaryCollisionStep_sphVel_zero`.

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

/-! ### Conserved-plane spherical reduction -/

section PlaneInvariance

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

/-- One-step ray and span invariance for `IsCollisionStep` across all four collision branches,
including simultaneous `ac` collisions. -/
theorem collisionStep_ray_and_span_invariant {r α β γ : ℝ}
    {p q p₁ q₁ p' q' p'₁ q'₁ : EuclideanSpace ℝ (Fin 3)} {dt dt' : ℝ}
    (h : IsCollisionStep r p q p₁ q₁ dt) (h' : IsCollisionStep r p' q' p'₁ q'₁ dt')
    (hα : 0 < α) (hp' : p' = α • p) (hβ : 0 < β) (hq' : q' = β • q + γ • p) :
    0 < α + γ * dt' ∧ β * dt' = dt * (α + γ * dt') ∧ p'₁ = (α + γ * dt') • p₁ ∧
      q'₁ = ((α * dt) / dt') • q₁ + γ • p₁ ∧ (∀ j, p'₁ j = 0 ↔ p₁ j = 0) ∧
      Submodule.span ℝ {p₁, q₁} = Submodule.span ℝ {p'₁, q'₁} := by
  have hoct' := h'.inFirstOctant_right
  rcases (isCollisionStep_def _ _ _ _ _ _).mp h with ⟨hdt, _, _, hIoo, hp₁_eq, hcon, _, hcases⟩
  rcases (isCollisionStep_def _ _ _ _ _ _).mp h' with ⟨hdt', _, _, _, hp'₁_eq, hcon', _, hcases'⟩
  have hp'₁_lin : p'₁ = (α + γ * dt') • p + (β * dt') • q := by
    rw [hp'₁_eq, hp', hq']; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨i, hi⟩ := (hasContact_def p₁).mp hcon
  obtain ⟨_, hqi_neg, _⟩ := h.pos_neg_dt_of_eq_zero hi
  have hi_eq : p i + dt * q i = 0 := by simpa [hp₁_eq] using hi
  have hp'₁_i : p'₁ i = (β * dt' - dt * (α + γ * dt')) * q i := by
    simp only [hp'₁_lin, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (α + γ * dt') * hi_eq
  have hle : β * dt' ≤ dt * (α + γ * dt') := by nlinarith [(inFirstOctant_def p'₁).mp hoct' i]
  have hpos_c : 0 < α + γ * dt' := by nlinarith [mul_pos hβ hdt']
  set s : ℝ := (β * dt') / (α + γ * dt')
  have hp'₁_s : p'₁ = (α + γ * dt') • (p + s • q) := by
    rw [hp'₁_lin, smul_add, smul_smul, mul_div_cancel₀ _ hpos_c.ne']
  obtain ⟨j, hj⟩ := (hasContact_def p'₁).mp hcon'
  have hs_eq : s = dt := by
    refine le_antisymm ((div_le_iff₀ hpos_c).mpr (by linarith)) ?_
    by_contra hs_lt; push Not at hs_lt
    have hpos_j := (inStrictFirstOctant_def _).mp
      (hIoo s ⟨div_pos (mul_pos hβ hdt') hpos_c, hs_lt⟩) j
    have hj' : (α + γ * dt') * (p j + s * q j) = 0 := by
      have := hj; rw [hp'₁_s] at this; exact this
    have h0 := (mul_eq_zero.mp hj').resolve_left hpos_c.ne'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hpos_j; linarith
  have hdt_rel : β * dt' = dt * (α + γ * dt') := by linarith [(div_eq_iff hpos_c.ne').mp hs_eq]
  have hp'₁_scale : p'₁ = (α + γ * dt') • p₁ := by rw [hp'₁_s, hs_eq, ← hp₁_eq]
  have hz_iff : ∀ k, p'₁ k = 0 ↔ p₁ k = 0 := fun k ↦ by simp [hp'₁_scale, hpos_c.ne']
  have hq'_rw : q' = ((α * dt) / dt') • q + γ • p₁ := by
    rw [hq', show p = p₁ - dt • q by rw [hp₁_eq]; abel]; ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hdt'.ne']; linear_combination q i * hdt_rel
  have hq'₁_eq : q'₁ = ((α * dt) / dt') • q₁ + γ • p₁ := by
    rcases hcases with ⟨h0, h1, h2, hq₁⟩ | ⟨h0, h1, h2, hq₁⟩ |
        ⟨h0, h1, h2, hq₁⟩ | ⟨h0, h1, h2, hq₁⟩ <;>
      rcases hcases' with ⟨h'0, h'1, h'2, hq'₁⟩ | ⟨h'0, h'1, h'2, hq'₁⟩ |
        ⟨h'0, h'1, h'2, hq'₁⟩ | ⟨h'0, h'1, h'2, hq'₁⟩ <;>
      first
      | exact absurd ((hz_iff 0).mpr h0) h'0 | exact absurd ((hz_iff 0).mp h'0) h0
      | exact absurd ((hz_iff 1).mpr h1) h'1 | exact absurd ((hz_iff 1).mp h'1) h1
      | exact absurd ((hz_iff 2).mpr h2) h'2 | exact absurd ((hz_iff 2).mp h'2) h2
      | (simp only [hq'₁, hq'_rw, map_add, map_smul, hq₁]
         first
         | rw [collisionOp_ac_eq_self_of_apply_eq_zero r (p := p₁) h0 h2]
         | rw [collisionOp_eq_self_of_apply_eq_zero r .a (p := p₁) (by simpa using h0)]
         | rw [collisionOp_eq_self_of_apply_eq_zero r .b (p := p₁) (by simpa using h1)]
         | rw [collisionOp_eq_self_of_apply_eq_zero r .c (p := p₁) (by simpa using h2)])
  exact ⟨hpos_c, hdt_rel, hp'₁_scale, hq'₁_eq, hz_iff,
    span_pair_eq_of_nonzero_shear hpos_c.ne' (div_pos (mul_pos hα hdt) hdt').ne'
      p₁ q₁ p'₁ q'₁ hp'₁_scale hq'₁_eq⟩

/-- Unit-sphere initial alignment: two first-octant unit positions with identical contacts and
equal plane spans must coincide, and their outward initial velocities are positively sheared. -/
theorem unitSphere_initial_alignment {p₀ q₀ p'₀ q'₀ : EuclideanSpace ℝ (Fin 3)}
    (hp₀_sph : p₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hp'₀_sph : p'₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hp₀_oct : InFirstOctant p₀) (hp'₀_oct : InFirstOctant p'₀)
    (hcontact_eq : ∀ j, p₀ j = 0 ↔ p'₀ j = 0)
    (hq₀_out : ∀ i, p₀ i = 0 → 0 < q₀ i) (hq'₀_out : ∀ i, p'₀ i = 0 → 0 < q'₀ i)
    (hcon : HasContact p₀)
    (hspan : Submodule.span ℝ {p₀, q₀} = Submodule.span ℝ {p'₀, q'₀}) :
    p'₀ = p₀ ∧ ∃ β : ℝ, 0 < β ∧ ∃ γ : ℝ, q'₀ = β • q₀ + γ • p₀ := by
  have hp₀_n : ‖p₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp₀_sph
  have hp'₀_n : ‖p'₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp'₀_sph
  obtain ⟨i₀, hi₀⟩ := (hasContact_def p₀).mp hcon; have hi'₀ := (hcontact_eq i₀).mp hi₀
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
    (hspan ▸ Submodule.subset_span (Set.mem_insert _ _) : p'₀ ∈ Submodule.span ℝ {p₀, q₀})
  have hb_zero : b = 0 := by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i₀) hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi₀, hi'₀,
      mul_zero, zero_add] at hval
    exact (mul_eq_zero.mp hval).resolve_right (hq₀_out i₀ hi₀).ne'
  have hp'₀_a : p'₀ = a • p₀ := by rw [← hab, hb_zero, zero_smul, add_zero]
  have ha_abs : |a| = 1 := by
    have hn : ‖p'₀‖ = |a| * ‖p₀‖ := by rw [hp'₀_a, norm_smul, Real.norm_eq_abs]
    rw [hp'₀_n, hp₀_n, mul_one] at hn; exact hn.symm
  have ha_one : a = 1 := by
    rcases (abs_eq zero_le_one).mp ha_abs with rfl | rfl
    · rfl
    · obtain ⟨j, hj⟩ : ∃ j : Fin 3, 0 < p₀ j := by
        by_contra hnone; push Not at hnone
        have h0 : p₀ = 0 := by
          ext j; exact le_antisymm (hnone j) ((inFirstOctant_def p₀).mp hp₀_oct j)
        simp [h0] at hp₀_n
      have hj' : 0 ≤ (-1 : ℝ) * p₀ j := by
        simpa [hp'₀_a] using (inFirstOctant_def p'₀).mp hp'₀_oct j
      linarith
  obtain ⟨γ, β, hq'₀_comb⟩ := Submodule.mem_span_pair.mp
    (hspan ▸ Submodule.subset_span (by simp) : q'₀ ∈ Submodule.span ℝ {p₀, q₀})
  have hq'₀_eq : q'₀ = β • q₀ + γ • p₀ := by rw [← hq'₀_comb, add_comm]
  have hβ_pos : 0 < β := by
    have hval : q'₀ i₀ = β * q₀ i₀ := by
      simpa [hi₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i₀) hq'₀_eq
    exact (mul_pos_iff_of_pos_right (hq₀_out i₀ hi₀)).mp (hval ▸ hq'₀_out i₀ hi'₀)
  exact ⟨by rw [hp'₀_a, ha_one, one_smul], β, hβ_pos, γ, hq'₀_eq⟩

/-- Spherical billiard reduction theorem: two infinite collision trajectories starting on the unit
sphere with matching initial contacts and equal initial spans preserve their spanned planes and
contact sets at every collision step. -/
theorem spherical_billiard_reduction {r : ℝ}
    {p q p' q' : ℕ → EuclideanSpace ℝ (Fin 3)} {dt dt' : ℕ → ℝ}
    (htraj : IsInfiniteCollisionTrajectory r p q dt)
    (htraj' : IsInfiniteCollisionTrajectory r p' q' dt')
    (hp0 : p 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hp'0 : p' 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hcontact : ∀ j, p 0 j = 0 ↔ p' 0 j = 0)
    (hspan0 : Submodule.span ℝ {p 0, q 0} = Submodule.span ℝ {p' 0, q' 0}) :
    ∀ k : ℕ, Submodule.span ℝ {p k, q k} = Submodule.span ℝ {p' k, q' k} ∧
      ∀ j, p k j = 0 ↔ p' k j = 0 := by
  have ht := (isInfiniteCollisionTrajectory_def r p q dt).mp htraj
  have ht' := (isInfiniteCollisionTrajectory_def r p' q' dt').mp htraj'
  have hinv : ∀ k : ℕ, (∃ α : ℝ, 0 < α ∧ p' k = α • p k) ∧
      (∃ β : ℝ, 0 < β ∧ ∃ γ : ℝ, q' k = β • q k + γ • p k) ∧
      Submodule.span ℝ {p k, q k} = Submodule.span ℝ {p' k, q' k} ∧
      (∀ j, p k j = 0 ↔ p' k j = 0) := fun k ↦ by
    induction k with
    | zero =>
      have h0 := (isCollisionStep_def _ _ _ _ _ _).mp (ht.2.2 0)
      have h'0 := (isCollisionStep_def _ _ _ _ _ _).mp (ht'.2.2 0)
      obtain ⟨hp'₀, β, hβ, γ, hq'₀⟩ := unitSphere_initial_alignment hp0 hp'0 h0.2.1 h'0.2.1
        hcontact h0.2.2.1 h'0.2.2.1 ht.1 hspan0
      exact ⟨⟨1, one_pos, by rw [hp'₀, one_smul]⟩, ⟨β, hβ, γ, hq'₀⟩, hspan0, hcontact⟩
    | succ k ih =>
      rcases ih with ⟨⟨α, hα, hp_k⟩, ⟨β, hβ, γ, hq_k⟩, _, _⟩
      have hk := (isCollisionStep_def _ _ _ _ _ _).mp (ht.2.2 k)
      have hk' := (isCollisionStep_def _ _ _ _ _ _).mp (ht'.2.2 k)
      obtain ⟨hα₁, _, hp₁, hq₁, hz₁, hs₁⟩ :=
        collisionStep_ray_and_span_invariant (ht.2.2 k) (ht'.2.2 k) hα hp_k hβ hq_k
      exact ⟨⟨α + γ * dt' k, hα₁, hp₁⟩,
        ⟨(α * dt k) / dt' k, div_pos (mul_pos hα hk.1) hk'.1, γ, hq₁⟩, hs₁, fun j ↦ (hz₁ j).symm⟩
  exact fun k ↦ ⟨(hinv k).2.2.1, (hinv k).2.2.2⟩

end PlaneInvariance

/-! ### Trigonometric parameterization and binary step reduction -/

section TrigonometricParam

private theorem norm_eq_one_of_inner {v : EuclideanSpace ℝ (Fin 3)} (h : ⟪v, v⟫_ℝ = 1) :
    ‖v‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [← real_inner_self_eq_norm_sq, h, one_pow])

/-- Unit position vector on `S²` in the contact plane of `ct` parameterized by angle `θ`. -/
noncomputable def sphPos (ct : CollisionType) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  match ct with
  | .a => !₂[0, cos θ, sin θ] | .b => !₂[sin θ, 0, cos θ] | .c => !₂[cos θ, sin θ, 0]
theorem sphPos_def (ct : CollisionType) (θ : ℝ) : sphPos ct θ = match ct with
    | .a => !₂[0, cos θ, sin θ] | .b => !₂[sin θ, 0, cos θ]
    | .c => !₂[cos θ, sin θ, 0] := by rfl
@[simp, grind =] theorem sphPos_a (θ : ℝ) : sphPos .a θ = !₂[0, cos θ, sin θ] := by rfl
@[simp, grind =] theorem sphPos_b (θ : ℝ) : sphPos .b θ = !₂[sin θ, 0, cos θ] := by rfl
@[simp, grind =] theorem sphPos_c (θ : ℝ) : sphPos .c θ = !₂[cos θ, sin θ, 0] := by rfl

/-- First tangent unit vector `e_θ` to `S²` at `sphPos ct θ`, lying in the contact plane. -/
noncomputable def sphTanE1 (ct : CollisionType) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  match ct with
  | .a => !₂[0, -sin θ, cos θ] | .b => !₂[cos θ, 0, -sin θ] | .c => !₂[-sin θ, cos θ, 0]
theorem sphTanE1_def (ct : CollisionType) (θ : ℝ) : sphTanE1 ct θ = match ct with
    | .a => !₂[0, -sin θ, cos θ] | .b => !₂[cos θ, 0, -sin θ]
    | .c => !₂[-sin θ, cos θ, 0] := by rfl
@[simp, grind =] theorem sphTanE1_a (θ : ℝ) : sphTanE1 .a θ = !₂[0, -sin θ, cos θ] := by rfl
@[simp, grind =] theorem sphTanE1_b (θ : ℝ) : sphTanE1 .b θ = !₂[cos θ, 0, -sin θ] := by rfl
@[simp, grind =] theorem sphTanE1_c (θ : ℝ) : sphTanE1 .c θ = !₂[-sin θ, cos θ, 0] := by rfl

/-- Second tangent unit vector `e_perp` pointing strictly into the first octant. -/
noncomputable def sphTanE2 (ct : CollisionType) : EuclideanSpace ℝ (Fin 3) := ct.basisVec
theorem sphTanE2_def (ct : CollisionType) : sphTanE2 ct = ct.basisVec := by rfl
@[simp, grind =] theorem sphTanE2_a : sphTanE2 .a = !₂[1, 0, 0] := by
  ext i; fin_cases i <;> simp [sphTanE2_def]
@[simp, grind =] theorem sphTanE2_b : sphTanE2 .b = !₂[0, 1, 0] := by
  ext i; fin_cases i <;> simp [sphTanE2_def]
@[simp, grind =] theorem sphTanE2_c : sphTanE2 .c = !₂[0, 0, 1] := by
  ext i; fin_cases i <;> simp [sphTanE2_def]

/-- Velocity parameterization
`cos φ • sphTanE1 ct θ + sin φ • sphTanE2 ct + lam • sphPos ct θ`. -/
noncomputable def sphVel (ct : CollisionType) (θ φ lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cos φ • sphTanE1 ct θ + sin φ • sphTanE2 ct + lam • sphPos ct θ
theorem sphVel_def (ct : CollisionType) (θ φ lam : ℝ) : sphVel ct θ φ lam =
    cos φ • sphTanE1 ct θ + sin φ • sphTanE2 ct + lam • sphPos ct θ := by rfl
@[simp, grind =] theorem sphVel_a (θ φ lam : ℝ) : sphVel .a θ φ lam =
    !₂[sin φ, -cos φ * sin θ + lam * cos θ, cos φ * cos θ + lam * sin θ] := by
  ext i; fin_cases i <;> simp [sphVel_def]
@[simp, grind =] theorem sphVel_b (θ φ lam : ℝ) : sphVel .b θ φ lam =
    !₂[cos φ * cos θ + lam * sin θ, sin φ, -cos φ * sin θ + lam * cos θ] := by
  ext i; fin_cases i <;> simp [sphVel_def]
@[simp, grind =] theorem sphVel_c (θ φ lam : ℝ) : sphVel .c θ φ lam =
    !₂[-cos φ * sin θ + lam * cos θ, cos φ * cos θ + lam * sin θ, sin φ] := by
  ext i; fin_cases i <;> simp [sphVel_def]

/-- Cyclic successor collision type selected when `0 < cos φ`. -/
def nextTypePos : CollisionType → CollisionType | .a => .b | .b => .c | .c => .a
@[simp, grind =] theorem nextTypePos_a : nextTypePos .a = .b := by rfl
@[simp, grind =] theorem nextTypePos_b : nextTypePos .b = .c := by rfl
@[simp, grind =] theorem nextTypePos_c : nextTypePos .c = .a := by rfl

/-- Cyclic predecessor collision type selected when `cos φ < 0`. -/
def nextTypeNeg : CollisionType → CollisionType | .a => .c | .b => .a | .c => .b
@[simp, grind =] theorem nextTypeNeg_a : nextTypeNeg .a = .c := by rfl
@[simp, grind =] theorem nextTypeNeg_b : nextTypeNeg .b = .a := by rfl
@[simp, grind =] theorem nextTypeNeg_c : nextTypeNeg .c = .b := by rfl

/-- Next collision type induced by `(ct, φ)`: `nextTypePos ct` if `0 < cos φ`, else
`nextTypeNeg ct`. -/
noncomputable def sphNextType (ct : CollisionType) (φ : ℝ) : CollisionType :=
  if 0 < cos φ then nextTypePos ct else nextTypeNeg ct
theorem sphNextType_def (ct : CollisionType) (φ : ℝ) :
    sphNextType ct φ = if 0 < cos φ then nextTypePos ct else nextTypeNeg ct := by rfl
@[simp] theorem sphNextType_of_cos_pos (ct : CollisionType) {φ : ℝ} (hφ : 0 < cos φ) :
    sphNextType ct φ = nextTypePos ct := by simp [sphNextType_def, hφ]
@[simp] theorem sphNextType_of_cos_neg (ct : CollisionType) {φ : ℝ} (hφ : cos φ < 0) :
    sphNextType ct φ = nextTypeNeg ct := by simp [sphNextType_def, hφ.not_gt]
theorem sphNextType_ne (ct : CollisionType) (φ : ℝ) : sphNextType ct φ ≠ ct := by
  cases ct <;> by_cases h : 0 < cos φ <;> simp [sphNextType_def, h]
theorem nextTypePos_ne_nextTypeNeg (ct : CollisionType) : nextTypePos ct ≠ nextTypeNeg ct := by
  cases ct <;> decide
private theorem fin3_cases_ct (ct : CollisionType) (j : Fin 3) :
    j = ct.pairIndex ∨ j = (nextTypePos ct).pairIndex ∨ j = (nextTypeNeg ct).pairIndex := by
  cases ct <;> fin_cases j <;> simp
@[simp] theorem sphPos_pairIndex (ct : CollisionType) (θ : ℝ) : sphPos ct θ ct.pairIndex = 0 := by
  cases ct <;> simp
@[simp] theorem sphPos_nextTypePos (ct : CollisionType) (θ : ℝ) :
    sphPos ct θ (nextTypePos ct).pairIndex = cos θ := by cases ct <;> simp
@[simp] theorem sphPos_nextTypeNeg (ct : CollisionType) (θ : ℝ) :
    sphPos ct θ (nextTypeNeg ct).pairIndex = sin θ := by cases ct <;> simp
@[simp] theorem sphVel_pairIndex (ct : CollisionType) (θ φ lam : ℝ) :
    sphVel ct θ φ lam ct.pairIndex = sin φ := by cases ct <;> simp
@[simp] theorem sphVel_nextTypePos (ct : CollisionType) (θ φ lam : ℝ) :
    sphVel ct θ φ lam (nextTypePos ct).pairIndex = -sin θ * cos φ + lam * cos θ := by
  cases ct <;> simp <;> ring
@[simp] theorem sphVel_nextTypeNeg (ct : CollisionType) (θ φ lam : ℝ) :
    sphVel ct θ φ lam (nextTypeNeg ct).pairIndex = cos θ * cos φ + lam * sin θ := by
  cases ct <;> simp <;> ring
theorem inner_sphPos_self (ct : CollisionType) (θ : ℝ) :
    ⟪sphPos ct θ, sphPos ct θ⟫_ℝ = 1 := by
  rw [euclidInner_eq]; cases ct <;> simp <;> linear_combination cos_sq_add_sin_sq θ
@[simp] theorem norm_sphPos (ct : CollisionType) (θ : ℝ) : ‖sphPos ct θ‖ = 1 :=
  norm_eq_one_of_inner (inner_sphPos_self ct θ)
theorem sphPos_mem_sphere (ct : CollisionType) (θ : ℝ) :
    sphPos ct θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp
theorem inner_sphTanE1_self (ct : CollisionType) (θ : ℝ) :
    ⟪sphTanE1 ct θ, sphTanE1 ct θ⟫_ℝ = 1 := by
  rw [euclidInner_eq]; cases ct <;> simp <;> linear_combination sin_sq_add_cos_sq θ
@[simp] theorem norm_sphTanE1 (ct : CollisionType) (θ : ℝ) : ‖sphTanE1 ct θ‖ = 1 :=
  norm_eq_one_of_inner (inner_sphTanE1_self ct θ)
theorem inner_sphTanE2_self (ct : CollisionType) : ⟪sphTanE2 ct, sphTanE2 ct⟫_ℝ = 1 := by
  rw [sphTanE2_def]; exact ct.inner_basisVec_self
@[simp] theorem norm_sphTanE2 (ct : CollisionType) : ‖sphTanE2 ct‖ = 1 := by
  rw [sphTanE2_def]; exact ct.norm_basisVec
@[simp] theorem inner_sphPos_sphTanE1 (ct : CollisionType) (θ : ℝ) :
    ⟪sphPos ct θ, sphTanE1 ct θ⟫_ℝ = 0 := by rw [euclidInner_eq]; cases ct <;> simp <;> ring
@[simp] theorem inner_sphPos_sphTanE2 (ct : CollisionType) (θ : ℝ) :
    ⟪sphPos ct θ, sphTanE2 ct⟫_ℝ = 0 := by rw [euclidInner_eq]; cases ct <;> simp
@[simp] theorem inner_sphTanE1_sphTanE2 (ct : CollisionType) (θ : ℝ) :
    ⟪sphTanE1 ct θ, sphTanE2 ct⟫_ℝ = 0 := by rw [euclidInner_eq]; cases ct <;> simp
theorem inner_sphTanE2 (ct : CollisionType) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, sphTanE2 ct⟫_ℝ = v ct.pairIndex := by rw [euclidInner_eq]; cases ct <;> simp

/-- `{sphPos ct θ, sphTanE1 ct θ, sphTanE2 ct}` is an orthonormal basis of `ℝ³`. -/
theorem orthonormal_sphBasis (ct : CollisionType) (θ : ℝ) :
    Orthonormal ℝ ![sphPos ct θ, sphTanE1 ct θ, sphTanE2 ct] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp [real_inner_comm]

@[simp] theorem euclidCross_sphPos_sphTanE1 (ct : CollisionType) (θ : ℝ) :
    euclidCross (sphPos ct θ) (sphTanE1 ct θ) = sphTanE2 ct := by
  cases ct <;> ext i <;> fin_cases i <;> simp <;> simpa [sq] using cos_sq_add_sin_sq θ
@[simp] theorem euclidCross_sphTanE2_sphPos (ct : CollisionType) (θ : ℝ) :
    euclidCross (sphTanE2 ct) (sphPos ct θ) = sphTanE1 ct θ := by
  cases ct <;> ext i <;> fin_cases i <;> simp
@[simp] theorem euclidCross_sphTanE1_sphTanE2 (ct : CollisionType) (θ : ℝ) :
    euclidCross (sphTanE1 ct θ) (sphTanE2 ct) = sphPos ct θ := by
  cases ct <;> ext i <;> fin_cases i <;> simp
@[simp] theorem inner_sphVel_sphPos (ct : CollisionType) (θ φ lam : ℝ) :
    ⟪sphVel ct θ φ lam, sphPos ct θ⟫_ℝ = lam := by
  rw [euclidInner_eq]; cases ct <;> simp <;> linear_combination lam * sin_sq_add_cos_sq θ
@[simp] theorem inner_sphVel_sphTanE1 (ct : CollisionType) (θ φ lam : ℝ) :
    ⟪sphVel ct θ φ lam, sphTanE1 ct θ⟫_ℝ = cos φ := by
  rw [euclidInner_eq]; cases ct <;> simp <;> linear_combination cos φ * sin_sq_add_cos_sq θ
@[simp] theorem inner_sphVel_sphTanE2 (ct : CollisionType) (θ φ lam : ℝ) :
    ⟪sphVel ct θ φ lam, sphTanE2 ct⟫_ℝ = sin φ := by rw [inner_sphTanE2, sphVel_pairIndex]
@[simp] theorem norm_sphVel_zero (ct : CollisionType) (θ φ : ℝ) : ‖sphVel ct θ φ 0‖ = 1 := by
  refine norm_eq_one_of_inner ?_; rw [euclidInner_eq]; cases ct <;> simp <;>
    linear_combination sin_sq_add_cos_sq φ + cos φ ^ 2 * sin_sq_add_cos_sq θ
theorem sphVel_zero_mem_sphere (ct : CollisionType) (θ φ : ℝ) :
    sphVel ct θ φ 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp

/-- Decomposition of any vector in `{sphPos ct θ, sphTanE1 ct θ, sphTanE2 ct}`. -/
theorem eq_sum_sphBasis (ct : CollisionType) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    v = ⟪v, sphTanE1 ct θ⟫_ℝ • sphTanE1 ct θ + ⟪v, sphTanE2 ct⟫_ℝ • sphTanE2 ct +
      ⟪v, sphPos ct θ⟫_ℝ • sphPos ct θ := by
  rw [euclidInner_eq, euclidInner_eq, euclidInner_eq]
  cases ct <;> ext i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      sphTanE1_a, sphTanE1_b, sphTanE1_c, sphTanE2_a, sphTanE2_b, sphTanE2_c,
      sphPos_a, sphPos_b, sphPos_c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      cons_val_zero, cons_val_one, cons_val, mul_zero, add_zero, zero_add, mul_one, mul_neg] <;>
    (first
      | (linear_combination (-v 0) * sin_sq_add_cos_sq θ)
      | (linear_combination (-v 1) * sin_sq_add_cos_sq θ)
      | (linear_combination (-v 2) * sin_sq_add_cos_sq θ))

theorem inFirstOctant_sphPos_of_mem_Icc (ct : CollisionType) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (π / 2)) : InFirstOctant (sphPos ct θ) := by
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  rw [inFirstOctant_iff]; cases ct <;> simp [hc, hs]
theorem sphPos_pos_of_ne (ct : CollisionType) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2))
    {j : Fin 3} (hj : j ≠ ct.pairIndex) : 0 < sphPos ct θ j := by
  have hc := cos_pos_half hθ; have hs := sin_pos_half hθ; cases ct <;> fin_cases j <;> simp_all
theorem hasNoTripleContact_sphPos_of_mem_Ioo (ct : CollisionType) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) : HasNoTripleContact (sphPos ct θ) := by
  have hne : ∀ {j : Fin 3}, j ≠ ct.pairIndex → sphPos ct θ j ≠ 0 :=
    fun hj ↦ (sphPos_pos_of_ne ct hθ hj).ne'
  rw [hasNoTripleContact_iff]
  cases ct
  · exact ⟨fun ⟨_, h1⟩ ↦ hne (by simp) h1, fun ⟨h1, _⟩ ↦ hne (by simp) h1⟩
  · exact ⟨fun ⟨h0, _⟩ ↦ hne (by simp) h0, fun ⟨_, h2⟩ ↦ hne (by simp) h2⟩
  · exact ⟨fun ⟨h0, _⟩ ↦ hne (by simp) h0, fun ⟨h1, _⟩ ↦ hne (by simp) h1⟩
theorem hasNoTripleContact_sphPos_a_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (π / 2)) :
    HasNoTripleContact (sphPos .a θ) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  simp [hasNoTripleContact_iff, hc.ne']
theorem cos_pos_of_mem_Ioo_zero_half_pi {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (π / 2)) : 0 < cos φ :=
  cos_pos_half hφ
theorem cos_neg_of_mem_Ioo_half_pi_pi {φ : ℝ} (hφ : φ ∈ Set.Ioo (π / 2) π) : cos φ < 0 := by
  have hp := cos_pos_of_mem_Ioo
    (⟨by linarith [hφ.2, pi_pos], by linarith [hφ.1]⟩ : π - φ ∈ Set.Ioo (-(π / 2)) (π / 2))
  rw [cos_pi_sub] at hp; linarith
theorem mem_Ioo_of_cos_ne_zero {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π) (hcos : cos φ ≠ 0) :
    φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π := by
  rcases lt_trichotomy φ (π / 2) with h | rfl | h
  · exact Or.inl ⟨hφ.1, h⟩
  · simp at hcos
  · exact Or.inr ⟨h, hφ.2⟩
theorem sphPos_injOn (ct : CollisionType) : Set.InjOn (sphPos ct) (Set.Icc 0 (π / 2)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  exact strictAntiOn_cos.injOn ⟨h₁.1, by linarith [h₁.2, pi_pos]⟩
    ⟨h₂.1, by linarith [h₂.2, pi_pos]⟩
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v (nextTypePos ct).pairIndex) heq)
theorem sphVel_zero_injOn (ct : CollisionType) (θ : ℝ) :
    Set.InjOn (fun φ ↦ sphVel ct θ φ 0) (Set.Icc 0 π) := fun _ h₁ _ h₂ heq ↦
  strictAntiOn_cos.injOn h₁ h₂
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪v, sphTanE1 ct θ⟫_ℝ) heq)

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

/-- Inverse spherical position parameterization on `S² ∩ O`. -/
theorem existsUnique_sphPos_of_contact (ct : CollisionType) {p : EuclideanSpace ℝ (Fin 3)}
    (hp_sph : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hp0 : p ct.pairIndex = 0) (hp_pos : ∀ j ≠ ct.pairIndex, 0 < p j) :
    ∃! θ : ℝ, θ ∈ Set.Ioo 0 (π / 2) ∧ sphPos ct θ = p := by
  have hp_n : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp_sph
  set c := p (nextTypePos ct).pairIndex; set s := p (nextTypeNeg ct).pairIndex
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have hn : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
      have := real_inner_self_eq_norm_sq p; rw [euclidInner_eq, hp_n, one_pow] at this; linarith
    cases ct <;> simp only [c, s, CollisionType.pairIndex_a, CollisionType.pairIndex_b,
      CollisionType.pairIndex_c, nextTypePos_a, nextTypePos_b, nextTypePos_c, nextTypeNeg_a,
      nextTypeNeg_b, nextTypeNeg_c] at hn hp0 ⊢ <;> simp [hp0] at hn <;> linarith
  have hc : 0 < c := hp_pos _ (by cases ct <;> simp)
  have hs : 0 < s := hp_pos _ (by cases ct <;> simp)
  have hc1 : c < 1 := by by_contra h; push Not at h; nlinarith [sq_pos_of_pos hs]
  set θ := arccos c
  have hθ : θ ∈ Set.Ioo 0 (π / 2) := ⟨arccos_pos.mpr hc1, arccos_lt_pi_div_two.mpr hc⟩
  have hcos : cos θ = c := cos_arccos (by linarith) hc1.le
  have hsin : sin θ = s := by rw [sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, sqrt_sq hs.le]
  have heq : sphPos ct θ = p := by
    cases ct <;> simp at hp0 <;> ext i <;> fin_cases i <;> simp [hcos, hsin, c, s, hp0]
  exact ⟨θ, ⟨hθ, heq⟩, fun θ' ⟨hθ', heq'⟩ ↦
    sphPos_injOn ct ⟨hθ'.1.le, hθ'.2.le⟩ ⟨hθ.1.le, hθ.2.le⟩ (heq'.trans heq.symm)⟩

/-- Joint parameterization of `(p, q)` with `p` contacting `ct` and `0 < q ct.pairIndex`. -/
theorem exists_sphPos_sphVel_of_contact (ct : CollisionType) {p q : EuclideanSpace ℝ (Fin 3)}
    (hp_ne : p ≠ 0) (hp0 : p ct.pairIndex = 0) (hp_pos : ∀ j ≠ ct.pairIndex, 0 < p j)
    (hq_out : 0 < q ct.pairIndex) :
    ∃ θ ∈ Set.Ioo 0 (π / 2), ∃ φ ∈ Set.Ioo 0 π, ∃ R lam : ℝ,
      0 < R ∧ p = ‖p‖ • sphPos ct θ ∧ q = R • sphVel ct θ φ lam := by
  have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne; set pHat := (‖p‖)⁻¹ • p
  obtain ⟨θ, ⟨hθ, hpHat⟩, _⟩ := existsUnique_sphPos_of_contact ct (p := pHat)
    (by simp [pHat, norm_smul, inv_mul_cancel₀ hnp.ne']) (by simp [pHat, hp0])
    (fun j hj ↦ by simpa [pHat] using mul_pos (inv_pos.mpr hnp) (hp_pos j hj))
  set c₁ := ⟪q, sphTanE1 ct θ⟫_ℝ; set c₂ := ⟪q, sphTanE2 ct⟫_ℝ; set c₀ := ⟪q, sphPos ct θ⟫_ℝ
  have hc₂ : 0 < c₂ := by simpa [c₂, inner_sphTanE2] using hq_out
  set R := √(c₁ ^ 2 + c₂ ^ 2); have hR : 0 < R := sqrt_pos.mpr (by positivity)
  obtain ⟨φ, hφ, hcos, hsin⟩ := exists_angle_of_pos_second hR hc₂ (sq_sqrt (by positivity)).symm
  refine ⟨θ, hθ, φ, hφ, R, c₀ / R, hR,
    by rw [hpHat, smul_smul, mul_inv_cancel₀ hnp.ne', one_smul], ?_⟩
  rw [eq_sum_sphBasis ct θ q, sphVel_def, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    hcos, hsin, mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne']

/-- Explicit collision-time difference identity after a contact of type `a`. -/
theorem collisionTime_diff_formula {θ φ lam : ℝ} (hsin : sin θ ≠ 0) (hcos : cos θ ≠ 0)
    (hb : tan θ * cos φ - lam ≠ 0) (hc : -cos φ / tan θ - lam ≠ 0) :
    let tb := cos θ / (sin θ * cos φ - lam * cos θ)
    let tc := sin θ / (-cos θ * cos φ - lam * sin θ)
    tb = 1 / (tan θ * cos φ - lam) ∧ tc = 1 / (-cos φ / tan θ - lam) ∧
      tc - tb = (cos φ * tan θ + cos φ / tan θ) /
        ((-cos φ / tan θ - lam) * (tan θ * cos φ - lam)) := by
  have htb : cos θ / (sin θ * cos φ - lam * cos θ) = 1 / (tan θ * cos φ - lam) := by
    rw [tan_eq_sin_div_cos]; field_simp [hcos, hb]
  have htc : sin θ / (-cos θ * cos φ - lam * sin θ) = 1 / (-cos φ / tan θ - lam) := by
    rw [tan_eq_sin_div_cos]; field_simp [hsin, hcos, hc]
  refine ⟨htb, htc, ?_⟩; rw [htb, htc, div_sub_div 1 1 hc hb]; ring

/-- Linear-in-time cross relation determining the next collision plane from `cos φ`. -/
theorem sph_ray_cross_identity (ct : CollisionType) (θ φ lam t : ℝ) :
    sin θ * (sphPos ct θ + t • sphVel ct θ φ lam) (nextTypePos ct).pairIndex -
      cos θ * (sphPos ct θ + t • sphVel ct θ φ lam) (nextTypeNeg ct).pairIndex = -t * cos φ := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sphPos_nextTypePos,
    sphPos_nextTypeNeg, sphVel_nextTypePos, sphVel_nextTypeNeg]
  linear_combination -t * cos φ * sin_sq_add_cos_sq θ

/-- Every `IsCollisionStep` from `(sphPos ct θ, sphVel ct θ φ lam)` with `θ ∈ (0, π/2)` and
`φ ∈ (0, π/2) ∪ (π/2, π)` is a binary collision step of type `sphNextType ct φ`. -/
theorem isBinaryCollisionStep_of_sphStep {r : ℝ} {ct : CollisionType} {θ φ lam : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π)
    {p₁ q₁ : EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (hstep : IsCollisionStep r (sphPos ct θ) (sphVel ct θ φ lam) p₁ q₁ dt) :
    IsBinaryCollisionStep r (sphNextType ct φ) (sphPos ct θ) (sphVel ct θ φ lam) p₁ q₁ dt := by
  have hsinθ := sin_pos_half hθ; have hcosθ := cos_pos_half hθ
  have hoct := hstep.inFirstOctant_right
  obtain ⟨hdt, hp_oct, hq_out, _, hp₁_eq, hcon, _, hcases⟩ :=
    (isCollisionStep_def _ _ _ _ _ _).mp hstep
  have hct_pos : 0 < p₁ ct.pairIndex := by
    simp [hp₁_eq, mul_pos hdt (sin_pos_of_mem_Ioo (mem_Ioo_pi_of hφ))]
  have hcross : sin θ * p₁ (nextTypePos ct).pairIndex -
      cos θ * p₁ (nextTypeNeg ct).pairIndex = -dt * cos φ :=
    hp₁_eq ▸ sph_ray_cross_identity ct θ φ lam dt
  obtain ⟨hzero, hpos_other⟩ : p₁ (sphNextType ct φ).pairIndex = 0 ∧
      ∀ j ≠ (sphNextType ct φ).pairIndex, 0 < p₁ j := by
    obtain ⟨j₀, hj₀⟩ := (hasContact_def p₁).mp hcon
    rcases hφ with hφ_p | hφ_n
    · have hcφ := cos_pos_half hφ_p; rw [sphNextType_of_cos_pos ct hcφ]
      have hz : p₁ (nextTypePos ct).pairIndex = 0 := by
        rcases fin3_cases_ct ct j₀ with rfl | rfl | rfl
        · exact absurd hj₀ hct_pos.ne'
        · exact hj₀
        · have := (inFirstOctant_def p₁).mp hoct (nextTypePos ct).pairIndex
          rw [hj₀, mul_zero, sub_zero] at hcross; nlinarith [mul_pos hdt hcφ]
      refine ⟨hz, fun j hj ↦ ?_⟩; rcases fin3_cases_ct ct j with rfl | rfl | rfl
      · exact hct_pos
      · exact absurd rfl hj
      · rw [hz, mul_zero, zero_sub] at hcross; nlinarith [mul_pos hdt hcφ]
    · have hcφ := cos_neg_of_mem_Ioo_half_pi_pi hφ_n; rw [sphNextType_of_cos_neg ct hcφ]
      have hz : p₁ (nextTypeNeg ct).pairIndex = 0 := by
        rcases fin3_cases_ct ct j₀ with rfl | rfl | rfl
        · exact absurd hj₀ hct_pos.ne'
        · have := (inFirstOctant_def p₁).mp hoct (nextTypeNeg ct).pairIndex
          rw [hj₀, mul_zero, zero_sub] at hcross; nlinarith [mul_neg_of_pos_of_neg hdt hcφ]
        · exact hj₀
      refine ⟨hz, fun j hj ↦ ?_⟩; rcases fin3_cases_ct ct j with rfl | rfl | rfl
      · exact hct_pos
      · rw [hz, mul_zero, sub_zero] at hcross; nlinarith [mul_neg_of_pos_of_neg hdt hcφ]
      · exact absurd rfl hj
  have hnot (ct' : CollisionType) (hz : p₁ ct'.pairIndex = 0) : sphNextType ct φ = ct' :=
    by_contra fun hne ↦
      (hpos_other _ (fun heq ↦ hne (CollisionType.pairIndex_injective heq.symm))).ne' hz
  have hq₁ : q₁ = collisionOp r (sphNextType ct φ) (sphVel ct θ φ lam) := by
    rcases hcases with ⟨h0, _, _, hq⟩ | ⟨_, h1, _, hq⟩ | ⟨_, _, h2, hq⟩ | ⟨h0, _, h2, hq⟩
    · rw [hnot .a (by simpa using h0), hq]
    · rw [hnot .b (by simpa using h1), hq]
    · rw [hnot .c (by simpa using h2), hq]
    · exfalso; cases hn : sphNextType ct φ <;>
        [exact (hpos_other 2 (by simp [hn])).ne' h2; exact (hpos_other 0 (by simp [hn])).ne' h0;
         exact (hpos_other 0 (by simp [hn])).ne' h0]
  rw [isBinaryCollisionStep_iff]; obtain ⟨_, hqi_neg, hdt_eq⟩ := hstep.pos_neg_dt_of_eq_zero hzero
  exact ⟨hp_oct, hq_out, sphPos_pos_of_ne ct hθ
    (fun heq ↦ sphNextType_ne ct φ (CollisionType.pairIndex_injective heq)),
    hqi_neg, hdt_eq, hp₁_eq, hpos_other, hq₁⟩

/-- At `lam = 0`, `(sphPos ct θ, sphVel ct θ φ 0)` always realizes a binary collision step of
type `sphNextType ct φ` whenever `θ ∈ (0, π/2)` and `φ ∈ (0, π/2) ∪ (π/2, π)`. -/
theorem exists_isBinaryCollisionStep_sphVel_zero (r : ℝ) (ct : CollisionType) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π) :
    ∃ p₁ q₁ dt, IsBinaryCollisionStep r (sphNextType ct φ)
      (sphPos ct θ) (sphVel ct θ φ 0) p₁ q₁ dt := by
  have hsinθ := sin_pos_half hθ; have hcosθ := cos_pos_half hθ
  have hsinφ := sin_pos_of_mem_Ioo (mem_Ioo_pi_of hφ)
  have hq_out : ∀ i, sphPos ct θ i = 0 → 0 < sphVel ct θ φ 0 i := fun i hi ↦ by
    rcases fin3_cases_ct ct i with rfl | rfl | rfl
    · simpa using hsinφ
    · rw [sphPos_nextTypePos] at hi; exact absurd hi hcosθ.ne'
    · rw [sphPos_nextTypeNeg] at hi; exact absurd hi hsinθ.ne'
  rcases hφ with hφ_p | hφ_n
  · have hcφ := cos_pos_half hφ_p; set dt := cos θ / (sin θ * cos φ)
    set p₁ := sphPos ct θ + dt • sphVel ct θ φ 0
    refine ⟨p₁, collisionOp r (nextTypePos ct) (sphVel ct θ φ 0), dt, ?_⟩
    rw [sphNextType_of_cos_pos ct hcφ, isBinaryCollisionStep_iff]
    refine ⟨inFirstOctant_sphPos_of_mem_Icc ct ⟨hθ.1.le, hθ.2.le⟩, hq_out, by simpa using hcosθ,
      by simp [mul_pos hsinθ hcφ], by simp [dt], rfl, fun j hj ↦ ?_, rfl⟩
    rcases fin3_cases_ct ct j with rfl | rfl | rfl
    · simpa [p₁] using mul_pos (div_pos hcosθ (mul_pos hsinθ hcφ)) hsinφ
    · exact absurd rfl hj
    · have : p₁ (nextTypeNeg ct).pairIndex = sin θ + dt * (cos θ * cos φ) := by simp [p₁]
      nlinarith [mul_pos (div_pos hcosθ (mul_pos hsinθ hcφ)) (mul_pos hcosθ hcφ)]
  · have hcφ := cos_neg_of_mem_Ioo_half_pi_pi hφ_n; set dt := sin θ / (-cos θ * cos φ)
    set p₁ := sphPos ct θ + dt • sphVel ct θ φ 0
    refine ⟨p₁, collisionOp r (nextTypeNeg ct) (sphVel ct θ φ 0), dt, ?_⟩
    rw [sphNextType_of_cos_neg ct hcφ, isBinaryCollisionStep_iff]
    refine ⟨inFirstOctant_sphPos_of_mem_Icc ct ⟨hθ.1.le, hθ.2.le⟩, hq_out, by simpa using hsinθ,
      by rw [sphVel_nextTypeNeg, zero_mul, add_zero]; exact mul_neg_of_pos_of_neg hcosθ hcφ,
      by simp [dt]; field_simp [hcosθ.ne', hcφ.ne], rfl, fun j hj ↦ ?_, rfl⟩
    rcases fin3_cases_ct ct j with rfl | rfl | rfl
    · simpa [p₁] using mul_pos (div_pos hsinθ (by nlinarith)) hsinφ
    · have : p₁ (nextTypePos ct).pairIndex = cos θ + dt * (-sin θ * cos φ) := by simp [p₁]
      nlinarith [mul_pos (div_pos hsinθ (by nlinarith) : 0 < dt)
        (mul_pos hsinθ (neg_pos.mpr hcφ))]
    · exact absurd rfl hj

end TrigonometricParam

end Papers.arxiv_2411_10324
