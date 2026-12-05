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

public import Papers.arxiv_2411_10324.SphericalReduction.TrigonometricMap

/-!
# Discrete Spherical Orbits, Forbidden `aca`/`cac` Sequences, and 4-Block Decomposition

Third part of Section 4 of Dolmaire & Hübner-Rosenau (`arXiv:2411.10324`), covering:

- **Discrete spherical orbits (`REMARInfinitely_ManyColli`)**: `SphericalOrbit`,
  `SphericalOrbit.c_succ_ne`, `physical_prefix_matches_sphericalOrbit`,
  `sphericalOrbit_from_physical_binary`, and `exists_sphericalOrbit_witness`.
- **Impossibility of `aca` and `cac` (`PROPOImposSeqACA_CAC`)**: `impos_aca_step`,
  `impos_cac_step`, `exists_aca_prevNormal_proj_not_orthog`, `impos_aca_spherical`, and
  `impos_cac_spherical`.
- **Recurrence & 4-block decomposition (`COROLDescrColliPatte`)**: `IsFourBlock`,
  `b_recurs_two_or_three`, `b_in_every_three`, `infinite_b_collisions`, `fourBlock_prefix_after_b`,
  `fourBlock_decomposition`, and `SphericalOrbit` specializations.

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
private theorem mem_span_of_inv_smul {β : ℝ} (hβ : β ≠ 0) {u v a b : EuclideanSpace ℝ (Fin 3)}
    (h : Submodule.span ℝ {u, β⁻¹ • v} = Submodule.span ℝ {a, b}) :
    v ∈ Submodule.span ℝ {a, b} := by
  have hi : β⁻¹ • v ∈ Submodule.span ℝ {u, β⁻¹ • v} := Submodule.subset_span (by simp)
  rw [h] at hi; simpa only [smul_inv_smul₀ hβ] using Submodule.smul_mem _ β hi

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

/-! ### Discrete spherical billiard orbits and physical prefix matching -/

section DiscreteOrbits

/-- Corner-avoiding infinite orbit of the spherical billiard reduction. -/
structure SphericalOrbit (r : ℝ) where
  /-- Collision pair sequence `c_k` along the discrete spherical orbit. -/
  c : ℕ → CollisionType
  /-- Spherical position angle `θ_k ∈ (0, π / 2)` at step `k`. -/
  θ : ℕ → ℝ
  /-- Tangential velocity angle `φ_k ∈ (0, π / 2) ∪ (π / 2, π)` at step `k`. -/
  φ : ℕ → ℝ
  /-- Corner-avoidance condition on position angles: `θ_k ∈ (0, π / 2)`. -/
  θ_mem : ∀ k, θ k ∈ Set.Ioo 0 (π / 2)
  /-- Corner-avoidance condition on velocity angles: `cos φ_k ≠ 0` and `φ_k ∈ (0, π)`. -/
  φ_mem : ∀ k, φ k ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π
  /-- Next colliding pair rule `c_{k+1} = sphNextType c_k φ_k`. -/
  c_step : ∀ k, c (k + 1) = sphNextType (c k) (φ k)
  /-- Spherical position update along the trigonometric map. -/
  pos_step : ∀ k, sphPos (c (k + 1)) (θ (k + 1)) = sphTrigPos (c k) (θ k) (φ k)
  /-- Tangential velocity update along the trigonometric map. -/
  vel_step : ∀ k, sphVel (c (k + 1)) (θ (k + 1)) (φ (k + 1)) 0 = sphTrigVel r (c k) (θ k) (φ k)

theorem SphericalOrbit.c_succ_ne {r : ℝ} (orb : SphericalOrbit r) (k : ℕ) :
    orb.c (k + 1) ≠ orb.c k := by rw [orb.c_step k]; exact sphNextType_ne (orb.c k) (orb.φ k)

private theorem binary_contact_zero {r : ℝ} {ct : CollisionType}
    {p q p' q' : EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (hbin : IsBinaryCollisionStep r ct p q p' q' dt) : p' ct.pairIndex = 0 := by
  obtain ⟨_, _, _, hq, hdt, hp', _, _⟩ := (isBinaryCollisionStep_iff _ _ _ _ _ _ _).mp hbin
  simp only [hp', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdt]
  have hne : q ct.pairIndex ≠ 0 := hq.ne; field_simp; ring
private theorem sphStep_rescaled {r α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ct : CollisionType)
    (θ φ lam : ℝ) {p q p₁ q₁ : EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (hp : p = α • sphPos ct θ) (hq : q = β • sphVel ct θ φ lam)
    (hstep : IsCollisionStep r p q p₁ q₁ dt) :
    IsCollisionStep r (sphPos ct θ) (sphVel ct θ φ lam) (α⁻¹ • p₁) (β⁻¹ • q₁)
      ((β / α) * dt) := by
  have h1 := hstep.smul (inv_pos.mpr hα) (inv_pos.mpr hβ)
  rwa [hp, hq, smul_smul, smul_smul, inv_mul_cancel₀ hα.ne', inv_mul_cancel₀ hβ.ne',
    one_smul, one_smul, show (α⁻¹ / β⁻¹) * dt = (β / α) * dt by field_simp [hα.ne', hβ.ne']] at h1
private theorem isBinaryCollisionStep_unscale {r α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ct ct' : CollisionType) (θ φ lam : ℝ) {p q p₁ q₁ : EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (hp : p = α • sphPos ct θ) (hq : q = β • sphVel ct θ φ lam)
    (hbin : IsBinaryCollisionStep r ct' (sphPos ct θ) (sphVel ct θ φ lam)
      (α⁻¹ • p₁) (β⁻¹ • q₁) ((β / α) * dt)) :
    IsBinaryCollisionStep r ct' p q p₁ q₁ dt := by
  have h1 := hbin.smul hα hβ ct'
  rwa [← hp, ← hq, smul_inv_smul₀ hα.ne', smul_inv_smul₀ hβ.ne',
    show (α / β) * ((β / α) * dt) = dt by field_simp [hα.ne', hβ.ne']] at h1
private theorem exists_vel_coeff_of_span {ct : CollisionType} {θ φ : ℝ} (hφ : φ ∈ Set.Ioo 0 π)
    {q₁ : EuclideanSpace ℝ (Fin 3)}
    (hq_mem : q₁ ∈ Submodule.span ℝ {sphPos ct θ, sphVel ct θ φ 0})
    (hq_out : 0 < q₁ ct.pairIndex) :
    ∃ β γ : ℝ, 0 < β ∧ q₁ = β • sphVel ct θ φ (γ / β) := by
  obtain ⟨γ, β, hcomb⟩ := Submodule.mem_span_pair.mp hq_mem
  have hβ : 0 < β := by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v ct.pairIndex) hcomb.symm
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sphPos_pairIndex, mul_zero,
      zero_add, sphVel_pairIndex] at hv
    exact (mul_pos_iff_of_pos_right (sin_pos_of_mem_Ioo hφ)).mp (hv ▸ hq_out)
  refine ⟨β, γ, hβ, ?_⟩
  rw [← hcomb]; simp [sphVel_def, smul_add, smul_smul, mul_div_cancel₀ _ hβ.ne', add_comm]

/-- Corner-avoiding matching: any finite `N`-step physical collision prefix matches
`orb.c 1, ..., orb.c N` and spans identical planes along the prefix. -/
theorem physical_prefix_matches_sphericalOrbit {r : ℝ} (hr : 0 < r) (orb : SphericalOrbit r)
    (N : ℕ) {p q : ℕ → EuclideanSpace ℝ (Fin 3)} {dt : ℕ → ℝ}
    {α₀ β₀ lam₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hp₀ : p 0 = α₀ • sphPos (orb.c 0) (orb.θ 0))
    (hq₀ : q 0 = β₀ • sphVel (orb.c 0) (orb.θ 0) (orb.φ 0) lam₀)
    (hsteps : ∀ k < N, IsCollisionStep r (p k) (q k) (p (k + 1)) (q (k + 1)) (dt k)) :
    (∀ k ≤ N,
      Submodule.span ℝ {p k, q k} =
        Submodule.span ℝ {sphPos (orb.c k) (orb.θ k), sphVel (orb.c k) (orb.θ k) (orb.φ k) 0} ∧
      (∀ j, p k j = 0 ↔ j = (orb.c k).pairIndex)) ∧
    (∀ k < N,
      IsBinaryCollisionStep r (orb.c (k + 1)) (p k) (q k) (p (k + 1)) (q (k + 1)) (dt k)) := by
  have hinv : ∀ k ≤ N, ∃ α β lam : ℝ, 0 < α ∧ 0 < β ∧ p k = α • sphPos (orb.c k) (orb.θ k) ∧
      q k = β • sphVel (orb.c k) (orb.θ k) (orb.φ k) lam := fun k hk ↦ by
    induction k with
    | zero => exact ⟨α₀, β₀, lam₀, hα₀, hβ₀, hp₀, hq₀⟩
    | succ k ih =>
      obtain ⟨α, β, lam, hα, hβ, hp_k, hq_k⟩ := ih (Nat.le_of_succ_le hk)
      have hsc := sphStep_rescaled hα hβ (orb.c k) (orb.θ k) (orb.φ k) lam hp_k hq_k (hsteps k hk)
      obtain ⟨p_tri, hnp, hsp⟩ :=
        sphTrigStep_matches_collisionStep hr (orb.θ_mem k) (orb.φ_mem k) hsc
      have hp_s : p (k + 1) =
          (α * ‖α⁻¹ • p (k + 1)‖) • sphPos (orb.c (k + 1)) (orb.θ (k + 1)) := by
        rw [orb.pos_step k]
        conv_lhs => rw [← smul_inv_smul₀ hα.ne' (p (k + 1)), p_tri, smul_smul]
      have hbin_o : IsBinaryCollisionStep r (orb.c (k + 1)) (p k) (q k)
          (p (k + 1)) (q (k + 1)) (dt k) := by
        rw [orb.c_step k]
        exact isBinaryCollisionStep_unscale hα hβ (orb.c k) (sphNextType (orb.c k) (orb.φ k))
          (orb.θ k) (orb.φ k) lam hp_k hq_k
          (isBinaryCollisionStep_of_sphStep (orb.θ_mem k) (orb.φ_mem k) hsc)
      have hvn := ((hsteps k hk).pos_neg_dt_of_eq_zero (binary_contact_zero hbin_o)).2.1
      have hq_out : 0 < q (k + 1) (orb.c (k + 1)).pairIndex := by
        rw [((isBinaryCollisionStep_iff _ _ _ _ _ _ _).mp hbin_o).2.2.2.2.2.2.2]
        cases hct : orb.c (k + 1) <;> (simp [hct] at hvn ⊢; nlinarith)
      have hq_m : q (k + 1) ∈ Submodule.span ℝ {sphPos (orb.c (k + 1)) (orb.θ (k + 1)),
          sphVel (orb.c (k + 1)) (orb.θ (k + 1)) (orb.φ (k + 1)) 0} := by
        rw [orb.pos_step k, orb.vel_step k]; exact mem_span_of_inv_smul hβ.ne' hsp
      obtain ⟨β', γ', hβ', hq_s⟩ :=
        exists_vel_coeff_of_span (mem_Ioo_pi_of (orb.φ_mem (k + 1))) hq_m hq_out
      exact ⟨α * ‖α⁻¹ • p (k + 1)‖, β', γ' / β', mul_pos hα hnp, hβ', hp_s, hq_s⟩
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨α, β, lam, hα, hβ, hp_k, hq_k⟩ := hinv k hk
    have hq_k' : q k = β • sphVel (orb.c k) (orb.θ k) (orb.φ k) 0 +
        (β * lam) • sphPos (orb.c k) (orb.θ k) := by
      rw [hq_k]; simp [sphVel_def, smul_add, smul_smul, add_assoc]
    refine ⟨(span_pair_eq_of_nonzero_shear hα.ne' hβ.ne' _ _ _ _ hp_k hq_k').symm, fun j ↦ ?_⟩
    rw [hp_k]; simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hα.ne', false_or]
    exact ⟨fun hj ↦ by_contra fun hj_ne ↦ (sphPos_pos_of_ne (orb.c k) (orb.θ_mem k)
      hj_ne).ne' hj, fun hj ↦ hj ▸ sphPos_pairIndex _ _⟩
  · obtain ⟨α, β, lam, hα, hβ, hp_k, hq_k⟩ := hinv k (Nat.le_of_lt hk); rw [orb.c_step k]
    exact isBinaryCollisionStep_unscale hα hβ (orb.c k) (sphNextType (orb.c k) (orb.φ k))
      (orb.θ k) (orb.φ k) lam hp_k hq_k (isBinaryCollisionStep_of_sphStep (orb.θ_mem k)
        (orb.φ_mem k) (sphStep_rescaled hα hβ _ _ _ lam hp_k hq_k (hsteps k hk)))

private theorem cos_ne_zero_of_binary {r : ℝ} {ct ct' : CollisionType}
    {θ φ lam : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 π)
    {p₁ q₁ : EuclideanSpace ℝ (Fin 3)} {dt : ℝ}
    (hbin : IsBinaryCollisionStep r ct' (sphPos ct θ) (sphVel ct θ φ lam) p₁ q₁ dt) :
    cos φ ≠ 0 := by
  intro hcos0
  have hdt := ((isCollisionStep_def _ _ _ _ _ _).mp hbin.isCollisionStep).1
  have hp₁_z := binary_contact_zero hbin
  obtain ⟨_, _, _, _, _, hp₁_eq, hp₁_pos, _⟩ := (isBinaryCollisionStep_iff _ _ _ _ _ _ _).mp hbin
  have hcross := sph_ray_cross_identity ct θ φ lam dt
  rw [← hp₁_eq, hcos0] at hcross; simp only [mul_zero] at hcross
  have hsinθ := sin_pos_half hθ; have hcosθ := cos_pos_half hθ
  have hct_pos : 0 < p₁ ct.pairIndex := by simp [hp₁_eq, mul_pos hdt (sin_pos_of_mem_Ioo hφ)]
  have hne : ct' ≠ ct := fun heq ↦ hct_pos.ne' (heq ▸ hp₁_z)
  rcases (by cases ct <;> cases ct' <;> simp_all : ct' = nextTypePos ct ∨ ct' = nextTypeNeg ct)
    with rfl | rfl
  · have hpos2 := hp₁_pos (nextTypeNeg ct).pairIndex
      (fun heq ↦ (nextTypePos_ne_nextTypeNeg ct).symm (CollisionType.pairIndex_injective heq))
    rw [hp₁_z, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hcross
    exact hcross.elim hcosθ.ne' hpos2.ne'
  · have hpos1 := hp₁_pos (nextTypePos ct).pairIndex
      (fun heq ↦ nextTypePos_ne_nextTypeNeg ct (CollisionType.pairIndex_injective heq))
    rw [hp₁_z, mul_zero, sub_zero, mul_eq_zero] at hcross; exact hcross.elim hsinθ.ne' hpos1.ne'

private theorem cos_ne_zero_of_scaled_binary {r R : ℝ} {ct ct' : CollisionType}
    {θ φ lam : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 π)
    {p q p₁ q₁ : EuclideanSpace ℝ (Fin 3)} {dt : ℝ} (hp_ne : p ≠ 0) (hR : 0 < R)
    (hp : p = ‖p‖ • sphPos ct θ) (hq : q = R • sphVel ct θ φ lam)
    (hbin : IsBinaryCollisionStep r ct' p q p₁ q₁ dt) : cos φ ≠ 0 := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  have hsmul := hbin.smul (inv_pos.mpr hp_pos) (inv_pos.mpr hR)
  rw [(inv_smul_eq_iff₀ hp_pos.ne').mpr hp, (inv_smul_eq_iff₀ hR.ne').mpr hq] at hsmul
  exact cos_ne_zero_of_binary hθ hφ hsmul

/-- Any infinite physical binary collision trajectory with `0 < r` and non-degenerate initial
contact induces a corner-avoiding `SphericalOrbit r` realizing its exact collision sequence. -/
theorem sphericalOrbit_from_physical_binary {r : ℝ} (hr : 0 < r)
    {ct₀ : CollisionType} {seq : ℕ → CollisionType}
    {p q : ℕ → EuclideanSpace ℝ (Fin 3)} {dt : ℕ → ℝ}
    (hp₀_zero : p 0 ct₀.pairIndex = 0) (hp₀_pos : ∀ j ≠ ct₀.pairIndex, 0 < p 0 j)
    (hbin : ∀ k, IsBinaryCollisionStep r (seq k) (p k) (q k) (p (k + 1)) (q (k + 1)) (dt k)) :
    ∃ orb : SphericalOrbit r, orb.c 0 = ct₀ ∧ ∀ k, orb.c (k + 1) = seq k := by
  let c : ℕ → CollisionType | 0 => ct₀ | k + 1 => seq k
  have hc_con : ∀ k, p k (c k).pairIndex = 0 ∧ ∀ j ≠ (c k).pairIndex, 0 < p k j
    | 0 => ⟨hp₀_zero, hp₀_pos⟩
    | k + 1 => ⟨binary_contact_zero (hbin k),
        ((isBinaryCollisionStep_iff _ _ _ _ _ _ _).mp (hbin k)).2.2.2.2.2.2.1⟩
  have hp_ne : ∀ k, p k ≠ 0 := fun k h0 ↦ by
    have hpos := (hc_con k).2 (nextTypePos (c k)).pairIndex (by cases hc : c k <;> simp)
    rw [h0] at hpos; simp at hpos
  let State (k : ℕ) := { d : ℝ × ℝ × ℝ × ℝ //
    d.1 ∈ Set.Ioo 0 (π / 2) ∧ d.2.1 ∈ Set.Ioo 0 (π / 2) ∪ Set.Ioo (π / 2) π ∧
    0 < d.2.2.1 ∧ p k = ‖p k‖ • sphPos (c k) d.1 ∧
    q k = d.2.2.1 • sphVel (c k) d.1 d.2.1 d.2.2.2 }
  have hstep_from : ∀ k (st : State k), ∃ st' : State (k + 1),
      c (k + 1) = sphNextType (c k) st.1.2.1 ∧
      sphPos (c (k + 1)) st'.1.1 = sphTrigPos (c k) st.1.1 st.1.2.1 ∧
      sphVel (c (k + 1)) st'.1.1 st'.1.2.1 0 = sphTrigVel r (c k) st.1.1 st.1.2.1 := by
    rintro k ⟨⟨θ, φ, R, lam⟩, hθ, hφ, hR, hp_eq, hq_eq⟩
    have hpk_pos : 0 < ‖p k‖ := norm_pos_iff.mpr (hp_ne k)
    have hsc := sphStep_rescaled hpk_pos hR (c k) θ φ lam hp_eq hq_eq (hbin k).isCollisionStep
    have hbo := isBinaryCollisionStep_unscale hpk_pos hR (c k) (sphNextType (c k) φ)
      θ φ lam hp_eq hq_eq (isBinaryCollisionStep_of_sphStep hθ hφ hsc)
    have hc_eq : c (k + 1) = sphNextType (c k) φ := by
      have hz := binary_contact_zero hbo; by_contra hne
      exact ((hc_con (k + 1)).2 _
        (fun heq ↦ hne (CollisionType.pairIndex_injective heq.symm))).ne' hz
    obtain ⟨p_tri, _, hsp⟩ := sphTrigStep_matches_collisionStep hr hθ hφ hsc
    obtain ⟨⟨θ', φ'⟩, ⟨hθ', hφ'_Ioo, hpt, hvt⟩, _⟩ :=
      existsUnique_next_angles_of_sphTrig hr (c k) hθ hφ
    have hpos_eq : sphPos (c (k + 1)) θ' = sphTrigPos (c k) θ φ := hc_eq ▸ hpt
    have hvel_eq : sphVel (c (k + 1)) θ' φ' 0 = sphTrigVel r (c k) θ φ := hc_eq ▸ hvt
    have hp_s : p (k + 1) = ‖p (k + 1)‖ • sphPos (c (k + 1)) θ' := by
      have hn : ‖p (k + 1)‖ = ‖p k‖ * ‖(‖p k‖)⁻¹ • p (k + 1)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpk_pos)]
        field_simp [hpk_pos.ne']
      rw [hn, hpos_eq]
      conv_lhs => rw [← smul_inv_smul₀ hpk_pos.ne' (p (k + 1)), p_tri, smul_smul]
    have hq_m : q (k + 1) ∈
        Submodule.span ℝ {sphPos (c (k + 1)) θ', sphVel (c (k + 1)) θ' φ' 0} := by
      rw [hpos_eq, hvel_eq]; exact mem_span_of_inv_smul hR.ne' hsp
    have hq_o1 := ((isBinaryCollisionStep_iff _ _ _ _ _ _ _).mp (hbin (k + 1))).2.1 _
      (hc_con (k + 1)).1
    obtain ⟨R', γ', hR', hq_s⟩ := exists_vel_coeff_of_span hφ'_Ioo hq_m hq_o1
    exact ⟨⟨(θ', φ', R', γ' / R'), hθ', mem_Ioo_of_cos_ne_zero hφ'_Ioo
      (cos_ne_zero_of_scaled_binary hθ' hφ'_Ioo (hp_ne (k + 1)) hR' hp_s hq_s (hbin (k + 1))),
      hR', hp_s, hq_s⟩, hc_eq, hpos_eq, hvel_eq⟩
  have hst0_ne : Nonempty (State 0) := by
    have hq0_o := ((isBinaryCollisionStep_iff _ _ _ _ _ _ _).mp (hbin 0)).2.1 _ (hc_con 0).1
    obtain ⟨θ₀, hθ₀, φ₀, hφ₀, R₀, lam₀, hR₀, hp₀, hq₀⟩ :=
      exists_sphPos_sphVel_of_contact (c 0) (hp_ne 0) (hc_con 0).1 (hc_con 0).2 hq0_o
    exact ⟨⟨(θ₀, φ₀, R₀, lam₀), hθ₀, mem_Ioo_of_cos_ne_zero hφ₀
      (cos_ne_zero_of_scaled_binary hθ₀ hφ₀ (hp_ne 0) hR₀ hp₀ hq₀ (hbin 0)), hR₀, hp₀, hq₀⟩⟩
  let st : (k : ℕ) → State k :=
    Nat.rec (Classical.choice hst0_ne) (fun k cur ↦ Classical.choose (hstep_from k cur))
  refine ⟨⟨c, fun k ↦ (st k).1.1, fun k ↦ (st k).1.2.1, fun k ↦ (st k).2.1,
    fun k ↦ (st k).2.2.1, fun k ↦ (Classical.choose_spec (hstep_from k (st k))).1,
    fun k ↦ (Classical.choose_spec (hstep_from k (st k))).2.1,
    fun k ↦ (Classical.choose_spec (hstep_from k (st k))).2.2⟩, rfl, fun _ ↦ rfl⟩

private noncomputable def abWitnessQ2 (k : ℕ) : ℝ :=
  if Even k then (2 : ℝ) / 5 + (3 / 5) * ((1 : ℝ) / 3) ^ k
  else (2 : ℝ) / 5 + (1 / 5) * ((1 : ℝ) / 3) ^ k
private noncomputable def abWitnessP2 : ℕ → ℝ
  | 0 => 1 | k + 1 => abWitnessP2 k + ((3 : ℝ) / 5) ^ k * abWitnessQ2 k
private noncomputable def abWitnessP (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  if Even k then !₂[0, ((1 : ℝ) / 5) ^ k, abWitnessP2 k]
  else !₂[((1 : ℝ) / 5) ^ k, 0, abWitnessP2 k]
private noncomputable def abWitnessQ (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  if Even k then !₂[((1 : ℝ) / 5) * ((1 : ℝ) / 3) ^ k, -(((1 : ℝ) / 3) ^ k), abWitnessQ2 k]
  else !₂[-(((1 : ℝ) / 3) ^ k), ((1 : ℝ) / 5) * ((1 : ℝ) / 3) ^ k, abWitnessQ2 k]
private def abWitnessSeq (k : ℕ) : CollisionType := if Even k then .b else .a

private theorem one_le_abWitnessP2 (k : ℕ) : 1 ≤ abWitnessP2 k := by
  induction k with
  | zero => simp [abWitnessP2]
  | succ k ih =>
    have hq : 0 < abWitnessQ2 k := by
      by_cases hk : Even k <;> simp only [abWitnessQ2, hk, ↓reduceIte] <;> positivity
    simp only [abWitnessP2]; linarith [mul_nonneg (by positivity : 0 ≤ ((3 : ℝ) / 5) ^ k) hq.le]

private theorem abWitness_step (k : ℕ) :
    IsBinaryCollisionStep ((1 : ℝ) / 15) (abWitnessSeq k) (abWitnessP k) (abWitnessQ k)
      (abWitnessP (k + 1)) (abWitnessQ (k + 1)) (((3 : ℝ) / 5) ^ k) := by
  rw [isBinaryCollisionStep_iff]
  have hp2 : 0 < abWitnessP2 k := one_pos.trans_le (one_le_abWitnessP2 k)
  have hp2s : 0 < abWitnessP2 (k + 1) := one_pos.trans_le (one_le_abWitnessP2 (k + 1))
  have h0 : ((3 : ℝ) / 5) ^ k * ((3 ^ k : ℝ)⁻¹) = (5 ^ k : ℝ)⁻¹ := by
    rw [← inv_pow, ← inv_pow, ← mul_pow]; norm_num
  have h1 : (5 ^ k : ℝ)⁻¹ * 5⁻¹ = ((3 : ℝ) / 5) ^ k * (5⁻¹ * (3 ^ k : ℝ)⁻¹) := by
    linear_combination -5⁻¹ * h0
  by_cases hk : Even k <;>
    (have hk1 : Even (k + 1) ↔ ¬ Even k := by simp [Nat.even_add_one]
     refine ⟨by simp [abWitnessP, hk, inFirstOctant_iff, hp2.le],
       fun i hi ↦ by fin_cases i <;> simp [abWitnessP, abWitnessQ, hk, hp2.ne'] at hi ⊢,
       by simp [abWitnessSeq, abWitnessP, hk], by simp [abWitnessSeq, abWitnessQ, hk],
       by simp only [abWitnessSeq, abWitnessP, abWitnessQ, hk, ↓reduceIte,
            CollisionType.pairIndex_a, CollisionType.pairIndex_b, PiLp.toLp_apply, cons_val_zero,
            cons_val_one]; rw [neg_div_neg_eq, ← div_pow]; norm_num,
       by ext i; fin_cases i <;>
         simp [abWitnessP, abWitnessQ, abWitnessP2, hk, hk1, pow_succ, h0, h1],
       fun j hj ↦ by fin_cases j <;> simp [abWitnessSeq, abWitnessP, hk, hk1, hp2s] at hj ⊢,
       by ext i; fin_cases i <;>
         simp [abWitnessSeq, abWitnessQ, abWitnessQ2, hk, hk1, pow_succ] <;> ring⟩)

/-- Non-vacuity witness: there exists a genuine corner-avoiding `SphericalOrbit` at
`r = 1 / 15 ∈ (0, 1)` realizing the alternating collision sequence `a, b, a, b, ...`. -/
theorem exists_sphericalOrbit_witness :
    ∃ orb : SphericalOrbit (1 / 15 : ℝ), ∀ k, orb.c k = if Even k then .a else .b := by
  obtain ⟨orb, h0, hsucc⟩ := sphericalOrbit_from_physical_binary (r := 1 / 15) (by norm_num)
    (ct₀ := .a) (by simp [abWitnessP]) (fun j hj ↦ by
      fin_cases j <;> simp [abWitnessP, one_pos.trans_le (one_le_abWitnessP2 0)] at hj ⊢)
    abWitness_step
  refine ⟨orb, fun k ↦ ?_⟩; cases k with
  | zero => simp [h0]
  | succ k => rw [hsucc k, abWitnessSeq]; by_cases hk : Even k <;> simp [hk, Nat.even_add_one]

end DiscreteOrbits

/-! ### Impossible sequences `aca` / `cac` and 4-block decomposition -/

section ImpossibleSequencesAndBlocks

private theorem inner_toLp3 (a b c x y z : ℝ) :
    ⟪(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)), !₂[x, y, z]⟫_ℝ = a * x + b * y + c * z := by
  rw [euclidInner_eq]; simp
private theorem sq_sub_inv_sq_mul {s x y z : ℝ} (hs : s ≠ 0) :
    s ^ 2 * (x - (1 / s) * y * ((1 / s) * z)) = s ^ 2 * x - y * z := by field_simp

/-- Stepwise impossibility of `aca`. -/
theorem impos_aca_step {r : ℝ} (hr : 0 < r) {θ φ θ' φ' : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo (π / 2) π)
    (hθ' : θ' ∈ Set.Ioo 0 (π / 2)) (hvel : sphVel .c θ' φ' 0 = sphTrigVel r .a θ φ) :
    cos φ' < 0 ∧ sphNextType .c φ' = .b := by
  have hcosφ := cos_neg_of_mem_Ioo_half_pi_pi hφ
  have hsinφ := sin_pos_of_mem_Ioo (mem_Ioo_pi_of (Or.inr hφ))
  have hcosθ := cos_pos_half hθ; have hsinθ := sin_pos_half hθ; have hsinθ' := sin_pos_half hθ'
  set s := √(sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2)
  have hcs : 0 < cos φ ^ 2 := sq_pos_of_neg hcosφ
  have hsq : 0 < sin θ ^ 2 * sin φ ^ 2 + cos φ ^ 2 := by positivity
  have hs_pos : 0 < s := sqrt_pos.mpr hsq
  have hcq : collisionOp r .c (sphVel .a θ φ 0) =
      !₂[sin φ, -cos φ * sin θ + (1 + r) / 2 * (cos φ * cos θ), -r * (cos φ * cos θ)] := by
    ext i; fin_cases i <;> simp
  have hproj_z : s ^ 2 * sphTrigProj r .a θ φ 0 =
      sin φ * cos φ ^ 2 * cos θ * (cos θ + ((1 + r) / 2) * sin θ) := by
    rw [sphTrigProj_def, sphNextType_of_cos_neg .a hcosφ, nextTypeNeg_a, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, hcq, sphTrigPos_ac hcosφ, real_inner_smul_right,
      inner_toLp3, PiLp.smul_apply, smul_eq_mul]
    change s ^ 2 * (sin φ - (1 / s) * _ * ((1 / s) * (sin θ * sin φ))) = _
    rw [sq_sub_inv_sq_mul hs_pos.ne', sq_sqrt hsq.le]
    linear_combination -sin φ * cos φ ^ 2 * sin_sq_add_cos_sq θ
  have hproj_pos : 0 < sphTrigProj r .a θ φ 0 := by
    have : 0 < sin φ * cos φ ^ 2 * cos θ * (cos θ + ((1 + r) / 2) * sin θ) := by positivity
    nlinarith [sq_pos_of_pos hs_pos]
  have hvel0_pos : 0 < sphTrigVel r .a θ φ 0 := by
    rw [sphTrigVel_def, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (one_div_pos.mpr (norm_pos_iff.mpr (sphTrigProj_ne_zero hr .a hθ (Or.inr hφ))))
      hproj_pos
  have hc0 : -cos φ' * sin θ' = sphTrigVel r .a θ φ 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hvel
  exact ⟨by nlinarith, by rw [sphNextType_of_cos_neg .c (by nlinarith), nextTypeNeg_c]⟩

/-- Stepwise impossibility of `cac`. -/
theorem impos_cac_step {r : ℝ} (hr : 0 < r) {θ φ θ' φ' : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hφ : φ ∈ Set.Ioo 0 (π / 2))
    (hθ' : θ' ∈ Set.Ioo 0 (π / 2)) (hvel : sphVel .a θ' φ' 0 = sphTrigVel r .c θ φ) :
    0 < cos φ' ∧ sphNextType .a φ' = .b := by
  have hcosφ := cos_pos_half hφ; have hsinφ := sin_pos_of_mem_Ioo (mem_Ioo_pi_of (Or.inl hφ))
  have hcosθ := cos_pos_half hθ; have hsinθ := sin_pos_half hθ; have hcosθ' := cos_pos_half hθ'
  set s := √(cos φ ^ 2 + cos θ ^ 2 * sin φ ^ 2)
  have hs_pos : 0 < s := sqrt_pos.mpr (by positivity)
  have haq : collisionOp r .a (sphVel .c θ φ 0) =
      !₂[-r * (-cos φ * sin θ), (1 + r) / 2 * (-cos φ * sin θ) + cos φ * cos θ, sin φ] := by
    ext i; fin_cases i <;> simp
  have hproj_2 : s ^ 2 * sphTrigProj r .c θ φ 2 =
      sin φ * cos φ ^ 2 * sin θ * (sin θ + ((1 + r) / 2) * cos θ) := by
    rw [sphTrigProj_def, sphNextType_of_cos_pos .c hcosφ, nextTypePos_c, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, haq, sphTrigPos_ca hcosφ, real_inner_smul_right,
      inner_toLp3, PiLp.smul_apply, smul_eq_mul]
    change s ^ 2 * (sin φ - (1 / s) * _ * ((1 / s) * (cos θ * sin φ))) = _
    rw [sq_sub_inv_sq_mul hs_pos.ne', sq_sqrt (by positivity)]
    linear_combination -sin φ * cos φ ^ 2 * sin_sq_add_cos_sq θ
  have hproj_pos : 0 < sphTrigProj r .c θ φ 2 := by
    have : 0 < sin φ * cos φ ^ 2 * sin θ * (sin θ + ((1 + r) / 2) * cos θ) := by positivity
    nlinarith [sq_pos_of_pos hs_pos]
  have hvel2_pos : 0 < sphTrigVel r .c θ φ 2 := by
    rw [sphTrigVel_def, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (one_div_pos.mpr (norm_pos_iff.mpr (sphTrigProj_ne_zero hr .c hθ (Or.inl hφ))))
      hproj_pos
  have hc2 : cos φ' * cos θ' = sphTrigVel r .c θ φ 2 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hvel
  have hcosφ'_pos : 0 < cos φ' := (mul_pos_iff_of_pos_right hcosθ').mp (hc2 ▸ hvel2_pos)
  exact ⟨hcosφ'_pos, by rw [sphNextType_of_cos_pos .a hcosφ'_pos, nextTypePos_a]⟩

/-- Witness showing that projecting `C q(k)` onto `p(k)⊥` fails orthogonality to `p(k+1)` at
`(1/2, π/4, 3π/4)`, while the true projection `sphTrigVel` onto `p(k+1)⊥` is orthogonal. -/
theorem exists_aca_prevNormal_proj_not_orthog :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo 0 (π / 2), ∃ φ ∈ Set.Ioo (π / 2) π,
      let v := collisionOp r .c (sphVel .a θ φ 0)
      let p₁ := sphTrigPos .a θ φ
      ⟪p₁, v - ⟪v, sphPos .a θ⟫_ℝ • sphPos .a θ⟫_ℝ ≠ 0 ∧ ⟪p₁, sphTrigVel r .a θ φ⟫_ℝ = 0 := by
  have hθ : π / 4 ∈ Set.Ioo 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  have hφ : 3 * π / 4 ∈ Set.Ioo (π / 2) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, π / 4, hθ, 3 * π / 4, hφ, ?_,
    by rw [real_inner_comm]; exact inner_sphTrigVel_sphTrigPos (1 / 2) .a hθ (Or.inr hφ)⟩
  have hrt2 : 0 < √2 := sqrt_pos.mpr (by norm_num)
  have hcos3 : cos (3 * π / 4) = -(√2 / 2) := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  have hsin3 : sin (3 * π / 4) = √2 / 2 := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
  have hcos_neg : cos (3 * π / 4) < 0 := by linarith
  set s := √(sin (π / 4) ^ 2 * sin (3 * π / 4) ^ 2 + cos (3 * π / 4) ^ 2)
  have hcs : 0 < cos (3 * π / 4) ^ 2 := sq_pos_of_neg hcos_neg
  have hs_pos : 0 < s := sqrt_pos.mpr (by positivity)
  have hhalf : √2 / 2 * (√2 / 2) = (1 : ℝ) / 2 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcq : collisionOp (1 / 2) .c (sphVel .a (π / 4) (3 * π / 4) 0) =
      !₂[√2 / 2, 1 / 8, 1 / 4] := by
    ext i; fin_cases i <;> simp [hsin3, hcos3] <;> nlinarith [hhalf]
  have hp0 : sphPos .a (π / 4) = !₂[0, √2 / 2, √2 / 2] := by ext i; fin_cases i <;> simp
  have hv_in : ⟪collisionOp (1 / 2) .c (sphVel .a (π / 4) (3 * π / 4) 0),
      sphPos .a (π / 4)⟫_ℝ = 3 * √2 / 16 := by rw [hcq, hp0, inner_toLp3]; ring
  have hp1 : sphTrigPos .a (π / 4) (3 * π / 4) = (1 / s) • !₂[1 / 2, √2 / 2, 0] := by
    rw [sphTrigPos_ac hcos_neg]; change (1 / s) • _ = _
    rw [sin_pi_div_four, hsin3, hcos3, hhalf, neg_neg]
  have hsub : (!₂[√2 / 2, 1 / 8, 1 / 4] : EuclideanSpace ℝ (Fin 3)) -
      (3 * √2 / 16) • !₂[0, √2 / 2, √2 / 2] = !₂[√2 / 2, -1 / 16, 1 / 16] := by
    ext i; fin_cases i <;> simp <;> nlinarith [hhalf]
  rw [hp1, hv_in, hcq, hp0, hsub, real_inner_smul_left, inner_toLp3]
  exact mul_ne_zero (one_div_ne_zero hs_pos.ne') (by nlinarith [hrt2])

/-- No `SphericalOrbit r` (`0 < r`) contains the collision pattern `a → c → a`. -/
theorem impos_aca_spherical {r : ℝ} (hr : 0 < r) (orb : SphericalOrbit r) (k : ℕ)
    (hk : orb.c k = .a) (hk1 : orb.c (k + 1) = .c) :
    orb.c (k + 2) = .b ∧ orb.c (k + 2) ≠ .a := by
  have hφ_neg : orb.φ k ∈ Set.Ioo (π / 2) π := (orb.φ_mem k).elim
    (fun h ↦ absurd (hk1.symm.trans (show orb.c (k + 1) = .b by
      simp [orb.c_step k, hk, cos_pos_half h])) (by decide)) id
  have hc2 : orb.c (k + 2) = .b := by
    rw [orb.c_step (k + 1), hk1]
    exact (impos_aca_step hr (orb.θ_mem k) hφ_neg (orb.θ_mem (k + 1))
      (by simpa [hk, hk1] using orb.vel_step k)).2
  exact ⟨hc2, by rw [hc2]; decide⟩

/-- No `SphericalOrbit r` (`0 < r`) contains the collision pattern `c → a → c`. -/
theorem impos_cac_spherical {r : ℝ} (hr : 0 < r) (orb : SphericalOrbit r) (k : ℕ)
    (hk : orb.c k = .c) (hk1 : orb.c (k + 1) = .a) :
    orb.c (k + 2) = .b ∧ orb.c (k + 2) ≠ .c := by
  have hφ_pos : orb.φ k ∈ Set.Ioo 0 (π / 2) := (orb.φ_mem k).elim id
    (fun h ↦ absurd (hk1.symm.trans (show orb.c (k + 1) = .b by
      simp [orb.c_step k, hk, cos_neg_of_mem_Ioo_half_pi_pi h])) (by decide))
  have hc2 : orb.c (k + 2) = .b := by
    rw [orb.c_step (k + 1), hk1]
    exact (impos_cac_step hr (orb.θ_mem k) hφ_pos (orb.θ_mem (k + 1))
      (by simpa [hk, hk1] using orb.vel_step k)).2
  exact ⟨hc2, by rw [hc2]; decide⟩

/-- The four elementary collision blocks `ab`, `cb`, `acb`, `cab`. -/
def IsFourBlock (blk : List CollisionType) : Prop :=
  blk = [.a, .b] ∨ blk = [.c, .b] ∨ blk = [.a, .c, .b] ∨ blk = [.c, .a, .b]
@[simp, grind =] theorem isFourBlock_iff (blk : List CollisionType) : IsFourBlock blk ↔
    blk = [.a, .b] ∨ blk = [.c, .b] ∨ blk = [.a, .c, .b] ∨ blk = [.c, .a, .b] := by
  exact Iff.rfl

private theorem next_fourBlock_of_ne_b {c : ℕ → CollisionType}
    (hAdj : ∀ k, c (k + 1) ≠ c k)
    (hACA : ∀ k, c k = .a → c (k + 1) = .c → c (k + 2) ≠ .a)
    (hCAC : ∀ k, c k = .c → c (k + 1) = .a → c (k + 2) ≠ .c) {k : ℕ} (hk : c k ≠ .b) :
    ∃ blk : List CollisionType, IsFourBlock blk ∧ 2 ≤ blk.length ∧
      c (k + blk.length - 1) = .b ∧ ∀ i : Fin blk.length, c (k + i.1) = blk[i.1] := by
  cases h0 : c k
  · cases h1 : c (k + 1)
    · exact absurd (h1.trans h0.symm) (hAdj k)
    · exact ⟨[.a, .b], Or.inl rfl, by decide, h1, fun i ↦ by fin_cases i <;> simp [h0, h1]⟩
    · have := h1 ▸ hAdj (k + 1); have := hACA k h0 h1
      have h2 : c (k + 2) = .b := by cases h : c (k + 2) <;> simp_all
      exact ⟨[.a, .c, .b], Or.inr (Or.inr (Or.inl rfl)), by decide, h2,
        fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · exact absurd h0 hk
  · cases h1 : c (k + 1)
    · have := h1 ▸ hAdj (k + 1); have := hCAC k h0 h1
      have h2 : c (k + 2) = .b := by cases h : c (k + 2) <;> simp_all
      exact ⟨[.c, .a, .b], Or.inr (Or.inr (Or.inr rfl)), by decide, h2,
        fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
    · exact ⟨[.c, .b], Or.inr (Or.inl rfl), by decide, h1,
        fun i ↦ by fin_cases i <;> simp [h0, h1]⟩
    · exact absurd (h1.trans h0.symm) (hAdj k)

private theorem next_fourBlock_of_b {c : ℕ → CollisionType}
    (hAdj : ∀ k, c (k + 1) ≠ c k)
    (hACA : ∀ k, c k = .a → c (k + 1) = .c → c (k + 2) ≠ .a)
    (hCAC : ∀ k, c k = .c → c (k + 1) = .a → c (k + 2) ≠ .c) {k : ℕ} (hk : c k = .b) :
    ∃ blk : List CollisionType, IsFourBlock blk ∧ 2 ≤ blk.length ∧
      c (k + blk.length) = .b ∧ ∀ i : Fin blk.length, c (k + 1 + i.1) = blk[i.1] := by
  obtain ⟨blk, hblk, hlen, hb, hm⟩ := next_fourBlock_of_ne_b hAdj hACA hCAC (hk ▸ hAdj k)
  exact ⟨blk, hblk, hlen,
    by rwa [show k + 1 + blk.length - 1 = k + blk.length by omega] at hb, hm⟩

/-- At most two non-`b` collisions separate consecutive `b` collisions. -/
theorem b_recurs_two_or_three {c : ℕ → CollisionType}
    (hAdj : ∀ k, c (k + 1) ≠ c k)
    (hACA : ∀ k, c k = .a → c (k + 1) = .c → c (k + 2) ≠ .a)
    (hCAC : ∀ k, c k = .c → c (k + 1) = .a → c (k + 2) ≠ .c)
    {k : ℕ} (hk : c k = .b) : c (k + 2) = .b ∨ c (k + 3) = .b := by
  obtain ⟨blk, hblk, _, hb, _⟩ := next_fourBlock_of_b hAdj hACA hCAC hk
  rcases hblk with rfl | rfl | rfl | rfl <;> [left; left; right; right] <;> exact hb

/-- Every triple of consecutive collision indices contains at least one `b` collision. -/
theorem b_in_every_three {c : ℕ → CollisionType}
    (hAdj : ∀ k, c (k + 1) ≠ c k)
    (hACA : ∀ k, c k = .a → c (k + 1) = .c → c (k + 2) ≠ .a)
    (hCAC : ∀ k, c k = .c → c (k + 1) = .a → c (k + 2) ≠ .c)
    (k : ℕ) : c k = .b ∨ c (k + 1) = .b ∨ c (k + 2) = .b := by
  by_cases h0 : c k = .b
  · exact Or.inl h0
  · obtain ⟨blk, hblk, _, hb, _⟩ := next_fourBlock_of_ne_b hAdj hACA hCAC h0
    rcases hblk with rfl | rfl | rfl | rfl <;>
      simp only [List.length_cons, List.length_nil] at hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hb)
    · exact Or.inr (Or.inr hb)

/-- Infinitely many collisions of type `b` occur. -/
theorem infinite_b_collisions {c : ℕ → CollisionType}
    (hAdj : ∀ k, c (k + 1) ≠ c k)
    (hACA : ∀ k, c k = .a → c (k + 1) = .c → c (k + 2) ≠ .a)
    (hCAC : ∀ k, c k = .c → c (k + 1) = .a → c (k + 2) ≠ .c) :
    Set.Infinite {k : ℕ | 0 < k ∧ c k = .b} := by
  rw [Set.infinite_iff_exists_gt]; intro N
  rcases b_in_every_three hAdj hACA hCAC (N + 1) with hb | hb | hb
  · exact ⟨N + 1, ⟨Nat.succ_pos N, hb⟩, Nat.lt_succ_self N⟩
  · exact ⟨N + 2, ⟨Nat.succ_pos (N + 1), hb⟩, by omega⟩
  · exact ⟨N + 3, ⟨Nat.succ_pos (N + 2), hb⟩, by omega⟩

private theorem match_append_of_eq {c : ℕ → CollisionType} {l l₁ l₂ : List CollisionType}
    {s : ℕ} (hl : l = l₁ ++ l₂)
    (h₁ : ∀ i : Fin l₁.length, c (s + i.1) = l₁[i.1])
    (h₂ : ∀ i : Fin l₂.length, c (s + l₁.length + i.1) = l₂[i.1]) :
    ∀ i : Fin l.length, c (s + i.1) = l[i.1] := fun i ↦ by
  have hi : i.1 < (l₁ ++ l₂).length := hl ▸ i.isLt
  have hget : l[i.1] = (l₁ ++ l₂)[i.1]'hi := by simp only [hl]
  rw [hget]
  by_cases hlt : i.1 < l₁.length
  · rw [List.getElem_append_left hlt]; exact h₁ ⟨i.1, hlt⟩
  · have hge := Nat.le_of_not_lt hlt
    have hi' : i.1 < l₁.length + l₂.length := by simpa only [List.length_append] using hi
    rw [List.getElem_append_right hge]
    have hres := h₂ ⟨i.1 - l₁.length, by omega⟩
    rwa [← show s + i.1 = s + l₁.length + (i.1 - l₁.length) by omega] at hres

private theorem fourBlock_stream_from_b {c : ℕ → CollisionType}
    (hAdj : ∀ k, c (k + 1) ≠ c k)
    (hACA : ∀ k, c k = .a → c (k + 1) = .c → c (k + 2) ≠ .a)
    (hCAC : ∀ k, c k = .c → c (k + 1) = .a → c (k + 2) ≠ .c) {k₀ : ℕ} (hk₀ : c k₀ = .b) :
    ∃ b : ℕ → List CollisionType, (∀ n, IsFourBlock (b n)) ∧
      (∀ N, c (k₀ + ((List.ofFn (fun j : Fin N ↦ b j.1)).flatten).length) = .b) ∧
      ∀ N, ∀ i : Fin ((List.ofFn (fun j : Fin N ↦ b j.1)).flatten).length,
        c (k₀ + 1 + i.1) = ((List.ofFn (fun j : Fin N ↦ b j.1)).flatten)[i.1] := by
  let stepB : {k : ℕ // c k = .b} → List CollisionType × {k : ℕ // c k = .b} := fun ⟨k, hk⟩ ↦
    let ex := next_fourBlock_of_b hAdj hACA hCAC hk
    (Classical.choose ex, ⟨k + (Classical.choose ex).length, (Classical.choose_spec ex).2.2.1⟩)
  let state : ℕ → {k : ℕ // c k = .b} := Nat.rec ⟨k₀, hk₀⟩ (fun _ st ↦ (stepB st).2)
  let b : ℕ → List CollisionType := fun n ↦ (stepB (state n)).1
  have hpref : ∀ N, (state N).1 = k₀ + ((List.ofFn (fun j : Fin N ↦ b j.1)).flatten).length ∧
      ∀ i : Fin ((List.ofFn (fun j : Fin N ↦ b j.1)).flatten).length,
        c (k₀ + 1 + i.1) = ((List.ofFn (fun j : Fin N ↦ b j.1)).flatten)[i.1] := fun N ↦ by
    induction N with
    | zero => exact ⟨by simp [state], fun i ↦ Fin.elim0 i⟩
    | succ N ih =>
      have hspec := Classical.choose_spec (next_fourBlock_of_b hAdj hACA hCAC (state N).2)
      have hflat : (List.ofFn (fun j : Fin (N + 1) ↦ b j.1)).flatten =
          (List.ofFn (fun j : Fin N ↦ b j.1)).flatten ++ b N := by
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      have hstate_len := ih.1
      have hlen : (state (N + 1)).1 =
          k₀ + ((List.ofFn (fun j : Fin (N + 1) ↦ b j.1)).flatten).length := by
        rw [hflat, List.length_append]; change (state N).1 + (b N).length = _; omega
      refine ⟨hlen, match_append_of_eq hflat ih.2 fun j ↦ ?_⟩
      have hres := hspec.2.2.2 j
      rwa [show k₀ + 1 + (List.ofFn (fun j : Fin N ↦ b j.1)).flatten.length + j.1 =
        (state N).1 + 1 + j.1 by omega]
  exact ⟨b, fun n ↦ (Classical.choose_spec (next_fourBlock_of_b hAdj hACA hCAC (state n).2)).1,
    fun N ↦ (hpref N).1 ▸ (state N).2, fun N i ↦ (hpref N).2 i⟩

/-- Finite-prefix 4-block decomposition starting right after any `b` collision (`c k₀ = .b`). -/
theorem fourBlock_prefix_after_b {c : ℕ → CollisionType}
    (hAdj : ∀ k, c (k + 1) ≠ c k)
    (hACA : ∀ k, c k = .a → c (k + 1) = .c → c (k + 2) ≠ .a)
    (hCAC : ∀ k, c k = .c → c (k + 1) = .a → c (k + 2) ≠ .c)
    {k₀ : ℕ} (hk₀ : c k₀ = .b) (n : ℕ) :
    ∃ blocks : List (List CollisionType), blocks.length = n ∧ (∀ b ∈ blocks, IsFourBlock b) ∧
      2 * n ≤ blocks.flatten.length ∧ c (k₀ + blocks.flatten.length) = .b ∧
      ∀ i : Fin blocks.flatten.length, c (k₀ + 1 + i.1) = blocks.flatten[i.1] := by
  obtain ⟨b, hb_four, hb_end, hb_match⟩ := fourBlock_stream_from_b hAdj hACA hCAC hk₀
  have hlen_two : ∀ l : List (List CollisionType), (∀ x ∈ l, IsFourBlock x) →
      2 * l.length ≤ l.flatten.length := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : 2 ≤ a.length := by rcases hl a (by simp) with rfl | rfl | rfl | rfl <;> decide
      have ht := ih (fun x hx ↦ hl x (by simp [hx]))
      rw [List.length_cons, List.flatten_cons, List.length_append]; omega
  refine ⟨List.ofFn (fun j : Fin n ↦ b j.1), List.length_ofFn, fun x hx ↦ ?_, ?_, hb_end n,
    hb_match n⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hb_four j.1
  · have h := hlen_two (List.ofFn (fun j : Fin n ↦ b j.1)) fun x hx ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hb_four j.1
    simpa only [List.length_ofFn] using h

/-- Complete 4-block decomposition into `ab`, `cb`, `acb`, `cab`. -/
theorem fourBlock_decomposition {c : ℕ → CollisionType}
    (hAdj : ∀ k, c (k + 1) ≠ c k)
    (hACA : ∀ k, c k = .a → c (k + 1) = .c → c (k + 2) ≠ .a)
    (hCAC : ∀ k, c k = .c → c (k + 1) = .a → c (k + 2) ≠ .c) :
    ∃ (b : ℕ → List CollisionType) (s : ℕ), s ≤ 1 ∧ (s = 1 ↔ c 0 = .b) ∧
      (∀ n, IsFourBlock (b n)) ∧
      ∀ N, ∀ i : Fin ((List.ofFn (fun j : Fin N ↦ b j.1)).flatten).length,
        c (s + i.1) = ((List.ofFn (fun j : Fin N ↦ b j.1)).flatten)[i.1] := by
  by_cases hc0 : c 0 = .b
  · obtain ⟨b, hb_four, _, hmatch⟩ := fourBlock_stream_from_b hAdj hACA hCAC hc0
    exact ⟨b, 1, le_rfl, ⟨fun _ ↦ hc0, fun _ ↦ rfl⟩, hb_four,
      fun N i ↦ by simpa only [Nat.zero_add] using hmatch N i⟩
  · obtain ⟨b₀, hb₀, hlen₀, hb_end₀, hmatch₀⟩ := next_fourBlock_of_ne_b hAdj hACA hCAC hc0
    obtain ⟨bRest, hbRest_four, _, hmatchRest⟩ := fourBlock_stream_from_b hAdj hACA hCAC hb_end₀
    let b : ℕ → List CollisionType | 0 => b₀ | n + 1 => bRest n
    refine ⟨b, 0, Nat.zero_le 1, ⟨by simp, fun h ↦ absurd h hc0⟩,
      fun n ↦ match n with | 0 => hb₀ | n + 1 => hbRest_four n, fun N ↦ ?_⟩
    cases N with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ m =>
      have hflat : (List.ofFn (fun j : Fin (m + 1) ↦ b j.1)).flatten =
          b₀ ++ (List.ofFn (fun j : Fin m ↦ bRest j.1)).flatten := by
        rw [List.ofFn_succ, List.flatten_cons]; rfl
      refine match_append_of_eq hflat hmatch₀ fun j ↦ ?_
      have hres := hmatchRest m j
      rwa [show 0 + b₀.length + j.1 = 0 + b₀.length - 1 + 1 + j.1 by omega]

/-- At most two non-`b` collisions separate consecutive `b` collisions along a
`SphericalOrbit r` (`0 < r`). -/
theorem SphericalOrbit.b_recurs_two_or_three {r : ℝ} (hr : 0 < r) (orb : SphericalOrbit r)
    {k : ℕ} (hk : orb.c k = .b) : orb.c (k + 2) = .b ∨ orb.c (k + 3) = .b :=
  Papers.arxiv_2411_10324.b_recurs_two_or_three orb.c_succ_ne
    (fun k h0 h1 ↦ (impos_aca_spherical hr orb k h0 h1).2)
    (fun k h0 h1 ↦ (impos_cac_spherical hr orb k h0 h1).2) hk

/-- Infinite recurrence of `b` collisions along any `SphericalOrbit r` (`0 < r`). -/
theorem SphericalOrbit.infinite_b_collisions {r : ℝ} (hr : 0 < r) (orb : SphericalOrbit r) :
    Set.Infinite {k : ℕ | 0 < k ∧ orb.c k = .b} :=
  Papers.arxiv_2411_10324.infinite_b_collisions orb.c_succ_ne
    (fun k h0 h1 ↦ (impos_aca_spherical hr orb k h0 h1).2)
    (fun k h0 h1 ↦ (impos_cac_spherical hr orb k h0 h1).2)

/-- Complete 4-block decomposition along any `SphericalOrbit r` (`0 < r`). -/
theorem SphericalOrbit.fourBlock_decomposition {r : ℝ} (hr : 0 < r) (orb : SphericalOrbit r) :
    ∃ (b : ℕ → List CollisionType) (s : ℕ), s ≤ 1 ∧ (s = 1 ↔ orb.c 0 = .b) ∧
      (∀ n, IsFourBlock (b n)) ∧
      ∀ N, ∀ i : Fin ((List.ofFn (fun j : Fin N ↦ b j.1)).flatten).length,
        orb.c (s + i.1) = ((List.ofFn (fun j : Fin N ↦ b j.1)).flatten)[i.1] :=
  Papers.arxiv_2411_10324.fourBlock_decomposition orb.c_succ_ne
    (fun k h0 h1 ↦ (impos_aca_spherical hr orb k h0 h1).2)
    (fun k h0 h1 ↦ (impos_cac_spherical hr orb k h0 h1).2)

end ImpossibleSequencesAndBlocks

end Papers.arxiv_2411_10324
