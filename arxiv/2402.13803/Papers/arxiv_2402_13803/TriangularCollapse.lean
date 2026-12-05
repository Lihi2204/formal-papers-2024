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

public import Papers.arxiv_2402_13803.GeneralCollapse
public import Papers.arxiv_2402_13803.LimitingMatrix

/-!
# Triangular Inelastic Collapse: Geometry, Periodic Order, and Matrix Evolution

Formalization of triangular inelastic collapse (`IsTriangularCollapse`), equilateral limit
geometry and dimension bound $d \ge 2$, eventual $3$-periodic collision order
$(0,1), (0,2), (1,2)$ up to particle relabeling, the complete singularity-order dichotomy into
$2$-periodic or $3$-periodic sequences, unconditional finiteness of maximal collision gaps for any
three-particle inelastic collapse, vanishing of all normal relative velocities, and the
three-collision velocity operator evolution and convergence to the limiting velocity matrix
$\mathfrak{A}_\infty$ from Section 5 (Sections 5.1–5.3), Section 3.2, and the Introduction of
Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension
$d \geq 2$* (`arXiv:2402.13803`).

## Main declarations

- `Papers.arxiv_2402_13803.IsTriangularCollapse`, `isTriangularCollapse_def`,
  `IsTriangularCollapse.perm`, `isTriangularCollapse_perm_iff`,
  `IsTriangularCollapse.equilateral_limit_geometry`, `IsTriangularCollapse.two_le_dim`.
- `IsTriangularCollapse.eventually_next_p12_of_p01_p02`,
  `IsTriangularCollapse.eventually_three_step_periodic`,
  `IsTriangularCollapse.eventually_periodic_order`,
  `IsInelasticCollapse.eventually_periodic_two_or_three`.
- `IsTriangularCollapse.hasFiniteMaxGaps`, `IsTriangularCollapse.hasFiniteMaxGap`,
  `IsInelasticCollapse.hasFiniteMaxGaps`,
  `IsInelasticCollapse.summable_postCollision_normalVel_sq_of_infCollides`,
  `IsInelasticCollapse.tendsto_postCollision_normalVel_zero_of_infCollides`,
  `IsInelasticCollapse.summable_preCollision_normalVel_sq_of_infCollides`,
  `IsInelasticCollapse.tendsto_preCollision_normalVel_zero_of_infCollides`,
  `IsTriangularCollapse.summable_preCollision_normalVel_sq`,
  `IsTriangularCollapse.tendsto_preCollision_normalVel_zero`,
  `IsTriangularCollapse.summable_postCollision_normalVel_sq`,
  `IsTriangularCollapse.tendsto_postCollision_normalVel_zero`.
- `Papers.arxiv_2402_13803.relVelPair`, `relVelPair_def`, `relVelPair_apply`,
  `relVelPair_step_p01`, `relVelPair_step_p02`, `relVelPair_step_p12`,
  `Papers.arxiv_2402_13803.cycleVelocityOp`, `cycleVelocityOp_def`, `cycleVelocityOp_apply`,
  `Papers.arxiv_2402_13803.iteratedCycleVelocityOp`, `relVelPair_cycle_step`,
  `relVelPair_iteratedCycle`, `tendsto_cycleVelocityOp_of_tendsto`,
  `tendsto_subseq_cycleVelocityOp_of_tendsto`,
  `IsTriangularCollapse.exists_tendsto_cycleVelocityOp`,
  `IsTriangularCollapse.exists_relabeled_cycle_evolution`.
- `Papers.arxiv_2402_13803.not_isTriangularCollapse`,
  `IsInelasticCollapse.not_all_infCollides`.

## Source correspondence

Corresponds to `main.tex`, Section 5 (labelled `SSECTIO3.5`),
Section 3.2 (`main.tex` line 627), and Introduction (`main.tex` lines 120–125):
- Definition and equilateral geometry: `IsTriangularCollapse`,
  `IsTriangularCollapse.equilateral_limit_geometry`, `IsTriangularCollapse.two_le_dim`.
- Eventual $3$-periodic collision order (`\label{PROPOSS3.5OrdreTriagColla}`,
  `\eqref{EQUATSS3.5Eta1_Explicite_}`, `\eqref{EQUATSS3.5ConclusionEta1>}`):
  `IsTriangularCollapse.eventually_next_p12_of_p01_p02`,
  `IsTriangularCollapse.eventually_periodic_order`,
  `IsInelasticCollapse.eventually_periodic_two_or_three`.
- Finite maximal gaps and normal velocity convergence (`\label{PROPOSS3.5CTriaConveNorma}`,
  `main.tex` line 627): `IsTriangularCollapse.hasFiniteMaxGaps`,
  `IsInelasticCollapse.hasFiniteMaxGaps`,
  `IsTriangularCollapse.tendsto_preCollision_normalVel_zero`,
  `IsTriangularCollapse.tendsto_postCollision_normalVel_zero`.
- Collision matrix evolution and convergence (`\eqref{EQUATSS3.5VitesColli_0-1_}`,
  `\eqref{EQUATSS3.5DefinMatrix_A_a}`–`\eqref{EQUATSS3.5DefinMatrix_A_c}`): `relVelPair`,
  `relVelPair_step_p01`,
  `relVelPair_step_p02`, `relVelPair_step_p12`, `cycleVelocityOp`, `iteratedCycleVelocityOp`,
  `relVelPair_iteratedCycle`, `tendsto_subseq_cycleVelocityOp_of_tendsto`,
  `IsTriangularCollapse.exists_tendsto_cycleVelocityOp`,
  `IsTriangularCollapse.exists_relabeled_cycle_evolution`.

## Formalization Notes

- In the proof of `\label{PROPOSS3.5OrdreTriagColla}` (`main.tex`, line 1750), the square-root
  factor from line 1746 is misprinted as $\sqrt{-\zeta}$ instead of $\sqrt{1 - \zeta}$.
- In Section 5.3 (`main.tex`, lines 1824–1888), $W_i(t_n)$ denotes the pre-collisional relative
  velocity just before the collision at $t_n$ (matching the post-collisional velocity after the
  preceding collision during free flight); in our convention where `z (t m)` is post-collisional
  after collision `m`, collision `m + 1` maps `relVelPair (z (t m))` to
  `relVelPair (z (t (m + 1)))` via the contact direction at `t (m + 1)`.
-/

public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

/-! ### 1. Definition and equilateral limit geometry -/

section Geometry

variable {d : ℕ}

/-- Triangular inelastic collapse of a three-particle `r`-inelastic hard-sphere flow on `[0, τStar)`
in which all three particle pairs collide infinitely often. -/
def IsTriangularCollapse (r : ℝ) (z : ℝ → ThreeBodyState d) (τStar : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) : Prop :=
  IsInelasticCollapse r z τStar t p ∧ ∀ q : Pair, infCollides p q

/-- Characterization of `IsTriangularCollapse`. -/
theorem isTriangularCollapse_def (r : ℝ) (z : ℝ → ThreeBodyState d) (τStar : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) :
    IsTriangularCollapse r z τStar t p ↔
      IsInelasticCollapse r z τStar t p ∧ ∀ q : Pair, infCollides p q :=
  Iff.rfl

namespace IsTriangularCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Underlying `IsInelasticCollapse` of a triangular collapse. -/
theorem collapse (h : IsTriangularCollapse r z τStar t p) :
    IsInelasticCollapse r z τStar t p := h.1

/-- Every pair collides infinitely often during a triangular collapse. -/
theorem infCollides_all (h : IsTriangularCollapse r z τStar t p) (q : Pair) :
    infCollides p q := h.2 q

/-- Particle-relabeling invariance of `IsTriangularCollapse`. -/
theorem perm (h : IsTriangularCollapse r z τStar t p) (σ : Equiv.Perm (Fin 3)) :
    IsTriangularCollapse r (fun s ↦ (z s).perm σ) τStar t (fun n ↦ (p n).mapPerm σ) := by
  rw [isTriangularCollapse_def]
  refine ⟨h.collapse.perm σ, fun q ↦ ?_⟩
  simpa only [← infCollides_mapPerm p σ (q.mapPerm σ⁻¹), Pair.mapPerm_mapPerm_inv] using
    h.infCollides_all (q.mapPerm σ⁻¹)

end IsTriangularCollapse

/-- Equivariance of `IsTriangularCollapse` under particle relabeling. -/
theorem isTriangularCollapse_perm_iff (r : ℝ) (z : ℝ → ThreeBodyState d) (τStar : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) (σ : Equiv.Perm (Fin 3)) :
    IsTriangularCollapse r (fun s ↦ (z s).perm σ) τStar t (fun n ↦ (p n).mapPerm σ) ↔
      IsTriangularCollapse r z τStar t p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.perm σ⟩
  have hinv := h.perm σ⁻¹
  simpa only [← ThreeBodyState.perm_mul, inv_mul_cancel, ThreeBodyState.perm_one,
    Pair.mapPerm_inv_mapPerm] using hinv

namespace IsTriangularCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Equilateral limit geometry of a triangular collapse: particle positions `(z (t n)).pos i`
converge to `xBar i` at mutual unit distances, and the three contact directions converge to unit
vectors `ω₁Bar`, `ω₂Bar`, `ω₃Bar` satisfying `ω₃Bar = ω₂Bar - ω₁Bar` and `⟪ω₁Bar, ω₂Bar⟫ = 1 / 2`.
-/
theorem equilateral_limit_geometry (h : IsTriangularCollapse r z τStar t p) :
    ∃ (xBar : Fin 3 → EuclideanSpace ℝ (Fin d))
      (ω₁Bar ω₂Bar ω₃Bar : EuclideanSpace ℝ (Fin d)),
      ω₁Bar = xBar 1 - xBar 0 ∧
      ω₂Bar = xBar 2 - xBar 0 ∧
      ω₃Bar = xBar 2 - xBar 1 ∧
      ω₃Bar = ω₂Bar - ω₁Bar ∧
      ‖ω₁Bar‖ = 1 ∧ ‖ω₂Bar‖ = 1 ∧ ‖ω₂Bar - ω₁Bar‖ = 1 ∧
      ⟪ω₁Bar, ω₂Bar⟫ = 1 / 2 ∧
      (∀ i : Fin 3, Filter.Tendsto (fun n ↦ (z (t n)).pos i) Filter.atTop (nhds (xBar i))) ∧
      Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar) ∧
      Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar) ∧
      Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 1 2) Filter.atTop (nhds ω₃Bar) := by
  rcases h.collapse.tendsto_pos_at_collision with ⟨xBar, hx⟩
  let ω₁Bar := xBar 1 - xBar 0
  let ω₂Bar := xBar 2 - xBar 0
  let ω₃Bar := xBar 2 - xBar 1
  have hω₃_eq : ω₃Bar = ω₂Bar - ω₁Bar := by dsimp only [ω₁Bar, ω₂Bar, ω₃Bar]; abel
  have hnorm₁ : ‖ω₁Bar‖ = 1 := by
    simpa [ω₁Bar, Pair.fst_p01, Pair.snd_p01] using
      h.collapse.norm_limitPos_sub_eq_one_of_infCollides hx (h.infCollides_all .p01)
  have hnorm₂ : ‖ω₂Bar‖ = 1 := by
    simpa [ω₂Bar, Pair.fst_p02, Pair.snd_p02] using
      h.collapse.norm_limitPos_sub_eq_one_of_infCollides hx (h.infCollides_all .p02)
  have hnorm₃ : ‖ω₂Bar - ω₁Bar‖ = 1 := by
    rw [← hω₃_eq]
    simpa [ω₃Bar, Pair.fst_p12, Pair.snd_p12] using
      h.collapse.norm_limitPos_sub_eq_one_of_infCollides hx (h.infCollides_all .p12)
  refine ⟨xBar, ω₁Bar, ω₂Bar, ω₃Bar, rfl, rfl, rfl, hω₃_eq, hnorm₁, hnorm₂, hnorm₃,
    inner_eq_half_of_equilateral hnorm₁ hnorm₂ hnorm₃, hx, ?_, ?_, ?_⟩
  · simpa [ω₁Bar, Pair.fst_p01, Pair.snd_p01] using
      h.collapse.tendsto_contactDir_of_infCollides hx (h.infCollides_all .p01)
  · simpa [ω₂Bar, Pair.fst_p02, Pair.snd_p02] using
      h.collapse.tendsto_contactDir_of_infCollides hx (h.infCollides_all .p02)
  · simpa [ω₃Bar, Pair.fst_p12, Pair.snd_p12] using
      h.collapse.tendsto_contactDir_of_infCollides hx (h.infCollides_all .p12)

/-- Any triangular collapse requires ambient spatial dimension `2 ≤ d`, since an equilateral
configuration of three unit spheres embeds two orthonormal vectors into `EuclideanSpace ℝ (Fin d)`.
-/
theorem two_le_dim (h : IsTriangularCollapse r z τStar t p) : 2 ≤ d := by
  by_cases hd0 : d = 0
  · subst hd0
    rcases h.equilateral_limit_geometry with ⟨_, ω₁Bar, _, _, _, _, _, _, h₁, _, _, _, _, _, _, _⟩
    rw [Subsingleton.elim ω₁Bar 0, norm_zero] at h₁
    exact absurd h₁ zero_ne_one
  · by_cases hd1 : d = 1
    · subst hd1
      rcases h.equilateral_limit_geometry with
        ⟨_, ω₁Bar, ω₂Bar, _, _, _, _, _, h₁, h₂, h₃, _, _, _, _, _⟩
      let ωp := equilateralPerp₁ ω₁Bar ω₂Bar
      have hp_norm : ‖ωp‖ = 1 := norm_equilateralPerp₁ h₁ h₂ h₃
      have hp_ortho : ⟪ωp, ω₁Bar⟫ = 0 := inner_equilateralPerp₁_left h₁ h₂ h₃
      have h1_sq : ω₁Bar.ofLp 0 * ω₁Bar.ofLp 0 = 1 := by
        have hsq : ⟪ω₁Bar, ω₁Bar⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
        rw [PiLp.inner_apply, Fin.sum_univ_one] at hsq
        simp only [RCLike.inner_apply, conj_trivial] at hsq
        linarith
      have hp_sq : ωp.ofLp 0 * ωp.ofLp 0 = 1 := by
        have hsq : ⟪ωp, ωp⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp_norm, one_pow]
        rw [PiLp.inner_apply, Fin.sum_univ_one] at hsq
        simp only [RCLike.inner_apply, conj_trivial] at hsq
        linarith
      have hprod : ω₁Bar.ofLp 0 * ωp.ofLp 0 = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_one] at hp_ortho
        simp only [RCLike.inner_apply, conj_trivial] at hp_ortho
        linarith
      nlinarith
    · omega

end IsTriangularCollapse

end Geometry

/-! ### 2. Eventual 3-periodic collision order -/

section PeriodicOrder

variable {d : ℕ}

private lemma pair_succ_ne_of_sep_gt_one_normalVel_pos
    {r T : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}
    (hflow : IsHardSphereFlowOn r z T t p) {m : ℕ} {q : Pair}
    (hsep : 1 < ‖(z (t m)).pos q.snd - (z (t m)).pos q.fst‖)
    (hη : 0 < normalVel (z (t m)) q.fst q.snd) :
    p (m + 1) ≠ q := by
  intro hpq
  let z₁ := z (t m)
  let δ := t (m + 1) - t m
  have hδ : 0 < δ := sub_pos.mpr (((isHardSphereFlowOn_def _ _ _ _ _).mp hflow).2.2.1
    (Nat.lt_succ_self m))
  have hstep := ((isHardSphereFlowOn_def _ _ _ _ _).mp hflow).2.2.2.2.2.2.2.2.2 m
  have hcontact : ‖(preCollisionState z t m).pos q.snd - (preCollisionState z t m).pos q.fst‖ =
      1 := by
    simpa [inContact_def, hpq] using hstep.1
  have hnorm_pos : 0 < ‖z₁.pos q.snd - z₁.pos q.fst‖ := by linarith
  have hinner_pos : 0 < ⟪z₁.vel q.snd - z₁.vel q.fst, z₁.pos q.snd - z₁.pos q.fst⟫ := by
    rw [normalVel_def, contactDir_def, inner_smul_right] at hη
    have hinv_pos : 0 < ‖z₁.pos q.snd - z₁.pos q.fst‖⁻¹ := inv_pos.mpr hnorm_pos
    nlinarith
  have hvec : (preCollisionState z t m).pos q.snd - (preCollisionState z t m).pos q.fst =
      (z₁.pos q.snd - z₁.pos q.fst) + δ • (z₁.vel q.snd - z₁.vel q.fst) := by
    simp only [preCollisionState_def, freeFlow_pos, z₁, δ]; module
  have hsq : ‖(preCollisionState z t m).pos q.snd - (preCollisionState z t m).pos q.fst‖ ^ 2 =
      ‖z₁.pos q.snd - z₁.pos q.fst‖ ^ 2 +
        2 * δ * ⟪z₁.vel q.snd - z₁.vel q.fst, z₁.pos q.snd - z₁.pos q.fst⟫ +
        ‖δ • (z₁.vel q.snd - z₁.vel q.fst)‖ ^ 2 := by
    rw [hvec, norm_add_sq_real, inner_smul_right, real_inner_comm]
    ring
  rw [hcontact, one_pow] at hsq
  have hsep_sq : 1 < ‖z₁.pos q.snd - z₁.pos q.fst‖ ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖δ • (z₁.vel q.snd - z₁.vel q.fst)‖, mul_pos hδ hinner_pos]

private lemma collisionMap_fields_at_p01_p02
    {r T : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}
    (hflow : IsHardSphereFlowOn r z T t p) {k : ℕ}
    (hp0 : p k = .p01) (hp1 : p (k + 1) = .p02) :
    let c := CollisionState.ofState (z (t k))
    (collisionMap r c).ω₁ = contactDir (z (t (k + 1))).pos 0 1 ∧
      (collisionMap r c).ω₂ = contactDir (z (t (k + 1))).pos 0 2 ∧
      (collisionMap r c).eta₁ = normalVel (z (t (k + 1))) 0 1 := by
  intro c
  have heq := (flowStep_eq_collisionMap hflow hp0 hp1).symm
  have hs0 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 0 = 0 := by decide
  have hs1 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 1 = 2 := by decide
  have hs2 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 2 = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, CollisionState.swap_ω₁, CollisionState.ofState_ω₂, contactDir_def,
      ThreeBodyState.perm_pos, ThreeBodyState.perm_pos, hs0, hs2, ← contactDir_def]
  · rw [heq, CollisionState.swap_ω₂, CollisionState.ofState_ω₁, contactDir_def,
      ThreeBodyState.perm_pos, ThreeBodyState.perm_pos, hs0, hs1, ← contactDir_def]
  · rw [heq, CollisionState.swap_eta₁, CollisionState.ofState_eta₂, normalVel_def, contactDir_def,
      ThreeBodyState.perm_pos, ThreeBodyState.perm_pos, ThreeBodyState.perm_vel,
      ThreeBodyState.perm_vel, hs0, hs2, ← contactDir_def, ← normalVel_def]

private lemma exists_perm_mapPerm_p01_p02 {q₀ q₁ : Pair} (hne : q₀ ≠ q₁) :
    ∃ σ : Equiv.Perm (Fin 3), q₀.mapPerm σ = .p01 ∧ q₁.mapPerm σ = .p02 := by
  cases q₀ <;> cases q₁
  · exact absurd rfl hne
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 1, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, rfl, rfl⟩
  · exact absurd rfl hne
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 2, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 2, rfl, rfl⟩
  · exact absurd rfl hne

private lemma pair_eq_of_ne_ne {a b x y : Pair}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all

namespace IsTriangularCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Core transition lemma for triangular collapse: eventually, every consecutive pair of collisions
`p k = .p01` and `p (k + 1) = .p02` produces a strictly positive post-collisional normal velocity
`(collisionMap r (CollisionState.ofState (z (t k)))).eta₁ > 0` for pair `(0, 1)` at `t (k + 1)` and
forces the next collision to be `p (k + 2) = .p12`. -/
theorem eventually_next_p12_of_p01_p02 (h : IsTriangularCollapse r z τStar t p) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ k ≥ N₀, p k = .p01 → p (k + 1) = .p02 →
      0 < (collisionMap r (CollisionState.ofState (z (t k)))).eta₁ ∧ p (k + 2) = .p12 := by
  rcases h.equilateral_limit_geometry with
    ⟨_, ω₁Bar, ω₂Bar, _, _, _, _, _, _, _, _, hinner, _, hω₁, hω₂, _⟩
  have htend_inner :
      Filter.Tendsto
        (fun n ↦ ⟪contactDir (z (t n)).pos 0 1, contactDir (z (t n)).pos 0 2⟫)
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
    simpa only [hinner] using Filter.Tendsto.inner (𝕜 := ℝ) hω₁ hω₂
  have hev : ∀ᶠ n in Filter.atTop,
      0 < ⟪contactDir (z (t n)).pos 0 1, contactDir (z (t n)).pos 0 2⟫ :=
    htend_inner.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  refine ⟨max 1 M, le_max_left 1 M, fun k hk hp0 hp1 ↦ ?_⟩
  let c := CollisionState.ofState (z (t k))
  have hc01 : inContact (z (t k)) .p01 := hp0 ▸ h.collapse.flow.inContact_at k
  have ho01 : otherPairsInterior (z (t k)) .p01 := hp0 ▸ h.collapse.flow.otherPairsInterior_at k
  have hadm : c.IsAdmissible := CollisionState.isAdmissible_ofState_of_otherPairsInterior hc01 ho01
  have hη₁ : 0 < c.eta₁ := by
    rw [CollisionState.ofState_eta₁]
    simpa [hp0, Pair.fst_p01, Pair.snd_p01] using
      h.collapse.flow.normalVel_at_pos h.collapse.r_pos k
  have hdt := flowStep_dt_eq_collisionTime h.collapse.flow hp0 hp1
  have hnext : c.IsNextCollision02 := ⟨hadm, hη₁, hdt.2.1, hdt.2.2⟩
  rcases collisionMap_fields_at_p01_p02 h.collapse.flow hp0 hp1 with ⟨hcω₁, hcω₂, hcη₁⟩
  have hcos_pos : 0 < ⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫ := by
    rw [hcω₁, hcω₂]
    exact hM (k + 1) (le_trans (le_max_right 1 M) (le_trans hk (Nat.le_succ k)))
  have hden_pos : 0 < 1 + nextSep c := by linarith [nextSep_pos hnext]
  have hterm1_pos : 0 < (c.eta₁ + collisionTime c * ‖c.vel₁‖ ^ 2) / (1 + nextSep c) := by
    have hnum_pos : 0 < c.eta₁ + collisionTime c * ‖c.vel₁‖ ^ 2 :=
      add_pos_of_pos_of_nonneg hη₁
        (mul_nonneg (collisionTime_pos hnext).le (sq_nonneg ‖c.vel₁‖))
    exact div_pos hnum_pos hden_pos
  have hterm2_nonneg : 0 ≤ -(1 + r) / 2 * ⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫ *
      ((1 + c.sep) * c.eta₂ + collisionTime c * ‖c.vel₂‖ ^ 2) := by
    have hvel₂_eq : (1 + c.sep) * c.eta₂ + collisionTime c * ‖c.vel₂‖ ^ 2 =
        (1 + c.sep) * c.eta₂ * Real.sqrt (1 - c.zkParam) := by
      rw [← inner_vel₂_collisionMap_ω₂ r c, inner_vel₂_collisionMap_ω₂_eq r hnext]
    rw [hvel₂_eq]
    have hr1 : 0 < (1 + r) / 2 := by linarith [h.collapse.r_pos]
    have hsep1 : 0 < 1 + c.sep := by linarith [hnext.sep_pos]
    have hneg_η₂ : 0 < -c.eta₂ := neg_pos.mpr hnext.eta₂_neg
    have hsqrt : 0 ≤ Real.sqrt (1 - c.zkParam) := Real.sqrt_nonneg _
    have hrew : -(1 + r) / 2 * ⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫ *
          ((1 + c.sep) * c.eta₂ * Real.sqrt (1 - c.zkParam)) =
        ((1 + r) / 2) * ⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫ *
          (1 + c.sep) * (-c.eta₂) * Real.sqrt (1 - c.zkParam) := by ring
    rw [hrew]
    positivity
  have hη₁'_pos : 0 < (collisionMap r c).eta₁ := by
    rw [collisionMap_eta₁ r c]
    linarith
  have hnormVel_pos : 0 < normalVel (z (t (k + 1))) 0 1 := hcη₁ ▸ hη₁'_pos
  have ho02 : otherPairsInterior (z (t (k + 1))) .p02 :=
    hp1 ▸ h.collapse.flow.otherPairsInterior_at (k + 1)
  have hsep01 : 1 < ‖(z (t (k + 1))).pos 1 - (z (t (k + 1))).pos 0‖ :=
    (otherPairsInterior_def (z (t (k + 1))) .p02).mp ho02 .p01 (by decide)
  have hne01 : p (k + 2) ≠ .p01 :=
    pair_succ_ne_of_sep_gt_one_normalVel_pos h.collapse.flow (q := .p01) hsep01 hnormVel_pos
  have hne02 : p (k + 2) ≠ .p02 := by
    rw [← hp1]
    exact h.collapse.flow.pair_succ_ne h.collapse.r_pos (k + 1)
  have hp2 : p (k + 2) = .p12 := by
    cases hpk2 : p (k + 2) with
    | p01 => exact absurd hpk2 hne01
    | p02 => exact absurd hpk2 hne02
    | p12 => rfl
  exact ⟨hη₁'_pos, hp2⟩

/-- Uniform eventual 3-periodicity across all particle relabelings: there exists `N ≥ 1` such that
for all `k ≥ N`, three consecutive collisions `p k`, `p (k + 1)`, `p (k + 2)` are pairwise distinct
and `p (k + 3) = p k`. -/
theorem eventually_three_step_periodic (h : IsTriangularCollapse r z τStar t p) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ k ≥ N, p (k + 1) ≠ p k ∧ p (k + 2) ≠ p k ∧ p (k + 3) = p k := by
  classical
  have hσ : ∀ σ : Equiv.Perm (Fin 3), ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ k ≥ N₀,
      (p k).mapPerm σ = .p01 → (p (k + 1)).mapPerm σ = .p02 → (p (k + 2)).mapPerm σ = .p12 :=
    fun σ ↦ let ⟨N₀, h1, hstep⟩ := (h.perm σ).eventually_next_p12_of_p01_p02
      ⟨N₀, h1, fun k hk hp0 hp1 ↦ (hstep k hk hp0 hp1).2⟩
  let Nof : Equiv.Perm (Fin 3) → ℕ := fun σ ↦ Classical.choose (hσ σ)
  have hNof : ∀ σ : Equiv.Perm (Fin 3), 1 ≤ Nof σ ∧ ∀ k ≥ Nof σ,
      (p k).mapPerm σ = .p01 → (p (k + 1)).mapPerm σ = .p02 → (p (k + 2)).mapPerm σ = .p12 :=
    fun σ ↦ Classical.choose_spec (hσ σ)
  let N := Finset.univ.sup Nof
  have hN1 : 1 ≤ N :=
    le_trans (hNof 1).1 (Finset.le_sup (f := Nof) (Finset.mem_univ (1 : Equiv.Perm (Fin 3))))
  have hdistinct : ∀ k ≥ N, p (k + 1) ≠ p k ∧ p (k + 2) ≠ p k := fun k hk ↦ by
    have hne01 : p (k + 1) ≠ p k := h.collapse.flow.pair_succ_ne h.collapse.r_pos k
    rcases exists_perm_mapPerm_p01_p02 hne01.symm with ⟨σ, hp0, hp1⟩
    have hkσ : Nof σ ≤ k := le_trans (Finset.le_sup (f := Nof) (Finset.mem_univ σ)) hk
    have hp2 : (p (k + 2)).mapPerm σ = .p12 := (hNof σ).2 k hkσ hp0 hp1
    refine ⟨hne01, fun heq ↦ ?_⟩
    have hcontra : (.p12 : Pair) = .p01 := by rw [← hp2, heq, hp0]
    exact Pair.noConfusion hcontra
  refine ⟨N, hN1, fun k hk ↦ ?_⟩
  rcases hdistinct k hk with ⟨h10, h20⟩
  rcases hdistinct (k + 1) (Nat.le_succ_of_le hk) with ⟨h21, h31⟩
  have h32 : p (k + 3) ≠ p (k + 2) := h.collapse.flow.pair_succ_ne h.collapse.r_pos (k + 2)
  exact ⟨h10, h20, pair_eq_of_ne_ne h21.symm h31 h32 h10.symm h20.symm⟩

/-- Eventual 3-periodic order of collisions for a triangular collapse: up to a permutation `σ` of
the three particles, the sequence `p` eventually repeats `.p01`, `.p02`, `.p12` with period `3`. -/
theorem eventually_periodic_order (h : IsTriangularCollapse r z τStar t p) :
    ∃ σ : Equiv.Perm (Fin 3), ∃ n₀ : ℕ,
      ∀ k : ℕ, (p (n₀ + 3 * k)).mapPerm σ = .p01 ∧
        (p (n₀ + 3 * k + 1)).mapPerm σ = .p02 ∧
        (p (n₀ + 3 * k + 2)).mapPerm σ = .p12 := by
  rcases h.eventually_three_step_periodic with ⟨n₀, _, hper⟩
  rcases hper n₀ le_rfl with ⟨h10, h20, _⟩
  rcases exists_perm_mapPerm_p01_p02 h10.symm with ⟨σ, hp0, hp1⟩
  have h21 : p (n₀ + 2) ≠ p (n₀ + 1) := h.collapse.flow.pair_succ_ne h.collapse.r_pos (n₀ + 1)
  have hp2 : (p (n₀ + 2)).mapPerm σ = .p12 := by
    have hne01 : (p (n₀ + 2)).mapPerm σ ≠ .p01 := by
      rw [← hp0]; exact (Pair.mapPerm_injective σ).ne h20
    have hne02 : (p (n₀ + 2)).mapPerm σ ≠ .p02 := by
      rw [← hp1]; exact (Pair.mapPerm_injective σ).ne h21
    cases hm : (p (n₀ + 2)).mapPerm σ with
    | p01 => exact absurd hm hne01
    | p02 => exact absurd hm hne02
    | p12 => rfl
  have hshift : ∀ m ≥ n₀, ∀ k : ℕ, p (m + 3 * k) = p m := by
    intro m hm k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + 3 * (k + 1) = (m + 3 * k) + 3 by ring,
        (hper (m + 3 * k) (by omega)).2.2, ih]
  refine ⟨σ, n₀, fun k ↦ ?_⟩
  have h0 : p (n₀ + 3 * k) = p n₀ := hshift n₀ le_rfl k
  have h1 : p (n₀ + 3 * k + 1) = p (n₀ + 1) := by
    rw [show n₀ + 3 * k + 1 = (n₀ + 1) + 3 * k by ring]
    exact hshift (n₀ + 1) (Nat.le_succ n₀) k
  have h2 : p (n₀ + 3 * k + 2) = p (n₀ + 2) := by
    rw [show n₀ + 3 * k + 2 = (n₀ + 2) + 3 * k by ring]
    exact hshift (n₀ + 2) (by omega) k
  rw [h0, h1, h2]
  exact ⟨hp0, hp1, hp2⟩

end IsTriangularCollapse

namespace IsInelasticCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Complete singularity-order classification for three-particle inelastic collapse: up to particle
relabeling, the collision sequence `p` is eventually either 2-periodic (`.p01`, `.p02`, nearly-
linear collapse) or 3-periodic (`.p01`, `.p02`, `.p12`, triangular collapse). -/
theorem eventually_periodic_two_or_three (h : IsInelasticCollapse r z τStar t p) :
    (∃ σ : Equiv.Perm (Fin 3), ∃ N : ℕ,
      ∀ k : ℕ, (p (N + 2 * k)).mapPerm σ = .p01 ∧
        (p (N + 2 * k + 1)).mapPerm σ = .p02) ∨
    (∃ σ : Equiv.Perm (Fin 3), ∃ n₀ : ℕ,
      ∀ k : ℕ, (p (n₀ + 3 * k)).mapPerm σ = .p01 ∧
        (p (n₀ + 3 * k + 1)).mapPerm σ = .p02 ∧
        (p (n₀ + 3 * k + 2)).mapPerm σ = .p12) := by
  rcases h.collapse_order_classification with hall | h2
  · exact Or.inr (IsTriangularCollapse.eventually_periodic_order ⟨h, hall⟩)
  · exact Or.inl h2

end IsInelasticCollapse

end PeriodicOrder

/-! ### 3. Unconditional finite maximal gaps and normal velocity vanishing -/

section FiniteMaxGapsAndNormalVel

variable {d : ℕ}

private lemma hasFiniteMaxGaps_of_periodic3 {p' : ℕ → Pair} {n₀ : ℕ}
    (hper : ∀ k : ℕ, p' (n₀ + 3 * k) = .p01 ∧
      p' (n₀ + 3 * k + 1) = .p02 ∧ p' (n₀ + 3 * k + 2) = .p12) :
    HasFiniteMaxGaps p' := by
  intro q hq
  have hstep3 : ∀ m ≥ n₀, p' (m + 3) = p' m := fun m hm ↦ by
    let k := (m - n₀) / 3
    have hrem : (m - n₀) % 3 = 0 ∨ (m - n₀) % 3 = 1 ∨ (m - n₀) % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · have hm_eq : m = n₀ + 3 * k := by omega
      have hm3_eq : m + 3 = n₀ + 3 * (k + 1) := by omega
      rw [hm3_eq, hm_eq, (hper (k + 1)).1, (hper k).1]
    · have hm_eq : m = n₀ + 3 * k + 1 := by omega
      have hm3_eq : m + 3 = n₀ + 3 * (k + 1) + 1 := by omega
      rw [hm3_eq, hm_eq, (hper (k + 1)).2.1, (hper k).2.1]
    · have hm_eq : m = n₀ + 3 * k + 2 := by omega
      have hm3_eq : m + 3 = n₀ + 3 * (k + 1) + 2 := by omega
      rw [hm3_eq, hm_eq, (hper (k + 1)).2.2, (hper k).2.2]
  refine ⟨hq, n₀ + 3, fun n ↦ ?_⟩
  have hex : ∃ m, countingFun p' q n < m ∧ m ≤ countingFun p' q n + (n₀ + 3) ∧ p' m = q := by
    by_cases hn : n₀ ≤ countingFun p' q n
    · refine ⟨countingFun p' q n + 3, by omega, by omega, ?_⟩
      rw [hstep3 _ hn]
      exact pair_countingFun_eq hq n
    · cases q with
      | p01 => exact ⟨n₀, by omega, by omega, by simpa using (hper 0).1⟩
      | p02 => exact ⟨n₀ + 1, by omega, by omega, by simpa using (hper 0).2.1⟩
      | p12 => exact ⟨n₀ + 2, by omega, by omega, by simpa using (hper 0).2.2⟩
  rcases hex with ⟨m, hlt, hle, hpm⟩
  rcases exists_countingFun_eq hpm with ⟨k, rfl⟩
  have hsucc : countingFun p' q (n + 1) ≤ countingFun p' q k :=
    (countingFun_le_countingFun hq).mpr
      (Nat.succ_le_of_lt ((countingFun_lt_countingFun hq).mp hlt))
  omega

namespace IsTriangularCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Every triangular collapse has finite maximal collision gaps for all pairs. -/
theorem hasFiniteMaxGaps (h : IsTriangularCollapse r z τStar t p) : HasFiniteMaxGaps p := by
  rcases h.eventually_periodic_order with ⟨σ, n₀, hper⟩
  exact (hasFiniteMaxGaps_mapPerm p σ).mp (hasFiniteMaxGaps_of_periodic3 hper)

/-- Every particle pair `q : Pair` has a finite maximal collision gap in a triangular collapse. -/
theorem hasFiniteMaxGap (h : IsTriangularCollapse r z τStar t p) (q : Pair) :
    HasFiniteMaxGap p q :=
  h.hasFiniteMaxGaps q (h.infCollides_all q)

/-- Square-summability of pre-collisional normal relative velocities for every pair `q : Pair`
during a triangular collapse. -/
theorem summable_preCollision_normalVel_sq (h : IsTriangularCollapse r z τStar t p) (q : Pair) :
    Summable (fun n ↦ normalVel (preCollisionState z t n) q.fst q.snd ^ 2) :=
  h.collapse.summable_preCollision_normalVel_sq_of_gap (h.hasFiniteMaxGap q)

/-- Vanishing of pre-collisional normal relative velocities for every pair `q : Pair` during a
triangular collapse. -/
theorem tendsto_preCollision_normalVel_zero (h : IsTriangularCollapse r z τStar t p) (q : Pair) :
    Filter.Tendsto (fun n ↦ normalVel (preCollisionState z t n) q.fst q.snd)
      Filter.atTop (nhds 0) :=
  h.collapse.tendsto_preCollision_normalVel_zero_of_gap (h.hasFiniteMaxGap q)

/-- Square-summability of post-collisional normal relative velocities for every pair `q : Pair`
during a triangular collapse. -/
theorem summable_postCollision_normalVel_sq (h : IsTriangularCollapse r z τStar t p) (q : Pair) :
    Summable (fun n ↦ normalVel (z (t n)) q.fst q.snd ^ 2) :=
  h.collapse.summable_postCollision_normalVel_sq_of_gap (h.hasFiniteMaxGap q)

/-- Vanishing of post-collisional normal relative velocities for every pair `q : Pair` during a
triangular collapse. -/
theorem tendsto_postCollision_normalVel_zero (h : IsTriangularCollapse r z τStar t p) (q : Pair) :
    Filter.Tendsto (fun n ↦ normalVel (z (t n)) q.fst q.snd) Filter.atTop (nhds 0) :=
  h.collapse.tendsto_postCollision_normalVel_zero_of_gap (h.hasFiniteMaxGap q)

end IsTriangularCollapse

namespace IsInelasticCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Every three-particle inelastic collapse unconditionally has finite maximal collision gaps. -/
theorem hasFiniteMaxGaps (h : IsInelasticCollapse r z τStar t p) : HasFiniteMaxGaps p := by
  by_cases hall : ∀ q : Pair, infCollides p q
  · exact IsTriangularCollapse.hasFiniteMaxGaps ⟨h, hall⟩
  · exact h.hasFiniteMaxGaps_of_not_all_infCollides hall

/-- Unconditional square-summability of post-collisional normal relative velocities for any pair
colliding infinitely often during an inelastic collapse. -/
theorem summable_postCollision_normalVel_sq_of_infCollides
    (h : IsInelasticCollapse r z τStar t p) {q : Pair} (hq : infCollides p q) :
    Summable (fun n ↦ normalVel (z (t n)) q.fst q.snd ^ 2) :=
  h.summable_postCollision_normalVel_sq_of_gap (h.hasFiniteMaxGaps q hq)

/-- Unconditional vanishing of post-collisional normal relative velocities for any pair colliding
infinitely often during an inelastic collapse. -/
theorem tendsto_postCollision_normalVel_zero_of_infCollides
    (h : IsInelasticCollapse r z τStar t p) {q : Pair} (hq : infCollides p q) :
    Filter.Tendsto (fun n ↦ normalVel (z (t n)) q.fst q.snd) Filter.atTop (nhds 0) :=
  h.tendsto_postCollision_normalVel_zero_of_gap (h.hasFiniteMaxGaps q hq)

/-- Unconditional square-summability of pre-collisional normal relative velocities for any pair
colliding infinitely often during an inelastic collapse. -/
theorem summable_preCollision_normalVel_sq_of_infCollides
    (h : IsInelasticCollapse r z τStar t p) {q : Pair} (hq : infCollides p q) :
    Summable (fun n ↦ normalVel (preCollisionState z t n) q.fst q.snd ^ 2) :=
  h.summable_preCollision_normalVel_sq_of_gap (h.hasFiniteMaxGaps q hq)

/-- Unconditional vanishing of pre-collisional normal relative velocities for any pair colliding
infinitely often during an inelastic collapse. -/
theorem tendsto_preCollision_normalVel_zero_of_infCollides
    (h : IsInelasticCollapse r z τStar t p) {q : Pair} (hq : infCollides p q) :
    Filter.Tendsto (fun n ↦ normalVel (preCollisionState z t n) q.fst q.snd)
      Filter.atTop (nhds 0) :=
  h.tendsto_preCollision_normalVel_zero_of_gap (h.hasFiniteMaxGaps q hq)

end IsInelasticCollapse

end FiniteMaxGapsAndNormalVel

/-! ### 4. Trajectory-to-matrix bridge and convergence to the limiting velocity operator -/

section MatrixEvolution

variable {d : ℕ}

/-- Pair of relative velocities `(v_1 - v_0, v_2 - v_0)` of particles `1` and `2` with respect to
particle `0`. -/
def relVelPair (z : ThreeBodyState d) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (z.vel 1 - z.vel 0, z.vel 2 - z.vel 0)

theorem relVelPair_def :
    @relVelPair d = fun z ↦ (z.vel 1 - z.vel 0, z.vel 2 - z.vel 0) := by rfl

@[simp, grind =]
theorem relVelPair_apply (z : ThreeBodyState d) :
    relVelPair z = (z.vel 1 - z.vel 0, z.vel 2 - z.vel 0) := by rfl

/-- Single-step velocity evolution for a `(0, 1)` collision at index `m + 1` along
`IsHardSphereFlowOn`. -/
theorem relVelPair_step_p01 {r T : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}
    (hflow : IsHardSphereFlowOn r z T t p) {m : ℕ} (hp : p (m + 1) = .p01) :
    relVelPair (z (t (m + 1))) =
      collisionMatrixA r (contactDir (z (t (m + 1))).pos 0 1) (relVelPair (z (t m))) := by
  have hstep := ((isHardSphereFlowOn_def _ _ _ _ _).mp hflow).2.2.2.2.2.2.2.2.2 m
  have hz : z (t (m + 1)) = binaryCollision r 0 1 (preCollisionState z t m) := by
    simpa [hp, Pair.fst_p01, Pair.snd_p01] using hstep.2.2.2
  have hpos : (z (t (m + 1))).pos = (preCollisionState z t m).pos := by
    rw [hz, binaryCollision_pos]
  rw [hpos, relVelPair_apply, relVelPair_apply, collisionMatrixA_apply, hz,
    binaryCollision_vel_snd r (by decide), binaryCollision_vel_fst r 0 1,
    binaryCollision_vel_of_ne r (by decide) (by decide), normalVel_def, preCollisionState_def,
    freeFlow_vel, real_inner_comm (contactDir _ 0 1)]
  apply Prod.ext <;> module

/-- Single-step velocity evolution for a `(0, 2)` collision at index `m + 1` along
`IsHardSphereFlowOn`. -/
theorem relVelPair_step_p02 {r T : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}
    (hflow : IsHardSphereFlowOn r z T t p) {m : ℕ} (hp : p (m + 1) = .p02) :
    relVelPair (z (t (m + 1))) =
      collisionMatrixB r (contactDir (z (t (m + 1))).pos 0 2) (relVelPair (z (t m))) := by
  have hstep := ((isHardSphereFlowOn_def _ _ _ _ _).mp hflow).2.2.2.2.2.2.2.2.2 m
  have hz : z (t (m + 1)) = binaryCollision r 0 2 (preCollisionState z t m) := by
    simpa [hp, Pair.fst_p02, Pair.snd_p02] using hstep.2.2.2
  have hpos : (z (t (m + 1))).pos = (preCollisionState z t m).pos := by
    rw [hz, binaryCollision_pos]
  rw [hpos, relVelPair_apply, relVelPair_apply, collisionMatrixB_apply, hz,
    binaryCollision_vel_of_ne r (by decide) (by decide), binaryCollision_vel_fst r 0 2,
    binaryCollision_vel_snd r (by decide), normalVel_def, preCollisionState_def, freeFlow_vel,
    real_inner_comm (contactDir _ 0 2)]
  apply Prod.ext <;> module

/-- Single-step velocity evolution for a `(1, 2)` collision at index `m + 1` along
`IsHardSphereFlowOn`. -/
theorem relVelPair_step_p12 {r T : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}
    (hflow : IsHardSphereFlowOn r z T t p) {m : ℕ} (hp : p (m + 1) = .p12) :
    relVelPair (z (t (m + 1))) =
      collisionMatrixC r (contactDir (z (t (m + 1))).pos 1 2) (relVelPair (z (t m))) := by
  have hstep := ((isHardSphereFlowOn_def _ _ _ _ _).mp hflow).2.2.2.2.2.2.2.2.2 m
  have hz : z (t (m + 1)) = binaryCollision r 1 2 (preCollisionState z t m) := by
    simpa [hp, Pair.fst_p12, Pair.snd_p12] using hstep.2.2.2
  have hpos : (z (t (m + 1))).pos = (preCollisionState z t m).pos := by
    rw [hz, binaryCollision_pos]
  have hdiff : ((z (t m)).vel 1 - (z (t m)).vel 0) - ((z (t m)).vel 2 - (z (t m)).vel 0) =
      -((z (t m)).vel 2 - (z (t m)).vel 1) := by abel
  rw [hpos, relVelPair_apply, relVelPair_apply, collisionMatrixC_apply, hz,
    binaryCollision_vel_fst r 1 2, binaryCollision_vel_snd r (by decide),
    binaryCollision_vel_of_ne r (by decide) (by decide), normalVel_def, preCollisionState_def,
    freeFlow_vel]
  dsimp only
  rw [hdiff, inner_neg_right, real_inner_comm (contactDir _ 1 2)]
  apply Prod.ext <;> module

/-- Three-collision cycle velocity operator
`\mathfrak{A}_m = A_{\mathfrak{c}}(\omega_3(t_{m+3})) A_{\mathfrak{b}}(\omega_2(t_{m+2}))
A_{\mathfrak{a}}(\omega_1(t_{m+1}))` across collisions `m + 1`, `m + 2`, `m + 3`. -/
noncomputable def cycleVelocityOp (r : ℝ) (z : ℝ → ThreeBodyState d) (t : ℕ → ℝ) (m : ℕ) :
    Module.End ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (collisionMatrixC r (contactDir (z (t (m + 3))).pos 1 2)).comp
    ((collisionMatrixB r (contactDir (z (t (m + 2))).pos 0 2)).comp
      (collisionMatrixA r (contactDir (z (t (m + 1))).pos 0 1)))

theorem cycleVelocityOp_def (r : ℝ) (z : ℝ → ThreeBodyState d) (t : ℕ → ℝ) (m : ℕ) :
    cycleVelocityOp r z t m =
      (collisionMatrixC r (contactDir (z (t (m + 3))).pos 1 2)).comp
        ((collisionMatrixB r (contactDir (z (t (m + 2))).pos 0 2)).comp
          (collisionMatrixA r (contactDir (z (t (m + 1))).pos 0 1))) := by rfl

theorem cycleVelocityOp_apply (r : ℝ) (z : ℝ → ThreeBodyState d) (t : ℕ → ℝ) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    cycleVelocityOp r z t m w =
      collisionMatrixC r (contactDir (z (t (m + 3))).pos 1 2)
        (collisionMatrixB r (contactDir (z (t (m + 2))).pos 0 2)
          (collisionMatrixA r (contactDir (z (t (m + 1))).pos 0 1) w)) := by rfl

/-- Ordered `m`-cycle product `\prod_{k=0}^{m-1} \mathfrak{A}_{n_0 + 3k}` of consecutive
three-collision velocity operators starting at index `n₀`. -/
noncomputable def iteratedCycleVelocityOp (r : ℝ) (z : ℝ → ThreeBodyState d) (t : ℕ → ℝ)
    (n₀ : ℕ) : ℕ → Module.End ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  | 0 => LinearMap.id
  | m + 1 => (cycleVelocityOp r z t (n₀ + 3 * m)).comp (iteratedCycleVelocityOp r z t n₀ m)

@[simp, grind =]
theorem iteratedCycleVelocityOp_zero (r : ℝ) (z : ℝ → ThreeBodyState d) (t : ℕ → ℝ) (n₀ : ℕ) :
    iteratedCycleVelocityOp r z t n₀ 0 = LinearMap.id := by rfl

@[simp, grind =]
theorem iteratedCycleVelocityOp_succ (r : ℝ) (z : ℝ → ThreeBodyState d) (t : ℕ → ℝ)
    (n₀ m : ℕ) :
    iteratedCycleVelocityOp r z t n₀ (m + 1) =
      (cycleVelocityOp r z t (n₀ + 3 * m)).comp (iteratedCycleVelocityOp r z t n₀ m) := by rfl

/-- Exact 3-step relative-velocity evolution across a `(.p01, .p02, .p12)` collision cycle. -/
theorem relVelPair_cycle_step {r T : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}
    (hflow : IsHardSphereFlowOn r z T t p) {m : ℕ}
    (hp1 : p (m + 1) = .p01) (hp2 : p (m + 2) = .p02) (hp3 : p (m + 3) = .p12) :
    relVelPair (z (t (m + 3))) = cycleVelocityOp r z t m (relVelPair (z (t m))) := by
  have hs1 := relVelPair_step_p01 hflow hp1
  have hs2 := relVelPair_step_p02 hflow (m := m + 1) hp2
  have hs3 := relVelPair_step_p12 hflow (m := m + 2) hp3
  rw [cycleVelocityOp_apply, ← hs1, ← hs2, ← hs3]

/-- Exact `3 * m`-step relative-velocity evolution across `m` consecutive `(.p01, .p02, .p12)`
collision cycles starting after collision `n₀`. -/
theorem relVelPair_iteratedCycle {r T : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ}
    {p : ℕ → Pair} (hflow : IsHardSphereFlowOn r z T t p) {n₀ : ℕ}
    (hcyc : ∀ k : ℕ, p (n₀ + 3 * k + 1) = .p01 ∧
      p (n₀ + 3 * k + 2) = .p02 ∧ p (n₀ + 3 * k + 3) = .p12) (m : ℕ) :
    relVelPair (z (t (n₀ + 3 * m))) =
      iteratedCycleVelocityOp r z t n₀ m (relVelPair (z (t n₀))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases hcyc m with ⟨hp1, hp2, hp3⟩
    rw [show n₀ + 3 * (m + 1) = (n₀ + 3 * m) + 3 by ring,
      relVelPair_cycle_step hflow hp1 hp2 hp3, ih, iteratedCycleVelocityOp_succ,
      LinearMap.comp_apply]

private lemma tendsto_collisionMatrixA (r : ℝ)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin d)}
    {v : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {vBar : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hu : Filter.Tendsto u Filter.atTop (nhds uBar))
    (hv : Filter.Tendsto v Filter.atTop (nhds vBar)) :
    Filter.Tendsto (fun n ↦ collisionMatrixA r (u n) (v n)) Filter.atTop
      (nhds (collisionMatrixA r uBar vBar)) := by
  simp only [collisionMatrixA_apply]
  have h1 : Filter.Tendsto (fun n ↦ (v n).1) Filter.atTop (nhds vBar.1) :=
    continuous_fst.continuousAt.tendsto.comp hv
  have h2 : Filter.Tendsto (fun n ↦ (v n).2) Filter.atTop (nhds vBar.2) :=
    continuous_snd.continuousAt.tendsto.comp hv
  have hin : Filter.Tendsto (fun n ↦ ⟪u n, (v n).1⟫) Filter.atTop (nhds ⟪uBar, vBar.1⟫) :=
    Filter.Tendsto.inner (𝕜 := ℝ) hu h1
  exact (h1.sub ((hin.const_mul (1 + r)).smul hu)).prodMk_nhds
    (h2.sub ((hin.const_mul ((1 + r) / 2)).smul hu))

private lemma tendsto_collisionMatrixB (r : ℝ)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin d)}
    {v : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {vBar : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hu : Filter.Tendsto u Filter.atTop (nhds uBar))
    (hv : Filter.Tendsto v Filter.atTop (nhds vBar)) :
    Filter.Tendsto (fun n ↦ collisionMatrixB r (u n) (v n)) Filter.atTop
      (nhds (collisionMatrixB r uBar vBar)) := by
  simp only [collisionMatrixB_apply]
  have h1 : Filter.Tendsto (fun n ↦ (v n).1) Filter.atTop (nhds vBar.1) :=
    continuous_fst.continuousAt.tendsto.comp hv
  have h2 : Filter.Tendsto (fun n ↦ (v n).2) Filter.atTop (nhds vBar.2) :=
    continuous_snd.continuousAt.tendsto.comp hv
  have hin : Filter.Tendsto (fun n ↦ ⟪u n, (v n).2⟫) Filter.atTop (nhds ⟪uBar, vBar.2⟫) :=
    Filter.Tendsto.inner (𝕜 := ℝ) hu h2
  exact (h1.sub ((hin.const_mul ((1 + r) / 2)).smul hu)).prodMk_nhds
    (h2.sub ((hin.const_mul (1 + r)).smul hu))

private lemma tendsto_collisionMatrixC (r : ℝ)
    {u : ℕ → EuclideanSpace ℝ (Fin d)} {uBar : EuclideanSpace ℝ (Fin d)}
    {v : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {vBar : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hu : Filter.Tendsto u Filter.atTop (nhds uBar))
    (hv : Filter.Tendsto v Filter.atTop (nhds vBar)) :
    Filter.Tendsto (fun n ↦ collisionMatrixC r (u n) (v n)) Filter.atTop
      (nhds (collisionMatrixC r uBar vBar)) := by
  simp only [collisionMatrixC_apply]
  have h1 : Filter.Tendsto (fun n ↦ (v n).1) Filter.atTop (nhds vBar.1) :=
    continuous_fst.continuousAt.tendsto.comp hv
  have h2 : Filter.Tendsto (fun n ↦ (v n).2) Filter.atTop (nhds vBar.2) :=
    continuous_snd.continuousAt.tendsto.comp hv
  have hin : Filter.Tendsto (fun n ↦ ⟪u n, (v n).1 - (v n).2⟫) Filter.atTop
      (nhds ⟪uBar, vBar.1 - vBar.2⟫) := Filter.Tendsto.inner (𝕜 := ℝ) hu (h1.sub h2)
  exact (h1.sub ((hin.const_mul ((1 + r) / 2)).smul hu)).prodMk_nhds
    (h2.add ((hin.const_mul ((1 + r) / 2)).smul hu))

/-- Pointwise convergence of `cycleVelocityOp r z t m` to `limitingVelocityOp r ω₁Bar ω₂Bar ω₃Bar`
whenever the three contact directions converge to `ω₁Bar`, `ω₂Bar`, `ω₃Bar`. -/
theorem tendsto_cycleVelocityOp_of_tendsto (r : ℝ) {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ}
    {ω₁Bar ω₂Bar ω₃Bar : EuclideanSpace ℝ (Fin d)}
    (hω₁ : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar))
    (hω₂ : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar))
    (hω₃ : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 1 2) Filter.atTop (nhds ω₃Bar))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun m ↦ cycleVelocityOp r z t m w) Filter.atTop
      (nhds (limitingVelocityOp r ω₁Bar ω₂Bar ω₃Bar w)) := by
  simp only [cycleVelocityOp_apply, limitingVelocityOp_apply]
  have h1 := hω₁.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 := hω₂.comp (Filter.tendsto_add_atTop_nat 2)
  have h3 := hω₃.comp (Filter.tendsto_add_atTop_nat 3)
  exact tendsto_collisionMatrixC r h3
    (tendsto_collisionMatrixB r h2 (tendsto_collisionMatrixA r h1 tendsto_const_nhds))

/-- Pointwise convergence of the `3`-periodic subsequence `cycleVelocityOp r z t (n₀ + 3 * k)` to
`limitingVelocityOp r ω₁Bar ω₂Bar ω₃Bar` whenever the three contact directions converge. -/
theorem tendsto_subseq_cycleVelocityOp_of_tendsto (r : ℝ) {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ}
    {ω₁Bar ω₂Bar ω₃Bar : EuclideanSpace ℝ (Fin d)}
    (hω₁ : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar))
    (hω₂ : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar))
    (hω₃ : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 1 2) Filter.atTop (nhds ω₃Bar))
    (n₀ : ℕ) (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun k ↦ cycleVelocityOp r z t (n₀ + 3 * k) w) Filter.atTop
      (nhds (limitingVelocityOp r ω₁Bar ω₂Bar ω₃Bar w)) := by
  have hmono : StrictMono (fun k : ℕ ↦ n₀ + 3 * k) := fun _ _ hab ↦ by dsimp only; omega
  exact (tendsto_cycleVelocityOp_of_tendsto r hω₁ hω₂ hω₃ w).comp hmono.tendsto_atTop

namespace IsTriangularCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Existence of equilateral limiting contact directions `ω₁Bar`, `ω₂Bar`, `ω₃Bar` (`ω₃Bar =
ω₂Bar - ω₁Bar`) toward which `cycleVelocityOp r z t (n₀ + 3 * k)` converges pointwise for every
`n₀ : ℕ`. -/
theorem exists_tendsto_cycleVelocityOp (h : IsTriangularCollapse r z τStar t p) :
    ∃ ω₁Bar ω₂Bar ω₃Bar : EuclideanSpace ℝ (Fin d),
      ‖ω₁Bar‖ = 1 ∧ ‖ω₂Bar‖ = 1 ∧ ‖ω₂Bar - ω₁Bar‖ = 1 ∧ ω₃Bar = ω₂Bar - ω₁Bar ∧
      ∀ (n₀ : ℕ) (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        Filter.Tendsto (fun k ↦ cycleVelocityOp r z t (n₀ + 3 * k) w) Filter.atTop
          (nhds (limitingVelocityOp r ω₁Bar ω₂Bar ω₃Bar w)) := by
  rcases h.equilateral_limit_geometry with
    ⟨_, ω₁Bar, ω₂Bar, ω₃Bar, _, _, _, hω₃, h1, h2, h3, _, _, hω₁, hω₂, hω₃_dir⟩
  exact ⟨ω₁Bar, ω₂Bar, ω₃Bar, h1, h2, h3, hω₃,
    tendsto_subseq_cycleVelocityOp_of_tendsto r hω₁ hω₂ hω₃_dir⟩

/-- Complete relabeled cycle-evolution and limiting-matrix package for any triangular collapse:
there exist a particle permutation `σ`, a threshold index `n₀`, and equilateral unit vectors
`ω₁Bar`, `ω₂Bar`, `ω₃Bar` (`ω₃Bar = ω₂Bar - ω₁Bar`) such that the relabeled trajectory repeats
`(.p01, .p02, .p12)` after `n₀`, its contact differences converge to `ω₁Bar`, `ω₂Bar`, `ω₃Bar`,
its relative velocities evolve by `iteratedCycleVelocityOp`, and its 3-step cycle operators
converge pointwise to `limitingVelocityOp r ω₁Bar ω₂Bar ω₃Bar`. -/
theorem exists_relabeled_cycle_evolution (h : IsTriangularCollapse r z τStar t p) :
    ∃ (σ : Equiv.Perm (Fin 3)) (n₀ : ℕ) (ω₁Bar ω₂Bar ω₃Bar : EuclideanSpace ℝ (Fin d)),
      ‖ω₁Bar‖ = 1 ∧ ‖ω₂Bar‖ = 1 ∧ ‖ω₂Bar - ω₁Bar‖ = 1 ∧ ω₃Bar = ω₂Bar - ω₁Bar ∧
      (∀ k : ℕ, (p (n₀ + 3 * k + 1)).mapPerm σ = .p01 ∧
        (p (n₀ + 3 * k + 2)).mapPerm σ = .p02 ∧
        (p (n₀ + 3 * k + 3)).mapPerm σ = .p12) ∧
      Filter.Tendsto (fun k ↦ ((z (t (n₀ + 3 * k + 1))).perm σ).pos 1 -
        ((z (t (n₀ + 3 * k + 1))).perm σ).pos 0) Filter.atTop (nhds ω₁Bar) ∧
      Filter.Tendsto (fun k ↦ ((z (t (n₀ + 3 * k + 2))).perm σ).pos 2 -
        ((z (t (n₀ + 3 * k + 2))).perm σ).pos 0) Filter.atTop (nhds ω₂Bar) ∧
      Filter.Tendsto (fun k ↦ ((z (t (n₀ + 3 * k + 3))).perm σ).pos 2 -
        ((z (t (n₀ + 3 * k + 3))).perm σ).pos 1) Filter.atTop (nhds ω₃Bar) ∧
      (∀ m : ℕ, relVelPair ((z (t (n₀ + 3 * m))).perm σ) =
        iteratedCycleVelocityOp r (fun s ↦ (z s).perm σ) t n₀ m
          (relVelPair ((z (t n₀)).perm σ))) ∧
      (∀ w, Filter.Tendsto
        (fun k ↦ cycleVelocityOp r (fun s ↦ (z s).perm σ) t (n₀ + 3 * k) w) Filter.atTop
        (nhds (limitingVelocityOp r ω₁Bar ω₂Bar ω₃Bar w))) := by
  rcases h.eventually_periodic_order with ⟨σ, n₁, hper⟩
  have h' : IsTriangularCollapse r (fun s ↦ (z s).perm σ) τStar t (fun n ↦ (p n).mapPerm σ) :=
    h.perm σ
  rcases h'.equilateral_limit_geometry with
    ⟨xBar, ω₁Bar, ω₂Bar, ω₃Bar, hx1, hx2, hx3, hω₃, h1, h2, h3, _, hx, hω₁, hω₂, hω₃_dir⟩
  have hcyc : ∀ k : ℕ, (p ((n₁ + 2) + 3 * k + 1)).mapPerm σ = .p01 ∧
      (p ((n₁ + 2) + 3 * k + 2)).mapPerm σ = .p02 ∧
      (p ((n₁ + 2) + 3 * k + 3)).mapPerm σ = .p12 := fun k ↦ by
    have hnext := hper (k + 1)
    have e1 : (n₁ + 2) + 3 * k + 1 = n₁ + 3 * (k + 1) := by ring
    have e2 : (n₁ + 2) + 3 * k + 2 = n₁ + 3 * (k + 1) + 1 := by ring
    have e3 : (n₁ + 2) + 3 * k + 3 = n₁ + 3 * (k + 1) + 2 := by ring
    rw [e1, e2, e3]
    exact hnext
  have hm1 : StrictMono (fun k : ℕ ↦ (n₁ + 2) + 3 * k + 1) := fun _ _ hab ↦ by dsimp only; omega
  have hm2 : StrictMono (fun k : ℕ ↦ (n₁ + 2) + 3 * k + 2) := fun _ _ hab ↦ by dsimp only; omega
  have hm3 : StrictMono (fun k : ℕ ↦ (n₁ + 2) + 3 * k + 3) := fun _ _ hab ↦ by dsimp only; omega
  refine ⟨σ, n₁ + 2, ω₁Bar, ω₂Bar, ω₃Bar, h1, h2, h3, hω₃, hcyc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx1]; exact ((hx 1).sub (hx 0)).comp hm1.tendsto_atTop
  · rw [hx2]; exact ((hx 2).sub (hx 0)).comp hm2.tendsto_atTop
  · rw [hx3]; exact ((hx 2).sub (hx 1)).comp hm3.tendsto_atTop
  · exact relVelPair_iteratedCycle h'.collapse.flow hcyc
  · intro w
    exact tendsto_subseq_cycleVelocityOp_of_tendsto (z := fun s ↦ (z s).perm σ) r
      hω₁ hω₂ hω₃_dir (n₁ + 2) w

end IsTriangularCollapse

end MatrixEvolution

/-! ### 5. Non-existence of triangular collapse -/

section NoTriangularCollapse

variable {d : ℕ} {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- A three-particle inelastic collapse cannot undergo infinitely many collisions of all three
pairs: along any eventual `(.p01, .p02, .p12)` cycle approaching equilateral contact, the
post-collisional normal velocity of pair `(0, 1)` remains strictly positive through both the
`(0, 2)` and `(1, 2)` collisions, preventing a subsequent `(0, 1)` collision. -/
theorem not_isTriangularCollapse (h : IsTriangularCollapse r z τStar t p) : False := by
  rcases h.eventually_periodic_order with ⟨σ, n₀, hper⟩
  let z' : ℝ → ThreeBodyState d := fun s ↦ (z s).perm σ
  let p' : ℕ → Pair := fun n ↦ (p n).mapPerm σ
  have h' : IsTriangularCollapse r z' τStar t p' := h.perm σ
  rcases h'.eventually_next_p12_of_p01_p02 with ⟨N₀, _, hnext⟩
  rcases h'.equilateral_limit_geometry with
    ⟨_, ω₁Bar, ω₂Bar, ω₃Bar, _, _, _, hω₃_eq, hnorm₁, _, _, hinner, _, hω₁, _, hω₃⟩
  have h31 : ⟪ω₃Bar, ω₁Bar⟫ = -(1 / 2 : ℝ) := by
    rw [hω₃_eq, inner_sub_left, real_inner_self_eq_norm_sq, hnorm₁, real_inner_comm, hinner]
    ring
  have htend : Filter.Tendsto
      (fun n ↦ ⟪contactDir (z' (t n)).pos 1 2, contactDir (z' (t n)).pos 0 1⟫)
      Filter.atTop (nhds (-(1 / 2 : ℝ))) :=
    h31 ▸ Filter.Tendsto.inner (𝕜 := ℝ) hω₃ hω₁
  rcases Filter.eventually_atTop.mp
      (htend.eventually (Iio_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))) with ⟨M, hM⟩
  let k := N₀ + M
  let m := n₀ + 3 * k
  have hp0 : p' m = .p01 := (hper k).1
  have hp1 : p' (m + 1) = .p02 := (hper k).2.1
  have hp2 : p' (m + 2) = .p12 := (hper k).2.2
  have hp3 : p' (m + 3) = .p01 := by
    simpa [m, show n₀ + 3 * (k + 1) = n₀ + 3 * k + 3 by ring] using (hper (k + 1)).1
  have hcη₁ : 0 < normalVel (z' (t (m + 1))) 0 1 := by
    have hη₁ := (hnext m (by omega) hp0 hp1).1
    have hfield := (collisionMap_fields_at_p01_p02 h'.collapse.flow hp0 hp1).2.2
    exact hfield ▸ hη₁
  let z₁ := z' (t (m + 1))
  let zPre := preCollisionState z' t (m + 1)
  let δ := t (m + 2) - t (m + 1)
  have hδ : 0 < δ := sub_pos.mpr (h'.collapse.flow.2.2.1 (Nat.lt_succ_self (m + 1)))
  have hflow_step := ((isHardSphereFlowOn_def _ _ _ _ _).mp h'.collapse.flow).2.2.2.2.2.2.2.2.2
    (m + 1)
  have hpre_other : otherPairsInterior zPre .p12 := by simpa [zPre, hp2] using hflow_step.2.1
  have hsep_pre : 1 < ‖zPre.pos 1 - zPre.pos 0‖ :=
    (otherPairsInterior_def zPre .p12).mp hpre_other .p01 (by decide)
  have hη₁₂_neg : normalVel zPre 1 2 < 0 := by simpa [zPre, hp2] using hflow_step.2.2.1
  have hz₂_eq : z' (t (m + 2)) = binaryCollision r 1 2 zPre := by
    simpa [zPre, hp2] using hflow_step.2.2.2
  have hinner₁ : 0 < ⟪z₁.vel 1 - z₁.vel 0, z₁.pos 1 - z₁.pos 0⟫ := by
    have hnorm₁_pos : 0 < ‖z₁.pos 1 - z₁.pos 0‖ := by
      have hsep₁ : 1 < ‖z₁.pos 1 - z₁.pos 0‖ :=
        (otherPairsInterior_def _ .p02).mp (hp1 ▸ h'.collapse.flow.otherPairsInterior_at (m + 1))
          .p01 (by decide)
      linarith
    rw [normalVel_def, contactDir_def, inner_smul_right] at hcη₁
    have hinv_pos : 0 < ‖z₁.pos 1 - z₁.pos 0‖⁻¹ := inv_pos.mpr hnorm₁_pos
    nlinarith
  have hpre_pos : zPre.pos 1 - zPre.pos 0 =
      (z₁.pos 1 - z₁.pos 0) + δ • (z₁.vel 1 - z₁.vel 0) := by
    simp only [zPre, preCollisionState_def, freeFlow_pos, z₁, δ]; module
  have hpre_vel : zPre.vel 1 - zPre.vel 0 = z₁.vel 1 - z₁.vel 0 := by
    simp only [zPre, preCollisionState_def, freeFlow_vel, z₁]
  have hinner_pre : 0 < ⟪zPre.vel 1 - zPre.vel 0, zPre.pos 1 - zPre.pos 0⟫ := by
    rw [hpre_vel, hpre_pos, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖z₁.vel 1 - z₁.vel 0‖, hδ]
  have hη₀₁_pre : 0 < normalVel zPre 0 1 := by
    have hnorm_pre : 0 < ‖zPre.pos 1 - zPre.pos 0‖ := by linarith
    rw [normalVel_def, contactDir_def, inner_smul_right]
    exact mul_pos (inv_pos.mpr hnorm_pre) hinner_pre
  have hz₂_pos : (z' (t (m + 2))).pos = zPre.pos := by
    rw [hz₂_eq, binaryCollision_pos]
  have hη₀₁_post : normalVel (z' (t (m + 2))) 0 1 = normalVel zPre 0 1 +
      ((1 + r) / 2 * normalVel zPre 1 2) *
        ⟪contactDir (z' (t (m + 2))).pos 1 2, contactDir (z' (t (m + 2))).pos 0 1⟫ := by
    rw [normalVel_def, hz₂_pos, hz₂_eq,
      binaryCollision_vel_fst r 1 2 zPre,
      binaryCollision_vel_of_ne r (by decide) (by decide) zPre,
      show zPre.vel 1 + ((1 + r) / 2 * normalVel zPre 1 2) • contactDir zPre.pos 1 2 -
        zPre.vel 0 = (zPre.vel 1 - zPre.vel 0) +
          ((1 + r) / 2 * normalVel zPre 1 2) • contactDir zPre.pos 1 2 by module,
      inner_add_left, real_inner_smul_left, ← normalVel_def]
  have hcos_neg : ⟪contactDir (z' (t (m + 2))).pos 1 2,
      contactDir (z' (t (m + 2))).pos 0 1⟫ < 0 := hM (m + 2) (by omega)
  have hr_pos : 0 < (1 + r) / 2 := by linarith [h.collapse.r_pos]
  have himp_pos : 0 < ((1 + r) / 2 * normalVel zPre 1 2) *
      ⟪contactDir (z' (t (m + 2))).pos 1 2, contactDir (z' (t (m + 2))).pos 0 1⟫ :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr_pos hη₁₂_neg) hcos_neg
  have hη₂_pos : 0 < normalVel (z' (t (m + 2))) 0 1 := by linarith [hη₀₁_post, hη₀₁_pre, himp_pos]
  have hsep₂ : 1 < ‖(z' (t (m + 2))).pos 1 - (z' (t (m + 2))).pos 0‖ := by
    rw [hz₂_pos]; exact hsep_pre
  have hne : p' (m + 2 + 1) ≠ .p01 :=
    pair_succ_ne_of_sep_gt_one_normalVel_pos h'.collapse.flow hsep₂ hη₂_pos
  exact hne (by simpa [show m + 2 + 1 = m + 3 by ring] using hp3)

/-- No three-particle inelastic collapse can involve all three pairs infinitely often. -/
theorem IsInelasticCollapse.not_all_infCollides (h : IsInelasticCollapse r z τStar t p) :
    ¬ ∀ q : Pair, infCollides p q :=
  fun hall ↦ not_isTriangularCollapse ⟨h, hall⟩

end NoTriangularCollapse

end Papers.arxiv_2402_13803
