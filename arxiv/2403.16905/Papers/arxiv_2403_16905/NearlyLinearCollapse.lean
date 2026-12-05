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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2403_16905.CompleteCollisionMap
public import Papers.arxiv_2403_16905.ReducedMappings

/-!
# Nearly-Linear Inelastic Collapse and Collision-Tail Reduction

This module formalizes the three-particle $r$-inelastic hard-sphere flow on $[0, \tau^*)$, nearly
linear inelastic collapse (Definition 3), exact reduction of the alternating collision tail to the
complete one-collision mapping, inter-collision time summability, limiting positions and unit
contact directions, and one-step normal/velocity contraction bounds from Sections 2.1 and 2.3.1 of
Théophile Dolmaire and Juan J. L. Velázquez, *Properties of some dynamical systems for three
collapsing inelastic particles* (`arXiv:2403.16905v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16905.InelasticThreeSphereFlow`,
  `Papers.arxiv_2403_16905.IsNearlyLinearCollapse`: three-sphere $r$-inelastic hard-sphere flow
  on $[0, \tau^*)$ and Definition 3 nearly-linear inelastic collapse.
* `Papers.arxiv_2403_16905.isAdmissibleCollisionState_tailState`,
  `Papers.arxiv_2403_16905.tailState_succ_eq_swapParticles_completeCollisionMap`,
  `Papers.arxiv_2403_16905.tailState_inner_two_abs_le`: exact bridge to `completeCollisionMap`.
* `Papers.arxiv_2403_16905.tendsto_pos_and_limDir`,
  `Papers.arxiv_2403_16905.normalVel_step_contraction`,
  `Papers.arxiv_2403_16905.vel_step_norm_le`: Proposition 1(1)–(2) and tail step bounds.

## Source correspondence

* Sections 2.1 & 2.3 (`\label{SSECTI02.1_Le_Modele}`,
  `Article_formel.tex:176-190, 317-323`): `InelasticThreeSphereFlow`, `IsNearlyLinearCollapse`.
* Section 2.3.1 (`\label{PROPOSS3.2ConveInterTemps}`, `Article_formel.tex:329-354`):
  `tendsto_pos_and_limDir`, `normalVel_step_contraction`, `vel_step_norm_le`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_16905

/-! ### Three-particle $r$-inelastic hard-sphere flow on $[0, \tau^*)$ -/

/-- Trajectory of three unit-diameter spheres in $\mathbb{R}^{\mathrm{dim}}$ evolving on
$[0, \tau^*)$ under free flight interrupted at strictly increasing binary collision times
$(t_n)_{n \in \mathbb{N}}$ ($t_0 = 0$, $t_n \to \tau^*$) by the $r$-inelastic collision law. -/
structure InelasticThreeSphereFlow (dim : ℕ) (r τ_star : ℝ) where
  /-- Position trajectory `x_i(s)` of sphere `i` at time `s`. -/
  x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin dim)
  /-- Right-continuous post-collision velocity `v_i(s)` of sphere `i` at time `s`. -/
  v : Fin 3 → ℝ → EuclideanSpace ℝ (Fin dim)
  /-- Strictly increasing sequence of collision times `t_n` converging to `τ_star`. -/
  t : ℕ → ℝ
  /-- Ordered colliding pair `(p_n, q_n)` with `p_n < q_n` at collision time `t_n`. -/
  pair : ℕ → Fin 3 × Fin 3
  /-- Initial collision time is `0`. -/
  t_zero : t 0 = 0
  /-- Collision times `t_n` are strictly increasing. -/
  t_strictMono : StrictMono t
  /-- Collision times `t_n` converge to the collapse time `τ_star`. -/
  t_tendsto : Filter.Tendsto t Filter.atTop (nhds τ_star)
  /-- Colliding pair indices are strictly ordered (`p_n < q_n`). -/
  pair_lt : ∀ n, (pair n).1 < (pair n).2
  /-- Colliding spheres are in exact unit-distance contact at `t n`. -/
  contact_at : ∀ n, ‖x (pair n).1 (t n) - x (pair n).2 (t n)‖ = 1
  /-- Non-colliding pairs remain strictly separated (`> 1`) at collision time `t n`. -/
  separated_at : ∀ n (p q : Fin 3), p < q → (p, q) ≠ pair n → 1 < ‖x p (t n) - x q (t n)‖
  /-- Free-flight linear position update on each inter-collision interval `[t n, t (n + 1)]`. -/
  freeFlight_pos : ∀ n s, s ∈ Set.Icc (t n) (t (n + 1)) →
    ∀ i, x i s = x i (t n) + (s - t n) • v i (t n)
  /-- Velocities stay constant on each half-open inter-collision interval `[t n, t (n + 1))`. -/
  freeFlight_vel : ∀ n s, s ∈ Set.Ico (t n) (t (n + 1)) → ∀ i, v i s = v i (t n)
  /-- All three spheres remain strictly separated (`> 1`) on open intervals `(t n, t (n + 1))`. -/
  freeFlight_sep : ∀ n s, s ∈ Set.Ioo (t n) (t (n + 1)) →
    ∀ p q : Fin 3, p < q → 1 < ‖x p s - x q s‖
  /-- Post-collision velocity of the lower-indexed colliding particle at `t (n + 1)`. -/
  collision_left : ∀ n, v (pair (n + 1)).1 (t (n + 1)) =
    postCollisionVelLeft r (v (pair (n + 1)).1 (t n)) (v (pair (n + 1)).2 (t n))
      (x (pair (n + 1)).1 (t (n + 1)) - x (pair (n + 1)).2 (t (n + 1)))
  /-- Post-collision velocity of the higher-indexed colliding particle at `t (n + 1)`. -/
  collision_right : ∀ n, v (pair (n + 1)).2 (t (n + 1)) =
    postCollisionVelRight r (v (pair (n + 1)).1 (t n)) (v (pair (n + 1)).2 (t n))
      (x (pair (n + 1)).1 (t (n + 1)) - x (pair (n + 1)).2 (t (n + 1)))
  /-- Spectator sphere velocity is unchanged across the collision at `t (n + 1)`. -/
  collision_spectator : ∀ n (k : Fin 3),
    k ≠ (pair (n + 1)).1 → k ≠ (pair (n + 1)).2 → v k (t (n + 1)) = v k (t n)

section FlowProperties

variable {dim : ℕ} {r τ_star : ℝ}

/-- Every collision time `F.t n` is non-negative. -/
theorem InelasticThreeSphereFlow.t_nonneg (F : InelasticThreeSphereFlow dim r τ_star) (n : ℕ) :
    0 ≤ F.t n := F.t_zero ▸ F.t_strictMono.monotone (Nat.zero_le n)

/-- Every collision time `F.t n` lies strictly before the collapse time `τ_star`. -/
theorem InelasticThreeSphereFlow.t_lt (F : InelasticThreeSphereFlow dim r τ_star) (n : ℕ) :
    F.t n < τ_star :=
  lt_of_lt_of_le (F.t_strictMono (Nat.lt_succ_self n)) (ge_of_tendsto F.t_tendsto
    (Filter.eventually_atTop.mpr ⟨n + 1, fun _ hm ↦ F.t_strictMono.monotone hm⟩))

/-- The collapse time `τ_star` is strictly positive. -/
theorem InelasticThreeSphereFlow.τ_star_pos (F : InelasticThreeSphereFlow dim r τ_star) :
    0 < τ_star := by linarith [F.t_nonneg 0, F.t_lt 0]

/-- The supremum of collision times `F.t n` equals `τ_star`. -/
theorem InelasticThreeSphereFlow.iSup_t_eq (F : InelasticThreeSphereFlow dim r τ_star) :
    (⨆ n, F.t n) = τ_star :=
  tendsto_nhds_unique (tendsto_atTop_ciSup F.t_strictMono.monotone
    ⟨τ_star, by rintro _ ⟨n, rfl⟩; exact (F.t_lt n).le⟩) F.t_tendsto

/-- Every time `s ∈ [0, τ_star)` falls inside a unique half-open inter-collision interval. -/
theorem InelasticThreeSphereFlow.exists_mem_Ico_t (F : InelasticThreeSphereFlow dim r τ_star)
    {s : ℝ} (hs : s ∈ Set.Ico 0 τ_star) : ∃ n : ℕ, s ∈ Set.Ico (F.t n) (F.t (n + 1)) := by
  classical
  have hex : ∃ n : ℕ, s < F.t (n + 1) :=
    ((F.t_tendsto.comp (Filter.tendsto_add_atTop_nat 1)).eventually (Ioi_mem_nhds hs.2)).exists
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases hn : Nat.find hex with _ | m
  · simp [F.t_zero, hs.1]
  · exact not_lt.mp (Nat.find_min hex (by omega))

/-- `τ_star` is the unique cluster point of the collision-time sequence `F.t`. -/
theorem InelasticThreeSphereFlow.mapClusterPt_t_iff (F : InelasticThreeSphereFlow dim r τ_star)
    (a : ℝ) : MapClusterPt a Filter.atTop F.t ↔ a = τ_star :=
  ⟨fun ha ↦ eq_of_nhds_neBot ((mapClusterPt_def.mp ha).mono F.t_tendsto),
    fun h ↦ h ▸ F.t_tendsto.mapClusterPt⟩

/-- `τ_star` is the unique accumulation point of `Set.range F.t`. -/
theorem InelasticThreeSphereFlow.accPt_range_t_iff (F : InelasticThreeSphereFlow dim r τ_star)
    (a : ℝ) : AccPt a (Filter.principal (Set.range F.t)) ↔ a = τ_star := by
  classical
  rw [accPt_principal_iff_nhdsWithin, ← mem_closure_iff_nhdsWithin_neBot]
  refine ⟨fun hcl ↦ ?_, ?_⟩
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases (F.t_tendsto.eventually (Ioi_mem_nhds hlt)).exists with ⟨M, hM⟩
      let S : Set ℝ := ((Finset.range M).image F.t : Set ℝ) \ {a} ∪ Set.Ici (F.t M)
      have hS : IsClosed S :=
        (((Finset.range M).image F.t).finite_toSet.sdiff).isClosed.union isClosed_Ici
      have hsub : Set.range F.t \ {a} ⊆ S := by
        rintro _ ⟨⟨n, rfl⟩, hna⟩
        by_cases hn : n < M
        · exact Or.inl
            ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem F.t (Finset.mem_range.mpr hn)), hna⟩
        · exact Or.inr (F.t_strictMono.monotone (not_lt.mp hn))
      rcases closure_minimal hsub hS hcl with ⟨_, hna⟩ | hge
      · exact hna rfl
      · exact not_le_of_gt hM hge
    · exact not_le_of_gt hgt
        (closure_minimal (by rintro _ ⟨⟨n, rfl⟩, _⟩; exact (F.t_lt n).le) isClosed_Iic hcl)
  · rintro rfl; exact mem_closure_of_tendsto F.t_tendsto
      (Filter.Eventually.of_forall fun n ↦ ⟨⟨n, rfl⟩, (F.t_lt n).ne⟩)

/-- Every distinct pair of spheres satisfies `1 ≤ ‖x_p(t_n) - x_q(t_n)‖` at collision `n`. -/
theorem InelasticThreeSphereFlow.one_le_norm_at (F : InelasticThreeSphereFlow dim r τ_star)
    (n : ℕ) {p q : Fin 3} (hpq : p < q) : 1 ≤ ‖F.x p (F.t n) - F.x q (F.t n)‖ := by
  by_cases h : (p, q) = F.pair n
  · rw [show p = (F.pair n).1 from congr_arg Prod.fst h,
      show q = (F.pair n).2 from congr_arg Prod.snd h, F.contact_at n]
  · exact (F.separated_at n p q hpq h).le

/-- Non-overlapping sphere separation `1 ≤ ‖x_p(s) - x_q(s)‖` for all `s ∈ [0, τ_star)`. -/
theorem InelasticThreeSphereFlow.one_le_norm_sub (F : InelasticThreeSphereFlow dim r τ_star)
    {s : ℝ} (hs : s ∈ Set.Ico 0 τ_star) {p q : Fin 3} (hpq : p < q) :
    1 ≤ ‖F.x p s - F.x q s‖ := by
  rcases F.exists_mem_Ico_t hs with ⟨n, hn⟩
  rcases eq_or_lt_of_le hn.1 with rfl | hgt
  · exact F.one_le_norm_at n hpq
  · exact (F.freeFlight_sep n s ⟨hgt, hn.2⟩ p q hpq).le

/-- Binary contact times in `[0, τ_star)` coincide with `Set.range F.t`. -/
theorem InelasticThreeSphereFlow.collision_times_eq_range_t
    (F : InelasticThreeSphereFlow dim r τ_star) {s : ℝ} (hs : s ∈ Set.Ico 0 τ_star) :
    (∃ p q : Fin 3, p < q ∧ ‖F.x p s - F.x q s‖ = 1) ↔ s ∈ Set.range F.t := by
  refine ⟨?_, fun ⟨n, hn⟩ ↦ hn ▸ ⟨(F.pair n).1, (F.pair n).2, F.pair_lt n, F.contact_at n⟩⟩
  rintro ⟨p, q, hpq, hnorm⟩; rcases F.exists_mem_Ico_t hs with ⟨n, hn⟩
  rcases eq_or_lt_of_le hn.1 with rfl | hgt
  · exact ⟨n, rfl⟩
  · linarith [F.freeFlight_sep n s ⟨hgt, hn.2⟩ p q hpq]

/-- Total kinetic energy is non-increasing across inelastic collisions for `r ∈ [0, 1]`. -/
theorem InelasticThreeSphereFlow.kineticEnergy_antitone
    (F : InelasticThreeSphereFlow dim r τ_star) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    Antitone (fun n ↦ ∑ i : Fin 3, ‖F.v i (F.t n)‖ ^ 2) := by
  classical
  refine antitone_nat_of_succ_le fun n ↦ ?_
  let p := (F.pair (n + 1)).1; let q := (F.pair (n + 1)).2; let S : Finset (Fin 3) := {p, q}
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (fun i ↦ ‖F.v i (F.t n)‖ ^ 2),
    Finset.sum_pair (F.pair_lt (n + 1)).ne, Finset.sum_pair (F.pair_lt (n + 1)).ne]
  have hcoll : ‖F.v p (F.t (n + 1))‖ ^ 2 + ‖F.v q (F.t (n + 1))‖ ^ 2 ≤
      ‖F.v p (F.t n)‖ ^ 2 + ‖F.v q (F.t n)‖ ^ 2 := by
    rw [F.collision_left n, F.collision_right n]
    exact norm_sq_postCollisionVel_add_le hr₀ hr₁ _ _ (F.contact_at (n + 1))
  have hspec : ∑ i ∈ Sᶜ, ‖F.v i (F.t (n + 1))‖ ^ 2 = ∑ i ∈ Sᶜ, ‖F.v i (F.t n)‖ ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact congrArg (‖·‖ ^ 2) (F.collision_spectator n k hk.1 hk.2)
  linarith

/-- Uniform norm bound on every post-collision velocity in terms of initial kinetic energy. -/
theorem InelasticThreeSphereFlow.norm_vel_at_le (F : InelasticThreeSphereFlow dim r τ_star)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (i : Fin 3) (n : ℕ) :
    ‖F.v i (F.t n)‖ ≤ Real.sqrt (∑ j : Fin 3, ‖F.v j 0‖ ^ 2) :=
  Real.le_sqrt_of_sq_le <| (Finset.single_le_sum (f := fun j ↦ ‖F.v j (F.t n)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans <|
    (F.kineticEnergy_antitone hr₀ hr₁ (Nat.zero_le n)).trans (by simp [F.t_zero])

/-! ### Relative-frame coordinates and nearly-linear collapse -/

/-- Position of sphere `i` relative to sphere `0` at collision time `F.t n`. -/
noncomputable def InelasticThreeSphereFlow.relPos (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) (n : ℕ) : EuclideanSpace ℝ (Fin dim) := F.x i (F.t n) - F.x 0 (F.t n)
theorem InelasticThreeSphereFlow.relPos_def (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) (n : ℕ) : F.relPos i n = F.x i (F.t n) - F.x 0 (F.t n) := by rfl

/-- Unit relative direction from sphere `0` toward sphere `i` at collision time `F.t n`. -/
noncomputable def InelasticThreeSphereFlow.unitDir (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) (n : ℕ) : EuclideanSpace ℝ (Fin dim) := (1 / ‖F.relPos i n‖) • F.relPos i n
theorem InelasticThreeSphereFlow.unitDir_def (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) (n : ℕ) : F.unitDir i n = (1 / ‖F.relPos i n‖) • F.relPos i n := by rfl

/-- Velocity of sphere `i` relative to sphere `0` immediately after `F.t n`. -/
noncomputable def InelasticThreeSphereFlow.relVel (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) (n : ℕ) : EuclideanSpace ℝ (Fin dim) := F.v i (F.t n) - F.v 0 (F.t n)
theorem InelasticThreeSphereFlow.relVel_def (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) (n : ℕ) : F.relVel i n = F.v i (F.t n) - F.v 0 (F.t n) := by rfl

/-- Normal component `⟪W_{i,n}, ω_{i,n}⟫` of the relative velocity of sphere `i` at `F.t n`. -/
noncomputable def InelasticThreeSphereFlow.normalVel (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) (n : ℕ) : ℝ := inner ℝ (F.relVel i n) (F.unitDir i n)
theorem InelasticThreeSphereFlow.normalVel_def (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) (n : ℕ) : F.normalVel i n = inner ℝ (F.relVel i n) (F.unitDir i n) := by rfl

/-- Relative distance from sphere `0` to `i > 0` is at least `1` at every collision time. -/
theorem InelasticThreeSphereFlow.one_le_norm_relPos (F : InelasticThreeSphereFlow dim r τ_star)
    {i : Fin 3} (hi : (0 : Fin 3) < i) (n : ℕ) : 1 ≤ ‖F.relPos i n‖ := by
  rw [relPos, norm_sub_rev]; exact F.one_le_norm_at n hi

/-- Every relative direction vector `F.unitDir i n` for `i > 0` has Euclidean norm `1`. -/
theorem InelasticThreeSphereFlow.norm_unitDir (F : InelasticThreeSphereFlow dim r τ_star)
    {i : Fin 3} (hi : (0 : Fin 3) < i) (n : ℕ) : ‖F.unitDir i n‖ = 1 := by
  have hpos : 0 < ‖F.relPos i n‖ := lt_of_lt_of_le zero_lt_one (F.one_le_norm_relPos hi n)
  rw [unitDir, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos),
    one_div_mul_cancel hpos.ne']

/-- Polar decomposition of `F.relPos i n` into norm and unit direction for `i > 0`. -/
theorem InelasticThreeSphereFlow.relPos_eq_smul_unitDir (F : InelasticThreeSphereFlow dim r τ_star)
    {i : Fin 3} (hi : (0 : Fin 3) < i) (n : ℕ) :
    F.relPos i n = ‖F.relPos i n‖ • F.unitDir i n := by
  have hpos : 0 < ‖F.relPos i n‖ := lt_of_lt_of_le zero_lt_one (F.one_le_norm_relPos hi n)
  rw [unitDir, smul_smul, mul_one_div_cancel hpos.ne', one_smul]

/-- At `0`–`a` contact, `‖F.relPos a n‖ = 1` and `F.unitDir a n = F.relPos a n`. -/
theorem InelasticThreeSphereFlow.unitDir_at_contact (F : InelasticThreeSphereFlow dim r τ_star)
    {a : Fin 3} {n : ℕ} (hp : F.pair n = (0, a)) :
    ‖F.relPos a n‖ = 1 ∧ F.unitDir a n = F.relPos a n := by
  have hn : ‖F.relPos a n‖ = 1 := by rw [relPos, norm_sub_rev]; simpa [hp] using F.contact_at n
  exact ⟨hn, by rw [unitDir, hn, div_one, one_smul]⟩

/-- `F` undergoes a *nearly-linear inelastic collapse* at `τ_star` if `dim ≥ 2`, `r ∈ (0, 1)`,
`τ_star > 0`, and colliding pairs eventually alternate `(0, 1)`, `(0, 2)`. -/
def IsNearlyLinearCollapse {dim : ℕ} {r τ_star : ℝ}
    (F : InelasticThreeSphereFlow dim r τ_star) : Prop :=
  2 ≤ dim ∧ r ∈ Set.Ioo 0 1 ∧ 0 < τ_star ∧
    ∃ N₀ : ℕ, ∀ k : ℕ, F.pair (N₀ + 2 * k) = (0, 1) ∧ F.pair (N₀ + 2 * k + 1) = (0, 2)
theorem isNearlyLinearCollapse_def {dim : ℕ} {r τ_star : ℝ}
    (F : InelasticThreeSphereFlow dim r τ_star) :
    IsNearlyLinearCollapse F = (2 ≤ dim ∧ r ∈ Set.Ioo 0 1 ∧ 0 < τ_star ∧
      ∃ N₀ : ℕ, ∀ k : ℕ, F.pair (N₀ + 2 * k) = (0, 1) ∧ F.pair (N₀ + 2 * k + 1) = (0, 2)) := by rfl
@[simp, grind =] theorem isNearlyLinearCollapse_iff {dim : ℕ} {r τ_star : ℝ}
    (F : InelasticThreeSphereFlow dim r τ_star) :
    IsNearlyLinearCollapse F ↔ 2 ≤ dim ∧ r ∈ Set.Ioo 0 1 ∧ 0 < τ_star ∧
      ∃ N₀ : ℕ, ∀ k : ℕ, F.pair (N₀ + 2 * k) = (0, 1) ∧ F.pair (N₀ + 2 * k + 1) = (0, 2) := by rfl

/-! ### Exact bridge from alternating collapse steps to `CompleteCollisionMap` -/

/-- Collision-frame state packaging relative directions, velocities, and gap at `F.t n`. -/
noncomputable def InelasticThreeSphereFlow.frameState (F : InelasticThreeSphereFlow dim r τ_star)
    (a b : Fin 3) (ha : (0 : Fin 3) < a) (hb : (0 : Fin 3) < b) (n : ℕ) :
    CollisionFrameState dim :=
  { ω₁ := ⟨F.unitDir a n, mem_sphere_zero_iff_norm.mpr (F.norm_unitDir ha n)⟩
    W₁ := F.relVel a n, d := ‖F.relPos b n‖ - 1
    ω₂ := ⟨F.unitDir b n, mem_sphere_zero_iff_norm.mpr (F.norm_unitDir hb n)⟩, W₂ := F.relVel b n }

@[simp, grind =] theorem InelasticThreeSphereFlow.frameState_coe_ω₁
    (F : InelasticThreeSphereFlow dim r τ_star) (a b : Fin 3) (ha : (0 : Fin 3) < a)
    (hb : (0 : Fin 3) < b) (n : ℕ) :
    ((F.frameState a b ha hb n).ω₁ : EuclideanSpace ℝ (Fin dim)) = F.unitDir a n := by rfl
@[simp, grind =] theorem InelasticThreeSphereFlow.frameState_W₁
    (F : InelasticThreeSphereFlow dim r τ_star) (a b : Fin 3) (ha : (0 : Fin 3) < a)
    (hb : (0 : Fin 3) < b) (n : ℕ) : (F.frameState a b ha hb n).W₁ = F.relVel a n := by rfl
@[simp, grind =] theorem InelasticThreeSphereFlow.frameState_d
    (F : InelasticThreeSphereFlow dim r τ_star) (a b : Fin 3) (ha : (0 : Fin 3) < a)
    (hb : (0 : Fin 3) < b) (n : ℕ) : (F.frameState a b ha hb n).d = ‖F.relPos b n‖ - 1 := by rfl
@[simp, grind =] theorem InelasticThreeSphereFlow.frameState_coe_ω₂
    (F : InelasticThreeSphereFlow dim r τ_star) (a b : Fin 3) (ha : (0 : Fin 3) < a)
    (hb : (0 : Fin 3) < b) (n : ℕ) :
    ((F.frameState a b ha hb n).ω₂ : EuclideanSpace ℝ (Fin dim)) = F.unitDir b n := by rfl
@[simp, grind =] theorem InelasticThreeSphereFlow.frameState_W₂
    (F : InelasticThreeSphereFlow dim r τ_star) (a b : Fin 3) (ha : (0 : Fin 3) < a)
    (hb : (0 : Fin 3) < b) (n : ℕ) : (F.frameState a b ha hb n).W₂ = F.relVel b n := by rfl

private lemma post_contact_normalVel_nonneg (F : InelasticThreeSphereFlow dim r τ_star)
    (hr : 0 ≤ r) {a : Fin 3} (ha : (0 : Fin 3) < a) {p : ℕ} (hp : F.pair (p + 1) = (0, a)) :
    0 ≤ F.normalVel a (p + 1) := by
  let ω := F.relPos a (p + 1); let W_pre := F.relVel a p
  have hω_norm : ‖ω‖ = 1 := (F.unitDir_at_contact hp).1
  have hpre_le : inner ℝ W_pre ω ≤ 0 := by
    by_contra hpos; push Not at hpos
    let δ := F.t (p + 1) - F.t p
    have hδ : 0 < δ := sub_pos.mpr (F.t_strictMono (Nat.lt_succ_self p))
    let u := min (δ / 2) (inner ℝ W_pre ω / (‖W_pre‖ ^ 2 + 1))
    have hu_pos : 0 < u := lt_min (by linarith) (div_pos hpos (by positivity))
    have hs_mem : F.t (p + 1) - u ∈ Set.Ioo (F.t p) (F.t (p + 1)) :=
      ⟨by linarith [min_le_left (δ / 2) (inner ℝ W_pre ω / (‖W_pre‖ ^ 2 + 1))], by linarith⟩
    have hsep := F.freeFlight_sep p (F.t (p + 1) - u) hs_mem 0 a ha
    have hdiff : F.x 0 (F.t (p + 1) - u) - F.x a (F.t (p + 1) - u) = -(ω - u • W_pre) := by
      have hm1 : F.t (p + 1) ∈ Set.Icc (F.t p) (F.t (p + 1)) := ⟨by linarith, le_rfl⟩
      have hm2 : F.t (p + 1) - u ∈ Set.Icc (F.t p) (F.t (p + 1)) := ⟨hs_mem.1.le, hs_mem.2.le⟩
      dsimp only [ω, W_pre, InelasticThreeSphereFlow.relPos, InelasticThreeSphereFlow.relVel]
      rw [F.freeFlight_pos p _ hm2 0, F.freeFlight_pos p _ hm2 a,
        F.freeFlight_pos p _ hm1 0, F.freeFlight_pos p _ hm1 a]
      ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    have hgt1 : 1 < ‖ω - u • W_pre‖ ^ 2 := by rw [hdiff, norm_neg] at hsep; nlinarith
    have hexp : ‖ω - u • W_pre‖ ^ 2 = 1 - 2 * u * inner ℝ W_pre ω + u ^ 2 * ‖W_pre‖ ^ 2 := by
      rw [norm_sub_sq_real, hω_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos,
        inner_smul_right, real_inner_comm ω W_pre]; ring
    have hu_bound : u * (‖W_pre‖ ^ 2 + 1) ≤ inner ℝ W_pre ω :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (div_mul_cancel₀ _ (by positivity)).le
    nlinarith [sq_nonneg u]
  let ω0 := F.x 0 (F.t (p + 1)) - F.x a (F.t (p + 1))
  have hv0 : F.v 0 (F.t (p + 1)) = postCollisionVelLeft r (F.v 0 (F.t p)) (F.v a (F.t p)) ω0 := by
    simpa [ω0, hp] using F.collision_left p
  have hva : F.v a (F.t (p + 1)) = postCollisionVelRight r (F.v 0 (F.t p)) (F.v a (F.t p)) ω0 := by
    simpa [ω0, hp] using F.collision_right p
  have hneg_ω : ω0 = -ω := by dsimp only [ω0, ω, InelasticThreeSphereFlow.relPos]; abel
  have hnorm_neg : ‖-ω‖ = 1 := by rw [norm_neg]; exact hω_norm
  rw [InelasticThreeSphereFlow.normalVel, (F.unitDir_at_contact hp).2,
    InelasticThreeSphereFlow.relVel, hv0, hva, hneg_ω]
  have hrest := inner_postCollisionVel_sub_self r (F.v 0 (F.t p)) (F.v a (F.t p)) hnorm_neg
  have hsub1 : ∀ x y : EuclideanSpace ℝ (Fin dim), inner ℝ (y - x) ω = inner ℝ (x - y) (-ω) :=
    fun x y ↦ by rw [inner_neg_right, ← inner_neg_left, neg_sub]
  rw [hsub1, hrest, ← hsub1]; change 0 ≤ -r * inner ℝ W_pre ω; nlinarith

private lemma step_raw_collision (F : InelasticThreeSphereFlow dim r τ_star) (hr : 0 ≤ r)
    {a b : Fin 3} (ha : (0 : Fin 3) < a) (hb : (0 : Fin 3) < b) (hab : a ≠ b)
    {m : ℕ} (hpa : F.pair m = (0, a)) (hpb : F.pair (m + 1) = (0, b)) :
    let d := ‖F.relPos b m‖ - 1
    let ω_a := F.unitDir a m; let W_a := F.relVel a m
    let ω_b := F.unitDir b m; let W_b := F.relVel b m
    0 < d ∧ F.normalVel b m < 0 ∧ zkParam d ω_b W_b ≤ 1 ∧
      F.t (m + 1) - F.t m = collisionTime d ω_b W_b ∧
      F.unitDir b (m + 1) = nextDirTwo d ω_b W_b ∧
      F.relVel b (m + 1) = nextVelTwo r d ω_b W_b ∧
      0 < nextGap d ω_a W_a ω_b W_b ∧
      ‖F.relPos a (m + 1)‖ = 1 + nextGap d ω_a W_a ω_b W_b ∧
      F.unitDir a (m + 1) = nextDirOne d ω_a W_a ω_b W_b ∧
      F.relVel a (m + 1) = nextVelOne r d W_a ω_b W_b ∧
      (∀ i : Fin 3, ‖F.v i (F.t (m + 1)) - F.v i (F.t m)‖ ≤
        (1 + r) / 2 * |F.normalVel b m|) := by
  intro d ω_a W_a ω_b W_b
  have hd_pos : 0 < d := by
    have hsep := F.separated_at m 0 b hb (by rw [hpa]; exact fun h ↦ hab (Prod.mk.inj h).2.symm)
    rw [norm_sub_rev] at hsep; dsimp only [d]; rw [F.relPos_def]; linarith
  have hω_a_norm : ‖ω_a‖ = 1 := F.norm_unitDir ha m
  have hω_b_norm : ‖ω_b‖ = 1 := F.norm_unitDir hb m
  let τ := F.t (m + 1) - F.t m
  have hτ_pos : 0 < τ := sub_pos.mpr (F.t_strictMono (Nat.lt_succ_self m))
  have hm_end : F.t (m + 1) ∈ Set.Icc (F.t m) (F.t (m + 1)) := ⟨by linarith, le_rfl⟩
  have hrel_b : F.relPos b m = (1 + d) • ω_b := by
    dsimp only [d, ω_b]; rw [add_sub_cancel, ← F.relPos_eq_smul_unitDir hb m]
  have hff_rel : ∀ j : Fin 3, F.relPos j (m + 1) = F.relPos j m + τ • F.relVel j m := fun j ↦ by
    dsimp only [τ, InelasticThreeSphereFlow.relPos, InelasticThreeSphereFlow.relVel]
    rw [F.freeFlight_pos m _ hm_end j, F.freeFlight_pos m _ hm_end 0]
    ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hff_b : F.relPos b (m + 1) = (1 + d) • ω_b + τ • W_b := by rw [hff_rel b, hrel_b]
  have hcontact_b : ‖(1 + d) • ω_b + τ • W_b‖ = 1 := by
    rw [← hff_b]; exact (F.unitDir_at_contact hpb).1
  have hex_coll : ∃ t : ℝ, t > 0 ∧ ‖(1 + d) • ω_b + t • W_b‖ = 1 := ⟨τ, hτ_pos, hcontact_b⟩
  rw [exists_pos_time_collision_iff hd_pos hω_b_norm] at hex_coll
  have hτ_eq : τ = collisionTime d ω_b W_b := by
    let τ_c := collisionTime d ω_b W_b
    have hτc_pos : 0 < τ_c := collisionTime_pos hd_pos hex_coll.1 hex_coll.2
    rcases lt_trichotomy τ τ_c with hlt | heq | hgt
    · linarith [one_lt_norm_freeFlight_of_lt hd_pos hω_b_norm hex_coll.1 hex_coll.2 ⟨hτ_pos, hlt⟩,
        hcontact_b]
    · exact heq
    · have hs_mem : F.t m + τ_c ∈ Set.Ioo (F.t m) (F.t (m + 1)) := ⟨by linarith, by linarith⟩
      have hsep := F.freeFlight_sep m (F.t m + τ_c) hs_mem 0 b hb
      have hsub : F.x 0 (F.t m + τ_c) - F.x b (F.t m + τ_c) = -((1 + d) • ω_b + τ_c • W_b) := by
        rw [F.freeFlight_pos m _ ⟨hs_mem.1.le, hs_mem.2.le⟩ 0,
          F.freeFlight_pos m _ ⟨hs_mem.1.le, hs_mem.2.le⟩ b, add_sub_cancel_left]
        have hr' : F.x b (F.t m) - F.x 0 (F.t m) = (1 + d) • ω_b := hrel_b
        ext k; have hk := congr_arg (fun w : EuclideanSpace ℝ (Fin dim) ↦ w k) hr'
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
          smul_eq_mul] at hk ⊢
        dsimp only [W_b, InelasticThreeSphereFlow.relVel]; simp only [PiLp.sub_apply]; linarith
      rw [hsub, norm_neg, norm_freeFlight_collisionTime hd_pos hω_b_norm hex_coll.1 hex_coll.2]
        at hsep; exact (lt_irrefl 1 hsep).elim
  have hωb'_eq : F.unitDir b (m + 1) = nextDirTwo d ω_b W_b := by
    rw [(F.unitDir_at_contact hpb).2, hff_b, hτ_eq, nextDirTwo_def]
  have hff_a : F.relPos a (m + 1) = ω_a + collisionTime d ω_b W_b • W_a := by
    rw [hff_rel a, ← (F.unitDir_at_contact hpa).2, hτ_eq]
  have hnorm_a' : ‖F.relPos a (m + 1)‖ = 1 + nextGap d ω_a W_a ω_b W_b := by
    rw [hff_a, ← one_add_nextGap_eq_norm d hω_a_norm W_a ω_b W_b]
  have hd'_pos : 0 < nextGap d ω_a W_a ω_b W_b := by
    have hsep := F.separated_at (m + 1) 0 a ha (by rw [hpb]; exact fun h ↦ hab (Prod.mk.inj h).2)
    rw [norm_sub_rev, ← F.relPos_def, hnorm_a'] at hsep; linarith
  have hωa'_eq : F.unitDir a (m + 1) = nextDirOne d ω_a W_a ω_b W_b := by
    rw [InelasticThreeSphereFlow.unitDir, hnorm_a', hff_a, nextDirOne_def]
  let ω0b := F.x 0 (F.t (m + 1)) - F.x b (F.t (m + 1))
  have hω0b_eq : ω0b = -nextDirTwo d ω_b W_b := by
    rw [← hωb'_eq, (F.unitDir_at_contact hpb).2]
    dsimp only [ω0b, InelasticThreeSphereFlow.relPos]; abel
  have hω0b_norm : ‖ω0b‖ = 1 := by simpa [ω0b, hpb] using F.contact_at (m + 1)
  have hv0 : F.v 0 (F.t (m + 1)) = postCollisionVelLeft r (F.v 0 (F.t m)) (F.v b (F.t m)) ω0b :=
    by simpa [ω0b, hpb] using F.collision_left m
  have hvb : F.v b (F.t (m + 1)) = postCollisionVelRight r (F.v 0 (F.t m)) (F.v b (F.t m)) ω0b :=
    by simpa [ω0b, hpb] using F.collision_right m
  have hva : F.v a (F.t (m + 1)) = F.v a (F.t m) :=
    F.collision_spectator m a (by rw [hpb]; exact ha.ne') (by rw [hpb]; exact hab)
  have hin_eq : inner ℝ (F.v 0 (F.t m) - F.v b (F.t m)) ω0b =
      inner ℝ W_b (nextDirTwo d ω_b W_b) := by
    rw [hω0b_eq, inner_neg_right, ← inner_neg_left, neg_sub]; rfl
  have hWb'_eq : F.relVel b (m + 1) = nextVelTwo r d ω_b W_b := by
    rw [InelasticThreeSphereFlow.relVel, hvb, hv0, postCollisionVelRight_def,
      postCollisionVelLeft_def, hin_eq, hω0b_eq, nextVelTwo_def]
    dsimp only [W_b, InelasticThreeSphereFlow.relVel]
    ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  have hWa'_eq : F.relVel a (m + 1) = nextVelOne r d W_a ω_b W_b := by
    rw [InelasticThreeSphereFlow.relVel, hva, hv0, postCollisionVelLeft_def, hin_eq, hω0b_eq,
      nextVelOne_def]
    dsimp only [W_a, InelasticThreeSphereFlow.relVel]
    ext k; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨hd_pos, hex_coll.1, hex_coll.2, hτ_eq, hωb'_eq, hWb'_eq, hd'_pos, hnorm_a', hωa'_eq,
    hWa'_eq, fun i ↦ ?_⟩
  have hin_le : |inner ℝ (F.v 0 (F.t m) - F.v b (F.t m)) ω0b| ≤ |F.normalVel b m| := by
    rw [hin_eq, nextDirTwo_def]
    exact abs_inner_freeFlight_dir_le hd_pos hω_b_norm hex_coll.1 hex_coll.2
  have hjb : ‖((1 + r) / 2 * inner ℝ (F.v 0 (F.t m) - F.v b (F.t m)) ω0b) • ω0b‖ ≤
      (1 + r) / 2 * |F.normalVel b m| := by
    rw [norm_smul, hω0b_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 + r) / 2)]
    exact mul_le_mul_of_nonneg_left hin_le (by positivity)
  by_cases hi0 : i = 0
  · subst hi0; rw [hv0, postCollisionVelLeft_def, sub_sub_cancel_left, norm_neg]; exact hjb
  · by_cases hib : i = b
    · subst hib; rw [hvb, postCollisionVelRight_def, add_sub_cancel_left]; exact hjb
    · rw [F.collision_spectator m i (by simpa [hpb] using hi0) (by simpa [hpb] using hib),
        sub_self, norm_zero]
      exact mul_nonneg (by positivity) (abs_nonneg _)

private lemma alternating_step_estimates (F : InelasticThreeSphereFlow dim r τ_star)
    (hr : r ∈ Set.Ioo 0 1) {a b : Fin 3} (ha : (0 : Fin 3) < a) (hb : (0 : Fin 3) < b)
    (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m) (hpa : F.pair m = (0, a))
    (hpb : F.pair (m + 1) = (0, b)) (hpa' : F.pair (m + 2) = (0, a)) :
    let d := ‖F.relPos b m‖ - 1
    zkParam d (F.unitDir b m) (F.relVel b m) < 1 ∧
      inner ℝ (F.unitDir a (m + 1)) (F.unitDir b (m + 1)) < 0 ∧ 0 < F.normalVel b (m + 1) ∧
      |F.normalVel b (m + 1)| ≤ r * |F.normalVel b m| ∧
      |F.normalVel a (m + 1)| ≤
        (1 + r) / 2 * |inner ℝ (F.unitDir a (m + 1)) (F.unitDir b (m + 1))| * |F.normalVel b m| ∧
      |F.normalVel a (m + 1)| ≤ (1 + r) / (2 * r) * F.normalVel b (m + 1) := by
  intro d
  have hηa_nonneg : 0 ≤ F.normalVel a m := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨p, rfl⟩
    exact post_contact_normalVel_nonneg F hr.1.le ha hpa
  have hraw := step_raw_collision F hr.1.le ha hb hab hpa hpb
  have hraw_next := step_raw_collision F hr.1.le hb ha hab.symm hpb hpa'
  let ω_a := F.unitDir a m; let W_a := F.relVel a m
  let ω_b := F.unitDir b m; let W_b := F.relVel b m
  let d' := nextGap d ω_a W_a ω_b W_b; let τ := collisionTime d ω_b W_b
  let ω_a' := F.unitDir a (m + 1); let ω_b' := F.unitDir b (m + 1)
  have hτ_pos : 0 < τ := collisionTime_pos hraw.1 hraw.2.1 hraw.2.2.1
  have hd'_pos : 0 < 1 + d' := by linarith [hraw.2.2.2.2.2.2.1]
  have hηa'_neg : F.normalVel a (m + 1) < 0 := hraw_next.2.1
  have hηa'_eq : F.normalVel a (m + 1) =
      1 / (1 + d') * (F.normalVel a m + τ * ‖W_a‖ ^ 2) -
        (1 + r) / 2 * inner ℝ ω_a' ω_b' * inner ℝ W_b ω_b' := by
    have hWa' : F.relVel a (m + 1) = W_a - ((1 + r) / 2 * inner ℝ W_b ω_b') • ω_b' := by
      rw [hraw.2.2.2.2.2.2.2.2.2.1, nextVelOne_def, ← hraw.2.2.2.2.1]
    have hωa' : ω_a' = (1 / (1 + d')) • (ω_a + τ • W_a) := by
      dsimp only [ω_a']; rw [hraw.2.2.2.2.2.2.2.2.1, nextDirOne_def]
    change inner ℝ (F.relVel a (m + 1)) ω_a' = _
    rw [hWa', inner_sub_left, inner_smul_left, real_inner_comm ω_b' ω_a']
    conv_lhs => enter [1]; rw [hωa', inner_smul_right, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    change (1 / (1 + d')) * (F.normalVel a m + τ * ‖W_a‖ ^ 2) - _ = _; ring
  have hfirst_nonneg : 0 ≤ 1 / (1 + d') * (F.normalVel a m + τ * ‖W_a‖ ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg hηa_nonneg (by positivity))
  have hprod_pos : 0 < (1 + r) / 2 * inner ℝ ω_a' ω_b' * inner ℝ W_b ω_b' := by
    linarith [hηa'_neg, hηa'_eq, hfirst_nonneg]
  have hu'_nonpos : inner ℝ W_b ω_b' ≤ 0 := by
    dsimp only [ω_b']; rw [hraw.2.2.2.2.1, nextDirTwo_def]
    exact inner_freeFlight_dir_nonpos hraw.1 hraw.2.1
  have hu'_ne : inner ℝ W_b ω_b' ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
  have hu'_neg : inner ℝ W_b ω_b' < 0 := lt_of_le_of_ne hu'_nonpos hu'_ne
  have hcos_neg : inner ℝ ω_a' ω_b' < 0 := by
    by_contra hge; push Not at hge
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [hr.1] : 0 ≤ (1 + r) / 2)
      hge) hu'_neg.le]
  have hζ_lt : zkParam d ω_b W_b < 1 := lt_of_le_of_ne hraw.2.2.1 fun heq ↦ hu'_ne (by
    dsimp only [ω_b']; rw [hraw.2.2.2.2.1, nextDirTwo_def, inner_freeFlight_dir_eq_mul_sqrt,
      heq, sub_self, Real.sqrt_zero, mul_zero])
  have hu'_abs_le : -inner ℝ W_b ω_b' ≤ |F.normalVel b m| := by
    have h := abs_inner_freeFlight_dir_le hraw.1 (F.norm_unitDir hb m) hraw.2.1 hraw.2.2.1
    dsimp only [ω_b'] at hu'_neg ⊢
    rw [← nextDirTwo_def, ← hraw.2.2.2.2.1, abs_of_neg hu'_neg] at h; exact h
  have hηb'_eq : F.normalVel b (m + 1) = r * (-inner ℝ W_b ω_b') := by
    rw [InelasticThreeSphereFlow.normalVel, hraw.2.2.2.2.2.1, nextVelTwo_def, ← hraw.2.2.2.2.1]
    change inner ℝ (W_b - ((1 + r) * inner ℝ W_b ω_b') • ω_b') ω_b' = _
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, F.norm_unitDir hb (m + 1)]
    simp only [conj_trivial, one_pow, mul_one]; ring
  have hηb'_pos : 0 < F.normalVel b (m + 1) := by rw [hηb'_eq]; nlinarith [hr.1, hu'_neg]
  have hηa'_abs : |F.normalVel a (m + 1)| ≤
      (1 + r) / 2 * (-inner ℝ ω_a' ω_b') * (-inner ℝ W_b ω_b') := by
    rw [abs_of_neg hηa'_neg]; linarith [hηa'_eq, hfirst_nonneg]
  have hcos_le1 : -inner ℝ ω_a' ω_b' ≤ 1 := by
    have hcs := abs_real_inner_le_norm ω_a' ω_b'
    rwa [F.norm_unitDir ha (m + 1), F.norm_unitDir hb (m + 1), mul_one, abs_of_neg hcos_neg] at hcs
  refine ⟨hζ_lt, hcos_neg, hηb'_pos,
    by rw [abs_of_pos hηb'_pos, hηb'_eq]; nlinarith [hr.1, hu'_abs_le],
    by rw [abs_of_neg hcos_neg]; exact hηa'_abs.trans (mul_le_mul_of_nonneg_left hu'_abs_le
      (mul_nonneg (by linarith [hr.1]) (neg_pos.mpr hcos_neg).le)), ?_⟩
  have h1 : (1 + r) / 2 * (-inner ℝ ω_a' ω_b') * (-inner ℝ W_b ω_b') ≤
      (1 + r) / 2 * (-inner ℝ W_b ω_b') := by nlinarith [hr.1, hu'_neg, hcos_le1]
  have h2 : (1 + r) / 2 * (-inner ℝ W_b ω_b') = (1 + r) / (2 * r) * F.normalVel b (m + 1) := by
    rw [hηb'_eq]; field_simp [hr.1.ne']
  linarith

/-- Outer sphere (`1` for even `k`, `2` for odd `k`) in contact with sphere `0` at tail step `k`. -/
@[expose] def tailActiveSphere (k : ℕ) : Fin 3 := if k % 2 = 0 then 1 else 2
/-- Explicit formula for `tailActiveSphere k`. -/
theorem tailActiveSphere_apply (k : ℕ) : tailActiveSphere k = if k % 2 = 0 then 1 else 2 := rfl

/-- Outer sphere (`2` for even `k`, `1` for odd `k`) colliding next with sphere `0` after `k`. -/
@[expose] def tailNextSphere (k : ℕ) : Fin 3 := if k % 2 = 0 then 2 else 1
/-- Explicit formula for `tailNextSphere k`. -/
theorem tailNextSphere_apply (k : ℕ) : tailNextSphere k = if k % 2 = 0 then 2 else 1 := rfl

private lemma tailSphere_props (k : ℕ) :
    (0 : Fin 3) < tailActiveSphere k ∧ (0 : Fin 3) < tailNextSphere k ∧
      tailActiveSphere k ≠ tailNextSphere k ∧ tailActiveSphere (k + 1) = tailNextSphere k ∧
      tailNextSphere (k + 1) = tailActiveSphere k := by
  dsimp only [tailActiveSphere, tailNextSphere]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
    simp [h, show (k + 1) % 2 = 1 - k % 2 by omega]

private lemma pair_tail_shift {F : InelasticThreeSphereFlow dim r τ_star} {N₀ : ℕ}
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2)) (k : ℕ) :
    F.pair (N₀ + 1 + k) = (0, tailNextSphere k) ∧
      F.pair (N₀ + 2 + k) = (0, tailActiveSphere k) := by
  have heq : ∀ m : ℕ, F.pair (N₀ + m) = (0, if m % 2 = 0 then 1 else 2) := fun m ↦ by
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
      simpa [Nat.mul_mod_right] using (halt j).1
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      rw [show N₀ + (2 * j + 1) = N₀ + 2 * j + 1 by omega]
      simpa [Nat.mul_add_mod] using (halt j).2
  dsimp only [tailActiveSphere, tailNextSphere]; refine ⟨?_, ?_⟩
  · rw [show N₀ + 1 + k = N₀ + (k + 1) by omega, heq]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      simp [h, show (k + 1) % 2 = 1 - k % 2 by omega]
  · rw [show N₀ + 2 + k = N₀ + (k + 2) by omega, heq]; simp [show (k + 2) % 2 = k % 2 by omega]

/-- Collision-frame state at step `N₀ + 2 + k` of an alternating collapse tail. -/
noncomputable def InelasticThreeSphereFlow.tailState
    (F : InelasticThreeSphereFlow dim r τ_star) (N₀ k : ℕ) : CollisionFrameState dim :=
  F.frameState (tailActiveSphere k) (tailNextSphere k)
    (by dsimp only [tailActiveSphere]; split_ifs <;> decide)
    (by dsimp only [tailNextSphere]; split_ifs <;> decide) (N₀ + 2 + k)
theorem InelasticThreeSphereFlow.tailState_def
    (F : InelasticThreeSphereFlow dim r τ_star) (N₀ k : ℕ) :
    F.tailState N₀ k = F.frameState (tailActiveSphere k) (tailNextSphere k)
      (by dsimp only [tailActiveSphere]; split_ifs <;> decide)
      (by dsimp only [tailNextSphere]; split_ifs <;> decide) (N₀ + 2 + k) := by rfl

private lemma tail_pairs_four {F : InelasticThreeSphereFlow dim r τ_star} {N₀ : ℕ}
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2)) (k : ℕ) :
    F.pair (N₀ + 1 + k) = (0, tailNextSphere k) ∧ F.pair (N₀ + 2 + k) = (0, tailActiveSphere k) ∧
      F.pair (N₀ + 2 + k + 1) = (0, tailNextSphere k) ∧
      F.pair (N₀ + 2 + k + 2) = (0, tailActiveSphere k) := by
  have hsp := tailSphere_props k; have hp0 := pair_tail_shift halt k
  have hp1 := (pair_tail_shift halt (k + 1)).2; have hp2 := (pair_tail_shift halt (k + 2)).2
  have ha2 : tailActiveSphere (k + 2) = tailActiveSphere k := by
    dsimp only [tailActiveSphere]; simp [show (k + 2) % 2 = k % 2 by omega]
  exact ⟨hp0.1, hp0.2,
    by simpa [hsp.2.2.2.1, show N₀ + 2 + (k + 1) = N₀ + 2 + k + 1 by omega] using hp1,
    by simpa [ha2, show N₀ + 2 + (k + 2) = N₀ + 2 + k + 2 by omega] using hp2⟩

/-- Every state `F.tailState N₀ k` in the alternating collapse tail is strictly admissible. -/
theorem isAdmissibleCollisionState_tailState {F : InelasticThreeSphereFlow dim r τ_star}
    (hr : r ∈ Set.Ioo 0 1) {N₀ : ℕ}
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2)) (k : ℕ) :
    IsAdmissibleCollisionState (F.tailState N₀ k) := by
  have hsp := tailSphere_props k; have hp := tail_pairs_four halt k
  have hest_prev := alternating_step_estimates F hr hsp.2.1 hsp.1 hsp.2.2.1.symm (m := N₀ + 1 + k)
    (by omega) hp.1 (by simpa [show N₀ + 1 + k + 1 = N₀ + 2 + k by omega] using hp.2.1)
    (by simpa [show N₀ + 1 + k + 2 = N₀ + 2 + k + 1 by omega] using hp.2.2.1)
  have hraw := step_raw_collision F hr.1.le hsp.1 hsp.2.1 hsp.2.2.1 hp.2.1 hp.2.2.1
  have hest_curr := alternating_step_estimates F hr hsp.1 hsp.2.1 hsp.2.2.1 (m := N₀ + 2 + k)
    (by omega) hp.2.1 hp.2.2.1 hp.2.2.2
  have hη₁_pos : 0 < F.normalVel (tailActiveSphere k) (N₀ + 2 + k) := by
    simpa [show N₀ + 1 + k + 1 = N₀ + 2 + k by omega] using hest_prev.2.2.1
  rw [F.normalVel_def] at hη₁_pos; rw [isAdmissibleCollisionState_iff, F.tailState_def]
  exact ⟨hraw.1, hη₁_pos, hraw.2.1, hest_curr.1⟩

/-- Along the alternating tail, `|⟪s.W₂, s.ω₂⟫| ≤ ((1 + r) / (2 * r)) * ⟪s.W₁, s.ω₁⟫`. -/
theorem tailState_inner_two_abs_le {F : InelasticThreeSphereFlow dim r τ_star}
    (hr : r ∈ Set.Ioo 0 1) {N₀ : ℕ}
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2)) (k : ℕ) :
    |inner ℝ (F.tailState N₀ k).W₂ (F.tailState N₀ k).ω₂.1| ≤
      (1 + r) / (2 * r) * inner ℝ (F.tailState N₀ k).W₁ (F.tailState N₀ k).ω₁.1 := by
  have hsp := tailSphere_props k; have hp := tail_pairs_four halt k
  have hest_prev := alternating_step_estimates F hr hsp.2.1 hsp.1 hsp.2.2.1.symm (m := N₀ + 1 + k)
    (by omega) hp.1 (by simpa [show N₀ + 1 + k + 1 = N₀ + 2 + k by omega] using hp.2.1)
    (by simpa [show N₀ + 1 + k + 2 = N₀ + 2 + k + 1 by omega] using hp.2.2.1)
  rw [F.tailState_def, F.frameState_W₁, F.frameState_coe_ω₁, F.frameState_W₂, F.frameState_coe_ω₂,
    ← F.normalVel_def, ← F.normalVel_def]
  simpa [show N₀ + 1 + k + 1 = N₀ + 2 + k by omega] using hest_prev.2.2.2.2.2

/-- One step along the alternating collapse tail updates `tailState` by
`swapParticles ∘ completeCollisionMap` and advances time by `collisionTime`. -/
theorem tailState_succ_eq_swapParticles_completeCollisionMap
    {F : InelasticThreeSphereFlow dim r τ_star} (hr : r ∈ Set.Ioo 0 1) {N₀ : ℕ}
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2)) (k : ℕ) :
    let s := F.tailState N₀ k
    F.t (N₀ + 2 + (k + 1)) - F.t (N₀ + 2 + k) = collisionTime s.d s.ω₂.1 s.W₂ ∧
      F.tailState N₀ (k + 1) = swapParticles (completeCollisionMap r s
        (isAdmissibleCollisionState_tailState hr halt k).isWeaklyAdmissible) := by
  intro s
  have hsp := tailSphere_props k; have hp := tail_pairs_four halt k
  have hraw := step_raw_collision F hr.1.le hsp.1 hsp.2.1 hsp.2.2.1 hp.2.1 hp.2.2.1
  have hidx : N₀ + 2 + (k + 1) = N₀ + 2 + k + 1 := by omega
  refine ⟨by dsimp only [s]; rw [hidx, F.tailState_def]; exact hraw.2.2.2.1, ?_⟩
  rw [F.tailState_def]; ext : 1 <;> dsimp only [s]
  · exact Subtype.ext (by rw [F.frameState_coe_ω₁, hsp.2.2.2.1, hidx, swapParticles_ω₁,
      completeCollisionMap_coe_ω₂, F.tailState_def]; exact hraw.2.2.2.2.1)
  · rw [F.frameState_W₁, hsp.2.2.2.1, hidx, swapParticles_W₁, completeCollisionMap_W₂,
      F.tailState_def]; exact hraw.2.2.2.2.2.1
  · rw [F.frameState_d, hsp.2.2.2.2, hidx, swapParticles_d, completeCollisionMap_d,
      F.tailState_def, F.frameState_d, F.frameState_coe_ω₁, F.frameState_W₁, F.frameState_coe_ω₂,
      F.frameState_W₂, hraw.2.2.2.2.2.2.2.1, add_sub_cancel_left]
  · exact Subtype.ext (by rw [F.frameState_coe_ω₂, hsp.2.2.2.2, hidx, swapParticles_ω₂,
      completeCollisionMap_coe_ω₁, F.tailState_def]; exact hraw.2.2.2.2.2.2.2.2.1)
  · rw [F.frameState_W₂, hsp.2.2.2.2, hidx, swapParticles_W₂, completeCollisionMap_W₁,
      F.tailState_def]; exact hraw.2.2.2.2.2.2.2.2.2.1

/-! ### Proposition 1: converging and vanishing collapse quantities -/

/-- Inter-collision time intervals `t (n + 1) - t n` sum to the collapse time `τ_star`. -/
theorem InelasticThreeSphereFlow.hasSum_t_sub (F : InelasticThreeSphereFlow dim r τ_star) :
    HasSum (fun n ↦ F.t (n + 1) - F.t n) τ_star := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ sub_nonneg.mpr (F.t_strictMono (Nat.lt_succ_self n)).le)]
  have hsum : (fun n ↦ ∑ k ∈ Finset.range n, (F.t (k + 1) - F.t k)) = F.t := by
    ext n; rw [Finset.sum_range_sub, F.t_zero, sub_zero]
  rw [hsum]; exact F.t_tendsto

/-- The sequence of inter-collision time intervals `t (n + 1) - t n` is summable. -/
theorem InelasticThreeSphereFlow.summable_t_sub (F : InelasticThreeSphereFlow dim r τ_star) :
    Summable (fun n ↦ F.t (n + 1) - F.t n) := F.hasSum_t_sub.summable

/-- Inter-collision time intervals `t (n + 1) - t n` converge to `0` as `n → ∞`. -/
theorem InelasticThreeSphereFlow.tendsto_t_sub_zero (F : InelasticThreeSphereFlow dim r τ_star) :
    Filter.Tendsto (fun n ↦ F.t (n + 1) - F.t n) Filter.atTop (nhds 0) :=
  F.summable_t_sub.tendsto_atTop_zero

/-- Limiting position `x̄_i` of sphere `i` at collapse time `τ_star` (`0` if non-convergent). -/
noncomputable def InelasticThreeSphereFlow.limPos (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) : EuclideanSpace ℝ (Fin dim) := by
  classical
  exact if h : ∃ p, Filter.Tendsto (fun n ↦ F.x i (F.t n)) Filter.atTop (nhds p)
    then Classical.choose h else 0

/-- Limiting relative vector `x̄_i - x̄_0` at collapse time `τ_star`. -/
noncomputable def InelasticThreeSphereFlow.limDir (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) : EuclideanSpace ℝ (Fin dim) := F.limPos i - F.limPos 0

theorem InelasticThreeSphereFlow.limDir_def (F : InelasticThreeSphereFlow dim r τ_star)
    (i : Fin 3) : F.limDir i = F.limPos i - F.limPos 0 := by rfl

/-- Limiting contact angle `arccos ⟪ω̄₁, ω̄₂⟫` between spheres `1` and `2` relative to `0`. -/
noncomputable def InelasticThreeSphereFlow.limAngle (F : InelasticThreeSphereFlow dim r τ_star) :
    ℝ := Real.arccos (inner ℝ (F.limDir 1) (F.limDir 2))

theorem InelasticThreeSphereFlow.limAngle_def (F : InelasticThreeSphereFlow dim r τ_star) :
    F.limAngle = Real.arccos (inner ℝ (F.limDir 1) (F.limDir 2)) := by rfl

/-- Particle positions converge along `F.t n`, and `limDir 1`, `limDir 2` are unit vectors forming
an obtuse angle `limAngle ∈ [π / 2, π]`. -/
theorem tendsto_pos_and_limDir {F : InelasticThreeSphereFlow dim r τ_star}
    (hF : IsNearlyLinearCollapse F) :
    (∀ i : Fin 3, Filter.Tendsto (fun n ↦ F.x i (F.t n)) Filter.atTop (nhds (F.limPos i))) ∧
    (∀ i : Fin 3, Filter.Tendsto (F.relPos i) Filter.atTop (nhds (F.limDir i))) ∧
    ‖F.limDir 1‖ = 1 ∧ ‖F.limDir 2‖ = 1 ∧
    Filter.Tendsto (F.unitDir 1) Filter.atTop (nhds (F.limDir 1)) ∧
    Filter.Tendsto (F.unitDir 2) Filter.atTop (nhds (F.limDir 2)) ∧
    inner ℝ (F.limDir 1) (F.limDir 2) ≤ 0 ∧ F.limAngle ∈ Set.Icc (Real.pi / 2) Real.pi := by
  classical
  rcases hF with ⟨_, hr, _, N₀, halt⟩
  let Vmax := Real.sqrt (∑ j : Fin 3, ‖F.v j 0‖ ^ 2)
  have hpos_conv : ∀ i : Fin 3,
      Filter.Tendsto (fun n ↦ F.x i (F.t n)) Filter.atTop (nhds (F.limPos i)) := fun i ↦ by
    have hdist_le : ∀ n, dist (F.x i (F.t n)) (F.x i (F.t (n + 1))) ≤
        Vmax * (F.t (n + 1) - F.t n) := fun n ↦ by
      have hff := F.freeFlight_pos n (F.t (n + 1))
        ⟨(F.t_strictMono (Nat.lt_succ_self n)).le, le_rfl⟩ i
      rw [dist_comm, dist_eq_norm, hff, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (F.t_strictMono (Nat.lt_succ_self n)).le), mul_comm]
      exact mul_le_mul_of_nonneg_right (F.norm_vel_at_le hr.1.le hr.2.le i n)
        (sub_nonneg.mpr (F.t_strictMono (Nat.lt_succ_self n)).le)
    have hsum_dist : Summable (fun n ↦ dist (F.x i (F.t n)) (F.x i (F.t (n + 1)))) :=
      Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hdist_le (F.summable_t_sub.mul_left Vmax)
    rcases cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist) with ⟨p, hp⟩
    have hex : ∃ q, Filter.Tendsto (fun n ↦ F.x i (F.t n)) Filter.atTop (nhds q) := ⟨p, hp⟩
    simp only [InelasticThreeSphereFlow.limPos, hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have hrel_conv : ∀ i : Fin 3, Filter.Tendsto (F.relPos i) Filter.atTop (nhds (F.limDir i)) :=
    fun i ↦ by rw [funext (F.relPos_def i), F.limDir_def]; exact (hpos_conv i).sub (hpos_conv 0)
  have hnu : ∀ (i : Fin 3) (idx : ℕ → ℕ),
      Filter.Tendsto idx Filter.atTop Filter.atTop → (∀ k, F.pair (idx k) = (0, i)) →
      ‖F.limDir i‖ = 1 ∧ Filter.Tendsto (F.unitDir i) Filter.atTop (nhds (F.limDir i)) := by
    intro i idx hidx hpair
    have hsub := ((hrel_conv i).norm).comp hidx
    have hconst : (‖F.relPos i ·‖) ∘ idx = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ (F.unitDir_at_contact (hpair k)).1
    rw [hconst] at hsub; have hn : ‖F.limDir i‖ = 1 := tendsto_nhds_unique hsub tendsto_const_nhds
    refine ⟨hn, ?_⟩; rw [funext (F.unitDir_def i)]
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div ((hrel_conv i).norm)
      (by rw [hn]; exact one_ne_zero)).smul (hrel_conv i)
    rwa [hn, div_one, one_smul] at h
  have hnu1 := hnu 1 (fun k ↦ N₀ + 2 * k)
    (Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun _ ha ↦ by omega⟩)
    fun k ↦ (halt k).1
  have hnu2 := hnu 2 (fun k ↦ N₀ + 2 * k + 1)
    (Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun _ ha ↦ by omega⟩)
    fun k ↦ (halt k).2
  have hinner_le : inner ℝ (F.limDir 1) (F.limDir 2) ≤ 0 := by
    have hidx : Filter.Tendsto (fun j : ℕ ↦ N₀ + 2 + 2 * j) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun _ ha ↦ by omega⟩
    refine le_of_tendsto ((hnu1.2.inner hnu2.2).comp hidx) (Filter.Eventually.of_forall fun j ↦ ?_)
    have hest := alternating_step_estimates F hr (a := 2) (b := 1) (by decide) (by decide)
      (by decide) (m := N₀ + 2 * j + 1) (by omega) (halt j).2
      (by simpa [show N₀ + 2 * j + 1 + 1 = N₀ + 2 * (j + 1) by omega] using (halt (j + 1)).1)
      (by simpa [show N₀ + 2 * j + 1 + 2 = N₀ + 2 * (j + 1) + 1 by omega] using (halt (j + 1)).2)
    change inner ℝ (F.unitDir 1 (N₀ + 2 + 2 * j)) (F.unitDir 2 (N₀ + 2 + 2 * j)) ≤ 0
    rw [real_inner_comm, show N₀ + 2 + 2 * j = N₀ + 2 * j + 1 + 1 by omega]; exact hest.2.1.le
  refine ⟨hpos_conv, hrel_conv, hnu1.1, hnu2.1, hnu1.2, hnu2.2, hinner_le, ?_⟩
  rw [InelasticThreeSphereFlow.limAngle_def]
  exact ⟨Real.arccos_zero ▸ Real.arccos_le_arccos hinner_le, Real.arccos_le_pi _⟩

/-- One-step contraction inequality for `max |η₁| |η₂|` along the alternating collapse tail. -/
theorem normalVel_step_contraction {F : InelasticThreeSphereFlow dim r τ_star}
    (hr : r ∈ Set.Ioo 0 1) {N₀ : ℕ}
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2))
    (m : ℕ) (hm : N₀ + 1 ≤ m) :
    max |F.normalVel 1 (m + 1)| |F.normalVel 2 (m + 1)| ≤
      max ((1 + r) / 2 * |inner ℝ (F.unitDir 1 (m + 1)) (F.unitDir 2 (m + 1))|) r *
        max |F.normalVel 1 m| |F.normalVel 2 m| := by
  obtain ⟨k, rfl⟩ : ∃ k, m = N₀ + 1 + k := ⟨m - (N₀ + 1), by omega⟩
  have hp := tail_pairs_four halt k; rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hb0 : tailNextSphere k = 2 := by simp [tailNextSphere, hk]
    have ha0 : tailActiveSphere k = 1 := by simp [tailActiveSphere, hk]
    have hest := alternating_step_estimates F hr (a := 2) (b := 1) (by decide) (by decide)
      (by decide) (by omega) (hb0 ▸ hp.1)
      (by simpa [ha0, show N₀ + 1 + k + 1 = N₀ + 2 + k by omega] using hp.2.1)
      (by simpa [hb0, show N₀ + 1 + k + 2 = N₀ + 2 + k + 1 by omega] using hp.2.2.1)
    have h2 : |F.normalVel 2 (N₀ + 1 + k + 1)| ≤
        (1 + r) / 2 * |inner ℝ (F.unitDir 1 (N₀ + 1 + k + 1)) (F.unitDir 2 (N₀ + 1 + k + 1))| *
          |F.normalVel 1 (N₀ + 1 + k)| := by
      rw [real_inner_comm (F.unitDir 2 _) (F.unitDir 1 _)]; exact hest.2.2.2.2.1
    exact max_le (hest.2.2.2.1.trans (mul_le_mul (le_max_right _ _) (le_max_left _ _)
        (abs_nonneg _) (le_trans hr.1.le (le_max_right _ _))))
      (h2.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (abs_nonneg _) (le_trans hr.1.le (le_max_right _ _))))
  · have hb0 : tailNextSphere k = 1 := by simp [tailNextSphere, hk]
    have ha0 : tailActiveSphere k = 2 := by simp [tailActiveSphere, hk]
    have hest := alternating_step_estimates F hr (a := 1) (b := 2) (by decide) (by decide)
      (by decide) (by omega) (hb0 ▸ hp.1)
      (by simpa [ha0, show N₀ + 1 + k + 1 = N₀ + 2 + k by omega] using hp.2.1)
      (by simpa [hb0, show N₀ + 1 + k + 2 = N₀ + 2 + k + 1 by omega] using hp.2.2.1)
    exact max_le (hest.2.2.2.2.1.trans (mul_le_mul (le_max_left _ _) (le_max_right _ _)
        (abs_nonneg _) (le_trans hr.1.le (le_max_right _ _))))
      (hest.2.2.2.1.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
        (abs_nonneg _) (le_trans hr.1.le (le_max_right _ _))))

/-- Velocity jump bound across step `m → m + 1` along the alternating collapse tail. -/
theorem vel_step_norm_le {F : InelasticThreeSphereFlow dim r τ_star} (hr : 0 ≤ r) {N₀ : ℕ}
    (halt : ∀ j : ℕ, F.pair (N₀ + 2 * j) = (0, 1) ∧ F.pair (N₀ + 2 * j + 1) = (0, 2))
    (m : ℕ) (hm : N₀ + 1 ≤ m) (i : Fin 3) :
    ‖F.v i (F.t (m + 1)) - F.v i (F.t m)‖ ≤
      (1 + r) / 2 * (|F.normalVel 1 m| + |F.normalVel 2 m|) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = N₀ + 1 + k := ⟨m - (N₀ + 1), by omega⟩
  have hp0 := pair_tail_shift halt k; have hpos : 0 ≤ (1 + r) / 2 := by linarith
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hb0 : tailNextSphere k = 2 := by simp [tailNextSphere, hk]
    have ha0 : tailActiveSphere k = 1 := by simp [tailActiveSphere, hk]
    rcases step_raw_collision F hr (a := 2) (b := 1) (by decide) (by decide) (by decide)
      (hb0 ▸ hp0.1) (by simpa [ha0, show N₀ + 1 + k + 1 = N₀ + 2 + k by omega] using hp0.2) with
      ⟨_, _, _, _, _, _, _, _, _, _, hjb⟩
    exact (hjb i).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hpos)
  · have hb0 : tailNextSphere k = 1 := by simp [tailNextSphere, hk]
    have ha0 : tailActiveSphere k = 2 := by simp [tailActiveSphere, hk]
    rcases step_raw_collision F hr (a := 1) (b := 2) (by decide) (by decide) (by decide)
      (hb0 ▸ hp0.1) (by simpa [ha0, show N₀ + 1 + k + 1 = N₀ + 2 + k by omega] using hp0.2) with
      ⟨_, _, _, _, _, _, _, _, _, _, hjb⟩
    exact (hjb i).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hpos)

end FlowProperties

end Papers.arxiv_2403_16905
