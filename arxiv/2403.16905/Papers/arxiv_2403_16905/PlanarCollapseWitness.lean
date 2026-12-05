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

public import Papers.arxiv_2403_16905.NearlyLinearCollapse

/-!
# Explicit Collinear and Non-Vanishing Planar Collapse Witnesses

Constructs three-particle $r$-inelastic hard-sphere trajectories in $\mathbb{R}^2$ from iterated
`CollisionFrameState` orbits (`arXiv:2403.16905v1`), proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2403_16905.flowOfIteratedCollisionState`,
  `Papers.arxiv_2403_16905.isNearlyLinearCollapse_flowOfIteratedCollisionState`.
* `Papers.arxiv_2403_16905.exampleNearlyLinearCollapse`,
  `Papers.arxiv_2403_16905.isNearlyLinearCollapse_exampleNearlyLinearCollapse`.
* `Papers.arxiv_2403_16905.planarNonVanishingCollapseFlow`,
  `Papers.arxiv_2403_16905.isNearlyLinearCollapse_planarNonVanishingCollapseFlow`,
  `Papers.arxiv_2403_16905.norm_relVel_planarNonVanishingCollapseFlow_ge`.

## Source correspondence
* Section 2.3 (`Article_formel.tex:317-325`): `flowOfIteratedCollisionState`,
  `exampleNearlyLinearCollapse`.
* Section 2.4 (`Article_formel.tex:431-457`): `planarNonVanishingCollapseFlow`,
  `norm_relVel_planarNonVanishingCollapseFlow_ge`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_16905

section TrajectoryReconstruction

variable {dim : ℕ}

private def actSph (n : ℕ) : Fin 3 := if n % 2 = 0 then 1 else 2
private def nxtSph (n : ℕ) : Fin 3 := if n % 2 = 0 then 2 else 1
private lemma actSph_props (n : ℕ) :
    (0 : Fin 3) < actSph n ∧ (0 : Fin 3) < nxtSph n ∧ actSph n ≠ nxtSph n ∧
      actSph (n + 1) = nxtSph n ∧ nxtSph (n + 1) = actSph n := by
  dsimp only [actSph, nxtSph]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    simp [h, show (n + 1) % 2 = 1 - n % 2 by omega]
private lemma fin3_lt_cases {P : Fin 3 → Fin 3 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2) {p q : Fin 3} (hpq : p < q) : P p q := by
  fin_cases p <;> fin_cases q <;> first | exact h01 | exact h02 | exact h12 | contradiction
private lemma norm_smul_of_unit {c : ℝ} {v : EuclideanSpace ℝ (Fin dim)} (hv : ‖v‖ = 1) :
    ‖c • v‖ = |c| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
private noncomputable def iterCollisionTime (s : ℕ → CollisionFrameState dim) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, collisionTime (s k).d (s k).ω₂.1 (s k).W₂
private noncomputable def iterStepIdx (s : ℕ → CollisionFrameState dim) (u : ℝ) : ℕ := by
  classical exact if h : ∃ n : ℕ, u < iterCollisionTime s (n + 1) then Nat.find h else 0
private noncomputable def iterPosVel (r : ℝ) (s : ℕ → CollisionFrameState dim) :
    ℕ → (Fin 3 → EuclideanSpace ℝ (Fin dim)) × (Fin 3 → EuclideanSpace ℝ (Fin dim))
  | 0 =>
    (fun i ↦ if i = 0 then 0 else if i = 1 then (s 0).ω₁.1 else (1 + (s 0).d) • (s 0).ω₂.1,
     fun i ↦ if i = 0 then 0 else if i = 1 then (s 0).W₁ else (s 0).W₂)
  | n + 1 =>
    let pv := iterPosVel r s n; let τ := collisionTime (s n).d (s n).ω₂.1 (s n).W₂
    let X' : Fin 3 → EuclideanSpace ℝ (Fin dim) := fun i ↦ pv.1 i + τ • pv.2 i
    let b : Fin 3 := nxtSph n; let ω0b := X' 0 - X' b
    (X', fun i ↦ if i = 0 then postCollisionVelLeft r (pv.2 0) (pv.2 b) ω0b
      else if i = b then postCollisionVelRight r (pv.2 0) (pv.2 b) ω0b else pv.2 i)

private lemma one_lt_norm_ext_freeFlight {d δ : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ)
    {ω₁ W₁ ω₂ W₂ : EuclideanSpace ℝ (Fin dim)} (hω₁ : ‖ω₁‖ = 1) (hω₂ : ‖ω₂‖ = 1)
    (hcos : inner ℝ ω₁ ω₂ ≤ -1 / 2) (hδW : δ * (‖W₁‖ + ‖W₂‖) < 1 / 2) :
    1 < ‖(ω₁ + δ • W₁) - ((1 + d) • ω₂ + δ • W₂)‖ := by
  let u := ω₁ - (1 + d) • ω₂; let w := δ • (W₁ - W₂)
  have hu_sq : (3 / 2 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := by
    dsimp only [u]; rw [norm_sub_sq_real, norm_smul_of_unit hω₂, hω₁, sq_abs, inner_smul_right]
    nlinarith [sq_nonneg d]
  have hw_le : ‖w‖ ≤ δ * (‖W₁‖ + ‖W₂‖) := by
    dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (norm_sub_le W₁ W₂) hδ
  have htri : ‖u‖ ≤ ‖u + w‖ + ‖w‖ := by simpa [add_sub_cancel_left] using norm_add_le (u + w) (-w)
  rw [show (ω₁ + δ • W₁) - ((1 + d) • ω₂ + δ • W₂) = u + w by dsimp only [u, w]; module]
  have hu_ge : (3 / 2 : ℝ) ≤ ‖u‖ := by nlinarith [norm_nonneg u]
  linarith

private lemma iterStepIdx_of_mem_Ico {s : ℕ → CollisionFrameState dim}
    (hmono : StrictMono (iterCollisionTime s)) {m : ℕ} {u : ℝ}
    (hu : u ∈ Set.Ico (iterCollisionTime s m) (iterCollisionTime s (m + 1))) :
    iterStepIdx s u = m := by
  classical have hex : ∃ n : ℕ, u < iterCollisionTime s (n + 1) := ⟨m, hu.2⟩
  simp only [iterStepIdx, hex, ↓reduceDIte]
  refine le_antisymm (Nat.find_min' hex hu.2) (not_lt.mp fun hlt ↦ ?_)
  linarith [Nat.find_spec hex, hu.1, hmono.monotone (show Nat.find hex + 1 ≤ m by omega)]

private lemma iterPosVel_rel_inv (r : ℝ) (s : ℕ → CollisionFrameState dim)
    (hs_adm : ∀ n, IsAdmissibleCollisionState (s n))
    (hs_step : ∀ n, s (n + 1) =
      swapParticles (completeCollisionMap r (s n) (hs_adm n).isWeaklyAdmissible)) (n : ℕ) :
    (iterPosVel r s n).1 (actSph n) - (iterPosVel r s n).1 0 = (s n).ω₁.1 ∧
      (iterPosVel r s n).2 (actSph n) - (iterPosVel r s n).2 0 = (s n).W₁ ∧
      (iterPosVel r s n).1 (nxtSph n) - (iterPosVel r s n).1 0 = (1 + (s n).d) • (s n).ω₂.1 ∧
      (iterPosVel r s n).2 (nxtSph n) - (iterPosVel r s n).2 0 = (s n).W₂ := by
  induction n with
  | zero => simp [iterPosVel, actSph, nxtSph]
  | succ n ih =>
    have hsp := actSph_props n
    rcases completeCollisionMap_derivation r (s n) (hs_adm n).isWeaklyAdmissible
      ih.1 ih.2.1 ih.2.2.1 ih.2.2.2 with ⟨hnorm_b', _, _, _, hx₁', hv₁', hx₂', hv₂'⟩
    let τ := collisionTime (s n).d (s n).ω₂.1 (s n).W₂
    let ω0b := ((iterPosVel r s n).1 0 + τ • (iterPosVel r s n).2 0) -
      ((iterPosVel r s n).1 (nxtSph n) + τ • (iterPosVel r s n).2 (nxtSph n))
    have hω0b : (1 / ‖ω0b‖) • ω0b = ω0b := by
      dsimp only [ω0b, τ] at hnorm_b' ⊢; rw [norm_sub_rev, hnorm_b', div_one, one_smul]
    simp only [hsp.2.2.2.1, hsp.2.2.2.2, hs_step n, swapParticles_ω₁, swapParticles_W₁,
      swapParticles_d, swapParticles_ω₂, swapParticles_W₂]
    refine ⟨hx₂', ?_, hx₁', ?_⟩ <;> dsimp only [iterPosVel]
    · simp only [hsp.2.1.ne', ↓reduceIte]; dsimp only [ω0b, τ] at hω0b; rwa [hω0b] at hv₂'
    · simp only [hsp.1.ne', hsp.2.2.1, ↓reduceIte]; dsimp only [ω0b, τ] at hω0b; rwa [hω0b] at hv₁'

/-- Reconstructs a Cartesian three-sphere trajectory on `[0, τ_star)` from any sequence `s` of
strictly admissible collision-frame states evolving under `swapParticles ∘ completeCollisionMap`. -/
noncomputable def flowOfIteratedCollisionState {r τ_star : ℝ} (s : ℕ → CollisionFrameState dim)
    (hs_adm : ∀ n, IsAdmissibleCollisionState (s n))
    (hs_step : ∀ n, s (n + 1) =
      swapParticles (completeCollisionMap r (s n) (hs_adm n).isWeaklyAdmissible))
    (hhas : HasSum (fun n ↦ collisionTime (s n).d (s n).ω₂.1 (s n).W₂) τ_star)
    (hcos : ∀ n, inner ℝ (s n).ω₁.1 (s n).ω₂.1 ≤ -1 / 2)
    (hτW : ∀ n, collisionTime (s n).d (s n).ω₂.1 (s n).W₂ *
      (‖(s n).W₁‖ + ‖(s n).W₂‖) < 1 / 2) : InelasticThreeSphereFlow dim r τ_star := by
  classical
  have hτ_pos : ∀ n, 0 < collisionTime (s n).d (s n).ω₂.1 (s n).W₂ := fun n ↦
    collisionTime_pos (hs_adm n).d_pos (hs_adm n).inner_two_neg
      (hs_adm n).isWeaklyAdmissible.zkParam_le_one
  have hmono : StrictMono (iterCollisionTime s) := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [iterCollisionTime]; rw [Finset.sum_range_succ]; linarith [hτ_pos n]
  have htend := (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ (hτ_pos n).le) τ_star).mp hhas
  have hidx_at : ∀ m, iterStepIdx s (iterCollisionTime s m) = m := fun m ↦
    iterStepIdx_of_mem_Ico hmono ⟨le_rfl, hmono (Nat.lt_succ_self m)⟩
  let x_fn : Fin 3 → ℝ → EuclideanSpace ℝ (Fin dim) := fun i u ↦
    (iterPosVel r s (iterStepIdx s u)).1 i +
      (u - iterCollisionTime s (iterStepIdx s u)) • (iterPosVel r s (iterStepIdx s u)).2 i
  let v_fn : Fin 3 → ℝ → EuclideanSpace ℝ (Fin dim) := fun i u ↦
    (iterPosVel r s (iterStepIdx s u)).2 i
  have hx_at : ∀ m i, x_fn i (iterCollisionTime s m) = (iterPosVel r s m).1 i := fun m i ↦ by
    dsimp only [x_fn]; rw [hidx_at m, sub_self, zero_smul, add_zero]
  have hv_at : ∀ m i, v_fn i (iterCollisionTime s m) = (iterPosVel r s m).2 i := fun m i ↦ by
    dsimp only [v_fn]; rw [hidx_at m]
  have hdiff : ∀ n, iterCollisionTime s (n + 1) - iterCollisionTime s n =
      collisionTime (s n).d (s n).ω₂.1 (s n).W₂ := fun n ↦ by
    dsimp only [iterCollisionTime]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hff_pos : ∀ n u, u ∈ Set.Icc (iterCollisionTime s n) (iterCollisionTime s (n + 1)) →
      ∀ i, x_fn i u = x_fn i (iterCollisionTime s n) +
        (u - iterCollisionTime s n) • v_fn i (iterCollisionTime s n) := by
    intro n u hu i; rw [hx_at n i, hv_at n i]; rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · rw [hx_at (n + 1) i, hdiff n]; rfl
    · dsimp only [x_fn]; rw [iterStepIdx_of_mem_Ico hmono ⟨hu.1, hlt⟩]
  have h12_sep : ∀ n δ, 0 ≤ δ → δ ≤ collisionTime (s n).d (s n).ω₂.1 (s n).W₂ →
      1 < ‖((iterPosVel r s n).1 1 + δ • (iterPosVel r s n).2 1) -
        ((iterPosVel r s n).1 2 + δ • (iterPosVel r s n).2 2)‖ := by
    intro n δ hδ0 hδ1; have hinv := iterPosVel_rel_inv r s hs_adm hs_step n
    have hδW := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδ1 (by positivity)) (hτW n)
    have hex : 1 < ‖((iterPosVel r s n).1 (actSph n) + δ • (iterPosVel r s n).2 (actSph n)) -
        ((iterPosVel r s n).1 (nxtSph n) + δ • (iterPosVel r s n).2 (nxtSph n))‖ := by
      rw [show ((iterPosVel r s n).1 (actSph n) + δ • (iterPosVel r s n).2 (actSph n)) -
          ((iterPosVel r s n).1 (nxtSph n) + δ • (iterPosVel r s n).2 (nxtSph n)) =
          ((s n).ω₁.1 + δ • (s n).W₁) - ((1 + (s n).d) • (s n).ω₂.1 + δ • (s n).W₂) by
        rw [← hinv.1, ← hinv.2.1, ← hinv.2.2.1, ← hinv.2.2.2]; module]
      exact one_lt_norm_ext_freeFlight (hs_adm n).d_pos hδ0 (s n).norm_ω₁ (s n).norm_ω₂ (hcos n) hδW
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · simpa [actSph, nxtSph, hn] using hex
    · rw [norm_sub_rev]; simpa [actSph, nxtSph, hn] using hex
  have hsep_at : ∀ n (p q : Fin 3), p < q → (p, q) ≠ (0, actSph n) →
      1 < ‖x_fn p (iterCollisionTime s n) - x_fn q (iterCollisionTime s n)‖ := by
    intro n p q hpq; have hinv := iterPosVel_rel_inv r s hs_adm hs_step n
    have h0b : 1 < ‖(iterPosVel r s n).1 0 - (iterPosVel r s n).1 (nxtSph n)‖ := by
      rw [norm_sub_rev, hinv.2.2.1, norm_smul_of_unit (s n).norm_ω₂,
        abs_of_pos (by linarith [(hs_adm n).d_pos])]; linarith [(hs_adm n).d_pos]
    refine fin3_lt_cases (P := fun p q ↦ (p, q) ≠ (0, actSph n) →
        1 < ‖x_fn p (iterCollisionTime s n) - x_fn q (iterCollisionTime s n)‖) ?_ ?_ ?_ hpq
    · intro hne; rw [hx_at n 0, hx_at n 1]; rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        [exact (hne (by simp [actSph, hn])).elim; simpa [nxtSph, hn] using h0b]
    · intro hne; rw [hx_at n 0, hx_at n 2]; rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        [simpa [nxtSph, hn] using h0b; exact (hne (by simp [actSph, hn])).elim]
    · intro _; rw [hx_at n 1, hx_at n 2]; simpa using h12_sep n 0 le_rfl (hτ_pos n).le
  have hff_sep : ∀ n u, u ∈ Set.Ioo (iterCollisionTime s n) (iterCollisionTime s (n + 1)) →
      ∀ p q : Fin 3, p < q → 1 < ‖x_fn p u - x_fn q u‖ := by
    intro n u hu p q hpq; have hinv := iterPosVel_rel_inv r s hs_adm hs_step n
    have hder := completeCollisionMap_derivation r (s n) (hs_adm n).isWeaklyAdmissible
      hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2
    let δ := u - iterCollisionTime s n
    have hδ : δ ∈ Set.Ioo 0 (collisionTime (s n).d (s n).ω₂.1 (s n).W₂) :=
      ⟨sub_pos.mpr hu.1, by dsimp only [δ]; linarith [hu.2, hdiff n]⟩
    have h0a : 1 < ‖((iterPosVel r s n).1 0 + δ • (iterPosVel r s n).2 0) -
        ((iterPosVel r s n).1 (actSph n) + δ • (iterPosVel r s n).2 (actSph n))‖ := by
      rw [norm_sub_rev]; exact hder.2.2.1 δ ⟨hδ.1, hδ.2.le⟩
    have h0b : 1 < ‖((iterPosVel r s n).1 0 + δ • (iterPosVel r s n).2 0) -
        ((iterPosVel r s n).1 (nxtSph n) + δ • (iterPosVel r s n).2 (nxtSph n))‖ := by
      rw [norm_sub_rev]; exact hder.2.1 δ hδ
    rw [hff_pos n u ⟨hu.1.le, hu.2.le⟩ p, hff_pos n u ⟨hu.1.le, hu.2.le⟩ q,
      hx_at n p, hx_at n q, hv_at n p, hv_at n q]
    change 1 < ‖((iterPosVel r s n).1 p + δ • (iterPosVel r s n).2 p) -
      ((iterPosVel r s n).1 q + δ • (iterPosVel r s n).2 q)‖
    refine fin3_lt_cases (P := fun p q ↦
      1 < ‖((iterPosVel r s n).1 p + δ • (iterPosVel r s n).2 p) -
        ((iterPosVel r s n).1 q + δ • (iterPosVel r s n).2 q)‖) ?_ ?_
      (h12_sep n δ hδ.1.le hδ.2.le) hpq
    · rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        [simpa [actSph, hn] using h0a; simpa [nxtSph, hn] using h0b]
    · rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        [simpa [nxtSph, hn] using h0b; simpa [actSph, hn] using h0a]
  exact
    { x := x_fn, v := v_fn, t := iterCollisionTime s, pair := fun n ↦ (0, actSph n)
      t_zero := by simp [iterCollisionTime], t_strictMono := hmono, t_tendsto := htend
      pair_lt := fun n ↦ (actSph_props n).1, separated_at := hsep_at, freeFlight_pos := hff_pos
      contact_at := fun n ↦ by
        rw [hx_at n 0, hx_at n (actSph n), norm_sub_rev,
          (iterPosVel_rel_inv r s hs_adm hs_step n).1]; exact (s n).norm_ω₁
      freeFlight_vel := fun n u hu i ↦ by
        rw [hv_at n i]; dsimp only [v_fn]; rw [iterStepIdx_of_mem_Ico hmono hu]
      freeFlight_sep := hff_sep
      collision_left := fun n ↦ by
        rw [hv_at (n + 1), hv_at n, hv_at n, hx_at (n + 1), hx_at (n + 1)]
        simp [iterPosVel, (actSph_props n).2.2.2.1]
      collision_right := fun n ↦ by
        rw [hv_at (n + 1), hv_at n, hv_at n, hx_at (n + 1), hx_at (n + 1)]
        simp [iterPosVel, (actSph_props n).2.2.2.1, (actSph_props n).2.1.ne']
      collision_spectator := fun n k hk0 hkb ↦ by
        rw [hv_at (n + 1), hv_at n]; simp only [(actSph_props n).2.2.2.1] at hkb
        simp [iterPosVel, hk0, hkb] }

/-- Any trajectory constructed by `flowOfIteratedCollisionState` in dimension `2 ≤ dim` for
`r ∈ (0, 1)` satisfies `IsNearlyLinearCollapse` with alternating collision tail from `N₀ = 0`. -/
theorem isNearlyLinearCollapse_flowOfIteratedCollisionState (hdim : 2 ≤ dim)
    {r τ_star : ℝ} (hr : r ∈ Set.Ioo 0 1) (s : ℕ → CollisionFrameState dim)
    (hs_adm : ∀ n, IsAdmissibleCollisionState (s n))
    (hs_step : ∀ n, s (n + 1) =
      swapParticles (completeCollisionMap r (s n) (hs_adm n).isWeaklyAdmissible))
    (hhas : HasSum (fun n ↦ collisionTime (s n).d (s n).ω₂.1 (s n).W₂) τ_star)
    (hcos : ∀ n, inner ℝ (s n).ω₁.1 (s n).ω₂.1 ≤ -1 / 2)
    (hτW : ∀ n, collisionTime (s n).d (s n).ω₂.1 (s n).W₂ *
      (‖(s n).W₁‖ + ‖(s n).W₂‖) < 1 / 2) :
    let F := flowOfIteratedCollisionState s hs_adm hs_step hhas hcos hτW
    IsNearlyLinearCollapse F ∧ (∀ k, F.pair (2 * k) = (0, 1) ∧ F.pair (2 * k + 1) = (0, 2)) ∧
      (∀ n, (n % 2 = 0 → F.relVel 1 n = (s n).W₁ ∧ F.relVel 2 n = (s n).W₂) ∧
        (n % 2 = 1 → F.relVel 2 n = (s n).W₁ ∧ F.relVel 1 n = (s n).W₂)) := by
  intro F
  have hτ_pos : ∀ n, 0 < collisionTime (s n).d (s n).ω₂.1 (s n).W₂ := fun n ↦
    collisionTime_pos (hs_adm n).d_pos (hs_adm n).inner_two_neg
      (hs_adm n).isWeaklyAdmissible.zkParam_le_one
  have hmono : StrictMono (iterCollisionTime s) := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [iterCollisionTime]; rw [Finset.sum_range_succ]; linarith [hτ_pos n]
  have hpairs : ∀ k, F.pair (2 * k) = (0, 1) ∧ F.pair (2 * k + 1) = (0, 2) := fun k ↦ by
    dsimp only [F, flowOfIteratedCollisionState]; simp [actSph, show (2 * k + 1) % 2 = 1 by omega]
  refine ⟨(isNearlyLinearCollapse_iff F).mpr
    ⟨hdim, hr, F.τ_star_pos, 0, fun k ↦ by simpa using hpairs k⟩, hpairs, fun n ↦ ?_⟩
  have hinv := iterPosVel_rel_inv r s hs_adm hs_step n
  have hidx := iterStepIdx_of_mem_Ico hmono ⟨le_rfl, hmono (Nat.lt_succ_self n)⟩
  have hrv : ∀ i : Fin 3, F.relVel i n = (iterPosVel r s n).2 i - (iterPosVel r s n).2 0 :=
    fun i ↦ by rw [F.relVel_def]; dsimp only [F, flowOfIteratedCollisionState]; rw [hidx]
  rw [hrv 1, hrv 2]; refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [show (1 : Fin 3) = actSph n by simp [actSph, h0],
      show (2 : Fin 3) = nxtSph n by simp [nxtSph, h0]]; exact ⟨hinv.2.1, hinv.2.2.2⟩
  · rw [show (2 : Fin 3) = actSph n by simp [actSph, h1],
      show (1 : Fin 3) = nxtSph n by simp [nxtSph, h1]]; exact ⟨hinv.2.1, hinv.2.2.2⟩

end TrajectoryReconstruction

section CollinearWitness

private noncomputable def planarE1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
private noncomputable def planarE2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
private lemma norm_planarE1 : ‖planarE1‖ = 1 := by
  simp [planarE1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
private lemma norm_planarE2 : ‖planarE2‖ = 1 := by
  simp [planarE2, EuclideanSpace.norm_eq, Fin.sum_univ_two]
private lemma inner_planarE1_self : inner ℝ planarE1 planarE1 = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_planarE1, one_pow]
private lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num
private noncomputable def collinearCollapseState (n : ℕ) : CollisionFrameState 2 :=
  { ω₁ := ⟨(-((-1 : ℝ) ^ n)) • planarE1, by
      rw [mem_sphere_zero_iff_norm, norm_smul_of_unit norm_planarE1]; simp [abs_pow]⟩
    W₁ := ((1 / 5 : ℝ) * (1 / 3 : ℝ) ^ n * (-((-1 : ℝ) ^ n))) • planarE1
    d := (1 / 10 : ℝ) * (1 / 5 : ℝ) ^ n
    ω₂ := ⟨((-1 : ℝ) ^ n) • planarE1, by
      rw [mem_sphere_zero_iff_norm, norm_smul_of_unit norm_planarE1]; simp [abs_pow]⟩
    W₂ := (-((1 / 3 : ℝ) ^ n * (-1 : ℝ) ^ n)) • planarE1 }

private lemma collinearCollapseState_eval (n : ℕ) :
    let s0 := collinearCollapseState n
    let d := (1 / 10 : ℝ) * (1 / 5 : ℝ) ^ n; let u := (1 / 3 : ℝ) ^ n
    inner ℝ s0.W₁ s0.ω₁.1 = (1 / 5 : ℝ) * u ∧ inner ℝ s0.W₂ s0.ω₂.1 = -u ∧
      ‖s0.W₁‖ ^ 2 = ((1 / 5 : ℝ) * u) ^ 2 ∧ ‖s0.W₂‖ ^ 2 = u ^ 2 ∧
      1 - zkParam s0.d s0.ω₂.1 s0.W₂ = (1 / (1 + d)) ^ 2 := by
  intro s0 d u; have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hsgn_sq := neg_one_pow_sq n
  have hη₁ : inner ℝ s0.W₁ s0.ω₁.1 = (1 / 5 : ℝ) * u := by
    dsimp only [s0, collinearCollapseState, u]
    rw [inner_smul_left, inner_smul_right, inner_planarE1_self, conj_trivial]
    linear_combination (1 / 5 : ℝ) * u * hsgn_sq
  have hη₂ : inner ℝ s0.W₂ s0.ω₂.1 = -u := by
    dsimp only [s0, collinearCollapseState, u]
    rw [inner_smul_left, inner_smul_right, inner_planarE1_self, conj_trivial]
    linear_combination -u * hsgn_sq
  have hW₁_sq : ‖s0.W₁‖ ^ 2 = ((1 / 5 : ℝ) * u) ^ 2 := by
    dsimp only [s0, collinearCollapseState, u]; rw [norm_smul_of_unit norm_planarE1, sq_abs]
    linear_combination ((1 / 5 : ℝ) * u) ^ 2 * hsgn_sq
  have hW₂_sq : ‖s0.W₂‖ ^ 2 = u ^ 2 := by
    dsimp only [s0, collinearCollapseState, u]; rw [norm_smul_of_unit norm_planarE1, sq_abs]
    linear_combination u ^ 2 * hsgn_sq
  refine ⟨hη₁, hη₂, hW₁_sq, hW₂_sq, ?_⟩; rw [zkParam_def, hW₂_sq, hη₂]
  dsimp only [s0, collinearCollapseState]
  change 1 - d * (2 + d) * u ^ 2 / ((1 + d) ^ 2 * (-u) ^ 2) = (1 / (1 + d)) ^ 2
  field_simp [hu_pos.ne', (by linarith : 1 + d ≠ 0)]; ring

private lemma collinearCollapseState_adm (n : ℕ) :
    IsAdmissibleCollisionState (collinearCollapseState n) := by
  rcases collinearCollapseState_eval n with ⟨hη₁, hη₂, _, _, h1_sub_ζ⟩
  have hd_pos : 0 < (collinearCollapseState n).d := by
    dsimp only [collinearCollapseState]; positivity
  have hu_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
  have hpos : 0 < (1 / (1 + (1 / 10 : ℝ) * (1 / 5 : ℝ) ^ n)) ^ 2 := by positivity
  exact (isAdmissibleCollisionState_iff _).mpr
    ⟨hd_pos, by rw [hη₁]; positivity, by rw [hη₂]; linarith, by linarith⟩

private lemma collinearCollapseState_step (n : ℕ) :
    let s0 := collinearCollapseState n
    collisionTime s0.d s0.ω₂.1 s0.W₂ = (1 / 10 : ℝ) * (3 / 5 : ℝ) ^ n ∧
    collinearCollapseState (n + 1) = swapParticles (completeCollisionMap (1 / 15) s0
      (collinearCollapseState_adm n).isWeaklyAdmissible) ∧
    inner ℝ s0.ω₁.1 s0.ω₂.1 ≤ -1 / 2 ∧
    collisionTime s0.d s0.ω₂.1 s0.W₂ * (‖s0.W₁‖ + ‖s0.W₂‖) < 1 / 2 := by
  intro s0
  let d := (1 / 10 : ℝ) * (1 / 5 : ℝ) ^ n; let u := (1 / 3 : ℝ) ^ n; let sgn := (-1 : ℝ) ^ n
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  rcases collinearCollapseState_eval n with ⟨hη₁, hη₂, hW₁_sq, hW₂_sq, h1_sub_ζ⟩
  have hsqrt : Real.sqrt (1 - zkParam s0.d s0.ω₂.1 s0.W₂) = 1 / (1 + d) := by
    rw [h1_sub_ζ, Real.sqrt_sq (by positivity)]
  have hτ : collisionTime s0.d s0.ω₂.1 s0.W₂ = d / u := by
    rw [collisionTime_def, hη₂, hW₂_sq, hsqrt]; dsimp only [s0, collinearCollapseState]
    change (1 + d) * -(-u) / u ^ 2 * (1 - 1 / (1 + d)) = d / u
    field_simp [hu_pos.ne', (by linarith : 1 + d ≠ 0)]; ring
  have hτ_val : d / u = (1 / 10 : ℝ) * (3 / 5 : ℝ) ^ n := by
    dsimp only [d, u]; rw [mul_div_assoc, ← div_pow]; norm_num
  have hω₂' : nextDirTwo s0.d s0.ω₂.1 s0.W₂ = sgn • planarE1 := by
    rw [nextDirTwo_def, hτ]; dsimp only [s0, collinearCollapseState]
    rw [smul_smul, smul_smul, ← add_smul]; congr 1
    change (1 + d) * sgn + d / u * -(u * sgn) = sgn; field_simp [hu_pos.ne']; ring
  have hd' : nextGap s0.d s0.ω₁.1 s0.W₁ s0.ω₂.1 s0.W₂ = (1 / 5 : ℝ) * d := by
    rw [nextGap_def, hη₁, hW₁_sq, hτ]
    have hsq : 1 + 2 * ((1 / 5 : ℝ) * u) * (d / u) + ((1 / 5 : ℝ) * u) ^ 2 * (d / u) ^ 2 =
        (1 + (1 / 5 : ℝ) * d) ^ 2 := by field_simp [hu_pos.ne']; ring
    rw [hsq, Real.sqrt_sq (by positivity)]; ring
  have hω₁' : nextDirOne s0.d s0.ω₁.1 s0.W₁ s0.ω₂.1 s0.W₂ = (-sgn) • planarE1 := by
    rw [nextDirOne_def, hd', hτ]; dsimp only [s0, collinearCollapseState]
    rw [smul_smul, ← add_smul, smul_smul]; congr 1
    change 1 / (1 + 1 / 5 * d) * (-sgn + d / u * (1 / 5 * u * -sgn)) = -sgn
    field_simp [hu_pos.ne', (by positivity : 1 + (1 / 5 : ℝ) * d ≠ 0)]; ring
  have hcos : inner ℝ s0.ω₁.1 s0.ω₂.1 ≤ -1 / 2 := by
    dsimp only [s0, collinearCollapseState]
    rw [inner_smul_left, inner_smul_right, inner_planarE1_self, conj_trivial]
    linarith [neg_one_pow_sq n]
  have hτW : collisionTime s0.d s0.ω₂.1 s0.W₂ * (‖s0.W₁‖ + ‖s0.W₂‖) < 1 / 2 := by
    rw [hτ.trans hτ_val]
    have hu_le : (1 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (3 / 5 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hw1_nn := norm_nonneg s0.W₁; have hw2_nn := norm_nonneg s0.W₂
    generalize ‖s0.W₁‖ = w1 at hW₁_sq hw1_nn ⊢; generalize ‖s0.W₂‖ = w2 at hW₂_sq hw2_nn ⊢
    have hw1_le : w1 ≤ 1 / 5 := by nlinarith
    have hw2_le : w2 ≤ 1 := by nlinarith
    exact lt_of_le_of_lt (mul_le_mul (by linarith : (1 / 10 : ℝ) * (3 / 5 : ℝ) ^ n ≤ 1 / 10)
      (by linarith : w1 + w2 ≤ 6 / 5) (by positivity) (by norm_num)) (by norm_num)
  refine ⟨hτ.trans hτ_val, ?_, hcos, hτW⟩; ext : 1
  · apply Subtype.ext; simp only [swapParticles_ω₁, completeCollisionMap_coe_ω₂, hω₂']
    dsimp only [collinearCollapseState, sgn]; rw [pow_succ]; congr 1; ring
  · simp only [swapParticles_W₁, completeCollisionMap_W₂, nextVelTwo_def, hω₂']
    rw [show inner ℝ s0.W₂ (sgn • planarE1) = -u from hη₂]
    dsimp only [s0, collinearCollapseState, u, sgn]
    rw [pow_succ, pow_succ, smul_smul, ← sub_smul]; congr 1; ring
  · simp only [swapParticles_d, completeCollisionMap_d, hd']
    dsimp only [collinearCollapseState, d]; rw [pow_succ]; ring
  · apply Subtype.ext; simp only [swapParticles_ω₂, completeCollisionMap_coe_ω₁, hω₁']
    dsimp only [collinearCollapseState, sgn]; rw [pow_succ]; congr 1; ring
  · simp only [swapParticles_W₂, completeCollisionMap_W₁, nextVelOne_def, hω₂']
    rw [show inner ℝ s0.W₂ (sgn • planarE1) = -u from hη₂]
    dsimp only [s0, collinearCollapseState, u, sgn]
    rw [pow_succ, pow_succ, smul_smul, ← sub_smul]; congr 1; ring

private lemma collinearCollapseState_hasSum :
    HasSum (fun n ↦ collisionTime (collinearCollapseState n).d
      (collinearCollapseState n).ω₂.1 (collinearCollapseState n).W₂) (1 / 4) := by
  have heq : (fun n ↦ collisionTime (collinearCollapseState n).d
      (collinearCollapseState n).ω₂.1 (collinearCollapseState n).W₂) =
      fun n ↦ (1 / 10 : ℝ) * (3 / 5 : ℝ) ^ n := funext fun n ↦ (collinearCollapseState_step n).1
  rw [heq, show (1 / 4 : ℝ) = (1 / 10 : ℝ) * (1 - 3 / 5)⁻¹ by norm_num]
  exact (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- Explicit rational self-similar collinear planar three-sphere trajectory at `r = 1 / 15`. -/
noncomputable def exampleNearlyLinearCollapse : InelasticThreeSphereFlow 2 (1 / 15) (1 / 4) :=
  flowOfIteratedCollisionState collinearCollapseState collinearCollapseState_adm
    (fun n ↦ (collinearCollapseState_step n).2.1) collinearCollapseState_hasSum
    (fun n ↦ (collinearCollapseState_step n).2.2.1) (fun n ↦ (collinearCollapseState_step n).2.2.2)

/-- `exampleNearlyLinearCollapse` is a genuine nearly-linear inelastic collapse in `ℝ^2`. -/
theorem isNearlyLinearCollapse_exampleNearlyLinearCollapse :
    IsNearlyLinearCollapse exampleNearlyLinearCollapse :=
  (isNearlyLinearCollapse_flowOfIteratedCollisionState (by decide) (by norm_num)
    collinearCollapseState collinearCollapseState_adm
    (fun n ↦ (collinearCollapseState_step n).2.1) collinearCollapseState_hasSum
    (fun n ↦ (collinearCollapseState_step n).2.2.1)
    (fun n ↦ (collinearCollapseState_step n).2.2.2)).1

end CollinearWitness

section PlanarNonVanishingWitness

private lemma dist_step_le {a b c : EuclideanSpace ℝ (Fin 2)} {x y z : ℝ}
    (h1 : ‖a - b‖ ≤ x) (h2 : ‖b - c‖ ≤ y) (hxy : x + y ≤ z) : ‖a - c‖ ≤ z := by
  have h := norm_add_le (a - b) (b - c); rw [sub_add_sub_cancel] at h; linarith

private lemma norm_vel_bounds_of_tangential {W ω : EuclideanSpace ℝ (Fin 2)} (hω : ‖ω‖ = 1)
    (hin : |inner ℝ W ω| ≤ 1 / 10000) (ht : ‖tangentialPart W ω - planarE2‖ ≤ 1 / 250) :
    (9 / 10 : ℝ) ≤ ‖W‖ ∧ ‖W‖ ≤ 11 / 10 ∧ ‖W‖ ^ 2 ≤ 5 / 4 := by
  have h1 := norm_sub_norm_le planarE2 (planarE2 - tangentialPart W ω)
  have h2 := norm_add_le planarE2 (tangentialPart W ω - planarE2)
  rw [sub_sub_cancel, norm_planarE2, norm_sub_rev] at h1; rw [add_sub_cancel, norm_planarE2] at h2
  have hsq := norm_sq_eq_inner_sq_add_norm_sq_tangentialPart W hω
  have hin_b := abs_le.mp hin; have hnn : 0 ≤ ‖W‖ := norm_nonneg W
  generalize ‖W‖ = nw at *; generalize ‖tangentialPart W ω‖ = nt at *
  generalize inner ℝ W ω = η at *
  have hlo : (9 / 10 : ℝ) ^ 2 ≤ nw ^ 2 := by rw [hsq]; nlinarith [sq_nonneg η]
  have hhi : nw ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by rw [hsq]; nlinarith
  exact ⟨by nlinarith, by nlinarith, by linarith⟩
private lemma cos_bounds_of_drift {ω₁ ω₂ : EuclideanSpace ℝ (Fin 2)}
    (hω₁ : ‖ω₁‖ = 1) (hω₂ : ‖ω₂‖ = 1) {sgn : ℝ}
    (h1 : ‖ω₁ - (-sgn) • planarE1‖ ≤ 1 / 250) (h2 : ‖ω₂ - sgn • planarE1‖ ≤ 1 / 250) :
    (999 / 1000 : ℝ) ≤ -inner ℝ ω₁ ω₂ ∧ -inner ℝ ω₁ ω₂ ≤ 1 := by
  have hsum_le : ‖ω₁ + ω₂‖ ≤ 1 / 125 := by
    rw [show ω₁ + ω₂ = (ω₁ - (-sgn) • planarE1) + (ω₂ - sgn • planarE1) by module]
    linarith [norm_add_le (ω₁ - (-sgn) • planarE1) (ω₂ - sgn • planarE1)]
  have hsq_eq : ‖ω₁ + ω₂‖ ^ 2 = 2 + 2 * inner ℝ ω₁ ω₂ := by rw [norm_add_sq_real, hω₁, hω₂]; ring
  have hnn : 0 ≤ ‖ω₁ + ω₂‖ := norm_nonneg _
  generalize ‖ω₁ + ω₂‖ = ns at *; generalize inner ℝ ω₁ ω₂ = c at *
  have hsq_le : ns ^ 2 ≤ (1 / 125 : ℝ) ^ 2 := pow_le_pow_left₀ hnn hsum_le 2
  exact ⟨by linarith [sq_nonneg ns], by linarith [sq_nonneg ns]⟩
private lemma zkParam_le_thousandth_aux {d u nw2sq : ℝ} (hd0 : 0 < d)
    (hd_le : d ≤ (1 / 10000 : ℝ) * u ^ 2) (hd_tiny : d ≤ 1 / 100000) (hu0 : 0 < u)
    (hw2 : nw2sq ≤ 5 / 4) : d * (2 + d) * nw2sq / ((1 + d) ^ 2 * (-u) ^ 2) ≤ 1 / 1000 := by
  rw [show (-u) ^ 2 = u ^ 2 by ring, div_le_iff₀ (mul_pos (by positivity) (sq_pos_of_pos hu0))]
  have h1 : 1 ≤ (1 + d) ^ 2 := by nlinarith
  have h2 : d * (2 + d) ≤ d * 3 := mul_le_mul_of_nonneg_left (by linarith) hd0.le
  have h3 := (mul_le_mul_of_nonneg_left hw2 (by positivity)).trans
    (mul_le_mul_of_nonneg_right h2 (by norm_num))
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg u))
    (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
private lemma planar_step_scalar_bounds {n : ℕ} {u η₁ d τ d' nw1 w1sq nw2 c sqζ : ℝ}
    (hu0 : 0 < u) (hu_le : u ≤ (1 / 10000 : ℝ) * (3 / 4 : ℝ) ^ n)
    (hη1_lo : (1 / 64 : ℝ) * u ≤ η₁) (hη1_hi : η₁ ≤ (1 / 16 : ℝ) * u)
    (hd0 : 0 < d) (hd_le : d ≤ (1 / 10000 : ℝ) * u ^ 2)
    (hτ0 : 0 < τ) (hτ_le : τ ≤ (1 / 5000 : ℝ) * u)
    (hd'0 : 0 < d') (hd'_quad : d' ≤ η₁ * τ + 1 / 2 * w1sq * τ ^ 2)
    (hnw1 : nw1 ≤ 11 / 10) (hw1_nn : 0 ≤ w1sq) (hw1sq : w1sq ≤ 5 / 4) (hnw2 : nw2 ≤ 11 / 10)
    (hc1 : 999 / 1000 ≤ c) (hc2 : c ≤ 1) (hs1 : 999 / 1000 ≤ sqζ) (hs2 : sqζ ≤ 1) :
    let t2 := 1 / (1 + d') * (η₁ + τ * w1sq); let η1_next := (1 / 64 : ℝ) * (1 + d) * u * sqζ
    let u_next := (65 / 128 : ℝ) * c * (1 + d) * u * sqζ - t2
    d + τ * nw2 ≤ u ∧ τ * nw1 + d' ≤ u ∧ 0 ≤ t2 ∧ t2 ≤ (7 / 100 : ℝ) * u ∧
      0 < u_next ∧ u_next ≤ (1 / 10000 : ℝ) * (3 / 4 : ℝ) ^ (n + 1) ∧
      (1 / 64 : ℝ) * u_next ≤ η1_next ∧ η1_next ≤ (1 / 16 : ℝ) * u_next ∧
      d' ≤ (1 / 10000 : ℝ) * u_next ^ 2 := by
  intro t2 η1_next u_next
  have hu_sm := hu_le.trans
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
  have hη1_nn : 0 ≤ η₁ := by linarith
  have hu_sq : u ^ 2 ≤ u := by rw [sq]; exact mul_le_of_le_one_right hu0.le (by linarith)
  have hd_u := hd_le.trans (mul_le_mul_of_nonneg_left hu_sq (by norm_num))
  have hητ := mul_le_mul hη1_hi hτ_le hτ0.le (by positivity)
  have hwτ_sq := mul_le_mul hw1sq (pow_le_pow_left₀ hτ0.le hτ_le 2) (sq_nonneg τ) (by norm_num)
  have hd'_le : d' ≤ (1 / 70000 : ℝ) * u ^ 2 := by linarith
  have hd'_u := hd'_le.trans (mul_le_mul_of_nonneg_left hu_sq (by norm_num))
  have hinv_le : 1 / (1 + d') ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hτw1_nn := mul_nonneg hτ0.le hw1_nn
  have hτw1 := mul_le_mul hτ_le hw1sq hw1_nn (by positivity)
  have ht2_nn : 0 ≤ t2 := by dsimp only [t2]; exact mul_nonneg (by positivity) (by linarith)
  have ht2_le : t2 ≤ (7 / 100 : ℝ) * u :=
    (mul_le_of_le_one_left (by linarith) hinv_le).trans (by linarith)
  have hp2_lo : (999 / 1000 : ℝ) * u ≤ u * sqζ := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hs1 hu0.le
  have hp2_hi := mul_le_of_le_one_right hu0.le hs2; have hp2_nn : 0 ≤ u * sqζ := by linarith
  have h1p2_lo : u * sqζ ≤ (1 + d) * (u * sqζ) := le_mul_of_one_le_left hp2_nn (by linarith)
  have h1p2_hi := mul_le_mul_of_nonneg_right (show 1 + d ≤ 1001 / 1000 by linarith) hp2_nn
  have hη_eq : η1_next = (1 / 64 : ℝ) * ((1 + d) * (u * sqζ)) := by dsimp only [η1_next]; ring
  have hp1_lo : 999 / 1000 ≤ c * (1 + d) :=
    hc1.trans (le_mul_of_one_le_right (by linarith) (by linarith))
  have hp1_hi : c * (1 + d) ≤ 1001 / 1000 :=
    (mul_le_of_le_one_left (by linarith) hc2).trans (by linarith)
  have hp12_lo := mul_le_mul_of_nonneg_right hp1_lo hp2_nn
  have hp12_hi := mul_le_mul_of_nonneg_right hp1_hi hp2_nn
  have hu_eq : u_next = (65 / 128 : ℝ) * ((c * (1 + d)) * (u * sqζ)) - t2 := by
    dsimp only [u_next]; ring
  have hu_next_lo : (43 / 100 : ℝ) * u ≤ u_next := by linarith
  have hu_next_hi : u_next ≤ (51 / 100 : ℝ) * u := by linarith
  have hu_next_sq := pow_le_pow_left₀ (by positivity) hu_next_lo 2
  have hτnw2 := mul_le_mul_of_nonneg_left hnw2 hτ0.le
  have hτnw1 := mul_le_mul_of_nonneg_left hnw1 hτ0.le
  refine ⟨by linarith, by linarith, ht2_nn, ht2_le, by linarith,
    by rw [pow_succ]; linarith, by linarith, by linarith, by linarith⟩
private lemma planarState_derived {s : CollisionFrameState 2} {sgn : ℝ}
    (hu0 : 0 < -inner ℝ s.W₂ s.ω₂.1) (hu_sm : -inner ℝ s.W₂ s.ω₂.1 ≤ 1 / 10000)
    (hη1_lo : (1 / 64 : ℝ) * (-inner ℝ s.W₂ s.ω₂.1) ≤ inner ℝ s.W₁ s.ω₁.1)
    (hη1_hi : inner ℝ s.W₁ s.ω₁.1 ≤ (1 / 16 : ℝ) * (-inner ℝ s.W₂ s.ω₂.1))
    (hd0 : 0 < s.d) (hd_le : s.d ≤ (1 / 10000 : ℝ) * (-inner ℝ s.W₂ s.ω₂.1) ^ 2)
    (hω1 : ‖s.ω₁.1 - (-sgn) • planarE1‖ ≤ 1 / 250) (hω2 : ‖s.ω₂.1 - sgn • planarE1‖ ≤ 1 / 250)
    (ht1 : ‖tangentialPart s.W₁ s.ω₁.1 - planarE2‖ ≤ 1 / 250)
    (ht2 : ‖tangentialPart s.W₂ s.ω₂.1 - planarE2‖ ≤ 1 / 250) :
    IsAdmissibleCollisionState s ∧ zkParam s.d s.ω₂.1 s.W₂ ≤ 1 / 1000 ∧
      inner ℝ s.ω₁.1 s.ω₂.1 ≤ -1 / 2 ∧
      ((9 / 10 : ℝ) ≤ ‖s.W₁‖ ∧ ‖s.W₁‖ ≤ 11 / 10 ∧ ‖s.W₁‖ ^ 2 ≤ 5 / 4) ∧
      ((9 / 10 : ℝ) ≤ ‖s.W₂‖ ∧ ‖s.W₂‖ ≤ 11 / 10 ∧ ‖s.W₂‖ ^ 2 ≤ 5 / 4) := by
  have hW₁_b := norm_vel_bounds_of_tangential s.norm_ω₁ (abs_le.mpr ⟨by linarith, by linarith⟩) ht1
  have hW₂_b := norm_vel_bounds_of_tangential s.norm_ω₂
    (by rw [← abs_neg, abs_of_pos hu0]; exact hu_sm) ht2
  let u := -inner ℝ s.W₂ s.ω₂.1; change 0 < u at hu0; change u ≤ 1 / 10000 at hu_sm
  change s.d ≤ (1 / 10000 : ℝ) * u ^ 2 at hd_le
  have hu_sq : u ^ 2 ≤ u := by rw [sq]; exact mul_le_of_le_one_right hu0.le (by linarith)
  have hd_u := hd_le.trans (mul_le_mul_of_nonneg_left hu_sq (by norm_num))
  have hζ_le : zkParam s.d s.ω₂.1 s.W₂ ≤ 1 / 1000 := by
    rw [zkParam_def, show inner ℝ s.W₂ s.ω₂.1 = -u by dsimp only [u]; ring]
    exact zkParam_le_thousandth_aux hd0 hd_le (by linarith) hu0 hW₂_b.2.2
  have hadm : IsAdmissibleCollisionState s := (isAdmissibleCollisionState_iff s).mpr
    ⟨hd0, by linarith, show inner ℝ s.W₂ s.ω₂.1 < 0 by dsimp only [u] at hu0; linarith, by linarith⟩
  exact ⟨hadm, hζ_le, by linarith [(cos_bounds_of_drift s.norm_ω₁ s.norm_ω₂ hω1 hω2).1],
    hW₁_b, hW₂_b⟩
private noncomputable def planarNonVanishingState : ℕ → CollisionFrameState 2
  | 0 =>
    { ω₁ := ⟨-planarE1, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_planarE1]⟩
      W₁ := -((1 / 320000 : ℝ) • planarE1) + planarE2, d := (1 / 10000 : ℝ) ^ 3
      ω₂ := ⟨planarE1, by rw [mem_sphere_zero_iff_norm, norm_planarE1]⟩
      W₂ := -((1 / 10000 : ℝ) • planarE1) + planarE2 }
  | n + 1 => by
    classical exact if h : IsAdmissibleCollisionState (planarNonVanishingState n)
      then swapParticles (completeCollisionMap (1 / 64) (planarNonVanishingState n)
        h.isWeaklyAdmissible) else planarNonVanishingState n
private noncomputable def planarDriftAllowance (n : ℕ) : ℝ := (1 / 250 : ℝ) * (1 - (3 / 4 : ℝ) ^ n)
private lemma planarDriftAllowance_le (n : ℕ) : planarDriftAllowance n ≤ 1 / 250 := by
  dsimp only [planarDriftAllowance]; linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n by positivity]
private lemma planarNonVanishingState_invariant (n : ℕ) :
    let s := planarNonVanishingState n; let u := -inner ℝ s.W₂ s.ω₂.1
    let η₁ := inner ℝ s.W₁ s.ω₁.1; let sgn := (-1 : ℝ) ^ n; let D := planarDriftAllowance n
    0 < u ∧ u ≤ (1 / 10000 : ℝ) * (3 / 4 : ℝ) ^ n ∧
      (1 / 64 : ℝ) * u ≤ η₁ ∧ η₁ ≤ (1 / 16 : ℝ) * u ∧
      0 < s.d ∧ s.d ≤ (1 / 10000 : ℝ) * u ^ 2 ∧
      ‖s.ω₁.1 - (-sgn) • planarE1‖ ≤ D ∧ ‖s.ω₂.1 - sgn • planarE1‖ ≤ D ∧
      ‖tangentialPart s.W₁ s.ω₁.1 - planarE2‖ ≤ D ∧
      ‖tangentialPart s.W₂ s.ω₂.1 - planarE2‖ ≤ D := by
  induction n with
  | zero =>
    let v1 := -((1 / 320000 : ℝ) • planarE1) + planarE2
    let v2 := -((1 / 10000 : ℝ) • planarE1) + planarE2
    have hW₁_in : inner ℝ v1 (-planarE1) = 1 / 320000 := by
      simp [v1, planarE1, planarE2, PiLp.inner_apply, Fin.sum_univ_two]
    have hW₂_in : inner ℝ v2 planarE1 = -(1 / 10000) := by
      simp [v2, planarE1, planarE2, PiLp.inner_apply, Fin.sum_univ_two]
    have ht₁ : tangentialPart v1 (-planarE1) = planarE2 := by
      rw [tangentialPart_def, hW₁_in]; dsimp only [v1]; module
    have ht₂ : tangentialPart v2 planarE1 = planarE2 := by
      rw [tangentialPart_def, hW₂_in]; dsimp only [v2]; module
    dsimp only [planarNonVanishingState, planarDriftAllowance]; rw [hW₁_in, hW₂_in, ht₁, ht₂]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
      ?_, ?_⟩ <;> simp
  | succ n ih =>
    rcases ih with ⟨hu_pos, hu_le, hη₁_lo, hη₁_hi, hd_pos, hd_le, hω₁_dr, hω₂_dr, hW₁t_dr, hW₂t_dr⟩
    let s := planarNonVanishingState n; let u := -inner ℝ s.W₂ s.ω₂.1
    let η₁ := inner ℝ s.W₁ s.ω₁.1; let d := s.d; let sgn := (-1 : ℝ) ^ n
    let D := planarDriftAllowance n; have hD_le := planarDriftAllowance_le n
    have hu_small := hu_le.trans
      (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
    rcases planarState_derived hu_pos hu_small hη₁_lo hη₁_hi hd_pos hd_le
      (hω₁_dr.trans hD_le) (hω₂_dr.trans hD_le) (hW₁t_dr.trans hD_le) (hW₂t_dr.trans hD_le) with
      ⟨hadm, hζ_le, _, hW₁_b, hW₂_b⟩
    have hstep_eq : planarNonVanishingState (n + 1) =
        swapParticles (completeCollisionMap (1 / 64) s hadm.isWeaklyAdmissible) := by
      dsimp only [planarNonVanishingState]; exact dite_eq_left_of_eq_true (eq_true hadm)
    let s' := completeCollisionMap (1 / 64) s hadm.isWeaklyAdmissible
    let τ := collisionTime d s.ω₂.1 s.W₂
    have hτ_pos :=
      collisionTime_pos hd_pos hadm.inner_two_neg hadm.isWeaklyAdmissible.zkParam_le_one
    have hτ_le : τ ≤ (1 / 5000 : ℝ) * u :=
      (collisionTime_le_two_mul_d_div hd_pos hadm.inner_two_neg
        hadm.isWeaklyAdmissible.zkParam_le_one).trans
        (by change 2 * d / u ≤ _; rw [div_le_iff₀ hu_pos]; linarith [hd_le])
    have hd'_pos : 0 < s'.d := completeCollisionMap_d_pos (1 / 64) s hadm.isWeaklyAdmissible
    have hd'_quad : s'.d ≤ η₁ * τ + 1 / 2 * ‖s.W₁‖ ^ 2 * τ ^ 2 := by
      rw [show s'.d = nextGap d s.ω₁.1 s.W₁ s.ω₂.1 s.W₂ from
        completeCollisionMap_d (1 / 64) s hadm.isWeaklyAdmissible]
      exact nextGap_le hd_pos (by linarith) hadm.inner_two_neg
        hadm.isWeaklyAdmissible.zkParam_le_one
    have hsqrt_b : (999 / 1000 : ℝ) ≤ Real.sqrt (1 - zkParam d s.ω₂.1 s.W₂) ∧
        Real.sqrt (1 - zkParam d s.ω₂.1 s.W₂) ≤ 1 :=
      ⟨(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith),
        Real.sqrt_le_one.mpr (by linarith [zkParam_nonneg hd_pos.le s.ω₂.1 s.W₂])⟩
    have hd1_pos : 0 < 1 + s'.d := by linarith
    have hinv_le : 1 / (1 + s'.d) ≤ 1 := by rw [div_le_one hd1_pos]; linarith
    have hω₂_raw : ‖s'.ω₂.1 - s.ω₂.1‖ ≤ d + τ * ‖s.W₂‖ := by
      rw [show s'.ω₂.1 - s.ω₂.1 = d • s.ω₂.1 + τ • s.W₂ by
        dsimp only [s']; rw [completeCollisionMap_ω₂_eq]; dsimp only [d, τ]; module]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul_of_unit s.norm_ω₂, norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos,
        abs_of_pos hτ_pos]
    have hω₁_raw : ‖s'.ω₁.1 - s.ω₁.1‖ ≤ τ * ‖s.W₁‖ + s'.d := by
      have heq : s'.ω₁.1 - s.ω₁.1 = (1 / (1 + s'.d)) • (τ • s.W₁ - s'.d • s.ω₁.1) := by
        dsimp only [s', τ, d] at hd1_pos ⊢; rw [completeCollisionMap_ω₁_eq]
        ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        field_simp [hd1_pos.ne']; ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine (mul_le_of_le_one_left (norm_nonneg _) hinv_le).trans ((norm_sub_le _ _).trans ?_)
      rw [norm_smul, norm_smul_of_unit s.norm_ω₁, Real.norm_eq_abs, abs_of_pos hτ_pos,
        abs_of_pos hd'_pos]
    have hsc0 := planar_step_scalar_bounds hu_pos hu_le hη₁_lo hη₁_hi hd_pos hd_le hτ_pos hτ_le
      hd'_pos hd'_quad hW₁_b.2.1 (sq_nonneg _) hW₁_b.2.2 hW₂_b.2.1 (c := 1) (by norm_num) le_rfl
      hsqrt_b.1 hsqrt_b.2
    have hD_succ : D + 10 * u ≤ planarDriftAllowance (n + 1) := by
      dsimp only [D, planarDriftAllowance]
      have hdiff : (1 / 250 : ℝ) * (1 - (3 / 4 : ℝ) ^ (n + 1)) -
          (1 / 250 : ℝ) * (1 - (3 / 4 : ℝ) ^ n) = (1 / 1000 : ℝ) * (3 / 4 : ℝ) ^ n := by
        rw [pow_succ]; ring
      linarith [hu_le]
    have hω₁_next : ‖s'.ω₂.1 - (-((-1 : ℝ) ^ (n + 1))) • planarE1‖ ≤
        planarDriftAllowance (n + 1) := by
      rw [show -((-1 : ℝ) ^ (n + 1)) = sgn by dsimp only [sgn]; rw [pow_succ]; ring]
      exact dist_step_le hω₂_raw hω₂_dr (by linarith [hsc0.1])
    have hω₂_next : ‖s'.ω₁.1 - ((-1 : ℝ) ^ (n + 1)) • planarE1‖ ≤
        planarDriftAllowance (n + 1) := by
      rw [show ((-1 : ℝ) ^ (n + 1)) = -sgn by dsimp only [sgn]; rw [pow_succ]; ring]
      exact dist_step_le hω₁_raw hω₁_dr (by linarith [hsc0.2.1])
    have hcos'_b := cos_bounds_of_drift s'.norm_ω₁ s'.norm_ω₂ (sgn := -((-1 : ℝ) ^ (n + 1)))
      (by rw [neg_neg]; exact hω₂_next.trans (planarDriftAllowance_le (n + 1)))
      (hω₁_next.trans (planarDriftAllowance_le (n + 1)))
    rcases planar_step_scalar_bounds hu_pos hu_le hη₁_lo hη₁_hi hd_pos hd_le hτ_pos hτ_le
      hd'_pos hd'_quad hW₁_b.2.1 (sq_nonneg _) hW₁_b.2.2 hW₂_b.2.1
      hcos'_b.1 hcos'_b.2 hsqrt_b.1 hsqrt_b.2 with
      ⟨_, _, ht2_nn, ht2_le, hun_pos, hun_le, hηn_lo, hηn_hi, hd'_next⟩
    have hη₁_next_eq :=
      inner_completeCollisionMap_W₂_ω₂_eq_mul_sqrt (1 / 64) s hadm.isWeaklyAdmissible
    have hu_next_eq : -inner ℝ s'.W₁ s'.ω₁.1 =
        (65 / 128 : ℝ) * (-inner ℝ s'.ω₁.1 s'.ω₂.1) * (1 + d) * u *
            Real.sqrt (1 - zkParam d s.ω₂.1 s.W₂) -
          1 / (1 + s'.d) * (η₁ + τ * ‖s.W₁‖ ^ 2) := by
      have h := inner_completeCollisionMap_W₁_ω₁ (1 / 64) s hadm.isWeaklyAdmissible
      have hff := inner_freeFlight_dir_eq_mul_sqrt d s.ω₂.1 s.W₂
      rw [inner_freeFlight_dir] at hff; dsimp only [s', u, η₁, d, τ] at h hff ⊢; rw [h, hff]; ring
    have hu_abs : |inner ℝ s.W₂ s.ω₂.1| = u := by rw [← abs_neg]; exact abs_of_pos hu_pos
    have hin2_le : |inner ℝ s.W₂ s'.ω₂.1| ≤ u := by
      dsimp only [s']; rw [completeCollisionMap_ω₂_eq, ← hu_abs]
      exact abs_inner_freeFlight_dir_le hd_pos s.norm_ω₂ hadm.inner_two_neg
        hadm.isWeaklyAdmissible.zkParam_le_one
    have hW₂t_step : ‖tangentialPart s'.W₂ s'.ω₂.1 - tangentialPart s.W₂ s.ω₂.1‖ ≤ 2 * u := by
      rw [show tangentialPart s'.W₂ s'.ω₂.1 - tangentialPart s.W₂ s.ω₂.1 =
          inner ℝ s.W₂ s.ω₂.1 • s.ω₂.1 - inner ℝ s.W₂ s'.ω₂.1 • s'.ω₂.1 by
        dsimp only [s']; rw [tangentialPart_completeCollisionMap_W₂_eq_first, tangentialPart_def]
        abel]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul_of_unit s.norm_ω₂, norm_smul_of_unit s'.norm_ω₂, hu_abs]; linarith
    have hW₁t_step : ‖tangentialPart s'.W₁ s'.ω₁.1 - tangentialPart s.W₁ s.ω₁.1‖ ≤ 3 * u := by
      have hin1_eq : inner ℝ s.W₁ s'.ω₁.1 = 1 / (1 + s'.d) * (η₁ + τ * ‖s.W₁‖ ^ 2) := by
        dsimp only [s', η₁, τ, d]; rw [inner_W₁_completeCollisionMap_ω₁]; ring
      have hvec_le : ‖inner ℝ s'.ω₁.1 s'.ω₂.1 • s'.ω₁.1 - s'.ω₂.1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul_of_unit s'.norm_ω₁, s'.norm_ω₂, abs_of_neg (by linarith [hcos'_b.1])]
        linarith [hcos'_b.2]
      have hprod_le := mul_le_mul hin2_le hvec_le (norm_nonneg _) hu_pos.le
      let pA := inner ℝ s.W₁ s.ω₁.1 • s.ω₁.1 - inner ℝ s.W₁ s'.ω₁.1 • s'.ω₁.1
      let pB := ((65 / 128 : ℝ) * inner ℝ s.W₂ s'.ω₂.1) •
        (inner ℝ s'.ω₁.1 s'.ω₂.1 • s'.ω₁.1 - s'.ω₂.1)
      rw [show tangentialPart s'.W₁ s'.ω₁.1 - tangentialPart s.W₁ s.ω₁.1 = pA + pB by
        dsimp only [s', pA, pB]
        rw [tangentialPart_completeCollisionMap_W₁_eq_first, tangentialPart_def]; norm_num; module]
      have htriA := norm_sub_le (inner ℝ s.W₁ s.ω₁.1 • s.ω₁.1) (inner ℝ s.W₁ s'.ω₁.1 • s'.ω₁.1)
      have htriAB := norm_add_le pA pB
      rw [norm_smul_of_unit s.norm_ω₁, norm_smul_of_unit s'.norm_ω₁,
        abs_of_nonneg (by linarith : 0 ≤ η₁),
        abs_of_nonneg (by rw [hin1_eq]; exact ht2_nn)] at htriA
      have htriB : ‖pB‖ = (65 / 128 : ℝ) * (|inner ℝ s.W₂ s'.ω₂.1| *
          ‖inner ℝ s'.ω₁.1 s'.ω₂.1 • s'.ω₁.1 - s'.ω₂.1‖) := by
        dsimp only [pB]; rw [norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 65 / 128), mul_assoc]
      dsimp only [pA] at htriAB; linarith [htriA, htriAB, htriB, hin1_eq, hη₁_hi, ht2_le, hprod_le]
    simp only [hstep_eq, swapParticles_ω₁, swapParticles_W₁, swapParticles_d, swapParticles_ω₂,
      swapParticles_W₂]; rw [hu_next_eq, hη₁_next_eq]
    exact ⟨hun_pos, hun_le, hηn_lo, hηn_hi, hd'_pos, hd'_next, hω₁_next, hω₂_next,
      dist_step_le hW₂t_step hW₂t_dr (by linarith), dist_step_le hW₁t_step hW₁t_dr (by linarith)⟩

private lemma planarNonVanishingState_derived_all (n : ℕ) :
    let s := planarNonVanishingState n
    IsAdmissibleCollisionState s ∧ zkParam s.d s.ω₂.1 s.W₂ ≤ 1 / 1000 ∧
      inner ℝ s.ω₁.1 s.ω₂.1 ≤ -1 / 2 ∧
      ((9 / 10 : ℝ) ≤ ‖s.W₁‖ ∧ ‖s.W₁‖ ≤ 11 / 10 ∧ ‖s.W₁‖ ^ 2 ≤ 5 / 4) ∧
      ((9 / 10 : ℝ) ≤ ‖s.W₂‖ ∧ ‖s.W₂‖ ≤ 11 / 10 ∧ ‖s.W₂‖ ^ 2 ≤ 5 / 4) := by
  rcases planarNonVanishingState_invariant n with
    ⟨hu_pos, hu_le, hη₁_lo, hη₁_hi, hd_pos, hd_le, hω₁_dr, hω₂_dr, hW₁t_dr, hW₂t_dr⟩
  have hu_sm := hu_le.trans
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
  have hD := planarDriftAllowance_le n
  exact planarState_derived hu_pos hu_sm hη₁_lo hη₁_hi hd_pos hd_le
    (hω₁_dr.trans hD) (hω₂_dr.trans hD) (hW₁t_dr.trans hD) (hW₂t_dr.trans hD)

private lemma planarNonVanishingState_adm (n : ℕ) :
    IsAdmissibleCollisionState (planarNonVanishingState n) :=
  (planarNonVanishingState_derived_all n).1

private lemma planarNonVanishingState_props (n : ℕ) :
    let s0 := planarNonVanishingState n
    planarNonVanishingState (n + 1) = swapParticles (completeCollisionMap (1 / 64) s0
      (planarNonVanishingState_adm n).isWeaklyAdmissible) ∧
    inner ℝ s0.ω₁.1 s0.ω₂.1 ≤ -1 / 2 ∧ (9 / 10 : ℝ) ≤ ‖s0.W₁‖ ∧ (9 / 10 : ℝ) ≤ ‖s0.W₂‖ ∧
    collisionTime s0.d s0.ω₂.1 s0.W₂ ≤ (1 / 50000000 : ℝ) * (3 / 4 : ℝ) ^ n ∧
    collisionTime s0.d s0.ω₂.1 s0.W₂ * (‖s0.W₁‖ + ‖s0.W₂‖) < 1 / 2 := by
  intro s0; rcases planarNonVanishingState_derived_all n with ⟨hadm, _, hcos, hW₁_b, hW₂_b⟩
  rcases planarNonVanishingState_invariant n with ⟨hu_pos, hu_le, _, _, hd_pos, hd_le, _, _, _, _⟩
  let u := -inner ℝ s0.W₂ s0.ω₂.1
  change 0 < u at hu_pos; change u ≤ (1 / 10000 : ℝ) * (3 / 4 : ℝ) ^ n at hu_le
  change s0.d ≤ (1 / 10000 : ℝ) * u ^ 2 at hd_le
  have hτ_pos := collisionTime_pos hd_pos hadm.inner_two_neg hadm.isWeaklyAdmissible.zkParam_le_one
  have hτ_le : collisionTime s0.d s0.ω₂.1 s0.W₂ ≤ (1 / 50000000 : ℝ) * (3 / 4 : ℝ) ^ n :=
    (collisionTime_le_two_mul_d_div hd_pos hadm.inner_two_neg
      hadm.isWeaklyAdmissible.zkParam_le_one).trans
      ((by rw [div_le_iff₀ hu_pos]; linarith [hd_le] :
        2 * s0.d / u ≤ (1 / 5000 : ℝ) * u).trans (by linarith [hu_le]))
  have hτ_const := hτ_le.trans
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
  refine ⟨by dsimp only [planarNonVanishingState]; exact dite_eq_left_of_eq_true (eq_true hadm),
    hcos, hW₁_b.1, hW₂_b.1, hτ_le, ?_⟩
  exact lt_of_le_of_lt (mul_le_mul hτ_const
    (by linarith [hW₁_b.2.1, hW₂_b.2.1] : ‖s0.W₁‖ + ‖s0.W₂‖ ≤ 11 / 5)
    (by positivity) (by norm_num)) (by norm_num)

/-- Collapse time of `planarNonVanishingCollapseFlow`. -/
noncomputable def planarNonVanishingCollapseTime : ℝ :=
  ∑' n, collisionTime (planarNonVanishingState n).d (planarNonVanishingState n).ω₂.1
    (planarNonVanishingState n).W₂

private lemma planarNonVanishingState_hasSum :
    HasSum (fun n ↦ collisionTime (planarNonVanishingState n).d
      (planarNonVanishingState n).ω₂.1 (planarNonVanishingState n).W₂)
      planarNonVanishingCollapseTime :=
  (Summable.of_nonneg_of_le
    (fun n ↦ (collisionTime_pos (planarNonVanishingState_adm n).d_pos
      (planarNonVanishingState_adm n).inner_two_neg
      (planarNonVanishingState_adm n).isWeaklyAdmissible.zkParam_le_one).le)
    (fun n ↦ (planarNonVanishingState_props n).2.2.2.2.1)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).hasSum

/-- Planar three-sphere collapse trajectory at `r = 1 / 64` with non-vanishing tangential speeds. -/
noncomputable def planarNonVanishingCollapseFlow :
    InelasticThreeSphereFlow 2 (1 / 64) planarNonVanishingCollapseTime :=
  flowOfIteratedCollisionState planarNonVanishingState planarNonVanishingState_adm
    (fun n ↦ (planarNonVanishingState_props n).1) planarNonVanishingState_hasSum
    (fun n ↦ (planarNonVanishingState_props n).2.1)
    (fun n ↦ (planarNonVanishingState_props n).2.2.2.2.2)

/-- `planarNonVanishingCollapseFlow` is a genuine nearly-linear inelastic collapse in `ℝ^2`. -/
theorem isNearlyLinearCollapse_planarNonVanishingCollapseFlow :
    IsNearlyLinearCollapse planarNonVanishingCollapseFlow ∧
      ∀ k, planarNonVanishingCollapseFlow.pair (2 * k) = (0, 1) ∧
        planarNonVanishingCollapseFlow.pair (2 * k + 1) = (0, 2) := by
  have h := isNearlyLinearCollapse_flowOfIteratedCollisionState (by decide) (by norm_num)
    planarNonVanishingState planarNonVanishingState_adm
    (fun n ↦ (planarNonVanishingState_props n).1) planarNonVanishingState_hasSum
    (fun n ↦ (planarNonVanishingState_props n).2.1)
    (fun n ↦ (planarNonVanishingState_props n).2.2.2.2.2)
  exact ⟨h.1, h.2.1⟩

/-- Every relative velocity of spheres `1` and `2` along `planarNonVanishingCollapseFlow` has
Euclidean norm at least `9 / 10`. -/
theorem norm_relVel_planarNonVanishingCollapseFlow_ge (n : ℕ) :
    (9 / 10 : ℝ) ≤ ‖planarNonVanishingCollapseFlow.relVel 1 n‖ ∧
      (9 / 10 : ℝ) ≤ ‖planarNonVanishingCollapseFlow.relVel 2 n‖ := by
  have hrel := (isNearlyLinearCollapse_flowOfIteratedCollisionState (by decide) (by norm_num)
    planarNonVanishingState planarNonVanishingState_adm
    (fun k ↦ (planarNonVanishingState_props k).1) planarNonVanishingState_hasSum
    (fun k ↦ (planarNonVanishingState_props k).2.1)
    (fun k ↦ (planarNonVanishingState_props k).2.2.2.2.2)).2.2 n
  have hb := planarNonVanishingState_props n; dsimp only [planarNonVanishingCollapseFlow]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rw [(hrel.1 hn).1, (hrel.1 hn).2]; exact ⟨hb.2.2.1, hb.2.2.2.1⟩
  · rw [(hrel.2 hn).2, (hrel.2 hn).1]; exact ⟨hb.2.2.2.1, hb.2.2.1⟩

end PlanarNonVanishingWitness

end Papers.arxiv_2403_16905
