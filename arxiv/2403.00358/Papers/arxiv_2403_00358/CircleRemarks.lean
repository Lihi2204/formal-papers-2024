module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.Defs
public import Papers.arxiv_2403_00358.GameDefs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2403_00358.EvolutionUniqueness
import Papers.arxiv_2403_00358.ExitTimes
import Papers.arxiv_2403_00358.GameInitialAndConvergence
import Papers.arxiv_2403_00358.MovingCircles
import Papers.arxiv_2403_00358.RadialRecurrence
import Papers.arxiv_2403_00358.SignedDistData

/-!
# Tangential Non-Control and Circle Evolution Remarks

Tangential non-control counterexample under Carol's concentric strategy (Section 2.2) and
radius-threshold shrinking/spreading behavior of circular evolutions under driving force `0 < ν`
(Section 4) in Kuniyasu Misu, *"A game-theoretic approach to the asymptotic behavior of solutions
to an obstacle problem for the mean curvature flow equation"* (`arXiv:2403.00358`), under standard
Lean axioms.

## Main declarations

* `rem_carol_concentric_tangential_counterexample`: explicit counterclockwise tangential move under
  Carol's concentric strategy (`0_main.tex:448-450`).
* `rem_circle_shrink_and_spread`: circle evolution `D0 = Metric.ball 0 R` shrinks to `∅` in finite
  time for `R < ν⁻¹` and spreads to `Set.univ` for `ν⁻¹ < R` (`0_main.tex:822`).

## Source correspondence

* `0_main.tex`:
  - `448–450`: Remark on tangential control (`rem_carol_concentric_tangential_counterexample`).
  - `822`: Remark on shrinking and spreading circles (`rem_circle_shrink_and_spread`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Bornology Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### File-Local Helpers -/

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private lemma ne_univ_of_bounded {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsBounded S) :
    S ≠ Set.univ := fun hu ↦ by
  obtain ⟨R, hR⟩ := hS.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  let w : EuclideanSpace ℝ (Fin 2) := !₂[0, max R 0 + 1]
  have hw : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR (hu ▸ mem_univ w)
  have hsq : ‖w‖ ^ 2 = (max R 0 + 1) ^ 2 := by rw [norm_sq_fin2]; simp [w]
  have hnorm : ‖w‖ = max R 0 + 1 := by nlinarith [norm_nonneg w, le_max_right R 0]
  linarith [le_max_left R 0]

private lemma local_bounded_of_continuous {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (R : ℝ) :
    ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |f y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    ).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy⟩

private lemma local_bounded_pair_of_continuous {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (R : ℝ) :
    ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |f y| ≤ M ∧ |g y| ≤ M := by
  obtain ⟨M₁, hM₁⟩ := local_bounded_of_continuous hf R
  obtain ⟨M₂, hM₂⟩ := local_bounded_of_continuous hg R
  exact ⟨max M₁ M₂, fun y hy ↦
    ⟨(hM₁ y hy).trans (le_max_left _ _), (hM₂ y hy).trans (le_max_right _ _)⟩⟩

private lemma paul_pmds_one_step {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ y z z' : EuclideanSpace ℝ (Fin 2),
      ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) (b : Fin 1 → Bool),
        IsPaulConcentric y z v w → ‖z' - z‖ ≤ (ν ^ 2 * δ / (2 * (1 + ν * δ))) * ε ^ 2 →
        y ∈ Metric.closedBall z (ν⁻¹ + δ) →
        y + playerStep ε ν v w b ∈ Metric.closedBall z' (ν⁻¹ + δ) := by
  obtain ⟨ε₀, hε₀, hpmds⟩ := lem_pmds_part2 hν hδ
  refine ⟨ε₀, hε₀, fun ε hε y z z' v w b hp hzz' hy ↦ ?_⟩
  let z_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then z else z'
  let x_seq : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec y fun m prev ↦ prev + playerStep ε ν
    (if m = 0 then v else Classical.choose (exists_isPaulConcentric (by decide) prev z'))
    (if m = 0 then w else
      Classical.choose (Classical.choose_spec (exists_isPaulConcentric (by decide) prev z'))) b
  let v_seq : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun m ↦
    if m = 0 then v else Classical.choose (exists_isPaulConcentric (by decide) (x_seq m) z')
  let w_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then w else
    Classical.choose (Classical.choose_spec (exists_isPaulConcentric (by decide) (x_seq m) z'))
  have hpaul : IsPushMovingCirclePaul x_seq z_seq v_seq w_seq
      ((ν ^ 2 * δ / (2 * (1 + ν * δ))) * ε ^ 2) := by
    rw [isPushMovingCirclePaul_def]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩ <;> rcases m with _ | m
    · simpa [z_seq] using hzz'
    · simp only [z_seq, Nat.succ_ne_zero, ↓reduceIte, sub_self, norm_zero]; positivity
    · simpa [x_seq, z_seq, v_seq, w_seq] using hp
    · simpa [z_seq, v_seq, w_seq] using Classical.choose_spec
        (Classical.choose_spec (exists_isPaulConcentric (by decide) (x_seq (m + 1)) z'))
  simpa [x_seq, z_seq, v_seq, w_seq] using hpmds ε hε x_seq z_seq v_seq w_seq (fun _ ↦ b)
    (fun _ ↦ rfl) hpaul (by simpa [x_seq, z_seq] using hy) 1

private lemma gameValueRounds_le_of_carol_bounded {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (hd : 1 ≤ d) {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {ε c : ℝ} (N : ℕ) (S : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hS0 : ∀ x ∈ S 0, u0 x ≤ c)
    (hS_step : ∀ k < N, ∀ x ∈ S (k + 1), ψMinus x ≤ c ∧
      (ψPlus x ≤ c ∨ ∀ (v : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
        (w : EuclideanSpace ℝ (Fin d)), Orthonormal ℝ v → ‖w‖ = 1 →
        ∃ b : Fin (d - 1) → Bool, x + playerStep ε ν v w b ∈ S k)) :
    ∀ k ≤ N, ∀ x ∈ S k, gameValueRounds ν ψMinus ψPlus u0 0 ε k x ≤ c := by
  have : Nonempty (PaulDriftMove d) := by
    obtain ⟨v, w, hpc⟩ := exists_isPaulConcentric hd
      (0 : EuclideanSpace ℝ (Fin d)) 0
    have hpc_d := (isPaulConcentric_def (0 : EuclideanSpace ℝ (Fin d)) 0 v w).mp hpc
    exact ⟨⟨(v, w), hpc_d.1, hpc_d.2.1⟩⟩
  intro k hkN
  induction k with
  | zero => intro x hx; rw [gameValueRounds_zero]; exact hS0 x hx
  | succ k ih =>
    intro x hx
    rw [gameValueRounds_succ, bellmanStep_def, ite_eq_left_iff.mpr (fun h ↦ (h hν).elim)]
    obtain ⟨hm, hrest⟩ := hS_step k hkN x hx
    refine max_le hm ?_
    rcases hrest with hp | hreply
    · exact min_le_of_left_le hp
    · refine min_le_of_right_le (ciSup_le fun p ↦ ?_)
      obtain ⟨b, hb⟩ := hreply p.1.1 p.1.2 p.2.1 p.2.2
      refine ciInf_le_of_le (Finite.bddBelow_range _) b ?_
      simpa using ih (Nat.le_of_succ_le hkN) _ hb

/-! ### Tangential Non-Control Remark (`0_main.tex:448-450`) -/

/-- Counterexample showing Carol's concentric strategy cannot enforce clockwise tangential motion
(`0_main.tex:448-450`): at `x₀ = (0, 1)` with `z = 0`, `ν = 0`, Paul's slightly tilted move
`v _ = (cos (-ε²), sin (-ε²))` forces Carol's `0`-concentric choice to be `b _ = false`, yielding
strictly counterclockwise tangential displacement (`0 < ⟪perp2 x₀, step⟫`) while keeping
`1 + 2 * ε² < ‖x₀ + step‖²`. -/
theorem rem_carol_concentric_tangential_counterexample {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[Real.cos (-ε ^ 2), Real.sin (-ε ^ 2)]
    let w : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    Orthonormal ℝ v ∧ ‖w‖ = 1 ∧
      ∀ b : Fin 1 → Bool, IsCarolConcentric x₀ 0 0 ε v w b →
        b = (fun _ ↦ false) ∧
        0 < ⟪perp2 x₀, playerStep ε 0 v w b⟫ ∧
        ‖x₀ + playerStep ε 0 v w b‖ ^ 2 =
          1 + 2 * Real.sqrt 2 * ε * Real.sin (ε ^ 2) + 2 * ε ^ 2 ∧
        1 + 2 * ε ^ 2 < ‖x₀ + playerStep ε 0 v w b‖ ^ 2 := by
  intro x₀ v w
  have hv_norm : ‖v 0‖ = 1 := by
    have hsq : ‖v 0‖ ^ 2 = 1 := by
      rw [norm_sq_fin2]; simp [v, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (v 0)]
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [w]
    nlinarith [norm_nonneg w]
  have hv_ortho : Orthonormal ℝ v := (orthonormal_fin1_iff v).mpr hv_norm
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hε2_lt1 : ε ^ 2 < 1 := by nlinarith [hε.1, hε.2]
  have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin_pos : 0 < Real.sin (ε ^ 2) :=
    Real.sin_pos_of_pos_of_lt_pi hε2_pos (hε2_lt1.trans (by linarith [Real.pi_gt_three]))
  have hcos_pos : 0 < Real.cos (ε ^ 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hε2_lt1.trans hpi2⟩
  refine ⟨hv_ortho, hw_norm, fun b hb ↦ ?_⟩
  have hb0_cond := (isCarolConcentric_def x₀ 0 0 ε v w b).mp hb 0
  rw [zero_mul, zero_smul, add_zero, sub_zero, inner_smul_left, starRingEnd_apply,
    star_trivial] at hb0_cond
  have hin_vx : ⟪v 0, x₀⟫ = -Real.sin (ε ^ 2) := by
    rw [inner_fin2]; simp [v, x₀, Real.sin_neg]
  rw [hin_vx] at hb0_cond
  have hsign : signReal (b 0) = -1 := by
    cases hb0 : b 0
    · simp
    · simp only [hb0, signReal_true, one_mul] at hb0_cond; linarith
  have hb0_false : b 0 = false := by
    cases hb0 : b 0
    · rfl
    · simp only [hb0, signReal_true] at hsign; linarith
  have hb_eq : b = fun _ ↦ false := by
    ext j; fin_cases j; exact hb0_false
  subst hb_eq
  have hstep : playerStep ε 0 v w (fun _ ↦ false) =
      !₂[-Real.sqrt 2 * ε * Real.cos (ε ^ 2), Real.sqrt 2 * ε * Real.sin (ε ^ 2)] := by
    rw [playerStep_def, Fin.sum_univ_one, zero_mul, zero_smul, add_zero]
    ext i; fin_cases i <;> simp [v, Real.cos_neg, Real.sin_neg]
  have hccw : 0 < ⟪perp2 x₀, playerStep ε 0 v w (fun _ ↦ false)⟫ := by
    rw [inner_fin2, perp2_apply_zero, perp2_apply_one, hstep]
    simp only [x₀, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (-1 : ℝ) * (-Real.sqrt 2 * ε * Real.cos (ε ^ 2)) +
        0 * (Real.sqrt 2 * ε * Real.sin (ε ^ 2)) = Real.sqrt 2 * ε * Real.cos (ε ^ 2) by ring]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hε.1) hcos_pos
  have hnorm_eq : ‖x₀ + playerStep ε 0 v w (fun _ ↦ false)‖ ^ 2 =
      1 + 2 * Real.sqrt 2 * ε * Real.sin (ε ^ 2) + 2 * ε ^ 2 := by
    rw [norm_sq_fin2, hstep]
    simp only [x₀, Fin.isValue, PiLp.add_apply, Matrix.cons_val_zero, zero_add, Matrix.cons_val_one]
    have hcs := Real.cos_sq_add_sin_sq (ε ^ 2)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc (-Real.sqrt 2 * ε * Real.cos (ε ^ 2)) ^ 2 +
          (1 + Real.sqrt 2 * ε * Real.sin (ε ^ 2)) ^ 2
        = 1 + 2 * Real.sqrt 2 * ε * Real.sin (ε ^ 2) +
            Real.sqrt 2 ^ 2 * ε ^ 2 * (Real.cos (ε ^ 2) ^ 2 + Real.sin (ε ^ 2) ^ 2) := by ring
      _ = 1 + 2 * Real.sqrt 2 * ε * Real.sin (ε ^ 2) + 2 * ε ^ 2 := by rw [hsq2, hcs, mul_one]
  refine ⟨rfl, hccw, hnorm_eq, ?_⟩
  rw [hnorm_eq]
  have : 0 < 2 * Real.sqrt 2 * ε * Real.sin (ε ^ 2) :=
    mul_pos (mul_pos (by positivity) hε.1) hsin_pos
  linarith

/-! ### Circle Shrink/Spread Remark with Driving Force (`0_main.tex:822`) -/

private lemma T_op_ge_threshold_of_ge {ν ε b : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹) (hnu_ε : ν * ε ^ 2 ≤ b) (hb : b < ν⁻¹)
    {r : ℝ} (hr : b ≤ r) (k : ℕ) : b ≤ (T_op ν (ε ^ 2))^[k] r := by
  have hb_lt : b < ν⁻¹ + ν / 2 * ε ^ 2 := by linarith [show 0 < ν / 2 * ε ^ 2 by positivity]
  have hlo : ν * ε ^ 2 ≤ r := hnu_ε.trans hr
  rcases lt_trichotomy r (ν⁻¹ + ν / 2 * ε ^ 2) with hlt | heq | hgt
  · have hmono := (T_op_iterate_lt_monotone hν hε hlo hlt).2.monotone (Nat.zero_le k)
    exact hr.trans (by simpa using hmono)
  · rw [heq, T_op_iterate_fixed hν ε k]; exact hb_lt.le
  · exact hb_lt.le.trans ((T_op_iterate_gt_antitone hν hε hε_bd hgt).1 k).le

/-- Asymptotic behavior of an open/closed circle evolution `D0 = Metric.ball 0 R` under
`V = -κ + ν` with `ν > 0` (`0_main.tex:822`): if `R < ν⁻¹`, both `D_t` and `E_t` vanish in finite
time; if `ν⁻¹ < R`, both `D_t` and `E_t` eventually contain arbitrarily large balls
`Metric.ball 0 r` and satisfy `liminfSets = limsupSets = Set.univ`. -/
theorem rem_circle_shrink_and_spread {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    {D E : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOpenEvolution ν (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) ∅ Set.univ D)
    (hE : IsClosedEvolution ν (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
      ∅ Set.univ E) :
    (R < ν⁻¹ → (∃ τ > 0, ∀ t ≥ τ, D t = ∅ ∧ E t = ∅) ∧
      liminfSets D = ∅ ∧ limsupSets D = ∅ ∧ liminfSets E = ∅ ∧ limsupSets E = ∅) ∧
    (ν⁻¹ < R → (∀ r > 0, ∃ τ > 0, ∀ t ≥ τ, Metric.ball 0 r ⊆ D t ∧ Metric.ball 0 r ⊆ E t) ∧
      liminfSets D = Set.univ ∧ limsupSets D = Set.univ ∧
      liminfSets E = Set.univ ∧ limsupSets E = Set.univ) := by
  let D0 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R
  have ha : (-1 : ℝ) < 0 := by norm_num
  have hD0_open : IsOpen D0 := Metric.isOpen_ball
  have hD0_bdd : IsBounded D0 := Metric.isBounded_ball
  have hD0_ball : D0 ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (R + 1) :=
    Metric.ball_subset_ball (by linarith)
  set ψMinus : EuclideanSpace ℝ (Fin 2) → ℝ :=
    signedDistPlateau (-1) (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  set ψPlus : EuclideanSpace ℝ (Fin 2) → ℝ := canonicalUpperObs (-1) (R + 1) Set.univ
  set u0 : EuclideanSpace ℝ (Fin 2) → ℝ := signedDistPlateau (-1) D0
  have hu0_eq : ∀ y, u0 y = max (-1) (R - ‖y‖) := signedDistPlateau_ball_zero (by decide) ha hR
  have hψm_eq : ∀ y, ψMinus y = -1 := signedDistPlateau_empty (-1)
  have hψp_eq : ∀ y, ψPlus y = max (2 * (R + 1) + 2) 2 := fun y ↦ by
    dsimp only [ψPlus]; rw [canonicalUpperObs_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hcompat : ∀ y, ψMinus y ≤ u0 y ∧ u0 y ≤ ψPlus y := fun y ↦
    ⟨signedDistPlateau_mono ha (empty_subset _) (ne_univ_of_bounded hD0_bdd) y,
      signedDistPlateau_le_canonicalUpperObs (by decide) ha (by positivity) hD0_ball
        (subset_univ _) y⟩
  have hobs_ext : ∃ R₀ > 0, ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ →
      ψMinus y ≤ -1 ∧ -1 ≤ ψPlus y :=
    ⟨1, one_pos, fun y _ ↦ ⟨(hψm_eq y).le, le_canonicalUpperObs ha (R + 1) Set.univ y⟩⟩
  have hL_m : ∃ C, LipschitzWith C ψMinus := ⟨2, lipschitzWith_signedDistPlateau (-1) ∅⟩
  have hL_p : ∃ C, LipschitzWith C ψPlus :=
    ⟨2, lipschitzWith_canonicalUpperObs (-1) (R + 1) Set.univ⟩
  have hu0_c : Continuous u0 := continuous_signedDistPlateau (-1) D0
  have hu0_p : InitialPlateau (-1) u0 := initialPlateau_signedDistPlateau ha hD0_bdd
  have hDE : ∀ t ≥ 0, D t ⊆ E t :=
    isOpenEvolution_subset_isClosedEvolution hD hE subset_closure Subset.rfl Subset.rfl
  constructor
  · intro hR_lt
    set b : ℝ := (R + ν⁻¹) / 2
    set δ : ℝ := ν⁻¹ - b
    have hb_gt : R < b := by dsimp only [b]; linarith
    have hb_lt : b < ν⁻¹ := by dsimp only [b]; linarith
    have hδ0 : 0 < δ := sub_pos.mpr hb_lt
    have hδ1 : δ ≤ ν⁻¹ := by dsimp only [δ, b]; linarith
    obtain ⟨ε₁, hε₁, M, hM, hexit⟩ := lem_1109 hν hδ0 hδ1
    set ε₀ : ℝ := min (min ε₁ 1) (min (Real.sqrt (b / ν)) (Real.sqrt 2 * ν⁻¹))
    have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ one_pos)
      (lt_min (Real.sqrt_pos.mpr (div_pos (hR.trans hb_gt) hν)) (by positivity))
    set c : ℝ := min (1 / 2 : ℝ) (b - R)
    have hc_pos : 0 < c := lt_min (by norm_num) (sub_pos.mpr hb_gt)
    set τ : ℝ := M + 1
    have hτ_pos : 0 < τ := by positivity
    have hE_empty : ∀ t ≥ τ, E t = ∅ := fun t ht ↦ by
      rw [eq_empty_iff_forall_notMem]
      intro x hxEt
      refine notMem_closedEvolution_of_eventually_gameValue_le (d := 2) (by decide) ν hL_m hL_p
        hu0_c hu0_p hcompat hobs_ext (setOf_nonneg_signedDistPlateau ha hD0_open).symm
        (by rw [show {y | 0 ≤ ψMinus y} = (∅ : Set (EuclideanSpace ℝ (Fin 2))) by
          ext y; simp [hψm_eq]])
        (by rw [setOf_nonneg_canonicalUpperObs ha isOpen_univ, closure_univ])
        hE (hτ_pos.trans_le ht).le (neg_lt_zero.mpr hc_pos) ?_ hxEt
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      have hε_1 : ε < ε₁ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hε_sq : ν * ε ^ 2 ≤ b := by
        have h1 : ε < Real.sqrt (b / ν) :=
          hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : ε ^ 2 ≤ b / ν := by
          nlinarith [Real.sq_sqrt (div_pos (hR.trans hb_gt) hν).le, hε.1]
        calc ν * ε ^ 2 ≤ ν * (b / ν) := mul_le_mul_of_nonneg_left h2 hν.le
          _ = b := mul_div_cancel₀ b hν.ne'
      have hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹ :=
        (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
      have hε2_le : ν ^ 2 * ε ^ 2 ≤ 2 := sq_mul_le_two_of_le hν hε.1.le hε_bd
      set N : ℕ := numRounds t ε
      have hN_pos : 1 ≤ N := numRounds_pos_of_pos (hτ_pos.trans_le ht) hε.1
      have hN_b : b ≤ (T_op ν (ε ^ 2))^[N] ‖x‖ := by
        rcases le_or_gt ‖x‖ b with hxb | hbx
        · by_contra! hlt
          have hsub_fin :
              (Finset.range (N + 1) : Set ℕ) ⊆ {n : ℕ | (T_op ν (ε ^ 2))^[n] ‖x‖ < b} := by
            intro n hn; rw [Finset.mem_coe, Finset.mem_range] at hn
            by_contra hge; rw [Set.mem_ofPred_eq, not_lt] at hge
            have hinv := T_op_ge_threshold_of_ge hν hε.1 hε_bd hε_sq hb_lt hge (N - n)
            rw [← Function.iterate_add_apply, show N - n + n = N by omega] at hinv
            linarith
          have hb_lt_eps : b < ν⁻¹ + ν / 2 * ε ^ 2 :=
            hb_lt.trans (lt_add_of_pos_right _ (mul_pos (half_pos hν) (sq_pos_of_pos hε.1)))
          have hcard : N + 1 ≤ ({n : ℕ | (T_op ν (ε ^ 2))^[n] ‖x‖ < b}).ncard := by
            calc N + 1 = ((Finset.range (N + 1) : Set ℕ)).ncard := by
                  rw [Set.ncard_coe_finset, Finset.card_range]
              _ ≤ _ := Set.ncard_le_ncard hsub_fin (finite_exitSet hν hε.1 ‖x‖ hb_lt_eps)
          have hM_ge := hexit ε ⟨hε.1, hε_1⟩ ‖x‖ ⟨norm_nonneg x, by dsimp only [δ]; linarith⟩
          rw [exitTime_eq_ncard, show ν⁻¹ - δ = b by dsimp only [δ]; ring] at hM_ge
          have hle_M : (N : ℝ) * ε ^ 2 ≤ M := by
            have hnc : (N : ℝ) ≤ ({n : ℕ | (T_op ν (ε ^ 2))^[n] ‖x‖ < b}).ncard := by
              exact_mod_cast (by omega : N ≤ _)
            have : (N : ℝ) * ε ^ 2 ≤ ε ^ 2 * ({n : ℕ | (T_op ν (ε ^ 2))^[n] ‖x‖ < b}).ncard := by
              nlinarith [hnc, sq_nonneg ε]
            linarith
          have hN_t : t ≤ (N : ℝ) * ε ^ 2 := le_numRounds_mul_sq hε.1
          linarith
        · exact T_op_ge_threshold_of_ge hν hε.1 hε_bd hε_sq hb_lt hbx.le N
      let r : ℕ → ℝ := fun n ↦ (T_op ν (ε ^ 2))^[n] ‖x‖
      let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
        if k = N then {x} else {y | r (N - k) ≤ ‖y‖}
      have hS0 : ∀ y ∈ S 0, u0 y ≤ -c := fun y hy ↦ by
        simp only [S, show (0 : ℕ) ≠ N by omega, ↓reduceIte, Nat.sub_zero, Set.mem_ofPred_eq] at hy
        rw [hu0_eq]; exact max_le (by linarith [min_le_left (1 / 2 : ℝ) (b - R)])
          (by linarith [min_le_right (1 / 2 : ℝ) (b - R), hN_b])
      have hS_step : ∀ k < N, ∀ y ∈ S (k + 1), ψMinus y ≤ -c ∧
          (ψPlus y ≤ -c ∨ ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
            Orthonormal ℝ v → ‖w‖ = 1 →
            ∃ b_ch : Fin 1 → Bool, y + playerStep ε ν v w b_ch ∈ S k) :=
        fun k hkN y hy ↦ by
        refine ⟨by rw [hψm_eq]; linarith [min_le_left (1 / 2 : ℝ) (b - R)],
          Or.inr fun v w hv hw ↦ ?_⟩
        obtain ⟨b_ch, hb_ch⟩ := exists_isCarolConcentric y 0 ν ε v w
        have hstep := T_op_le_norm_carolConcentric hε.1.le hν.le hv hw hb_ch
        rw [sub_zero, sub_zero] at hstep
        refine ⟨b_ch, ?_⟩
        simp only [S, show k ≠ N by omega, ↓reduceIte, Set.mem_ofPred_eq]
        by_cases hkn : k + 1 = N
        · have hyx : y = x := by simpa [S, hkn] using hy
          rw [show N - k = 1 by omega, show r 1 = T_op ν (ε ^ 2) ‖x‖ from by simp [r]]
          rw [hyx] at hstep ⊢; exact hstep
        · have hyr : r (N - (k + 1)) ≤ ‖y‖ := by simpa [S, hkn] using hy
          have hlt1 : 1 ≤ N - (k + 1) := by omega
          have hm_ge : ν * ε ^ 2 ≤ r (N - (k + 1)) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N - (k + 1) ≠ 0)
            rw [hm, show r (m + 1) = T_op ν (ε ^ 2) (r m) from by
              simp [r, Function.iterate_succ_apply']]
            exact T_op_ge_mul_of_sq_le hν.le (sq_nonneg ε) hε2_le _
          rw [show N - k = N - (k + 1) + 1 by omega,
            show r (N - (k + 1) + 1) = T_op ν (ε ^ 2) (r (N - (k + 1))) from by
              simp [r, Function.iterate_succ_apply']]
          exact (T_op_mono (sq_nonneg ε) hm_ge hyr).trans hstep
      rw [gameValue_def]
      exact gameValueRounds_le_of_carol_bounded hν.le (by decide) N S hS0 hS_step N le_rfl x
        (by simp [S])
    have hD_empty : ∀ t ≥ τ, D t = ∅ := fun t ht ↦
      eq_empty_of_subset_empty ((hDE t (hτ_pos.trans_le ht).le).trans (hE_empty t ht).subset)
    have hE_sup : limsupSets E = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      rw [limsupSets_def, mem_iInter₂] at hx
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hx τ hτ_pos)
      exact (hE_empty t ht.le).subset hxt
    have hD_sup : limsupSets D = ∅ := eq_empty_of_subset_empty
      ((limsupSets_mono fun t ht ↦ hDE t ht.le).trans hE_sup.subset)
    refine ⟨⟨τ, hτ_pos, fun t ht ↦ ⟨hD_empty t ht, hE_empty t ht⟩⟩,
      eq_empty_of_subset_empty ((liminfSets_subset_limsupSets D).trans hD_sup.subset), hD_sup,
      eq_empty_of_subset_empty ((liminfSets_subset_limsupSets E).trans hE_sup.subset), hE_sup⟩
  · intro hR_gt
    set δ₂ : ℝ := min ((R - ν⁻¹) / 2) 1
    have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) one_pos
    have hδ₂_lt : ν⁻¹ + δ₂ < R := by linarith [min_le_left ((R - ν⁻¹) / 2) 1]
    set c : ℝ := min 1 ((R - ν⁻¹) / 2)
    have hc_pos : 0 < c := lt_min one_pos (by linarith)
    set rate : ℝ := ν ^ 2 * δ₂ / (2 * (1 + ν * δ₂))
    have hrate_pos : 0 < rate := by positivity
    obtain ⟨ε_pmds, hε_pmds, hpmds⟩ := paul_pmds_one_step hν hδ₂_pos
    have hball_sub : ∀ r > 0, ∃ τ > 0, ∀ t ≥ τ,
        Metric.ball 0 r ⊆ D t ∧ Metric.ball 0 r ⊆ E t := fun r hr ↦ by
      set τ : ℝ := (r + 1) / rate + 1
      have hτ_pos : 0 < τ := by positivity
      refine ⟨τ, hτ_pos, fun t ht ↦ ?_⟩
      have hball_D : Metric.ball 0 r ⊆ D t := fun x hx_ball ↦ by
        have hx_norm : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
        refine mem_openEvolution_of_eventually_gameValue_ge (d := 2) (by decide) ν hL_m hL_p
          hu0_c hu0_p hcompat hobs_ext (setOf_pos_signedDistPlateau ha hD0_open).symm
          (by rw [show {y | 0 < ψMinus y} = (∅ : Set (EuclideanSpace ℝ (Fin 2))) by
            ext y; simp [hψm_eq]])
          (setOf_pos_canonicalUpperObs ha isOpen_univ).symm hD (hτ_pos.trans_le ht).le hc_pos ?_
        filter_upwards [Ioo_mem_nhdsGT hε_pmds] with ε hε
        set N : ℕ := numRounds t ε
        let dir : EuclideanSpace ℝ (Fin 2) := if x = 0 then 0 else ‖x‖⁻¹ • (-x)
        let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
          x + (min (rate * (n : ℝ) * ε ^ 2) ‖x‖) • dir
        have hz_step : ∀ n : ℕ, ‖z (n + 1) - z n‖ ≤ rate * ε ^ 2 := fun n ↦ by
          dsimp only [z]
          rw [show x + (min (rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2) ‖x‖) • dir -
              (x + (min (rate * (n : ℝ) * ε ^ 2) ‖x‖) • dir) =
              (min (rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2) ‖x‖ -
                min (rate * (n : ℝ) * ε ^ 2) ‖x‖) • dir by module]
          have hdir_le : ‖dir‖ ≤ 1 := by
            dsimp only [dir]; split_ifs with hx0
            · simp
            · rw [norm_smul, norm_neg, norm_inv, norm_norm,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
          have hinc : rate * (n : ℝ) * ε ^ 2 ≤ rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2 := by
            have h1 : rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2 - rate * (n : ℝ) * ε ^ 2 = rate * ε ^ 2 := by
              push_cast; ring
            linarith [show 0 ≤ rate * ε ^ 2 by positivity]
          have hdiff : min (rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2) ‖x‖ -
              min (rate * (n : ℝ) * ε ^ 2) ‖x‖ ≤ rate * ε ^ 2 := by
            rcases le_total (rate * (n : ℝ) * ε ^ 2) ‖x‖ with hle | hge
            · rw [min_eq_left hle]
              linarith [min_le_left (rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2) ‖x‖,
                show rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2 - rate * (n : ℝ) * ε ^ 2 = rate * ε ^ 2 by
                  push_cast; ring]
            · rw [min_eq_right hge, min_eq_right (hge.trans hinc), sub_self]; positivity
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (min_le_min_right _ hinc))]
          exact (mul_le_mul hdiff hdir_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
        have hz_N : z N = 0 := by
          have hN_ge : ‖x‖ ≤ rate * (N : ℝ) * ε ^ 2 := by
            have h1 := le_numRounds_mul_sq (t := t) hε.1
            have h2 : r + 1 < t * rate := by
              have hdiv : (r + 1) / rate * rate = r + 1 := by field_simp [hrate_pos.ne']
              dsimp only [τ] at ht; nlinarith
            nlinarith
          dsimp only [z, dir]; rw [min_eq_right hN_ge]; split_ifs with hx0
          · simp [hx0]
          · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0)]; abel
        let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
          fun k ↦ Metric.closedBall (z (N - k)) (ν⁻¹ + δ₂)
        have hS0 : ∀ y ∈ S 0, c ≤ u0 y := fun y hy ↦ by
          simp only [S, Nat.sub_zero, hz_N, Metric.mem_closedBall, dist_zero_right] at hy
          rw [hu0_eq]; dsimp only [c, δ₂] at hy ⊢
          exact le_max_of_le_right (by
            linarith [min_le_right (1 : ℝ) ((R - ν⁻¹) / 2), min_le_left ((R - ν⁻¹) / 2) (1 : ℝ)])
        have hS_step : ∀ k : ℕ, ∀ y ∈ S (k + 1), c ≤ ψMinus y ∨
            (c ≤ ψPlus y ∧ ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
              Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ ∀ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ S k) :=
          fun k y hy ↦ by
          have hc_ψp : c ≤ ψPlus y := by
            rw [hψp_eq]; dsimp only [c]
            linarith [min_le_left (1 : ℝ) ((R - ν⁻¹) / 2), le_max_right (2 * (R + 1) + 2) (2 : ℝ)]
          refine Or.inr ⟨hc_ψp, ?_⟩
          obtain ⟨v, w, hvw⟩ := exists_isPaulConcentric (by decide) y (z (N - (k + 1)))
          have hvw_d := (isPaulConcentric_def y (z (N - (k + 1))) v w).mp hvw
          refine ⟨v, w, hvw_d.1, hvw_d.2.1, fun b ↦ hpmds ε hε y (z (N - (k + 1))) (z (N - k))
            v w b hvw ?_ hy⟩
          rcases le_or_gt (k + 1) N with hkN | hkN
          · rw [show N - k = N - (k + 1) + 1 by omega]; exact hz_step _
          · rw [show N - (k + 1) = 0 by omega, show N - k = 0 by omega, sub_self, norm_zero]
            positivity
        rw [gameValue_def]
        exact le_gameValueRounds_of_paul_invariant hν.le (by decide)
          (local_bounded_pair_of_continuous (continuous_signedDistPlateau (-1) ∅)
            (lipschitzWith_canonicalUpperObs (-1) (R + 1) Set.univ).continuous)
          (local_bounded_of_continuous hu0_c) hε.1.le S hS0 hS_step N x
          (by simp only [S, Nat.sub_self, z, Nat.cast_zero, mul_zero, zero_mul,
                min_eq_left (norm_nonneg x), zero_smul, add_zero, Metric.mem_closedBall, dist_self]
              linarith [inv_pos.mpr hν, hδ₂_pos])
      exact ⟨hball_D, hball_D.trans (hDE t (hτ_pos.trans_le ht).le)⟩
    have hD_inf : liminfSets D = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨τ, hτ, hsub⟩ := hball_sub (‖x‖ + 1) (by positivity)
      rw [liminfSets_def, mem_iUnion₂]
      exact ⟨τ, hτ, mem_iInter₂.mpr fun t ht ↦ (hsub t ht.le).1 (by simp [Metric.mem_ball])⟩
    have hD_sup : limsupSets D = Set.univ :=
      eq_univ_of_univ_subset (hD_inf ▸ liminfSets_subset_limsupSets D)
    have hE_inf : liminfSets E = Set.univ :=
      eq_univ_of_univ_subset (hD_inf ▸ liminfSets_mono fun t ht ↦ hDE t ht.le)
    have hE_sup : limsupSets E = Set.univ :=
      eq_univ_of_univ_subset (hE_inf ▸ liminfSets_subset_limsupSets E)
    exact ⟨hball_sub, hD_inf, hD_sup, hE_inf, hE_sup⟩

end Papers.arxiv_2403_00358
