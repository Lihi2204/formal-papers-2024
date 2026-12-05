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

public import Papers.arxiv_2403_00358.PacmanGame
public import Papers.arxiv_2403_00358.TubeStrategy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Two-Small-Balls Obstacle and Paul's Discrete Game Bound

Two Small Balls obstacle `twoBallsObstacle`, bounded-curvature graph connectivity condition
`CondA2`, and Paul's discrete moving-circle and `Γ`-tube lower game bound
(`twoBalls_paul_gameValue_bound`, `prop:twoBalls`) in Section 4.2 of Kuniyasu Misu, *"A
game-theoretic approach to the asymptotic behavior of solutions to an obstacle problem for the
mean curvature flow equation"* (`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `twoBallsObstacle`, `isOpen_twoBallsObstacle`: union of two open balls of radius `r` centered at
  `(-d_sep, 0)` and `(d_sep, 0)` (`0_main.tex:1144`).
* `CondA2`: bounded-curvature graph connectivity assumption `(A2)` (`0_main.tex:1153`).
* `twoBalls_paul_gameValue_bound`: Paul's discrete lower game bound on
  `interior (nuHull ν (twoBallsObstacle d_sep r))` (`prop:twoBalls`).

## Source correspondence

* `0_main.tex`:
  - `1144–1209`: `(A2)`, `\label{prop:twoBalls}` (discrete game bound).

## Formalization Notes

* Uses `lem_ghose_repaired` (`TubeStrategy.lean`) with endpoint exclusion radius `2 * δ > δ` in
  Case 2 of `prop:twoBalls` (`0_main.tex:1188-1190`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### File-Local Euclidean and Moving-Circle Helpers -/

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_sub_fin2 (u : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ‖u - !₂[a, b]‖ ^ 2 = (u 0 - a) ^ 2 + (u 1 - b) ^ 2 := by rw [norm_sq_fin2]; simp

private lemma norm_sq_vec2_sub_vec2 (a b c d : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d]‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [norm_sq_fin2]; simp

private lemma norm_vec2_zero_left {c : ℝ} (hc : 0 ≤ c) :
    ‖(!₂[0, c] : EuclideanSpace ℝ (Fin 2))‖ = c := by
  have hsq : ‖(!₂[0, c] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = c ^ 2 := by rw [norm_sq_fin2]; simp
  nlinarith [norm_nonneg (!₂[0, c] : EuclideanSpace ℝ (Fin 2))]

private lemma norm_vec2_zero_left_sq {c a : ℝ} (hc : 0 ≤ c) (ha : a ^ 2 = 1) :
    ‖(!₂[0, a * c] : EuclideanSpace ℝ (Fin 2))‖ = c := by
  have hsq : ‖(!₂[0, a * c] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = c ^ 2 := by
    rw [norm_sq_fin2]; simp [mul_pow, ha]
  nlinarith [norm_nonneg (!₂[0, a * c] : EuclideanSpace ℝ (Fin 2))]

private lemma coord_abs_sub_le_norm (u v : EuclideanSpace ℝ (Fin 2)) :
    |u 0 - v 0| ≤ ‖u - v‖ ∧ |u 1 - v 1| ≤ ‖u - v‖ :=
  ⟨by simpa using PiLp.norm_apply_le (u - v) 0, by simpa using PiLp.norm_apply_le (u - v) 1⟩

private lemma ne_univ_of_subset_ball {S : Set (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (h : S ⊆ Metric.ball z R) : S ≠ Set.univ := fun hu ↦ by
  let w : EuclideanSpace ℝ (Fin 2) := z + !₂[0, max R 0 + 1]
  have hw : ‖w - z‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using h (hu ▸ mem_univ w)
  rw [show w - z = !₂[0, max R 0 + 1] by dsimp only [w]; abel,
    norm_vec2_zero_left (by positivity)] at hw
  linarith [le_max_left R 0]

private lemma local_bounded_of_continuous {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (R : ℝ) :
    ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |f y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    ).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy⟩

private lemma local_bounded_pair_of_continuous {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (R : ℝ) :
    ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |f y| ≤ M ∧ |g y| ≤ M := by
  obtain ⟨M₁, hM₁⟩ := local_bounded_of_continuous hf R
  obtain ⟨M₂, hM₂⟩ := local_bounded_of_continuous hg R
  exact ⟨max M₁ M₂, fun y hy ↦
    ⟨(hM₁ y hy).trans (le_max_left _ _), (hM₂ y hy).trans (le_max_right _ _)⟩⟩

private lemma abs_eq_one_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) : |σ| = 1 := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp

private lemma sign_mul_self_eq_abs (a : ℝ) : (if 0 ≤ a then (1 : ℝ) else -1) * a = |a| := by
  split_ifs with h <;> [simp [abs_of_nonneg h]; simp [abs_of_neg (not_le.mp h)]]

private lemma sign_sq_eq_one (a : ℝ) : (if 0 ≤ a then (1 : ℝ) else -1) ^ 2 = 1 := by
  split_ifs <;> norm_num

private lemma ne_zero_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) : σ ≠ 0 :=
  fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hσ; norm_num at hσ

private lemma sq_sub_mul_of_sq_eq_one {σ a b : ℝ} (hσ : σ ^ 2 = 1) :
    (a - σ * b) ^ 2 = (σ * a - b) ^ 2 := by linear_combination (b ^ 2 - a ^ 2) * hσ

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

private lemma vertical_pmds_paul_bound {ν δ₁ δ₂ c σ y_init q_floor : ℝ}
    (hν : 0 < ν) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hc_δ₁ : c ≤ δ₁) (hσ : σ ^ 2 = 1)
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψm_c : Continuous ψMinus) (hψp_c : Continuous ψPlus) (hu0_c : Continuous u0)
    (hψm_u0 : ∀ y, ψMinus y ≤ u0 y) (hc_ψp : ∀ y, c ≤ ψPlus y)
    {Tube Chamber : Set (EuclideanSpace ℝ (Fin 2))} (hTube_u0 : ∀ y ∈ Tube, c ≤ u0 y)
    (hTube_step : ∃ ε_tube > 0, ∀ ε ∈ Ioo 0 ε_tube, ∀ y ∈ Tube, c ≤ ψMinus y ∨
      ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ ∀ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ Tube)
    (hCh_floor : ∀ y ∈ Chamber, q_floor ≤ σ * y 1)
    (hCh_exit : ∀ (y y' : EuclideanSpace ℝ (Fin 2)) (y_c : ℝ),
      y_init ≤ y_c → y ∈ Chamber → ‖y' - !₂[0, -σ * y_c]‖ ≤ ν⁻¹ + δ₂ →
      ‖y' - y‖ ≤ δ₁ → y' ∉ Chamber → y' ∈ Tube ∨ δ₁ < ψMinus y')
    {x : EuclideanSpace ℝ (Fin 2)} (hx_ch : x ∈ Chamber)
    (hx_cb : ‖x - !₂[0, -σ * y_init]‖ ≤ ν⁻¹ + δ₂) :
    ∃ τ > 0, ∃ ε₀ > 0, ∀ t > τ, ∀ ε ∈ Set.Ioo 0 ε₀,
      c ≤ gameValue ν ψMinus ψPlus u0 0 x t ε := by
  obtain ⟨ε_pmds, hε_pmds, hpmds_step⟩ := paul_pmds_one_step hν hδ₂
  obtain ⟨ε_tube, hε_tube, htube⟩ := hTube_step
  set rate : ℝ := ν ^ 2 * δ₂ / (2 * (1 + ν * δ₂)); have hrate_pos : 0 < rate := by positivity
  set span_y : ℝ := max 1 (ν⁻¹ + δ₂ - q_floor - y_init + 1); set τ : ℝ := span_y / rate
  set ε₀ : ℝ := min (min ε_pmds ε_tube) (min 1 (δ₁ / (Real.sqrt 2 + ν + 1)))
  refine ⟨τ, div_pos (one_pos.trans_le (le_max_left _ _)) hrate_pos, ε₀,
    lt_min (lt_min hε_pmds hε_tube) (lt_min one_pos (by positivity)), fun t ht ε hε ↦ ?_⟩
  have hε_p : ε ∈ Ioo 0 ε_pmds :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_t : ε ∈ Ioo 0 ε_tube :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hstep_norm : ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))
      (b : Fin 1 → Bool), Orthonormal ℝ v → ‖w‖ = 1 → ‖playerStep ε ν v w b‖ ≤ δ₁ :=
    fun v w b hv hw ↦ by
      have h1 := norm_playerStep_le hε.1.le ν hv hw b
      rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one, abs_of_pos hν] at h1
      have hε1 : ε ≤ 1 := (hε.2.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
      have hmul := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2 + ν + 1)).mp
        (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε.1]
      nlinarith [mul_le_mul_of_nonneg_left hε_sq hν.le]
  set N : ℕ := numRounds t ε
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ !₂[0, -σ * (y_init + (n : ℝ) * rate * ε ^ 2)]
  let Ω : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ Chamber ∩ Metric.closedBall (z n) (ν⁻¹ + δ₂)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ Ω (N - k) ∪ (Tube ∪ {y | δ₁ < ψMinus y})
  have hΩ_N : Ω N = ∅ := by
    ext y; simp only [Ω, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy_ch hy_cb
    have hN_ge : span_y < (N : ℝ) * rate * ε ^ 2 := by
      have h1 := le_numRounds_mul_sq (t := t) hε.1
      have h2 : span_y = τ * rate := by dsimp only [τ]; field_simp [hrate_pos.ne']
      nlinarith [mul_lt_mul_of_pos_right ht hrate_pos]
    have hdist1 : |y 1 - (z N) 1| ≤ ν⁻¹ + δ₂ := (coord_abs_sub_le_norm y (z N)).2.trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_cb)
    have hprod_le : σ * (y 1 - (z N) 1) ≤ ν⁻¹ + δ₂ := (le_abs_self _).trans
      (by rw [abs_mul, abs_eq_one_of_sq_eq_one hσ, one_mul]; exact hdist1)
    have hprod_eq : σ * (y 1 - (z N) 1) = σ * y 1 + y_init + (N : ℝ) * rate * ε ^ 2 := by
      change σ * (y 1 - (-σ * (y_init + (N : ℝ) * rate * ε ^ 2))) = _
      linear_combination (y_init + (N : ℝ) * rate * ε ^ 2) * hσ
    linarith [hCh_floor y hy_ch, le_max_right 1 (ν⁻¹ + δ₂ - q_floor - y_init + 1)]
  have hS0 : ∀ y ∈ S 0, c ≤ u0 y := by
    rintro y (hy_om | hy_tu | hy_st)
    · rw [Nat.sub_zero, hΩ_N] at hy_om; exact hy_om.elim
    · exact hTube_u0 y hy_tu
    · exact hc_δ₁.trans (hy_st.le.trans (hψm_u0 y))
  have hS_step : ∀ k : ℕ, ∀ y ∈ S (k + 1), c ≤ ψMinus y ∨
      (c ≤ ψPlus y ∧ ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ ∀ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ S k) := by
    rintro k y (⟨hy_ch, hy_cb⟩ | hy_tu | hy_st)
    · refine Or.inr ⟨hc_ψp y, ?_⟩
      obtain ⟨v, w, hvw⟩ := exists_isPaulConcentric (by decide) y (z (N - (k + 1)))
      have hvw_d := (isPaulConcentric_def y (z (N - (k + 1))) v w).mp hvw
      refine ⟨v, w, hvw_d.1, hvw_d.2.1, fun b ↦ ?_⟩
      set y' := y + playerStep ε ν v w b
      have hz_diff : ‖z (N - k) - z (N - (k + 1))‖ ≤ rate * ε ^ 2 := by
        rcases le_or_gt (k + 1) N with hkN | hkN
        · rw [show N - k = N - (k + 1) + 1 by omega]
          have hsq_z : ‖z (N - (k + 1) + 1) - z (N - (k + 1))‖ ^ 2 = (rate * ε ^ 2) ^ 2 := by
            dsimp only [z]
            rw [norm_sq_vec2_sub_vec2, sub_self, zero_pow two_ne_zero, zero_add, Nat.cast_add,
              Nat.cast_one]
            linear_combination (rate * ε ^ 2) ^ 2 * hσ
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_z.le
        · rw [show N - (k + 1) = 0 by omega, show N - k = 0 by omega, sub_self, norm_zero]
          positivity
      have hy'_cb := hpmds_step ε hε_p y (z (N - (k + 1))) (z (N - k)) v w b hvw hz_diff hy_cb
      by_cases hy'_ch : y' ∈ Chamber
      · exact Or.inl ⟨hy'_ch, hy'_cb⟩
      · exact Or.inr (hCh_exit y y' (y_init + ((N - k : ℕ) : ℝ) * rate * ε ^ 2)
          (by linarith [show 0 ≤ ((N - k : ℕ) : ℝ) * rate * ε ^ 2 by positivity]) hy_ch
          (by simpa [z, Metric.mem_closedBall, dist_eq_norm] using hy'_cb)
          (by simpa [y'] using hstep_norm v w b hvw_d.1 hvw_d.2.1) hy'_ch)
    · rcases htube ε hε_t y hy_tu with hq | ⟨v, w, hv, hw, hst⟩ <;> [exact Or.inl hq;
        exact Or.inr ⟨hc_ψp y, v, w, hv, hw, fun b ↦ Or.inr (Or.inl (hst b))⟩]
    · exact Or.inl (hc_δ₁.trans hy_st.le)
  rw [gameValue_def]
  exact le_gameValueRounds_of_paul_invariant hν.le (by decide)
    (local_bounded_pair_of_continuous hψm_c hψp_c) (local_bounded_of_continuous hu0_c)
    hε.1.le S hS0 hS_step N x
    (Or.inl ⟨hx_ch, by simpa [z, Nat.sub_self, Metric.mem_closedBall, dist_eq_norm] using hx_cb⟩)

/-! ### Two Small Balls Obstacle and Paul's Discrete Game Bound (`prop:twoBalls`) -/

/-- Two-small-balls obstacle `B_r((-d_sep, 0)) ∪ B_r((d_sep, 0))` (`0_main.tex:1144`). -/
def twoBallsObstacle (d_sep r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball !₂[-d_sep, 0] r ∪ Metric.ball !₂[d_sep, 0] r

theorem twoBallsObstacle_def (d_sep r : ℝ) :
    twoBallsObstacle d_sep r = Metric.ball !₂[-d_sep, 0] r ∪ Metric.ball !₂[d_sep, 0] r :=
  by rw [twoBallsObstacle]

/-- The Two Small Balls obstacle `twoBallsObstacle d_sep r` is open. -/
theorem isOpen_twoBallsObstacle (d_sep r : ℝ) : IsOpen (twoBallsObstacle d_sep r) := by
  rw [twoBallsObstacle_def]; exact Metric.isOpen_ball.union Metric.isOpen_ball

/-- Bounded-curvature graph connectivity assumption `(A2)` (`0_main.tex:1153`). -/
def CondA2 (ν d_sep r : ℝ) (D0 : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (a_p b_p : ℝ) (f : ℝ → ℝ), a_p < b_p ∧
    (let Γ := {x : EuclideanSpace ℝ (Fin 2) | a_p ≤ x 0 ∧ x 0 ≤ b_p ∧ x 1 = f (x 0)};
     Γ ∈ curveClassL ν ∧ !₂[a_p, f a_p] ∈ Metric.ball !₂[-d_sep, 0] r ∧
     !₂[b_p, f b_p] ∈ Metric.ball !₂[d_sep, 0] r ∧ Γ ⊆ D0)

theorem condA2_def (ν d_sep r : ℝ) (D0 : Set (EuclideanSpace ℝ (Fin 2))) :
    CondA2 ν d_sep r D0 =
      ∃ (a_p b_p : ℝ) (f : ℝ → ℝ), a_p < b_p ∧
        (let Γ := {x : EuclideanSpace ℝ (Fin 2) | a_p ≤ x 0 ∧ x 0 ≤ b_p ∧ x 1 = f (x 0)};
         Γ ∈ curveClassL ν ∧ !₂[a_p, f a_p] ∈ Metric.ball !₂[-d_sep, 0] r ∧
         !₂[b_p, f b_p] ∈ Metric.ball !₂[d_sep, 0] r ∧ Γ ⊆ D0) := by rw [CondA2]

@[simp]
theorem condA2_iff (ν d_sep r : ℝ) (D0 : Set (EuclideanSpace ℝ (Fin 2))) :
    CondA2 ν d_sep r D0 ↔
      ∃ (a_p b_p : ℝ) (f : ℝ → ℝ), a_p < b_p ∧
        (let Γ := {x : EuclideanSpace ℝ (Fin 2) | a_p ≤ x 0 ∧ x 0 ≤ b_p ∧ x 1 = f (x 0)};
         Γ ∈ curveClassL ν ∧ !₂[a_p, f a_p] ∈ Metric.ball !₂[-d_sep, 0] r ∧
         !₂[b_p, f b_p] ∈ Metric.ball !₂[d_sep, 0] r ∧ Γ ⊆ D0) := Iff.rfl

private lemma twoBalls_d_add_r_lt {ν d_sep r : ℝ} (hd : 0 < d_sep) (hr : 0 < r)
    {D0 : Set (EuclideanSpace ℝ (Fin 2))} (hSub : twoBallsObstacle d_sep r ⊆ D0)
    (hA1 : CondA1 ν D0) : d_sep + r < ν⁻¹ := by
  obtain ⟨z_a1, R, _, hD0⟩ := (condA1_iff ν D0).mp hA1
  have hR_pos : 0 < R := dist_nonneg.trans_lt
    (Metric.mem_ball.mp (hD0 (hSub (Or.inl (Metric.mem_ball_self hr)))))
  set η : ℝ := min (r / 2) ((ν⁻¹ - R) / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
  have hη_lt_r : η < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let wL : EuclideanSpace ℝ (Fin 2) := !₂[-(d_sep + r - η), 0]
  let wR : EuclideanSpace ℝ (Fin 2) := !₂[d_sep + r - η, 0]
  have hwL : wL ∈ Metric.ball z_a1 R := hD0 (hSub (Or.inl (by
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le]
    dsimp only [wL]; rw [norm_sq_vec2_sub_vec2]; nlinarith)))
  have hwR : wR ∈ Metric.ball z_a1 R := hD0 (hSub (Or.inr (by
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le]
    dsimp only [wR]; rw [norm_sq_vec2_sub_vec2]; nlinarith)))
  have h2d : 2 * (d_sep + r - η) = dist wR wL := by
    have hsq : dist wR wL ^ 2 = (2 * (d_sep + r - η)) ^ 2 := by
      rw [dist_eq_norm]; dsimp only [wL, wR]; rw [norm_sq_vec2_sub_vec2]; ring
    nlinarith [dist_nonneg (x := wR) (y := wL)]
  linarith [dist_triangle wR z_a1 wL, Metric.mem_ball.mp hwR,
    dist_comm wL z_a1 ▸ Metric.mem_ball.mp hwL, min_le_right (r / 2) ((ν⁻¹ - R) / 2)]

private lemma twoBalls_subset_closedBall_of_center {ν d_sep r : ℝ} (hd : 0 < d_sep)
    {z : EuclideanSpace ℝ (Fin 2)} {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (hdist : ‖z - !₂[sgn * d_sep, 0]‖ ≤ ν⁻¹ - r) (hz0 : sgn * z 0 ≤ 0) :
    twoBallsObstacle d_sep r ⊆ Metric.closedBall z ν⁻¹ := by
  have hRc : 0 ≤ ν⁻¹ - r := (norm_nonneg _).trans hdist
  have hother : ‖z - !₂[-sgn * d_sep, 0]‖ ≤ ν⁻¹ - r := by
    rw [← sq_le_sq₀ (norm_nonneg _) hRc, norm_sq_sub_fin2]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hdist 2; rw [norm_sq_sub_fin2] at h1
    nlinarith [show (z 0 - (-sgn * d_sep)) ^ 2 - (z 0 - sgn * d_sep) ^ 2 =
      4 * d_sep * (sgn * z 0) by ring]
  have htr : ∀ (u c : EuclideanSpace ℝ (Fin 2)),
      u ∈ Metric.ball c r → ‖z - c‖ ≤ ν⁻¹ - r → u ∈ Metric.closedBall z ν⁻¹ := fun u c hu hc ↦
    Metric.mem_closedBall.mpr (by
      linarith [dist_triangle u c z, Metric.mem_ball.mp hu,
        show dist c z ≤ ν⁻¹ - r by rw [dist_comm, dist_eq_norm]; exact hc])
  rintro w (hw | hw) <;> rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;>
    first | exact htr w !₂[-d_sep, 0] hw (by simpa using hother) |
      exact htr w !₂[-d_sep, 0] hw (by simpa using hdist) |
      exact htr w !₂[d_sep, 0] hw (by simpa using hdist) |
      exact htr w !₂[d_sep, 0] hw (by simpa using hother)

private lemma twoBalls_tangent_ids {ν d_sep r : ℝ} (hd : 0 < d_sep) (hr : 0 < r)
    (hdr : d_sep + r < ν⁻¹) :
    let R_c := ν⁻¹ - r
    let y_tb := Real.sqrt (R_c ^ 2 - d_sep ^ 2)
    let p_tan := d_sep * ν⁻¹ / R_c
    let q_tan := y_tb * r / R_c
    d_sep < p_tan ∧ p_tan - d_sep < r ∧ d_sep ^ 2 + y_tb ^ 2 = R_c ^ 2 ∧
      (p_tan - d_sep) ^ 2 + q_tan ^ 2 = r ^ 2 ∧ p_tan ^ 2 + (q_tan + y_tb) ^ 2 = (ν⁻¹) ^ 2 := by
  intro R_c y_tb p_tan q_tan
  have hRc_gt : d_sep < R_c := by dsimp only [R_c]; linarith
  have hRc_pos : 0 < R_c := hd.trans hRc_gt
  have hdiff_pos : 0 < R_c ^ 2 - d_sep ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hRc_gt hd.le two_ne_zero)
  have hy_sq : d_sep ^ 2 + y_tb ^ 2 = R_c ^ 2 := by
    dsimp only [y_tb, R_c]; rw [Real.sq_sqrt hdiff_pos.le]; ring
  have hptan_gt : d_sep < p_tan := by
    dsimp only [p_tan, R_c]; rw [lt_div_iff₀ hRc_pos]
    linarith [mul_pos hd hr, show d_sep * (ν⁻¹ - r) = d_sep * ν⁻¹ - d_sep * r by ring]
  have hptan_sub : p_tan - d_sep = d_sep * r / R_c := by
    rw [eq_div_iff hRc_pos.ne']; dsimp only [p_tan, R_c]
    rw [sub_mul, div_mul_cancel₀ _ hRc_pos.ne']; ring
  have hptan_lt_dr : p_tan - d_sep < r := by
    rw [hptan_sub, div_lt_iff₀ hRc_pos]
    exact (mul_lt_mul_of_pos_right hRc_gt hr).trans_eq (mul_comm _ _)
  have htan_r : (p_tan - d_sep) ^ 2 + q_tan ^ 2 = r ^ 2 := by
    rw [hptan_sub]; dsimp only [q_tan]; rw [div_pow, div_pow, ← add_div,
      show (d_sep * r) ^ 2 + (y_tb * r) ^ 2 = (d_sep ^ 2 + y_tb ^ 2) * r ^ 2 by ring,
      hy_sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hRc_pos.ne')]
  have htan_nu : p_tan ^ 2 + (q_tan + y_tb) ^ 2 = (ν⁻¹) ^ 2 := by
    have hq_sum : q_tan + y_tb = y_tb * ν⁻¹ / R_c := by
      rw [eq_div_iff hRc_pos.ne']; dsimp only [q_tan, R_c]
      rw [add_mul, div_mul_cancel₀ _ hRc_pos.ne']; ring
    rw [hq_sum]; dsimp only [p_tan]; rw [div_pow, div_pow, ← add_div,
      show (d_sep * ν⁻¹) ^ 2 + (y_tb * ν⁻¹) ^ 2 = (d_sep ^ 2 + y_tb ^ 2) * (ν⁻¹) ^ 2 by ring,
      hy_sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hRc_pos.ne')]
  exact ⟨hptan_gt, hptan_lt_dr, hy_sq, htan_r, htan_nu⟩

private lemma twoBalls_interior_nuHull_props {ν d_sep r : ℝ} (hν : 0 < ν) (hd : 0 < d_sep)
    (hr : 0 < r) (hdr : d_sep + r < ν⁻¹) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_in : x ∈ interior (nuHull ν (twoBallsObstacle d_sep r)))
    (hx_out : x ∉ twoBallsObstacle d_sep r) :
    let y_tb := Real.sqrt ((ν⁻¹ - r) ^ 2 - d_sep ^ 2)
    let p_tan := d_sep * ν⁻¹ / (ν⁻¹ - r)
    x ∈ Metric.ball !₂[0, -y_tb] ν⁻¹ ∧ x ∈ Metric.ball !₂[0, y_tb] ν⁻¹ ∧ |x 0| < p_tan := by
  intro y_tb p_tan
  set R_c := ν⁻¹ - r; have hRc_gt : d_sep < R_c := by dsimp only [R_c]; linarith
  have hRc_pos : 0 < R_c := hd.trans hRc_gt
  obtain ⟨hptan_gt, _, hy_sq, _, htan_id⟩ := twoBalls_tangent_ids hd hr hdr
  have hsub_y : ∀ s : ℝ, s ^ 2 = 1 → x ∈ Metric.ball !₂[0, s * y_tb] ν⁻¹ := fun s hs ↦ by
    have hz_in : twoBallsObstacle d_sep r ⊆ Metric.closedBall !₂[0, s * y_tb] ν⁻¹ := by
      refine twoBalls_subset_closedBall_of_center hd (sgn := 1) (by norm_num) ?_ (by simp)
      rw [← sq_le_sq₀ (norm_nonneg _) hRc_pos.le, norm_sq_vec2_sub_vec2, zero_sub, neg_sq,
        one_mul, sub_zero]
      exact (show d_sep ^ 2 + (s * y_tb) ^ 2 = R_c ^ 2 by
        linear_combination y_tb ^ 2 * hs + hy_sq).le
    simpa [interior_closedBall _ (inv_pos.mpr hν).ne'] using
      interior_mono (fun u hu ↦ (mem_nuHull_iff.mp hu) _ hz_in) hx_in
  refine ⟨by simpa using hsub_y (-1) (by norm_num), by simpa using hsub_y 1 (by norm_num), ?_⟩
  by_contra! hge
  set q_tan := y_tb * r / R_c
  let sgn_x : ℝ := if 0 ≤ x 0 then 1 else -1; let sgn_y : ℝ := if 0 ≤ x 1 then 1 else -1
  have hsx2 : sgn_x ^ 2 = 1 := sign_sq_eq_one (x 0)
  have hsy2 : sgn_y ^ 2 = 1 := sign_sq_eq_one (x 1)
  have hx0_abs : sgn_x * x 0 = |x 0| := sign_mul_self_eq_abs (x 0)
  have hx1_abs : sgn_y * x 1 = |x 1| := sign_mul_self_eq_abs (x 1)
  have hx_lens : x 0 ^ 2 + (|x 1| + y_tb) ^ 2 < (ν⁻¹) ^ 2 := by
    have hb := hsub_y (-sgn_y) (by rw [neg_sq]; exact hsy2)
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
      norm_sq_sub_fin2, sub_zero] at hb
    rwa [show x 1 - -sgn_y * y_tb = x 1 - sgn_y * (-y_tb) by ring, sq_sub_mul_of_sq_eq_one hsy2,
      sub_neg_eq_add, hx1_abs] at hb
  have hx1_lt : |x 1| < q_tan := by
    have hp_sq : p_tan ^ 2 ≤ x 0 ^ 2 := by
      rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (by positivity) hge 2
    linarith [(sq_lt_sq₀ (by positivity) (by positivity)).mp
      (show (|x 1| + y_tb) ^ 2 < (q_tan + y_tb) ^ 2 by linarith)]
  let c_b : EuclideanSpace ℝ (Fin 2) := !₂[sgn_x * d_sep, 0]
  have hru_ge : r ≤ ‖x - c_b‖ := by
    by_contra! hlt; apply hx_out
    rcases sq_eq_one_iff.mp hsx2 with hs | hs <;>
      [exact Or.inr (by simpa [c_b, hs, Metric.mem_ball, dist_eq_norm] using hlt);
       exact Or.inl (by simpa [c_b, hs, Metric.mem_ball, dist_eq_norm] using hlt)]
  set r_u := ‖x - c_b‖; have hru_pos : 0 < r_u := hr.trans_le hru_ge
  let e : EuclideanSpace ℝ (Fin 2) := r_u⁻¹ • (x - c_b)
  have he_norm : ‖e‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hru_pos.ne']
  have he1_lt : |e 1| < y_tb / R_c := by
    have he1_eq : |e 1| = |x 1| / r_u := by
      rw [show e 1 = r_u⁻¹ * x 1 by simp [e, c_b], abs_mul, abs_inv, abs_of_pos hru_pos,
        div_eq_inv_mul]
    rw [he1_eq]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hr hru_ge).trans_lt
      ((div_lt_div_of_pos_right hx1_lt hr).trans_eq
        (by dsimp only [q_tan]; rw [mul_div_right_comm, mul_div_cancel_right₀ _ hr.ne']))
  have hsx_e0_pos : 0 < sgn_x * e 0 := by
    have h2 : sgn_x * e 0 = r_u⁻¹ * (|x 0| - d_sep) := by
      simp only [e, c_b, PiLp.smul_apply, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
        smul_eq_mul]
      rw [← hx0_abs]; linear_combination -r_u⁻¹ * d_sep * hsx2
    rw [h2]; exact mul_pos (inv_pos.mpr hru_pos) (by linarith)
  have hsx_e0_gt : d_sep / R_c < sgn_x * e 0 := by
    have h1 : e 1 ^ 2 < (y_tb / R_c) ^ 2 := by
      rw [← sq_abs (e 1)]; exact pow_lt_pow_left₀ he1_lt (abs_nonneg _) two_ne_zero
    have h2 : (d_sep / R_c) ^ 2 + (y_tb / R_c) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hy_sq, div_self (pow_ne_zero 2 hRc_pos.ne')]
    have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← norm_sq_fin2, he_norm, one_pow]
    exact (sq_lt_sq₀ (by positivity) hsx_e0_pos.le).mp
      (by rw [mul_pow, hsx2, one_mul]; linarith)
  let z : EuclideanSpace ℝ (Fin 2) := c_b - R_c • e
  have hz_in : twoBallsObstacle d_sep r ⊆ Metric.closedBall z ν⁻¹ := by
    refine twoBalls_subset_closedBall_of_center hd hsx2 ?_ ?_
    · rw [show z - c_b = -(R_c • e) by dsimp only [z]; abel, norm_neg, norm_smul, he_norm,
        mul_one, Real.norm_of_nonneg hRc_pos.le]
    · have hz0 : sgn_x * z 0 = d_sep - R_c * (sgn_x * e 0) := by
        simp only [z, c_b, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply,
          smul_eq_mul, mul_sub]
        linear_combination d_sep * hsx2
      rw [hz0]; linarith [(div_lt_iff₀ hRc_pos).mp hsx_e0_gt]
  have hx_lt_z : ‖x - z‖ < ν⁻¹ := by
    have h1 := interior_mono (fun u hu ↦ (mem_nuHull_iff.mp hu) z hz_in) hx_in
    rwa [interior_closedBall z (inv_pos.mpr hν).ne', Metric.mem_ball, dist_eq_norm] at h1
  have hdiff : x - z = (r_u + R_c) • e := by
    calc x - z = (x - c_b) + R_c • e := by dsimp only [z]; abel
      _ = (r_u + R_c) • e := by dsimp only [e]; rw [add_smul, smul_inv_smul₀ hru_pos.ne']
  rw [hdiff, norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)] at hx_lt_z
  dsimp only [R_c] at hx_lt_z; linarith

private lemma hasDerivAt_coord_fin2 {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hg : HasDerivAt γ v s) (i : Fin 2) :
    HasDerivAt (fun u ↦ γ u i) (v i) s := by
  let ei : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
  simpa [ei, EuclideanSpace.inner_single_left] using (hasDerivAt_const s ei).inner ℝ hg

private lemma graph_curve_props {ν a_p b_p : ℝ} {f : ℝ → ℝ} (hab : a_p < b_p)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ_def : Γ = {w : EuclideanSpace ℝ (Fin 2) | a_p ≤ w 0 ∧ w 0 ≤ b_p ∧ w 1 = f (w 0)})
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : HasBoundedCurvatureCurve ν γ)
    (hΓ_eq : Γ = γ '' Icc 0 1) :
    IsCompact Γ ∧ ContinuousOn f (Icc a_p b_p) ∧
      (γ 0 ∈ ({!₂[a_p, f a_p], !₂[b_p, f b_p]} : Set (EuclideanSpace ℝ (Fin 2))) ∧
       γ 1 ∈ ({!₂[a_p, f a_p], !₂[b_p, f b_p]} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨hγ_cd, hγ_reg, _⟩ := (hasBoundedCurvatureCurve_def ν γ).mp hγ
  have hΓ_cp : IsCompact Γ := hΓ_eq ▸ isCompact_Icc.image_of_continuousOn hγ_cd.continuousOn
  have hf_cont : ContinuousOn f (Icc a_p b_p) := by
    rw [continuousOn_iff_isClosed]; intro C hC
    let K := Γ ∩ {w : EuclideanSpace ℝ (Fin 2) | w 1 ∈ C}
    have hK_cp : IsCompact K :=
      hΓ_cp.inter_right (hC.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
    refine ⟨(fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) '' K,
      (hK_cp.image (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).isClosed, ?_⟩
    ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, K, hΓ_def, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hfp, ha, hb⟩; exact ⟨⟨!₂[p, f p], ⟨⟨ha, hb, by simp⟩, by simpa⟩, by simp⟩, ha, hb⟩
    · rintro ⟨⟨w, ⟨⟨ha, hb, hw1⟩, hwC⟩, rfl⟩, _, _⟩; exact ⟨hw1 ▸ hwC, ha, hb⟩
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, a_p ≤ γ t 0 ∧ γ t 0 ≤ b_p ∧ γ t 1 = f (γ t 0) :=
    fun t ht ↦ by have : γ t ∈ Γ := hΓ_eq ▸ ⟨t, ht, rfl⟩; rwa [hΓ_def] at this
  have hno_extr : ∀ (σ t₀ : ℝ), σ ^ 2 = 1 → t₀ ∈ Ioo (0 : ℝ) 1 →
      ¬ (∀ t ∈ Icc (0 : ℝ) 1, σ * γ t 0 ≤ σ * γ t₀ 0) := fun σ t₀ hσ ht₀ hmax ↦ by
    have hσ_ne := ne_zero_of_sq_eq_one hσ
    have hcd_int : ∀ s ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 γ s :=
      fun s hs ↦ hγ_cd.contDiffAt (Icc_mem_nhds hs.1 hs.2)
    have hd_coord : ∀ (i : Fin 2), ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun u ↦ γ u i) ((deriv γ s) i) s := fun i s hs ↦
      hasDerivAt_coord_fin2 ((hcd_int s hs).differentiableAt (by norm_num)).hasDerivAt i
    have hlmax : IsLocalMax (fun u ↦ σ * γ u 0) t₀ :=
      Filter.eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) hmax
    have hd0_zero : (deriv γ t₀) 0 = 0 := (mul_eq_zero.mp
      (hlmax.hasDerivAt_eq_zero ((hd_coord 0 t₀ ht₀).const_mul σ))).resolve_left hσ_ne
    have hd_ne : deriv γ t₀ ≠ 0 := by
      have h1 := hγ_reg t₀ ⟨ht₀.1.le, ht₀.2.le⟩
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht₀.1 ht₀.2)] at h1
    have hd1_ne : (deriv γ t₀) 1 ≠ 0 := fun h10 ↦ hd_ne (by ext i; fin_cases i <;> assumption)
    let sgn1 : ℝ := if 0 < (deriv γ t₀) 1 then 1 else -1
    have hsgn1_pos : 0 < sgn1 * (deriv γ t₀) 1 := by
      dsimp only [sgn1]; split_ifs with h <;>
        [linarith; linarith [lt_of_le_of_ne (not_lt.mp h) hd1_ne]]
    have hcont_d1 : ContinuousAt (fun s ↦ sgn1 * (deriv γ s) 1) t₀ :=
      continuousAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.comp
        ((hcd_int t₀ ht₀).derivWithin (m := 1) (by norm_num)).continuousAt)
    obtain ⟨δ_c, _, hpos_nb⟩ := Metric.continuousAt_iff.mp hcont_d1 _ hsgn1_pos
    set η : ℝ := min (δ_c / 2) (min (t₀ / 2) ((1 - t₀) / 2))
    have hη_pos : 0 < η :=
      lt_min (by positivity) (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
    have hη_t0 : η ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_1t0 : η ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hη_δc : η ≤ δ_c / 2 := min_le_left _ _
    have hJ_sub : Icc (t₀ - η) (t₀ + η) ⊆ Ioo 0 1 := fun s ⟨hs1, hs2⟩ ↦
      ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have hmono_y : StrictMonoOn (fun s ↦ sgn1 * γ s 1) (Icc (t₀ - η) (t₀ + η)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hγ_cd.continuousOn).mono
          fun u hu ↦ ⟨(hJ_sub hu).1.le, (hJ_sub hu).2.le⟩)) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [((hd_coord 1 s (hJ_sub ⟨hs.1.le, hs.2.le⟩)).const_mul sgn1).deriv]
      have hd_lt : dist s t₀ < δ_c := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hb := hpos_nb hd_lt; rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
    have hinj_y : Set.InjOn (fun s ↦ γ s 1) (Icc (t₀ - η) (t₀ + η)) :=
      fun s₁ hs₁ s₂ hs₂ heq ↦ hmono_y.injOn hs₁ hs₂ (by simp [heq])
    have hlt_side : ∀ s ∈ Icc (t₀ - η) (t₀ + η), s ≠ t₀ → σ * γ s 0 < σ * γ t₀ 0 :=
      fun s hs hne ↦ (hmax s ⟨(hJ_sub hs).1.le, (hJ_sub hs).2.le⟩).lt_of_ne fun heq ↦ hne <|
        hinj_y hs ⟨by linarith, by linarith⟩ <| by
          dsimp only; rw [(hγ_mem s ⟨(hJ_sub hs).1.le, (hJ_sub hs).2.le⟩).2.2,
            (hγ_mem t₀ ⟨ht₀.1.le, ht₀.2.le⟩).2.2, mul_left_cancel₀ hσ_ne heq]
    set m_val := max (σ * γ (t₀ - η) 0) (σ * γ (t₀ + η) 0)
    have hm_lt : m_val < σ * γ t₀ 0 := max_lt (hlt_side _ ⟨le_rfl, by linarith⟩ (by linarith))
      (hlt_side _ ⟨by linarith, le_rfl⟩ (by linarith))
    have hcont_x : ContinuousOn (fun s ↦ σ * γ s 0) (Icc 0 1) := continuousOn_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hγ_cd.continuousOn)
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := intermediate_value_Icc (by linarith : t₀ - η ≤ t₀)
      (hcont_x.mono fun u hu ↦ ⟨(hJ_sub ⟨hu.1, by linarith [hu.2]⟩).1.le,
        (hJ_sub ⟨hu.1, by linarith [hu.2]⟩).2.le⟩) ⟨le_max_left _ _, hm_lt.le⟩
    obtain ⟨s₂, hs₂, hs₂_eq⟩ := intermediate_value_Icc' (by linarith : t₀ ≤ t₀ + η)
      (hcont_x.mono fun u hu ↦ ⟨(hJ_sub ⟨by linarith [hu.1], hu.2⟩).1.le,
        (hJ_sub ⟨by linarith [hu.1], hu.2⟩).2.le⟩) ⟨le_max_right _ _, hm_lt.le⟩
    have hx12 : γ s₁ 0 = γ s₂ 0 := mul_left_cancel₀ hσ_ne (hs₁_eq.trans hs₂_eq.symm)
    have hy12 : γ s₁ 1 = γ s₂ 1 := by
      have hs₁_J : s₁ ∈ Icc (t₀ - η) (t₀ + η) := ⟨hs₁.1, hs₁.2.trans (by linarith)⟩
      have hs₂_J : s₂ ∈ Icc (t₀ - η) (t₀ + η) := ⟨(by linarith : t₀ - η ≤ t₀).trans hs₂.1, hs₂.2⟩
      rw [(hγ_mem s₁ ⟨(hJ_sub hs₁_J).1.le, (hJ_sub hs₁_J).2.le⟩).2.2,
        (hγ_mem s₂ ⟨(hJ_sub hs₂_J).1.le, (hJ_sub hs₂_J).2.le⟩).2.2, hx12]
    have hs₁_lt : s₁ < t₀ := hs₁.2.lt_of_ne fun h ↦ by rw [h] at hs₁_eq; linarith
    have hs₂_gt : t₀ < s₂ := hs₂.1.lt_of_ne fun h ↦ by rw [← h] at hs₂_eq; linarith
    have hs12 : s₁ = s₂ := hinj_y ⟨hs₁.1, hs₁.2.trans (by linarith)⟩
      ⟨(by linarith : t₀ - η ≤ t₀).trans hs₂.1, hs₂.2⟩ hy12
    linarith
  obtain ⟨t_a, ht_a, hγa⟩ : (!₂[a_p, f a_p] : EuclideanSpace ℝ (Fin 2)) ∈ γ '' Icc 0 1 := by
    rw [← hΓ_eq, hΓ_def]; simp [hab.le]
  obtain ⟨t_b, ht_b, hγb⟩ : (!₂[b_p, f b_p] : EuclideanSpace ℝ (Fin 2)) ∈ γ '' Icc 0 1 := by
    rw [← hΓ_eq, hΓ_def]; simp [hab.le]
  have hta_end : t_a = 0 ∨ t_a = 1 := by
    by_contra hnot; push Not at hnot
    exact hno_extr (-1) t_a (by norm_num)
      ⟨ht_a.1.lt_of_ne (Ne.symm hnot.1), ht_a.2.lt_of_ne hnot.2⟩ fun t ht ↦ by
        have h0 : γ t_a 0 = a_p := by rw [hγa]; simp
        linarith [(hγ_mem t ht).1]
  have htb_end : t_b = 0 ∨ t_b = 1 := by
    by_contra hnot; push Not at hnot
    exact hno_extr 1 t_b (by norm_num)
      ⟨ht_b.1.lt_of_ne (Ne.symm hnot.1), ht_b.2.lt_of_ne hnot.2⟩ fun t ht ↦ by
        have h0 : γ t_b 0 = b_p := by rw [hγb]; simp
        linarith [(hγ_mem t ht).2.1]
  have htab_ne : t_a ≠ t_b := fun heq ↦ by
    have h1 : γ t_a 0 = a_p := by rw [hγa]; simp
    have h2 : γ t_b 0 = b_p := by rw [hγb]; simp
    rw [heq, h2] at h1; linarith
  refine ⟨hΓ_cp, hf_cont, ?_⟩
  rcases hta_end with rfl | rfl <;> rcases htb_end with rfl | rfl <;>
    first | exact absurd rfl htab_ne | exact ⟨Or.inl hγa, Or.inr hγb⟩ |
      exact ⟨Or.inr hγb, Or.inl hγa⟩

private lemma c2_normal_accel_bound {ν : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hcd : ContDiffAt ℝ 2 γ t₀) (hne : deriv γ t₀ ≠ 0)
    (hκ : ‖deriv (fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s) t₀‖ ≤ ν * ‖deriv γ t₀‖)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) (hwo : ⟪w, deriv γ t₀⟫ = 0) :
    |⟪w, deriv (deriv γ) t₀⟫| ≤ ν * ‖deriv γ t₀‖ ^ 2 := by
  let g' := deriv γ; let uTan : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ‖g' s‖⁻¹ • g' s
  have hg'd : DifferentiableAt ℝ g' t₀ :=
    (hcd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hnrm : HasDerivAt (fun s ↦ ‖g' s‖)
      (2 * ⟪g' t₀, deriv g' t₀⟫ / (2 * Real.sqrt (‖g' t₀‖ ^ 2))) t₀ := by
    have h1 := hg'd.hasDerivAt.norm_sq.sqrt (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    rwa [show (fun s ↦ Real.sqrt (‖g' s‖ ^ 2)) = (fun s ↦ ‖g' s‖) from
      funext fun s ↦ Real.sqrt_sq (norm_nonneg _)] at h1
  set c' := 2 * ⟪g' t₀, deriv g' t₀⟫ / (2 * Real.sqrt (‖g' t₀‖ ^ 2))
  have huTan : DifferentiableAt ℝ uTan t₀ :=
    ((hnrm.inv (norm_ne_zero_iff.mpr hne)).smul hg'd.hasDerivAt).differentiableAt
  have hev : (fun s ↦ ‖g' s‖ • uTan s) =ᶠ[𝓝 t₀] g' := by
    filter_upwards [hg'd.continuousAt.eventually_ne hne] with s hs
    simp only [uTan, smul_inv_smul₀ (norm_ne_zero_iff.mpr hs)]
  have hderiv_id : deriv g' t₀ = ‖g' t₀‖ • deriv uTan t₀ + c' • uTan t₀ :=
    ((hnrm.smul huTan.hasDerivAt).congr_of_eventuallyEq hev.symm).deriv
  have hwu : ⟪w, uTan t₀⟫ = 0 := by simp only [uTan, g', inner_smul_right, hwo, mul_zero]
  rw [hderiv_id, inner_add_right, inner_smul_right, inner_smul_right, hwu, mul_zero, add_zero,
    abs_mul, abs_of_nonneg (norm_nonneg _)]
  have hcs := abs_real_inner_le_norm w (deriv uTan t₀); rw [hw, one_mul] at hcs
  exact (mul_le_mul_of_nonneg_left (hcs.trans hκ) (norm_nonneg _)).trans_eq (by ring)

private lemma graph_curve_lens_bound {ν d_sep r a_p b_p σ : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hd : 0 < d_sep) (hr : 0 < r) (hdr : d_sep + r < ν⁻¹)
    (hσ : σ ^ 2 = 1) (hab : a_p < b_p)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ_def : Γ = {w : EuclideanSpace ℝ (Fin 2) | a_p ≤ w 0 ∧ w 0 ≤ b_p ∧ w 1 = f (w 0)})
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : HasBoundedCurvatureCurve ν γ)
    (hΓ_eq : Γ = γ '' Icc 0 1) (hf_cont : ContinuousOn f (Icc a_p b_p))
    (hγ0 : γ 0 ∈ ({!₂[a_p, f a_p], !₂[b_p, f b_p]} : Set (EuclideanSpace ℝ (Fin 2))))
    (hγ1 : γ 1 ∈ ({!₂[a_p, f a_p], !₂[b_p, f b_p]} : Set (EuclideanSpace ℝ (Fin 2))))
    (ha_ball : !₂[a_p, f a_p] ∈ Metric.ball !₂[-d_sep, 0] r)
    (hb_ball : !₂[b_p, f b_p] ∈ Metric.ball !₂[d_sep, 0] r)
    {p₀ : ℝ} (hp₀ : p₀ ∈ Icc a_p b_p) :
    Real.sqrt ((ν⁻¹ - r) ^ 2 - d_sep ^ 2) - Real.sqrt ((ν⁻¹) ^ 2 - p₀ ^ 2) ≤ σ * f p₀ := by
  by_contra! hlt
  have ha_abs : |a_p| < d_sep + r := by
    have h1 := (coord_abs_sub_le_norm !₂[a_p, f a_p] !₂[-d_sep, 0]).1.trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using ha_ball)
    simp only [Fin.isValue, Matrix.cons_val_zero, sub_neg_eq_add] at h1
    rw [abs_lt] at h1 ⊢; exact ⟨by linarith, by linarith⟩
  have hb_abs : |b_p| < d_sep + r := by
    have h1 := (coord_abs_sub_le_norm !₂[b_p, f b_p] !₂[d_sep, 0]).1.trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hb_ball)
    simp only [Fin.isValue, Matrix.cons_val_zero] at h1; rw [abs_lt] at h1 ⊢
    exact ⟨by linarith, by linarith⟩
  have hp_abs : ∀ p ∈ Icc a_p b_p, |p| < d_sep + r := fun p hp ↦ by
    rw [abs_lt] at ha_abs hb_abs ⊢; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  let ϕ : ℝ → ℝ := fun η ↦
    Real.sqrt ((ν⁻¹ - η - r) ^ 2 - d_sep ^ 2) - Real.sqrt ((ν⁻¹ - η) ^ 2 - p₀ ^ 2)
  have hϕ_cont : Continuous ϕ :=
    (Real.continuous_sqrt.comp ((((continuous_const.sub continuous_id).sub
      continuous_const).pow 2).sub continuous_const)).sub
      (Real.continuous_sqrt.comp (((continuous_const.sub continuous_id).pow 2).sub
        continuous_const))
  have hϕ0 : σ * f p₀ < ϕ 0 := by simpa [ϕ] using hlt
  obtain ⟨δ_η, hδ_η, hϕ_nb⟩ :=
    Metric.continuousAt_iff.mp hϕ_cont.continuousAt (ϕ 0 - σ * f p₀) (sub_pos.mpr hϕ0)
  set η : ℝ := min (δ_η / 2) ((ν⁻¹ - (d_sep + r)) / 2); have hη_pos : 0 < η := by positivity
  set R_η : ℝ := ν⁻¹ - η
  have hRη_gt : d_sep + r < R_η := by
    dsimp only [R_η]; linarith [min_le_right (δ_η / 2) ((ν⁻¹ - (d_sep + r)) / 2)]
  have hRη_lt : R_η < ν⁻¹ := by dsimp only [R_η]; linarith
  have hRη_pos : 0 < R_η := (by positivity : 0 < d_sep + r).trans hRη_gt
  have hϕ_η : σ * f p₀ < ϕ η := by
    have hd_lt : dist η 0 < δ_η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      linarith [min_le_left (δ_η / 2) ((ν⁻¹ - (d_sep + r)) / 2)]
    have hb := hϕ_nb hd_lt; rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
  set y_η : ℝ := Real.sqrt ((R_η - r) ^ 2 - d_sep ^ 2)
  have hyη_sq : d_sep ^ 2 + y_η ^ 2 = (R_η - r) ^ 2 := by
    have hpos : 0 ≤ (R_η - r) ^ 2 - d_sep ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ hd.le (by linarith) 2)
    dsimp only [y_η]; rw [Real.sq_sqrt hpos]; ring
  let φ : ℝ → ℝ := fun p ↦ σ * f p - (y_η - Real.sqrt (R_η ^ 2 - p ^ 2))
  have hend_pos : ∀ (p q : ℝ), |p| < R_η →
      (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) ∈ twoBallsObstacle d_sep r →
      0 < σ * q - (y_η - Real.sqrt (R_η ^ 2 - p ^ 2)) := fun p q _ hmb ↦ by
    obtain ⟨s_c, hs_c, hmb'⟩ :
        ∃ s_c : ℝ, s_c ^ 2 = 1 ∧ !₂[p, q] ∈ Metric.ball !₂[s_c * d_sep, 0] r := by
      rcases hmb with hL | hR <;>
        [exact ⟨-1, by norm_num, by simpa using hL⟩; exact ⟨1, by norm_num, by simpa using hR⟩]
    have hcd : dist !₂[s_c * d_sep, 0] !₂[0, σ * y_η] = R_η - r := by
      rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by linarith), norm_sq_vec2_sub_vec2,
        sub_zero, zero_sub, neg_sq]
      linear_combination d_sep ^ 2 * hs_c + y_η ^ 2 * hσ + hyη_sq
    have hd_lt : ‖(!₂[p, q] : EuclideanSpace ℝ (Fin 2)) - !₂[0, σ * y_η]‖ < R_η := by
      rw [← dist_eq_norm]
      linarith [dist_triangle !₂[p, q] !₂[s_c * d_sep, 0] !₂[0, σ * y_η],
        Metric.mem_ball.mp hmb', hcd]
    have hsq_lt : p ^ 2 + (y_η - σ * q) ^ 2 < R_η ^ 2 := by
      have h1 := pow_lt_pow_left₀ hd_lt (norm_nonneg _) two_ne_zero
      rw [norm_sq_vec2_sub_vec2, sub_zero] at h1
      rwa [sq_sub_mul_of_sq_eq_one hσ, show (σ * q - y_η) ^ 2 = (y_η - σ * q) ^ 2 by ring] at h1
    have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) (show (y_η - σ * q) ^ 2 < R_η ^ 2 - p ^ 2 by
      linarith)
    rw [Real.sqrt_sq_eq_abs] at hrt; linarith [le_abs_self (y_η - σ * q)]
  have hφ_cont : ContinuousOn φ (Icc a_p b_p) :=
    (continuousOn_const.mul hf_cont).sub (continuousOn_const.sub
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn))
  obtain ⟨p_s, hp_s, hφ_min⟩ := isCompact_Icc.exists_isMinOn ⟨p₀, hp₀⟩ hφ_cont
  have hφ_p0_neg : φ p₀ < 0 := by dsimp only [φ, y_η, R_η]; dsimp only [ϕ] at hϕ_η; linarith
  have hφ_ps_neg : φ p_s < 0 := (hφ_min hp₀).trans_lt hφ_p0_neg
  have hφ_a : 0 < φ a_p := hend_pos a_p (f a_p) (ha_abs.trans hRη_gt) (Or.inl ha_ball)
  have hφ_b : 0 < φ b_p := hend_pos b_p (f b_p) (hb_abs.trans hRη_gt) (Or.inr hb_ball)
  have hps_int : p_s ∈ Ioo a_p b_p :=
    ⟨hp_s.1.lt_of_ne fun h ↦ by subst h; linarith, hp_s.2.lt_of_ne fun h ↦ by subst h; linarith⟩
  have hps_mem : (!₂[p_s, f p_s] : EuclideanSpace ℝ (Fin 2)) ∈ Γ := by
    rw [hΓ_def]; simp [hp_s.1, hp_s.2]
  rw [hΓ_eq] at hps_mem; obtain ⟨t_s, ht_s, hγ_ts⟩ := hps_mem
  have hts_int : t_s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht_s.1.lt_of_ne fun h0 ↦ ?_, ht_s.2.lt_of_ne fun h1 ↦ ?_⟩
    · subst h0; rcases hγ0 with he | he <;> {
        have hp : γ 0 0 = p_s := by rw [hγ_ts]; simp
        rw [he] at hp; simp at hp; linarith [hps_int.1, hps_int.2] }
    · subst h1; rcases hγ1 with he | he <;> {
        have hp : γ 1 0 = p_s := by rw [hγ_ts]; simp
        rw [he] at hp; simp at hp; linarith [hps_int.1, hps_int.2] }
  obtain ⟨hγ_cd, hγ_reg, hγ_κ⟩ := (hasBoundedCurvatureCurve_def ν γ).mp hγ
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, a_p ≤ γ t 0 ∧ γ t 0 ≤ b_p ∧ γ t 1 = f (γ t 0) :=
    fun t ht ↦ by have : γ t ∈ Γ := hΓ_eq ▸ ⟨t, ht, rfl⟩; rwa [hΓ_def] at this
  set c_s := φ p_s; set z_s : EuclideanSpace ℝ (Fin 2) := !₂[0, σ * (y_η + c_s)]
  let h : ℝ → ℝ := fun s ↦ ‖γ s - z_s‖ ^ 2
  have hps_lt_R : p_s ^ 2 < R_η ^ 2 := by
    rw [← sq_abs p_s]; exact pow_lt_pow_left₀ ((hp_abs p_s hp_s).trans hRη_gt) (abs_nonneg _)
      two_ne_zero
  have hts_val : σ * f p_s - (y_η + c_s) = -Real.sqrt (R_η ^ 2 - p_s ^ 2) := by
    dsimp only [c_s, φ]; ring
  have h_at_ts : h t_s = R_η ^ 2 := by
    dsimp only [h, z_s]; rw [hγ_ts, norm_sq_vec2_sub_vec2, sub_zero]
    rw [sq_sub_mul_of_sq_eq_one hσ, hts_val, neg_sq, Real.sq_sqrt (by linarith)]; ring
  have hlmax : IsLocalMax h t_s := by
    have hneg_ts : σ * γ t_s 1 - (y_η + c_s) < 0 := by
      have : γ t_s 1 = f p_s := by rw [hγ_ts]; simp
      rw [this, hts_val]; linarith [Real.sqrt_pos.mpr (sub_pos.mpr hps_lt_R)]
    have hcont_g : ContinuousAt (fun s ↦ σ * γ s 1 - (y_η + c_s)) t_s := by
      have hc : ContinuousAt γ t_s :=
        (hγ_cd.contDiffAt (Icc_mem_nhds hts_int.1 hts_int.2)).continuousAt
      exact (continuousAt_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.comp hc)).sub continuousAt_const
    filter_upwards [Ioo_mem_nhds hts_int.1 hts_int.2,
      hcont_g.eventually (gt_mem_nhds hneg_ts)] with s hs_int hs_neg
    obtain ⟨hsa, hsb, hs1⟩ := hγ_mem s ⟨hs_int.1.le, hs_int.2.le⟩
    have hmin_s : c_s ≤ φ (γ s 0) := hφ_min ⟨hsa, hsb⟩
    have hlo : -Real.sqrt (R_η ^ 2 - (γ s 0) ^ 2) ≤ σ * γ s 1 - (y_η + c_s) := by
      dsimp only [φ] at hmin_s; rw [hs1]; linarith
    have hsq_le : (σ * γ s 1 - (y_η + c_s)) ^ 2 ≤ R_η ^ 2 - (γ s 0) ^ 2 := by
      have hpos_r : 0 ≤ R_η ^ 2 - (γ s 0) ^ 2 := by
        have hlt_s : |γ s 0| < R_η := (hp_abs _ ⟨hsa, hsb⟩).trans hRη_gt
        have := pow_lt_pow_left₀ hlt_s (abs_nonneg _) two_ne_zero; rw [sq_abs] at this; linarith
      have h1 : (-(σ * γ s 1 - (y_η + c_s))) ^ 2 ≤ (Real.sqrt (R_η ^ 2 - (γ s 0) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      rwa [neg_sq, Real.sq_sqrt hpos_r] at h1
    change ‖γ s - z_s‖ ^ 2 ≤ h t_s; dsimp only [z_s]; rw [h_at_ts, norm_sq_sub_fin2, sub_zero]
    have hid := sq_sub_mul_of_sq_eq_one (a := γ s 1) (b := y_η + c_s) hσ; linarith
  have hcd_int : ∀ s ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 γ s :=
    fun s hs ↦ hγ_cd.contDiffAt (Icc_mem_nhds hs.1 hs.2)
  have hd_h : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt h (2 * ⟪γ s - z_s, deriv γ s⟫) s := fun s hs ↦
    (((hcd_int s hs).differentiableAt (by norm_num)).hasDerivAt.sub_const z_s).norm_sq
  have hdh_zero : deriv h t_s = 0 :=
    (hd_h t_s hts_int).deriv.trans (hlmax.hasDerivAt_eq_zero (hd_h t_s hts_int))
  have horth : ⟪γ t_s - z_s, deriv γ t_s⟫ = 0 := by
    linarith [hlmax.hasDerivAt_eq_zero (hd_h t_s hts_int)]
  have hg2 : HasDerivAt (deriv γ) (deriv (deriv γ) t_s) t_s := (((hcd_int t_s hts_int).derivWithin
    (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd2_raw : HasDerivAt (fun s ↦ 2 * ⟪γ s - z_s, deriv γ s⟫)
      (2 * (⟪γ t_s - z_s, deriv (deriv γ) t_s⟫ + ⟪deriv γ t_s, deriv γ t_s⟫)) t_s :=
    ((((hcd_int t_s hts_int).differentiableAt (by norm_num)).hasDerivAt.sub_const z_s).inner ℝ
      hg2).const_mul 2
  have hev_dh : (fun s ↦ 2 * ⟪γ s - z_s, deriv γ s⟫) =ᶠ[𝓝 t_s] deriv h := by
    filter_upwards [Ioo_mem_nhds hts_int.1 hts_int.2] with s hs; exact (hd_h s hs).deriv.symm
  set D₂ := 2 * (⟪γ t_s - z_s, deriv (deriv γ) t_s⟫ + ⟪deriv γ t_s, deriv γ t_s⟫)
  have hd2 : HasDerivAt (deriv h) D₂ t_s := hd2_raw.congr_of_eventuallyEq hev_dh.symm
  have hd_ne : deriv γ t_s ≠ 0 := by
    have h1 := hγ_reg t_s ⟨hts_int.1.le, hts_int.2.le⟩
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hts_int.1 hts_int.2)] at h1
  let w_n : EuclideanSpace ℝ (Fin 2) := R_η⁻¹ • (z_s - γ t_s)
  have hwn_norm : ‖w_n‖ = 1 := by
    have hnorm_u : ‖z_s - γ t_s‖ = R_η := by
      rw [norm_sub_rev, ← sq_eq_sq₀ (norm_nonneg _) hRη_pos.le]; exact h_at_ts
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hRη_pos.le, hnorm_u, inv_mul_cancel₀ hRη_pos.ne']
  have hwn_orth : ⟪w_n, deriv γ t_s⟫ = 0 := by
    simp only [w_n, inner_smul_left, starRingEnd_apply, star_trivial,
      show z_s - γ t_s = -(γ t_s - z_s) by abel, inner_neg_left, horth, neg_zero, mul_zero]
  have hacc := c2_normal_accel_bound (hcd_int t_s hts_int) hd_ne (hγ_κ t_s hts_int)
    hwn_norm hwn_orth
  have hD2_pos : 0 < D₂ := by
    have hin_eq : ⟪γ t_s - z_s, deriv (deriv γ) t_s⟫ = -R_η * ⟪w_n, deriv (deriv γ) t_s⟫ := by
      have hu : γ t_s - z_s = (-R_η) • w_n := by
        dsimp only [w_n]; rw [smul_smul, neg_mul, mul_inv_cancel₀ hRη_pos.ne', neg_one_smul]; abel
      rw [hu, inner_smul_left, starRingEnd_apply, star_trivial]
    have hge : -(R_η * (ν * ‖deriv γ t_s‖ ^ 2)) ≤ ⟪γ t_s - z_s, deriv (deriv γ) t_s⟫ := by
      rw [hin_eq]; have hle_a := mul_le_mul_of_nonneg_left
        ((le_abs_self ⟪w_n, deriv (deriv γ) t_s⟫).trans hacc) hRη_pos.le
      linarith [show -R_η * ⟪w_n, deriv (deriv γ) t_s⟫ = -(R_η * ⟪w_n, deriv (deriv γ) t_s⟫)
        by ring]
    have h1 : R_η * ν < 1 := (mul_lt_mul_of_pos_right hRη_lt hν).trans_eq (inv_mul_cancel₀ hν.ne')
    have h2 : 0 < ‖deriv γ t_s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    have h3 : R_η * (ν * ‖deriv γ t_s‖ ^ 2) < ‖deriv γ t_s‖ ^ 2 := by
      rw [← mul_assoc]; exact (mul_lt_mul_of_pos_right h1 h2).trans_eq (one_mul _)
    dsimp only [D₂]; rw [real_inner_self_eq_norm_sq]; linarith
  have hsl := (hd2.tendsto_slope_zero_right).eventually (Ioi_mem_nhds hD2_pos)
  obtain ⟨δ_s, hδ_s, hsl_pos⟩ := Metric.mem_nhdsWithin_iff.mp hsl
  obtain ⟨r_m, hr_m, hlmax_b⟩ := Metric.eventually_nhds_iff.mp hlmax
  set δ₁ := min (min (δ_s / 2) (r_m / 2)) ((1 - t_s) / 2)
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (lt_min (by positivity) (by positivity)) (by linarith [hts_int.2])
  have hmono_h : StrictMonoOn h (Icc t_s (t_s + δ₁)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun s hs ↦ ?_
    · intro s hs; have hs_int : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hts_int.1, hs.1],
         by linarith [hs.2, min_le_right (min (δ_s / 2) (r_m / 2)) ((1 - t_s) / 2)]⟩
      exact (hd_h s hs_int).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hs; set u := s - t_s
      have hu_pos : 0 < u := by dsimp only [u]; linarith [hs.1]
      have hu_lt : dist u 0 < δ_s := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
        have : δ₁ ≤ δ_s / 2 := (min_le_left _ _).trans (min_le_left _ _)
        dsimp only [u]; linarith [hs.2]
      have hsp : 0 < u⁻¹ • (deriv h (t_s + u) - deriv h t_s) := hsl_pos ⟨hu_lt, hu_pos⟩
      rw [hdh_zero, sub_zero, smul_eq_mul, show t_s + u = s by dsimp only [u]; ring] at hsp
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hu_pos)).mp hsp
  have hgt : h t_s < h (t_s + δ₁) := hmono_h ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (by linarith)
  have hle : h (t_s + δ₁) ≤ h t_s := by
    refine hlmax_b ?_; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ₁_pos]
    have : δ₁ ≤ r_m / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  linarith

private lemma twoBalls_cutoff_extension {d_sep r r_end p_tan q_tan a_p b_p : ℝ}
    (hd : 0 < d_sep) (hptan_gt : d_sep < p_tan) (hr_end_pos : 0 < r_end) (hr_end_lt : r_end < r)
    (hab : a_p < b_p) (hptan_pos : 0 < p_tan) (hpt_re : p_tan - d_sep < r_end)
    (htan_r : (p_tan - d_sep) ^ 2 + q_tan ^ 2 = r ^ 2) (hqtan_pos : 0 < q_tan)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a_p b_p)) {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ_def : Γ = {w : EuclideanSpace ℝ (Fin 2) | a_p ≤ w 0 ∧ w 0 ≤ b_p ∧ w 1 = f (w 0)})
    (ha_re : ‖!₂[a_p, f a_p] - !₂[-d_sep, 0]‖ < r_end)
    (hb_re : ‖!₂[b_p, f b_p] - !₂[d_sep, 0]‖ < r_end) :
    ∃ f_ext : ℝ → ℝ, Continuous f_ext ∧ (∀ p ∈ Icc a_p b_p, f_ext p = f p) ∧
      (∀ p ∈ Icc (-d_sep - r_end) (d_sep + r_end),
        (!₂[p, f_ext p] ∈ Γ) ∨ (!₂[p, f_ext p] ∈
          Metric.closedBall !₂[-d_sep, 0] r_end ∪ Metric.closedBall !₂[d_sep, 0] r_end)) ∧
      (∀ {σ s : ℝ}, σ ^ 2 = 1 → s ^ 2 = 1 → s * p_tan ∉ Icc a_p b_p →
        -q_tan < σ * f_ext (s * p_tan)) := by
  have ha_lo : -d_sep - r_end < a_p := by
    have h1 := (coord_abs_sub_le_norm !₂[a_p, f a_p] !₂[-d_sep, 0]).1.trans_lt ha_re
    simp only [Fin.isValue, Matrix.cons_val_zero, sub_neg_eq_add] at h1
    linarith only [(abs_lt.mp h1).1]
  have hb_hi : b_p < d_sep + r_end := by
    have h1 := (coord_abs_sub_le_norm !₂[b_p, f b_p] !₂[d_sep, 0]).1.trans_lt hb_re
    simp only [Fin.isValue, Matrix.cons_val_zero] at h1; linarith only [(abs_lt.mp h1).2]
  set x_L : ℝ := if -p_tan < a_p then -p_tan else (a_p + (-d_sep - r_end)) / 2
  set x_R : ℝ := if b_p < p_tan then p_tan else (b_p + (d_sep + r_end)) / 2
  have hxL_lt_a : x_L < a_p := by dsimp only [x_L]; split_ifs with h <;> linarith only [h, ha_lo]
  have hxL_le_pt : x_L ≤ -p_tan := by
    dsimp only [x_L]; split_ifs with h <;> [exact le_rfl; linarith only [not_lt.mp h, hpt_re]]
  have hxL_gt : -d_sep - r_end < x_L := by
    dsimp only [x_L]; split_ifs with h <;> linarith only [hpt_re, ha_lo]
  have hb_lt_xR : b_p < x_R := by dsimp only [x_R]; split_ifs with h <;> linarith only [h, hb_hi]
  have hpt_le_xR : p_tan ≤ x_R := by
    dsimp only [x_R]; split_ifs with h <;> [exact le_rfl; linarith only [not_lt.mp h, hpt_re]]
  have hxR_lt : x_R < d_sep + r_end := by
    dsimp only [x_R]; split_ifs with h <;> linarith only [hpt_re, hb_hi]
  let clamp_ab : ℝ → ℝ := fun p ↦ max a_p (min b_p p)
  let cutoff : ℝ → ℝ := fun p ↦
    max 0 (min 1 (min ((p - x_L) / (a_p - x_L)) ((x_R - p) / (x_R - b_p))))
  let f_ext : ℝ → ℝ := fun p ↦ cutoff p * f (clamp_ab p)
  have hf_cont_ext : Continuous f_ext :=
    (continuous_const.max (continuous_const.min (((continuous_id.sub continuous_const).div_const
      _).min ((continuous_const.sub continuous_id).div_const _)))).mul
      (hf_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun _ ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩)
  have hf_ab : ∀ p ∈ Icc a_p b_p, f_ext p = f p := fun p ⟨hp1, hp2⟩ ↦ by
    have hc1 : 1 ≤ (p - x_L) / (a_p - x_L) :=
      (one_le_div (sub_pos.mpr hxL_lt_a)).mpr (by linarith only [hp1])
    have hc2 : 1 ≤ (x_R - p) / (x_R - b_p) :=
      (one_le_div (sub_pos.mpr hb_lt_xR)).mpr (by linarith only [hp2])
    have hcut : cutoff p = 1 := by
      dsimp only [cutoff]; rw [min_eq_left (le_min hc1 hc2), max_eq_right zero_le_one]
    have hcl : clamp_ab p = p := by dsimp only [clamp_ab]; rw [min_eq_right hp2, max_eq_right hp1]
    dsimp only [f_ext]; rw [hcut, hcl, one_mul]
  have hf_left : ∀ p ≤ x_L, f_ext p = 0 := fun p hp ↦ by
    have hcut : cutoff p = 0 := max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hp]) (by linarith only [hxL_lt_a]))))
    dsimp only [f_ext]; rw [hcut, zero_mul]
  have hf_right : ∀ p ≥ x_R, f_ext p = 0 := fun p hp ↦ by
    have hcut : cutoff p = 0 := max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [hp]) (by linarith only [hb_lt_xR]))))
    dsimp only [f_ext]; rw [hcut, zero_mul]
  have haxis_cb : ∀ (p s_c : ℝ), |p - s_c * d_sep| ≤ r_end →
      (!₂[p, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall !₂[s_c * d_sep, 0] r_end :=
    fun p s_c hle ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr_end_pos.le,
        norm_sq_vec2_sub_vec2, sub_self, zero_pow two_ne_zero, add_zero,
        ← sq_abs (p - s_c * d_sep)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hf_segL : ∀ p ∈ Icc x_L a_p,
      !₂[p, f_ext p] ∈ Metric.closedBall !₂[-d_sep, 0] r_end := fun p ⟨hp1, hp2⟩ ↦ by
    set α := (p - x_L) / (a_p - x_L)
    have hα0 : 0 ≤ α := div_nonneg (by linarith only [hp1]) (by linarith only [hxL_lt_a])
    have hα1 : α ≤ 1 := (div_le_one (sub_pos.mpr hxL_lt_a)).mpr (by linarith only [hp2])
    have hc2 : 1 ≤ (x_R - p) / (x_R - b_p) :=
      (one_le_div (sub_pos.mpr hb_lt_xR)).mpr (by linarith only [hp2, hab, hb_lt_xR])
    have hf_eq : f_ext p = α * f a_p := by
      have hcut : cutoff p = α := by
        dsimp only [cutoff, α]
        rw [min_eq_left (hα1.trans hc2), min_eq_right hα1, max_eq_right hα0]
      have hcl : clamp_ab p = a_p := by
        dsimp only [clamp_ab]; rw [min_eq_right (hp2.trans hab.le), max_eq_left hp2]
      dsimp only [f_ext]; rw [hcut, hcl]
    have hcomb : (!₂[p, f_ext p] : EuclideanSpace ℝ (Fin 2)) =
        (1 - α) • !₂[x_L, 0] + α • !₂[a_p, f a_p] := by
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change p = (1 - α) * x_L + α * a_p
        rw [show (1 - α) * x_L + α * a_p = x_L + α * (a_p - x_L) by ring]
        dsimp only [α]; rw [div_mul_cancel₀ _ (sub_pos.mpr hxL_lt_a).ne']; ring
      · simp [hf_eq]
    rw [hcomb]; exact (convex_closedBall !₂[-d_sep, 0] r_end)
      (by simpa using haxis_cb x_L (-1) (abs_le.mpr
        ⟨by linarith only [hxL_gt], by linarith only [hxL_le_pt, hptan_gt, hr_end_pos]⟩))
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact ha_re.le)
      (by linarith only [hα1]) hα0 (by ring)
  have hf_segR : ∀ p ∈ Icc b_p x_R,
      !₂[p, f_ext p] ∈ Metric.closedBall !₂[d_sep, 0] r_end := fun p ⟨hp1, hp2⟩ ↦ by
    set α := (x_R - p) / (x_R - b_p)
    have hα0 : 0 ≤ α := div_nonneg (by linarith only [hp2]) (by linarith only [hb_lt_xR])
    have hα1 : α ≤ 1 := (div_le_one (sub_pos.mpr hb_lt_xR)).mpr (by linarith only [hp1])
    have hc1 : 1 ≤ (p - x_L) / (a_p - x_L) :=
      (one_le_div (sub_pos.mpr hxL_lt_a)).mpr (by linarith only [hp1, hab, hxL_lt_a])
    have hf_eq : f_ext p = α * f b_p := by
      have hcut : cutoff p = α := by
        dsimp only [cutoff, α]
        rw [min_eq_right (hα1.trans hc1), min_eq_right hα1, max_eq_right hα0]
      have hcl : clamp_ab p = b_p := by
        dsimp only [clamp_ab]; rw [min_eq_left hp1, max_eq_right hab.le]
      dsimp only [f_ext]; rw [hcut, hcl]
    have hcomb : (!₂[p, f_ext p] : EuclideanSpace ℝ (Fin 2)) =
        (1 - α) • !₂[x_R, 0] + α • !₂[b_p, f b_p] := by
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change p = (1 - α) * x_R + α * b_p
        rw [show (1 - α) * x_R + α * b_p = x_R - α * (x_R - b_p) by ring]
        dsimp only [α]; rw [div_mul_cancel₀ _ (sub_pos.mpr hb_lt_xR).ne']; ring
      · simp [hf_eq]
    rw [hcomb]; exact (convex_closedBall !₂[d_sep, 0] r_end)
      (by simpa using haxis_cb x_R 1 (abs_le.mpr
        ⟨by linarith only [hpt_le_xR, hptan_gt, hr_end_pos], by linarith only [hxR_lt]⟩))
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hb_re.le)
      (by linarith only [hα1]) hα0 (by ring)
  have hf_cover : ∀ p ∈ Icc (-d_sep - r_end) (d_sep + r_end),
      (!₂[p, f_ext p] ∈ Γ) ∨ (!₂[p, f_ext p] ∈
        Metric.closedBall !₂[-d_sep, 0] r_end ∪ Metric.closedBall !₂[d_sep, 0] r_end) :=
    fun p ⟨hpl, hpr⟩ ↦ by
      rcases lt_or_ge p a_p with hpa | hpa
      · refine Or.inr (Or.inl ?_)
        rcases le_or_gt p x_L with hpx | hpx
        · rw [hf_left p hpx]; simpa using haxis_cb p (-1) (abs_le.mpr
            ⟨by linarith only [hpl], by linarith only [hpx, hxL_le_pt, hptan_gt, hr_end_pos]⟩)
        · exact hf_segL p ⟨hpx.le, hpa.le⟩
      · rcases le_or_gt p b_p with hpb | hpb
        · refine Or.inl ?_; rw [hΓ_def]; exact ⟨hpa, hpb, by simp [hf_ab p ⟨hpa, hpb⟩]⟩
        · refine Or.inr (Or.inr ?_)
          rcases le_or_gt p x_R with hpx | hpx
          · exact hf_segR p ⟨hpb.le, hpx⟩
          · rw [hf_right p hpx.le]; simpa using haxis_cb p 1 (abs_le.mpr
              ⟨by linarith only [hpx, hpt_le_xR, hptan_gt, hr_end_pos], by linarith only [hpr]⟩)
  refine ⟨f_ext, hf_cont_ext, hf_ab, hf_cover, fun {σ s} hσ2 hs hmem ↦ ?_⟩
  have hball_pt : ∀ (s_c p_v : ℝ),
      !₂[p_v, f_ext p_v] ∈ Metric.closedBall !₂[s_c * d_sep, 0] r_end →
      (p_v - s_c * d_sep) ^ 2 = (p_tan + d_sep) ^ 2 → -q_tan < σ * f_ext p_v :=
    fun s_c p_v hcb hsq_id ↦ by
      have h4pd : 0 < 4 * p_tan * d_sep := by positivity
      have hrend_sq : r_end ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr_end_lt hr_end_pos.le two_ne_zero
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hcb) 2
      rw [norm_sq_vec2_sub_vec2, sub_zero, hsq_id] at h1
      have hdiff : (p_tan + d_sep) ^ 2 - (p_tan - d_sep) ^ 2 = 4 * p_tan * d_sep := by ring
      have hsq2 : (f_ext p_v) ^ 2 < q_tan ^ 2 := by
        linarith only [h1, htan_r, h4pd, hrend_sq, hdiff]
      have habs_f : |σ * f_ext p_v| < q_tan := by
        rw [abs_mul, abs_eq_one_of_sq_eq_one hσ2, one_mul]
        exact (sq_lt_sq₀ (abs_nonneg _) hqtan_pos.le).mp (by rwa [sq_abs])
      linarith only [(abs_lt.mp habs_f).1]
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simp only [one_mul] at hmem ⊢
    by_cases hbp : b_p < p_tan
    · have hxR_eq : x_R = p_tan := ite_eq_left_iff.mpr fun h ↦ absurd hbp h
      rw [hf_right p_tan hxR_eq.le, mul_zero]; linarith only [hqtan_pos]
    · have hap : p_tan < a_p := by by_contra hle; exact hmem ⟨not_lt.mp hle, not_lt.mp hbp⟩
      exact hball_pt (-1) p_tan (by simpa using (hf_segL p_tan
        ⟨hxL_le_pt.trans (by linarith only [hptan_pos]), hap.le⟩)) (by ring)
  · simp only [neg_one_mul] at hmem ⊢
    by_cases hap : -p_tan < a_p
    · have hxL_eq : x_L = -p_tan := ite_eq_left_iff.mpr fun h ↦ absurd hap h
      rw [hf_left (-p_tan) hxL_eq.ge, mul_zero]; linarith only [hqtan_pos]
    · have hbp : b_p < -p_tan := by by_contra hge; exact hmem ⟨not_lt.mp hap, not_lt.mp hge⟩
      exact hball_pt 1 (-p_tan) (by simpa using (hf_segR (-p_tan)
        ⟨hbp.le, (by linarith only [hptan_pos] : -p_tan ≤ p_tan).trans hpt_le_xR⟩)) (by ring)

private lemma twoBalls_chamber_exit {ν d_sep r a δ δ_uc η_bot q_tan y_tb c₀ δ₂ η_q D_tb η_min
    r_wall r_end p_tan a_p b_p δ₁ σ : ℝ}
    (ha : a < 0) (hδ_pos : 0 < δ) (hδ₁_pos : 0 < δ₁) (hσ2 : σ ^ 2 = 1)
    (hqtan_pos : 0 < q_tan) (hc₀_pos : 0 < c₀) (hD_tb_pos : 0 < D_tb)
    (hδ₂_sq : (ν⁻¹ + δ₂) ^ 2 ≤ (ν⁻¹) ^ 2 + c₀ ^ 2 / 2)
    (htan_nu : p_tan ^ 2 + (q_tan + y_tb) ^ 2 = (ν⁻¹) ^ 2) (hptan_pos : 0 < p_tan)
    (hpt_re : p_tan - d_sep < r_end) (hη_bot_pos : 0 < η_bot)
    (hy_tb_pos : 0 < y_tb) (hD_tb_def : D_tb = 2 * q_tan + 4 * y_tb + 1)
    (hη_q_bds : η_q ≤ q_tan / 2 ∧ η_q ≤ c₀ ^ 2 / (2 * D_tb)) (hη_min_eq : η_min = min η_bot η_q)
    (hr_wall_eq : r_wall = Real.sqrt ((p_tan - d_sep) ^ 2 + (q_tan - η_min) ^ 2))
    (hδ₁_bds : δ₁ ≤ 1 ∧ δ₁ ≤ δ / 8 ∧ δ₁ ≤ δ_uc / 2 ∧
      δ₁ ≤ (r - r_end) / 4 ∧ δ₁ ≤ (d_sep + r_end - p_tan) / 2 ∧ δ₁ ≤ (r - r_wall) / 4)
    {f : ℝ → ℝ} {Γ : Set (EuclideanSpace ℝ (Fin 2))} {f_ext : ℝ → ℝ}
    (hf_ext_cont : Continuous f_ext) (hf_ext_ab : ∀ p ∈ Icc a_p b_p, f_ext p = f p)
    (hf_ext_cover : ∀ p ∈ Icc (-d_sep - r_end) (d_sep + r_end), (!₂[p, f_ext p] ∈ Γ) ∨
      (!₂[p, f_ext p] ∈ Metric.closedBall !₂[-d_sep, 0] r_end ∪
        Metric.closedBall !₂[d_sep, 0] r_end))
    (hwall_prop : ∀ s : ℝ, s ^ 2 = 1 →
      (s * p_tan ∈ Icc a_p b_p ∧ -q_tan ≤ σ * f_ext (s * p_tan)) ∨
      (s * p_tan ∉ Icc a_p b_p ∧ -q_tan < σ * f_ext (s * p_tan)))
    {η_w : ℝ → ℝ} (hηw_in : ∀ s : ℝ, s * p_tan ∈ Icc a_p b_p → η_w s = min (q_tan / 2) (δ / 4))
    (hηw_out : ∀ s : ℝ, s * p_tan ∉ Icc a_p b_p →
      η_w s = min (q_tan / 2) ((σ * f_ext (s * p_tan) + q_tan) / 2))
    (hη_bot_eq : η_bot = min (η_w 1) (η_w (-1)))
    (huc_f : ∀ u ∈ Icc (-p_tan - 1) (p_tan + 1), ∀ v ∈ Icc (-p_tan - 1) (p_tan + 1),
      dist u v < δ_uc → dist (f_ext u) (f_ext v) < min (η_bot / 2) (δ / 8))
    (hΓ_def : Γ = {w : EuclideanSpace ℝ (Fin 2) | a_p ≤ w 0 ∧ w 0 ≤ b_p ∧ w 1 = f (w 0)})
    (hSu_O : twoBallsObstacle d_sep r ≠ Set.univ) {y y' : EuclideanSpace ℝ (Fin 2)} {y_c : ℝ}
    (hyc : y_tb + c₀ ≤ y_c)
    (hy : y ∈ {w : EuclideanSpace ℝ (Fin 2) | |w 0| ≤ p_tan ∧ σ * f_ext (w 0) ≤ σ * w 1})
    (hy'_cb : ‖y' - !₂[0, -σ * y_c]‖ ≤ ν⁻¹ + δ₂) (hy'y : ‖y' - y‖ ≤ δ₁)
    (hy'_out : y' ∉ {w : EuclideanSpace ℝ (Fin 2) | |w 0| ≤ p_tan ∧ σ * f_ext (w 0) ≤ σ * w 1}) :
    y' ∈ Metric.thickening δ Γ ∨ δ₁ < signedDistPlateau a (twoBallsObstacle d_sep r) y' := by
  rcases hδ₁_bds with ⟨hδ₁_le1, hδ₁_lt_δ, hδ₁_uc, hδ₁_re, hδ₁_dr, hδ₁_rw⟩
  rcases hη_q_bds with ⟨hη_q_le1, hη_q_le2⟩
  have hcy : |y' 0 - y 0| ≤ δ₁ ∧ |y' 1 - y 1| ≤ δ₁ :=
    ⟨(coord_abs_sub_le_norm y' y).1.trans hy'y, (coord_abs_sub_le_norm y' y).2.trans hy'y⟩
  have hy'0_bd : |y' 0| ≤ p_tan + δ₁ := by
    have htri : |y' 0| ≤ |y' 0 - y 0| + |y 0| := by
      calc |y' 0| = |(y' 0 - y 0) + y 0| := by ring_nf
        _ ≤ |y' 0 - y 0| + |y 0| := abs_add_le _ _
    linarith only [htri, hy.1, hcy.1]
  have hσ_a : |σ| = 1 := abs_eq_one_of_sq_eq_one hσ2
  by_cases hy'_f : σ * y' 1 < σ * f_ext (y' 0)
  · let g_seg : ℝ → ℝ := fun s ↦
      σ * (((1 - s) • y + s • y') 1 - f_ext (((1 - s) • y + s • y') 0))
    have hg_cont : Continuous g_seg := by
      have hseg : Continuous (fun s : ℝ ↦ (1 - s) • y + s • y') :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hseg).sub
        (hf_ext_cont.comp ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hseg)))
    have hg0 : 0 ≤ g_seg 0 := by
      change 0 ≤ σ * (((1 - (0 : ℝ)) • y + (0 : ℝ) • y') 1 -
        f_ext (((1 - (0 : ℝ)) • y + (0 : ℝ) • y') 0))
      simp only [sub_zero, one_smul, zero_smul, add_zero]; linarith only [hy.2]
    have hg1 : g_seg 1 ≤ 0 := by
      change σ * (((1 - (1 : ℝ)) • y + (1 : ℝ) • y') 1 -
        f_ext (((1 - (1 : ℝ)) • y + (1 : ℝ) • y') 0)) ≤ 0
      simp only [sub_self, zero_smul, one_smul, zero_add]; linarith only [hy'_f]
    obtain ⟨s₀, hs₀, hgs₀⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn ⟨hg1, hg0⟩
    set w_m : EuclideanSpace ℝ (Fin 2) := (1 - s₀) • y + s₀ • y'
    have hwm1 : w_m 1 = f_ext (w_m 0) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hgs₀).resolve_left (ne_zero_of_sq_eq_one hσ2))
    have hwm_eq : (!₂[w_m 0, f_ext (w_m 0)] : EuclideanSpace ℝ (Fin 2)) = w_m := by
      ext i; fin_cases i <;> simp [hwm1]
    have hy'wm : ‖y' - w_m‖ ≤ δ₁ := by
      have hsub : y' - w_m = (1 - s₀) • (y' - y) := by dsimp only [w_m]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs₀.2)]
      exact (mul_le_mul_of_nonneg_left hy'y (sub_nonneg.mpr hs₀.2)).trans
        (mul_le_of_le_one_left hδ₁_pos.le (sub_le_self 1 hs₀.1))
    have hwm0_in : w_m 0 ∈ Icc (-d_sep - r_end) (d_sep + r_end) := by
      have h1 : w_m 0 = (1 - s₀) * y 0 + s₀ * y' 0 := by simp [w_m]
      have hy0 := abs_le.mp hy.1; have hy'0 := abs_le.mp hy'0_bd
      have h1ms₀ : 0 ≤ 1 - s₀ := sub_nonneg.mpr hs₀.2
      have hbd_dr : p_tan + δ₁ ≤ d_sep + r_end := by linarith only [hδ₁_dr, hpt_re]
      refine ⟨?_, ?_⟩ <;> rw [h1]
      · calc -d_sep - r_end ≤ -(p_tan + δ₁) := by linarith only [hbd_dr]
          _ = (1 - s₀) * (-(p_tan + δ₁)) + s₀ * (-(p_tan + δ₁)) := by ring
          _ ≤ (1 - s₀) * y 0 + s₀ * y' 0 := add_le_add
              (mul_le_mul_of_nonneg_left (by linarith only [hy0.1, hδ₁_pos]) h1ms₀)
              (mul_le_mul_of_nonneg_left hy'0.1 hs₀.1)
      · calc (1 - s₀) * y 0 + s₀ * y' 0
            ≤ (1 - s₀) * (p_tan + δ₁) + s₀ * (p_tan + δ₁) := add_le_add
              (mul_le_mul_of_nonneg_left (by linarith only [hy0.2, hδ₁_pos]) h1ms₀)
              (mul_le_mul_of_nonneg_left hy'0.2 hs₀.1)
          _ = p_tan + δ₁ := by ring
          _ ≤ d_sep + r_end := hbd_dr
    rcases hf_ext_cover (w_m 0) hwm0_in with hG | hcb
    · rw [hwm_eq] at hG; exact Or.inl (Metric.mem_thickening_iff.mpr ⟨w_m, hG, by
        rw [dist_eq_norm]; exact hy'wm.trans_lt (hδ₁_lt_δ.trans_lt (by linarith only [hδ_pos]))⟩)
    · rw [hwm_eq] at hcb
      have hball_side : ∀ (c_b : EuclideanSpace ℝ (Fin 2)), w_m ∈ Metric.closedBall c_b r_end →
          Metric.ball y' (r - r_end - δ₁) ⊆ Metric.ball c_b r := fun c_b hcb' u hu ↦
        Metric.mem_ball.mpr (by
          have hdyw : dist y' w_m ≤ δ₁ := dist_eq_norm y' w_m ▸ hy'wm
          linarith only [dist_triangle u y' w_m, dist_triangle u w_m c_b, Metric.mem_ball.mp hu,
            hdyw, Metric.mem_closedBall.mp hcb'])
      refine Or.inr (lt_signedDistPlateau_of_ball_subset (r := r - r_end - δ₁) ha hδ₁_pos
        (by linarith only [hδ₁_re, hδ₁_pos]) hSu_O ?_)
      rcases hcb with hcbL | hcbR
      · exact (hball_side _ hcbL).trans (fun u hu ↦ Or.inl hu)
      · exact (hball_side _ hcbR).trans (fun u hu ↦ Or.inr hu)
  · have hy'_f_ge : σ * f_ext (y' 0) ≤ σ * y' 1 := not_lt.mp hy'_f
    have hy'0_gt : p_tan < |y' 0| := by by_contra hle; exact hy'_out ⟨not_lt.mp hle, hy'_f_ge⟩
    let s : ℝ := if 0 ≤ y' 0 then 1 else -1
    have hs2 : s ^ 2 = 1 := sign_sq_eq_one (y' 0)
    have hs_abs : s * y' 0 = |y' 0| := sign_mul_self_eq_abs (y' 0)
    have hdist_wall : |y' 0 - s * p_tan| ≤ δ₁ := by
      have h1 : s * (y' 0 - s * p_tan) = |y' 0| - p_tan := by
        calc s * (y' 0 - s * p_tan) = s * y' 0 - s ^ 2 * p_tan := by ring
          _ = |y' 0| - p_tan := by rw [hs_abs, hs2, one_mul]
      have h2 : |y' 0 - s * p_tan| = |y' 0| - p_tan := by
        rw [← one_mul |y' 0 - s * p_tan|, ← abs_eq_one_of_sq_eq_one hs2, ← abs_mul, h1,
          abs_of_pos (by linarith only [hy'0_gt])]
      have hsub_le : |y' 0| - p_tan ≤ |y 0 - y' 0| + |y 0| - p_tan := by
        have := abs_sub_le (y' 0) (y 0) 0; simp only [sub_zero] at this
        rw [abs_sub_comm (y' 0) (y 0)] at this; linarith only [this]
      rw [abs_sub_comm] at hsub_le; linarith only [h2, hsub_le, hy.1, hcy.1]
    have hf_diff : |σ * f_ext (y' 0) - σ * f_ext (s * p_tan)| < min (η_bot / 2) (δ / 8) := by
      rw [← mul_sub, abs_mul, hσ_a, one_mul, ← Real.dist_eq]
      refine huc_f (y' 0) ?_ (s * p_tan) ?_ ?_
      · have hbd := abs_le.mp hy'0_bd
        exact ⟨by linarith only [hbd.1, hδ₁_le1], by linarith only [hbd.2, hδ₁_le1]⟩
      · rcases sq_eq_one_iff.mp hs2 with hs1 | hs1 <;> rw [hs1] <;>
          exact ⟨by linarith only [hptan_pos], by linarith only [hptan_pos]⟩
      · rw [Real.dist_eq]; linarith only [hdist_wall, hδ₁_uc, hδ₁_pos]
    by_cases hy'_bot : σ * y' 1 < -q_tan + η_bot
    · refine Or.inl ?_
      have hη_le_s : η_bot ≤ η_w s := by
        rw [hη_bot_eq]; rcases sq_eq_one_iff.mp hs2 with hs1 | hs1 <;>
          rw [hs1] <;> [exact min_le_left _ _; exact min_le_right _ _]
      rcases hwall_prop s hs2 with ⟨hm_s, hlb_s⟩ | ⟨hnm_s, _⟩
      · have hw_G : (!₂[s * p_tan, f_ext (s * p_tan)] : EuclideanSpace ℝ (Fin 2)) ∈ Γ := by
          rw [hΓ_def]; exact ⟨hm_s.1, hm_s.2, by simp [hf_ext_ab _ hm_s]⟩
        have hη_le_δ : η_bot ≤ δ / 4 := hη_le_s.trans ((hηw_in s hm_s) ▸ min_le_right _ _)
        have hy'1_diff : |y' 1 - f_ext (s * p_tan)| < δ / 2 := by
          have heq : |y' 1 - f_ext (s * p_tan)| = |σ * y' 1 - σ * f_ext (s * p_tan)| := by
            rw [← mul_sub, abs_mul, hσ_a, one_mul]
          rw [heq, abs_lt]; have hfd := abs_lt.mp (hf_diff.trans_le (min_le_right _ _))
          exact ⟨by linarith only [hy'_f_ge, hfd.1, hδ_pos],
            by linarith only [hy'_bot, hlb_s, hη_le_δ, hδ_pos]⟩
        refine Metric.mem_thickening_iff.mpr ⟨!₂[s * p_tan, f_ext (s * p_tan)], hw_G, ?_⟩
        have htri : dist y' !₂[s * p_tan, f_ext (s * p_tan)] ≤
            |y' 0 - s * p_tan| + |y' 1 - f_ext (s * p_tan)| := by
          rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_sub_fin2]
          have h0 : 0 ≤ 2 * |y' 0 - s * p_tan| * |y' 1 - f_ext (s * p_tan)| := by positivity
          nlinarith only [h0, sq_abs (y' 0 - s * p_tan), sq_abs (y' 1 - f_ext (s * p_tan))]
        linarith only [htri, hdist_wall, hδ₁_lt_δ, hy'1_diff, hδ_pos]
      · exfalso
        have h2η : 2 * η_bot ≤ σ * f_ext (s * p_tan) + q_tan := by
          have : η_bot ≤ (σ * f_ext (s * p_tan) + q_tan) / 2 :=
            hη_le_s.trans ((hηw_out s hnm_s) ▸ min_le_right _ _)
          linarith only [this]
        have hfd_b := abs_lt.mp (hf_diff.trans_le (min_le_left _ _))
        linarith only [hy'_bot, hy'_f_ge, hfd_b.1, h2η, hη_bot_pos]
    · refine Or.inr ?_
      have hy'1_lo : -q_tan + η_bot ≤ σ * y' 1 := not_lt.mp hy'_bot
      have hy'1_hi : σ * y' 1 ≤ q_tan - η_q := by
        rcases le_or_gt (σ * y' 1) 0 with hnp | hpos
        · linarith only [hnp, hη_q_le1, hqtan_pos]
        · have hcb_sq : y' 0 ^ 2 + (σ * y' 1 + y_c) ^ 2 ≤ (ν⁻¹ + δ₂) ^ 2 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hy'_cb 2
            rw [norm_sq_sub_fin2, sub_zero] at h1
            rwa [show y' 1 - -σ * y_c = y' 1 - σ * (-y_c) by ring,
              sq_sub_mul_of_sq_eq_one hσ2, sub_neg_eq_add] at h1
          have hyc_sq : (σ * y' 1 + y_tb) ^ 2 + c₀ ^ 2 ≤ (σ * y' 1 + y_c) ^ 2 := by
            have h2 := pow_le_pow_left₀ (by positivity) (by linarith only [hyc] :
              σ * y' 1 + y_tb + c₀ ≤ σ * y' 1 + y_c) 2
            have h3 : 0 ≤ 2 * (σ * y' 1 + y_tb) * c₀ := by positivity
            have hid : (σ * y' 1 + y_tb + c₀) ^ 2 =
                (σ * y' 1 + y_tb) ^ 2 + c₀ ^ 2 + 2 * (σ * y' 1 + y_tb) * c₀ := by ring
            linarith only [h2, h3, hid]
          have hpt_sq : p_tan ^ 2 ≤ y' 0 ^ 2 := by
            rw [← sq_abs (y' 0)]; exact pow_le_pow_left₀ hptan_pos.le hy'0_gt.le 2
          have hsum_bd : (σ * y' 1 + y_tb) ^ 2 ≤ (q_tan + y_tb) ^ 2 - c₀ ^ 2 / 2 := by
            linarith only [hcb_sq, hyc_sq, hpt_sq, hδ₂_sq, htan_nu]
          have hpos_diff : 0 < q_tan - σ * y' 1 := by
            have hlt : (σ * y' 1 + y_tb) ^ 2 < (q_tan + y_tb) ^ 2 := by
              linarith only [hsum_bd, sq_pos_of_pos hc₀_pos]
            linarith only [(sq_lt_sq₀ (by positivity) (by positivity)).mp hlt]
          have hgap : c₀ ^ 2 / 2 ≤ (q_tan - σ * y' 1) * D_tb := by
            have hid : (q_tan + y_tb) ^ 2 - (σ * y' 1 + y_tb) ^ 2 =
                (q_tan - σ * y' 1) * (q_tan + σ * y' 1 + 2 * y_tb) := by ring
            calc c₀ ^ 2 / 2
                ≤ (q_tan + y_tb) ^ 2 - (σ * y' 1 + y_tb) ^ 2 := by linarith only [hsum_bd]
              _ = (q_tan - σ * y' 1) * (q_tan + σ * y' 1 + 2 * y_tb) := hid
              _ ≤ (q_tan - σ * y' 1) * D_tb := mul_le_mul_of_nonneg_left
                  (by linarith only [hD_tb_def, hpos_diff, hy_tb_pos]) hpos_diff.le
          have hη_D : η_q * D_tb ≤ c₀ ^ 2 / 2 :=
            (mul_le_mul_of_nonneg_right hη_q_le2 hD_tb_pos.le).trans_eq
              (by field_simp [hD_tb_pos.ne'])
          linarith only [le_of_mul_le_mul_right (hη_D.trans hgap) hD_tb_pos]
      have hy'1_abs : |y' 1| ≤ q_tan - η_min := by
        rw [show |y' 1| = |σ * y' 1| by rw [abs_mul, hσ_a, one_mul], abs_le, hη_min_eq]
        exact ⟨by linarith only [hy'1_lo, min_le_left η_bot η_q],
          by linarith only [hy'1_hi, min_le_right η_bot η_q]⟩
      have hr_wall_nn : 0 ≤ r_wall := hr_wall_eq ▸ Real.sqrt_nonneg _
      have hy'_dist_c : ‖y' - !₂[s * d_sep, 0]‖ ≤ r_wall + δ₁ := by
        let w_proj : EuclideanSpace ℝ (Fin 2) := !₂[s * p_tan, y' 1]
        have hw_norm : ‖w_proj - !₂[s * d_sep, 0]‖ ≤ r_wall := by
          rw [← sq_le_sq₀ (norm_nonneg _) hr_wall_nn]; dsimp only [w_proj]
          rw [norm_sq_vec2_sub_vec2, sub_zero, hr_wall_eq, Real.sq_sqrt (by positivity)]
          have hx_id : (s * p_tan - s * d_sep) ^ 2 = (p_tan - d_sep) ^ 2 := by
            rw [← mul_sub, mul_pow, hs2, one_mul]
          have hy_le : y' 1 ^ 2 ≤ (q_tan - η_min) ^ 2 := by
            rw [← sq_abs (y' 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hy'1_abs 2
          linarith only [hx_id, hy_le]
        have hy'w_norm : ‖y' - w_proj‖ ≤ δ₁ := by
          have hsq : ‖y' - w_proj‖ ^ 2 = (y' 0 - s * p_tan) ^ 2 := by
            dsimp only [w_proj]; rw [norm_sq_sub_fin2, sub_self, zero_pow two_ne_zero, add_zero]
          have h1 : ‖y' - w_proj‖ = |y' 0 - s * p_tan| := by
            rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
          linarith only [h1, hdist_wall]
        calc ‖y' - !₂[s * d_sep, 0]‖ = ‖(y' - w_proj) + (w_proj - !₂[s * d_sep, 0])‖ := by abel_nf
          _ ≤ ‖y' - w_proj‖ + ‖w_proj - !₂[s * d_sep, 0]‖ := norm_add_le _ _
          _ ≤ r_wall + δ₁ := by linarith only [hy'w_norm, hw_norm]
      refine lt_signedDistPlateau_of_ball_subset (r := r - (r_wall + δ₁)) ha hδ₁_pos
        (by linarith only [hδ₁_rw, hr_wall_nn, hδ₁_pos]) hSu_O fun u hu ↦ ?_
      have hdyc : dist y' !₂[s * d_sep, 0] ≤ r_wall + δ₁ :=
        dist_eq_norm y' !₂[s * d_sep, 0] ▸ hy'_dist_c
      have hu_c : dist u !₂[s * d_sep, 0] < r := by
        linarith only [dist_triangle u y' !₂[s * d_sep, 0], Metric.mem_ball.mp hu, hdyc]
      rcases sq_eq_one_iff.mp hs2 with hs1 | hs1 <;> rw [hs1] at hu_c <;>
        [exact Or.inr (by simpa using hu_c); exact Or.inl (by simpa using hu_c)]

/-- Paul's discrete lower game bound for the Two Small Balls obstacle (`\label{prop:twoBalls}`,
`0_main.tex:1155-1209`). -/
theorem twoBalls_paul_gameValue_bound {ν d_sep r a : ℝ} (hν : 0 < ν) (hd : 0 < d_sep)
    (hr : 0 < r) (ha : a < 0)
    {D0 : Set (EuclideanSpace ℝ (Fin 2))} (hD0_open : IsOpen D0)
    (hSub : twoBallsObstacle d_sep r ⊆ D0) (hA1 : CondA1 ν D0) (hA2 : CondA2 ν d_sep r D0)
    {ψPlus : EuclideanSpace ℝ (Fin 2) → ℝ} (hψp_cont : Continuous ψPlus)
    (hψp_pos : ∃ m_plus > 0, ∀ y, m_plus ≤ ψPlus y)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (nuHull ν (twoBallsObstacle d_sep r))) :
    ∃ τ > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ t > τ, ∀ ε ∈ Set.Ioo 0 ε₀,
      c ≤ gameValue ν (signedDistPlateau a (twoBallsObstacle d_sep r)) ψPlus
        (signedDistPlateau a D0) 0 x t ε := by
  have hdr : d_sep + r < ν⁻¹ := twoBalls_d_add_r_lt hd hr hSub hA1
  obtain ⟨_, _, _, hD0_ball⟩ := (condA1_iff ν D0).mp hA1
  obtain ⟨a_p, b_p, f, hab, hΓ_L, ha_ball, hb_ball, hΓ_D0⟩ := (condA2_iff ν d_sep r D0).mp hA2
  obtain ⟨m_plus, hm_plus_pos, hm_plus⟩ := hψp_pos
  set OMinus := twoBallsObstacle d_sep r; set ψMinus := signedDistPlateau a OMinus
  set u0 := signedDistPlateau a D0; have hSu_D0 : D0 ≠ Set.univ := ne_univ_of_subset_ball hD0_ball
  have hSu_O : OMinus ≠ Set.univ := ne_univ_of_subset_ball (hSub.trans hD0_ball)
  by_cases hxO : x ∈ OMinus
  · have hpos_x : 0 < ψMinus x :=
      (setOf_pos_signedDistPlateau ha (isOpen_twoBallsObstacle d_sep r)).symm.subset hxO
    exact ⟨1, one_pos, ψMinus x / 2, half_pos hpos_x, 1, one_pos, fun t ht ε hε ↦
      (half_lt_self hpos_x).le.trans
        (psiMinus_le_gameValue_of_pos ν ψMinus ψPlus u0 0 x (one_pos.trans ht) hε.1)⟩
  · set Γ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {w : EuclideanSpace ℝ (Fin 2) | a_p ≤ w 0 ∧ w 0 ≤ b_p ∧ w 1 = f (w 0)}
    obtain ⟨γ, hγ, hΓ_eq⟩ := (mem_curveClassL_iff ν Γ).mp hΓ_L
    obtain ⟨hΓ_cp, hf_cont, hγ0_end, hγ1_end⟩ := graph_curve_props hab rfl hγ hΓ_eq
    have hΓ_ne : Γ.Nonempty := ⟨!₂[a_p, f a_p], le_rfl, hab.le, by simp⟩
    obtain ⟨δ_D0, _, hth_D0⟩ := exists_thickening_subset_of_isCompact_isOpen hΓ_cp hD0_open hΓ_D0
    have hγ0_O : γ 0 ∈ OMinus := by
      rcases hγ0_end with h | h <;> rw [h] <;> [exact Or.inl ha_ball; exact Or.inr hb_ball]
    have hγ1_O : γ 1 ∈ OMinus := by
      rcases hγ1_end with h | h <;> rw [h] <;> [exact Or.inl ha_ball; exact Or.inr hb_ball]
    obtain ⟨r_e0, _, hb_e0⟩ := Metric.isOpen_iff.mp (isOpen_twoBallsObstacle d_sep r) _ hγ0_O
    obtain ⟨r_e1, _, hb_e1⟩ := Metric.isOpen_iff.mp (isOpen_twoBallsObstacle d_sep r) _ hγ1_O
    set δ : ℝ := min (δ_D0 / 3) (min (r_e0 / 4) (r_e1 / 4)); have hδ_pos : 0 < δ := by positivity
    have h2δ_D0 : Metric.thickening (2 * δ) Γ ⊆ D0 := fun y hy ↦ hth_D0 <| by
      obtain ⟨w, hw, hyw⟩ := Metric.mem_thickening_iff.mp hy
      exact Metric.mem_thickening_iff.mpr ⟨w, hw,
        by linarith only [min_le_left (δ_D0 / 3) (min (r_e0 / 4) (r_e1 / 4)), hyw, hδ_pos]⟩
    have h3δ_0 : Metric.ball (γ 0) (3 * δ) ⊆ OMinus := (Metric.ball_subset_ball (by
      linarith only [(min_le_right (δ_D0 / 3) _).trans (min_le_left (r_e0 / 4) (r_e1 / 4)),
        hδ_pos])).trans hb_e0
    have h3δ_1 : Metric.ball (γ 1) (3 * δ) ⊆ OMinus := (Metric.ball_subset_ball (by
      linarith only [(min_le_right (δ_D0 / 3) _).trans (min_le_right (r_e0 / 4) (r_e1 / 4)),
        hδ_pos])).trans hb_e1
    obtain ⟨ε_gh, hε_gh, hghose⟩ := lem_ghose_repaired hν hγ hδ_pos (by linarith : δ < 2 * δ)
    have htube_step_core : ∀ ε ∈ Ioo 0 ε_gh, ∀ y ∈ Metric.thickening δ Γ,
        δ / 2 ≤ ψMinus y ∨ ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2))
          (w : EuclideanSpace ℝ (Fin 2)), Orthonormal ℝ v ∧ ‖w‖ = 1 ∧
          ∀ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ Metric.thickening δ Γ :=
      fun ε hε y hy ↦ by
      by_cases hy_end : y ∈ Metric.ball (γ 0) (2 * δ) ∪ Metric.ball (γ 1) (2 * δ)
      · refine Or.inl (lt_signedDistPlateau_of_ball_subset ha (half_pos hδ_pos)
          (half_lt_self hδ_pos) hSu_O ?_).le
        rcases hy_end with h0 | h1
        · exact fun u hu ↦ h3δ_0 (Metric.mem_ball.mpr
            (by linarith [dist_triangle u y (γ 0), Metric.mem_ball.mp hu, Metric.mem_ball.mp h0]))
        · exact fun u hu ↦ h3δ_1 (Metric.mem_ball.mpr
            (by linarith [dist_triangle u y (γ 1), Metric.mem_ball.mp hu, Metric.mem_ball.mp h1]))
      · obtain ⟨xHat, v, w, hstrat⟩ := exists_isGammaTubeStrategy ν hΓ_ne hΓ_cp y
        have hp_d := (isPaulConcentric_def _ _ v w).mp ((isGammaTubeStrategy_def _ _ _ _ _ _).mp
          hstrat).2.2
        refine Or.inr ⟨v, w, hp_d.1, hp_d.2.1, fun b ↦ ?_⟩
        rw [hΓ_eq] at hy ⊢
        exact hghose ε hε y xHat v w b (hΓ_eq ▸ hstrat) ⟨hy, hy_end⟩
    by_cases hx_tube : x ∈ Metric.thickening δ Γ
    · set c₂ := min (δ / 2) m_plus
      refine ⟨1, one_pos, c₂, lt_min (half_pos hδ_pos) hm_plus_pos, ε_gh, hε_gh,
        fun t _ ε hε ↦ ?_⟩
      let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Metric.thickening δ Γ
      have hS0 : ∀ y ∈ S 0, c₂ ≤ u0 y := fun y hy ↦ (min_le_left _ _).trans
        ((half_lt_self hδ_pos).le.trans
          (le_signedDistPlateau_of_thickening_subset ha hδ_pos hSu_D0 h2δ_D0 hy))
      have hS_step : ∀ k : ℕ, ∀ y ∈ S (k + 1), c₂ ≤ ψMinus y ∨
          (c₂ ≤ ψPlus y ∧ ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2))
            (w : EuclideanSpace ℝ (Fin 2)), Orthonormal ℝ v ∧ ‖w‖ = 1 ∧
            ∀ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ S k) := fun _ y hy ↦ by
        rcases htube_step_core ε hε y hy with hq | ⟨v, w, hv, hw, hst⟩ <;>
          [exact Or.inl ((min_le_left _ _).trans hq);
           exact Or.inr ⟨(min_le_right _ _).trans (hm_plus y), v, w, hv, hw, hst⟩]
      rw [gameValue_def]
      exact le_gameValueRounds_of_paul_invariant hν.le (by decide)
        (local_bounded_pair_of_continuous (continuous_signedDistPlateau a OMinus) hψp_cont)
        (local_bounded_of_continuous (continuous_signedDistPlateau a D0)) hε.1.le
        S hS0 hS_step (numRounds t ε) x hx_tube
    · set R_c := ν⁻¹ - r; set y_tb := Real.sqrt (R_c ^ 2 - d_sep ^ 2)
      set p_tan := d_sep * ν⁻¹ / R_c; set q_tan := y_tb * r / R_c
      obtain ⟨hptan_gt, hptan_lt_dr, _, htan_r, htan_nu⟩ := twoBalls_tangent_ids hd hr hdr
      have hRc_pos : 0 < R_c := hd.trans (by dsimp only [R_c]; linarith)
      have hy_tb_pos : 0 < y_tb := Real.sqrt_pos.mpr
        (sub_pos.mpr (pow_lt_pow_left₀ (by dsimp only [R_c]; linarith) hd.le two_ne_zero))
      have hptan_pos : 0 < p_tan := hd.trans hptan_gt; have hqtan_pos : 0 < q_tan := by positivity
      obtain ⟨hx_bneg, hx_bpos, hx0_lt_ptan⟩ := twoBalls_interior_nuHull_props hν hd hr hdr hx hxO
      set r_raw := max (p_tan - d_sep)
        (max ‖!₂[a_p, f a_p] - !₂[-d_sep, 0]‖ ‖!₂[b_p, f b_p] - !₂[d_sep, 0]‖)
      have hr_raw_lt : r_raw < r := max_lt hptan_lt_dr (max_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using ha_ball)
        (by simpa [Metric.mem_ball, dist_eq_norm] using hb_ball))
      set r_end := (r_raw + r) / 2
      have hr_end_gt : r_raw < r_end := by dsimp only [r_end]; linarith only [hr_raw_lt]
      have hr_end_lt : r_end < r := by dsimp only [r_end]; linarith only [hr_raw_lt]
      have hpt_re : p_tan - d_sep < r_end := (le_max_left _ _).trans_lt hr_end_gt
      have hr_end_pos : 0 < r_end := by linarith only [hptan_gt, hpt_re]
      obtain ⟨f_ext, hf_ext_cont, hf_ext_ab, hf_ext_cover, hwall_out⟩ :=
        twoBalls_cutoff_extension hd hptan_gt hr_end_pos hr_end_lt hab hptan_pos hpt_re htan_r
          hqtan_pos hf_cont rfl
          (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr_end_gt)
          (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hr_end_gt)
      have hx1_ne : x 1 ≠ f_ext (x 0) := fun heq ↦ by
        have hx_pt : (!₂[x 0, f_ext (x 0)] : EuclideanSpace ℝ (Fin 2)) = x := by
          ext i; fin_cases i <;> simp [heq]
        have hx0_in : x 0 ∈ Icc (-d_sep - r_end) (d_sep + r_end) := by
          have := abs_lt.mp hx0_lt_ptan
          exact ⟨by linarith only [this.1, hpt_re], by linarith only [this.2, hpt_re]⟩
        rcases hf_ext_cover (x 0) hx0_in with hG | (hcbL | hcbR)
        · rw [hx_pt] at hG; exact hx_tube (Metric.self_subset_thickening hδ_pos Γ hG)
        · rw [hx_pt] at hcbL; exact hxO (Or.inl (Metric.mem_ball.mpr
            ((Metric.mem_closedBall.mp hcbL).trans_lt hr_end_lt)))
        · rw [hx_pt] at hcbR; exact hxO (Or.inr (Metric.mem_ball.mpr
            ((Metric.mem_closedBall.mp hcbR).trans_lt hr_end_lt)))
      let σ : ℝ := if f_ext (x 0) < x 1 then 1 else -1
      have hσ2 : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
      have hx_ch_strict : σ * f_ext (x 0) < σ * x 1 := by
        dsimp only [σ]; split_ifs with h <;>
          [linarith only [h]; linarith only [lt_of_le_of_ne (not_lt.mp h) hx1_ne]]
      have hx_ball_σ : x ∈ Metric.ball !₂[0, -σ * y_tb] ν⁻¹ := by
        dsimp only [σ]; split_ifs <;> [simpa using hx_bneg; simpa using hx_bpos]
      have hwall_prop : ∀ s : ℝ, s ^ 2 = 1 →
          (s * p_tan ∈ Icc a_p b_p ∧ -q_tan ≤ σ * f_ext (s * p_tan)) ∨
          (s * p_tan ∉ Icc a_p b_p ∧ -q_tan < σ * f_ext (s * p_tan)) := fun s hs ↦ by
        by_cases hmem : s * p_tan ∈ Icc a_p b_p
        · refine Or.inl ⟨hmem, ?_⟩; rw [hf_ext_ab _ hmem]
          have hlb := graph_curve_lens_bound hν hd hr hdr hσ2 hab rfl hγ hΓ_eq hf_cont
            hγ0_end hγ1_end ha_ball hb_ball hmem
          have hrt_eq : Real.sqrt ((ν⁻¹) ^ 2 - (s * p_tan) ^ 2) = q_tan + y_tb := by
            rw [show (ν⁻¹) ^ 2 - (s * p_tan) ^ 2 = (q_tan + y_tb) ^ 2 by
              rw [mul_pow, hs, one_mul]; linarith only [htan_nu], Real.sqrt_sq (by positivity)]
          dsimp only [y_tb, R_c] at hrt_eq ⊢; linarith only [hlb, hrt_eq]
        · exact Or.inr ⟨hmem, hwall_out hσ2 hs hmem⟩
      classical
      let η_w : ℝ → ℝ := fun s ↦ if s * p_tan ∈ Icc a_p b_p then min (q_tan / 2) (δ / 4)
        else min (q_tan / 2) ((σ * f_ext (s * p_tan) + q_tan) / 2)
      have hηw_pos : ∀ s : ℝ, s ^ 2 = 1 → 0 < η_w s := fun s hs ↦ by
        dsimp only [η_w]; split_ifs with hm
        · exact lt_min (by positivity) (by positivity)
        · rcases hwall_prop s hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
            [exact absurd h1 hm; exact lt_min (by positivity) (by linarith only [h2])]
      set η_bot := min (η_w 1) (η_w (-1))
      have hη_bot_pos : 0 < η_bot := lt_min (hηw_pos 1 (by norm_num)) (hηw_pos (-1) (by norm_num))
      obtain ⟨δ_uc, _, huc_f⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous
          (hf_ext_cont.continuousOn (s := Icc (-p_tan - 1) (p_tan + 1))))
        (min (η_bot / 2) (δ / 8)) (lt_min (by positivity) (by positivity))
      have hx_gap : 0 < ν⁻¹ - ‖x - !₂[0, -σ * y_tb]‖ :=
        sub_pos.mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball_σ)
      set c₀ : ℝ := min ((ν⁻¹ - ‖x - !₂[0, -σ * y_tb]‖) / 2) (y_tb / 2)
      have hc₀_pos : 0 < c₀ := by positivity
      set δ₂ : ℝ := min 1 (c₀ ^ 2 / (2 * (2 * ν⁻¹ + 1))); have hδ₂_pos : 0 < δ₂ := by positivity
      have hδ₂_sq : (ν⁻¹ + δ₂) ^ 2 ≤ (ν⁻¹) ^ 2 + c₀ ^ 2 / 2 := by
        have hle2 : δ₂ * (2 * (2 * ν⁻¹ + 1)) ≤ c₀ ^ 2 :=
          (le_div_iff₀ (by positivity : 0 < 2 * (2 * ν⁻¹ + 1))).mp (min_le_right _ _)
        have hle3 : δ₂ * (2 * ν⁻¹ + δ₂) ≤ δ₂ * (2 * ν⁻¹ + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (min_le_left _ _) (2 * ν⁻¹)) hδ₂_pos.le
        linarith only [hle2, hle3, show (ν⁻¹ + δ₂) ^ 2 = (ν⁻¹) ^ 2 + δ₂ * (2 * ν⁻¹ + δ₂) by ring]
      set D_tb : ℝ := 2 * q_tan + 4 * y_tb + 1; have hD_tb_pos : 0 < D_tb := by positivity
      set η_q : ℝ := min (q_tan / 2) (c₀ ^ 2 / (2 * D_tb))
      have hη_min_pos : 0 < min η_bot η_q := by positivity
      have hη_min_lt : min η_bot η_q < q_tan :=
        (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hqtan_pos))
      set r_wall := Real.sqrt ((p_tan - d_sep) ^ 2 + (q_tan - min η_bot η_q) ^ 2)
      have hr_wall_lt : r_wall < r := by
        have hlt_sq := pow_lt_pow_left₀ (sub_lt_self q_tan hη_min_pos)
          (sub_nonneg.mpr hη_min_lt.le) two_ne_zero
        rw [← Real.sqrt_sq hr.le]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith only [hlt_sq, htan_r])
      set δ₁ : ℝ := min (min (min 1 (δ / 8)) (min (δ_uc / 2) (η_bot / 8)))
        (min ((r - r_end) / 4) (min ((d_sep + r_end - p_tan) / 2) ((r - r_wall) / 4)))
      have hδ₁_pos : 0 < δ₁ := lt_min
        (lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity)))
        (lt_min (by linarith only [hr_end_lt])
          (lt_min (by linarith only [hpt_re]) (by linarith only [hr_wall_lt])))
      set c : ℝ := min (min δ₁ (δ / 2)) m_plus
      obtain ⟨p_fl, _, hp_fl⟩ := isCompact_Icc.exists_isMinOn
        (⟨0, by linarith only [hptan_pos], by linarith only [hptan_pos]⟩ :
          (Icc (-p_tan) p_tan).Nonempty)
        ((continuous_const (y := σ)).mul hf_ext_cont).continuousOn
      let Chamber : Set (EuclideanSpace ℝ (Fin 2)) :=
        {w | |w 0| ≤ p_tan ∧ σ * f_ext (w 0) ≤ σ * w 1}
      have hx_z₀ : ‖x - !₂[0, -σ * (y_tb + c₀)]‖ ≤ ν⁻¹ + δ₂ := by
        have hsub : x - !₂[0, -σ * (y_tb + c₀)] = (x - !₂[0, -σ * y_tb]) + !₂[0, σ * c₀] := by
          ext i; fin_cases i <;> simp; ring
        have hc0_le : c₀ ≤ (ν⁻¹ - ‖x - !₂[0, -σ * y_tb]‖) / 2 := min_le_left _ _
        linarith only [hsub ▸ norm_add_le (x - !₂[0, -σ * y_tb]) !₂[0, σ * c₀],
          norm_vec2_zero_left_sq hc₀_pos.le hσ2, hx_gap, hc0_le, hδ₂_pos]
      have hCh_exit : ∀ (y y' : EuclideanSpace ℝ (Fin 2)) (y_c : ℝ),
          y_tb + c₀ ≤ y_c → y ∈ Chamber → ‖y' - !₂[0, -σ * y_c]‖ ≤ ν⁻¹ + δ₂ →
          ‖y' - y‖ ≤ δ₁ → y' ∉ Chamber → y' ∈ Metric.thickening δ Γ ∨ δ₁ < ψMinus y' :=
        fun y y' y_c hyc hy hy'_cb hy'y hy'_out ↦
          twoBalls_chamber_exit ha hδ_pos hδ₁_pos hσ2 hqtan_pos hc₀_pos hD_tb_pos hδ₂_sq
            htan_nu hptan_pos hpt_re hη_bot_pos hy_tb_pos rfl ⟨min_le_left _ _,
            min_le_right _ _⟩ rfl rfl ⟨((min_le_left _ _).trans (min_le_left _ _)).trans
            (min_le_left _ _), ((min_le_left _ _).trans (min_le_left _ _)).trans
            (min_le_right _ _), ((min_le_left _ _).trans (min_le_right _ _)).trans
            (min_le_left _ _), (min_le_right _ _).trans (min_le_left _ _),
            ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
            ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
            hf_ext_cont hf_ext_ab hf_ext_cover hwall_prop
            (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
            (fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs) rfl huc_f rfl hSu_O
            hyc hy hy'_cb hy'y hy'_out
      obtain ⟨τ, hτ, ε₀, hε₀, hgame⟩ := vertical_pmds_paul_bound hν hδ₁_pos hδ₂_pos
        ((min_le_left _ _).trans (min_le_left _ _)) hσ2
        (continuous_signedDistPlateau a OMinus) hψp_cont (continuous_signedDistPlateau a D0)
        (signedDistPlateau_mono ha hSub hSu_D0) (fun y ↦ (min_le_right _ _).trans (hm_plus y))
        (Tube := Metric.thickening δ Γ) (Chamber := Chamber)
        (fun y hy ↦ ((min_le_left _ _).trans (min_le_right _ _)).trans
          ((half_lt_self hδ_pos).le.trans
            (le_signedDistPlateau_of_thickening_subset ha hδ_pos hSu_D0 h2δ_D0 hy)))
        ⟨ε_gh, hε_gh, fun ε hε y hy ↦ by
          rcases htube_step_core ε hε y hy with hq | hst <;>
            [exact Or.inl (((min_le_left _ _).trans (min_le_right _ _)).trans hq);
             exact Or.inr hst]⟩
        (fun y hy ↦ (hp_fl (abs_le.mp hy.1)).trans hy.2) hCh_exit
        ⟨hx0_lt_ptan.le, hx_ch_strict.le⟩ hx_z₀
      exact ⟨τ, hτ, c, lt_min (lt_min hδ₁_pos (half_pos hδ_pos)) hm_plus_pos, ε₀, hε₀, hgame⟩

end Papers.arxiv_2403_00358
