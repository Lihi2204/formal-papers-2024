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

public import Papers.arxiv_2403_00358.RadialRecurrence

/-!
# Push-by-Moving-Circle Strategies

Paul and Carol push-by-moving-circle strategies along slowly translating center sequences `{z_n}`
and exterior/interior ball invariance lemmas (`lem:pmds`) for Kuniyasu Misu, *"A game-theoretic
approach to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
equation"* (`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `IsPushMovingCirclePaul`, `IsPushMovingCircleCarol`.
* `lem_pmds_part1_paul`, `lem_pmds_part1_carol`, `lem_pmds_part2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Push by Moving Circle Strategies (`lem:pmds`) -/

/-- Paul's push-by-moving-circle strategy along `{z_n}` with `‖z_{n+1} - z_n‖ ≤ C`
(`0_main.tex:976-978`). -/
def IsPushMovingCirclePaul (x z : ℕ → EuclideanSpace ℝ (Fin 2))
    (v : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : ℕ → EuclideanSpace ℝ (Fin 2))
    (C : ℝ) : Prop :=
  (∀ n : ℕ, ‖z (n + 1) - z n‖ ≤ C) ∧ ∀ n : ℕ, IsPaulConcentric (x n) (z n) (v n) (w n)

theorem isPushMovingCirclePaul_def (x z : ℕ → EuclideanSpace ℝ (Fin 2))
    (v : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : ℕ → EuclideanSpace ℝ (Fin 2))
    (C : ℝ) :
    IsPushMovingCirclePaul x z v w C =
      ((∀ n : ℕ, ‖z (n + 1) - z n‖ ≤ C) ∧
        ∀ n : ℕ, IsPaulConcentric (x n) (z n) (v n) (w n)) := by
  rw [IsPushMovingCirclePaul]

/-- Carol's push-by-moving-circle strategy along `{z_n}` with `‖z_{n+1} - z_n‖ ≤ C`
(`0_main.tex:976-978`). -/
def IsPushMovingCircleCarol (x z : ℕ → EuclideanSpace ℝ (Fin 2)) (ν ε : ℝ)
    (v : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : ℕ → EuclideanSpace ℝ (Fin 2))
    (b : ℕ → Fin 1 → Bool) (C : ℝ) : Prop :=
  (∀ n : ℕ, ‖z (n + 1) - z n‖ ≤ C) ∧
    ∀ n : ℕ, IsCarolConcentric (x n) (z n) ν ε (v n) (w n) (b n)

theorem isPushMovingCircleCarol_def (x z : ℕ → EuclideanSpace ℝ (Fin 2)) (ν ε : ℝ)
    (v : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : ℕ → EuclideanSpace ℝ (Fin 2))
    (b : ℕ → Fin 1 → Bool) (C : ℝ) :
    IsPushMovingCircleCarol x z ν ε v w b C =
      ((∀ n : ℕ, ‖z (n + 1) - z n‖ ≤ C) ∧
        ∀ n : ℕ, IsCarolConcentric (x n) (z n) ν ε (v n) (w n) (b n)) := by
  rw [IsPushMovingCircleCarol]

private lemma pmds_ext_step {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x x' z z' : EuclideanSpace ℝ (Fin 2),
      T_op ν (ε ^ 2) ‖x - z‖ ≤ ‖x' - z‖ → ‖z' - z‖ ≤ (δ / 2) * ν ^ 2 * ε ^ 2 →
      x ∈ (closedBall z (ν⁻¹ - δ))ᶜ → x' ∈ (closedBall z' (ν⁻¹ - δ))ᶜ := by
  rcases lt_trichotomy δ ν⁻¹ with hδ_lt | rfl | hδ_gt
  · set b := ν⁻¹ - δ; have hb_pos : 0 < b := sub_pos.mpr hδ_lt
    set gap := (ν⁻¹ - δ / 2) ^ 2 - b ^ 2
    have hgap_pos : 0 < gap := by
      rw [show gap = δ * (b + δ / 4) by simp only [gap, b]; ring]; positivity
    have hden_pos : 0 < 2 - δ * ν := by
      have : δ * ν < 1 := by
        calc δ * ν < ν⁻¹ * ν := by gcongr
          _ = 1 := inv_mul_cancel₀ hν.ne'
      linarith
    set ε₀ : ℝ := min (min (Real.sqrt (b / ν)) (Real.sqrt 2 * ν⁻¹))
      (Real.sqrt (gap / (ν ^ 2 + 2)))
    refine ⟨ε₀, by positivity, fun ε ⟨hε0, hε1⟩ x x' z z' hstep hz hx ↦ ?_⟩
    simp only [ε₀, lt_min_iff] at hε1; rcases hε1 with ⟨⟨hε_b, hε_nu⟩, hε_gap⟩
    have hε_sq_b : ν * ε ^ 2 ≤ b := by
      have : ε ^ 2 ≤ b / ν := by nlinarith [Real.sq_sqrt (show 0 ≤ b / ν by positivity)]
      calc ν * ε ^ 2 ≤ ν * (b / ν) := mul_le_mul_of_nonneg_left this hν.le
        _ = b := mul_div_cancel₀ b hν.ne'
    have hC_lt_δ : (δ / 2) * ν ^ 2 * ε ^ 2 < δ := by
      have h1 : ν ^ 2 * ε ^ 2 < 2 := by
        have : ε ^ 2 < 2 * (ν⁻¹) ^ 2 := by
          calc ε ^ 2 < (Real.sqrt 2 * ν⁻¹) ^ 2 := by
                nlinarith [Real.sqrt_nonneg 2, inv_pos.mpr hν]
            _ = 2 * (ν⁻¹) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
        calc ν ^ 2 * ε ^ 2 < ν ^ 2 * (2 * (ν⁻¹) ^ 2) :=
              mul_lt_mul_of_pos_left this (sq_pos_of_pos hν)
          _ = 2 := by field_simp [hν.ne']
      nlinarith
    have hx_gt : b < ‖x - z‖ := by
      simpa [mem_closedBall, dist_eq_norm, not_le] using hx
    have htri : ‖x' - z‖ - ‖z' - z‖ ≤ ‖x' - z'‖ := by
      have h1 := norm_add_le (x' - z') (z' - z)
      rw [show (x' - z') + (z' - z) = x' - z by abel] at h1; linarith
    suffices b < ‖x' - z‖ - (δ / 2) * ν ^ 2 * ε ^ 2 by
      simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]; linarith
    rcases le_or_gt ν⁻¹ ‖x - z‖ with hge | hlt
    · have h1 : ν⁻¹ ≤ T_op ν (ε ^ 2) ν⁻¹ :=
        ((self_lt_T_op_iff hν hε0).mpr (by linarith [show 0 < ν / 2 * ε ^ 2 by positivity])).le
      have h2 : T_op ν (ε ^ 2) ν⁻¹ ≤ T_op ν (ε ^ 2) ‖x - z‖ :=
        T_op_mono (sq_nonneg ε) (by linarith) hge
      linarith
    · have hTb_gt : T_op ν (ε ^ 2) b < T_op ν (ε ^ 2) ‖x - z‖ :=
        T_op_strictMono (sq_nonneg ε) hε_sq_b hx_gt
      have hTb_le : T_op ν (ε ^ 2) b ≤ ν⁻¹ - δ / 2 := by
        rw [T_op_def, Real.sqrt_le_iff]; refine ⟨by simp only [b] at *; linarith, ?_⟩
        have hsq_b : (b - ν * ε ^ 2) ^ 2 ≤ b ^ 2 := by nlinarith [mul_nonneg hν.le (sq_nonneg ε)]
        have h1 : ε ^ 2 * (ν ^ 2 + 2) < gap := (lt_div_iff₀ (by positivity)).mp (by
          nlinarith [Real.sq_sqrt (show 0 ≤ gap / (ν ^ 2 + 2) by positivity)])
        calc (b - ν * ε ^ 2) ^ 2 + 2 * ε ^ 2 ≤ b ^ 2 + ε ^ 2 * (ν ^ 2 + 2) := by
              nlinarith [sq_nonneg ν, sq_nonneg ε]
          _ ≤ b ^ 2 + gap := by linarith
          _ = (ν⁻¹ - δ / 2) ^ 2 := by simp only [gap]; ring
      have hb_inc : b ≤ T_op ν (ε ^ 2) b :=
        ((self_lt_T_op_iff hν hε0).mpr
          (by simp only [b]; linarith [show 0 < ν / 2 * ε ^ 2 by positivity])).le
      have hdiff := le_T_op_sub hν.le hb_inc
      have hTb_pos : 0 < T_op ν (ε ^ 2) b := T_op_pos ν (sq_pos_of_pos hε0) b
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg ε) hTb_pos hTb_le
      have h3 : 0 ≤ ν ^ 2 * ε ^ 4 / (2 * T_op ν (ε ^ 2) b) :=
        div_nonneg (by positivity) (by linarith)
      have h4 : ε ^ 2 / (ν⁻¹ - δ / 2) - ν * ε ^ 2 - (δ / 2) * ν ^ 2 * ε ^ 2 =
          δ ^ 2 * ν ^ 3 / (2 * (2 - δ * ν)) * ε ^ 2 := by
        rw [show ν⁻¹ - δ / 2 = (2 - δ * ν) / (2 * ν) by field_simp [hν.ne']]
        field_simp [hν.ne', hden_pos.ne']; ring
      have h5 : 0 ≤ δ ^ 2 * ν ^ 3 / (2 * (2 - δ * ν)) * ε ^ 2 := by positivity
      linarith
  · refine ⟨2 * Real.sqrt 2 / ν, by positivity, fun ε ⟨hε0, hε1⟩ x x' z z' hstep hz _ ↦ ?_⟩
    simp only [sub_self, mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
    have hT_ge : Real.sqrt 2 * ε ≤ T_op ν (ε ^ 2) ‖x - z‖ := by
      rw [T_op_def]
      calc Real.sqrt 2 * ε = Real.sqrt (2 * ε ^ 2) := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hε0.le]
        _ ≤ Real.sqrt ((‖x - z‖ - ν * ε ^ 2) ^ 2 + 2 * ε ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (‖x - z‖ - ν * ε ^ 2)])
    have hC_lt : ν⁻¹ / 2 * ν ^ 2 * ε ^ 2 < Real.sqrt 2 * ε := by
      have h1 : ν * ε < 2 * Real.sqrt 2 := (lt_div_iff₀' hν).mp hε1
      have h2 : ν⁻¹ / 2 * ν ^ 2 * ε ^ 2 = (ν * ε) / 2 * ε := by field_simp [hν.ne']
      nlinarith
    have htri : ‖x' - z‖ - ‖z' - z‖ ≤ ‖x' - z'‖ := by
      have h1 := norm_add_le (x' - z') (z' - z)
      rw [show (x' - z') + (z' - z) = x' - z by abel] at h1; linarith
    linarith
  · refine ⟨1, one_pos, fun _ _ _ x' _ z' _ _ _ ↦ ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
    linarith [norm_nonneg (x' - z')]

/-- Exterior ball complement invariance under Paul's moving-circle strategy (`lem:pmds` 1a). -/
theorem lem_pmds_part1_paul {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ x z : ℕ → EuclideanSpace ℝ (Fin 2),
      ∀ v : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2), ∀ w : ℕ → EuclideanSpace ℝ (Fin 2),
      ∀ b : ℕ → Fin 1 → Bool,
        (∀ n, x (n + 1) = x n + playerStep ε ν (v n) (w n) (b n)) →
        IsPushMovingCirclePaul x z v w ((δ / 2) * ν ^ 2 * ε ^ 2) →
        x 0 ∈ (closedBall (z 0) (ν⁻¹ - δ))ᶜ →
        ∀ n : ℕ, x n ∈ (closedBall (z n) (ν⁻¹ - δ))ᶜ := by
  obtain ⟨ε₀, hε₀, hstep⟩ := pmds_ext_step hν hδ
  refine ⟨ε₀, hε₀, fun ε hε x z v w b hx hp hx0 n ↦ ?_⟩
  induction n with
  | zero => exact hx0
  | succ n ih =>
    refine hstep ε hε (x n) (x (n + 1)) (z n) (z (n + 1)) ?_ (hp.1 n) ih
    rw [hx n, norm_playerStep_paulConcentric_fin2 (hp.2 n)]

/-- Exterior ball complement invariance under Carol's moving-circle strategy (`lem:pmds` 1b). -/
theorem lem_pmds_part1_carol {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ x z : ℕ → EuclideanSpace ℝ (Fin 2),
      ∀ v : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2), ∀ w : ℕ → EuclideanSpace ℝ (Fin 2),
      ∀ b : ℕ → Fin 1 → Bool,
        (∀ n, x (n + 1) = x n + playerStep ε ν (v n) (w n) (b n)) →
        (∀ n, Orthonormal ℝ (v n)) → (∀ n, ‖w n‖ = 1) →
        IsPushMovingCircleCarol x z ν ε v w b ((δ / 2) * ν ^ 2 * ε ^ 2) →
        x 0 ∈ (closedBall (z 0) (ν⁻¹ - δ))ᶜ →
        ∀ n : ℕ, x n ∈ (closedBall (z n) (ν⁻¹ - δ))ᶜ := by
  obtain ⟨ε₀, hε₀, hstep⟩ := pmds_ext_step hν hδ
  refine ⟨ε₀, hε₀, fun ε hε x z v w b hx hv hw hc hx0 n ↦ ?_⟩
  induction n with
  | zero => exact hx0
  | succ n ih =>
    refine hstep ε hε (x n) (x (n + 1)) (z n) (z (n + 1)) ?_ (hc.1 n) ih
    rw [hx n]
    exact T_op_le_norm_carolConcentric hε.1.le hν.le (hv n) (hw n) (hc.2 n)

/-- Interior closed-ball invariance under Paul's moving-circle strategy (`lem:pmds` 2). -/
theorem lem_pmds_part2 {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ x z : ℕ → EuclideanSpace ℝ (Fin 2),
      ∀ v : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2), ∀ w : ℕ → EuclideanSpace ℝ (Fin 2),
      ∀ b : ℕ → Fin 1 → Bool,
        (∀ n, x (n + 1) = x n + playerStep ε ν (v n) (w n) (b n)) →
        IsPushMovingCirclePaul x z v w ((ν ^ 2 * δ / (2 * (1 + ν * δ))) * ε ^ 2) →
        x 0 ∈ closedBall (z 0) (ν⁻¹ + δ) →
        ∀ n : ℕ, x n ∈ closedBall (z n) (ν⁻¹ + δ) := by
  set R := ν⁻¹ + δ; have hR_pos : 0 < R := by positivity
  have h1_pos : 0 < 1 + ν * δ := by positivity
  set ε₀ := min (Real.sqrt (R / (2 * ν))) (Real.sqrt (δ / ν))
  refine ⟨ε₀, by positivity, fun ε ⟨hε0, hε1⟩ x z v w b hx hp hx0 n ↦ ?_⟩
  simp only [ε₀, lt_min_iff] at hε1; rcases hε1 with ⟨hε_R, hε_δ⟩
  have h2νε : 2 * ν * ε ^ 2 ≤ R := by
    have : ε ^ 2 ≤ R / (2 * ν) := by nlinarith [Real.sq_sqrt (show 0 ≤ R / (2 * ν) by positivity)]
    calc 2 * ν * ε ^ 2 ≤ 2 * ν * (R / (2 * ν)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = R := by field_simp [hν.ne']
  have hνε_δ : ν * ε ^ 2 ≤ δ := by
    have : ε ^ 2 ≤ δ / ν := by nlinarith [Real.sq_sqrt (show 0 ≤ δ / ν by positivity)]
    calc ν * ε ^ 2 ≤ ν * (δ / ν) := mul_le_mul_of_nonneg_left this hν.le
      _ = δ := mul_div_cancel₀ δ hν.ne'
  induction n with
  | zero => exact hx0
  | succ n ih =>
    simp only [mem_closedBall, dist_eq_norm] at ih ⊢
    have hstep : ‖x (n + 1) - z n‖ = T_op ν (ε ^ 2) ‖x n - z n‖ := by
      rw [hx n, norm_playerStep_paulConcentric_fin2 (hp.2 n)]
    have hT_le_R : T_op ν (ε ^ 2) ‖x n - z n‖ ≤ T_op ν (ε ^ 2) R := by
      rw [T_op_def, T_op_def]; refine Real.sqrt_le_sqrt ?_
      nlinarith [show -(R - ν * ε ^ 2) ≤ ‖x n - z n‖ - ν * ε ^ 2 by
          linarith [norm_nonneg (x n - z n)],
        show ‖x n - z n‖ - ν * ε ^ 2 ≤ R - ν * ε ^ 2 by linarith]
    set C := (ν ^ 2 * δ / (2 * (1 + ν * δ))) * ε ^ 2
    have hTR_sub := T_op_sub_le ν ε hR_pos
    have hid1 : ε ^ 2 / R - ν * ε ^ 2 = -(2 * C) := by
      simp only [R, C]; field_simp [hν.ne', h1_pos.ne']; ring
    have hrem : ν ^ 2 * ε ^ 4 / (2 * R) ≤ C := by
      have hid2 : ν ^ 2 * ε ^ 4 / (2 * R) = (ν * ε ^ 2 / δ) * C := by
        simp only [R, C]; field_simp [hν.ne', hδ.ne', h1_pos.ne']
      rw [hid2]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hδ).mpr hνε_δ)
    have htri : ‖x (n + 1) - z (n + 1)‖ ≤ ‖x (n + 1) - z n‖ + ‖z (n + 1) - z n‖ := by
      have h1 := norm_add_le (x (n + 1) - z n) (-(z (n + 1) - z n))
      rw [norm_neg] at h1
      simpa [show (x (n + 1) - z n) + -(z (n + 1) - z n) = x (n + 1) - z (n + 1) by abel] using h1
    linarith [hp.1 n]

end Papers.arxiv_2403_00358
