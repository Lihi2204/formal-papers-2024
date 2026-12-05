module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.FpEstimatorCore
import Papers.arxiv_2408_08494.OSNAPMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Coarse Constant-Factor Linear `F_p` Estimator (`p > 2`, `arXiv:2408.08494`, §4.1)

Constructs a linear constant-factor `F_p` (`p > 2`) estimator using
`O_p(n^{1 - 2/p} log n log(1 / δ))` linear measurements via finite-grid max-stability scaling and
CountSketch, used to set the heavy-hitter threshold in the fine `(1 ± η)`-`F_p` estimator
(`FpResidualUpper.lean`, Algorithm 1 / Theorem 4.4).

## Main definitions

- `Papers.arxiv_2408_08494.CoarseTrialSeed`: seed for one coarse `F_p` trial.
- `Papers.arxiv_2408_08494.gridScaleVec`: coordinatewise grid-scaled vector
  `z_i = y_i / ((u_i + 1) / M)^{1 / p}`.
- `Papers.arxiv_2408_08494.coarseTrialMatrix`, `Papers.arxiv_2408_08494.coarseTrialDecode`:
  linear sketch matrix and max-entry decoder for one coarse trial.
- `Papers.arxiv_2408_08494.coarseFpMatrix`, `Papers.arxiv_2408_08494.coarseFpDecode`:
  `R₀`-trial linear sketch matrix and median decoder.

## Main results

- `Papers.arxiv_2408_08494.coarseTrial_fail_le`: each coarse trial lies in
  `[‖y‖_p^p / 8, 40 * ‖y‖_p^p]` with failure probability at most `1 / 4`.
- `Papers.arxiv_2408_08494.coarseFp_guarantee`: the median of `R₀ ≥ 16 * log(1 / δ)` independent
  coarse trials lies in `[‖y‖_p^p / 8, 40 * ‖y‖_p^p]` with failure probability at most `δ`.
-/

open scoped BigOperators Matrix

namespace Papers.arxiv_2408_08494

public section

/-- Seed for one trial of the coarse `F_p` estimator: grid scalings `u : Fin n → Fin M` and an
`ℓ₀`-row, `b₀`-bucket CountSketch seed. -/
abbrev CoarseTrialSeed (M ℓ₀ b₀ n : ℕ) : Type :=
  (Fin n → Fin M) × CountSketchSeed ℓ₀ b₀ n

/-- Scaled vector `z_i = y_i / gridPt M (u i) ^ (1 / p)`. -/
@[expose] noncomputable def gridScaleVec {M n : ℕ} (p : ℝ) (u : Fin n → Fin M)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ y j * (gridPt M (u j)) ^ (-(1 / p))

/-- Coordinatewise formula for `gridScaleVec`. -/
theorem gridScaleVec_apply {M n : ℕ} (p : ℝ) (u : Fin n → Fin M) (y : Fin n → ℝ) (j : Fin n) :
    gridScaleVec p u y j = y j * (gridPt M (u j)) ^ (-(1 / p)) := rfl

/-- Linear sketch matrix for one coarse `F_p` trial: applies CountSketch to `gridScaleVec`. -/
@[expose] noncomputable def coarseTrialMatrix {M ℓ₀ b₀ n : ℕ} (p : ℝ)
    (seed : CoarseTrialSeed M ℓ₀ b₀ n) : Matrix (Fin (ℓ₀ * b₀)) (Fin n) ℝ :=
  Matrix.of fun idx j ↦
    countSketchVecMatrix seed.2 idx j * (gridPt M (seed.1 j)) ^ (-(1 / p))

theorem coarseTrialMatrix_mulVec {M ℓ₀ b₀ n : ℕ} (p : ℝ) (seed : CoarseTrialSeed M ℓ₀ b₀ n)
    (y : Fin n → ℝ) :
    coarseTrialMatrix p seed *ᵥ y = countSketchVecMatrix seed.2 *ᵥ gridScaleVec p seed.1 y := by
  ext idx
  simp only [Matrix.mulVec, dotProduct, coarseTrialMatrix, Matrix.of_apply, gridScaleVec]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Decode one coarse trial sketch `w : Fin (ℓ₀ * b₀) → ℝ` as `max_i |ẑ_i|^p` (`0` if `n = 0`). -/
@[expose] noncomputable def coarseTrialDecode {M ℓ₀ b₀ n : ℕ} (p : ℝ)
    (seed : CoarseTrialSeed M ℓ₀ b₀ n) (w : Fin (ℓ₀ * b₀) → ℝ) : ℝ :=
  if h : 0 < n then
    let zhat := countSketchDecodeVec seed.2 w
    (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) fun i : Fin n ↦ |zhat i|) ^ p
  else 0

/-- Evaluation formula for `coarseTrialDecode`. -/
theorem coarseTrialDecode_eq {M ℓ₀ b₀ n : ℕ} (p : ℝ)
    (seed : CoarseTrialSeed M ℓ₀ b₀ n) (w : Fin (ℓ₀ * b₀) → ℝ) :
    coarseTrialDecode p seed w =
      if h : 0 < n then
        let zhat := countSketchDecodeVec seed.2 w
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) fun i : Fin n ↦ |zhat i|) ^ p
      else 0 := rfl

/-- Linear sketch matrix for `R₀` independent coarse `F_p` trials. -/
@[expose] noncomputable def coarseFpMatrix {R₀ M ℓ₀ b₀ n : ℕ} (p : ℝ)
    (seeds : Fin R₀ → CoarseTrialSeed M ℓ₀ b₀ n) : Matrix (Fin (R₀ * (ℓ₀ * b₀))) (Fin n) ℝ :=
  Matrix.of fun idx j ↦
    let q := finProdFinEquiv.symm idx
    coarseTrialMatrix p (seeds q.1) q.2 j

/-- Median decoder for the `R₀`-trial coarse `F_p` estimator. -/
@[expose] noncomputable def coarseFpDecode {R₀ M ℓ₀ b₀ n : ℕ} (p : ℝ)
    (seeds : Fin R₀ → CoarseTrialSeed M ℓ₀ b₀ n) (w : Fin (R₀ * (ℓ₀ * b₀)) → ℝ) : ℝ :=
  Cslib.median fun r : Fin R₀ ↦
    coarseTrialDecode p (seeds r) fun q ↦ w (finProdFinEquiv (r, q))

/-- Median evaluation formula for `coarseFpDecode`. -/
theorem coarseFpDecode_eq {R₀ M ℓ₀ b₀ n : ℕ} (p : ℝ)
    (seeds : Fin R₀ → CoarseTrialSeed M ℓ₀ b₀ n) (w : Fin (R₀ * (ℓ₀ * b₀)) → ℝ) :
    coarseFpDecode p seeds w =
      Cslib.median fun r : Fin R₀ ↦
        coarseTrialDecode p (seeds r) fun q ↦ w (finProdFinEquiv (r, q)) := rfl

theorem coarseFpDecode_mulVec {R₀ M ℓ₀ b₀ n : ℕ} (p : ℝ)
    (seeds : Fin R₀ → CoarseTrialSeed M ℓ₀ b₀ n) (y : Fin n → ℝ) :
    coarseFpDecode p seeds (coarseFpMatrix p seeds *ᵥ y) =
      Cslib.median fun r : Fin R₀ ↦
        coarseTrialDecode p (seeds r) (coarseTrialMatrix p (seeds r) *ᵥ y) := by
  unfold coarseFpDecode
  congr 1; funext r; congr 1; funext q
  simp only [Matrix.mulVec, dotProduct, coarseFpMatrix, Matrix.of_apply,
    finProdFinEquiv.symm_apply_apply]

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Single-trial coarse `F_p` failure probability is at most `1 / 4` whenever `M = 2 * n`,
`b₀ ≥ 160000 * p ^ 2 * (p / (p - 2)) * n ^ (1 - 2 / p)`, and `ℓ₀ ≥ 16 * log (20 * n)`. -/
theorem coarseTrial_fail_le {n ℓ₀ b₀ : ℕ} (hn : 1 ≤ n) (hb₀ : 1 ≤ b₀)
    {p : ℝ} (hp : 2 < p)
    (hb₀_ge : 160000 * p ^ 2 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b₀ : ℝ))
    (hℓ₀_ge : 16 * Real.log (20 * (n : ℝ)) ≤ (ℓ₀ : ℝ))
    (y : Fin n → ℝ) :
    ((Fintype.card (CoarseTrialSeed (2 * n) ℓ₀ b₀ n) : ℝ))⁻¹ *
      ((@Finset.filter _ (fun seed : CoarseTrialSeed (2 * n) ℓ₀ b₀ n ↦
        ¬ (lpNormPow p y / 8 ≤ coarseTrialDecode p seed (coarseTrialMatrix p seed *ᵥ y) ∧
           coarseTrialDecode p seed (coarseTrialMatrix p seed *ᵥ y) ≤ 40 * lpNormPow p y))
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ 1 / 4 := by
  classical
  rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)]
  have hp0 : 0 < p := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM : 1 ≤ 2 * n := by omega
  have hM_pos : (0 : ℝ) < (2 * n : ℕ) := Nat.cast_pos.mpr hM
  have hb₀_pos : (0 : ℝ) < b₀ := Nat.cast_pos.mpr hb₀
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin b₀) := ⟨⟨0, hb₀⟩⟩
  let F := lpNormPow p y
  by_cases hF0 : F = 0
  · have hy0 : y = 0 := by
      funext i
      have hsum0 : ∑ j : Fin n, |y j| ^ p = 0 := hF0
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Real.rpow_nonneg (abs_nonneg (y j)) p).mp hsum0 i (Finset.mem_univ i)
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hi0)
    have hemp : (Finset.univ.filter fun seed : CoarseTrialSeed (2 * n) ℓ₀ b₀ n ↦
        ¬ (F / 8 ≤ coarseTrialDecode p seed (coarseTrialMatrix p seed *ᵥ y) ∧
           coarseTrialDecode p seed (coarseTrialMatrix p seed *ᵥ y) ≤ 40 * F)) = ∅ := by
      ext seed
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not, hF0, zero_div, mul_zero, hy0, Matrix.mulVec_zero]
      have hdec0 : coarseTrialDecode p seed 0 = 0 := by
        unfold coarseTrialDecode
        have hn0 : 0 < n := by omega
        simp only [hn0, ↓reduceDIte]
        have hℓ0_pos : 0 < ℓ₀ := by
          have hlog : 1 ≤ Real.log (20 * (n : ℝ)) := by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            have h20 : Real.exp 1 ≤ 20 * (n : ℝ) := by linarith [Real.exp_one_lt_d9]
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ ≤ Real.log (20 * (n : ℝ)) := Real.log_le_log (Real.exp_pos 1) h20
          have : (1 : ℝ) ≤ ℓ₀ := by linarith
          exact_mod_cast this
        have : Nonempty (Fin ℓ₀) := ⟨⟨0, hℓ0_pos⟩⟩
        have hz0 : ∀ i : Fin n, |countSketchDecodeVec seed.2 (0 : Fin (ℓ₀ * b₀) → ℝ) i| = 0 := by
          intro i
          simp only [countSketchDecodeVec_apply, Pi.zero_apply, mul_zero]
          rw [Cslib.median_const 0, abs_zero]
        have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
            (fun i : Fin n ↦ |countSketchDecodeVec seed.2 (0 : Fin (ℓ₀ * b₀) → ℝ) i|) = 0 := by
          apply le_antisymm
          · exact Finset.sup'_le _ _ fun i _ ↦ (hz0 i).le
          · exact Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hn⟩) (hz0 ⟨0, hn⟩).ge
        rw [hsup, Real.zero_rpow hp0.ne']
      rw [hdec0]; exact ⟨le_rfl, le_rfl⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; norm_num
  have hF_pos : 0 < F := lt_of_le_of_ne (lpNormPow_nonneg p y) (Ne.symm hF0)
  let Y := lpNorm p y
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hF_pos _
  let U := Fin n → Fin (2 * n)
  let M : ℕ := 2 * n
  have hU_card : (Fintype.card U : ℝ) = (M : ℝ) ^ n := by
    simp [U, M, Fintype.card_fin]
  have hM_pos' : (0 : ℝ) < (M : ℝ) := hM_pos
  have hU_pos : (0 : ℝ) < (M : ℝ) ^ n := by positivity
  let BadLow : Finset U := Finset.univ.filter fun u ↦
    ∀ i : Fin n, |gridScaleVec p u y i| ^ p < F / 4
  let BadHigh : Finset U := Finset.univ.filter fun u ↦
    ∃ i : Fin n, 20 * F < |gridScaleVec p u y i| ^ p
  let BadNorm : Finset U := Finset.univ.filter fun u ↦
    20 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 < lpNormPow 2 (gridScaleVec p u y)
  have hscale_pow : ∀ (u : U) (i : Fin n),
      |gridScaleVec p u y i| ^ p = |y i| ^ p / gridPt M (u i) := by
    intro u i
    have hg := gridPt_pos hM (u i)
    simp only [gridScaleVec, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hg _),
      Real.mul_rpow (abs_nonneg _) (Real.rpow_pos_of_pos hg _).le, ← Real.rpow_mul hg.le]
    have hexp : -(1 / p) * p = -1 := by field_simp [hp0.ne']
    rw [hexp, Real.rpow_neg_one, div_eq_mul_inv]
  -- Bound 1: `BadLow` has probability `≤ 1 / 10`.
  have hBadLow : ((M : ℝ) ^ n)⁻¹ * (BadLow.card : ℝ) ≤ 1 / 10 := by
    by_cases hheavy : ∃ i₀ : Fin n, F / 4 ≤ |y i₀| ^ p
    · rcases hheavy with ⟨i₀, hi₀⟩
      have hemp : BadLow = ∅ := by
        ext u
        simp only [BadLow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_forall, not_lt]
        refine ⟨i₀, ?_⟩
        rw [hscale_pow u i₀, le_div_iff₀ (gridPt_pos hM (u i₀))]
        calc (F / 4) * gridPt M (u i₀) ≤ (F / 4) * 1 :=
              mul_le_mul_of_nonneg_left (gridPt_le_one hM (u i₀)) (by positivity)
          _ ≤ |y i₀| ^ p := by linarith
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; norm_num
    · push Not at hheavy
      let S_bad : Fin n → Finset (Fin M) := fun i ↦
        Finset.univ.filter fun j : Fin M ↦ |y i| ^ p / gridPt M j < F / 4
      have hBadLow_eq : BadLow = Fintype.piFinset S_bad := by
        ext u
        rw [Fintype.mem_piFinset]
        simp [BadLow, S_bad, hscale_pow]
      have hcard_pi : (BadLow.card : ℝ) = ∏ i : Fin n, ((S_bad i).card : ℝ) := by
        rw [hBadLow_eq, Fintype.card_piFinset, Nat.cast_prod]
      have hcoord_le : ∀ i : Fin n,
          ((S_bad i).card : ℝ) / (M : ℝ) ≤ Real.exp (-(4 * |y i| ^ p / F - (M : ℝ)⁻¹)) := by
        intro i
        let q_i : ℝ := 4 * |y i| ^ p / F
        have hq_lt1 : q_i < 1 := by
          dsimp [q_i]; rw [div_lt_one hF_pos]; linarith [hheavy i]
        have hq_nn : 0 ≤ q_i := by dsimp [q_i]; positivity
        let k_i : ℕ := Nat.floor ((M : ℝ) * q_i)
        have hk_le_M : k_i ≤ M := by
          have : (k_i : ℝ) ≤ (M : ℝ) * q_i := Nat.floor_le (by positivity)
          have : (k_i : ℝ) ≤ (M : ℝ) := this.trans (by nlinarith)
          exact_mod_cast this
        have hgood_cnt : k_i ≤ (S_bad i)ᶜ.card := by
          let G : Finset (Fin M) := Finset.univ.filter fun j : Fin M ↦ (j : ℕ) < k_i
          have hG_sub : G ⊆ (S_bad i)ᶜ := by
            intro j hj
            have hj_lt : (j : ℕ) < k_i := (Finset.mem_filter.mp hj).2
            have hpt_le : gridPt M j ≤ q_i := by
              rw [gridPt_eq]
              rw [div_le_iff₀ hM_pos, mul_comm]
              have h1 : ((j : ℕ) + 1 : ℝ) ≤ (k_i : ℝ) := by
                exact_mod_cast (show (j : ℕ) + 1 ≤ k_i from hj_lt)
              exact h1.trans (Nat.floor_le (by positivity))
            rw [Finset.mem_compl, Finset.mem_filter]
            rintro ⟨_, hlt⟩
            have hge : F / 4 ≤ |y i| ^ p / gridPt M j := by
              rw [le_div_iff₀ (gridPt_pos hM j)]
              have : (F / 4) * gridPt M j ≤ (F / 4) * q_i :=
                mul_le_mul_of_nonneg_left hpt_le (by positivity)
              have hq_eq : (F / 4) * q_i = |y i| ^ p := by dsimp [q_i]; field_simp [hF_pos.ne']
              linarith
            linarith
          have hG_card : G.card = k_i := by
            have hbij : G.card = (Finset.range k_i).card := by
              refine Finset.card_bij (fun j _ ↦ (j : ℕ))
                (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun t ht ↦ ⟨⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hk_le_M⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
            rw [hbij, Finset.card_range]
          exact hG_card ▸ Finset.card_le_card hG_sub
        have hS_le : ((S_bad i).card : ℝ) ≤ (M : ℝ) - (k_i : ℝ) := by
          have hc := Finset.card_add_card_compl (S_bad i)
          rw [Fintype.card_fin] at hc
          have : (S_bad i).card + k_i ≤ M := by omega
          have : ((S_bad i).card : ℝ) + (k_i : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
          linarith
        have hk_gt : (M : ℝ) * q_i - 1 ≤ (k_i : ℝ) := by
          linarith [Nat.lt_floor_add_one ((M : ℝ) * q_i)]
        have hfrac : ((S_bad i).card : ℝ) / (M : ℝ) ≤ 1 - (q_i - (M : ℝ)⁻¹) := by
          rw [div_le_iff₀ hM_pos']
          have hmul : (1 - (q_i - (M : ℝ)⁻¹)) * (M : ℝ) = (M : ℝ) - (M : ℝ) * q_i + 1 := by
            rw [sub_mul, sub_mul, one_mul, inv_mul_cancel₀ hM_pos'.ne']; ring
          rw [hmul]; linarith
        exact hfrac.trans (by linarith [Real.add_one_le_exp (-(q_i - (M : ℝ)⁻¹))])
      have hprod_eq : ((M : ℝ) ^ n)⁻¹ * (BadLow.card : ℝ) =
          ∏ i : Fin n, ((S_bad i).card : ℝ) / (M : ℝ) := by
        rw [hcard_pi]
        simp_rw [div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, inv_pow]
      rw [hprod_eq]
      calc ∏ i : Fin n, ((S_bad i).card : ℝ) / (M : ℝ)
          ≤ ∏ i : Fin n, Real.exp (-(4 * |y i| ^ p / F - (M : ℝ)⁻¹)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hcoord_le i
        _ = Real.exp (∑ i : Fin n, -(4 * |y i| ^ p / F - (M : ℝ)⁻¹)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(7 / 2 : ℝ)) := by
            congr 1
            simp_rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
              ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
            have hsumF : ∑ i : Fin n, |y i| ^ p = F := rfl
            rw [hsumF]
            have hM2n : (M : ℝ) = 2 * (n : ℝ) := by dsimp [M]; push_cast; ring
            rw [hM2n]; field_simp [hF_pos.ne', hn_pos.ne']; ring
        _ ≤ 1 / 10 := by
            have he : (10 : ℝ) ≤ Real.exp (7 / 2) := by
              have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 2 by norm_num) 4
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
              norm_num at h1; linarith
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith
  -- Bound 2: `BadHigh` has probability `≤ 1 / 20` by union bound.
  have hBadHigh : ((M : ℝ) ^ n)⁻¹ * (BadHigh.card : ℝ) ≤ 1 / 20 := by
    have hbu : BadHigh ⊆ Finset.univ.biUnion fun i : Fin n ↦
        Finset.univ.filter fun u : U ↦ 20 * F < |y i| ^ p / gridPt M (u i) := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨i, hi⟩
      rw [hscale_pow] at hi
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hcard_le : (BadHigh.card : ℝ) ≤ ∑ i : Fin n,
        ((Finset.univ.filter fun u : U ↦ 20 * F < |y i| ^ p / gridPt M (u i)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbu).trans Finset.card_biUnion_le
    have hcoord : ∀ i : Fin n,
        ((M : ℝ) ^ n)⁻¹ *
          ((Finset.univ.filter fun u : U ↦ 20 * F < |y i| ^ p / gridPt M (u i)).card : ℝ) ≤
        |y i| ^ p / (20 * F) := by
      intro i
      let Gi : Finset (Fin M) :=
        Finset.univ.filter fun j : Fin M ↦ 20 * F < |y i| ^ p / gridPt M j
      let eI : { u : U // 20 * F < |y i| ^ p / gridPt M (u i) } ≃
          { j : Fin M // 20 * F < |y i| ^ p / gridPt M j } ×
            ({ t : Fin n // t ≠ i } → Fin M) :=
        { toFun := fun u ↦ (⟨u.1 i, u.2⟩, fun t ↦ u.1 t.1)
          invFun := fun q ↦ ⟨fun t ↦ if ht : t = i then q.1.1 else q.2 ⟨t, ht⟩, by
            simp only [↓reduceDIte]; exact q.1.2⟩
          left_inv := fun ⟨u, hu⟩ ↦ by
            apply Subtype.ext; funext t
            by_cases ht : t = i
            · subst ht; simp
            · simp [ht]
          right_inv := fun ⟨⟨j, hj⟩, g⟩ ↦
            Prod.ext (Subtype.ext (by simp)) (funext fun ⟨t, ht⟩ ↦ by simp [ht]) }
      have hc := Fintype.card_congr eI
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
      have hflt1 : (Finset.univ.filter fun u : U ↦
            20 * F < |y i| ^ p / gridPt M (u i)).card =
          Fintype.card { u : U // 20 * F < |y i| ^ p / gridPt M (u i) } :=
        (Fintype.card_subtype _).symm
      have hflt2 : Gi.card = Fintype.card { j : Fin M // 20 * F < |y i| ^ p / gridPt M j } :=
        (Fintype.card_subtype _).symm
      have hsub_n : Fintype.card { t : Fin n // t ≠ i } + 1 = n := by
        have h1 : Fintype.card { t : Fin n // t = i } = 1 := Fintype.card_unique
        have h2 : Fintype.card { t : Fin n // t ≠ i } =
            Fintype.card (Fin n) - Fintype.card { t : Fin n // t = i } :=
          Fintype.card_subtype_compl (p := fun t : Fin n ↦ t = i)
        rw [h1, Fintype.card_fin] at h2; omega
      have hpow : (M : ℝ) ^ n = (M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } * (M : ℝ) := by
        rw [← pow_succ, hsub_n]
      have hGi_le : (Gi.card : ℝ) ≤ (M : ℝ) * (|y i| ^ p / (20 * F)) := by
        let K := Nat.floor ((M : ℝ) * (|y i| ^ p / (20 * F)))
        have hGi_sub : Gi.card ≤ K := by
          have hbij : Gi.card ≤ (Finset.range K).card := by
            refine Finset.card_le_card_of_injOn (fun j : Fin M ↦ (j : ℕ))
              (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
            have hlt := (Finset.mem_filter.mp hj).2
            rw [lt_div_iff₀ (gridPt_pos hM j)] at hlt
            have hj1 : ((j : ℕ) + 1 : ℝ) < (M : ℝ) * (|y i| ^ p / (20 * F)) := by
              rw [gridPt_eq] at hlt
              rw [mul_div_assoc', div_lt_iff₀ hM_pos] at hlt
              have : ((j : ℕ) + 1 : ℝ) * (20 * F) < |y i| ^ p * (M : ℝ) := by linarith
              rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
              linarith
            have hle_K : (j : ℕ) + 1 ≤ K := Nat.le_floor (by push_cast; exact hj1.le)
            exact Finset.mem_range.mpr (by dsimp only; omega)
          rwa [Finset.card_range] at hbij
        exact (Nat.cast_le.mpr hGi_sub).trans (Nat.floor_le (by positivity))
      rw [hflt1, hc, ← hflt2]
      have hcast : ((Gi.card * M ^ Fintype.card { t : Fin n // t ≠ i } : ℕ) : ℝ) =
          (Gi.card : ℝ) * (M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } := by push_cast; rfl
      rw [hcast, hpow]
      have hrw : ((M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } * (M : ℝ))⁻¹ *
          ((Gi.card : ℝ) * (M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i }) =
          (Gi.card : ℝ) / (M : ℝ) := by
        field_simp [hM_pos'.ne']
      rw [hrw, div_le_iff₀ hM_pos', mul_comm]
      exact hGi_le
    calc ((M : ℝ) ^ n)⁻¹ * (BadHigh.card : ℝ)
        ≤ ((M : ℝ) ^ n)⁻¹ * ∑ i : Fin n,
            ((Finset.univ.filter fun u : U ↦ 20 * F < |y i| ^ p / gridPt M (u i)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ = ∑ i : Fin n, ((M : ℝ) ^ n)⁻¹ *
            ((Finset.univ.filter fun u : U ↦ 20 * F < |y i| ^ p / gridPt M (u i)).card : ℝ) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, |y i| ^ p / (20 * F) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = F / (20 * F) := by rw [← Finset.sum_div]; rfl
      _ = 1 / 20 := by field_simp [hF_pos.ne']
  -- Bound 3: `BadNorm` has probability `≤ 1 / 20` by Markov + `gridAvg_rpow_neg_two_div_le`.
  have hBadNorm : ((M : ℝ) ^ n)⁻¹ * (BadNorm.card : ℝ) ≤ 1 / 20 := by
    let Bnorm : ℝ := 20 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2
    have hBnorm_pos : 0 < Bnorm := by
      have : 0 < p - 2 := by linarith
      dsimp [Bnorm]; positivity
    have havg : ((M : ℝ) ^ n)⁻¹ * ∑ u : U, lpNormPow 2 (gridScaleVec p u y) ≤
        (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
      have hterm : ∀ u : U, lpNormPow 2 (gridScaleVec p u y) =
          ∑ i : Fin n, |y i| ^ (2 : ℝ) * (gridPt M (u i)) ^ (-(2 / p)) := by
        intro u
        rw [lpNormPow_eq_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hg := gridPt_pos hM (u i)
        simp only [gridScaleVec, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hg _),
          Real.mul_rpow (abs_nonneg _) (Real.rpow_pos_of_pos hg _).le, ← Real.rpow_mul hg.le]
        congr 2; ring
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hcoord_avg : ∀ i : Fin n,
          ((M : ℝ) ^ n)⁻¹ * ∑ u : U, |y i| ^ (2 : ℝ) * (gridPt M (u i)) ^ (-(2 / p)) ≤
          (p / (p - 2)) * |y i| ^ (2 : ℝ) := by
        intro i
        let eI : U ≃ Fin M × ({ t : Fin n // t ≠ i } → Fin M) :=
          { toFun := fun u ↦ (u i, fun t ↦ u t.1)
            invFun := fun q t ↦ if ht : t = i then q.1 else q.2 ⟨t, ht⟩
            left_inv := fun u ↦ by funext t; by_cases ht : t = i <;> simp [ht]
            right_inv := fun ⟨j, g⟩ ↦
              Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ by simp [ht]) }
        rw [Fintype.sum_equiv eI
          (fun u ↦ |y i| ^ (2 : ℝ) * (gridPt M (u i)) ^ (-(2 / p)))
          (fun q ↦ |y i| ^ (2 : ℝ) * (gridPt M q.1) ^ (-(2 / p)))
          (fun _ ↦ rfl), Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, ← Finset.mul_sum]
        have hsub_n : Fintype.card { t : Fin n // t ≠ i } + 1 = n := by
          have h1 : Fintype.card { t : Fin n // t = i } = 1 := Fintype.card_unique
          have h2 : Fintype.card { t : Fin n // t ≠ i } =
              Fintype.card (Fin n) - Fintype.card { t : Fin n // t = i } :=
            Fintype.card_subtype_compl (p := fun t : Fin n ↦ t = i)
          rw [h1, Fintype.card_fin] at h2; omega
        have hpow : (M : ℝ) ^ n = (M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } * (M : ℝ) := by
          rw [← pow_succ, hsub_n]
        have hrw : ((M : ℝ) ^ n)⁻¹ *
            ((M : ℝ) ^ Fintype.card { t : Fin n // t ≠ i } *
              (|y i| ^ (2 : ℝ) * ∑ j : Fin M, (gridPt M j) ^ (-(2 / p)))) =
            ((M : ℝ)⁻¹ * ∑ j : Fin M, (gridPt M j) ^ (-(2 / p))) * |y i| ^ (2 : ℝ) := by
          rw [hpow]; field_simp [hM_pos'.ne']
        rw [Nat.cast_pow, hrw]
        exact mul_le_mul_of_nonneg_right (gridAvg_rpow_neg_two_div_le hM hp)
          (Real.rpow_nonneg (abs_nonneg _) _)
      have hholder := sum_sq_le_sum_rpow_mul_card hp (Finset.univ : Finset (Fin n)) y
      rw [Finset.card_univ, Fintype.card_fin] at hholder
      have hY2 : (∑ i : Fin n, |y i| ^ p) ^ (2 / p) = Y ^ 2 := by
        dsimp only [Y]; rw [lpNorm_eq_rpow, lpNormPow_eq_sum]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _)]
        congr 1; push_cast; ring
      rw [hY2] at hholder
      calc ∑ i : Fin n, ((M : ℝ) ^ n)⁻¹ *
              ∑ u : U, |y i| ^ (2 : ℝ) * (gridPt M (u i)) ^ (-(2 / p))
          ≤ ∑ i : Fin n, (p / (p - 2)) * |y i| ^ (2 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hcoord_avg i
        _ = (p / (p - 2)) * ∑ i : Fin n, |y i| ^ (2 : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (p / (p - 2)) * (Y ^ 2 * (n : ℝ) ^ (1 - 2 / p)) :=
            mul_le_mul_of_nonneg_left hholder (div_nonneg hp0.le (by linarith))
        _ = (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by ring
    have hmarkov : Bnorm * (((M : ℝ) ^ n)⁻¹ * (BadNorm.card : ℝ)) ≤
        ((M : ℝ) ^ n)⁻¹ * ∑ u : U, lpNormPow 2 (gridScaleVec p u y) := by
      rw [show Bnorm * (((M : ℝ) ^ n)⁻¹ * (BadNorm.card : ℝ)) =
          ((M : ℝ) ^ n)⁻¹ * ∑ _u ∈ BadNorm, Bnorm by rw [Finset.sum_const, nsmul_eq_mul]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ _u ∈ BadNorm, Bnorm
          ≤ ∑ u ∈ BadNorm, lpNormPow 2 (gridScaleVec p u y) :=
            Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2.le
        _ ≤ ∑ u : U, lpNormPow 2 (gridScaleVec p u y) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              lpNormPow_nonneg 2 _
    have hcomb := hmarkov.trans havg
    have h20 : Bnorm * (((M : ℝ) ^ n)⁻¹ * (BadNorm.card : ℝ)) ≤ Bnorm * (1 / 20) := by
      refine hcomb.trans_eq ?_; dsimp [Bnorm]; ring
    exact le_of_mul_le_mul_left h20 hBnorm_pos
  -- Bound 4: For any good `u ∉ BadLow ∪ BadHigh ∪ BadNorm`, CountSketch succeeds w.p. ≥ 19/20.
  let BadU := BadLow ∪ BadHigh ∪ BadNorm
  let BadAll := Finset.univ.filter fun seed : CoarseTrialSeed M ℓ₀ b₀ n ↦
    ¬ (F / 8 ≤ coarseTrialDecode p seed (coarseTrialMatrix p seed *ᵥ y) ∧
       coarseTrialDecode p seed (coarseTrialMatrix p seed *ᵥ y) ≤ 40 * F)
  have hcond_cs : ∀ u : U, u ∉ BadU →
      ((Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ))⁻¹ *
        ((Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
          ¬ (F / 8 ≤ coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ∧
             coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ≤ 40 * F)).card :
          ℝ) ≤ 1 / 20 := by
    intro u hu
    have hnotLow : u ∉ BadLow := fun hm ↦ hu (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    have hnotHigh : u ∉ BadHigh :=
      fun hm ↦ hu (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    have hnotNorm : u ∉ BadNorm := fun hm ↦ hu (Finset.mem_union_right _ hm)
    let z := gridScaleVec p u y
    have hlow : ∃ i₀ : Fin n, F / 4 ≤ |z i₀| ^ p := by
      by_contra hnot; push Not at hnot
      exact hnotLow (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    have hhigh : ∀ i : Fin n, |z i| ^ p ≤ 20 * F := by
      intro i; by_contra hgt; push Not at hgt
      exact hnotHigh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hgt⟩⟩)
    have hnorm : lpNormPow 2 z ≤ 20 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
      by_contra hgt; push Not at hgt
      exact hnotNorm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    have hcs := countSketch_tail_guarantee (n := n) (k := 0) (b := b₀) (ℓ := ℓ₀) hb₀ (by omega)
      (δ := 1 / 20) (by norm_num) (by
        have hrw : (n : ℝ) / (1 / 20 : ℝ) = 20 * (n : ℝ) := by ring
        rw [hrw]; exact hℓ₀_ge) z
    have hthr_le : Real.sqrt 8 * lpNorm 2 (tailVec 0 z) / Real.sqrt (b₀ : ℝ) ≤ Y / (30 * p) := by
      have htail0 : lpNormPow 2 (tailVec 0 z) = lpNormPow 2 z := by
        rw [lpNormPow_tailVec_eq_sum_compl (by norm_num) 0 z]
        have hI0 : topKSet 0 z = ∅ :=
          Finset.card_eq_zero.mp (by simpa using (topKSet_spec 0 z).1)
        simp [hI0, lpNormPow_eq_sum]
      have hlp2_sq : lpNorm 2 (tailVec 0 z) ^ 2 = lpNormPow 2 z := by
        have h := lpNorm_rpow (p := 2) (by norm_num) (tailVec 0 z)
        rw [htail0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
        exact h
      have hsq : (Real.sqrt 8 * lpNorm 2 (tailVec 0 z) / Real.sqrt (b₀ : ℝ)) ^ 2 ≤
          (Y / (30 * p)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hlp2_sq, Real.sq_sqrt hb₀_pos.le,
          div_pow, div_le_div_iff₀ hb₀_pos (by positivity)]
        have h1 : 8 * lpNormPow 2 z ≤ 160 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
          linarith only [hnorm]
        have h2 : 160000 * p ^ 2 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 ≤
            (b₀ : ℝ) * Y ^ 2 := mul_le_mul_of_nonneg_right hb₀_ge (sq_nonneg Y)
        have h3 : (8 * lpNormPow 2 z) * (30 * p) ^ 2 ≤
            144000 * p ^ 2 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (30 * p))
          linarith only [this]
        have hnn : 0 ≤ p ^ 2 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) * Y ^ 2 := by
          have : 0 < p - 2 := by linarith only [hp]
          positivity
        linarith only [h2, h3, hnn]
      have hlhs_nn : 0 ≤ Real.sqrt 8 * lpNorm 2 (tailVec 0 z) / Real.sqrt (b₀ : ℝ) :=
        div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (lpNorm_nonneg _ _)) (Real.sqrt_nonneg _)
      have hrhs_nn : 0 ≤ Y / (30 * p) := by positivity
      nlinarith only [hsq, hlhs_nn, hrhs_nn]
    let GoodCS := Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
      ∀ i : Fin n, |countSketchVecEst ω z i - z i| ≤
        Real.sqrt 8 * lpNorm 2 (tailVec 0 z) / Real.sqrt (b₀ : ℝ)
    let BadCS := Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
      ¬ (F / 8 ≤ coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ∧
         coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ≤ 40 * F)
    have hdisj : Disjoint GoodCS BadCS := by
      rw [Finset.disjoint_left]
      intro ω hG hB
      have herr : ∀ i : Fin n, |countSketchVecEst ω z i - z i| ≤ Y / (30 * p) := fun i ↦
        ((Finset.mem_filter.mp hG).2 i).trans hthr_le
      have hdec_eq : coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) =
          (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
            fun i : Fin n ↦ |countSketchVecEst ω z i|) ^ p := by
        unfold coarseTrialDecode
        have hn0 : 0 < n := by omega
        simp only [hn0, ↓reduceDIte]
        rw [coarseTrialMatrix_mulVec, countSketchDecodeVec_mulVec]
      refine (Finset.mem_filter.mp hB).2 ?_
      rw [hdec_eq]
      let Mhat := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        fun i : Fin n ↦ |countSketchVecEst ω z i|
      constructor
      · rcases hlow with ⟨i₀, hi₀⟩
        have hzi₀ : (1 / 4 : ℝ) ^ (1 / p) * Y ≤ |z i₀| := by
          have := Real.rpow_le_rpow (by positivity) hi₀ (show 0 ≤ 1 / p by positivity)
          rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hF_pos.le,
            ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at this
          simpa [Y, lpNorm_eq_rpow, one_div] using this
        have h4inv : (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / p) := by
          have h1 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / p) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
              (one_div_le_one_div_of_le (by norm_num) hp.le)
          have h2 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one,
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith only [h1, h2]
        have h1m_pos : 0 < 1 - 1 / (15 * p) := by
          have : 1 / (15 * p) < 1 / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hp]
          linarith only [this]
        have hhat_ge : (1 / 4 : ℝ) ^ (1 / p) * (1 - 1 / (15 * p)) * Y ≤
            |countSketchVecEst ω z i₀| := by
          have habs := abs_sub_abs_le_abs_sub (z i₀) (countSketchVecEst ω z i₀)
          rw [abs_sub_comm] at habs
          have h30 : Y / (30 * p) ≤ (1 / 4 : ℝ) ^ (1 / p) * (1 / (15 * p)) * Y := by
            have hmul := mul_le_mul_of_nonneg_right h4inv (show 0 ≤ 1 / (15 * p) * Y by positivity)
            have heq : (1 / 2 : ℝ) * (1 / (15 * p) * Y) = Y / (30 * p) := by
              field_simp [hp0.ne']; ring
            linarith only [hmul, heq]
          linarith only [habs, herr i₀, hzi₀, h30]
        have hM_ge : (1 / 4 : ℝ) ^ (1 / p) * (1 - 1 / (15 * p)) * Y ≤ Mhat :=
          hhat_ge.trans (Finset.le_sup' (fun i : Fin n ↦ |countSketchVecEst ω z i|)
            (Finset.mem_univ i₀))
        have hpow_ge := Real.rpow_le_rpow (by positivity) hM_ge hp0.le
        have h1m_pow : (1 / 2 : ℝ) ≤ (1 - 1 / (15 * p)) ^ p := by
          let u_inv : ℝ := (1 - 1 / (15 * p))⁻¹
          have hu_eq : u_inv = 1 + 1 / (15 * p - 1) := by
            dsimp [u_inv]; field_simp [h1m_pos.ne', (show 15 * p - 1 ≠
              0 by linarith only [hp])]; ring
          have hu_le : u_inv ≤ Real.exp (1 / (15 * p - 1)) := by
            rw [hu_eq, add_comm]; exact Real.add_one_le_exp _
          have hu_pow : u_inv ^ p ≤ Real.exp (p / (15 * p - 1)) := by
            calc u_inv ^ p ≤ Real.exp (1 / (15 * p - 1)) ^ p :=
                  Real.rpow_le_rpow (by positivity) hu_le hp0.le
              _ = Real.exp (1 / (15 * p - 1) * p) := (Real.exp_mul _ _).symm
              _ = Real.exp (p / (15 * p - 1)) := by ring_nf
          have hexp_le : Real.exp (p / (15 * p - 1)) ≤ 2 := by
            have harg : p / (15 * p - 1) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by linarith only [hp]) (by norm_num)]; linarith only [hp]
            exact (Real.exp_le_exp.mpr harg).trans exp_half_le_two
          have hup_le2 : u_inv ^ p ≤ 2 := hu_pow.trans hexp_le
          have hinv_eq : (1 - 1 / (15 * p)) ^ p = (u_inv ^ p)⁻¹ := by
            dsimp [u_inv]; rw [Real.inv_rpow h1m_pos.le, inv_inv]
          rw [hinv_eq, one_div]
          exact inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr h1m_pos) p) hup_le2
        refine le_trans ?_ hpow_ge
        rw [Real.mul_rpow (by positivity) hY_pos.le,
          Real.mul_rpow (by positivity) h1m_pos.le,
          ← Real.rpow_mul (by norm_num), one_div_mul_cancel hp0.ne', Real.rpow_one,
          lpNorm_rpow hp0.ne']
        have hF_nn : 0 ≤ F := hF_pos.le
        nlinarith only [h1m_pow, hF_nn]
      · have h20_ge1 : (1 : ℝ) ≤ (20 : ℝ) ^ (1 / p) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have hM_le : Mhat ≤ (20 : ℝ) ^ (1 / p) * (1 + 1 / (30 * p)) * Y := by
          refine Finset.sup'_le _ _ fun i _ ↦ ?_
          have hzi : |z i| ≤ (20 : ℝ) ^ (1 / p) * Y := by
            have := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (hhigh i)
              (show 0 ≤ 1 / p by positivity)
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
              Real.mul_rpow (by norm_num) hF_pos.le] at this
            simpa [Y, lpNorm_eq_rpow, one_div] using this
          have habs := abs_sub_abs_le_abs_sub (countSketchVecEst ω z i) (z i)
          have h30 : Y / (30 * p) ≤ (20 : ℝ) ^ (1 / p) * (1 / (30 * p)) * Y := by
            have hmul := mul_le_mul_of_nonneg_right h20_ge1
              (show 0 ≤ 1 / (30 * p) * Y by positivity)
            have heq : (1 : ℝ) * (1 / (30 * p) * Y) = Y / (30 * p) := by ring
            linarith only [hmul, heq]
          linarith only [habs, herr i, hzi, h30]
        have hM_nn : 0 ≤ Mhat := by
          exact le_trans (abs_nonneg _)
            (Finset.le_sup' (fun i : Fin n ↦ |countSketchVecEst ω z i|) (Finset.mem_univ ⟨0, hn⟩))
        have hpow_le := Real.rpow_le_rpow hM_nn hM_le hp0.le
        have h1p_pow : (1 + 1 / (30 * p)) ^ p ≤ 2 := by
          have h1 : 1 + 1 / (30 * p) ≤ Real.exp (1 / (30 * p)) := by
            rw [add_comm]; exact Real.add_one_le_exp _
          calc (1 + 1 / (30 * p)) ^ p ≤ Real.exp (1 / (30 * p)) ^ p :=
                Real.rpow_le_rpow (by positivity) h1 hp0.le
            _ = Real.exp (1 / (30 * p) * p) := (Real.exp_mul _ _).symm
            _ = Real.exp (1 / 30) := by congr 1; field_simp [hp0.ne']
            _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by norm_num)
            _ ≤ 2 := exp_half_le_two
        refine hpow_le.trans ?_
        rw [Real.mul_rpow (by positivity) hY_pos.le,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), one_div_mul_cancel hp0.ne', Real.rpow_one,
          lpNorm_rpow hp0.ne']
        have hF_nn : 0 ≤ F := hF_pos.le
        nlinarith only [h1p_pow, hF_nn]
    have hcard_sum : GoodCS.card + BadCS.card ≤ Fintype.card (CountSketchSeed ℓ₀ b₀ n) := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hcs_pos : (0 : ℝ) < Fintype.card (CountSketchSeed ℓ₀ b₀ n) := by
      exact_mod_cast Fintype.card_pos (α := CountSketchSeed ℓ₀ b₀ n)
    have hcard_sum_r : ((Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ))⁻¹ * (GoodCS.card : ℝ) +
        ((Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ))⁻¹ * (BadCS.card : ℝ) ≤ 1 := by
      rw [← mul_add, inv_mul_le_iff₀ hcs_pos, mul_one]
      exact_mod_cast hcard_sum
    rw [countSketchProb_eq] at hcs
    change 1 - 1 / 20 ≤ ((Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ))⁻¹ * (GoodCS.card : ℝ) at hcs
    linarith only [hcard_sum_r, hcs]
  -- Combine `BadU` and conditional `BadCS` over `CoarseTrialSeed = U × CountSketchSeed`.
  have hCS_pos : (0 : ℝ) < Fintype.card (CountSketchSeed ℓ₀ b₀ n) := by
    exact_mod_cast Fintype.card_pos (α := CountSketchSeed ℓ₀ b₀ n)
  have hcard_prod : (Fintype.card (CoarseTrialSeed M ℓ₀ b₀ n) : ℝ) =
      (M : ℝ) ^ n * (Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ) := by
    rw [show Fintype.card (CoarseTrialSeed M ℓ₀ b₀ n) =
        Fintype.card U * Fintype.card (CountSketchSeed ℓ₀ b₀ n) from Fintype.card_prod _ _,
      Nat.cast_mul, hU_card]
  have hBadAll_le : (BadAll.card : ℝ) ≤
      (BadU.card : ℝ) * (Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ) +
      ∑ u ∈ BadUᶜ, ((Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
        ¬ (F / 8 ≤ coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ∧
           coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ≤ 40 * F)).card : ℝ) := by
    have hsub : BadAll ⊆ (BadU ×ˢ (Finset.univ : Finset (CountSketchSeed ℓ₀ b₀ n))) ∪
        BadUᶜ.biUnion (fun u ↦ (Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
          ¬ (F / 8 ≤ coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ∧
             coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ≤ 40 * F)).map
          ⟨fun ω ↦ (u, ω), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      intro ⟨u, ω⟩ hmem
      by_cases hu : u ∈ BadU
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_compl.mpr hu, ?_⟩)
        exact Finset.mem_map.mpr
          ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
    have hc1 : BadAll.card ≤
        BadU.card * Fintype.card (CountSketchSeed ℓ₀ b₀ n) +
        ∑ u ∈ BadUᶜ, (Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
          ¬ (F / 8 ≤ coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ∧
             coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ≤ 40 * F)).card := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_product, Finset.card_univ]
      refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _
      exact le_of_eq (Finset.sum_congr rfl fun u _ ↦ Finset.card_map _)
    exact_mod_cast hc1
  have hBadU_le : ((M : ℝ) ^ n)⁻¹ * (BadU.card : ℝ) ≤ 1 / 5 := by
    have hcu : (BadU.card : ℝ) ≤ (BadLow.card : ℝ) + (BadHigh.card : ℝ) + (BadNorm.card : ℝ) := by
      have h1 : BadU.card ≤ (BadLow ∪ BadHigh).card + BadNorm.card := Finset.card_union_le _ _
      have h2 : (BadLow ∪ BadHigh).card ≤ BadLow.card + BadHigh.card := Finset.card_union_le _ _
      have : BadU.card ≤ BadLow.card + BadHigh.card + BadNorm.card := by omega
      exact_mod_cast this
    calc ((M : ℝ) ^ n)⁻¹ * (BadU.card : ℝ)
        ≤ ((M : ℝ) ^ n)⁻¹ * ((BadLow.card : ℝ) + (BadHigh.card : ℝ) + (BadNorm.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcu (by positivity)
      _ = ((M : ℝ) ^ n)⁻¹ * (BadLow.card : ℝ) + ((M : ℝ) ^ n)⁻¹ * (BadHigh.card : ℝ) +
            ((M : ℝ) ^ n)⁻¹ * (BadNorm.card : ℝ) := by ring
      _ ≤ 1 / 10 + 1 / 20 + 1 / 20 := by linarith only [hBadLow, hBadHigh, hBadNorm]
      _ = 1 / 5 := by norm_num
  have hcond_sum : ((M : ℝ) ^ n * (Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ))⁻¹ *
      ∑ u ∈ BadUᶜ, ((Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
        ¬ (F / 8 ≤ coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ∧
           coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ≤ 40 * F)).card : ℝ) ≤
      1 / 20 := by
    rw [mul_inv, mul_assoc, Finset.mul_sum]
    have hle : ∑ u ∈ BadUᶜ, ((Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ))⁻¹ *
        ((Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
          ¬ (F / 8 ≤ coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ∧
             coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ≤ 40 * F)).card : ℝ) ≤
        ∑ _u ∈ BadUᶜ, (1 / 20 : ℝ) :=
      Finset.sum_le_sum fun u hu ↦ hcond_cs u (Finset.mem_compl.mp hu)
    calc ((M : ℝ) ^ n)⁻¹ * ∑ u ∈ BadUᶜ, ((Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ))⁻¹ *
          ((Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
            ¬ (F / 8 ≤ coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ∧
               coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ≤ 40 * F)).card : ℝ)
        ≤ ((M : ℝ) ^ n)⁻¹ * ∑ _u ∈ BadUᶜ, (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((M : ℝ) ^ n)⁻¹ * (BadUᶜ.card : ℝ) * (1 / 20) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (1 / 20) := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          rw [inv_mul_le_iff₀ hU_pos, mul_one, ← hU_card]
          exact_mod_cast Finset.card_le_univ BadUᶜ
      _ = 1 / 20 := one_mul _
  rw [hcard_prod]
  calc ((M : ℝ) ^ n * (Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ))⁻¹ * (BadAll.card : ℝ)
      ≤ ((M : ℝ) ^ n * (Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ))⁻¹ *
          ((BadU.card : ℝ) * (Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ) +
            ∑ u ∈ BadUᶜ, ((Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
              ¬ (F / 8 ≤ coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ∧
                 coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ≤ 40 * F)).card :
              ℝ)) := mul_le_mul_of_nonneg_left hBadAll_le (by positivity)
    _ = ((M : ℝ) ^ n)⁻¹ * (BadU.card : ℝ) +
          ((M : ℝ) ^ n * (Fintype.card (CountSketchSeed ℓ₀ b₀ n) : ℝ))⁻¹ *
          ∑ u ∈ BadUᶜ, ((Finset.univ.filter fun ω : CountSketchSeed ℓ₀ b₀ n ↦
            ¬ (F / 8 ≤ coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ∧
               coarseTrialDecode p (u, ω) (coarseTrialMatrix p (u, ω) *ᵥ y) ≤ 40 * F)).card :
            ℝ) := by
        rw [mul_add]; congr 1; field_simp [hU_pos.ne', hCS_pos.ne']
    _ ≤ 1 / 5 + 1 / 20 := add_le_add hBadU_le hcond_sum
    _ = 1 / 4 := by norm_num

/-- Multi-trial median coarse `F_p` guarantee: with `R₀ ≥ 16 * log (1 / δ)` independent coarse
trials (`M = 2 * n`, `b₀ ≥ 160000 * p ^ 2 * (p / (p - 2)) * n ^ (1 - 2 / p)`,
`ℓ₀ ≥ 16 * log (20 * n)`), the failure probability of `coarseFpDecode` lying outside
`[‖y‖_p^p / 8, 40 * ‖y‖_p^p]` is at most `δ`. -/
theorem coarseFp_guarantee {n R₀ ℓ₀ b₀ : ℕ} (hn : 1 ≤ n) (hb₀ : 1 ≤ b₀)
    {p δ : ℝ} (hp : 2 < p) (hδ0 : 0 < δ)
    (hb₀_ge : 160000 * p ^ 2 * (p / (p - 2)) * (n : ℝ) ^ (1 - 2 / p) ≤ (b₀ : ℝ))
    (hℓ₀_ge : 16 * Real.log (20 * (n : ℝ)) ≤ (ℓ₀ : ℝ))
    (hR₀_ge : 16 * Real.log (1 / δ) ≤ (R₀ : ℝ))
    (y : Fin n → ℝ) :
    ((Fintype.card (Fin R₀ → CoarseTrialSeed (2 * n) ℓ₀ b₀ n) : ℝ))⁻¹ *
      ((@Finset.filter _ (fun seeds : Fin R₀ → CoarseTrialSeed (2 * n) ℓ₀ b₀ n ↦
        ¬ (lpNormPow p y / 8 ≤ coarseFpDecode p seeds (coarseFpMatrix p seeds *ᵥ y) ∧
           coarseFpDecode p seeds (coarseFpMatrix p seeds *ᵥ y) ≤ 40 * lpNormPow p y))
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ δ := by
  classical
  rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)]
  have hM : 1 ≤ 2 * n := by omega
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin b₀) := ⟨⟨0, hb₀⟩⟩
  let S := CoarseTrialSeed (2 * n) ℓ₀ b₀ n
  let F := lpNormPow p y
  have hS_pos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  let p₀ : S → ℝ := fun _ ↦ ((Fintype.card S : ℝ))⁻¹
  have hp₀_nn : ∀ s, 0 ≤ p₀ s := fun _ ↦ by positivity
  have hp₀_sum : ∑ s : S, p₀ s = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_inv_cancel₀ hS_pos.ne'
  let f : Fin R₀ → S → ℝ := fun _ s ↦
    if ¬ (F / 8 ≤ coarseTrialDecode p s (coarseTrialMatrix p s *ᵥ y) ∧
          coarseTrialDecode p s (coarseTrialMatrix p s *ᵥ y) ≤ 40 * F) then 1 else 0
  have hf0 : ∀ r s, 0 ≤ f r s := fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf1 : ∀ r s, f r s ≤ 1 := fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hμ : ∑ r : Fin R₀, ∑ s : S, p₀ s * f r s ≤ (R₀ : ℝ) / 4 := by
    have h1 : ∀ r : Fin R₀, ∑ s : S, p₀ s * f r s ≤ 1 / 4 := by
      intro r
      have hsum : ∑ s : S, p₀ s * f r s =
          ((Fintype.card S : ℝ))⁻¹ *
            ((Finset.univ.filter fun s : S ↦
              ¬ (F / 8 ≤ coarseTrialDecode p s (coarseTrialMatrix p s *ᵥ y) ∧
                 coarseTrialDecode p s (coarseTrialMatrix p s *ᵥ y) ≤ 40 * F)).card : ℝ) := by
        have hpt : ∀ s : S, p₀ s * f r s =
            if ¬ (F / 8 ≤ coarseTrialDecode p s (coarseTrialMatrix p s *ᵥ y) ∧
                  coarseTrialDecode p s (coarseTrialMatrix p s *ᵥ y) ≤ 40 * F) then
              p₀ s else 0 := fun s ↦ by dsimp [f]; split_ifs <;> ring
        simp_rw [hpt]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum]
      have h1 := coarseTrial_fail_le hn hb₀ hp hb₀_ge hℓ₀_ge y
      rw [Finset.filter_congr_decidable _ _ (Classical.decPred _)] at h1
      exact h1
    calc ∑ r : Fin R₀, ∑ s : S, p₀ s * f r s
        ≤ ∑ _r : Fin R₀, (1 / 4 : ℝ) := Finset.sum_le_sum fun r _ ↦ h1 r
      _ = (R₀ : ℝ) / 4 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
  have hch := fin_chernoff_bounded_sum (m := R₀) (Ω := fun _ ↦ S)
    (fun _ ↦ p₀) (fun _ ↦ hp₀_nn) (fun _ ↦ hp₀_sum) f hf0 hf1 hμ
    (show (0 : ℝ) < 1 / 2 by norm_num) (t := (R₀ : ℝ) / 2)
  let c : ℝ := (F / 8 + 40 * F) / 2
  let rad : ℝ := (40 * F - F / 8) / 2
  have hinterval : ∀ v : ℝ, (F / 8 ≤ v ∧ v ≤ 40 * F) ↔ |v - c| ≤ rad := fun v ↦ by
    rw [abs_le]; dsimp [c, rad]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hsub : (Finset.univ.filter fun seeds : Fin R₀ → S ↦
        ¬ (F / 8 ≤ coarseFpDecode p seeds (coarseFpMatrix p seeds *ᵥ y) ∧
           coarseFpDecode p seeds (coarseFpMatrix p seeds *ᵥ y) ≤ 40 * F)) ⊆
      (Finset.univ.filter fun seeds : Fin R₀ → S ↦
        (R₀ : ℝ) / 2 ≤ ∑ r : Fin R₀, f r (seeds r)) := by
    intro seeds hseeds
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hfail := (Finset.mem_filter.mp hseeds).2
    rw [coarseFpDecode_mulVec] at hfail
    let Pbad : Fin R₀ → Prop := fun r ↦
      ¬ (F / 8 ≤ coarseTrialDecode p (seeds r) (coarseTrialMatrix p (seeds r) *ᵥ y) ∧
         coarseTrialDecode p (seeds r) (coarseTrialMatrix p (seeds r) *ᵥ y) ≤ 40 * F)
    have hbad_ge : R₀ ≤ 2 * (Finset.univ.filter Pbad).card := by
      by_contra hlt
      have hlt' : 2 * (Finset.univ.filter Pbad).card < R₀ := lt_of_not_ge hlt
      have hgood_gt : Fintype.card (Fin R₀) < 2 * (Finset.univ.filter fun r : Fin R₀ ↦
          |coarseTrialDecode p (seeds r) (coarseTrialMatrix p (seeds r) *ᵥ y) - c| ≤ rad).card := by
        have hcompl : (Finset.univ.filter fun r : Fin R₀ ↦
            |coarseTrialDecode p (seeds r) (coarseTrialMatrix p (seeds r) *ᵥ y) - c| ≤ rad) =
            (Finset.univ.filter Pbad)ᶜ := by
          ext r; simp [Pbad, hinterval]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
        have hle : (Finset.univ.filter Pbad).card ≤ R₀ := by
          calc _ ≤ (Finset.univ : Finset (Fin R₀)).card := Finset.card_le_univ _
            _ = R₀ := Fintype.card_fin R₀
        omega
      have hmed := Cslib.abs_median_sub_le hgood_gt
      exact hfail ((hinterval _).mpr hmed)
    have hsum_eq : ∑ r : Fin R₀, f r (seeds r) = ((Finset.univ.filter Pbad).card : ℝ) := by
      simp only [f, Pbad, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    have hbad_r : (R₀ : ℝ) ≤ 2 * ((Finset.univ.filter Pbad).card : ℝ) := by exact_mod_cast hbad_ge
    linarith
  have hprod_eq : ∀ seeds : Fin R₀ → S,
      (∏ r : Fin R₀, p₀ (seeds r)) = ((Fintype.card (Fin R₀ → S) : ℝ))⁻¹ := by
    intro seeds
    simp only [p₀, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, inv_pow]
  have hprob_le : ((Fintype.card (Fin R₀ → S) : ℝ))⁻¹ *
        ((Finset.univ.filter fun seeds : Fin R₀ → S ↦
          ¬ (F / 8 ≤ coarseFpDecode p seeds (coarseFpMatrix p seeds *ᵥ y) ∧
             coarseFpDecode p seeds (coarseFpMatrix p seeds *ᵥ y) ≤ 40 * F)).card : ℝ) ≤
      ∑ seeds ∈ (Finset.univ.filter fun seeds : Fin R₀ → S ↦
        (R₀ : ℝ) / 2 ≤ ∑ r : Fin R₀, f r (seeds r)), ∏ r : Fin R₀, p₀ (seeds r) := by
    simp_rw [hprod_eq, Finset.sum_const, nsmul_eq_mul, mul_comm _ (((Fintype.card _ : ℝ))⁻¹)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  refine hprob_le.trans (hch.trans ?_)
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog_le : Real.exp (-(1 / 2 * ((R₀ : ℝ) / 2)) +
      (Real.exp (1 / 2) - 1) * ((R₀ : ℝ) / 4)) ≤ Real.exp (-(R₀ : ℝ) / 16) := by
    refine Real.exp_le_exp.mpr ?_
    have hR_nn : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg R₀
    nlinarith only [hexp_half, hR_nn]
  refine hlog_le.trans ?_
  calc Real.exp (-(R₀ : ℝ) / 16)
      ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith only [hR₀_ge])
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

end

end Papers.arxiv_2408_08494
