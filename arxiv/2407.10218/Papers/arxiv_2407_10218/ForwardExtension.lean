module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10218.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2407_10218.PreliminaryProperties
import Papers.arxiv_2407_10218.SemiWavefrontExistence

/-!
# Forward Maximal Extension of Semi-Wavefronts

Constructs under standard Lean axioms the maximal forward continuation of a negative-half-line
semi-wavefront `(η₀, β₀)` on `(-∞, 0]` to its maximal positivity interval `(-∞, τ)` (`0 < τ ≤ +∞`),
needed at the start of Section 5 (`section-5`) for Proposition `p:zbeta0` and Theorem 2 (`th-2`).

## Main declarations

* `Papers.«arxiv-2407.10218».semiWavefront_of_first_integral_open`: converse of Lemma 2 on an
  open negative half-line `ltThresholdSet τ` (`0 < τ`).
* `Papers.«arxiv-2407.10218».exists_forward_extension_semiWavefront`: extends any semi-wavefront
  on `(-∞, 0]` forward to a maximal semi-wavefront on `(-∞, τ)` with `waveThreshold β = τ`,
  `η' > 0`, `0 < β < 1`, `β' < 0` on `(-∞, τ)`, and `β(τ⁻) = 0` whenever `τ < +∞`.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 5,
  first paragraph and `Proof of Theorem th-2`).
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section ForwardExtension

/-- Right-hand side of the autonomous 3D forward ODE for `y = (η, η', β)`. -/
private noncomputable def forwardRHS (D c : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (z.2.1, -c * z.2.1 + z.1 * z.2.2,
    (c * (1 - z.2.2) - z.2.1 - c * z.1) / (D * z.1 * z.2.2))

/-- A forward solution `y = (η, η', β)` on `[0, T]` starting at `z₀` with `η > 0, β > 0`. -/
private def IsForwardSol (D c : ℝ) (z₀ : ℝ × ℝ × ℝ) (T : ℝ) (y : ℝ → ℝ × ℝ × ℝ) : Prop :=
  0 ≤ T ∧ y 0 = z₀ ∧
    (∀ ξ ∈ Icc 0 T, 0 < (y ξ).1 ∧ 0 < (y ξ).2.2) ∧
    ∀ ξ ∈ Icc 0 T, HasDerivWithinAt y (forwardRHS D c (y ξ)) (Icc 0 T) ξ

private theorem hasDerivWithinAt_fst3 {y : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt y v s x) : HasDerivWithinAt (fun t ↦ (y t).1) v.1 s x :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt x h

private theorem hasDerivWithinAt_snd1 {y : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt y v s x) : HasDerivWithinAt (fun t ↦ (y t).2.1) v.2.1 s x :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt x h

private theorem hasDerivWithinAt_snd2 {y : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt y v s x) : HasDerivWithinAt (fun t ↦ (y t).2.2) v.2.2 s x :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt x h

private theorem hasDerivAt_fst3 {y : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {x : ℝ}
    (h : HasDerivAt y v x) : HasDerivAt (fun t ↦ (y t).1) v.1 x :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_snd1 {y : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {x : ℝ}
    (h : HasDerivAt y v x) : HasDerivAt (fun t ↦ (y t).2.1) v.2.1 x :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_snd2 {y : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {x : ℝ}
    (h : HasDerivAt y v x) : HasDerivAt (fun t ↦ (y t).2.2) v.2.2 x :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt x h

private theorem forwardRHS_continuousAt {D c : ℝ} (hD : 0 < D) {z : ℝ × ℝ × ℝ}
    (hu : 0 < z.1) (hw : 0 < z.2.2) : ContinuousAt (forwardRHS D c) z := by
  have h1 : ContinuousAt (fun w : ℝ × ℝ × ℝ ↦ w.2.1) z :=
    (continuous_fst.comp continuous_snd).continuousAt
  have h2 : ContinuousAt (fun w : ℝ × ℝ × ℝ ↦ -c * w.2.1 + w.1 * w.2.2) z :=
    (h1.const_mul (-c)).add
      (continuous_fst.continuousAt.mul (continuous_snd.comp continuous_snd).continuousAt)
  have h3 : ContinuousAt (fun w : ℝ × ℝ × ℝ ↦
      (c * (1 - w.2.2) - w.2.1 - c * w.1) / (D * w.1 * w.2.2)) z :=
    ContinuousAt.div
      ((((continuousAt_const.sub (continuous_snd.comp continuous_snd).continuousAt).const_mul c).sub
        h1).sub (continuous_fst.continuousAt.const_mul c))
      ((continuous_fst.continuousAt.const_mul D).mul
        (continuous_snd.comp continuous_snd).continuousAt)
      (mul_pos (mul_pos hD hu) hw).ne'
  exact h1.prodMk (h2.prodMk h3)

/-- Scalar clamp onto `[a, b]` (`a ≤ b`). -/
private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private theorem clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampIcc a b x ∈ Icc a b := by
  refine ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private theorem clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) :
    clampIcc a b x = x := by
  dsimp [clampIcc]
  rw [min_eq_right hx.2, max_eq_right hx.1]

private theorem abs_clampIcc_sub_le (a b x y : ℝ) :
    |clampIcc a b x - clampIcc a b y| ≤ |x - y| := by
  dsimp [clampIcc]
  have h1 : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
    rcases max_choice a (min b x) with h | h <;> rcases max_choice a (min b y) with h' | h' <;>
      rw [h, h', abs_le] <;> constructor <;>
      linarith [le_max_left a (min b x), le_max_right a (min b x),
        le_max_left a (min b y), le_max_right a (min b y),
        le_abs_self (min b x - min b y), neg_le_abs (min b x - min b y)]
  have h2 : |min b x - min b y| ≤ |x - y| := by
    rcases min_choice b x with h | h <;> rcases min_choice b y with h' | h' <;>
      rw [h, h', abs_le] <;> constructor <;>
      linarith [min_le_left b x, min_le_right b x, min_le_left b y, min_le_right b y,
        le_abs_self (x - y), neg_le_abs (x - y)]
  exact h1.trans h2

/-- Box bound and Lipschitz constant for `forwardRHS D c` on the box
`u_min ≤ u ≤ M`, `|v| ≤ M`, `w_min ≤ w ≤ M` (`u_min, w_min, M > 0`). -/
private theorem forwardRHS_bound_lip {D c u_min w_min M : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hu_min : 0 < u_min) (hw_min : 0 < w_min) (hM : 0 < M) :
    let B : Set (ℝ × ℝ × ℝ) :=
      {z | u_min ≤ z.1 ∧ |z.1| ≤ M ∧ |z.2.1| ≤ M ∧ w_min ≤ z.2.2 ∧ |z.2.2| ≤ M}
    ∃ L K : ℝ≥0,
      (∀ z ∈ B, ‖forwardRHS D c z‖ ≤ (L : ℝ)) ∧
      LipschitzOnWith K (forwardRHS D c) B := by
  intro B
  set A_num : ℝ := c * (1 + M) + M + c * M
  have hA_pos : 0 < A_num := by positivity
  have hQ_pos : 0 < D * u_min * w_min := mul_pos (mul_pos hD hu_min) hw_min
  set L_val : ℝ := max (max M (c * M + M ^ 2)) (A_num / (D * u_min * w_min))
  set K_val : ℝ := max (max 1 (2 * M + c))
    ((2 * c + 1) / (D * u_min * w_min) + (A_num * (2 * D * M)) / (D * u_min * w_min) ^ 2)
  have hL_nn : 0 ≤ L_val := le_trans hM.le (le_trans (le_max_left _ _) (le_max_left _ _))
  have hK_nn : 0 ≤ K_val :=
    le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_left _ _))
  set L : ℝ≥0 := ⟨L_val, hL_nn⟩
  set K : ℝ≥0 := ⟨K_val, hK_nn⟩
  have hnorm_Q : ∀ z ∈ B, D * u_min * w_min ≤ D * z.1 * z.2.2 := fun z hz ↦
    mul_le_mul (mul_le_mul_of_nonneg_left hz.1 hD.le) hz.2.2.2.1 hw_min.le
      (mul_pos hD (hu_min.trans_le hz.1)).le
  have hnorm_N : ∀ z ∈ B, |c * (1 - z.2.2) - z.2.1 - c * z.1| ≤ A_num := fun z hz ↦ by
    dsimp [A_num]
    have h1 := abs_sub (c * (1 - z.2.2) - z.2.1) (c * z.1)
    have h2 := abs_sub (c * (1 - z.2.2)) z.2.1
    rw [abs_mul, abs_of_pos hc] at h1 h2
    have h3 : |1 - z.2.2| ≤ 1 + |z.2.2| := by simpa using abs_sub (1 : ℝ) z.2.2
    have h4 : c * (1 + |z.2.2|) + |z.2.1| + c * |z.1| ≤ c * (1 + M) + M + c * M := by
      gcongr
      · exact hz.2.2.2.2
      · exact hz.2.2.1
      · exact hz.2.1
    nlinarith [hc]
  refine ⟨L, K, fun z hz ↦ ?_, ?_⟩
  · change max ‖(forwardRHS D c z).1‖
        (max ‖(forwardRHS D c z).2.1‖ ‖(forwardRHS D c z).2.2‖) ≤ L_val
    refine max_le ?_ (max_le ?_ ?_)
    · rw [Real.norm_eq_abs]
      exact hz.2.2.1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · rw [Real.norm_eq_abs]
      have h1 : |-c * z.2.1 + z.1 * z.2.2| ≤ c * |z.2.1| + |z.1| * |z.2.2| := by
        calc |-c * z.2.1 + z.1 * z.2.2|
            ≤ |-c * z.2.1| + |z.1 * z.2.2| := abs_add_le _ _
          _ = c * |z.2.1| + |z.1| * |z.2.2| := by
              rw [abs_mul, abs_neg, abs_of_pos hc, abs_mul]
      have h2 : c * |z.2.1| + |z.1| * |z.2.2| ≤ c * M + M ^ 2 := by
        have hsq : |z.1| * |z.2.2| ≤ M ^ 2 := by
          rw [sq]; exact mul_le_mul hz.2.1 hz.2.2.2.2 (abs_nonneg _) hM.le
        nlinarith [hc, hz.2.2.1]
      exact (h1.trans h2).trans (le_trans (le_max_right _ _) (le_max_left _ _))
    · dsimp [forwardRHS]
      rw [abs_div, abs_of_pos (hQ_pos.trans_le (hnorm_Q z hz))]
      have hdiv := div_le_div₀ hA_pos.le (hnorm_N z hz) hQ_pos (hnorm_Q z hz)
      exact hdiv.trans (le_max_right _ _)
  · refine lipschitzOnWith_iff_norm_sub_le.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have h1_le : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
    have h2_le : |z₁.2.1 - z₂.2.1| ≤ ‖z₁ - z₂‖ := by
      calc |z₁.2.1 - z₂.2.1| = ‖(z₁ - z₂).2.1‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖(z₁ - z₂).2‖ := norm_fst_le _
        _ ≤ ‖z₁ - z₂‖ := norm_snd_le _
    have h3_le : |z₁.2.2 - z₂.2.2| ≤ ‖z₁ - z₂‖ := by
      calc |z₁.2.2 - z₂.2.2| = ‖(z₁ - z₂).2.2‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖(z₁ - z₂).2‖ := norm_snd_le _
        _ ≤ ‖z₁ - z₂‖ := norm_snd_le _
    change max ‖(forwardRHS D c z₁ - forwardRHS D c z₂).1‖
        (max ‖(forwardRHS D c z₁ - forwardRHS D c z₂).2.1‖
          ‖(forwardRHS D c z₁ - forwardRHS D c z₂).2.2‖) ≤ K_val * ‖z₁ - z₂‖
    refine max_le ?_ (max_le ?_ ?_)
    · rw [Real.norm_eq_abs]
      have h1K : (1 : ℝ) ≤ K_val := le_trans (le_max_left _ _) (le_max_left _ _)
      calc |z₁.2.1 - z₂.2.1| ≤ 1 * ‖z₁ - z₂‖ := by simpa using h2_le
        _ ≤ K_val * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right h1K (norm_nonneg _)
    · rw [Real.norm_eq_abs]
      have heq : (-c * z₁.2.1 + z₁.1 * z₁.2.2) - (-c * z₂.2.1 + z₂.1 * z₂.2.2) =
          (z₁.1 - z₂.1) * z₁.2.2 + z₂.1 * (z₁.2.2 - z₂.2.2) - c * (z₁.2.1 - z₂.2.1) := by ring
      change |(-c * z₁.2.1 + z₁.1 * z₁.2.2) - (-c * z₂.2.1 + z₂.1 * z₂.2.2)| ≤ K_val * ‖z₁ - z₂‖
      rw [heq]
      have htri : |(z₁.1 - z₂.1) * z₁.2.2 + z₂.1 * (z₁.2.2 - z₂.2.2) - c * (z₁.2.1 - z₂.2.1)| ≤
          |z₁.1 - z₂.1| * |z₁.2.2| + |z₂.1| * |z₁.2.2 - z₂.2.2| + c * |z₁.2.1 - z₂.2.1| := by
        have h1 := abs_sub ((z₁.1 - z₂.1) * z₁.2.2 + z₂.1 * (z₁.2.2 - z₂.2.2))
          (c * (z₁.2.1 - z₂.2.1))
        have h2 := abs_add_le ((z₁.1 - z₂.1) * z₁.2.2) (z₂.1 * (z₁.2.2 - z₂.2.2))
        rw [abs_mul, abs_of_pos hc] at h1
        rw [abs_mul, abs_mul] at h2
        linarith
      have hbd2 : |z₁.1 - z₂.1| * |z₁.2.2| + |z₂.1| * |z₁.2.2 - z₂.2.2| + c * |z₁.2.1 - z₂.2.1| ≤
          ‖z₁ - z₂‖ * M + M * ‖z₁ - z₂‖ + c * ‖z₁ - z₂‖ := by
        gcongr
        · exact hz₁.2.2.2.2
        · exact hz₂.2.1
      have h2K : 2 * M + c ≤ K_val := le_trans (le_max_right _ _) (le_max_left _ _)
      calc |(z₁.1 - z₂.1) * z₁.2.2 + z₂.1 * (z₁.2.2 - z₂.2.2) - c * (z₁.2.1 - z₂.2.1)|
          ≤ ‖z₁ - z₂‖ * M + M * ‖z₁ - z₂‖ + c * ‖z₁ - z₂‖ := htri.trans hbd2
        _ = (2 * M + c) * ‖z₁ - z₂‖ := by ring
        _ ≤ K_val * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right h2K (norm_nonneg _)
    · rw [Real.norm_eq_abs]
      set N₁ := c * (1 - z₁.2.2) - z₁.2.1 - c * z₁.1
      set N₂ := c * (1 - z₂.2.2) - z₂.2.1 - c * z₂.1
      set Q₁ := D * z₁.1 * z₁.2.2
      set Q₂ := D * z₂.1 * z₂.2.2
      have hQ₁_ge : D * u_min * w_min ≤ Q₁ := hnorm_Q z₁ hz₁
      have hQ₂_ge : D * u_min * w_min ≤ Q₂ := hnorm_Q z₂ hz₂
      have hQ₁_pos : 0 < Q₁ := hQ_pos.trans_le hQ₁_ge
      have hQ₂_pos : 0 < Q₂ := hQ_pos.trans_le hQ₂_ge
      have hdiv_eq : N₁ / Q₁ - N₂ / Q₂ = (N₁ - N₂) / Q₁ + N₂ * (Q₂ - Q₁) / (Q₁ * Q₂) := by
        field_simp [hQ₁_pos.ne', hQ₂_pos.ne']; ring
      have hNdiff : |N₁ - N₂| ≤ (2 * c + 1) * ‖z₁ - z₂‖ := by
        have hEq : N₁ - N₂ = -c * (z₁.2.2 - z₂.2.2) - (z₁.2.1 - z₂.2.1) - c * (z₁.1 - z₂.1) := by
          dsimp [N₁, N₂]; ring
        rw [hEq]
        have h1 := abs_sub (-c * (z₁.2.2 - z₂.2.2) - (z₁.2.1 - z₂.2.1)) (c * (z₁.1 - z₂.1))
        have h2 := abs_sub (-c * (z₁.2.2 - z₂.2.2)) (z₁.2.1 - z₂.2.1)
        rw [abs_mul, abs_neg, abs_of_pos hc] at h2
        rw [abs_mul, abs_of_pos hc] at h1
        have h3 : c * |z₁.2.2 - z₂.2.2| + |z₁.2.1 - z₂.2.1| + c * |z₁.1 - z₂.1| ≤
            c * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ + c * ‖z₁ - z₂‖ := by gcongr
        linarith
      have hQdiff : |Q₂ - Q₁| ≤ (2 * D * M) * ‖z₁ - z₂‖ := by
        have hEq : Q₂ - Q₁ = D * (z₂.1 - z₁.1) * z₂.2.2 + D * z₁.1 * (z₂.2.2 - z₁.2.2) := by
          dsimp [Q₁, Q₂]; ring
        rw [hEq]
        calc |D * (z₂.1 - z₁.1) * z₂.2.2 + D * z₁.1 * (z₂.2.2 - z₁.2.2)|
            ≤ |D * (z₂.1 - z₁.1) * z₂.2.2| + |D * z₁.1 * (z₂.2.2 - z₁.2.2)| := abs_add_le _ _
          _ = D * |z₁.1 - z₂.1| * |z₂.2.2| + D * |z₁.1| * |z₁.2.2 - z₂.2.2| := by
              rw [abs_mul, abs_mul, abs_of_pos hD, abs_sub_comm z₂.1,
                abs_mul, abs_mul, abs_of_pos hD, abs_sub_comm z₂.2.2]
          _ ≤ D * ‖z₁ - z₂‖ * M + D * M * ‖z₁ - z₂‖ := by
              gcongr
              · exact hz₂.2.2.2.2
              · exact hz₁.2.1
          _ = (2 * D * M) * ‖z₁ - z₂‖ := by ring
      change |N₁ / Q₁ - N₂ / Q₂| ≤ K_val * ‖z₁ - z₂‖
      rw [hdiv_eq]
      have ht1 : |(N₁ - N₂) / Q₁| ≤ (2 * c + 1) / (D * u_min * w_min) * ‖z₁ - z₂‖ := by
        rw [abs_div, abs_of_pos hQ₁_pos]
        calc |N₁ - N₂| / Q₁ ≤ ((2 * c + 1) * ‖z₁ - z₂‖) / (D * u_min * w_min) :=
              div_le_div₀ (by positivity) hNdiff hQ_pos hQ₁_ge
          _ = (2 * c + 1) / (D * u_min * w_min) * ‖z₁ - z₂‖ := by ring
      have ht2 : |N₂ * (Q₂ - Q₁) / (Q₁ * Q₂)| ≤
          (A_num * (2 * D * M)) / (D * u_min * w_min) ^ 2 * ‖z₁ - z₂‖ := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hQ₁_pos hQ₂_pos)]
        have hnum : |N₂| * |Q₂ - Q₁| ≤ (A_num * (2 * D * M)) * ‖z₁ - z₂‖ := by
          calc |N₂| * |Q₂ - Q₁| ≤ A_num * ((2 * D * M) * ‖z₁ - z₂‖) :=
                mul_le_mul (hnorm_N z₂ hz₂) hQdiff (abs_nonneg _) hA_pos.le
            _ = (A_num * (2 * D * M)) * ‖z₁ - z₂‖ := by ring
        have hden : (D * u_min * w_min) ^ 2 ≤ Q₁ * Q₂ := by
          rw [sq]; exact mul_le_mul hQ₁_ge hQ₂_ge hQ_pos.le hQ₁_pos.le
        calc |N₂| * |Q₂ - Q₁| / (Q₁ * Q₂)
            ≤ ((A_num * (2 * D * M)) * ‖z₁ - z₂‖) / (D * u_min * w_min) ^ 2 :=
              div_le_div₀ (by positivity) hnum (sq_pos_of_pos hQ_pos) hden
          _ = (A_num * (2 * D * M)) / (D * u_min * w_min) ^ 2 * ‖z₁ - z₂‖ := by ring
      have h3K : (2 * c + 1) / (D * u_min * w_min) +
          (A_num * (2 * D * M)) / (D * u_min * w_min) ^ 2 ≤ K_val := le_max_right _ _
      calc |(N₁ - N₂) / Q₁ + N₂ * (Q₂ - Q₁) / (Q₁ * Q₂)|
          ≤ |(N₁ - N₂) / Q₁| + |N₂ * (Q₂ - Q₁) / (Q₁ * Q₂)| := abs_add_le _ _
        _ ≤ ((2 * c + 1) / (D * u_min * w_min) +
            (A_num * (2 * D * M)) / (D * u_min * w_min) ^ 2) * ‖z₁ - z₂‖ := by linarith
        _ ≤ K_val * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right h3K (norm_nonneg _)

/-- Local forward existence of a positive solution to `forwardRHS D c` on `[T, T + δ]` (`δ > 0`)
starting at any `z₁` with `z₁.1 > 0` and `z₁.2.2 > 0`. -/
private theorem forward_local_extend {D c T : ℝ} (hD : 0 < D) (hc : 0 < c)
    {z₁ : ℝ × ℝ × ℝ} (hu₁ : 0 < z₁.1) (hw₁ : 0 < z₁.2.2) :
    ∃ δ > 0, ∃ Y : ℝ → ℝ × ℝ × ℝ,
      Y T = z₁ ∧
      (∀ ξ ∈ Icc T (T + δ), 0 < (Y ξ).1 ∧ 0 < (Y ξ).2.2) ∧
      ∀ ξ ∈ Icc T (T + δ), HasDerivWithinAt Y (forwardRHS D c (Y ξ)) (Icc T (T + δ)) ξ := by
  set r : ℝ := min (z₁.1 / 2) (z₁.2.2 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hu₁) (half_pos hw₁)
  have hr_u : r ≤ z₁.1 / 2 := min_le_left _ _
  have hr_w : r ≤ z₁.2.2 / 2 := min_le_right _ _
  set u_min : ℝ := z₁.1 - r
  set u_max : ℝ := z₁.1 + r
  set v_min : ℝ := z₁.2.1 - r
  set v_max : ℝ := z₁.2.1 + r
  set w_min : ℝ := z₁.2.2 - r
  set w_max : ℝ := z₁.2.2 + r
  have hu_min_pos : 0 < u_min := by dsimp [u_min]; linarith
  have hw_min_pos : 0 < w_min := by dsimp [w_min]; linarith
  set M : ℝ := max (max u_max w_max) (|z₁.2.1| + r)
  have hM_pos : 0 < M := lt_of_lt_of_le (by dsimp [u_max]; linarith)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨L, K, hL, hK⟩ := forwardRHS_bound_lip hD hc hu_min_pos hw_min_pos hM_pos
  let proj : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z ↦
    (clampIcc u_min u_max z.1, clampIcc v_min v_max z.2.1, clampIcc w_min w_max z.2.2)
  have hproj_mem : ∀ z, u_min ≤ (proj z).1 ∧ |(proj z).1| ≤ M ∧ |(proj z).2.1| ≤ M ∧
      w_min ≤ (proj z).2.2 ∧ |(proj z).2.2| ≤ M := fun z ↦ by
    have h1 := clampIcc_mem (show u_min ≤ u_max by linarith) z.1
    have h2 := clampIcc_mem (show v_min ≤ v_max by linarith) z.2.1
    have h3 := clampIcc_mem (show w_min ≤ w_max by linarith) z.2.2
    refine ⟨h1.1, ?_, ?_, h3.1, ?_⟩
    · rw [abs_of_pos (hu_min_pos.trans_le h1.1)]
      exact h1.2.trans (le_trans (le_max_left _ _) (le_max_left _ _))
    · rw [abs_le]
      have hMv : |z₁.2.1| + r ≤ M := le_max_right _ _
      constructor <;> linarith [h2.1, h2.2, le_abs_self z₁.2.1, neg_le_abs z₁.2.1]
    · rw [abs_of_pos (hw_min_pos.trans_le h3.1)]
      exact h3.2.trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have hproj_lip : LipschitzWith 1 proj := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change max ‖(proj a - proj b).1‖ (max ‖(proj a - proj b).2.1‖ ‖(proj a - proj b).2.2‖) ≤
      ‖a - b‖
    refine max_le ?_ (max_le ?_ ?_)
    · rw [Real.norm_eq_abs]
      exact (abs_clampIcc_sub_le _ _ _ _).trans
        (by simpa [Real.norm_eq_abs] using norm_fst_le (a - b))
    · rw [Real.norm_eq_abs]
      refine (abs_clampIcc_sub_le _ _ _ _).trans ?_
      calc |a.2.1 - b.2.1| = ‖(a - b).2.1‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖(a - b).2‖ := norm_fst_le _
        _ ≤ ‖a - b‖ := norm_snd_le _
    · rw [Real.norm_eq_abs]
      refine (abs_clampIcc_sub_le _ _ _ _).trans ?_
      calc |a.2.2 - b.2.2| = ‖(a - b).2.2‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖(a - b).2‖ := norm_snd_le _
        _ ≤ ‖a - b‖ := norm_snd_le _
  set δ : ℝ := r / (2 * ((L : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  let G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z ↦ forwardRHS D c (proj z)
  have hG_bd : ∀ z, ‖G z‖ ≤ (L : ℝ) := fun z ↦ hL (proj z) (hproj_mem z)
  have hG_lip : LipschitzWith K G := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have h1 := hK.dist_le_mul (proj a) (hproj_mem a) (proj b) (hproj_mem b)
    have h2 := hproj_lip.dist_le_mul a b
    rw [NNReal.coe_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
  set a_rad : ℝ≥0 := Real.toNNReal ((L : ℝ) * δ + 1)
  have ha_val : (a_rad : ℝ) = (L : ℝ) * δ + 1 :=
    Real.coe_toNNReal _ (add_nonneg (mul_nonneg L.2 hδ_pos.le) zero_le_one)
  obtain ⟨Y, hYT, hYD⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    (f := fun _ z ↦ G z) (t₀ := (⟨T, le_rfl, by linarith⟩ : Icc T (T + δ)))
    (x₀ := z₁) (a := a_rad) (L := L) (K := K)
    { lipschitzOnWith := fun _ _ ↦ hG_lip.lipschitzOnWith
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ z _ ↦ hG_bd z
      mul_max_le := by
        have hmax : max (T + δ - T) (T - T) = δ := by
          rw [add_sub_cancel_left, sub_self, max_eq_left hδ_pos.le]
        rw [hmax, ha_val, NNReal.coe_zero, sub_zero]
        linarith }
  have hY_in : ∀ ξ ∈ Icc T (T + δ), ‖Y ξ - z₁‖ ≤ (L : ℝ) * δ := fun ξ hξ ↦ by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Y) (f' := fun t ↦ G (Y t)) (s := Icc T (T + δ))
      (fun t ht ↦ hYD t ht) (fun t _ ↦ hG_bd (Y t)) (convex_Icc T (T + δ))
      (⟨le_rfl, by linarith⟩ : T ∈ Icc T (T + δ)) hξ
    rw [hYT, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hξ.1)] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [hξ.2]) L.2)
  have hLδ_lt : (L : ℝ) * δ < r := by
    dsimp [δ]
    have hden : 0 < 2 * ((L : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [L.2, hr_pos]
  have hproj_eq : ∀ ξ ∈ Icc T (T + δ), proj (Y ξ) = Y ξ := fun ξ hξ ↦ by
    have hn : ‖Y ξ - z₁‖ < r := (hY_in ξ hξ).trans_lt hLδ_lt
    have h1 : |(Y ξ).1 - z₁.1| < r :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le (Y ξ - z₁)) hn
    have h2 : |(Y ξ).2.1 - z₁.2.1| < r := by
      refine lt_of_le_of_lt ?_ hn
      calc |(Y ξ).2.1 - z₁.2.1| = ‖(Y ξ - z₁).2.1‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖(Y ξ - z₁).2‖ := norm_fst_le _
        _ ≤ ‖Y ξ - z₁‖ := norm_snd_le _
    have h3 : |(Y ξ).2.2 - z₁.2.2| < r := by
      refine lt_of_le_of_lt ?_ hn
      calc |(Y ξ).2.2 - z₁.2.2| = ‖(Y ξ - z₁).2.2‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖(Y ξ - z₁).2‖ := norm_snd_le _
        _ ≤ ‖Y ξ - z₁‖ := norm_snd_le _
    rw [abs_lt] at h1 h2 h3
    ext
    · exact clampIcc_eq_self ⟨by dsimp [u_min]; linarith, by dsimp [u_max]; linarith⟩
    · exact clampIcc_eq_self ⟨by dsimp [v_min]; linarith, by dsimp [v_max]; linarith⟩
    · exact clampIcc_eq_self ⟨by dsimp [w_min]; linarith, by dsimp [w_max]; linarith⟩
  refine ⟨δ, hδ_pos, Y, hYT, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have hpeq := hproj_eq ξ hξ
    have hpm := hproj_mem (Y ξ)
    rw [hpeq] at hpm
    exact ⟨hu_min_pos.trans_le hpm.1, hw_min_pos.trans_le hpm.2.2.2.1⟩
  · have hd := hYD ξ hξ
    dsimp [G] at hd
    rwa [hproj_eq ξ hξ] at hd

/-- Qualitative invariants and exponential a priori bounds for any forward solution on `[0, T]`
whose initial data satisfy `u₀ > 0, v₀ > 0, 0 < w₀ < 1, c(1 - w₀) - v₀ - c u₀ < 0`. -/
private theorem forwardSol_invariants {D c T : ℝ} (hD : 0 < D) (hc : 0 < c)
    {z₀ : ℝ × ℝ × ℝ} (_hu₀ : 0 < z₀.1) (hv₀ : 0 < z₀.2.1) (_hw₀_pos : 0 < z₀.2.2)
    (hw₀_lt : z₀.2.2 < 1) (hΛ₀ : c * (1 - z₀.2.2) - z₀.2.1 - c * z₀.1 < 0)
    {y : ℝ → ℝ × ℝ × ℝ} (hsol : IsForwardSol D c z₀ T y) :
    (∀ ξ ∈ Icc 0 T, z₀.1 ≤ (y ξ).1 ∧ 0 < (y ξ).2.1 ∧
      c * (1 - (y ξ).2.2) - (y ξ).2.1 - c * (y ξ).1 < 0 ∧
      (y ξ).2.2 ≤ z₀.2.2 ∧
      (y ξ).1 + (y ξ).2.1 ≤ (z₀.1 + z₀.2.1) * Real.exp ξ) ∧
    StrictMonoOn (fun ξ ↦ (y ξ).1) (Icc 0 T) ∧
    StrictAntiOn (fun ξ ↦ (y ξ).2.2) (Icc 0 T) := by
  obtain ⟨hT, hy0, hpos, hderiv⟩ := hsol
  have hu_d : ∀ ξ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (y s).1) (y ξ).2.1 (Icc 0 T) ξ :=
    fun ξ hξ ↦ hasDerivWithinAt_fst3 (hderiv ξ hξ)
  have hv_d : ∀ ξ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (y s).2.1)
      (-c * (y ξ).2.1 + (y ξ).1 * (y ξ).2.2) (Icc 0 T) ξ :=
    fun ξ hξ ↦ hasDerivWithinAt_snd1 (hderiv ξ hξ)
  have hw_d : ∀ ξ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (y s).2.2)
      ((c * (1 - (y ξ).2.2) - (y ξ).2.1 - c * (y ξ).1) / (D * (y ξ).1 * (y ξ).2.2))
      (Icc 0 T) ξ :=
    fun ξ hξ ↦ hasDerivWithinAt_snd2 (hderiv ξ hξ)
  -- Step 1: `v(ξ) * exp(c ξ)` is increasing, so `v(ξ) > 0` and `u` is strictly increasing.
  have hv_pos : ∀ ξ ∈ Icc 0 T, 0 < (y ξ).2.1 := by
    let h : ℝ → ℝ := fun s ↦ (y s).2.1 * Real.exp (c * s)
    have hh_d : ∀ s ∈ Icc 0 T,
        HasDerivWithinAt h ((y s).1 * (y s).2.2 * Real.exp (c * s)) (Icc 0 T) s := fun s hs ↦ by
      have he : HasDerivWithinAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * s)) (Icc 0 T) s := by
        simpa [Function.comp_def, mul_comm] using
          ((Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)).hasDerivWithinAt
      refine ((hv_d s hs).mul he).congr_deriv ?_; ring
    have hh_mono : MonotoneOn h (Icc 0 T) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc 0 T) (fun s hs ↦ (hh_d s hs).continuousWithinAt)
      (fun s hs ↦ (hh_d s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonneg (mul_nonneg (hpos s (interior_subset hs)).1.le
        (hpos s (interior_subset hs)).2.le) (Real.exp_pos _).le)
    intro ξ hξ
    have h0le : h 0 ≤ h ξ := hh_mono ⟨le_rfl, hT⟩ hξ hξ.1
    have h0pos : 0 < h 0 := by dsimp [h]; rw [hy0, mul_zero, Real.exp_zero, mul_one]; exact hv₀
    exact (mul_pos_iff_of_pos_right (Real.exp_pos (c * ξ))).mp (h0pos.trans_le h0le)
  have hu_strict : StrictMonoOn (fun s ↦ (y s).1) (Icc 0 T) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
      (fun s hs ↦ (hu_d s hs).continuousWithinAt)
      (fun s hs ↦ (hu_d s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hv_pos s (interior_subset hs))
  have hu_ge : ∀ ξ ∈ Icc 0 T, z₀.1 ≤ (y ξ).1 := fun ξ hξ ↦ by
    rw [← hy0]; exact hu_strict.monotoneOn ⟨le_rfl, hT⟩ hξ hξ.1
  -- Step 2: `Λ(ξ) = c (1 - w(ξ)) - v(ξ) - c u(ξ) < 0` for all `ξ ∈ [0, T]`.
  let Λ : ℝ → ℝ := fun s ↦ c * (1 - (y s).2.2) - (y s).2.1 - c * (y s).1
  have hΛ_d : ∀ s ∈ Icc 0 T, HasDerivWithinAt Λ
      (-c * ((Λ s) / (D * (y s).1 * (y s).2.2)) - (y s).1 * (y s).2.2) (Icc 0 T) s := fun s hs ↦ by
    have h1 : HasDerivWithinAt (fun t ↦ c * (1 - (y t).2.2))
        (-c * ((Λ s) / (D * (y s).1 * (y s).2.2))) (Icc 0 T) s := by
      have hsub := (hasDerivWithinAt_const s (Icc 0 T) (1 : ℝ)).sub (hw_d s hs)
      refine (hsub.const_mul c).congr_deriv ?_
      dsimp [Λ]; ring
    have h2 : HasDerivWithinAt (fun t ↦ c * (y t).1) (c * (y s).2.1) (Icc 0 T) s :=
      (hu_d s hs).const_mul c
    refine ((h1.sub (hv_d s hs)).sub h2).congr_deriv ?_; ring
  have hΛ_cont : ContinuousOn Λ (Icc 0 T) := fun s hs ↦ (hΛ_d s hs).continuousWithinAt
  have hΛ_neg : ∀ ξ ∈ Icc 0 T, Λ ξ < 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_ge⟩ := hnot
    set S : Set ℝ := {s ∈ Icc 0 T | 0 ≤ Λ s}
    have hS_ne : S.Nonempty := ⟨ξ₂, hξ₂_mem, hξ₂_ge⟩
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    set ξ₁ : ℝ := sInf S
    have hS_cl : IsClosed S :=
      hΛ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hξ₁_mem_S : ξ₁ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hξ₁_Icc : ξ₁ ∈ Icc 0 T := hξ₁_mem_S.1
    have hΛ0_neg : Λ 0 < 0 := by dsimp [Λ]; rw [hy0]; exact hΛ₀
    have hξ₁_pos : 0 < ξ₁ := lt_of_le_of_ne hξ₁_Icc.1 (by
      intro h; rw [← h] at hξ₁_mem_S; linarith [hξ₁_mem_S.2])
    have hΛ_lt_left : ∀ s ∈ Ico 0 ξ₁, Λ s < 0 := fun s hs ↦ by
      by_contra hge; push Not at hge
      have hmem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hξ₁_Icc.2⟩, hge⟩
      linarith [csInf_le hS_bdd hmem, hs.2]
    have hΛ_ξ₁_eq : Λ ξ₁ = 0 := by
      refine le_antisymm ?_ hξ₁_mem_S.2
      have hlim : Tendsto Λ (𝓝[Ioo 0 ξ₁] ξ₁) (𝓝 (Λ ξ₁)) :=
        (hΛ_cont ξ₁ hξ₁_Icc).mono_left (nhdsWithin_mono ξ₁ fun s hs ↦
          ⟨hs.1.le, hs.2.le.trans hξ₁_Icc.2⟩)
      have hne : (𝓝[Ioo 0 ξ₁] ξ₁).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT hξ₁_pos]; infer_instance
      exact le_of_tendsto hlim (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hΛ_lt_left s ⟨hs.1.le, hs.2⟩).le)
    have hΛ'_ξ₁ : HasDerivWithinAt Λ (-(y ξ₁).1 * (y ξ₁).2.2) (Icc 0 T) ξ₁ := by
      have hd := hΛ_d ξ₁ hξ₁_Icc
      rw [hΛ_ξ₁_eq, zero_div, mul_zero, zero_sub] at hd
      simpa [neg_mul] using hd
    have hslope : Tendsto (fun s ↦ (s - ξ₁)⁻¹ * (Λ s - Λ ξ₁)) (𝓝[Ioo 0 ξ₁] ξ₁)
        (𝓝 (-(y ξ₁).1 * (y ξ₁).2.2)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hΛ'_ξ₁
      have hsub : Ioo 0 ξ₁ ⊆ Icc 0 T \ {ξ₁} := fun s hs ↦
        ⟨⟨hs.1.le, hs.2.le.trans hξ₁_Icc.2⟩, hs.2.ne⟩
      exact (h1.mono_left (nhdsWithin_mono ξ₁ hsub)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with s _
        rw [slope_def_field]; ring)
    have hneg_val : -(y ξ₁).1 * (y ξ₁).2.2 < 0 := by
      have := mul_pos (hpos ξ₁ hξ₁_Icc).1 (hpos ξ₁ hξ₁_Icc).2; linarith
    have hne : (𝓝[Ioo 0 ξ₁] ξ₁).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hξ₁_pos]; infer_instance
    have hev := (hslope.eventually (Iio_mem_nhds hneg_val)).and self_mem_nhdsWithin
    obtain ⟨s, hs_sl, hs_Ioo⟩ := hev.exists
    have hnum_neg : Λ s - Λ ξ₁ < 0 := by
      rw [hΛ_ξ₁_eq, sub_zero]; exact hΛ_lt_left s ⟨hs_Ioo.1.le, hs_Ioo.2⟩
    have hden_neg : s - ξ₁ < 0 := sub_neg.mpr hs_Ioo.2
    have hpos_sl : 0 < (s - ξ₁)⁻¹ * (Λ s - Λ ξ₁) :=
      mul_pos_of_neg_of_neg (inv_lt_zero.mpr hden_neg) hnum_neg
    linarith
  have hw_strict : StrictAntiOn (fun s ↦ (y s).2.2) (Icc 0 T) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 T)
      (fun s hs ↦ (hw_d s hs).continuousWithinAt)
      (fun s hs ↦ (hw_d s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ div_neg_of_neg_of_pos (hΛ_neg s (interior_subset hs))
        (mul_pos (mul_pos hD (hpos s (interior_subset hs)).1) (hpos s (interior_subset hs)).2))
  have hw_le : ∀ ξ ∈ Icc 0 T, (y ξ).2.2 ≤ z₀.2.2 := fun ξ hξ ↦ by
    rw [← hy0]; exact hw_strict.antitoneOn ⟨le_rfl, hT⟩ hξ hξ.1
  -- Step 3: Exponential bound `(u + v)(ξ) ≤ (u₀ + v₀) * exp ξ`.
  have huv_bd : ∀ ξ ∈ Icc 0 T, (y ξ).1 + (y ξ).2.1 ≤ (z₀.1 + z₀.2.1) * Real.exp ξ := by
    let E : ℝ → ℝ := fun s ↦ ((y s).1 + (y s).2.1) * Real.exp (-s)
    have hE_d : ∀ s ∈ Icc 0 T, HasDerivWithinAt E
        (((y s).1 * ((y s).2.2 - 1) - c * (y s).2.1) * Real.exp (-s)) (Icc 0 T) s := fun s hs ↦ by
      have he : HasDerivWithinAt (fun t ↦ Real.exp (-t)) (-Real.exp (-s)) (Icc 0 T) s := by
        simpa [Function.comp_def] using
          ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).hasDerivWithinAt
      refine (((hu_d s hs).add (hv_d s hs)).mul he).congr_deriv ?_
      simp only [Pi.add_apply]; ring
    have hE_anti : AntitoneOn E (Icc 0 T) := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Icc 0 T) (fun s hs ↦ (hE_d s hs).continuousWithinAt)
      (fun s hs ↦ (hE_d s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ by
        have hsm := interior_subset hs
        have hw1 : (y s).2.2 - 1 ≤ 0 := by linarith [hw_le s hsm]
        have h1 : (y s).1 * ((y s).2.2 - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hpos s hsm).1.le hw1
        have h2 : 0 ≤ c * (y s).2.1 := mul_nonneg hc.le (hv_pos s hsm).le
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
    intro ξ hξ
    have hle : E ξ ≤ E 0 := hE_anti ⟨le_rfl, hT⟩ hξ hξ.1
    dsimp [E] at hle
    rw [hy0, neg_zero, Real.exp_zero, mul_one] at hle
    calc (y ξ).1 + (y ξ).2.1 = ((y ξ).1 + (y ξ).2.1) * Real.exp (-ξ) * Real.exp ξ := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (z₀.1 + z₀.2.1) * Real.exp ξ := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  exact ⟨fun ξ hξ ↦ ⟨hu_ge ξ hξ, hv_pos ξ hξ, hΛ_neg ξ hξ, hw_le ξ hξ, huv_bd ξ hξ⟩,
    hu_strict, hw_strict⟩

/-- Uniqueness of forward solutions on `[0, T]` with the same initial condition `z₀`. -/
private theorem forwardSol_unique {D c T : ℝ} (hD : 0 < D) (hc : 0 < c)
    {z₀ : ℝ × ℝ × ℝ} (hu₀ : 0 < z₀.1) (hv₀ : 0 < z₀.2.1) (hw₀_pos : 0 < z₀.2.2)
    (hw₀_lt : z₀.2.2 < 1) (hΛ₀ : c * (1 - z₀.2.2) - z₀.2.1 - c * z₀.1 < 0)
    {y₁ y₂ : ℝ → ℝ × ℝ × ℝ} (h1 : IsForwardSol D c z₀ T y₁) (h2 : IsForwardSol D c z₀ T y₂) :
    EqOn y₁ y₂ (Icc 0 T) := by
  have hi1 := forwardSol_invariants hD hc hu₀ hv₀ hw₀_pos hw₀_lt hΛ₀ h1
  have hi2 := forwardSol_invariants hD hc hu₀ hv₀ hw₀_pos hw₀_lt hΛ₀ h2
  set u_min : ℝ := z₀.1
  set w_min : ℝ := min (y₁ T).2.2 (y₂ T).2.2
  have hw_min_pos : 0 < w_min :=
    lt_min (h1.2.2.1 T ⟨h1.1, le_rfl⟩).2 (h2.2.2.1 T ⟨h2.1, le_rfl⟩).2
  set M : ℝ := max 1 ((z₀.1 + z₀.2.1) * Real.exp T)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨_, K, _, hK⟩ := forwardRHS_bound_lip hD hc hu₀ hw_min_pos hM_pos
  have hin_box : ∀ y, IsForwardSol D c z₀ T y →
      (∀ ξ ∈ Icc 0 T, z₀.1 ≤ (y ξ).1 ∧ 0 < (y ξ).2.1 ∧
        c * (1 - (y ξ).2.2) - (y ξ).2.1 - c * (y ξ).1 < 0 ∧
        (y ξ).2.2 ≤ z₀.2.2 ∧
        (y ξ).1 + (y ξ).2.1 ≤ (z₀.1 + z₀.2.1) * Real.exp ξ) →
      StrictAntiOn (fun ξ ↦ (y ξ).2.2) (Icc 0 T) →
      w_min ≤ (y T).2.2 →
      ∀ ξ ∈ Icc 0 T, u_min ≤ (y ξ).1 ∧ |(y ξ).1| ≤ M ∧ |(y ξ).2.1| ≤ M ∧
        w_min ≤ (y ξ).2.2 ∧ |(y ξ).2.2| ≤ M := fun y hy hinv hanti hwT ξ hξ ↦ by
    have hξi := hinv ξ hξ
    have hbdM : (z₀.1 + z₀.2.1) * Real.exp ξ ≤ M :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hξ.2) (by linarith)).trans (le_max_right _ _)
    refine ⟨hξi.1, ?_, ?_, hwT.trans (hanti.antitoneOn hξ ⟨h1.1, le_rfl⟩ hξ.2), ?_⟩
    · rw [abs_of_pos (hu₀.trans_le hξi.1)]; linarith
    · rw [abs_of_pos hξi.2.1]; linarith
    · rw [abs_of_pos (hy.2.2.1 ξ hξ).2]; exact (hξi.2.2.2.1.trans hw₀_lt.le).trans (le_max_left _ _)
  have hIcc_mem : ∀ t ∈ Ico 0 T, Icc 0 T ∈ 𝓝[Ici t] t := fun t ht ↦ by
    have h1 : Ico t T ∈ 𝓝[Ici t] t :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht.2))
    exact Filter.mem_of_superset h1 fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
  intro ξ hξ
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ z ↦ forwardRHS D c z) (s := fun _ ↦
      {z | u_min ≤ z.1 ∧ |z.1| ≤ M ∧ |z.2.1| ≤ M ∧ w_min ≤ z.2.2 ∧ |z.2.2| ≤ M})
    (K := K) (a := 0) (b := T)
    (fun _ _ ↦ hK)
    (fun t ht ↦ (h1.2.2.2 t ht).continuousWithinAt)
    (fun t ht ↦ (h1.2.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIcc_mem t ht))
    (fun t ht ↦ hin_box y₁ h1 hi1.1 hi1.2.2 (min_le_left _ _) t (Ico_subset_Icc_self ht))
    (fun t ht ↦ (h2.2.2.2 t ht).continuousWithinAt)
    (fun t ht ↦ (h2.2.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIcc_mem t ht))
    (fun t ht ↦ hin_box y₂ h2 hi2.1 hi2.2.2 (min_le_right _ _) t (Ico_subset_Icc_self ht))
    (by rw [h1.2.1, h2.2.1]) hξ

/-- Gluing a forward solution on `[0, T]` with a local forward solution on `[T, T + δ]`. -/
private theorem forwardSol_glue {D c T δ : ℝ} {z₀ : ℝ × ℝ × ℝ} {y Y : ℝ → ℝ × ℝ × ℝ}
    (hsol : IsForwardSol D c z₀ T y) (hδ : 0 < δ) (hYT : Y T = y T)
    (hYpos : ∀ ξ ∈ Icc T (T + δ), 0 < (Y ξ).1 ∧ 0 < (Y ξ).2.2)
    (hYD : ∀ ξ ∈ Icc T (T + δ), HasDerivWithinAt Y (forwardRHS D c (Y ξ)) (Icc T (T + δ)) ξ) :
    ∃ y' : ℝ → ℝ × ℝ × ℝ, IsForwardSol D c z₀ (T + δ) y' ∧ EqOn y' y (Icc 0 T) := by
  classical
  let y' : ℝ → ℝ × ℝ × ℝ := fun ξ ↦ if ξ ≤ T then y ξ else Y ξ
  have hy'_left : ∀ ξ ≤ T, y' ξ = y ξ := fun ξ hξ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hξ h
  have hy'_right : ∀ ξ ≥ T, y' ξ = Y ξ := fun ξ hξ ↦ by
    dsimp [y']; split_ifs with h
    · have heq : ξ = T := le_antisymm h hξ; subst heq; exact hYT.symm
    · rfl
  refine ⟨y', ⟨by linarith [hsol.1], by rw [hy'_left 0 hsol.1, hsol.2.1], fun ξ hξ ↦ ?_,
    fun ξ hξ ↦ ?_⟩, fun ξ hξ ↦ hy'_left ξ hξ.2⟩
  · by_cases h : ξ ≤ T
    · rw [hy'_left ξ h]; exact hsol.2.2.1 ξ ⟨hξ.1, h⟩
    · push Not at h; rw [hy'_right ξ h.le]; exact hYpos ξ ⟨h.le, hξ.2⟩
  · rcases lt_trichotomy ξ T with hlt | rfl | hgt
    · have h1 := hsol.2.2.2 ξ ⟨hξ.1, hlt.le⟩
      have hset : Icc 0 (T + δ) =ᶠ[𝓝 ξ] Icc 0 T := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        exact ⟨fun h ↦ ⟨h.1, (mem_Iio.mp hs).le⟩, fun h ↦ ⟨h.1, by linarith [h.2]⟩⟩
      rw [hasDerivWithinAt_congr_set hset, hy'_left ξ hlt.le]
      exact h1.congr (fun s hs ↦ hy'_left s hs.2) (hy'_left ξ hlt.le)
    · have h1 : HasDerivWithinAt y' (forwardRHS D c (y' ξ)) (Icc 0 ξ) ξ := by
        rw [hy'_left ξ le_rfl]
        exact (hsol.2.2.2 ξ ⟨hsol.1, le_rfl⟩).congr (fun s hs ↦ hy'_left s hs.2)
          (hy'_left ξ le_rfl)
      have h2 : HasDerivWithinAt y' (forwardRHS D c (y' ξ)) (Icc ξ (ξ + δ)) ξ := by
        rw [hy'_right ξ le_rfl]
        exact (hYD ξ ⟨le_rfl, by linarith⟩).congr (fun s hs ↦ hy'_right s hs.1)
          (hy'_right ξ le_rfl)
      have hunion : Icc 0 ξ ∪ Icc ξ (ξ + δ) = Icc 0 (ξ + δ) :=
        Icc_union_Icc_eq_Icc hsol.1 (by linarith)
      rw [← hunion]
      exact h1.union h2
    · have hset : Icc 0 (T + δ) =ᶠ[𝓝 ξ] Icc T (T + δ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        exact ⟨fun h ↦ ⟨(mem_Ioi.mp hs).le, h.2⟩,
          fun h ↦ ⟨hsol.1.trans h.1, h.2⟩⟩
      rw [hasDerivWithinAt_congr_set hset, hy'_right ξ hgt.le]
      exact (hYD ξ ⟨hgt.le, hξ.2⟩).congr (fun s hs ↦ hy'_right s hs.1) (hy'_right ξ hgt.le)

/-- Converse of Lemma 2 on an open negative half-line `ltThresholdSet τ` (`0 < τ`). -/
theorem semiWavefront_of_first_integral_open {D c : ℝ} {τ : ℝ≥0∞} {η β : ℝ → ℝ}
    (hη_nc : NonConstantOn η (ltThresholdSet τ)) (hβ_nc : NonConstantOn β (ltThresholdSet τ))
    (hη_mono : MonotoneOn η (ltThresholdSet τ)) (hβ_anti : AntitoneOn β (ltThresholdSet τ))
    (hη_ode : IsNutrientODE c (ltThresholdSet τ) η β)
    (hβ_C1 : ContDiffOn ℝ 1 β (ltThresholdSet τ)) (hbc : HasLeftBC η β)
    (heq : ∀ ξ ∈ ltThresholdSet τ,
      D * η ξ * β ξ * deriv β ξ + c * (β ξ - 1) + deriv η ξ + c * η ξ = 0) :
    IsSemiWavefrontNeg D c (ltThresholdSet τ) η β := by
  have hopen : IsOpen (ltThresholdSet τ) := isOpen_ltThresholdSet τ
  have hη_C2 : ContDiffOn ℝ 2 η (ltThresholdSet τ) := (isNutrientODE_iff.mp hη_ode).1
  rw [isSemiWavefrontNeg_iff]
  refine ⟨hη_nc, hβ_nc, hη_mono, hβ_anti, hη_ode, ?_, hbc⟩
  rw [isBacteriaWeak_iff]
  refine ⟨hβ_C1.continuousOn, ?_, ?_, ?_, ?_⟩
  · rw [locallyACOn_iff]
    intro a b hab hIcc
    exact ((hβ_C1.pow 2).mono (by rwa [uIcc_of_le hab])).absolutelyContinuousOnInterval
  · filter_upwards [ae_restrict_mem hopen.measurableSet] with ξ hξ
    exact (hβ_C1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hξ)
  · have hdβ_cont : ContinuousOn (deriv β) (ltThresholdSet τ) :=
      ((hβ_C1.derivWithin hopen.uniqueDiffOn
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn).congr fun ξ hξ ↦
          (derivWithin_of_mem_nhds (hopen.mem_nhds hξ)).symm
    exact (hβ_C1.continuousOn.mul hdβ_cont).locallyIntegrableOn hopen.measurableSet
  · intro ψ hψ_smooth hψ_supp hψ_sub
    obtain ⟨a, b, hab, hsupp_sub, hIcc_sub⟩ :
        ∃ a b : ℝ, a < b ∧ tsupport ψ ⊆ Ioo a b ∧ Icc a b ⊆ ltThresholdSet τ := by
      rcases eq_or_ne τ ⊤ with rfl | hne
      · obtain ⟨R, hR⟩ := hψ_supp.isBounded.subset_closedBall (0 : ℝ)
        set R' : ℝ := max R 0
        have hR'_nn : 0 ≤ R' := le_max_right _ _
        refine ⟨-(R' + 1), R' + 1, by linarith, fun ξ hξ ↦ ?_, by simp⟩
        have h1 : |ξ| ≤ R := by simpa [Real.dist_eq] using hR hξ
        have h2 : |ξ| ≤ R' := h1.trans (le_max_left _ _)
        rw [abs_le] at h2
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨t, rfl⟩ : ∃ t : ℝ≥0, τ = (t : ℝ≥0∞) :=
          ⟨τ.toNNReal, (ENNReal.coe_toNNReal hne).symm⟩
        rw [ltThresholdSet_coe, isOpen_Iio.interior_eq] at hψ_sub
        rw [ltThresholdSet_coe]
        rcases (tsupport ψ).eq_empty_or_nonempty with hemp | hne_s
        · refine ⟨(t : ℝ) - 2, (t : ℝ) - 1, by linarith, by rw [hemp]; exact empty_subset _,
            fun ξ hξ ↦ by simp only [mem_Iio]; linarith [hξ.2]⟩
        · obtain ⟨x_min, _, hx_min⟩ := hψ_supp.exists_isMinOn hne_s continuousOn_id
          obtain ⟨x_max, hx_max_mem, hx_max⟩ := hψ_supp.exists_isMaxOn hne_s continuousOn_id
          have hx_max_lt : x_max < (t : ℝ) := hψ_sub hx_max_mem
          refine ⟨x_min - 1, (x_max + (t : ℝ)) / 2, by
            have := hx_min hx_max_mem; dsimp at this; linarith,
            fun ξ hξ ↦ ⟨by have := hx_min hξ; dsimp at this; linarith,
              by have := hx_max hξ; dsimp at this; linarith⟩,
            fun ξ hξ ↦ by simp only [mem_Iio]; linarith [hξ.2]⟩
    have hψ_a : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp_sub h).1.ne rfl
    have hψ_b : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp_sub h).2.ne rfl
    have hdη_C1 : ContDiffOn ℝ 1 (deriv η) (ltThresholdSet τ) :=
      (hη_C2.derivWithin hopen.uniqueDiffOn
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).congr fun ξ hξ ↦
          (derivWithin_of_mem_nhds (hopen.mem_nhds hξ)).symm
    let F : ℝ → ℝ := fun ξ ↦ D * η ξ * β ξ * deriv β ξ + c * β ξ
    have hF_eq : ∀ ξ ∈ ltThresholdSet τ, F ξ = c - deriv η ξ - c * η ξ := fun ξ hξ ↦ by
      dsimp [F]; linarith [heq ξ hξ]
    have hF_deriv : ∀ ξ ∈ ltThresholdSet τ, HasDerivAt F (-(η ξ * β ξ)) ξ := fun ξ hξ ↦ by
      have h1 := (hdη_C1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hξ)
      have h2 := (hη_C2.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hξ)
      have hd : HasDerivAt (fun s ↦ c - deriv η s - c * η s)
          (-(deriv (deriv η) ξ + c * deriv η ξ)) ξ := by
        have hsub := ((hasDerivAt_const ξ c).sub h1.hasDerivAt).sub (h2.hasDerivAt.const_mul c)
        refine hsub.congr_deriv ?_
        ring
      have hode_ξ := (isNutrientODE_iff.mp hη_ode).2 ξ hξ
      have hnhds := hopen.mem_nhds hξ
      have hdw1 : derivWithin η (ltThresholdSet τ) ξ = deriv η ξ := derivWithin_of_mem_nhds hnhds
      have hdw2 : derivWithin (derivWithin η (ltThresholdSet τ)) (ltThresholdSet τ) ξ =
          deriv (deriv η) ξ := by
        rw [derivWithin_of_mem_nhds hnhds]
        exact Filter.EventuallyEq.deriv_eq (by
          filter_upwards [hnhds] with s hs
          exact derivWithin_of_mem_nhds (hopen.mem_nhds hs))
      rw [hdw2, hdw1] at hode_ξ
      have hcongr : F =ᶠ[𝓝 ξ] fun s ↦ c - deriv η s - c * η s := by
        filter_upwards [hnhds] with s hs; exact hF_eq s hs
      refine (hd.congr_of_eventuallyEq hcongr).congr_deriv ?_
      linarith
    have hprod_deriv : ∀ ξ ∈ Icc a b, HasDerivAt (fun s ↦ F s * ψ s)
        (F ξ * deriv ψ ξ - η ξ * β ξ * ψ ξ) ξ := fun ξ hξ ↦ by
      have hψd := (hψ_smooth.differentiable (by simp)).differentiableAt (x := ξ)
      refine ((hF_deriv ξ (hIcc_sub hξ)).mul hψd.hasDerivAt).congr_deriv ?_; ring
    have hcont_int : ContinuousOn (fun ξ ↦ F ξ * deriv ψ ξ - η ξ * β ξ * ψ ξ) (Icc a b) := by
      have hF_c : ContinuousOn F (Icc a b) :=
        (((continuousOn_const.sub hdη_C1.continuousOn).sub
          (hη_C2.continuousOn.const_mul c)).mono hIcc_sub).congr fun ξ hξ ↦ hF_eq ξ (hIcc_sub hξ)
      have hψ'_c : ContinuousOn (deriv ψ) (Icc a b) :=
        (hψ_smooth.continuous_deriv (by simp)).continuousOn
      exact (hF_c.mul hψ'_c).sub
        (((hη_C2.continuousOn.mono hIcc_sub).mul (hβ_C1.continuousOn.mono hIcc_sub)).mul
          hψ_smooth.continuous.continuousOn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ hξ ↦ hprod_deriv ξ (by rwa [uIcc_of_le hab.le] at hξ))
      (hcont_int.intervalIntegrable_of_Icc hab.le)
    rw [hψ_a, hψ_b, mul_zero, mul_zero, sub_self] at hftc
    have hset_eq : ∫ ξ in ltThresholdSet τ,
        ((D * η ξ * β ξ * deriv β ξ + c * β ξ) * deriv ψ ξ - η ξ * β ξ * ψ ξ) =
        ∫ ξ in Ioc a b, (F ξ * deriv ψ ξ - η ξ * β ξ * ψ ξ) := by
      refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        hopen.measurableSet.nullMeasurableSet (Ioc_subset_Icc_self.trans hIcc_sub)
        (Eventually.of_forall fun ξ hξ ↦ ?_)
      have hnot : ξ ∉ tsupport ψ := fun hm ↦ hξ.2 ⟨(hsupp_sub hm).1, (hsupp_sub hm).2.le⟩
      have hψ0 : ψ ξ = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hψ'0 : deriv ψ ξ = 0 := by
        have hev : ψ =ᶠ[𝓝 ξ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        simpa using hev.deriv_eq
      simp [hψ0, hψ'0]
    rw [hset_eq, ← intervalIntegral.integral_of_le hab.le]
    exact hftc

/-- Forward maximal extension of a semi-wavefront `(η₀, β₀)` on `(-∞, 0]` to its maximal
positivity interval `(-∞, τ)` (`0 < τ ≤ +∞`), matching `(η₀, β₀)` on `(-∞, 0]` and vanishing
for `ξ ≥ τ` when `τ < +∞`. -/
theorem exists_forward_extension_semiWavefront {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η₀ β₀ : ℝ → ℝ} (hsw₀ : IsSemiWavefrontNeg D c (Iic 0) η₀ β₀)
    (hβ₀_pos : ∀ ξ ≤ 0, 0 < β₀ ξ) :
    ∃ (τ : ℝ≥0∞) (η β : ℝ → ℝ),
      0 < τ ∧
      waveThreshold β = τ ∧
      (∀ ξ ≤ 0, η ξ = η₀ ξ ∧ β ξ = β₀ ξ) ∧
      IsSemiWavefrontNeg D c (ltThresholdSet τ) η β ∧
      (∀ ξ ∈ ltThresholdSet τ,
        0 < η ξ ∧ 0 < deriv η ξ ∧ 0 < β ξ ∧ β ξ < 1 ∧ deriv β ξ < 0) ∧
      (∀ t : ℝ≥0, τ = (t : ℝ≥0∞) →
        Tendsto β (𝓝[<] (t : ℝ)) (𝓝 0) ∧ ∀ ξ ≥ (t : ℝ), β ξ = 0) := by
  classical
  have hprops₀ := semiWavefront_Iic_props hD hc hsw₀ hβ₀_pos
  have hfi₀ := semiWavefront_first_integral_Iic hD hc hsw₀ hβ₀_pos
  have hβ'0_neg : derivWithin β₀ (Iic 0) 0 < 0 :=
    semiWavefront_derivWithin_beta_neg hD hc hsw₀ (hβ₀_pos 0 le_rfl)
  set z₀ : ℝ × ℝ × ℝ := (η₀ 0, derivWithin η₀ (Iic 0) 0, β₀ 0)
  have hu₀ : 0 < z₀.1 := hprops₀.2.2.2.1
  have hv₀ : 0 < z₀.2.1 := hprops₀.2.2.2.2.1
  have hw₀_pos : 0 < z₀.2.2 := hprops₀.2.2.2.2.2.1
  have hw₀_lt : z₀.2.2 < 1 := hprops₀.2.2.2.2.2.2
  have hΛ₀ : c * (1 - z₀.2.2) - z₀.2.1 - c * z₀.1 < 0 := by
    have hprod : D * z₀.1 * z₀.2.2 * derivWithin β₀ (Iic 0) 0 < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos hD hu₀) hw₀_pos) hβ'0_neg
    dsimp [z₀] at hprod ⊢
    linarith [hfi₀.2]
  -- Define the set of attainable endpoints `T : ℝ≥0` and its supremum `τ : ℝ≥0∞`.
  let SolSet : Set ℝ≥0 := {T : ℝ≥0 | ∃ y : ℝ → ℝ × ℝ × ℝ, IsForwardSol D c z₀ (T : ℝ) y}
  set τ : ℝ≥0∞ := sSup ((fun T : ℝ≥0 ↦ (T : ℝ≥0∞)) '' SolSet)
  obtain ⟨δ₀, hδ₀_pos, Y₀, hY₀0, hY₀pos, hY₀D⟩ := forward_local_extend hD hc hu₀ hw₀_pos (T := 0)
  have hδ₀_sol : IsForwardSol D c z₀ (Real.toNNReal δ₀ : ℝ) Y₀ := by
    refine ⟨NNReal.coe_nonneg _, hY₀0, ?_, ?_⟩
    · simpa [Real.coe_toNNReal δ₀ hδ₀_pos.le] using hY₀pos
    · simpa [Real.coe_toNNReal δ₀ hδ₀_pos.le] using hY₀D
  have hδ₀_mem : Real.toNNReal δ₀ ∈ SolSet := ⟨Y₀, hδ₀_sol⟩
  have hτ_pos : 0 < τ := by
    have hle : (Real.toNNReal δ₀ : ℝ≥0∞) ≤ τ := le_sSup ⟨Real.toNNReal δ₀, hδ₀_mem, rfl⟩
    exact lt_of_lt_of_le (ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr hδ₀_pos)) hle
  have h0τ : (0 : ℝ) ∈ ltThresholdSet τ := by
    rw [mem_ltThresholdSet_iff]; intro t ht
    rw [ht, ENNReal.coe_pos] at hτ_pos; exact_mod_cast hτ_pos
  -- Every `ξ ∈ [0, τ)` is covered by some `T ∈ SolSet` with `ξ < T`.
  have hcover : ∀ ξ : ℝ, 0 ≤ ξ → ξ ∈ ltThresholdSet τ →
      ∃ T : ℝ≥0, T ∈ SolSet ∧ ξ < (T : ℝ) := fun ξ hξ0 hξτ ↦ by
    have hξ_lt : (Real.toNNReal ξ : ℝ≥0∞) < τ := by
      rcases eq_or_ne τ ⊤ with htop | hne
      · rw [htop]; exact ENNReal.coe_lt_top
      · obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, τ = (t : ℝ≥0∞) :=
          ⟨τ.toNNReal, (ENNReal.coe_toNNReal hne).symm⟩
        rw [ht, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal ξ hξ0]
        exact mem_ltThresholdSet_iff.mp hξτ t ht
    obtain ⟨_, ⟨T, hT_mem, rfl⟩, hlt⟩ := lt_sSup_iff.mp hξ_lt
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal ξ hξ0] at hlt
    exact ⟨T, hT_mem, hlt⟩
  -- Define the patched forward solution `yFwd` on `[0, τ)` using uniqueness.
  let yFwd : ℝ → ℝ × ℝ × ℝ := fun ξ ↦
    if h : 0 ≤ ξ ∧ ξ ∈ ltThresholdSet τ then
      (hcover ξ h.1 h.2).choose_spec.1.choose ξ
    else z₀
  have hyFwd_eq : ∀ (T : ℝ≥0) (y : ℝ → ℝ × ℝ × ℝ), IsForwardSol D c z₀ (T : ℝ) y →
      ∀ ξ ∈ Icc 0 (T : ℝ), ξ ∈ ltThresholdSet τ → yFwd ξ = y ξ := by
    intro T y hy ξ hξ hξτ
    have hcond : 0 ≤ ξ ∧ ξ ∈ ltThresholdSet τ := ⟨hξ.1, hξτ⟩
    dsimp only [yFwd]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    set T' : ℝ≥0 := (hcover ξ hξ.1 hξτ).choose
    have hT'_spec := (hcover ξ hξ.1 hξτ).choose_spec
    set y' := hT'_spec.1.choose
    have hy' : IsForwardSol D c z₀ (T' : ℝ) y' := hT'_spec.1.choose_spec
    set Tm : ℝ := min (T : ℝ) (T' : ℝ)
    have hTm_nn : 0 ≤ Tm := le_min T.2 T'.2
    have hξ_m : ξ ∈ Icc 0 Tm := ⟨hξ.1, le_min hξ.2 hT'_spec.2.le⟩
    have hy_res : IsForwardSol D c z₀ Tm y :=
      ⟨hTm_nn, hy.2.1, fun s hs ↦ hy.2.2.1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩,
        fun s hs ↦ (hy.2.2.2 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).mono
          (Icc_subset_Icc_right (min_le_left _ _))⟩
    have hy'_res : IsForwardSol D c z₀ Tm y' :=
      ⟨hTm_nn, hy'.2.1, fun s hs ↦ hy'.2.2.1 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩,
        fun s hs ↦ (hy'.2.2.2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).mono
          (Icc_subset_Icc_right (min_le_right _ _))⟩
    exact forwardSol_unique hD hc hu₀ hv₀ hw₀_pos hw₀_lt hΛ₀ hy'_res hy_res hξ_m
  -- Every `T ∈ SolSet` actually satisfies `(T : ℝ≥0∞) < τ` (since we can extend past `T`).
  have hSol_lt_τ : ∀ T : ℝ≥0, T ∈ SolSet → (T : ℝ≥0∞) < τ := fun T hT ↦ by
    obtain ⟨y, hy⟩ := hT
    have hposT := hy.2.2.1 (T : ℝ) ⟨T.2, le_rfl⟩
    obtain ⟨δ, hδ_pos, Y, hYT, hYpos, hYD⟩ := forward_local_extend hD hc hposT.1 hposT.2 (T := T)
    obtain ⟨y', hy', _⟩ := forwardSol_glue hy hδ_pos hYT hYpos hYD
    have hT_nn : (0 : ℝ) ≤ (T : ℝ) := T.2
    set T' : ℝ≥0 := ⟨(T : ℝ) + δ, by linarith⟩
    have hT'_mem : T' ∈ SolSet := ⟨y', hy'⟩
    have hle : (T' : ℝ≥0∞) ≤ τ := le_sSup ⟨T', hT'_mem, rfl⟩
    refine lt_of_lt_of_le ?_ hle
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    change (T : ℝ) < (T : ℝ) + δ
    linarith
  have hSol_sub : ∀ T : ℝ≥0, T ∈ SolSet → Icc 0 (T : ℝ) ⊆ ltThresholdSet τ := fun T hT ξ hξ ↦ by
    rw [mem_ltThresholdSet_iff]
    intro t ht
    have hlt := hSol_lt_τ T hT
    rw [ht, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hlt
    exact hξ.2.trans_lt hlt
  -- Key ODE properties of `yFwd` on `[0, τ)`.
  have hyFwd_0 : yFwd 0 = z₀ := by
    rw [hyFwd_eq (Real.toNNReal δ₀) Y₀ hδ₀_sol 0 ⟨le_rfl, NNReal.coe_nonneg _⟩ h0τ, hY₀0]
  have hyFwd_deriv_Ioi : ∀ ξ : ℝ, 0 < ξ → ξ ∈ ltThresholdSet τ →
      HasDerivAt yFwd (forwardRHS D c (yFwd ξ)) ξ := fun ξ hξ0 hξτ ↦ by
    obtain ⟨T, hT, hξT⟩ := hcover ξ hξ0.le hξτ
    obtain ⟨y, hy⟩ := hT
    have hsub := hSol_sub T ⟨y, hy⟩
    have hd_Icc := hy.2.2.2 ξ ⟨hξ0.le, hξT.le⟩
    have hmem : Icc (0 : ℝ) (T : ℝ) ∈ 𝓝 ξ := Icc_mem_nhds hξ0 hξT
    have hd_at : HasDerivAt y (forwardRHS D c (y ξ)) ξ := hd_Icc.hasDerivAt hmem
    have hcongr : yFwd =ᶠ[𝓝 ξ] y := by
      filter_upwards [hmem] with s hs
      exact hyFwd_eq T y hy s hs (hsub hs)
    rw [hyFwd_eq T y hy ξ ⟨hξ0.le, hξT.le⟩ hξτ]
    exact hd_at.congr_of_eventuallyEq hcongr
  have hyFwd_deriv_0 : HasDerivWithinAt yFwd (forwardRHS D c z₀) (Ici 0) 0 := by
    obtain ⟨T, hT, h0T⟩ := hcover 0 le_rfl h0τ
    obtain ⟨y, hy⟩ := hT
    have hsub := hSol_sub T ⟨y, hy⟩
    have hd := hy.2.2.2 0 ⟨le_rfl, T.2⟩
    have hset : Ici (0 : ℝ) =ᶠ[𝓝 0] Icc 0 (T : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h0T] with s hs
      exact ⟨fun h ↦ ⟨h, (mem_Iio.mp hs).le⟩, fun h ↦ h.1⟩
    rw [hasDerivWithinAt_congr_set hset, ← hy.2.1]
    exact hd.congr (fun s hs ↦ hyFwd_eq T y hy s hs (hsub hs))
      (hyFwd_eq T y hy 0 ⟨le_rfl, T.2⟩ h0τ)
  have hyFwd_invar : ∀ ξ : ℝ, 0 ≤ ξ → ξ ∈ ltThresholdSet τ →
      z₀.1 ≤ (yFwd ξ).1 ∧ 0 < (yFwd ξ).2.1 ∧
      0 < (yFwd ξ).2.2 ∧ (yFwd ξ).2.2 < 1 ∧
      c * (1 - (yFwd ξ).2.2) - (yFwd ξ).2.1 - c * (yFwd ξ).1 < 0 ∧
      (yFwd ξ).1 + (yFwd ξ).2.1 ≤ (z₀.1 + z₀.2.1) * Real.exp ξ := fun ξ hξ0 hξτ ↦ by
    obtain ⟨T, hT, hξT⟩ := hcover ξ hξ0 hξτ
    obtain ⟨y, hy⟩ := hT
    have hinv := (forwardSol_invariants hD hc hu₀ hv₀ hw₀_pos hw₀_lt hΛ₀ hy).1 ξ ⟨hξ0, hξT.le⟩
    have hpos := hy.2.2.1 ξ ⟨hξ0, hξT.le⟩
    rw [hyFwd_eq T y hy ξ ⟨hξ0, hξT.le⟩ hξτ]
    exact ⟨hinv.1, hinv.2.1, hpos.2, hinv.2.2.2.1.trans_lt hw₀_lt, hinv.2.2.1, hinv.2.2.2.2⟩
  -- Define glued profiles `(η, β)` on `ℝ`: `(η₀, β₀)` on `(-∞, 0]`, `yFwd` on `(0, τ)`,
  -- and `β = 0` on `[τ, +∞)`.
  let η : ℝ → ℝ := fun ξ ↦ if ξ ≤ 0 then η₀ ξ else (yFwd ξ).1
  let β : ℝ → ℝ := fun ξ ↦
    if ξ ≤ 0 then β₀ ξ else if ξ ∈ ltThresholdSet τ then (yFwd ξ).2.2 else 0
  let vFn : ℝ → ℝ := fun ξ ↦ if ξ ≤ 0 then derivWithin η₀ (Iic 0) ξ else (yFwd ξ).2.1
  have hη_le0 : ∀ ξ ≤ 0, η ξ = η₀ ξ := fun ξ hξ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hξ h
  have hβ_le0 : ∀ ξ ≤ 0, β ξ = β₀ ξ := fun ξ hξ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hξ h
  have hη_ge0 : ∀ ξ ≥ 0, η ξ = (yFwd ξ).1 := fun ξ hξ ↦ by
    dsimp [η]; split_ifs with h
    · have : ξ = 0 := le_antisymm h hξ; subst this; rw [hyFwd_0]
    · rfl
  have hβ_ge0 : ∀ ξ ≥ 0, ξ ∈ ltThresholdSet τ → β ξ = (yFwd ξ).2.2 := fun ξ hξ hξτ ↦ by
    dsimp [β]; split_ifs with h
    · have : ξ = 0 := le_antisymm h hξ; subst this; rw [hyFwd_0]
    · rfl
  have hv_le0 : ∀ ξ ≤ 0, vFn ξ = derivWithin η₀ (Iic 0) ξ :=
    fun ξ hξ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hξ h
  have hv_ge0 : ∀ ξ ≥ 0, vFn ξ = (yFwd ξ).2.1 := fun ξ hξ ↦ by
    dsimp [vFn]; split_ifs with h
    · have : ξ = 0 := le_antisymm h hξ; subst this; rw [hyFwd_0]
    · rfl
  -- Regularity of `η`, `vFn`, `β` on `ltThresholdSet τ`:
  have hη₀_C2 : ContDiffOn ℝ 2 η₀ (Iic 0) :=
    (isNutrientODE_iff.mp (isSemiWavefrontNeg_iff.mp hsw₀).2.2.2.2.1).1
  have hβ₀_C2 : ContDiffOn ℝ 2 β₀ (Iic 0) := semiWavefront_contDiffOn_two_Iic hD hc hsw₀ hβ₀_pos
  have hη₀'_C1 : ContDiffOn ℝ 1 (derivWithin η₀ (Iic 0)) (Iic 0) :=
    hη₀_C2.derivWithin (uniqueDiffOn_Iic 0) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hη_deriv : ∀ ξ ∈ ltThresholdSet τ, HasDerivAt η (vFn ξ) ξ := fun ξ hξτ ↦ by
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · have hmem : Iic (0 : ℝ) ∈ 𝓝 ξ :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds hlt) Iio_subset_Iic_self
      have hd := ((hη₀_C2.differentiableOn (by norm_num)).differentiableAt hmem).hasDerivAt
      have hcongr : η =ᶠ[𝓝 ξ] η₀ := by
        filter_upwards [hmem] with s hs; exact hη_le0 s hs
      rw [hv_le0 ξ hlt.le, derivWithin_of_mem_nhds hmem]
      exact hd.congr_of_eventuallyEq hcongr
    · have hleft : HasDerivWithinAt η (vFn 0) (Iic 0) 0 := by
        rw [hv_le0 0 le_rfl]
        have hd := (hη₀_C2.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt
        exact hd.congr (fun s hs ↦ hη_le0 s hs) (hη_le0 0 le_rfl)
      have hright : HasDerivWithinAt η (vFn 0) (Ici 0) 0 := by
        rw [hv_ge0 0 le_rfl, hyFwd_0]
        exact (hasDerivWithinAt_fst3 hyFwd_deriv_0).congr (fun s hs ↦ hη_ge0 s hs)
          (hη_ge0 0 le_rfl)
      exact hasDerivWithinAt_univ.mp
        (by rw [← Iic_union_Ici (a := (0 : ℝ))]; exact hleft.union hright)
    · have hopen := isOpen_ltThresholdSet τ
      have hmem : (Ioi (0 : ℝ) ∩ ltThresholdSet τ) ∈ 𝓝 ξ :=
        (isOpen_Ioi.inter hopen).mem_nhds ⟨hgt, hξτ⟩
      have hcongr : η =ᶠ[𝓝 ξ] fun s ↦ (yFwd s).1 := by
        filter_upwards [hmem] with s hs; exact hη_ge0 s hs.1.le
      rw [hv_ge0 ξ hgt.le]
      exact (hasDerivAt_fst3 (hyFwd_deriv_Ioi ξ hgt hξτ)).congr_of_eventuallyEq hcongr
  have hv_deriv : ∀ ξ ∈ ltThresholdSet τ, HasDerivAt vFn (-c * vFn ξ + η ξ * β ξ) ξ :=
      fun ξ hξτ ↦ by
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · have hmem : Iic (0 : ℝ) ∈ 𝓝 ξ :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds hlt) Iio_subset_Iic_self
      have hd := ((hη₀'_C1.differentiableOn one_ne_zero).differentiableAt hmem).hasDerivAt
      have hcongr : vFn =ᶠ[𝓝 ξ] derivWithin η₀ (Iic 0) := by
        filter_upwards [hmem] with s hs; exact hv_le0 s hs
      have hode := (isNutrientODE_iff.mp (isSemiWavefrontNeg_iff.mp hsw₀).2.2.2.2.1).2 ξ hlt.le
      rw [derivWithin_of_mem_nhds hmem] at hode
      refine (hd.congr_of_eventuallyEq hcongr).congr_deriv ?_
      rw [hv_le0 ξ hlt.le, hη_le0 ξ hlt.le, hβ_le0 ξ hlt.le]
      linarith
    · have hleft : HasDerivWithinAt vFn (-c * vFn 0 + η 0 * β 0) (Iic 0) 0 := by
        have hd := (hη₀'_C1.differentiableOn one_ne_zero 0 le_rfl).hasDerivWithinAt
        have hode := (isNutrientODE_iff.mp (isSemiWavefrontNeg_iff.mp hsw₀).2.2.2.2.1).2 0 le_rfl
        have hval : derivWithin (derivWithin η₀ (Iic 0)) (Iic 0) 0 =
            -c * vFn 0 + η 0 * β 0 := by
          rw [hv_le0 0 le_rfl, hη_le0 0 le_rfl, hβ_le0 0 le_rfl]; linarith
        rw [hval] at hd
        exact hd.congr (fun s hs ↦ hv_le0 s hs) (hv_le0 0 le_rfl)
      have hright : HasDerivWithinAt vFn (-c * vFn 0 + η 0 * β 0) (Ici 0) 0 := by
        have hd := hasDerivWithinAt_snd1 hyFwd_deriv_0
        have heq : (forwardRHS D c z₀).2.1 = -c * vFn 0 + η 0 * β 0 := by
          dsimp [forwardRHS]; rw [hv_le0 0 le_rfl, hη_le0 0 le_rfl, hβ_le0 0 le_rfl]
        rw [heq] at hd
        exact hd.congr (fun s hs ↦ hv_ge0 s hs) (hv_ge0 0 le_rfl)
      exact hasDerivWithinAt_univ.mp
        (by rw [← Iic_union_Ici (a := (0 : ℝ))]; exact hleft.union hright)
    · have hopen := isOpen_ltThresholdSet τ
      have hmem : (Ioi (0 : ℝ) ∩ ltThresholdSet τ) ∈ 𝓝 ξ :=
        (isOpen_Ioi.inter hopen).mem_nhds ⟨hgt, hξτ⟩
      have hcongr : vFn =ᶠ[𝓝 ξ] fun s ↦ (yFwd s).2.1 := by
        filter_upwards [hmem] with s hs; exact hv_ge0 s hs.1.le
      rw [hv_ge0 ξ hgt.le, hη_ge0 ξ hgt.le, hβ_ge0 ξ hgt.le hξτ]
      exact (hasDerivAt_snd1 (hyFwd_deriv_Ioi ξ hgt hξτ)).congr_of_eventuallyEq hcongr
  have hβ_deriv : ∀ ξ ∈ ltThresholdSet τ, HasDerivAt β
      ((c * (1 - β ξ) - vFn ξ - c * η ξ) / (D * η ξ * β ξ)) ξ := fun ξ hξτ ↦ by
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · have hmem : Iic (0 : ℝ) ∈ 𝓝 ξ :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds hlt) Iio_subset_Iic_self
      have hd := ((hβ₀_C2.differentiableOn (by norm_num)).differentiableAt hmem).hasDerivAt
      have hcongr : β =ᶠ[𝓝 ξ] β₀ := by
        filter_upwards [hmem] with s hs; exact hβ_le0 s hs
      have hfi := hfi₀.1 ξ hlt
      have hden : D * η₀ ξ * β₀ ξ ≠ 0 :=
        (mul_pos (mul_pos hD (hprops₀.2.2.1 ξ hlt).1) (hβ₀_pos ξ hlt.le)).ne'
      refine (hd.congr_of_eventuallyEq hcongr).congr_deriv ?_
      rw [hη_le0 ξ hlt.le, hβ_le0 ξ hlt.le, hv_le0 ξ hlt.le, derivWithin_of_mem_nhds hmem,
        eq_div_iff hden]
      linarith
    · have hleft : HasDerivWithinAt β
          ((c * (1 - β 0) - vFn 0 - c * η 0) / (D * η 0 * β 0)) (Iic 0) 0 := by
        have hd := (hβ₀_C2.differentiableOn (by norm_num) 0 le_rfl).hasDerivWithinAt
        have hden : D * η₀ 0 * β₀ 0 ≠ 0 := (mul_pos (mul_pos hD hu₀) hw₀_pos).ne'
        have hval : derivWithin β₀ (Iic 0) 0 =
            (c * (1 - β 0) - vFn 0 - c * η 0) / (D * η 0 * β 0) := by
          rw [hη_le0 0 le_rfl, hβ_le0 0 le_rfl, hv_le0 0 le_rfl, eq_div_iff hden]
          linarith [hfi₀.2]
        rw [hval] at hd
        exact hd.congr (fun s hs ↦ hβ_le0 s hs) (hβ_le0 0 le_rfl)
      have hright : HasDerivWithinAt β
          ((c * (1 - β 0) - vFn 0 - c * η 0) / (D * η 0 * β 0)) (Ici 0) 0 := by
        have hopen := isOpen_ltThresholdSet τ
        have hd := hasDerivWithinAt_snd2 hyFwd_deriv_0
        have heq : (forwardRHS D c z₀).2.2 =
            (c * (1 - β 0) - vFn 0 - c * η 0) / (D * η 0 * β 0) := by
          dsimp [forwardRHS]; rw [hη_le0 0 le_rfl, hβ_le0 0 le_rfl, hv_le0 0 le_rfl]
        rw [heq] at hd
        have hcongr : β =ᶠ[𝓝[Ici 0] 0] fun s ↦ (yFwd s).2.2 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds h0τ)]
            with s hs1 hs2
          exact hβ_ge0 s hs1 hs2
        exact hd.congr_of_eventuallyEq hcongr (hβ_ge0 0 le_rfl h0τ)
      exact hasDerivWithinAt_univ.mp
        (by rw [← Iic_union_Ici (a := (0 : ℝ))]; exact hleft.union hright)
    · have hopen := isOpen_ltThresholdSet τ
      have hmem : (Ioi (0 : ℝ) ∩ ltThresholdSet τ) ∈ 𝓝 ξ :=
        (isOpen_Ioi.inter hopen).mem_nhds ⟨hgt, hξτ⟩
      have hcongr : β =ᶠ[𝓝 ξ] fun s ↦ (yFwd s).2.2 := by
        filter_upwards [hmem] with s hs; exact hβ_ge0 s hs.1.le hs.2
      rw [hη_ge0 ξ hgt.le, hβ_ge0 ξ hgt.le hξτ, hv_ge0 ξ hgt.le]
      exact (hasDerivAt_snd2 (hyFwd_deriv_Ioi ξ hgt hξτ)).congr_of_eventuallyEq hcongr
  -- Pointwise positivity & sign properties on `ltThresholdSet τ`:
  have hptwise : ∀ ξ ∈ ltThresholdSet τ,
      0 < η ξ ∧ 0 < deriv η ξ ∧ 0 < β ξ ∧ β ξ < 1 ∧ deriv β ξ < 0 := fun ξ hξτ ↦ by
    rw [(hη_deriv ξ hξτ).deriv, (hβ_deriv ξ hξτ).deriv]
    rcases lt_or_ge ξ 0 with hlt | hge
    · rw [hη_le0 ξ hlt.le, hβ_le0 ξ hlt.le, hv_le0 ξ hlt.le]
      have hmem : Iic (0 : ℝ) ∈ 𝓝 ξ :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds hlt) Iio_subset_Iic_self
      rw [derivWithin_of_mem_nhds hmem]
      have hp := hprops₀.2.2.1 ξ hlt
      have hfi := hfi₀.1 ξ hlt
      have hden : 0 < D * η₀ ξ * β₀ ξ := mul_pos (mul_pos hD hp.1) hp.2.2.1
      have hnum_neg : c * (1 - β₀ ξ) - deriv η₀ ξ - c * η₀ ξ < 0 := by
        have hprod : D * η₀ ξ * β₀ ξ * deriv β₀ ξ < 0 :=
          mul_neg_of_pos_of_neg hden hp.2.2.2.2.2
        linarith
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, div_neg_of_neg_of_pos hnum_neg hden⟩
    · rw [hη_ge0 ξ hge, hβ_ge0 ξ hge hξτ, hv_ge0 ξ hge]
      have hi := hyFwd_invar ξ hge hξτ
      have hηp : 0 < (yFwd ξ).1 := hu₀.trans_le hi.1
      have hden : 0 < D * (yFwd ξ).1 * (yFwd ξ).2.2 := mul_pos (mul_pos hD hηp) hi.2.2.1
      exact ⟨hηp, hi.2.1, hi.2.2.1, hi.2.2.2.1, div_neg_of_neg_of_pos hi.2.2.2.2.1 hden⟩
  -- Assemble `ContDiffOn ℝ 2 η`, `ContDiffOn ℝ 1 β`, `IsNutrientODE`, and `IsSemiWavefrontNeg`.
  have hopen := isOpen_ltThresholdSet τ
  have hconv : Convex ℝ (ltThresholdSet τ) := by
    rcases eq_or_ne τ ⊤ with htop | hne
    · rw [htop, ltThresholdSet_top]; exact convex_univ
    · obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, τ = (t : ℝ≥0∞) :=
        ⟨τ.toNNReal, (ENNReal.coe_toNNReal hne).symm⟩
      rw [ht, ltThresholdSet_coe]; exact convex_Iio _
  have hη_cont : ContinuousOn η (ltThresholdSet τ) :=
    fun ξ hξ ↦ (hη_deriv ξ hξ).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn vFn (ltThresholdSet τ) :=
    fun ξ hξ ↦ (hv_deriv ξ hξ).continuousAt.continuousWithinAt
  have hβ_cont : ContinuousOn β (ltThresholdSet τ) :=
    fun ξ hξ ↦ (hβ_deriv ξ hξ).continuousAt.continuousWithinAt
  have hη_C2 : ContDiffOn ℝ 2 η (ltThresholdSet τ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hopen.uniqueDiffOn]
    refine ⟨fun ξ hξ ↦ (hη_deriv ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    have hv_C1 : ContDiffOn ℝ 1 vFn (ltThresholdSet τ) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
        contDiffOn_succ_iff_derivWithin hopen.uniqueDiffOn]
      refine ⟨fun ξ hξ ↦ (hv_deriv ξ hξ).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (by simp), contDiffOn_zero.mpr ?_⟩
      exact ((hv_cont.const_mul (-c)).add (hη_cont.mul hβ_cont)).congr fun ξ hξ ↦ by
        rw [derivWithin_of_mem_nhds (hopen.mem_nhds hξ), (hv_deriv ξ hξ).deriv]
        rfl
    exact hv_C1.congr fun ξ hξ ↦ by
      rw [derivWithin_of_mem_nhds (hopen.mem_nhds hξ), (hη_deriv ξ hξ).deriv]
  have hβ_C1 : ContDiffOn ℝ 1 β (ltThresholdSet τ) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin hopen.uniqueDiffOn]
    refine ⟨fun ξ hξ ↦ (hβ_deriv ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), contDiffOn_zero.mpr ?_⟩
    have hcont_rhs : ContinuousOn
        (fun ξ ↦ (c * (1 - β ξ) - vFn ξ - c * η ξ) / (D * η ξ * β ξ)) (ltThresholdSet τ) :=
      ContinuousOn.div
        (((continuousOn_const.sub hβ_cont).const_mul c |>.sub hv_cont).sub
          (hη_cont.const_mul c))
        ((hη_cont.const_mul D).mul hβ_cont) fun ξ hξ ↦
          (mul_pos (mul_pos hD (hptwise ξ hξ).1) (hptwise ξ hξ).2.2.1).ne'
    exact hcont_rhs.congr fun ξ hξ ↦ by
      rw [derivWithin_of_mem_nhds (hopen.mem_nhds hξ), (hβ_deriv ξ hξ).deriv]
  have hη_ode : IsNutrientODE c (ltThresholdSet τ) η β := by
    rw [isNutrientODE_iff]
    refine ⟨hη_C2, fun ξ hξ ↦ ?_⟩
    have hnhds := hopen.mem_nhds hξ
    have hdw1 : derivWithin η (ltThresholdSet τ) ξ = vFn ξ := by
      rw [derivWithin_of_mem_nhds hnhds, (hη_deriv ξ hξ).deriv]
    have hdw2 : derivWithin (derivWithin η (ltThresholdSet τ)) (ltThresholdSet τ) ξ =
        deriv vFn ξ := by
      rw [derivWithin_of_mem_nhds hnhds]
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hnhds] with s hs
        rw [derivWithin_of_mem_nhds (hopen.mem_nhds hs), (hη_deriv s hs).deriv])
    rw [hdw2, hdw1, (hv_deriv ξ hξ).deriv]
    ring
  have hη_strict : StrictMonoOn η (ltThresholdSet τ) :=
    strictMonoOn_of_deriv_pos hconv hη_cont fun ξ hξ ↦ by
      rw [hopen.interior_eq] at hξ; exact (hptwise ξ hξ).2.1
  have hβ_strict : StrictAntiOn β (ltThresholdSet τ) :=
    strictAntiOn_of_deriv_neg hconv hβ_cont fun ξ hξ ↦ by
      rw [hopen.interior_eq] at hξ; exact (hptwise ξ hξ).2.2.2.2
  have hm1τ : (-1 : ℝ) ∈ ltThresholdSet τ := by
    rw [mem_ltThresholdSet_iff]; intro t ht
    have := mem_ltThresholdSet_iff.mp h0τ t ht; linarith
  have hbc : HasLeftBC η β := by
    obtain ⟨hbcη, hbcβ⟩ := hasLeftBC_iff.mp (isSemiWavefrontNeg_iff.mp hsw₀).2.2.2.2.2.2
    rw [hasLeftBC_iff]
    exact ⟨hbcη.congr'
        (by filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs; exact (hη_le0 s hs).symm),
      hbcβ.congr'
        (by filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs; exact (hβ_le0 s hs).symm)⟩
  have hsw_open : IsSemiWavefrontNeg D c (ltThresholdSet τ) η β :=
    semiWavefront_of_first_integral_open
      (nonConstantOn_iff.mpr ⟨-1, hm1τ, 0, h0τ, (hη_strict hm1τ h0τ (by norm_num)).ne⟩)
      (nonConstantOn_iff.mpr ⟨-1, hm1τ, 0, h0τ, (hβ_strict hm1τ h0τ (by norm_num)).ne'⟩)
      hη_strict.monotoneOn hβ_strict.antitoneOn hη_ode hβ_C1 hbc fun ξ hξ ↦ by
        rw [(hη_deriv ξ hξ).deriv, (hβ_deriv ξ hξ).deriv]
        have hden : D * η ξ * β ξ ≠ 0 :=
          (mul_pos (mul_pos hD (hptwise ξ hξ).1) (hptwise ξ hξ).2.2.1).ne'
        rw [mul_div_cancel₀ _ hden]; ring
  -- Finite-`τ` boundary behavior: `β → 0` as `ξ → t⁻` and `β = 0` on `[t, ∞)`.
  have hfin_lim : ∀ t : ℝ≥0, τ = (t : ℝ≥0∞) →
      Tendsto β (𝓝[<] (t : ℝ)) (𝓝 0) ∧ ∀ ξ ≥ (t : ℝ), β ξ = 0 := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < (t : ℝ) := mem_ltThresholdSet_iff.mp h0τ t ht
    have hβ_ge_t : ∀ ξ ≥ (t : ℝ), β ξ = 0 := fun ξ hξ ↦ by
      have hnot_le0 : ¬ ξ ≤ 0 := by linarith
      have hnot_mem : ξ ∉ ltThresholdSet τ := by
        rw [ht, ltThresholdSet_coe, mem_Iio]; linarith
      simp only [β, hnot_le0, hnot_mem, ↓reduceIte]
    refine ⟨?_, hβ_ge_t⟩
    -- `β` is antitone and `> 0` on `[0, t)`, so it has a left limit `L_w ≥ 0` at `t`.
    set L_w : ℝ := sInf (β '' Ico 0 (t : ℝ))
    have hne_im : (β '' Ico 0 (t : ℝ)).Nonempty := ⟨β 0, 0, ⟨le_rfl, ht_pos⟩, rfl⟩
    have hbdd_im : BddBelow (β '' Ico 0 (t : ℝ)) := ⟨0, by
      rintro _ ⟨s, hs, rfl⟩
      exact (hptwise s (by rw [ht, ltThresholdSet_coe, mem_Iio]; exact hs.2)).2.2.1.le⟩
    have hLw_nn : 0 ≤ L_w := le_csInf hne_im fun _ h ↦ by
      rcases h with ⟨s, hs, rfl⟩
      exact (hptwise s (by rw [ht, ltThresholdSet_coe, mem_Iio]; exact hs.2)).2.2.1.le
    have hβ_lim : Tendsto β (𝓝[<] (t : ℝ)) (𝓝 L_w) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hs₀_lt⟩ := Real.lt_sInf_add_pos hne_im hε
      have hmem : Ioo s₀ (t : ℝ) ∈ 𝓝[<] (t : ℝ) := Ioo_mem_nhdsLT hs₀.2
      filter_upwards [hmem] with s hs
      rw [Real.dist_eq, abs_lt]
      have hs_Ico : s ∈ Ico 0 (t : ℝ) := ⟨hs₀.1.trans hs.1.le, hs.2⟩
      have hle_s : L_w ≤ β s := csInf_le hbdd_im ⟨s, hs_Ico, rfl⟩
      have hs_le_s0 : β s ≤ β s₀ := hβ_strict.antitoneOn
        (by rw [ht, ltThresholdSet_coe, mem_Iio]; exact hs₀.2)
        (by rw [ht, ltThresholdSet_coe, mem_Iio]; exact hs.2) hs.1.le
      exact ⟨by linarith, by linarith⟩
    -- Prove `L_w = 0` by contradiction: if `L_w > 0`, `yFwd` extends continuously to `[0, t]`.
    have hLw_eq : L_w = 0 := by
      by_contra hne0
      have hLw_pos : 0 < L_w := lt_of_le_of_ne hLw_nn (Ne.symm hne0)
      set M : ℝ := max 1 ((z₀.1 + z₀.2.1) * Real.exp (t : ℝ))
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      obtain ⟨L_bd, _, hL_bd, _⟩ := forwardRHS_bound_lip hD hc hu₀ hLw_pos hM_pos
      have hyFwd_box : ∀ s ∈ Ico 0 (t : ℝ),
          z₀.1 ≤ (yFwd s).1 ∧ |(yFwd s).1| ≤ M ∧ |(yFwd s).2.1| ≤ M ∧
          L_w ≤ (yFwd s).2.2 ∧ |(yFwd s).2.2| ≤ M := fun s hs ↦ by
        have hsτ : s ∈ ltThresholdSet τ := by rw [ht, ltThresholdSet_coe, mem_Iio]; exact hs.2
        have hi := hyFwd_invar s hs.1 hsτ
        have hbdM : (z₀.1 + z₀.2.1) * Real.exp s ≤ M :=
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2.le) (by linarith)).trans
            (le_max_right _ _)
        have hw_ge : L_w ≤ (yFwd s).2.2 := by
          rw [← hβ_ge0 s hs.1 hsτ]; exact csInf_le hbdd_im ⟨s, hs, rfl⟩
        refine ⟨hi.1, ?_, ?_, hw_ge, ?_⟩
        · rw [abs_of_pos (hu₀.trans_le hi.1)]; linarith
        · rw [abs_of_pos hi.2.1]; linarith
        · rw [abs_of_pos hi.2.2.1]; exact hi.2.2.2.1.le.trans (le_max_left _ _)
      have hyFwd_lip : LipschitzOnWith L_bd yFwd (Ico 0 (t : ℝ)) := by
        refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (f' := fun s ↦ forwardRHS D c (yFwd s))
          (convex_Ico 0 (t : ℝ)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rcases eq_or_lt_of_le hs.1 with rfl | hpos
          · rw [hyFwd_0]; exact hyFwd_deriv_0.mono Ico_subset_Ici_self
          · exact (hyFwd_deriv_Ioi s hpos
              (by rw [ht, ltThresholdSet_coe, mem_Iio]; exact hs.2)).hasDerivWithinAt
        · exact_mod_cast hL_bd (yFwd s) (hyFwd_box s hs)
      -- Since `yFwd` is Lipschitz on `[0, t)`, `yFwd(s)` has a limit `y_t` as `s → t⁻`.
      have hcauchy : Cauchy (Filter.map yFwd (𝓝[<] (t : ℝ))) := by
        rw [Metric.cauchy_iff]
        refine ⟨inferInstance, fun ε hε ↦ ?_⟩
        set δ' : ℝ := min (t : ℝ) (ε / (2 * ((L_bd : ℝ) + 1)))
        have hδ'_pos : 0 < δ' := lt_min ht_pos (by positivity)
        have hmem_nhds : Ioo ((t : ℝ) - δ') (t : ℝ) ∈ 𝓝[<] (t : ℝ) :=
          Ioo_mem_nhdsLT (by linarith)
        refine ⟨yFwd '' Ioo ((t : ℝ) - δ') (t : ℝ),
          Filter.image_mem_map hmem_nhds, ?_⟩
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        have hδ'_le : δ' ≤ (t : ℝ) := min_le_left _ _
        have ha_Ico : a ∈ Ico 0 (t : ℝ) := ⟨by linarith [ha.1], ha.2⟩
        have hb_Ico : b ∈ Ico 0 (t : ℝ) := ⟨by linarith [hb.1], hb.2⟩
        have hdist := hyFwd_lip.dist_le_mul a ha_Ico b hb_Ico
        have hab_lt : dist a b < δ' := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
        have hLδ' : (L_bd : ℝ) * δ' < ε := by
          have hle : δ' ≤ ε / (2 * ((L_bd : ℝ) + 1)) := min_le_right _ _
          have hden : 0 < 2 * ((L_bd : ℝ) + 1) := by positivity
          calc (L_bd : ℝ) * δ' ≤ (L_bd : ℝ) * (ε / (2 * ((L_bd : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hle L_bd.2
            _ < ε := by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith [L_bd.2]
        calc dist (yFwd a) (yFwd b) ≤ (L_bd : ℝ) * dist a b := hdist
          _ ≤ (L_bd : ℝ) * δ' := mul_le_mul_of_nonneg_left hab_lt.le L_bd.2
          _ < ε := hLδ'
      obtain ⟨y_t, hlim_lt_raw⟩ := cauchy_iff_exists_le_nhds.mp hcauchy
      have hlim_lt : Tendsto yFwd (𝓝[<] (t : ℝ)) (𝓝 y_t) := hlim_lt_raw
      -- Define `y_ext` on `[0, t]` by `y_ext t = y_t` and `y_ext s = yFwd s` for `s < t`.
      let y_ext : ℝ → ℝ × ℝ × ℝ := fun s ↦ if s < (t : ℝ) then yFwd s else y_t
      have hy_ext_lt : ∀ s < (t : ℝ), y_ext s = yFwd s :=
        fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
      have hy_ext_t : y_ext (t : ℝ) = y_t := ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)
      have hy_t_box : z₀.1 ≤ y_t.1 ∧ L_w ≤ y_t.2.2 := by
        have h1 := ge_of_tendsto (continuous_fst.continuousAt.tendsto.comp hlim_lt) (by
          filter_upwards [Ioo_mem_nhdsLT ht_pos] with s hs
          exact (hyFwd_box s ⟨hs.1.le, hs.2⟩).1)
        have h2 := ge_of_tendsto
          ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim_lt)
          (by filter_upwards [Ioo_mem_nhdsLT ht_pos] with s hs
              exact (hyFwd_box s ⟨hs.1.le, hs.2⟩).2.2.2.1)
        exact ⟨h1, h2⟩
      have hF_cont_yt : ContinuousAt (forwardRHS D c) y_t :=
        forwardRHS_continuousAt hD (hu₀.trans_le hy_t_box.1) (hLw_pos.trans_le hy_t_box.2)
      have hy_ext_cont : ContinuousOn y_ext (Icc 0 (t : ℝ)) := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [ContinuousWithinAt, hy_ext_t]
          have hsub : Icc 0 (t : ℝ) ⊆ Iio (t : ℝ) ∪ {(t : ℝ)} := fun x hx ↦
            (lt_or_eq_of_le hx.2).imp id (fun h ↦ h)
          refine Tendsto.mono_left ?_ (nhdsWithin_mono (t : ℝ) hsub)
          rw [nhdsWithin_union]
          refine Tendsto.sup ?_ ?_
          · exact hlim_lt.congr' (by
              filter_upwards [self_mem_nhdsWithin] with x hx; exact (hy_ext_lt x hx).symm)
          · rw [nhdsWithin_singleton]; exact hy_ext_t ▸ tendsto_pure_nhds y_ext (t : ℝ)
        · rcases eq_or_lt_of_le hs.1 with rfl | hpos
          · have hc0 := hyFwd_deriv_0.continuousWithinAt
            exact (hc0.mono Icc_subset_Ici_self).congr_of_eventuallyEq (by
              filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_pos)] with x hx
              exact hy_ext_lt x hx) (hy_ext_lt 0 ht_pos)
          · have hc := (hyFwd_deriv_Ioi s hpos
              (by rw [ht, ltThresholdSet_coe, mem_Iio]; exact hlt)).continuousAt
            exact (hc.congr (by
              filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
              exact (hy_ext_lt x hx).symm)).continuousWithinAt
      have hy_ext_sol : IsForwardSol D c z₀ (t : ℝ) y_ext := by
        refine ⟨t.2, by rw [hy_ext_lt 0 ht_pos, hyFwd_0], fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · rw [hy_ext_t]; exact ⟨hu₀.trans_le hy_t_box.1, hLw_pos.trans_le hy_t_box.2⟩
          · rw [hy_ext_lt s hlt]
            have hb := hyFwd_box s ⟨hs.1, hlt⟩
            exact ⟨hu₀.trans_le hb.1, hLw_pos.trans_le hb.2.2.2.1⟩
        · rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · have hF_c : ContinuousOn (fun u ↦ forwardRHS D c (y_ext u)) (Icc 0 (t : ℝ)) := by
              intro u hu
              rcases eq_or_lt_of_le hu.2 with rfl | hult
              · have hFt : ContinuousAt (forwardRHS D c) (y_ext (t : ℝ)) := by rwa [hy_ext_t]
                exact hFt.comp_continuousWithinAt (hy_ext_cont (t : ℝ) hu)
              · have hb := hyFwd_box u ⟨hu.1, hult⟩
                have hup : 0 < (y_ext u).1 := by
                  rw [hy_ext_lt u hult]; exact hu₀.trans_le hb.1
                have hwp : 0 < (y_ext u).2.2 := by
                  rw [hy_ext_lt u hult]; exact hLw_pos.trans_le hb.2.2.2.1
                exact (forwardRHS_continuousAt hD hup hwp).comp_continuousWithinAt
                  (hy_ext_cont u hu)
            have hftc_eq : ∀ x ∈ Icc 0 (t : ℝ),
                y_ext x = y_ext 0 + ∫ u in (0 : ℝ)..x, forwardRHS D c (y_ext u) := fun x hx ↦ by
              have hftc_lt : ∀ x' ∈ Ico 0 (t : ℝ),
                  y_ext x' = y_ext 0 + ∫ u in (0 : ℝ)..x', forwardRHS D c (y_ext u) := by
                intro x' hx'
                have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx'.1
                  (hy_ext_cont.mono (Icc_subset_Icc_right hx'.2.le))
                  (fun u hu ↦ by
                    have hu_lt : u < (t : ℝ) := hu.2.trans hx'.2
                    have hd := hyFwd_deriv_Ioi u hu.1
                      (by rw [ht, ltThresholdSet_coe, mem_Iio]; exact hu_lt)
                    have hcongr : y_ext =ᶠ[𝓝 u] yFwd := by
                      filter_upwards [isOpen_Iio.mem_nhds hu_lt] with w hw; exact hy_ext_lt w hw
                    rw [hy_ext_lt u hu_lt]
                    exact hd.congr_of_eventuallyEq hcongr)
                  (hF_c.mono (Icc_subset_Icc_right hx'.2.le) |>.intervalIntegrable_of_Icc hx'.1)
                exact eq_add_of_sub_eq' h1.symm
              rcases eq_or_lt_of_le hx.2 with rfl | hlt
              · have hl1 : Tendsto y_ext (𝓝[Ico 0 (t : ℝ)] (t : ℝ)) (𝓝 (y_ext (t : ℝ))) :=
                  (hy_ext_cont (t : ℝ) ⟨t.2, le_rfl⟩).mono_left
                    (nhdsWithin_mono _ Ico_subset_Icc_self)
                have hl2 : Tendsto (fun x' ↦ y_ext 0 + ∫ u in (0 : ℝ)..x', forwardRHS D c (y_ext u))
                    (𝓝[Ico 0 (t : ℝ)] (t : ℝ))
                    (𝓝 (y_ext 0 + ∫ u in (0 : ℝ)..(t : ℝ), forwardRHS D c (y_ext u))) := by
                  have hci : ContinuousOn (fun x' ↦ ∫ u in (0 : ℝ)..x', forwardRHS D c (y_ext u))
                      (Icc 0 (t : ℝ)) := fun x' hx' ↦
                    (intervalIntegral.continuousOn_primitive_interval'
                      (hF_c.intervalIntegrable_of_Icc t.2)
                      (by rw [uIcc_of_le t.2]; exact ⟨le_rfl, t.2⟩)
                      x' (by rw [uIcc_of_le t.2]; exact hx')).mono
                      (by rw [uIcc_of_le t.2]; exact Subset.rfl)
                  exact (continuousWithinAt_const.add (hci (t : ℝ) ⟨t.2, le_rfl⟩)).mono_left
                    (nhdsWithin_mono _ Ico_subset_Icc_self)
                have hne : (𝓝[Ico 0 (t : ℝ)] (t : ℝ)).NeBot := by
                  rw [nhdsWithin_Ico_eq_nhdsLT ht_pos]; infer_instance
                exact tendsto_nhds_unique hl1 (hl2.congr' (by
                  filter_upwards [self_mem_nhdsWithin] with x' hx'; exact (hftc_lt x' hx').symm))
              · exact hftc_lt x ⟨hx.1, hlt⟩
            rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
            intro ε hε
            have hFc_t := Metric.continuousWithinAt_iff.mp (hF_c (t : ℝ) ⟨t.2, le_rfl⟩)
              (ε / 2) (half_pos hε)
            obtain ⟨δ, hδ_pos, hδ⟩ := hFc_t
            rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
            refine ⟨δ, hδ_pos, fun x hx_dist hx_mem ↦ ?_⟩
            have hx_Icc : x ∈ Icc 0 (t : ℝ) := hx_mem.1
            have hx_ne : x ≠ (t : ℝ) := hx_mem.2
            have hx_lt : x < (t : ℝ) := lt_of_le_of_ne hx_Icc.2 hx_ne
            have htx_pos : 0 < (t : ℝ) - x := sub_pos.mpr hx_lt
            have hsub_eq : y_ext (t : ℝ) - y_ext x =
                ∫ u in x..(t : ℝ), forwardRHS D c (y_ext u) := by
              rw [hftc_eq (t : ℝ) ⟨t.2, le_rfl⟩, hftc_eq x hx_Icc, add_sub_add_left_eq_sub]
              exact (eq_sub_of_add_eq'
                (intervalIntegral.integral_add_adjacent_intervals
                  (hF_c.mono (Icc_subset_Icc_right hx_Icc.2) |>.intervalIntegrable_of_Icc hx_Icc.1)
                  (hF_c.mono (Icc_subset_Icc_left hx_Icc.1)
                    |>.intervalIntegrable_of_Icc hx_Icc.2))).symm
            have hslope_eq : slope y_ext (t : ℝ) x - forwardRHS D c (y_ext (t : ℝ)) =
                ((t : ℝ) - x)⁻¹ • ∫ u in x..(t : ℝ),
                  (forwardRHS D c (y_ext u) - forwardRHS D c (y_ext (t : ℝ))) := by
              rw [intervalIntegral.integral_sub
                (hF_c.mono (Icc_subset_Icc_left hx_Icc.1) |>.intervalIntegrable_of_Icc hx_Icc.2)
                intervalIntegrable_const, intervalIntegral.integral_const,
                smul_sub, smul_smul, inv_mul_cancel₀ htx_pos.ne', one_smul, ← hsub_eq,
                slope_def_module, ← neg_sub (t : ℝ) x, inv_neg, neg_smul, ← smul_neg, neg_sub]
            rw [dist_eq_norm, hslope_eq, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr htx_pos)]
            have hint_le : ‖∫ u in x..(t : ℝ),
                (forwardRHS D c (y_ext u) - forwardRHS D c (y_ext (t : ℝ)))‖ ≤
                (ε / 2) * |(t : ℝ) - x| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
              rw [uIoc_of_le hx_lt.le] at hu
              have hu_Icc : u ∈ Icc 0 (t : ℝ) := ⟨hx_Icc.1.trans hu.1.le, hu.2⟩
              have hu_dist : dist u (t : ℝ) < δ := by
                rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
                rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt), neg_sub] at hx_dist
                linarith [hu.1]
              exact (hδ hu_Icc hu_dist).le
            rw [abs_of_pos htx_pos] at hint_le
            calc ((t : ℝ) - x)⁻¹ * ‖∫ u in x..(t : ℝ),
                    (forwardRHS D c (y_ext u) - forwardRHS D c (y_ext (t : ℝ)))‖
                ≤ ((t : ℝ) - x)⁻¹ * ((ε / 2) * ((t : ℝ) - x)) :=
                  mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr htx_pos.le)
              _ = ε / 2 := by field_simp [htx_pos.ne']
              _ < ε := half_lt_self hε
          · rcases eq_or_lt_of_le hs.1 with rfl | hpos
            · rw [hy_ext_lt 0 ht_pos, hyFwd_0]
              refine (hyFwd_deriv_0.mono Icc_subset_Ici_self).congr_of_eventuallyEq ?_
                (by rw [hy_ext_lt 0 ht_pos, hyFwd_0])
              filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_pos)] with x hx
              exact hy_ext_lt x hx
            · have hd := hyFwd_deriv_Ioi s hpos (by rw [ht, ltThresholdSet_coe, mem_Iio]; exact hlt)
              have hcongr : y_ext =ᶠ[𝓝 s] yFwd := by
                filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx; exact hy_ext_lt x hx
              rw [hy_ext_lt s hlt]
              exact (hd.congr_of_eventuallyEq hcongr).hasDerivWithinAt
      have ht_mem : t ∈ SolSet := ⟨y_ext, hy_ext_sol⟩
      have hlt_τ := hSol_lt_τ t ht_mem
      rw [ht] at hlt_τ
      exact lt_irrefl _ hlt_τ
    rwa [hLw_eq] at hβ_lim
  -- Compute `waveThreshold β = τ`.
  have hwt_eq : waveThreshold β = τ := by
    apply le_antisymm
    · rw [waveThreshold_def]
      refine sSup_le ?_
      rintro _ ⟨s, ⟨hs_pos, hβs_pos⟩, rfl⟩
      rcases eq_or_ne τ ⊤ with htop | hne
      · rw [htop]; exact le_top
      · obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, τ = (t : ℝ≥0∞) :=
          ⟨τ.toNNReal, (ENNReal.coe_toNNReal hne).symm⟩
        rw [ht, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        by_contra hgt; push Not at hgt
        have h0 := (hfin_lim t ht).2 (s : ℝ) hgt.le
        linarith
    · refine sSup_le ?_
      rintro _ ⟨T, hT, rfl⟩
      rcases eq_or_lt_of_le T.2 with hT0 | hT_pos
      · have : T = 0 := NNReal.eq hT0.symm
        subst this; simp
      · have hTτ : (T : ℝ) ∈ ltThresholdSet τ := hSol_sub T hT ⟨T.2, le_rfl⟩
        have hβT : 0 < β (T : ℝ) := (hptwise (T : ℝ) hTτ).2.2.1
        have hle := toNNReal_le_waveThreshold hT_pos hβT
        simpa [Real.toNNReal_coe] using hle
  exact ⟨τ, η, β, hτ_pos, hwt_eq, fun ξ hξ ↦ ⟨hη_le0 ξ hξ, hβ_le0 ξ hξ⟩,
    hsw_open, hptwise, hfin_lim⟩

end ForwardExtension

end Papers.arxiv_2407_10218
