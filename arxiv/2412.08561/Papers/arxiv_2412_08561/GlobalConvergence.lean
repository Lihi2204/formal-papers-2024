module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chengchang Liu, Luo Luo, John C. S. Lui, "An Enhanced Levenberg--Marquardt Method via Gram
Reduction", arXiv:2412.08561 (v1), https://arxiv.org/abs/2412.08561. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_08561.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_08561.PositiveSequences

/-!
# Global Convergence and Computational Complexity of Gram-Reduced Levenberg--Marquardt

This module formalizes the global convergence analysis and computational cost minimization of the
Gram-Reduced Levenberg--Marquardt (GRLM) method under the bounded Lipschitz Jacobian and cubic
growth assumptions.

## Main declarations

- **Epoch descent**: `Papers.arxiv_2412_08561.grlmSeq_epoch_descent_of_le`,
  `Papers.arxiv_2412_08561.grlmSeq_epoch_descent`,
  `Papers.arxiv_2412_08561.grlmSeq_snapshot_norm_sq_antitone`,
  `Papers.arxiv_2412_08561.grlmSeq_snapshot_norm_sq_le_init`,
  `Papers.arxiv_2412_08561.grlmSeq_sum_progress_le`.
- **Global iteration complexity**: `Papers.arxiv_2412_08561.grlmSeq_explicit_global_complexity`,
  `Papers.arxiv_2412_08561.grlmSeq_global_convergence_uniform`,
  `Papers.arxiv_2412_08561.grlmSeq_global_convergence`,
  `Papers.arxiv_2412_08561.grlmSeq_global_convergence_min`,
  `Papers.arxiv_2412_08561.grlmSeq_m_one_global_convergence`,
  `Papers.arxiv_2412_08561.standardLmSeq_global_convergence`.

## Source correspondence

Formalizes Section 4.1 (lines 404–454) and Appendix E–F
(`appendix.tex:93-200`) of `main.tex` and
`appendix.tex` (`arXiv:2412.08561v1`):
- Lemma 8 (`main.tex:420-431`, `appendix.tex:93-145`):
  `grlmSeq_epoch_descent`, `grlmSeq_snapshot_norm_sq_antitone`,
  `grlmSeq_snapshot_norm_sq_le_init`.
- Theorem 9 (`main.tex:434-444`, `appendix.tex:147-200`):
  `grlmSeq_explicit_global_complexity`, `grlmSeq_global_convergence`,
  `grlmSeq_global_convergence_min`.
- Remark 10 (`main.tex:447-454`): `grlmSeq_m_one_global_convergence`,
  `standardLmSeq_global_convergence`.

## Formalization notes

In `appendix.tex` (proof of Theorem 9,
lines 175, 185, 191, and 196), bounding `(L₁ ^ 2 + λ_t) ^ 2` by `4 * L₁ ^ 4` for `λ_t < L₁ ^ 2`
omits a square on `L₁ ^ 2`, writing `L₁ ^ 2` in place of `L₁ ^ 4` in the denominator of the `I₁`
sum and hence in the explicit iteration formula
`⌈24 Δ₀ c² / L₁⁶ + 24 Δ₀ L₁² / (c^(1/2) ε^(5/2))⌉`. `grlmSeq_explicit_global_complexity` uses
the corrected `L₁ ^ 4` numerator, and `grlmSeq_global_convergence` establishes the big-O
`O(m² + m^(-1/2) ε^(-5/2))` theorem for all `L₁, L₂ ≥ 0` (witnessed in `ErrataWitnesses.lean`).
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2412_08561

section EpochDescent

variable {d : ℕ}

/-- Algebraic cubic Young inequality:
`4 * a * b ^ 2 ≤ 64 * a ^ 3 / (3 * c ^ 2) + (2 * c / 3) * b ^ 3`
for all `0 ≤ a`, `0 ≤ b`, and `0 < c`. -/
private lemma young_cubic_ineq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    4 * a * b ^ 2 ≤ 64 * a ^ 3 / (3 * c ^ 2) + (2 * c / 3) * b ^ 3 := by
  have hden : 0 < 3 * c ^ 2 := by positivity
  have hfact : 0 ≤ (c * b - 4 * a) ^ 2 * (2 * c * b + 4 * a) := by positivity
  have hpoly : 12 * c ^ 2 * a * b ^ 2 ≤ 64 * a ^ 3 + 2 * c ^ 3 * b ^ 3 := by
    nlinarith [hfact]
  have hdiv : 4 * a * b ^ 2 = (12 * c ^ 2 * a * b ^ 2) / (3 * c ^ 2) := by
    field_simp [hc.ne']
    ring
  have hrhs : 64 * a ^ 3 / (3 * c ^ 2) + (2 * c / 3) * b ^ 3 =
      (64 * a ^ 3 + 2 * c ^ 3 * b ^ 3) / (3 * c ^ 2) := by
    field_simp [hc.ne']
  rw [hdiv, hrhs]
  exact div_le_div_of_nonneg_right hpoly hden.le

/-- One-step cubic-growth descent inequality for `grlmSeq` when `M ≤ c`. -/
private lemma grlmSeq_step_descent
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (hc : 0 < c) (hcM : M ≤ c) (x₀ : EuclideanSpace ℝ (Fin d)) (m t : ℕ) :
    let x := grlmSeq F x₀ c m t
    let z := grlmSnap F x₀ c m t
    let lam := grlmReg F c x
    let r := grlmStepNorm F x₀ c m t
    r ^ 2 * lam / 6 + (c / 6) * r ^ 3 -
        64 * L₁ ^ 3 * L₂ ^ 3 / (3 * c ^ 2) * ‖x - z‖ ^ 3 ≤
      ‖F x‖ ^ 2 - ‖F (grlmSeq F x₀ c m (t + 1))‖ ^ 2 := by
  dsimp only
  set x := grlmSeq F x₀ c m t
  set x' := grlmSeq F x₀ c m (t + 1)
  set z := grlmSnap F x₀ c m t
  set s := x' - x
  set lam := grlmReg F c x
  set r := grlmStepNorm F x₀ c m t
  have hr_eq : r = ‖s‖ := grlmStepNorm_def F x₀ c m t
  have hcubic := hM.bound x x'
  have hgram : ⟪(gramMatrix (jacobian F x)).toEuclideanLin s, s⟫_ℝ =
      ‖(jacobian F x).toEuclideanLin s‖ ^ 2 := by
    rw [real_inner_comm, inner_toEuclideanLin_gramMatrix]
  have hlin_eq : ‖F x + (jacobian F x).toEuclideanLin s‖ ^ 2 =
      ‖F x‖ ^ 2 + 2 * ⟪(jacobian F x)ᵀ.toEuclideanLin (F x) +
          (gramMatrix (jacobian F x)).toEuclideanLin s, s⟫_ℝ -
        ‖(jacobian F x).toEuclideanLin s‖ ^ 2 := by
    rw [norm_add_sq_real, inner_add_left, inner_toEuclideanLin_transpose_left, hgram]
    ring
  have hpre := grlmSeq_pre_inner hF hc x₀ m t
  change ⟪(jacobian F x)ᵀ.toEuclideanLin (F x) +
      (gramMatrix (jacobian F x)).toEuclideanLin s, s⟫_ℝ ≤
    -lam * r ^ 2 + 2 * L₁ * L₂ * r ^ 2 * ‖x - z‖ at hpre
  have hJs_nonneg : 0 ≤ ‖(jacobian F x).toEuclideanLin s‖ ^ 2 := sq_nonneg _
  have hstep1 : ‖F x'‖ ^ 2 ≤
      ‖F x‖ ^ 2 - 2 * lam * r ^ 2 + 4 * L₁ * L₂ * r ^ 2 * ‖x - z‖ + M * r ^ 3 := by
    rw [← hr_eq] at hcubic
    have hcubic' : ‖F x'‖ ^ 2 ≤ ‖F x‖ ^ 2 +
        2 * ⟪(jacobian F x)ᵀ.toEuclideanLin (F x) +
          (gramMatrix (jacobian F x)).toEuclideanLin s, s⟫_ℝ -
        ‖(jacobian F x).toEuclideanLin s‖ ^ 2 + M * r ^ 3 := by
      linarith [hcubic, hlin_eq]
    linarith
  have hyoung := young_cubic_ineq (a := L₁ * L₂ * ‖x - z‖) (b := r) (c := c)
    (mul_nonneg (mul_nonneg hF.L₁_nonneg hF.L₂_nonneg) (norm_nonneg _))
    (grlmStepNorm_nonneg F x₀ c m t) hc
  have hyoung' : 4 * L₁ * L₂ * r ^ 2 * ‖x - z‖ ≤
      64 * L₁ ^ 3 * L₂ ^ 3 / (3 * c ^ 2) * ‖x - z‖ ^ 3 + (2 * c / 3) * r ^ 3 := by
    have hpow : 64 * (L₁ * L₂ * ‖x - z‖) ^ 3 / (3 * c ^ 2) =
        64 * L₁ ^ 3 * L₂ ^ 3 / (3 * c ^ 2) * ‖x - z‖ ^ 3 := by ring
    rw [hpow] at hyoung
    linarith
  have hupper : r ≤ lam / c := (grlmSeq_stepNorm_bounds hF hc x₀ m t).2
  have hlam_r : c * r ≤ lam := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp hupper
  have hlam_r3 : c * r ^ 3 ≤ r ^ 2 * lam := by
    calc
      c * r ^ 3 = r ^ 2 * (c * r) := by ring
      _ ≤ r ^ 2 * lam := mul_le_mul_of_nonneg_left hlam_r (sq_nonneg r)
  have hMr3 : M * r ^ 3 ≤ c * r ^ 3 :=
    mul_le_mul_of_nonneg_right hcM (pow_nonneg (grlmStepNorm_nonneg F x₀ c m t) 3)
  linarith

/-- Epoch descent inequality for `grlmSeq` under `max (4 * L₁ * L₂ * m) M ≤ c`: across each
epoch `[k * m, (k + 1) * m)`, `‖F(x_{(k+1)m})‖² ≤ ‖F(x_{km})‖²` and the squared norm decreases by
at least `∑ t ∈ [km, (k+1)m), r_t² λ_t / 6`. -/
theorem grlmSeq_epoch_descent_of_le
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (hc : max (4 * L₁ * L₂ * m) M ≤ c) (k : ℕ) :
    (∑ t ∈ Finset.Ico (k * m) ((k + 1) * m),
        grlmStepNorm F x₀ c m t ^ 2 * grlmReg F c (grlmSeq F x₀ c m t) / 6 ≤
      ‖F (grlmSeq F x₀ c m (k * m))‖ ^ 2 - ‖F (grlmSeq F x₀ c m ((k + 1) * m))‖ ^ 2) ∧
    ‖F (grlmSeq F x₀ c m ((k + 1) * m))‖ ^ 2 ≤ ‖F (grlmSeq F x₀ c m (k * m))‖ ^ 2 := by
  have hcM : M ≤ c := (le_max_right _ _).trans hc
  have hc_pos : 0 < c := hM.M_pos.trans_le hcM
  have hcL : 4 * L₁ * L₂ * (m : ℝ) ≤ c := (le_max_left _ _).trans hc
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hsub : (k + 1) * m - k * m = m := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    let r : ℕ → ℝ := fun i ↦ grlmStepNorm F x₀ c m (k * m + i)
    let xi : ℕ → ℝ := fun i ↦ r i ^ 2 * grlmReg F c (grlmSeq F x₀ c m (k * m + i)) / 6
    have hr_nn : ∀ i ∈ Finset.range m, 0 ≤ r i := fun i _ ↦
      grlmStepNorm_nonneg F x₀ c m (k * m + i)
    have hsnap : ∀ j ∈ Finset.range m,
        grlmSnap F x₀ c m (k * m + j) = grlmSeq F x₀ c m (k * m) := by
      intro j hj
      rw [grlmSnap_def, mul_comm k m, snapshotIdx_add_lt (Finset.mem_range.mp hj), mul_comm m k]
    have hdist : ∀ j ∈ Finset.range m,
        ‖grlmSeq F x₀ c m (k * m + j) - grlmSnap F x₀ c m (k * m + j)‖ ≤
          ∑ i ∈ Finset.range j, r i := by
      intro j hj
      rw [hsnap j hj]
      have htel :
          grlmSeq F x₀ c m (k * m + j) - grlmSeq F x₀ c m (k * m) =
            ∑ i ∈ Finset.range j,
              (grlmSeq F x₀ c m (k * m + i + 1) - grlmSeq F x₀ c m (k * m + i)) := by
        simpa [add_assoc] using
          (Finset.sum_range_sub (fun i ↦ grlmSeq F x₀ c m (k * m + i)) j).symm
      rw [htel]
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [r]
      rw [grlmStepNorm_def, add_assoc]
    have hcube_sum :
        ∑ j ∈ Finset.range m,
            ‖grlmSeq F x₀ c m (k * m + j) - grlmSnap F x₀ c m (k * m + j)‖ ^ 3 ≤
          (m : ℝ) ^ 3 / 3 * ∑ j ∈ Finset.range m, r j ^ 3 := by
      calc
        ∑ j ∈ Finset.range m,
            ‖grlmSeq F x₀ c m (k * m + j) - grlmSnap F x₀ c m (k * m + j)‖ ^ 3
          ≤ ∑ j ∈ Finset.range m, (∑ i ∈ Finset.range j, r i) ^ 3 :=
            Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _) (hdist j hj) 3
        _ ≤ (m : ℝ) ^ 3 / 3 * ∑ j ∈ Finset.range m, r j ^ 3 :=
            sum_cube_prefix_range_le m r hr_nn
    have hstep_sum :
        ∑ j ∈ Finset.range m,
            (xi j + (c / 6) * r j ^ 3 -
              64 * L₁ ^ 3 * L₂ ^ 3 / (3 * c ^ 2) *
                ‖grlmSeq F x₀ c m (k * m + j) - grlmSnap F x₀ c m (k * m + j)‖ ^ 3) ≤
          ‖F (grlmSeq F x₀ c m (k * m))‖ ^ 2 - ‖F (grlmSeq F x₀ c m ((k + 1) * m))‖ ^ 2 := by
      have htele :
          ∑ j ∈ Finset.range m,
              (‖F (grlmSeq F x₀ c m (k * m + j))‖ ^ 2 -
                ‖F (grlmSeq F x₀ c m (k * m + j + 1))‖ ^ 2) =
            ‖F (grlmSeq F x₀ c m (k * m))‖ ^ 2 - ‖F (grlmSeq F x₀ c m ((k + 1) * m))‖ ^ 2 := by
        simpa [add_assoc, show k * m + m = (k + 1) * m by ring] using
          Finset.sum_range_sub' (fun i ↦ ‖F (grlmSeq F x₀ c m (k * m + i))‖ ^ 2) m
      rw [← htele]
      exact Finset.sum_le_sum fun j _ ↦ grlmSeq_step_descent hF hM hc_pos hcM x₀ m (k * m + j)
    have hsplit_lhs :
        ∑ j ∈ Finset.range m,
            (xi j + (c / 6) * r j ^ 3 -
              64 * L₁ ^ 3 * L₂ ^ 3 / (3 * c ^ 2) *
                ‖grlmSeq F x₀ c m (k * m + j) - grlmSnap F x₀ c m (k * m + j)‖ ^ 3) =
          ∑ j ∈ Finset.range m, xi j + (c / 6) * ∑ j ∈ Finset.range m, r j ^ 3 -
            64 * L₁ ^ 3 * L₂ ^ 3 / (3 * c ^ 2) *
              ∑ j ∈ Finset.range m,
                ‖grlmSeq F x₀ c m (k * m + j) - grlmSnap F x₀ c m (k * m + j)‖ ^ 3 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hcoeff_nonneg : 0 ≤ 64 * L₁ ^ 3 * L₂ ^ 3 / (3 * c ^ 2) := by
      have hL₁ := hF.L₁_nonneg
      have hL₂ := hF.L₂_nonneg
      positivity
    have hcancel :
        0 ≤ (c / 6 - 64 * L₁ ^ 3 * L₂ ^ 3 * (m : ℝ) ^ 3 / (9 * c ^ 2)) *
          ∑ j ∈ Finset.range m, r j ^ 3 := by
      have h4cube : 64 * L₁ ^ 3 * L₂ ^ 3 * (m : ℝ) ^ 3 ≤ c ^ 3 := by
        have h4L : 0 ≤ 4 * L₁ * L₂ * (m : ℝ) := by
          have hL₁ := hF.L₁_nonneg
          have hL₂ := hF.L₂_nonneg
          positivity
        have hpow := pow_le_pow_left₀ h4L hcL 3
        linarith [show (4 * L₁ * L₂ * (m : ℝ)) ^ 3 = 64 * L₁ ^ 3 * L₂ ^ 3 * (m : ℝ) ^ 3 by ring]
      have hbound : 64 * L₁ ^ 3 * L₂ ^ 3 * (m : ℝ) ^ 3 / (9 * c ^ 2) ≤ c / 6 := by
        have h1 : 64 * L₁ ^ 3 * L₂ ^ 3 * (m : ℝ) ^ 3 / (9 * c ^ 2) ≤ c ^ 3 / (9 * c ^ 2) :=
          div_le_div_of_nonneg_right h4cube (by positivity)
        have h2 : c ^ 3 / (9 * c ^ 2) = c / 9 := by
          field_simp [hc_pos.ne']
        linarith
      exact mul_nonneg (by linarith) (Finset.sum_nonneg fun j hj ↦ pow_nonneg (hr_nn j hj) 3)
    have hsum_xi :
        ∑ j ∈ Finset.range m, xi j ≤
          ‖F (grlmSeq F x₀ c m (k * m))‖ ^ 2 - ‖F (grlmSeq F x₀ c m ((k + 1) * m))‖ ^ 2 := by
      have h1 : 64 * L₁ ^ 3 * L₂ ^ 3 / (3 * c ^ 2) *
          ∑ j ∈ Finset.range m,
            ‖grlmSeq F x₀ c m (k * m + j) - grlmSnap F x₀ c m (k * m + j)‖ ^ 3 ≤
          64 * L₁ ^ 3 * L₂ ^ 3 * (m : ℝ) ^ 3 / (9 * c ^ 2) *
            ∑ j ∈ Finset.range m, r j ^ 3 := by
        calc
          64 * L₁ ^ 3 * L₂ ^ 3 / (3 * c ^ 2) *
              ∑ j ∈ Finset.range m,
                ‖grlmSeq F x₀ c m (k * m + j) - grlmSnap F x₀ c m (k * m + j)‖ ^ 3
            ≤ 64 * L₁ ^ 3 * L₂ ^ 3 / (3 * c ^ 2) *
                ((m : ℝ) ^ 3 / 3 * ∑ j ∈ Finset.range m, r j ^ 3) :=
              mul_le_mul_of_nonneg_left hcube_sum hcoeff_nonneg
          _ = 64 * L₁ ^ 3 * L₂ ^ 3 * (m : ℝ) ^ 3 / (9 * c ^ 2) *
                ∑ j ∈ Finset.range m, r j ^ 3 := by ring
      rw [hsplit_lhs] at hstep_sum
      linarith
    have hIco_eq :
        ∑ t ∈ Finset.Ico (k * m) ((k + 1) * m),
            grlmStepNorm F x₀ c m t ^ 2 * grlmReg F c (grlmSeq F x₀ c m t) / 6 =
          ∑ j ∈ Finset.range m, xi j := by
      rw [Finset.sum_Ico_eq_sum_range, hsub]
    have hxi_nn : 0 ≤ ∑ j ∈ Finset.range m, xi j := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have hlam_nn := grlmReg_nonneg F c (grlmSeq F x₀ c m (k * m + j))
      have hr_sq_nn : 0 ≤ r j ^ 2 := sq_nonneg _
      dsimp [xi]
      positivity
    rw [hIco_eq]
    exact ⟨hsum_xi, by linarith⟩

/-- Epoch descent lemma for GRLM with `c = max (4 * L₁ * L₂ * m) M`: at every snapshot epoch `k`,
`‖F(x_{(k+1)m})‖² ≤ ‖F(x_{km})‖²` and
`∑_{t=km}^{(k+1)m-1} r_t² λ_t / 6 ≤ ‖F(x_{km})‖² - ‖F(x_{(k+1)m})‖²`. -/
theorem grlmSeq_epoch_descent
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    let c := max (4 * L₁ * L₂ * m) M
    ∀ k : ℕ,
      (∑ t ∈ Finset.Ico (k * m) ((k + 1) * m),
          grlmStepNorm F x₀ c m t ^ 2 * grlmReg F c (grlmSeq F x₀ c m t) / 6 ≤
        ‖F (grlmSeq F x₀ c m (k * m))‖ ^ 2 - ‖F (grlmSeq F x₀ c m ((k + 1) * m))‖ ^ 2) ∧
      ‖F (grlmSeq F x₀ c m ((k + 1) * m))‖ ^ 2 ≤ ‖F (grlmSeq F x₀ c m (k * m))‖ ^ 2 :=
  fun k ↦ grlmSeq_epoch_descent_of_le hF hM x₀ m le_rfl k

/-- The residual norm squared `‖F(x_{k * m})‖²` at snapshot indices is nonincreasing in `k`. -/
theorem grlmSeq_snapshot_norm_sq_antitone
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) (hc : max (4 * L₁ * L₂ * m) M ≤ c) :
    Antitone (fun k ↦ ‖F (grlmSeq F x₀ c m (k * m))‖ ^ 2) :=
  antitone_nat_of_succ_le fun k ↦ (grlmSeq_epoch_descent_of_le hF hM x₀ m hc k).2

/-- At every snapshot index `k * m`, `‖F(x_{k * m})‖² ≤ ‖F(x₀)‖²`. -/
theorem grlmSeq_snapshot_norm_sq_le_init
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) (hc : max (4 * L₁ * L₂ * m) M ≤ c) (k : ℕ) :
    ‖F (grlmSeq F x₀ c m (k * m))‖ ^ 2 ≤ ‖F x₀‖ ^ 2 := by
  simpa using grlmSeq_snapshot_norm_sq_antitone hF hM x₀ m hc (Nat.zero_le k)

/-- Cumulative progress bound over any prefix `0 ≤ t < T` when `0 < m` and
`max (4 * L₁ * L₂ * m) M ≤ c`: `∑ t < T, r_t² λ_t / 6 ≤ ‖F(x₀)‖²`. -/
theorem grlmSeq_sum_progress_le
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M c : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (x₀ : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 0 < m)
    (hc : max (4 * L₁ * L₂ * m) M ≤ c) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        grlmStepNorm F x₀ c m t ^ 2 * grlmReg F c (grlmSeq F x₀ c m t) / 6 ≤
      ‖F x₀‖ ^ 2 := by
  let xi : ℕ → ℝ := fun t ↦ grlmStepNorm F x₀ c m t ^ 2 * grlmReg F c (grlmSeq F x₀ c m t) / 6
  have hxi_nn : ∀ t, 0 ≤ xi t := fun t ↦ by
    have hlam := grlmReg_nonneg F c (grlmSeq F x₀ c m t)
    have hr := sq_nonneg (grlmStepNorm F x₀ c m t)
    dsimp [xi]
    positivity
  have hblocks : ∀ K : ℕ,
      ∑ t ∈ Finset.range (K * m), xi t ≤
        ‖F x₀‖ ^ 2 - ‖F (grlmSeq F x₀ c m (K * m))‖ ^ 2 := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.range ((k + 1) * m) =
          Finset.range (k * m) ∪ Finset.Ico (k * m) ((k + 1) * m) := by
        ext t
        rw [Nat.add_mul, one_mul]
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (k * m)) (Finset.Ico (k * m) ((k + 1) * m)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hepoch := (grlmSeq_epoch_descent_of_le hF hM x₀ m hc k).1
      linarith
  let K := T / m + 1
  have hTK : T ≤ K * m := by
    have h := Nat.lt_div_mul_add hm (a := T)
    have hmul : K * m = (T / m) * m + m := by
      dsimp [K]
      ring
    omega
  have hsub : Finset.range T ⊆ Finset.range (K * m) := Finset.range_mono hTK
  have hle_blocks := hblocks K
  have hnorm_nn : 0 ≤ ‖F (grlmSeq F x₀ c m (K * m))‖ ^ 2 := sq_nonneg _
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hxi_nn t).trans (by linarith)

end EpochDescent

section GlobalComplexity

variable {d : ℕ}

/-- Explicit global iteration complexity bound for GRLM when `0 < L₁`, `0 < m`, `0 < ε`, and
`max (4 * L₁ * L₂ * m) M ≤ c`: the corrected `L₁ ^ 4` bound ensures an `ε`-stationary point
within `max 1 ⌈24 Δ₀ c² / L₁⁶ + 24 Δ₀ L₁⁴ / (c^(1/2) ε^(5/2))⌉` iterations. -/
theorem grlmSeq_explicit_global_complexity
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M c ε : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (hL₁ : 0 < L₁) (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d))
    {m : ℕ} (hm : 0 < m) (hc : max (4 * L₁ * L₂ * m) M ≤ c) :
    let Δ₀ := ‖F x₀‖ ^ 2
    let T := max 1 (Nat.ceil
      (24 * Δ₀ * c ^ 2 / L₁ ^ 6 +
        24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ))))
    0 < T ∧ ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c m t) := by
  dsimp only
  set Δ₀ := ‖F x₀‖ ^ 2
  set T := max 1 (Nat.ceil
    (24 * Δ₀ * c ^ 2 / L₁ ^ 6 +
      24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ))))
  have hT_pos : 0 < T := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  refine ⟨hT_pos, ?_⟩
  have hc_pos : 0 < c := hM.M_pos.trans_le ((le_max_right _ _).trans hc)
  by_cases hFx0 : F x₀ = 0
  · refine ⟨0, hT_pos, ?_⟩
    rw [isEpsStationary_iff, grlmSeq_zero, hFx0, map_zero, norm_zero]
    exact hε.le
  · have hΔ₀_pos : 0 < Δ₀ := sq_pos_of_pos (norm_pos_iff.mpr hFx0)
    have hT_ge : 24 * Δ₀ * c ^ 2 / L₁ ^ 6 +
        24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    let lam : ℕ → ℝ := fun t ↦ grlmReg F c (grlmSeq F x₀ c m t)
    let xi : ℕ → ℝ := fun t ↦ grlmStepNorm F x₀ c m t ^ 2 * lam t / 6
    have hsum_xi : ∑ t ∈ Finset.range T, xi t ≤ Δ₀ :=
      grlmSeq_sum_progress_le hF hM x₀ hm hc T
    have hxi_lb : ∀ t, lam t ^ 5 / (6 * c ^ 2 * (L₁ ^ 2 + lam t) ^ 2) ≤ xi t := by
      intro t
      have hr := (grlmSeq_stepNorm_bounds hF hc_pos x₀ m t).1
      have hlam_nn := grlmReg_nonneg F c (grlmSeq F x₀ c m t)
      have hden_nn : 0 ≤ lam t ^ 2 / (c * (L₁ ^ 2 + lam t)) := by positivity
      have hr2 : (lam t ^ 2 / (c * (L₁ ^ 2 + lam t))) ^ 2 ≤ grlmStepNorm F x₀ c m t ^ 2 :=
        pow_le_pow_left₀ hden_nn hr 2
      have hmul := mul_le_mul_of_nonneg_right hr2 hlam_nn
      have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 6)
      have heq : grlmReg F c (grlmSeq F x₀ c m t) ^ 5 /
            (6 * c ^ 2 * (L₁ ^ 2 + grlmReg F c (grlmSeq F x₀ c m t)) ^ 2) =
          (grlmReg F c (grlmSeq F x₀ c m t) ^ 2 /
              (c * (L₁ ^ 2 + grlmReg F c (grlmSeq F x₀ c m t)))) ^ 2 *
            grlmReg F c (grlmSeq F x₀ c m t) / 6 := by
        field_simp [hc_pos.ne']
      exact le_trans (le_of_eq heq) hdiv
    let I₁ := (Finset.range T).filter (fun t ↦ lam t < L₁ ^ 2)
    let I₂ := (Finset.range T).filter (fun t ↦ L₁ ^ 2 ≤ lam t)
    have hI_split : Finset.range T = I₁ ∪ I₂ := by
      ext t
      simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ht
        rcases lt_or_ge (lam t) (L₁ ^ 2) with h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr ⟨ht, h⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hI_disj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [I₁, I₂, Finset.mem_filter] at ht1 ht2
      linarith
    have hI₁_term : ∀ t ∈ I₁, lam t ^ 5 / (24 * c ^ 2 * L₁ ^ 4) ≤ xi t := by
      intro t ht
      have hlt : lam t < L₁ ^ 2 := (Finset.mem_filter.mp ht).2
      have hlam_nn := grlmReg_nonneg F c (grlmSeq F x₀ c m t)
      have hden : 6 * c ^ 2 * (L₁ ^ 2 + lam t) ^ 2 ≤ 24 * c ^ 2 * L₁ ^ 4 := by
        have hsum_le : L₁ ^ 2 + lam t ≤ 2 * L₁ ^ 2 := by linarith
        have hsq : (L₁ ^ 2 + lam t) ^ 2 ≤ (2 * L₁ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_le 2
        nlinarith [sq_nonneg c]
      have h1 : lam t ^ 5 / (24 * c ^ 2 * L₁ ^ 4) ≤
          lam t ^ 5 / (6 * c ^ 2 * (L₁ ^ 2 + lam t) ^ 2) :=
        div_le_div_of_nonneg_left (pow_nonneg hlam_nn 5) (by positivity) hden
      exact h1.trans (hxi_lb t)
    have hI₂_term : ∀ t ∈ I₂, L₁ ^ 6 / (24 * c ^ 2) ≤ xi t := by
      intro t ht
      have hge : L₁ ^ 2 ≤ lam t := (Finset.mem_filter.mp ht).2
      have hlam_pos : 0 < lam t := (sq_pos_of_pos hL₁).trans_le hge
      have hden : 6 * c ^ 2 * (L₁ ^ 2 + lam t) ^ 2 ≤ 24 * c ^ 2 * lam t ^ 2 := by
        have hsum_le : L₁ ^ 2 + lam t ≤ 2 * lam t := by linarith
        have hsq : (L₁ ^ 2 + lam t) ^ 2 ≤ (2 * lam t) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_le 2
        nlinarith [sq_nonneg c]
      have hpow : L₁ ^ 6 ≤ lam t ^ 3 := by
        calc
          L₁ ^ 6 = (L₁ ^ 2) ^ 3 := by ring
          _ ≤ lam t ^ 3 := pow_le_pow_left₀ (sq_nonneg L₁) hge 3
      have h1 : L₁ ^ 6 / (24 * c ^ 2) ≤ lam t ^ 3 / (24 * c ^ 2) :=
        div_le_div_of_nonneg_right hpow (by positivity)
      have h2 : lam t ^ 3 / (24 * c ^ 2) = lam t ^ 5 / (24 * c ^ 2 * lam t ^ 2) := by
        field_simp [hlam_pos.ne', hc_pos.ne']
      have h3 : lam t ^ 5 / (24 * c ^ 2 * lam t ^ 2) ≤
          lam t ^ 5 / (6 * c ^ 2 * (L₁ ^ 2 + lam t) ^ 2) :=
        div_le_div_of_nonneg_left (pow_nonneg hlam_pos.le 5) (by positivity) hden
      rw [h2] at h1
      exact h1.trans (h3.trans (hxi_lb t))
    have hI_bound :
        (∑ t ∈ I₁, lam t ^ 5 / (24 * c ^ 2 * L₁ ^ 4)) +
            (I₂.card : ℝ) * (L₁ ^ 6 / (24 * c ^ 2)) ≤ Δ₀ := by
      have h1 : ∑ t ∈ I₁, lam t ^ 5 / (24 * c ^ 2 * L₁ ^ 4) ≤ ∑ t ∈ I₁, xi t :=
        Finset.sum_le_sum hI₁_term
      have h2 : (I₂.card : ℝ) * (L₁ ^ 6 / (24 * c ^ 2)) ≤ ∑ t ∈ I₂, xi t := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hI₂_term
      have hsum_split : ∑ t ∈ Finset.range T, xi t = (∑ t ∈ I₁, xi t) + ∑ t ∈ I₂, xi t := by
        rw [hI_split, Finset.sum_union hI_disj]
      linarith
    have hI₁_nn : 0 ≤ ∑ t ∈ I₁, lam t ^ 5 / (24 * c ^ 2 * L₁ ^ 4) := by
      refine Finset.sum_nonneg fun t _ ↦ ?_
      have hlam_nn := grlmReg_nonneg F c (grlmSeq F x₀ c m t)
      positivity
    have hI₂_card : (I₂.card : ℝ) ≤ 24 * Δ₀ * c ^ 2 / L₁ ^ 6 := by
      have hmul : (I₂.card : ℝ) * (L₁ ^ 6 / (24 * c ^ 2)) ≤ Δ₀ := by linarith
      have hpos : 0 < L₁ ^ 6 / (24 * c ^ 2) := by positivity
      calc
        (I₂.card : ℝ) ≤ Δ₀ / (L₁ ^ 6 / (24 * c ^ 2)) := (le_div_iff₀ hpos).mpr hmul
        _ = 24 * Δ₀ * c ^ 2 / L₁ ^ 6 := by
          field_simp [hL₁.ne', hc_pos.ne']
    have hcard_sum : I₁.card + I₂.card = T := by
      have h := Finset.card_union_of_disjoint hI_disj
      rw [← hI_split, Finset.card_range] at h
      exact h.symm
    have hI₁_card : 24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) ≤ (I₁.card : ℝ) := by
      have hcast : (I₁.card : ℝ) + (I₂.card : ℝ) = (T : ℝ) := by exact_mod_cast hcard_sum
      linarith
    have hI₁_pos_real : 0 < (I₁.card : ℝ) := by
      have hpos : 0 < 24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) := by positivity
      exact hpos.trans_le hI₁_card
    have hI₁_ne : I₁.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hI₁_pos_real)
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := Finset.exists_min_image I₁ lam hI₁_ne
    have ht₀_lt : t₀ < T := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1
    have hmin_sum :
        (I₁.card : ℝ) * (lam t₀ ^ 5 / (24 * c ^ 2 * L₁ ^ 4)) ≤
          ∑ t ∈ I₁, lam t ^ 5 / (24 * c ^ 2 * L₁ ^ 4) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (grlmReg_nonneg F c (grlmSeq F x₀ c m t₀)) (ht₀_min t ht) 5
    have hI₂_nn : 0 ≤ (I₂.card : ℝ) * (L₁ ^ 6 / (24 * c ^ 2)) :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    have hlam5_le :
        lam t₀ ^ 5 ≤ 24 * Δ₀ * c ^ 2 * L₁ ^ 4 / (I₁.card : ℝ) := by
      have h1 : (I₁.card : ℝ) * (lam t₀ ^ 5 / (24 * c ^ 2 * L₁ ^ 4)) ≤ Δ₀ := by linarith
      have h2 : lam t₀ ^ 5 / (24 * c ^ 2 * L₁ ^ 4) ≤ Δ₀ / (I₁.card : ℝ) :=
        (le_div_iff₀' hI₁_pos_real).mpr h1
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 24 * c ^ 2 * L₁ ^ 4)).mp h2
      calc
        lam t₀ ^ 5 ≤ Δ₀ / (I₁.card : ℝ) * (24 * c ^ 2 * L₁ ^ 4) := h3
        _ = 24 * Δ₀ * c ^ 2 * L₁ ^ 4 / (I₁.card : ℝ) := by ring
    have hlam5_bound :
        lam t₀ ^ 5 ≤ (Real.sqrt c * Real.sqrt ε) ^ 5 := by
      have hden_pos : 0 < 24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) := by positivity
      have hdiv :
          24 * Δ₀ * c ^ 2 * L₁ ^ 4 / (I₁.card : ℝ) ≤
            24 * Δ₀ * c ^ 2 * L₁ ^ 4 /
              (24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hI₁_card
      have hrhs_eq :
          24 * Δ₀ * c ^ 2 * L₁ ^ 4 /
              (24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ))) =
            (Real.sqrt c * Real.sqrt ε) ^ 5 := by
        have hc_sqrt : Real.sqrt c ^ 5 = c ^ 2 * c ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
          have hc2 : c ^ 2 = c ^ (2 : ℝ) := (Real.rpow_two c).symm
          rw [hc2, ← Real.rpow_add hc_pos]
          norm_num
        have hε_sqrt : Real.sqrt ε ^ 5 = ε ^ (5 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
          norm_num
        rw [mul_pow, hc_sqrt, hε_sqrt]
        field_simp [hΔ₀_pos.ne', hL₁.ne', hc_pos.ne', hε.ne']
      exact hlam5_le.trans (hdiv.trans_eq hrhs_eq)
    have hlam_le : lam t₀ ≤ Real.sqrt c * Real.sqrt ε :=
      (pow_le_pow_iff_left₀ (grlmReg_nonneg F c (grlmSeq F x₀ c m t₀))
        (by positivity) (by norm_num : 5 ≠ 0)).mp hlam5_bound
    have hlam_sq : lam t₀ ^ 2 ≤ (Real.sqrt c * Real.sqrt ε) ^ 2 :=
      pow_le_pow_left₀ (grlmReg_nonneg F c (grlmSeq F x₀ c m t₀)) hlam_le 2
    have hlam_sq_eq : lam t₀ ^ 2 =
        c * ‖(jacobian F (grlmSeq F x₀ c m t₀))ᵀ.toEuclideanLin (F (grlmSeq F x₀ c m t₀))‖ :=
      grlmReg_sq F hc_pos.le (grlmSeq F x₀ c m t₀)
    have hrhs_sq : (Real.sqrt c * Real.sqrt ε) ^ 2 = c * ε := by
      rw [mul_pow, Real.sq_sqrt hc_pos.le, Real.sq_sqrt hε.le]
    rw [hlam_sq_eq, hrhs_sq] at hlam_sq
    exact ⟨t₀, ht₀_lt, (mul_le_mul_iff_right₀ hc_pos).mp hlam_sq⟩

/-- Compatibility helper for matrix multiplication under `Matrix.toEuclideanLin`. -/
private lemma toEuclideanLin_mul_apply_eq (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ),
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ),
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), map_mul]
  rfl

/-- Orthogonal matrices preserve the Euclidean norm of vectors. -/
private lemma norm_orthogonalGroup_toEuclideanLin
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(Q : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x‖ = ‖x‖ := by
  have hgram : gramMatrix (Q : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [gramMatrix_def]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp Q.property)
  have hsq : ‖(Q : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_toEuclideanLin_gramMatrix, hgram,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), map_one]
    exact real_inner_self_eq_norm_sq x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Transpose of an orthogonal matrix preserves the Euclidean norm of vectors. -/
private lemma norm_transpose_orthogonalGroup_toEuclideanLin
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(Q : Matrix (Fin d) (Fin d) ℝ)ᵀ.toEuclideanLin x‖ = ‖x‖ := by
  have hgram : gramMatrix (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
    rw [gramMatrix_def, Matrix.transpose_transpose]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp Q.property)
  have hsq : ‖(Q : Matrix (Fin d) (Fin d) ℝ)ᵀ.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_toEuclideanLin_gramMatrix, hgram,
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), map_one]
    exact real_inner_self_eq_norm_sq x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Global complexity for affine maps (`L₂ = 0`, `0 < L₁`): via the orthogonal SVD of the constant
Jacobian, each step achieves `‖F(x_t)‖² - ‖F(x_{t+1})‖² ≥ ‖J(x_t)ᵀ F(x_t)‖² / (L₁² + λ_t)`, yielding
an `O(ε⁻²)` iteration bound independent of `m`. -/
private lemma grlmSeq_affine_global_complexity
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ M ε : ℝ}
    (hF : HasBoundedLipJacobian F L₁ 0) (hM : HasCubicGrowth F M)
    (hL₁ : 0 < L₁) (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    let c := max (4 * L₁ * 0 * m) M
    let Δ₀ := ‖F x₀‖ ^ 2
    let T := Nat.ceil (2 * Δ₀ * c ^ 2 / L₁ ^ 6 + 2 * Δ₀ * L₁ ^ 2 / ε ^ 2) + 1
    0 < T ∧ ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c m t) := by
  dsimp only
  set c := max (4 * L₁ * 0 * (m : ℝ)) M
  have hc_eq : c = M := by
    dsimp [c]
    simp [hM.M_pos.le]
  have hc_pos : 0 < c := by rw [hc_eq]; exact hM.M_pos
  set Δ₀ := ‖F x₀‖ ^ 2
  set T := Nat.ceil (2 * Δ₀ * c ^ 2 / L₁ ^ 6 + 2 * Δ₀ * L₁ ^ 2 / ε ^ 2) + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  refine ⟨hT_pos, ?_⟩
  by_contra hnot
  push Not at hnot
  have hgt_eps : ∀ t < T, ε <
      ‖(jacobian F (grlmSeq F x₀ c m t))ᵀ.toEuclideanLin (F (grlmSeq F x₀ c m t))‖ := by
    intro t ht
    have := hnot t ht
    rwa [isEpsStationary_iff, not_le] at this
  let A := jacobian F x₀
  have hJ_const : ∀ x, jacobian F x = A := by
    intro x
    have hdiff := hF.norm_jacobian_sub_le x x₀
    rw [zero_mul] at hdiff
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)
  have hF_aff : ∀ x y, F y = F x + A.toEuclideanLin (y - x) := by
    intro x y
    have htay := hF.norm_sub_sub_jacobian_le y x
    rw [hJ_const x, zero_div, zero_mul] at htay
    have hzero : F y - F x - A.toEuclideanLin (y - x) = 0 := norm_le_zero_iff.mp htay
    calc
      F y = (F y - F x - A.toEuclideanLin (y - x)) + (F x + A.toEuclideanLin (y - x)) := by abel
      _ = F x + A.toEuclideanLin (y - x) := by rw [hzero, zero_add]
  obtain ⟨U, V, σ, hσ_nn, hA_svd⟩ := exists_orthogonal_svd A
  have hA_norm : ‖A‖ ≤ L₁ := hF.norm_jacobian_le x₀
  have hσ_le : ∀ i, σ i ≤ L₁ := by
    intro i
    let e := EuclideanSpace.basisFun (Fin d) ℝ i
    let v := (V : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin e
    have he_norm : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i
    have hv_norm : ‖v‖ = 1 := by
      rw [show v = (V : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin e from rfl,
        norm_orthogonalGroup_toEuclideanLin, he_norm]
    have hVtV : (V : Matrix (Fin d) (Fin d) ℝ)ᵀ * (V : Matrix (Fin d) (Fin d) ℝ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.mem_unitaryGroup_iff'.mp V.property)
    have hAv : A.toEuclideanLin v =
        (U : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (σ i • e) := by
      have hmul : A * (V : Matrix (Fin d) (Fin d) ℝ) =
          (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ := by
        calc
          A * (V : Matrix (Fin d) (Fin d) ℝ)
            = ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
                (V : Matrix (Fin d) (Fin d) ℝ)ᵀ) * (V : Matrix (Fin d) (Fin d) ℝ) := by
              rw [← hA_svd]
          _ = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
                ((V : Matrix (Fin d) (Fin d) ℝ)ᵀ * (V : Matrix (Fin d) (Fin d) ℝ)) := by
              simp only [Matrix.mul_assoc]
          _ = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ := by
              rw [hVtV, Matrix.mul_one]
      have hdiag : (Matrix.diagonal σ).toEuclideanLin e = σ i • e := by
        ext j
        simp only [e, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
          EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij]
      calc
        A.toEuclideanLin v = (A * (V : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin e :=
          (toEuclideanLin_mul_apply_eq A (V : Matrix (Fin d) (Fin d) ℝ) e).symm
        _ = ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ).toEuclideanLin e := by rw [hmul]
        _ = (U : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ((Matrix.diagonal σ).toEuclideanLin e) :=
          toEuclideanLin_mul_apply_eq _ _ e
        _ = (U : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (σ i • e) := by rw [hdiag]
    calc
      σ i = ‖σ i • e‖ := by rw [norm_smul, Real.norm_of_nonneg (hσ_nn i), he_norm, mul_one]
      _ = ‖(U : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (σ i • e)‖ :=
        (norm_orthogonalGroup_toEuclideanLin U (σ i • e)).symm
      _ = ‖A.toEuclideanLin v‖ := by rw [hAv]
      _ ≤ ‖A‖ * ‖v‖ := norm_toEuclideanLin_le A v
      _ ≤ L₁ := by rw [hv_norm, mul_one]; exact hA_norm
  have hdrop : ∀ t < T,
      let x := grlmSeq F x₀ c m t
      let x' := grlmSeq F x₀ c m (t + 1)
      let g := Aᵀ.toEuclideanLin (F x)
      let lam := grlmReg F c x
      ‖g‖ ^ 2 / (L₁ ^ 2 + lam) ≤ ‖F x‖ ^ 2 - ‖F x'‖ ^ 2 := by
    intro t ht
    dsimp only
    set x := grlmSeq F x₀ c m t
    set x' := grlmSeq F x₀ c m (t + 1)
    set g := Aᵀ.toEuclideanLin (F x)
    set lam := grlmReg F c x
    have hg_pos : 0 < ‖g‖ := by
      have := hgt_eps t ht
      rw [hJ_const] at this
      exact hε.trans this
    have hlam_pos : 0 < lam := by
      have hne : lam ≠ 0 := mt (grlmReg_eq_zero_iff F hc_pos x).mp (by
        rw [hJ_const]
        exact norm_pos_iff.mp hg_pos)
      exact lt_of_le_of_ne (grlmReg_nonneg F c x) hne.symm
    have hs_eq : x' - x =
        -((gramMatrix A + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin g) := by
      simpa only [hJ_const] using grlmSeq_sub_eq F x₀ c m t
    have hFx' : F x' = F x + A.toEuclideanLin (x' - x) := hF_aff x x'
    let y := (U : Matrix (Fin d) (Fin d) ℝ)ᵀ.toEuclideanLin (F x)
    have hy_norm_sq : ‖F x‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
      have h := norm_transpose_orthogonalGroup_toEuclideanLin U (F x)
      rw [← h, EuclideanSpace.real_norm_sq_eq]
    have hUtU : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.mem_unitaryGroup_iff'.mp U.property)
    have hVtV : (V : Matrix (Fin d) (Fin d) ℝ)ᵀ * (V : Matrix (Fin d) (Fin d) ℝ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.mem_unitaryGroup_iff'.mp V.property)
    have hinv := inv_gramMatrix_add_smul_one_of_svd hA_svd hlam_pos
    rw [inv_diagonal_sq_add_smul_one σ hlam_pos] at hinv
    have hg_svd : g = (V : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
        ((Matrix.diagonal σ).toEuclideanLin y) := by
      have hAt : Aᵀ = (V : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
          (U : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        rw [hA_svd]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
      dsimp [g, y]
      rw [hAt, toEuclideanLin_mul_apply_eq, toEuclideanLin_mul_apply_eq]
    have hg_norm_sq : ‖g‖ ^ 2 = ∑ i : Fin d, σ i ^ 2 * (y i) ^ 2 := by
      rw [hg_svd, norm_orthogonalGroup_toEuclideanLin, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, mul_pow]
    have hAs : A.toEuclideanLin (x' - x) =
        -((U : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
          ((Matrix.diagonal (fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam))).toEuclideanLin y)) := by
      have hmat : A * ((V : Matrix (Fin d) (Fin d) ℝ) *
          Matrix.diagonal (fun i ↦ (σ i ^ 2 + lam)⁻¹) *
          (V : Matrix (Fin d) (Fin d) ℝ)ᵀ) *
          (V : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ =
          (U : Matrix (Fin d) (Fin d) ℝ) *
            Matrix.diagonal (fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam)) := by
        calc
          A * ((V : Matrix (Fin d) (Fin d) ℝ) *
              Matrix.diagonal (fun i ↦ (σ i ^ 2 + lam)⁻¹) *
              (V : Matrix (Fin d) (Fin d) ℝ)ᵀ) *
              (V : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ
            = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
                ((V : Matrix (Fin d) (Fin d) ℝ)ᵀ * (V : Matrix (Fin d) (Fin d) ℝ)) *
                Matrix.diagonal (fun i ↦ (σ i ^ 2 + lam)⁻¹) *
                ((V : Matrix (Fin d) (Fin d) ℝ)ᵀ * (V : Matrix (Fin d) (Fin d) ℝ)) *
                Matrix.diagonal σ := by
              rw [hA_svd]
              simp only [Matrix.mul_assoc]
          _ = (U : Matrix (Fin d) (Fin d) ℝ) *
                (Matrix.diagonal σ * Matrix.diagonal (fun i ↦ (σ i ^ 2 + lam)⁻¹) *
                  Matrix.diagonal σ) := by
              rw [hVtV]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = (U : Matrix (Fin d) (Fin d) ℝ) *
                Matrix.diagonal (fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam)) := by
              congr 1
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              congr 1
              funext i
              ring
      rw [hs_eq, map_neg, hinv, hg_svd]
      congr 1
      calc
        A.toEuclideanLin
            (((V : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ (σ i ^ 2 + lam)⁻¹) *
              (V : Matrix (Fin d) (Fin d) ℝ)ᵀ).toEuclideanLin
              ((V : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
                ((Matrix.diagonal σ).toEuclideanLin y)))
          = (A * ((V : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ (σ i ^ 2 + lam)⁻¹) *
              (V : Matrix (Fin d) (Fin d) ℝ)ᵀ) *
              (V : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ).toEuclideanLin y := by
            simp only [← toEuclideanLin_mul_apply_eq, Matrix.mul_assoc]
        _ = ((U : Matrix (Fin d) (Fin d) ℝ) *
              Matrix.diagonal (fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam))).toEuclideanLin y := by
            rw [hmat]
        _ = (U : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
              ((Matrix.diagonal (fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam))).toEuclideanLin y) :=
            toEuclideanLin_mul_apply_eq _ _ y
    have hUtFx' : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ.toEuclideanLin (F x') =
        (Matrix.diagonal (fun i ↦ lam / (σ i ^ 2 + lam))).toEuclideanLin y := by
      rw [hFx', map_add, hAs, map_neg]
      have hdiff : (Matrix.diagonal (fun i ↦ lam / (σ i ^ 2 + lam))).toEuclideanLin y =
          y - (Matrix.diagonal (fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam))).toEuclideanLin y := by
        ext i
        have hpos : σ i ^ 2 + lam ≠ 0 := by positivity
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
          PiLp.sub_apply, WithLp.ofLp_toLp]
        have h1 : lam / (σ i ^ 2 + lam) = 1 - σ i ^ 2 / (σ i ^ 2 + lam) := by
          field_simp [hpos]
          ring
        rw [h1]
        ring
      have hUtU_apply : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ.toEuclideanLin
          ((U : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
            ((Matrix.diagonal (fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam))).toEuclideanLin y)) =
          (Matrix.diagonal (fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam))).toEuclideanLin y := by
        rw [← toEuclideanLin_mul_apply_eq, hUtU,
          ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), map_one]
        rfl
      rw [hUtU_apply]
      change y - (Matrix.diagonal (fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam))).toEuclideanLin y =
        (Matrix.diagonal (fun i ↦ lam / (σ i ^ 2 + lam))).toEuclideanLin y
      exact hdiff.symm
    have hFx'_norm_sq : ‖F x'‖ ^ 2 = ∑ i : Fin d, (lam / (σ i ^ 2 + lam)) ^ 2 * (y i) ^ 2 := by
      have h := norm_transpose_orthogonalGroup_toEuclideanLin U (F x')
      rw [← h, hUtFx', EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, mul_pow]
    rw [hy_norm_sq, hFx'_norm_sq, ← Finset.sum_sub_distrib, hg_norm_sq, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpos : 0 < σ i ^ 2 + lam := by positivity
    have hL_pos : 0 < L₁ ^ 2 + lam := by positivity
    have hident : (y i) ^ 2 - (lam / (σ i ^ 2 + lam)) ^ 2 * (y i) ^ 2 =
        σ i ^ 2 * ((σ i ^ 2 + 2 * lam) / (σ i ^ 2 + lam) ^ 2) * (y i) ^ 2 := by
      field_simp [hpos.ne']
      ring
    have hfac : 1 / (L₁ ^ 2 + lam) ≤ (σ i ^ 2 + 2 * lam) / (σ i ^ 2 + lam) ^ 2 := by
      have h1 : 1 / (σ i ^ 2 + lam) ≤ (σ i ^ 2 + 2 * lam) / (σ i ^ 2 + lam) ^ 2 := by
        have : (σ i ^ 2 + lam) / (σ i ^ 2 + lam) ^ 2 = 1 / (σ i ^ 2 + lam) := by
          field_simp [hpos.ne']
        rw [← this]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      have h2 : 1 / (L₁ ^ 2 + lam) ≤ 1 / (σ i ^ 2 + lam) := by
        refine one_div_le_one_div_of_le hpos ?_
        have hsq : σ i ^ 2 ≤ L₁ ^ 2 := pow_le_pow_left₀ (hσ_nn i) (hσ_le i) 2
        linarith
      exact h2.trans h1
    rw [hident]
    calc
      σ i ^ 2 * (y i) ^ 2 / (L₁ ^ 2 + lam)
        = σ i ^ 2 * (1 / (L₁ ^ 2 + lam)) * (y i) ^ 2 := by ring
      _ ≤ σ i ^ 2 * ((σ i ^ 2 + 2 * lam) / (σ i ^ 2 + lam) ^ 2) * (y i) ^ 2 := by gcongr
  let I := Finset.range T
  let I₁ := I.filter (fun t ↦ grlmReg F c (grlmSeq F x₀ c m t) ≤ L₁ ^ 2)
  let I₂ := I.filter (fun t ↦ L₁ ^ 2 < grlmReg F c (grlmSeq F x₀ c m t))
  have hI_split : I = I₁ ∪ I₂ := by
    ext t
    simp only [I, I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ht
      rcases le_or_gt (grlmReg F c (grlmSeq F x₀ c m t)) (L₁ ^ 2) with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨ht, h⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hI_disj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [I₁, I₂, Finset.mem_filter] at ht1 ht2
    linarith
  have hstep_drop : ∀ t < T,
      (if grlmReg F c (grlmSeq F x₀ c m t) ≤ L₁ ^ 2 then ε ^ 2 / (2 * L₁ ^ 2)
        else L₁ ^ 6 / (2 * c ^ 2)) ≤
      ‖F (grlmSeq F x₀ c m t)‖ ^ 2 - ‖F (grlmSeq F x₀ c m (t + 1))‖ ^ 2 := by
    intro t ht
    have hd := hdrop t ht
    have hg_gt := hgt_eps t ht
    rw [hJ_const] at hg_gt
    set g := Aᵀ.toEuclideanLin (F (grlmSeq F x₀ c m t))
    set lam := grlmReg F c (grlmSeq F x₀ c m t)
    have hlam_nn : 0 ≤ lam := grlmReg_nonneg F c (grlmSeq F x₀ c m t)
    split_ifs with hlam_le
    · have h1 : ε ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ hε.le hg_gt.le 2
      have h2 : L₁ ^ 2 + lam ≤ 2 * L₁ ^ 2 := by linarith
      have hden_pos : 0 < L₁ ^ 2 + lam := by linarith [sq_pos_of_pos hL₁, hlam_nn]
      have h3 : ε ^ 2 / (2 * L₁ ^ 2) ≤ ‖g‖ ^ 2 / (L₁ ^ 2 + lam) :=
        div_le_div₀ (sq_nonneg _) h1 hden_pos h2
      exact h3.trans hd
    · have hlam_gt : L₁ ^ 2 < lam := lt_of_not_ge hlam_le
      have hlam_sq : lam ^ 2 = c * ‖g‖ := by
        simpa only [hJ_const] using grlmReg_sq F hc_pos.le (grlmSeq F x₀ c m t)
      have hg_eq : ‖g‖ = lam ^ 2 / c := by rw [hlam_sq, mul_div_cancel_left₀ _ hc_pos.ne']
      have h2 : L₁ ^ 2 + lam ≤ 2 * lam := by linarith
      have h3 : lam ^ 3 / (2 * c ^ 2) ≤ ‖g‖ ^ 2 / (L₁ ^ 2 + lam) := by
        have hpos_lam : 0 < lam := (sq_pos_of_pos hL₁).trans hlam_gt
        rw [hg_eq, div_pow, div_div]
        have heq : lam ^ 3 / (2 * c ^ 2) = (lam ^ 2) ^ 2 / (c ^ 2 * (2 * lam)) := by
          field_simp [hc_pos.ne', hpos_lam.ne']
        rw [heq]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left h2 (sq_nonneg c))
      have hpow : L₁ ^ 6 ≤ lam ^ 3 := by
        calc
          L₁ ^ 6 = (L₁ ^ 2) ^ 3 := by ring
          _ ≤ lam ^ 3 := pow_le_pow_left₀ (sq_nonneg L₁) hlam_gt.le 3
      exact (div_le_div_of_nonneg_right hpow (by positivity)).trans (h3.trans hd)
  have hsum_drop :
      (I₁.card : ℝ) * (ε ^ 2 / (2 * L₁ ^ 2)) + (I₂.card : ℝ) * (L₁ ^ 6 / (2 * c ^ 2)) ≤ Δ₀ := by
    have htele :
        ∑ t ∈ Finset.range T,
            (‖F (grlmSeq F x₀ c m t)‖ ^ 2 - ‖F (grlmSeq F x₀ c m (t + 1))‖ ^ 2) =
          Δ₀ - ‖F (grlmSeq F x₀ c m T)‖ ^ 2 := by
      simpa [Δ₀] using (Finset.sum_range_sub' (fun t ↦ ‖F (grlmSeq F x₀ c m t)‖ ^ 2) T)
    have hsum1 :
        ∑ t ∈ I,
            (if grlmReg F c (grlmSeq F x₀ c m t) ≤ L₁ ^ 2 then ε ^ 2 / (2 * L₁ ^ 2)
              else L₁ ^ 6 / (2 * c ^ 2)) ≤
          Δ₀ := by
      have hle := Finset.sum_le_sum fun t ht ↦ hstep_drop t (Finset.mem_range.mp ht)
      have hnn : 0 ≤ ‖F (grlmSeq F x₀ c m T)‖ ^ 2 := sq_nonneg _
      linarith [htele]
    have hsum2 :
        ∑ t ∈ I,
            (if grlmReg F c (grlmSeq F x₀ c m t) ≤ L₁ ^ 2 then ε ^ 2 / (2 * L₁ ^ 2)
              else L₁ ^ 6 / (2 * c ^ 2)) =
          (I₁.card : ℝ) * (ε ^ 2 / (2 * L₁ ^ 2)) + (I₂.card : ℝ) * (L₁ ^ 6 / (2 * c ^ 2)) := by
      rw [hI_split, Finset.sum_union hI_disj]
      have h1 : ∑ t ∈ I₁,
            (if grlmReg F c (grlmSeq F x₀ c m t) ≤ L₁ ^ 2 then ε ^ 2 / (2 * L₁ ^ 2)
              else L₁ ^ 6 / (2 * c ^ 2)) =
          (I₁.card : ℝ) * (ε ^ 2 / (2 * L₁ ^ 2)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        exact ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_filter.mp ht).2 hn
      have h2 : ∑ t ∈ I₂,
            (if grlmReg F c (grlmSeq F x₀ c m t) ≤ L₁ ^ 2 then ε ^ 2 / (2 * L₁ ^ 2)
              else L₁ ^ 6 / (2 * c ^ 2)) =
          (I₂.card : ℝ) * (L₁ ^ 6 / (2 * c ^ 2)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        exact ite_eq_right_iff.mpr fun hle ↦ absurd (Finset.mem_filter.mp ht).2 (not_lt.mpr hle)
      rw [h1, h2]
    linarith
  have hI₁_card : (I₁.card : ℝ) ≤ 2 * Δ₀ * L₁ ^ 2 / ε ^ 2 := by
    have hnn : 0 ≤ (I₂.card : ℝ) * (L₁ ^ 6 / (2 * c ^ 2)) :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    have h1 : (I₁.card : ℝ) * (ε ^ 2 / (2 * L₁ ^ 2)) ≤ Δ₀ := by linarith
    have h2 : (I₁.card : ℝ) ≤ Δ₀ / (ε ^ 2 / (2 * L₁ ^ 2)) :=
      (le_div_iff₀ (by positivity : 0 < ε ^ 2 / (2 * L₁ ^ 2))).mpr h1
    refine h2.trans_eq ?_
    field_simp [hε.ne', hL₁.ne']
  have hI₂_card : (I₂.card : ℝ) ≤ 2 * Δ₀ * c ^ 2 / L₁ ^ 6 := by
    have hnn : 0 ≤ (I₁.card : ℝ) * (ε ^ 2 / (2 * L₁ ^ 2)) :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    have h1 : (I₂.card : ℝ) * (L₁ ^ 6 / (2 * c ^ 2)) ≤ Δ₀ := by linarith
    have h2 : (I₂.card : ℝ) ≤ Δ₀ / (L₁ ^ 6 / (2 * c ^ 2)) :=
      (le_div_iff₀ (by positivity : 0 < L₁ ^ 6 / (2 * c ^ 2))).mpr h1
    refine h2.trans_eq ?_
    field_simp [hc_pos.ne', hL₁.ne']
  have hcard_eq : I₁.card + I₂.card = T := by
    have h := Finset.card_union_of_disjoint hI_disj
    rw [← hI_split, Finset.card_range] at h
    exact h.symm
  have hT_le : (T : ℝ) ≤ 2 * Δ₀ * c ^ 2 / L₁ ^ 6 + 2 * Δ₀ * L₁ ^ 2 / ε ^ 2 := by
    have hcast : (T : ℝ) = (I₁.card : ℝ) + (I₂.card : ℝ) := by exact_mod_cast hcard_eq.symm
    linarith
  have hT_gt : 2 * Δ₀ * c ^ 2 / L₁ ^ 6 + 2 * Δ₀ * L₁ ^ 2 / ε ^ 2 < (T : ℝ) := by
    have h1 : 2 * Δ₀ * c ^ 2 / L₁ ^ 6 + 2 * Δ₀ * L₁ ^ 2 / ε ^ 2 ≤
        (Nat.ceil (2 * Δ₀ * c ^ 2 / L₁ ^ 6 + 2 * Δ₀ * L₁ ^ 2 / ε ^ 2) : ℝ) :=
      Nat.le_ceil _
    have hT_cast : (T : ℝ) =
        (Nat.ceil (2 * Δ₀ * c ^ 2 / L₁ ^ 6 + 2 * Δ₀ * L₁ ^ 2 / ε ^ 2) : ℝ) + 1 := by
      dsimp [T]
      push_cast
      ring
    linarith
  linarith

/-- Helper comparing `ε ^ (-2 : ℝ)` against `m ^ 2 + m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)` for
`1 ≤ m` and `0 < ε`. -/
private lemma rpow_neg_two_le_sum {m : ℝ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ε ^ (-2 : ℝ) ≤ m ^ 2 + m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  rcases le_or_gt m ε⁻¹ with hle | hgt
  · have hm_neg : ε ^ (1 / 2 : ℝ) ≤ m ^ (-1 / 2 : ℝ) := by
      have hm12 : m ^ (-1 / 2 : ℝ) = (m ^ (1 / 2 : ℝ))⁻¹ := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hm_pos.le]
      have hε12 : ε ^ (1 / 2 : ℝ) = ((ε⁻¹) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [Real.inv_rpow hε.le, inv_inv]
      rw [hm12, hε12]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _)
        (Real.rpow_le_rpow hm_pos.le hle (by norm_num))
    have hmul := mul_le_mul_of_nonneg_right hm_neg (Real.rpow_nonneg hε.le (-5 / 2 : ℝ))
    have hexp : ε ^ (1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) = ε ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hε]
      norm_num
    rw [hexp] at hmul
    exact hmul.trans (le_add_of_nonneg_left (sq_nonneg m))
  · have hεm : ε⁻¹ ≤ m := hgt.le
    have hsq : (ε⁻¹) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hεm 2
    have hε_eq : ε ^ (-2 : ℝ) = (ε⁻¹) ^ 2 := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hε.le, Real.rpow_natCast, inv_pow]
    rw [hε_eq]
    have hrhs_nn : 0 ≤ m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) := by positivity
    linarith

end GlobalComplexity

/-- Dimension-uniform global convergence bound for GRLM: for fixed smoothness constants
`L₁, L₂ ≥ 0`, cubic-growth constant `M > 0`, and initial residual cap `Δ₀ ≥ 0`, there exists a
single constant `C > 0` independent of dimension `d`, map `F`, initial point `x₀` (with
`‖F x₀‖² ≤ Δ₀`), period `m ≥ 1`, and tolerance `ε > 0` such that GRLM with
`c = max (4 * L₁ * L₂ * m) M` reaches an `ε`-stationary point within
`T ≤ C * (m² + m^(-1/2) ε^(-5/2))` iterations. -/
theorem grlmSeq_global_convergence_uniform
    {L₁ L₂ M Δ₀ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hM : 0 < M) (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C > 0, ∀ (d : ℕ) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (x₀ : EuclideanSpace ℝ (Fin d)),
      HasBoundedLipJacobian F L₁ L₂ → HasCubicGrowth F M → ‖F x₀‖ ^ 2 ≤ Δ₀ →
      ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
        let c := max (4 * L₁ * L₂ * m) M
        ∃ T : ℕ, 0 < T ∧
          (T : ℝ) ≤ C * ((m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ∧
          ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c m t) := by
  rcases eq_or_lt_of_le hL₁ with hL₁0 | hL₁_pos
  · refine ⟨1, one_pos, fun d F x₀ hF _ _ m ε hm hε ↦ ?_⟩
    dsimp only
    have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hterm_nn : 0 ≤ (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) := by positivity
    refine ⟨1, one_pos, by nlinarith, 0, one_pos, ?_⟩
    have hJ0 : jacobian F x₀ = 0 := by
      have hnorm : ‖jacobian F x₀‖ ≤ 0 := by simpa [hL₁0] using hF.norm_jacobian_le x₀
      exact norm_le_zero_iff.mp hnorm
    rw [isEpsStationary_iff, grlmSeq_zero, hJ0, Matrix.transpose_zero, map_zero,
      LinearMap.zero_apply, norm_zero]
    exact hε.le
  · rcases eq_or_lt_of_le hL₂ with hL₂0 | hL₂_pos
    · let C := 2 * Δ₀ * M ^ 2 / L₁ ^ 6 + 2 * Δ₀ * L₁ ^ 2 + 2
      refine ⟨C, by positivity, fun d F x₀ hF hM_F hinit m ε hm hε ↦ ?_⟩
      dsimp only
      have hF_zero : HasBoundedLipJacobian F L₁ 0 := by simpa [hL₂0] using hF
      have hc_eq : max (4 * L₁ * L₂ * (m : ℝ)) M = M := by
        rw [← hL₂0]
        simp [hM.le]
      have haff := grlmSeq_affine_global_complexity hF_zero hM_F hL₁_pos hε x₀ m
      dsimp only at haff
      have hc0_eq : max (4 * L₁ * 0 * (m : ℝ)) M = M := by simp [hM.le]
      rw [hc0_eq] at haff
      set ΔF := ‖F x₀‖ ^ 2
      set T := Nat.ceil (2 * ΔF * M ^ 2 / L₁ ^ 6 + 2 * ΔF * L₁ ^ 2 / ε ^ 2) + 1
      obtain ⟨hT_pos, t, hlt, hstat⟩ := haff
      refine ⟨T, hT_pos, ?_, t, hlt, ?_⟩
      · have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
        have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        have hrpow := rpow_neg_two_le_sum hm_ge hε
        have hceil : (T : ℝ) ≤ 2 * ΔF * M ^ 2 / L₁ ^ 6 + 2 * ΔF * L₁ ^ 2 / ε ^ 2 + 2 := by
          have h1 : (Nat.ceil (2 * ΔF * M ^ 2 / L₁ ^ 6 + 2 * ΔF * L₁ ^ 2 / ε ^ 2) : ℝ) <
              2 * ΔF * M ^ 2 / L₁ ^ 6 + 2 * ΔF * L₁ ^ 2 / ε ^ 2 + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          have hT_cast : (T : ℝ) =
              (Nat.ceil (2 * ΔF * M ^ 2 / L₁ ^ 6 + 2 * ΔF * L₁ ^ 2 / ε ^ 2) : ℝ) + 1 := by
            push_cast [T]
            ring
          linarith
        have hmono1 : 2 * ΔF * M ^ 2 / L₁ ^ 6 ≤ 2 * Δ₀ * M ^ 2 / L₁ ^ 6 := by gcongr
        have hmono2 : 2 * ΔF * L₁ ^ 2 / ε ^ 2 ≤ 2 * Δ₀ * L₁ ^ 2 / ε ^ 2 := by gcongr
        have hε_inv : (1 / ε ^ 2 : ℝ) = ε ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hε.le, Real.rpow_natCast,
            one_div]
        have hε_eq : 2 * Δ₀ * L₁ ^ 2 / ε ^ 2 = (2 * Δ₀ * L₁ ^ 2) * ε ^ (-2 : ℝ) := by
          rw [div_eq_mul_one_div, hε_inv]
        set B := (m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)
        have hB1 : 1 ≤ B := by
          have hnn : 0 ≤ (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) := by positivity
          dsimp [B]
          linarith
        have hB2 : ε ^ (-2 : ℝ) ≤ B := hrpow
        have h1 : 2 * Δ₀ * M ^ 2 / L₁ ^ 6 + 2 ≤ (2 * Δ₀ * M ^ 2 / L₁ ^ 6 + 2) * B :=
          le_mul_of_one_le_right (by positivity) hB1
        have h2 : (2 * Δ₀ * L₁ ^ 2) * ε ^ (-2 : ℝ) ≤ (2 * Δ₀ * L₁ ^ 2) * B :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
        have hsum : (2 * Δ₀ * M ^ 2 / L₁ ^ 6 + 2) * B + (2 * Δ₀ * L₁ ^ 2) * B = C * B := by
          dsimp [C]
          ring
        linarith
      · simpa only [hc_eq] using hstat
    · let K₀ := max (4 * L₁ * L₂) M
      let C := 24 * Δ₀ * K₀ ^ 2 / L₁ ^ 6 +
        24 * Δ₀ * L₁ ^ 4 / (4 * L₁ * L₂) ^ (1 / 2 : ℝ) + 2
      have hK₀_pos : 0 < K₀ := hM.trans_le (le_max_right _ _)
      have h4L_pos : 0 < 4 * L₁ * L₂ := by positivity
      refine ⟨C, by positivity, fun d F x₀ hF hM_F hinit m ε hm hε ↦ ?_⟩
      dsimp only
      set c := max (4 * L₁ * L₂ * (m : ℝ)) M
      set ΔF := ‖F x₀‖ ^ 2
      have hexp := grlmSeq_explicit_global_complexity hF hM_F hL₁_pos hε x₀ hm (le_rfl : c ≤ c)
      dsimp only at hexp
      have hΔF_eq : ‖F x₀‖ ^ 2 = ΔF := rfl
      rw [hΔF_eq] at hexp
      obtain ⟨hT_pos, t, ht_lt, hstat⟩ := hexp
      refine ⟨_, hT_pos, ?_, t, ht_lt, hstat⟩
      have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have hc_le : c ≤ K₀ * (m : ℝ) := by
        refine max_le ?_ ?_
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hm_pos.le
        · calc
            M ≤ K₀ := le_max_right _ _
            _ ≤ K₀ * (m : ℝ) := le_mul_of_one_le_right hK₀_pos.le hm_ge
      have hc_ge : 4 * L₁ * L₂ * (m : ℝ) ≤ c := le_max_left _ _
      have hc_pos : 0 < c := hM.trans_le (le_max_right _ _)
      have hmono1 : 24 * ΔF * c ^ 2 / L₁ ^ 6 ≤ 24 * Δ₀ * c ^ 2 / L₁ ^ 6 := by gcongr
      have hmono2 : 24 * ΔF * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) ≤
          24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) := by gcongr
      have hterm1 : 24 * Δ₀ * c ^ 2 / L₁ ^ 6 ≤ (24 * Δ₀ * K₀ ^ 2 / L₁ ^ 6) * (m : ℝ) ^ 2 := by
        have hcsq : c ^ 2 ≤ (K₀ * (m : ℝ)) ^ 2 := pow_le_pow_left₀ hc_pos.le hc_le 2
        calc
          24 * Δ₀ * c ^ 2 / L₁ ^ 6
            ≤ 24 * Δ₀ * (K₀ * (m : ℝ)) ^ 2 / L₁ ^ 6 := by gcongr
          _ = (24 * Δ₀ * K₀ ^ 2 / L₁ ^ 6) * (m : ℝ) ^ 2 := by ring
      have hc_rpow : (4 * L₁ * L₂) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) ≤ c ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow h4L_pos.le hm_pos.le]
        exact Real.rpow_le_rpow (by positivity) hc_ge (by norm_num)
      have hterm2 : 24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) ≤
          (24 * Δ₀ * L₁ ^ 4 / (4 * L₁ * L₂) ^ (1 / 2 : ℝ)) *
            ((m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
        have hden_pos :
            0 < (4 * L₁ * L₂) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ) := by
          positivity
        have h1 : 24 * Δ₀ * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) ≤
            24 * Δ₀ * L₁ ^ 4 /
              ((4 * L₁ * L₂) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) := by
          refine div_le_div_of_nonneg_left (by positivity) hden_pos ?_
          exact mul_le_mul_of_nonneg_right hc_rpow (Real.rpow_nonneg hε.le _)
        refine h1.trans_eq ?_
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hm_pos.le,
          show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg hε.le]
        ring
      have hceil_le :
          ((max 1 (Nat.ceil (24 * ΔF * c ^ 2 / L₁ ^ 6 +
              24 * ΔF * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)))) : ℕ) : ℝ) ≤
            24 * ΔF * c ^ 2 / L₁ ^ 6 +
              24 * ΔF * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) + 2 := by
        set N := Nat.ceil (24 * ΔF * c ^ 2 / L₁ ^ 6 +
            24 * ΔF * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)))
        rcases le_total 1 N with h1N | hN1
        · rw [max_eq_right h1N]
          have hlt := Nat.ceil_lt_add_one (a := 24 * ΔF * c ^ 2 / L₁ ^ 6 +
              24 * ΔF * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ))) (by positivity)
          linarith
        · rw [max_eq_left hN1, Nat.cast_one]
          have hnn : 0 ≤ 24 * ΔF * c ^ 2 / L₁ ^ 6 +
              24 * ΔF * L₁ ^ 4 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)) := by positivity
          linarith
      have h2_le : (2 : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by linarith
      have hB_nn1 : 0 ≤ (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) := by positivity
      have hB_nn2 : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
      have hC_step1 : (24 * Δ₀ * K₀ ^ 2 / L₁ ^ 6) * (m : ℝ) ^ 2 +
          (24 * Δ₀ * L₁ ^ 4 / (4 * L₁ * L₂) ^ (1 / 2 : ℝ)) *
            ((m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) + 2 * (m : ℝ) ^ 2 ≤
          C * ((m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
        have hA : 24 * Δ₀ * K₀ ^ 2 / L₁ ^ 6 + 2 ≤ C := by
          dsimp [C]
          linarith [show 0 ≤ 24 * Δ₀ * L₁ ^ 4 / (4 * L₁ * L₂) ^ (1 / 2 : ℝ) by positivity]
        have hB : 24 * Δ₀ * L₁ ^ 4 / (4 * L₁ * L₂) ^ (1 / 2 : ℝ) ≤ C := by
          dsimp [C]
          linarith [show 0 ≤ 24 * Δ₀ * K₀ ^ 2 / L₁ ^ 6 by positivity]
        have h1 : (24 * Δ₀ * K₀ ^ 2 / L₁ ^ 6 + 2) * (m : ℝ) ^ 2 ≤ C * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hA hB_nn2
        have h2 : (24 * Δ₀ * L₁ ^ 4 / (4 * L₁ * L₂) ^ (1 / 2 : ℝ)) *
            ((m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ≤
            C * ((m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hB hB_nn1
        linarith
      linarith

section GlobalComplexityCorollaries

variable {d : ℕ}

/-- **Global Convergence Theorem for GRLM**: under bounded Lipschitz
Jacobian and cubic growth assumptions, there exists a constant `C > 0` (independent of `m` and
`ε`) such that for all `m ≥ 1` and `ε > 0`, running GRLM with `c = max (4 * L₁ * L₂ * m) M` finds
an `ε`-stationary point within `T ≤ C * (m² + m^(-1/2) ε^(-5/2))` iterations. -/
theorem grlmSeq_global_convergence
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C > 0, ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
      let c := max (4 * L₁ * L₂ * m) M
      ∃ T : ℕ, 0 < T ∧
        (T : ℝ) ≤ C * ((m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ∧
        ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c m t) := by
  obtain ⟨C, hC_pos, hconv⟩ :=
    grlmSeq_global_convergence_uniform hF.L₁_nonneg hF.L₂_nonneg hM.M_pos (sq_nonneg ‖F x₀‖)
  exact ⟨C, hC_pos, hconv d x₀ hF hM le_rfl⟩

/-- Minimum-gradient phrasing of `grlmSeq_global_convergence`:
`min_{0 ≤ t < T} ‖J(x_t)ᵀ F(x_t)‖ ≤ ε`. -/
theorem grlmSeq_global_convergence_min
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C > 0, ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
      let c := max (4 * L₁ * L₂ * m) M
      ∃ T : ℕ, ∃ hT : 0 < T,
        (T : ℝ) ≤ C * ((m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ∧
        ((Finset.range T).image fun t ↦
            ‖(jacobian F (grlmSeq F x₀ c m t))ᵀ.toEuclideanLin
              (F (grlmSeq F x₀ c m t))‖).min'
          (Finset.Nonempty.image (Finset.nonempty_range_iff.mpr hT.ne') _) ≤ ε := by
  obtain ⟨C, hC_pos, hconv⟩ := grlmSeq_global_convergence hF hM x₀
  refine ⟨C, hC_pos, fun m ε hm hε ↦ ?_⟩
  obtain ⟨T, hT, hT_le, t, ht_lt, hstat⟩ := hconv m ε hm hε
  refine ⟨T, hT, hT_le, ?_⟩
  have hmem : ‖(jacobian F (grlmSeq F x₀ (max (4 * L₁ * L₂ * m) M) m t))ᵀ.toEuclideanLin
      (F (grlmSeq F x₀ (max (4 * L₁ * L₂ * m) M) m t))‖ ∈
      (Finset.range T).image fun s ↦
        ‖(jacobian F (grlmSeq F x₀ (max (4 * L₁ * L₂ * m) M) m s))ᵀ.toEuclideanLin
          (F (grlmSeq F x₀ (max (4 * L₁ * L₂ * m) M) m s))‖ :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht_lt)
  exact (Finset.min'_le _ _ hmem).trans ((isEpsStationary_iff _ _ _).mp hstat)

/-- Specialization of `grlmSeq_global_convergence` to `m = 1`:
improved `O(ε^(-2.5))` iteration complexity without logarithmic factors. -/
theorem grlmSeq_m_one_global_convergence
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε →
      let c := max (4 * L₁ * L₂) M
      ∃ T : ℕ, 0 < T ∧ (T : ℝ) ≤ C * (1 + ε ^ (-5 / 2 : ℝ)) ∧
        ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c 1 t) := by
  obtain ⟨C, hC_pos, hconv⟩ := grlmSeq_global_convergence hF hM x₀
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  have hc_eq : max (4 * L₁ * L₂ * ((1 : ℕ) : ℝ)) M = max (4 * L₁ * L₂) M := by simp
  obtain ⟨T, hT_pos, hT_le, t, ht_lt, hstat⟩ := hconv 1 ε Nat.one_pos hε
  have hT_le' : (T : ℝ) ≤ C * (1 + ε ^ (-5 / 2 : ℝ)) := by
    simpa [Real.one_rpow] using hT_le
  exact ⟨T, hT_pos, hT_le', t, ht_lt, by simpa only [hc_eq] using hstat⟩

/-- Standard regularized Levenberg--Marquardt (`m = 1`) global iteration complexity
`O(ε^(-2.5))` without logarithmic factors. -/
theorem standardLmSeq_global_convergence
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ M : ℝ}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hM : HasCubicGrowth F M)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε →
      let c := max (4 * L₁ * L₂) M
      ∃ T : ℕ, 0 < T ∧ (T : ℝ) ≤ C * (1 + ε ^ (-5 / 2 : ℝ)) ∧
        ∃ t < T, IsEpsStationary F ε (standardLmSeq F x₀ c t) := by
  obtain ⟨C, hC_pos, hconv⟩ := grlmSeq_m_one_global_convergence hF hM x₀
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT_pos, hT_le, t, ht_lt, hstat⟩ := hconv ε hε
  refine ⟨T, hT_pos, hT_le, t, ht_lt, ?_⟩
  rwa [← grlmSeq_one_eq_standardLmSeq]

end GlobalComplexityCorollaries

end Papers.arxiv_2412_08561
