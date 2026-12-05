module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Héctor A. Chang-Lara, "A Visual Approach to
   the Regularity Theory for Fully Nonlinear Elliptic Equations", arXiv:2401.14638 (v2),
   https://arxiv.org/abs/2401.14638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2401_14638.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2401_14638.HigherOrder
import Papers.arxiv_2401_14638.MeanValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Section 2 (Part 4): Gradient Interpolation and Higher-Order Estimates for `p = ⊤`

This module formalizes the gradient interpolation lemma and the `ℝ≥0∞` extension of the higher-order
Laplacian estimate from Section 2 of Héctor A. Chang-Lara, *A Visual Approach to the Regularity
Theory for Fully Nonlinear Elliptic Equations* (`arXiv:2401.14638v2`), proved under standard Lean
axioms:

- `gradient_interpolation_sup` and `gradient_interpolation` (Lemma 2.3, `lem:inter`): gradient
  interpolation on `B_{1/2}` controlling `‖Du‖_{L^∞(B_{1/2})}` by
  `C osc_{B_1} u + δ^α [Du]_{C^{0,α}(B_1)}` for every `α > 0` and `δ ∈ (0, 1 / 2)` (strictly
  generalizing the `α ∈ (0, 1]` hypothesis stated in the paper, since only `0 < α` is used).
- `interior_higher_order_laplacian_ennreal` (Corollary 2.11, `cor:high_ord_est`): extension of
  `interior_higher_order_laplacian` to all exponents `p : ℝ≥0∞` with `1 ≤ p` and `n / 2 < p`,
  including `p = ⊤`.
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal Topology ContDiff
open MeasureTheory Metric Set Filter Topology InnerProductSpace Laplacian

section GradientInterpolation

/-! ### Lemma 2.3: Gradient Interpolation on `B_{1/2}` -/

/-- Pointwise supremum form of Lemma 2.3 (`lem:inter`, `main.tex:153-158`): for every `α > 0` and
`δ ∈ (0, 1 / 2)`, there exists `C ≥ 1` such that every `C¹` function `u` on `B_1` satisfies
`\sup_{B_{1/2}} |Du| ≤ C \mathrm{osc}_{B_1} u + δ^α [Du]_{C^{0,α}(B_1)}`. Note that `α > 0`
suffices without requiring `α ≤ 1`. -/
theorem gradient_interpolation_sup {n : ℕ} {α δ : ℝ} (hα0 : 0 < α)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 u (ball 0 1) →
      (⨆ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ENNReal.ofReal ‖gradient u x‖) ≤
        ENNReal.ofReal C * osc u (ball 0 1) +
          ENNReal.ofReal (δ ^ α) * holderSeminorm (gradient u) α (ball 0 1) := by
  set C : ℝ := max 1 (2 / δ)
  refine ⟨C, le_max_left _ _, fun u hu => ?_⟩
  refine iSup₂_le fun x₀ hx₀ => ?_
  have hcb_sub : closedBall x₀ δ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball_zero_iff] at hx₀ ⊢
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < δ + 1 / 2 := add_lt_add_of_le_of_lt hy hx₀
      _ < 1 / 2 + 1 / 2 := by linarith
      _ = 1 := add_halves 1
  have hx₀_ball : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ball_subset_ball (by norm_num) hx₀
  have hcont : ContinuousOn u (closedBall x₀ δ) := hu.continuousOn.mono hcb_sub
  have hdiff : DifferentiableOn ℝ u (ball x₀ δ) :=
    (hu.differentiableOn (by decide)).mono (ball_subset_closedBall.trans hcb_sub)
  obtain ⟨y₀, hy₀_ball, hrolle⟩ := paraboloid_rolle_interpolation hδ0 hcont hdiff
  have hy₀_unit : y₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    hcb_sub (ball_subset_closedBall hy₀_ball)
  have hterm1 : ENNReal.ofReal ‖gradient u y₀‖ ≤ ENNReal.ofReal C * osc u (ball 0 1) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    calc ENNReal.ofReal ‖fderiv ℝ u y₀‖
        ≤ ENNReal.ofReal (2 / δ) * osc u (closedBall x₀ δ) := hrolle
      _ ≤ ENNReal.ofReal C * osc u (ball 0 1) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (osc_mono u hcb_sub)
  have hterm2 : ENNReal.ofReal ‖gradient u x₀ - gradient u y₀‖ ≤
      ENNReal.ofReal (δ ^ α) * holderSeminorm (gradient u) α (ball 0 1) := by
    by_cases hxy : x₀ = y₀
    · subst hxy; simp
    have hdist_pos : 0 < ‖x₀ - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hdist_lt : ‖x₀ - y₀‖ < δ := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy₀_ball
      exact hy₀_ball
    have hpow_le : ‖x₀ - y₀‖ ^ α ≤ δ ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) hdist_lt.le hα0.le
    calc ENNReal.ofReal ‖gradient u x₀ - gradient u y₀‖
        = ENNReal.ofReal (‖x₀ - y₀‖ ^ α) *
            ENNReal.ofReal (‖gradient u x₀ - gradient u y₀‖ / ‖x₀ - y₀‖ ^ α) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hdist_pos α).ne']
      _ ≤ ENNReal.ofReal (δ ^ α) * holderSeminorm (gradient u) α (ball 0 1) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hpow_le)
            (ofReal_norm_sub_div_le_holderSeminorm hy₀_unit hx₀_ball)
  have htri : ENNReal.ofReal ‖gradient u x₀‖ ≤
      ENNReal.ofReal ‖gradient u y₀‖ + ENNReal.ofReal ‖gradient u x₀ - gradient u y₀‖ := by
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : gradient u x₀ = gradient u y₀ + (gradient u x₀ - gradient u y₀) := by abel
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  exact htri.trans (add_le_add hterm1 hterm2)

/-- **Lemma 2.3 (`lem:inter`, Gradient Interpolation)**: for every `α > 0` and `δ ∈ (0, 1 / 2)`,
there exists `C ≥ 1` such that every `C¹` function `u` on `B_1` satisfies
`‖Du‖_{L^∞(B_{1/2})} ≤ C \mathrm{osc}_{B_1} u + δ^α [Du]_{C^{0,α}(B_1)}`. Note that the
interpolation argument uses only `0 < α`, so the redundant `α ≤ 1` bound from the paper is omitted
(strictly generalizing the statement). -/
theorem gradient_interpolation {n : ℕ} {α δ : ℝ} (hα0 : 0 < α)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 u (ball 0 1) →
      eLpNorm (gradient u) ⊤ (volume.restrict (ball 0 (1 / 2))) ≤
        ENNReal.ofReal C * osc u (ball 0 1) +
          ENNReal.ofReal (δ ^ α) * holderSeminorm (gradient u) α (ball 0 1) := by
  obtain ⟨C, hC1, hsup⟩ := gradient_interpolation_sup (n := n) hα0 hδ0 hδ1
  refine ⟨C, hC1, fun u hu => ?_⟩
  set B : ℝ≥0∞ := ENNReal.ofReal C * osc u (ball 0 1) +
    ENNReal.ofReal (δ ^ α) * holderSeminorm (gradient u) α (ball 0 1)
  have hmeas : AEStronglyMeasurable (gradient u) (volume.restrict (ball 0 (1 / 2))) :=
    (TauCeti.measurable_gradient u).aestronglyMeasurable
  have hae : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))),
      ‖gradient u x‖ₑ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [← ofReal_norm]
    exact (le_iSup₂_of_le x hx le_rfl).trans (hsup u hu)
  have hlp := eLpNorm_le_of_ae_eNorm_bound (p := ⊤) hmeas hae
  simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, smul_eq_mul, mul_one] using hlp

end GradientInterpolation

section HigherOrderENNReal

/-! ### Corollary 2.11: Higher-Order Laplacian Estimates for `p ∈ [1, ∞] ∩ (n / 2, ∞]` -/

variable {n : ℕ}

private lemma top_q_bounds (n : ℕ) :
    1 ≤ (n : ℝ) + 1 ∧ 0 < (n : ℝ) + 1 ∧ (n : ℝ) / 2 < (n : ℝ) + 1 :=
  ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],
    by linarith [Nat.cast_nonneg (α := ℝ) n],
    by linarith [Nat.cast_nonneg (α := ℝ) n]⟩

private noncomputable def topUnitBallScale (n : ℕ) : ℝ :=
  max 1 ((volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / ((n : ℝ) + 1)))

private lemma one_le_topUnitBallScale (n : ℕ) : 1 ≤ topUnitBallScale n :=
  le_max_left _ _

private lemma mul_add_le_mul_of_one_le {C₀ K : ℝ} (hC₀ : 0 ≤ C₀) (hK : 1 ≤ K)
    {A B B' : ℝ≥0∞} (hB : B ≤ ENNReal.ofReal K * B') :
    ENNReal.ofReal C₀ * (A + B) ≤ ENNReal.ofReal (C₀ * K) * (A + B') := by
  have hK_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hK
  calc ENNReal.ofReal C₀ * (A + B)
      ≤ ENNReal.ofReal C₀ * (A + ENNReal.ofReal K * B') := by gcongr
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal K * (A + B')) := by
        gcongr
        rw [mul_add]
        refine add_le_add ?_ le_rfl
        calc A = 1 * A := (one_mul A).symm
          _ ≤ ENNReal.ofReal K * A := mul_le_mul_of_nonneg_right hK_enn zero_le
    _ = ENNReal.ofReal (C₀ * K) * (A + B') := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀]

private lemma eLpNorm_ofReal_le_top_mul_ball {q : ℝ} (hq : 0 < q)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    eLpNorm g (ENNReal.ofReal q) (volume.restrict (ball x₀ s)) ≤
      eLpNorm g ⊤ (volume.restrict (ball x₀ s)) *
        ENNReal.ofReal (s ^ ((n : ℝ) / q) *
          (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / q)) := by
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := g) (μ := volume.restrict (ball x₀ s))
    (le_top : ENNReal.ofReal q ≤ ⊤) (ENNReal.ofReal_pos.2 hq)
  simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_top, div_zero, sub_zero] at hcmp
  have hvol1 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measureReal_ball_pos volume 0 zero_lt_one
  have hvol : (volume (ball x₀ s)) ^ (1 / q) =
      ENNReal.ofReal (s ^ ((n : ℝ) / q) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / q)) := by
    have hvol_eq : volume (ball x₀ s) =
        ENNReal.ofReal (s ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
      rw [← volume_real_ball_eq_pow_mul x₀ hs, measureReal_def,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    rw [hvol_eq, ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hs n) hvol1)]
    congr 1
    rw [Real.mul_rpow (pow_nonneg hs.le n) hvol1.le,
      ← Real.rpow_natCast s n, ← Real.rpow_mul hs.le, mul_one_div]
  rwa [hvol] at hcmp

private lemma toReal_p_bounds {p : ℝ≥0∞}
    (hp_top : p ≠ ⊤) (hp1 : 1 ≤ p) (hpn : (n : ℝ≥0∞) / 2 < p) :
    1 ≤ p.toReal ∧ (n : ℝ) / 2 < p.toReal := by
  refine ⟨?_, ?_⟩
  · simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
  · have h := ENNReal.toReal_strict_mono hp_top hpn
    simpa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] using h

private lemma weightedLpNorm_succ_le_weightedLpNormENN_top
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    weightedLpNorm g ((n : ℝ) + 1) ((k : ℝ) + 2 - (n : ℝ) / ((n : ℝ) + 1)) Ω ≤
      ENNReal.ofReal (topUnitBallScale n) *
        weightedLpNormENN g ⊤ ((k : ℝ) + 2) Ω := by
  obtain ⟨_, hq0, _⟩ := top_q_bounds n
  set q : ℝ := (n : ℝ) + 1
  set V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  set K : ℝ := topUnitBallScale n
  have hK_nn : 0 ≤ K := le_trans zero_le_one (one_le_topUnitBallScale n)
  rw [weightedLpNorm_def]
  refine iSup_le fun x₀ => iSup_le fun r => iSup_le fun hr => iSup_le fun hsub => ?_
  have hs : 0 < r / 2 := half_pos hr
  have hlp := eLpNorm_ofReal_le_top_mul_ball (n := n) hq0 g x₀ hs
  have hpow_le : (r / 2) ^ ((n : ℝ) / q) ≤ r ^ ((n : ℝ) / q) :=
    Real.rpow_le_rpow hs.le (by linarith) (by positivity)
  have hvol_le : (r / 2) ^ ((n : ℝ) / q) * V₁ ^ (1 / q) ≤ r ^ ((n : ℝ) / q) * K :=
    mul_le_mul hpow_le (le_max_right _ _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg hr.le _)
  have hr_exp : r ^ ((k : ℝ) + 2 - (n : ℝ) / q) * (r ^ ((n : ℝ) / q) * K) =
      K * r ^ ((k : ℝ) + 2) := by
    rw [← mul_assoc, ← Real.rpow_add hr, sub_add_cancel, mul_comm]
  calc ENNReal.ofReal (r ^ ((k : ℝ) + 2 - (n : ℝ) / q)) *
          eLpNorm g (ENNReal.ofReal q) (volume.restrict (ball x₀ (r / 2)))
      ≤ ENNReal.ofReal (r ^ ((k : ℝ) + 2 - (n : ℝ) / q)) *
          (eLpNorm g ⊤ (volume.restrict (ball x₀ (r / 2))) *
            ENNReal.ofReal ((r / 2) ^ ((n : ℝ) / q) * V₁ ^ (1 / q))) := by gcongr
    _ ≤ ENNReal.ofReal (r ^ ((k : ℝ) + 2 - (n : ℝ) / q)) *
          (eLpNorm g ⊤ (volume.restrict (ball x₀ (r / 2))) *
            ENNReal.ofReal (r ^ ((n : ℝ) / q) * K)) := by gcongr
    _ = ENNReal.ofReal (r ^ ((k : ℝ) + 2 - (n : ℝ) / q) * (r ^ ((n : ℝ) / q) * K)) *
          eLpNorm g ⊤ (volume.restrict (ball x₀ (r / 2))) := by
        rw [mul_comm (eLpNorm g ⊤ (volume.restrict (ball x₀ (r / 2)))), ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    _ = ENNReal.ofReal K *
          (ENNReal.ofReal (r ^ ((k : ℝ) + 2)) *
            eLpNorm g ⊤ (volume.restrict (ball x₀ (r / 2)))) := by
        rw [hr_exp, ENNReal.ofReal_mul hK_nn, mul_assoc]
    _ ≤ ENNReal.ofReal K * weightedLpNormENN g ⊤ ((k : ℝ) + 2) Ω := by
        gcongr
        exact ball_le_weightedLpNormENN hr hsub

/-- **Corollary 2.11 (`cor:high_ord_est`, Interior Higher Order Estimates - Laplacian)** for
`p : ℝ≥0∞` (`1 ≤ p`, `n / 2 < p`), extending `interior_higher_order_laplacian` to `p = ⊤`. -/
theorem interior_higher_order_laplacian_ennreal [NeZero n] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpn : (n : ℝ≥0∞) / 2 < p) (k : ℕ) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ (k + 2 : ℕ) u Ω →
        weightedHolderSeminorm (iteratedFDeriv ℝ k u) α ((k : ℝ) + α) Ω ≤
          ENNReal.ofReal C *
            (osc u Ω +
              weightedLpNormENN (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
                ((k : ℝ) + (if p = ⊤ then 2 else 2 - (n : ℝ) / p.toReal)) Ω) := by
  by_cases hp_top : p = ⊤
  · simp only [eq_true hp_top, ite_true]
    subst hp_top
    obtain ⟨hq1, _, hqn⟩ := top_q_bounds n
    obtain ⟨α, C₀, hα0, hα1, hC₀1, hint⟩ :=
      interior_higher_order_laplacian (n := n) hq1 hqn k
    set K : ℝ := topUnitBallScale n
    have hK1 : 1 ≤ K := one_le_topUnitBallScale n
    refine ⟨α, C₀ * K, hα0, hα1, one_le_mul_of_one_le_of_one_le hC₀1 hK1,
      fun Ω hΩ u hu => ?_⟩
    exact (hint Ω hΩ u hu).trans (mul_add_le_mul_of_one_le (by linarith) hK1
      (weightedLpNorm_succ_le_weightedLpNormENN_top
        (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) k Ω))
  · simp only [eq_false hp_top, ite_false]
    obtain ⟨hp1_real, hpn_real⟩ := toReal_p_bounds (n := n) hp_top hp1 hpn
    obtain ⟨α, C, hα0, hα1, hC1, hint⟩ :=
      interior_higher_order_laplacian (n := n) hp1_real hpn_real k
    refine ⟨α, C, hα0, hα1, hC1, fun Ω hΩ u hu => ?_⟩
    have h := hint Ω hΩ u hu
    rwa [← weightedLpNormENN_ofReal, ENNReal.ofReal_toReal hp_top,
      add_sub_assoc (k : ℝ) 2 ((n : ℝ) / p.toReal)] at h

end HigherOrderENNReal

end Papers.arxiv_2401_14638
