module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "Symplectic
   Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem",
   arXiv:2406.10793, https://arxiv.org/abs/2406.10793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10793.StochasticSEGRate

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 6 & Appendix B: SSEG+ Convergence Rates and Witnesses (`arxiv-2406.10793`)

Formalizes the `O(1 / k^2) + O(ε)` expected squared-residual rates (`coro:sseg+`,
`Manuscript.tex:1379-1397`), 2D skew-rotation counterexamples, and the fair-coin Rademacher
non-vacuity witness for Section 6 of Ya-xiang Yuan and Yi Zhang, *Symplectic Extra-gradient Type
Method for Solving General Non-monotone Inclusion Problem* (`arXiv:2406.10793`), under standard
Lean axioms.

## Main declarations

- `ssegPlus_expected_lyap_one_le`, `ssegPlus_expected_rate`, `ssegPlus_expected_rate_half`
  (`coro:sseg+`, `Manuscript.tex:1391-1397`): step-`0 → 1` bound avoiding division by `1 - α_0 = 0`
  and `O(1 / k^2) + E_3 ε` expected squared-residual rate for `0 < D < (r - 1) / L`.
- `ssegPlus_D_le_one_L1_counterexample`, `ssegPlus_D_le_one_L10_counterexample`:
  2D skew-rotation counterexamples refuting literal `0 < D ≤ 1` in `coro:sseg+`.
- `sseg_stochastic_rademacher_witness`: concrete stochastic Rademacher witness on `Bool`
  simultaneously satisfying all hypotheses of `lem:sseglemma`, `thm:ssegrate`, and `coro:sseg+`.

## Source correspondence

- `Manuscript.tex:1379-1397` (`al:sseg`, `coro:sseg+`)

## Formalization Notes

See `README.md#formalization-notes` for details on all verified discrepancies and their
compiling counterexamples in this module.
-/

public section

namespace Papers.arxiv_2406_10793

open Filter Finset MeasureTheory Metric MonotoneOperator Optimization Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

/-! ## Expected `O(1 / k^2) + O(ε)` Rate of SSEG+ (`coro:sseg+`) and 2D Counterexamples -/

section SSEGPlusRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Step-`0 → 1` expected Lyapunov bound for `ssegPlusLyap`, handling `α 0 = 1` (`1 - α 0 = 0`)
directly without dividing by `1 - α 0`. -/
theorem ssegPlus_expected_lyap_one_le {F : H → H} {L r D : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hF_mono : IsMonotoneOperator F)
    (hr : 1 < r) (hD0 : 0 < D) (hD_hi : D ≤ (r - 1) / L)
    {z_star : H} (hz_star : z_star ∈ zeroSet (ofFun F))
    {ζ ζHalf ζFull : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ}
    (hd : IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ)
    (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ) (hζHalf_L2 : ∀ k, MemLp (ζHalf k) 2 μ)
    (hζFull_L2 : ∀ k, MemLp (ζFull k) 2 μ) (z₀ : H) :
    ∫ ω, ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star 1 ∂μ ≤
      ∫ ω, ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star 0 ∂μ +
        (3 * D * r ^ 2 / (2 * L)) * ∫ ω, ‖ζHalf 0 ω‖ ^ 2 ∂μ +
        (D ^ 2 * (r - 1) / 2) * ∫ ω, ‖ζFull 0 ω‖ ^ 2 ∂μ := by
  have hr0 : 0 < r := by linarith
  let α : ℕ → ℝ := fun i ↦ r / ((i : ℝ) + r)
  let β : ℕ → ℝ := fun _ ↦ 1 / L
  let C : ℕ → ℝ := fun _ ↦ D / r
  let z1 : Ω → H := fun ω ↦ ssegPlusZ F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ 1
  let u1 : Ω → H := fun ω ↦ ssegPlusU F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ 1
  let Fz1 : Ω → H := fun ω ↦ F (z1 ω)
  have hz1_L2 : MemLp z1 2 μ := by
    simp_rw [z1, ssegPlusZ_def]
    exact (memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ 1).1
  have hu1_L2 : MemLp u1 2 μ := by
    simp_rw [u1, ssegPlusU_def]
    exact (memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ 1).2.1
  have hFz1_L2 : MemLp Fz1 2 μ := memLp_two_comp_lipschitz hL.le hF_lip hz1_L2
  have hz1_m : StronglyMeasurable[ℱ (3 * 0 + 2)] z1 := by
    simp_rw [z1, ssegPlusZ_def]; exact (sm_sseg_fresh hL.le hF_lip α β C hd z₀ 0).2.2.2.2
  have hFz1_m : StronglyMeasurable[ℱ (3 * 0 + 2)] Fz1 :=
    (continuous_of_norm_sub_le hL.le hF_lip).comp_stronglyMeasurable hz1_m
  have hz1_eq : ∀ ω, z1 ω = z₀ - (1 / L) • (F z₀ + ζHalf 0 ω) := fun ω ↦ by
    dsimp only [z1]; rw [ssegPlusZ_def]
    change ssegZ F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ 1 = _
    rw [ssegZ_succ, ssegZHalf_def, ssegZTilde_def, ssegZ_zero, ssegU_zero]
    simp [show α 0 = 1 by simp [α, hr0.ne'], β]
  have hu1_eq : ∀ ω, u1 ω = z₀ - (D / r) • (Fz1 ω + ζFull 0 ω) := fun ω ↦ by
    dsimp only [u1, Fz1, z1]; rw [ssegPlusU_def]
    change ssegU F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ 1 = _
    rw [ssegU_succ, ssegU_zero, ssegPlusZ_def]
  have ho_Fz0_half : ∫ ω, ⟪F z₀, ζHalf 0 ω⟫_ℝ ∂μ = 0 := by
    have h1 := hd.integral_inner_left_eq_zero (n := 3 * 0 + 1) (X := fun _ ↦ F z₀)
      stronglyMeasurable_const (memLp_const _)
      (by rw [ssegOracleSeq_mul_three_add_one_fn]; exact hζHalf_L2 0)
    simpa only [ssegOracleSeq_mul_three_add_one] using h1
  have ho_Fz1_full : ∫ ω, ⟪Fz1 ω, ζFull 0 ω⟫_ℝ ∂μ = 0 := by
    have h1 := hd.integral_inner_left_eq_zero hFz1_m hFz1_L2
      (by rw [ssegOracleSeq_mul_three_add_two_fn]; exact hζFull_L2 0)
    simpa only [ssegOracleSeq_mul_three_add_two] using h1
  have ho_z0_full : ∫ ω, ⟪z₀ - z_star, ζFull 0 ω⟫_ℝ ∂μ = 0 := by
    have h1 := hd.integral_inner_left_eq_zero (n := 3 * 0 + 2) (X := fun _ ↦ z₀ - z_star)
      stronglyMeasurable_const (memLp_const _)
      (by rw [ssegOracleSeq_mul_three_add_two_fn]; exact hζFull_L2 0)
    simpa only [ssegOracleSeq_mul_three_add_two] using h1
  have hnoise_half : -∫ ω, ⟪Fz1 ω, ζHalf 0 ω⟫_ℝ ∂μ ≤ ∫ ω, ‖ζHalf 0 ω‖ ^ 2 ∂μ := by
    have h1 := sseg_inner_noise_half_le hL.le hF_lip α β C hd hζ_L2 hζHalf_L2 hζFull_L2 z₀ 0
    rw [show |β 0| = 1 / L by simp [β, abs_of_pos hL],
      show L * (1 / L) = 1 by field_simp [hL.ne'], one_mul] at h1
    dsimp only [α, β, C] at h1; simp_rw [← ssegPlusZ_def] at h1
    exact (neg_le_abs _).trans h1
  have hlip_z1z0 : ∫ ω, ‖Fz1 ω - F z₀‖ ^ 2 ∂μ ≤ ‖F z₀‖ ^ 2 + ∫ ω, ‖ζHalf 0 ω‖ ^ 2 ∂μ := by
    have hsq_eq : ∫ ω, ‖F z₀ + ζHalf 0 ω‖ ^ 2 ∂μ = ‖F z₀‖ ^ 2 + ∫ ω, ‖ζHalf 0 ω‖ ^ 2 ∂μ := by
      rw [integral_norm_add_sq (memLp_const _) (hζHalf_L2 0), ho_Fz0_half, integral_const,
        probReal_univ, one_smul, mul_zero, add_zero]
    rw [← hsq_eq]
    refine integral_mono (integrable_norm_sq (memLp_sub_fn hFz1_L2 (memLp_const _)))
      (integrable_norm_sq (memLp_add_fn (memLp_const _) (hζHalf_L2 0))) fun ω ↦ ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖Fz1 ω - F z₀‖ ≤ L * ‖z1 ω - z₀‖ := hF_lip _ _
      _ = L * ((1 / L) * ‖F z₀ + ζHalf 0 ω‖) := by
          rw [hz1_eq ω, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (one_div_pos.mpr hL)]
      _ = ‖F z₀ + ζHalf 0 ω‖ := by field_simp [hL.ne']
  have hmono_z1 : 0 ≤ ∫ ω, ⟪Fz1 ω, z1 ω - z_star⟫_ℝ ∂μ := integral_nonneg fun ω ↦ by
    have hm := isMonotoneOperator_iff.mp hF_mono (z1 ω) z_star
    rwa [show F z_star = 0 by simpa [zeroSet_ofFun] using hz_star, sub_zero] at hm
  have hpt_lyap : ∀ ω,
      ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star 1 -
        ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star 0 =
      (D / (2 * L) + D ^ 2 + D ^ 2 * (r - 1) / 2) * ‖Fz1 ω‖ ^ 2 +
        (D * r ^ 2 / (2 * L)) * (‖Fz1 ω - F z₀‖ ^ 2 - ‖Fz1 ω‖ ^ 2 - ‖F z₀‖ ^ 2) +
        (D * r ^ 2 / L) * (-⟪Fz1 ω, ζHalf 0 ω⟫_ℝ) -
        (D * r * (r - 1)) * ⟪Fz1 ω, z1 ω - z_star⟫_ℝ +
        (D ^ 2 * (r - 1) / 2) * ‖ζFull 0 ω‖ ^ 2 + (D ^ 2 * r) * ⟪Fz1 ω, ζFull 0 ω⟫_ℝ -
        (D * r * (r - 1)) * ⟪z₀ - z_star, ζFull 0 ω⟫_ℝ := fun ω ↦ by
    rw [ssegPlusLyap_def, ssegPlusLyap_zero]
    have hdiff_u := half_norm_sq_sub_half_norm_sq (u1 ω - z_star) (z₀ - z_star)
    have hu_sub : (u1 ω - z_star) - (z₀ - z_star) = (-D / r) • (Fz1 ω + ζFull 0 ω) := by
      rw [hu1_eq ω]; module
    have hz0_split : z₀ - z_star = (1 / L) • (F z₀ + ζHalf 0 ω) + (z1 ω - z_star) := by
      rw [hz1_eq ω]; module
    have hzu : z1 ω - u1 ω = -(1 / L) • (F z₀ + ζHalf 0 ω) + (D / r) • (Fz1 ω + ζFull 0 ω) := by
      rw [hz1_eq ω, hu1_eq ω]; module
    rw [hu_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hdiff_u
    have hinner_u : ⟪(-D / r) • (Fz1 ω + ζFull 0 ω), z₀ - z_star⟫_ℝ =
        (-D / r) * ((1 / L) * (⟪Fz1 ω, F z₀⟫_ℝ + ⟪Fz1 ω, ζHalf 0 ω⟫_ℝ) +
          ⟪Fz1 ω, z1 ω - z_star⟫_ℝ + ⟪z₀ - z_star, ζFull 0 ω⟫_ℝ) := by
      have h1 : ⟪Fz1 ω, z₀ - z_star⟫_ℝ =
          (1 / L) * (⟪Fz1 ω, F z₀⟫_ℝ + ⟪Fz1 ω, ζHalf 0 ω⟫_ℝ) + ⟪Fz1 ω, z1 ω - z_star⟫_ℝ := by
        conv_lhs => rw [hz0_split]
        rw [inner_add_right, real_inner_smul_right, inner_add_right]
      rw [real_inner_smul_left, inner_add_left, h1, real_inner_comm (ζFull 0 ω) (z₀ - z_star)]
    have hinner_zu : ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ =
        -(1 / L * (⟪Fz1 ω, F z₀⟫_ℝ + ⟪Fz1 ω, ζHalf 0 ω⟫_ℝ)) +
          D / r * (‖Fz1 ω‖ ^ 2 + ⟪Fz1 ω, ζFull 0 ω⟫_ℝ) := by
      rw [hzu, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]; ring
    have hu_sq_eq' : ((r ^ 3 - r ^ 2) / 2) * ‖u1 ω - z_star‖ ^ 2 -
          ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 =
        (r ^ 3 - r ^ 2) * (-D / r * (1 / L * (⟪Fz1 ω, F z₀⟫_ℝ + ⟪Fz1 ω, ζHalf 0 ω⟫_ℝ) +
            ⟪Fz1 ω, z1 ω - z_star⟫_ℝ + ⟪z₀ - z_star, ζFull 0 ω⟫_ℝ) +
          1 / 2 * ((-D / r) ^ 2 * (‖Fz1 ω‖ ^ 2 + 2 * ⟪Fz1 ω, ζFull 0 ω⟫_ℝ + ‖ζFull 0 ω‖ ^ 2))) := by
      have hmul := congrArg ((r ^ 3 - r ^ 2) * ·) hdiff_u
      rw [hinner_u, norm_add_sq_real (Fz1 ω) (ζFull 0 ω)] at hmul; linarith
    change (D * (1 : ℕ) ^ 2 / (2 * L)) * ‖Fz1 ω‖ ^ 2 + D * r * (1 : ℕ) * ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ +
      ((r ^ 3 - r ^ 2) / 2) * ‖u1 ω - z_star‖ ^ 2 - ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 = _
    have hstep_comb :
        (D * (1 : ℕ) ^ 2 / (2 * L)) * ‖Fz1 ω‖ ^ 2 + D * r * (1 : ℕ) * ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ +
          (((r ^ 3 - r ^ 2) / 2) * ‖u1 ω - z_star‖ ^ 2 -
            ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2) =
        (D / (2 * L) + D ^ 2 + D ^ 2 * (r - 1) / 2) * ‖Fz1 ω‖ ^ 2 +
          (D * r ^ 2 / L) * (-⟪Fz1 ω, F z₀⟫_ℝ) + (D * r ^ 2 / L) * (-⟪Fz1 ω, ζHalf 0 ω⟫_ℝ) -
          (D * r * (r - 1)) * ⟪Fz1 ω, z1 ω - z_star⟫_ℝ + (D ^ 2 * (r - 1) / 2) * ‖ζFull 0 ω‖ ^ 2 +
          (D ^ 2 * r) * ⟪Fz1 ω, ζFull 0 ω⟫_ℝ - (D * r * (r - 1)) * ⟪z₀ - z_star, ζFull 0 ω⟫_ℝ := by
      rw [hinner_zu, hu_sq_eq']; field_simp [hr0.ne', hL.ne']; ring
    calc (D * (1 : ℕ) ^ 2 / (2 * L)) * ‖Fz1 ω‖ ^ 2 +
          D * r * (1 : ℕ) * ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ +
          ((r ^ 3 - r ^ 2) / 2) * ‖u1 ω - z_star‖ ^ 2 -
          ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2
        = (D * (1 : ℕ) ^ 2 / (2 * L)) * ‖Fz1 ω‖ ^ 2 +
            D * r * (1 : ℕ) * ⟪Fz1 ω, z1 ω - u1 ω⟫_ℝ +
            (((r ^ 3 - r ^ 2) / 2) * ‖u1 ω - z_star‖ ^ 2 -
              ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2) := by ring
      _ = _ := by rw [hstep_comb, real_inner_neg_eq (Fz1 ω) (F z₀)]; ring
  have hlyap1_int :
      Integrable (fun ω ↦ ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star 1) μ := by
    simp_rw [ssegPlusLyap_def]
    exact int_add (int_add (int_mul _ (integrable_norm_sq hFz1_L2))
        (int_mul _ (integrable_inner hFz1_L2 (memLp_sub_fn hz1_L2 hu1_L2))))
      (int_mul _ (integrable_norm_sq (memLp_sub_fn hu1_L2 (memLp_const z_star))))
  have hlyap0_int :
      Integrable (fun ω ↦ ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star 0) μ := by
    simp_rw [ssegPlusLyap_zero]; exact integrable_const _
  have hpol_z1z0 :
      ∫ ω, (‖Fz1 ω - F z₀‖ ^ 2 - ‖Fz1 ω‖ ^ 2 - ‖F z₀‖ ^ 2) ∂μ =
        ∫ ω, ‖Fz1 ω - F z₀‖ ^ 2 ∂μ - ∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ - ‖F z₀‖ ^ 2 := by
    rw [integral_sub (int_sub (integrable_norm_sq (memLp_sub_fn hFz1_L2 (memLp_const (F z₀))))
        (integrable_norm_sq hFz1_L2)) (integrable_const (‖F z₀‖ ^ 2)),
      integral_sub (integrable_norm_sq (memLp_sub_fn hFz1_L2 (memLp_const (F z₀))))
        (integrable_norm_sq hFz1_L2), integral_const, probReal_univ, one_smul]
  have k1 := int_mul (D / (2 * L) + D ^ 2 + D ^ 2 * (r - 1) / 2) (integrable_norm_sq hFz1_L2)
  have k2 := int_mul (D * r ^ 2 / (2 * L))
    (int_sub (int_sub (integrable_norm_sq (memLp_sub_fn hFz1_L2 (memLp_const (F z₀))))
      (integrable_norm_sq hFz1_L2)) (integrable_const (‖F z₀‖ ^ 2)))
  have k3 := int_mul (D * r ^ 2 / L) (int_neg (integrable_inner hFz1_L2 (hζHalf_L2 0)))
  have k4 := int_mul (D * r * (r - 1))
    (integrable_inner hFz1_L2 (memLp_sub_fn hz1_L2 (memLp_const z_star)))
  have k5 := int_mul (D ^ 2 * (r - 1) / 2) (integrable_norm_sq (hζFull_L2 0))
  have k6 := int_mul (D ^ 2 * r) (integrable_inner hFz1_L2 (hζFull_L2 0))
  have k7 := int_mul (D * r * (r - 1))
    (integrable_inner (memLp_const (z₀ - z_star)) (hζFull_L2 0))
  have hsub_eq : ∫ ω, ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star 1 ∂μ -
      ∫ ω, ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star 0 ∂μ =
      (D / (2 * L) + D ^ 2 + D ^ 2 * (r - 1) / 2) * ∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ +
        (D * r ^ 2 / (2 * L)) * (∫ ω, ‖Fz1 ω - F z₀‖ ^ 2 ∂μ - ∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ - ‖F z₀‖ ^ 2) +
        (D * r ^ 2 / L) * (-∫ ω, ⟪Fz1 ω, ζHalf 0 ω⟫_ℝ ∂μ) -
        (D * r * (r - 1)) * ∫ ω, ⟪Fz1 ω, z1 ω - z_star⟫_ℝ ∂μ +
        (D ^ 2 * (r - 1) / 2) * ∫ ω, ‖ζFull 0 ω‖ ^ 2 ∂μ := by
    rw [← integral_sub hlyap1_int hlyap0_int,
      integral_congr_ae (Filter.Eventually.of_forall hpt_lyap),
      integral_sub (int_add (int_add (int_sub (int_add (int_add k1 k2) k3) k4) k5) k6) k7,
      integral_add (int_add (int_sub (int_add (int_add k1 k2) k3) k4) k5) k6,
      integral_add (int_sub (int_add (int_add k1 k2) k3) k4) k5,
      integral_sub (int_add (int_add k1 k2) k3) k4, integral_add (int_add k1 k2) k3,
      integral_add k1 k2, integral_const_mul, integral_const_mul, hpol_z1z0,
      integral_const_mul, integral_neg, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, ho_Fz1_full, ho_z0_full, mul_zero, mul_zero, add_zero, sub_zero]
  have hFz1_coef : D / (2 * L) + D ^ 2 + D ^ 2 * (r - 1) / 2 - D * r ^ 2 / (2 * L) ≤ 0 := by
    rw [show D / (2 * L) + D ^ 2 + D ^ 2 * (r - 1) / 2 - D * r ^ 2 / (2 * L) =
      -(D * (r + 1) / (2 * L)) * ((r - 1) - D * L) by field_simp [hL.ne']; ring]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (sub_nonneg.mpr ((le_div_iff₀ hL).mp hD_hi))
  have b_lip := mul_le_mul_of_nonneg_left hlip_z1z0 (by positivity : 0 ≤ D * r ^ 2 / (2 * L))
  have b_noise := mul_le_mul_of_nonneg_left hnoise_half (by positivity : 0 ≤ D * r ^ 2 / L)
  have b_mono := mul_le_mul_of_nonneg_left hmono_z1 (by positivity : 0 ≤ D * r * (r - 1))
  have b_Fz1 :=
    mul_nonpos_of_nonpos_of_nonneg hFz1_coef (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Fz1 ω‖)
  have b_alg :
      (D / (2 * L) + D ^ 2 + D ^ 2 * (r - 1) / 2) * ∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ +
        (D * r ^ 2 / (2 * L)) * (∫ ω, ‖Fz1 ω - F z₀‖ ^ 2 ∂μ - ∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ - ‖F z₀‖ ^ 2) =
      (D / (2 * L) + D ^ 2 + D ^ 2 * (r - 1) / 2 - D * r ^ 2 / (2 * L)) * ∫ ω, ‖Fz1 ω‖ ^ 2 ∂μ +
        (D * r ^ 2 / (2 * L)) * ∫ ω, ‖Fz1 ω - F z₀‖ ^ 2 ∂μ -
        (D * r ^ 2 / (2 * L)) * ‖F z₀‖ ^ 2 := by ring
  have b_three : (D * r ^ 2 / (2 * L)) * ∫ ω, ‖ζHalf 0 ω‖ ^ 2 ∂μ +
      (D * r ^ 2 / L) * ∫ ω, ‖ζHalf 0 ω‖ ^ 2 ∂μ =
      (3 * D * r ^ 2 / (2 * L)) * ∫ ω, ‖ζHalf 0 ω‖ ^ 2 ∂μ := by ring
  rw [mul_add] at b_lip; linarith

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
private lemma ssegPlusLyap_lower_bound {F : H → H} {L r D : ℝ} (hL : 0 < L) (hr : 1 < r)
    (hD0 : 0 < D) (hF_mono : IsMonotoneOperator F) {z_star : H}
    (hz_star : z_star ∈ zeroSet (ofFun F)) {t : ℝ} (ht : 0 ≤ t) (z u : H) :
    (D * t ^ 2 / (2 * L)) * (1 - D * L / (r - 1)) * ‖F z‖ ^ 2 ≤
      (D * t ^ 2 / (2 * L)) * ‖F z‖ ^ 2 + D * r * t * ⟪F z, z - u⟫_ℝ +
        ((r ^ 3 - r ^ 2) / 2) * ‖u - z_star‖ ^ 2 := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hmono : 0 ≤ ⟪F z, z - z_star⟫_ℝ := by
    have hm := isMonotoneOperator_iff.mp hF_mono z z_star
    rwa [show F z_star = 0 by simpa [zeroSet_ofFun] using hz_star, sub_zero] at hm
  have hsq : 0 ≤ ‖(D * t) • F z - (r * (r - 1)) • (u - z_star)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity), real_inner_smul_left, real_inner_smul_right] at hsq
  simp_rw [mul_pow, sq_abs] at hsq
  rw [show z - u = (z - z_star) - (u - z_star) by module, inner_sub_right]
  have hdiv := div_nonneg hsq (show 0 ≤ 2 * (r - 1) by linarith)
  have hid :
      (D * t ^ 2 / (2 * L)) * ‖F z‖ ^ 2 + D * r * t * (⟪F z, z - z_star⟫_ℝ - ⟪F z, u - z_star⟫_ℝ) +
        ((r ^ 3 - r ^ 2) / 2) * ‖u - z_star‖ ^ 2 -
      (D * t ^ 2 / (2 * L)) * (1 - D * L / (r - 1)) * ‖F z‖ ^ 2 =
      D * r * t * ⟪F z, z - z_star⟫_ℝ +
        ((D * t) ^ 2 * ‖F z‖ ^ 2 - 2 * (D * t * (r * (r - 1) * ⟪F z, u - z_star⟫_ℝ)) +
          r ^ 2 * (r - 1) ^ 2 * ‖u - z_star‖ ^ 2) / (2 * (r - 1)) := by
    field_simp [hL.ne', hr1.ne']; ring
  have hmono_t : 0 ≤ D * r * t * ⟪F z, z - z_star⟫_ℝ :=
    mul_nonneg (mul_nonneg (mul_nonneg hD0.le (by linarith)) ht) hmono
  linarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] [IsProbabilityMeasure μ] in
private lemma infDist_sq_add_of_forall_norm_sq_le {S : Set H} (hS : S.Nonempty) (z₀ : H)
    {X c b : ℝ} (hc : 0 < c) (hle : ∀ z_star ∈ S, X ≤ c * ‖z₀ - z_star‖ ^ 2 + b) :
    X ≤ c * (infDist z₀ S) ^ 2 + b := by
  by_cases hXb : X ≤ b
  · exact le_trans hXb (le_add_of_nonneg_left (by positivity))
  · push Not at hXb
    let v : ℝ := Real.sqrt (X - b)
    have hv_sq : ‖v‖ ^ 2 = X - b := by
      rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_pos.mpr hXb).le]
    have hsqrt_c : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hmul : ‖v‖ ≤ infDist z₀ S * Real.sqrt c :=
      (div_le_iff₀ hsqrt_c).mp ((Metric.le_infDist hS).mpr fun z_star hz ↦ by
        rw [dist_eq_norm, div_le_iff₀ hsqrt_c]
        refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) hsqrt_c.le)
        rw [mul_pow, Real.sq_sqrt hc.le]; linarith [hle z_star hz, hv_sq])
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rw [mul_pow, Real.sq_sqrt hc.le, hv_sq] at h2; linarith

/-- Repaired Corollary `coro:sseg+` (`Manuscript.tex:1391-1397`): for `1 < r` (in particular
`r ≥ 2`), `0 < L`, `L`-Lipschitz monotone `F`, `(zeroSet (ofFun F)).Nonempty`, and
`0 < D < (r - 1) / L`, the SSEG+ iterates satisfy the `O(1 / k^2) + E_3 ε` expected
squared-residual rate for all `k ≥ 1`, with explicit `(1 - D * L / (r - 1))` factor in the
denominator and `E_3 > 0` independent of `k`, `z₀`, and `ε`. -/
theorem ssegPlus_expected_rate {F : H → H} {L r D E₁ E₂ : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hF_mono : IsMonotoneOperator F)
    (hzero : (zeroSet (ofFun F)).Nonempty) (hr : 1 < r) (hD0 : 0 < D)
    (hD_hi : D < (r - 1) / L) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    ∃ E₃ > 0, ∀ (ε : ℝ) (_ : 0 ≤ ε)
      (ζ ζHalf ζFull : ℕ → Ω → H) (ℱ : Filtration ℕ mΩ),
      IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ →
      (∀ k, MemLp (ζ k) 2 μ) →
      (∀ k, MemLp (ζHalf k) 2 μ) →
      (∀ k, MemLp (ζFull k) 2 μ) →
      (∀ k, 1 ≤ k → ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ ≤ E₁ * ε / (r * (k : ℝ))) →
      (∀ k, ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ ≤ E₂ * ε / (r * ((k : ℝ) + r))) →
      (∀ k, ∫ ω, ‖ζFull k ω‖ ^ 2 ∂μ ≤ E₁ * ε / (r * ((k : ℝ) + 1))) →
      ∀ (z₀ : H) (k : ℕ), 1 ≤ k →
        ∫ ω, ‖F (ssegPlusZ F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)‖ ^ 2 ∂μ ≤
          (L * (r ^ 3 - r ^ 2) / (D * (1 - D * L / (r - 1)) * (k : ℝ) ^ 2)) *
              (infDist z₀ (zeroSet (ofFun F))) ^ 2 +
            E₃ * ε := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hr3_pos : 0 < r ^ 3 - r ^ 2 := by
    rw [show r ^ 3 - r ^ 2 = r ^ 2 * (r - 1) by ring]; exact mul_pos (sq_pos_of_pos hr0) hr1
  have hDL : D * L < r - 1 := (lt_div_iff₀ hL).mp hD_hi
  have hdenom_pos : 0 < 1 - D * L / (r - 1) := by rw [sub_pos, div_lt_one hr1]; exact hDL
  let C_noise : ℝ := (3 * D * r ^ 2 / (2 * L)) * (E₂ / r ^ 2) + (D ^ 2 * (r - 1) / 2) * (E₁ / r) +
    (3 * D * E₂ / (2 * L * r)) * (1 + r) + (D ^ 2 * (r - 1) * E₁) / (2 * r) +
    (3 * D * E₁) / (2 * L * r)
  let E₃ : ℝ := C_noise / ((D / (2 * L)) * (1 - D * L / (r - 1)))
  refine ⟨E₃, div_pos (by dsimp only [C_noise]; positivity) (by positivity), ?_⟩
  intro ε hε ζ ζHalf ζFull ℱ hd hζ_L2 hζHalf_L2 hζFull_L2 hσ hσHalf hσFull z₀ k hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  refine infDist_sq_add_of_forall_norm_sq_le hzero z₀
    (div_pos (mul_pos hL hr3_pos) (mul_pos (mul_pos hD0 hdenom_pos) (sq_pos_of_pos hk_pos)))
    fun z_star hz_star ↦ ?_
  have hstep0 := ssegPlus_expected_lyap_one_le hL hF_lip hF_mono hr hD0 hD_hi.le
    hz_star hd hζ_L2 hζHalf_L2 hζFull_L2 z₀
  let α : ℕ → ℝ := fun i ↦ r / ((i : ℝ) + r)
  let β : ℕ → ℝ := fun _ ↦ 1 / L
  let C : ℕ → ℝ := fun _ ↦ D / r
  let A : ℕ → ℝ := fun i ↦ D * (i : ℝ) ^ 2 / (2 * L)
  let B : ℕ → ℝ := fun i ↦ D * r * (i : ℝ)
  have hLyap_coeff : ∀ m, 1 ≤ m →
      (B m - (1 - α m) * B (m + 1)) / (2 * (1 - α m) * C m) = (r ^ 3 - r ^ 2) / 2 := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    dsimp only [α, C, B]; push_cast
    have hir : (m : ℝ) + r ≠ 0 := by positivity
    have hi1r : (m : ℝ) + 1 + r ≠ 0 := by positivity
    field_simp [hm_pos.ne', hr0.ne', hD0.ne', hir, hi1r]; ring
  have hLyap_eq : ∀ (m : ℕ) (hm : 1 ≤ m) (ω : Ω),
      ssegLyap F α β C (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ A B z_star m =
        ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star m := fun m hm ω ↦ by
    rw [ssegLyap_def, ssegPlusLyap_def, ← ssegPlusZ_def, ← ssegPlusU_def, hLyap_coeff m hm]
  have hIco := sseg_expected_lyap_Ico_gen (α := α) (β := β) (C := C) (A := A) (B := B)
    hL hF_lip hF_mono hz_star hd hζ_L2 hζHalf_L2 hζFull_L2 z₀ 1
    (fun i hi ↦ ⟨div_pos hr0 (by positivity), by
      have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
      change r / ((i : ℝ) + r) < 1; rw [div_lt_one (by linarith)]; linarith⟩)
    (fun _ _ ↦ one_div_pos.mpr hL) (fun _ _ ↦ le_rfl) (fun _ _ ↦ div_pos hD0 hr0)
    (fun i _ ↦ mul_nonneg (mul_nonneg hD0.le hr0.le) (Nat.cast_nonneg i))
    (fun i hi ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
      change (1 - r / ((i : ℝ) + r)) * (D * r * ((i + 1 : ℕ) : ℝ)) ≤ D * r * (i : ℝ); push_cast
      have hir : (0 : ℝ) < (i : ℝ) + r := by linarith
      rw [show 1 - r / ((i : ℝ) + r) = (i : ℝ) / ((i : ℝ) + r) by field_simp [hir.ne']; ring,
        div_mul_eq_mul_div, div_le_iff₀ hir]
      linarith [show 0 ≤ D * r * (i : ℝ) * (r - 1) by positivity,
        show D * r * (i : ℝ) * ((i : ℝ) + r) - (i : ℝ) * (D * r * ((i : ℝ) + 1)) =
          D * r * (i : ℝ) * (r - 1) by ring])
    (fun i hi ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
      change (D * r * (i : ℝ) * (1 / L) / (2 * (r / ((i : ℝ) + r))) +
          D * r * (i : ℝ) * (1 / L) / (2 - 2 * (r / ((i : ℝ) + r)))) *
        L ^ 2 * (1 / L) ^ 2 * (1 - r / ((i : ℝ) + r)) ^ 2 ≤ D * (i : ℝ) ^ 2 / (2 * L)
      have hir : (i : ℝ) + r ≠ 0 := by positivity
      exact le_of_eq (by field_simp [hi_pos.ne', hr0.ne', hL.ne', hir]; ring))
    (fun i hi ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
      change D * r * ((i + 1 : ℕ) : ℝ) * (D / r) +
          (D / r * (D * r * (i : ℝ)) -
            D / r * (1 - r / ((i : ℝ) + r)) * (D * r * ((i + 1 : ℕ) : ℝ))) /
            (2 - 2 * (r / ((i : ℝ) + r))) +
          D * ((i + 1 : ℕ) : ℝ) ^ 2 / (2 * L) ≤
        D * r * (i : ℝ) * (1 / L) / (2 * (r / ((i : ℝ) + r))) +
          D * r * (i : ℝ) * (1 / L) / (2 - 2 * (r / ((i : ℝ) + r)))
      push_cast; have hir : (i : ℝ) + r ≠ 0 := by positivity
      have hid :
          (D * r * (i : ℝ) * (1 / L) / (2 * (r / ((i : ℝ) + r))) +
            D * r * (i : ℝ) * (1 / L) / (2 - 2 * (r / ((i : ℝ) + r)))) -
          (D * r * ((i : ℝ) + 1) * (D / r) +
            (D / r * (D * r * (i : ℝ)) -
              D / r * (1 - r / ((i : ℝ) + r)) * (D * r * ((i : ℝ) + 1))) /
              (2 - 2 * (r / ((i : ℝ) + r))) +
            D * ((i : ℝ) + 1) ^ 2 / (2 * L)) =
          (D / (2 * L)) * (2 * (i : ℝ) + 1 + r) * ((r - 1) - D * L) := by
        field_simp [hi_pos.ne', hr0.ne', hL.ne', hir]; ring
      linarith [mul_nonneg (by positivity : 0 ≤ (D / (2 * L)) * (2 * (i : ℝ) + 1 + r))
        (sub_nonneg.mpr hDL.le)])
    (fun i hi ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
      change D * r * (i : ℝ) * (1 / L) / (r / ((i : ℝ) + r)) =
        (D * r * (i : ℝ) * (1 / L) / (r / ((i : ℝ) + r)) +
          D * r * (i : ℝ) * (1 / L) / (1 - r / ((i : ℝ) + r))) *
        L ^ 2 * (1 / L) ^ 2 * (1 - r / ((i : ℝ) + r))
      have hir : (i : ℝ) + r ≠ 0 := by positivity
      field_simp [hi_pos.ne', hr0.ne', hL.ne', hir]; ring)
    (fun i hi ↦ by rw [hLyap_coeff (i + 1) (by omega), hLyap_coeff i hi]) hk1
  simp_rw [hLyap_eq k hk1, hLyap_eq 1 le_rfl] at hIco
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hk_sq_ge : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hk_ge1 2
  have hnoise0 :
      (3 * D * r ^ 2 / (2 * L)) * ∫ ω, ‖ζHalf 0 ω‖ ^ 2 ∂μ +
        (D ^ 2 * (r - 1) / 2) * ∫ ω, ‖ζFull 0 ω‖ ^ 2 ∂μ ≤
      ((3 * D * r ^ 2 / (2 * L)) * (E₂ / r ^ 2) + (D ^ 2 * (r - 1) / 2) * (E₁ / r)) *
        ((k : ℝ) ^ 2 * ε) := by
    have h0h := hσHalf 0; have h0f := hσFull 0; simp only [Nat.cast_zero, zero_add] at h0h h0f
    have hb0h :=
      (mul_le_mul_of_nonneg_left h0h (by positivity : 0 ≤ 3 * D * r ^ 2 / (2 * L))).trans_eq
        (by ring : (3 * D * r ^ 2 / (2 * L)) * (E₂ * ε / (r * r)) =
          (3 * D * r ^ 2 / (2 * L)) * (E₂ / r ^ 2) * ε)
    have hb0f := (mul_le_mul_of_nonneg_left h0f (by positivity : 0 ≤ D ^ 2 * (r - 1) / 2)).trans_eq
      (by ring : (D ^ 2 * (r - 1) / 2) * (E₁ * ε / (r * 1)) =
        (D ^ 2 * (r - 1) / 2) * (E₁ / r) * ε)
    exact (add_le_add hb0h hb0f).trans (by
      simpa only [add_mul, mul_one] using mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hε hk_sq_ge)
        (by positivity : 0 ≤ (3 * D * r ^ 2 / (2 * L)) * (E₂ / r ^ 2) +
          (D ^ 2 * (r - 1) / 2) * (E₁ / r)))
  let M_step : ℝ := (3 * D * E₂ / (2 * L * r)) * (1 + r) +
    (D ^ 2 * (r - 1) * E₁) / (2 * r) + (3 * D * E₁) / (2 * L * r)
  have hM_step_nn : 0 ≤ M_step := by dsimp only [M_step]; positivity
  have hnoise_sum :
      ∑ i ∈ Finset.Ico 1 k,
        ((B i * β i / (1 - α i) + B i * β i / α i) * L * β i * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
          ((C i * B i - C i * (1 - α i) * B (i + 1)) / (2 - 2 * α i)) *
            ∫ ω, ‖ζFull i ω‖ ^ 2 ∂μ +
          (B i * β i / (2 * α i) + B i * β i / (2 - 2 * α i)) *
            (L ^ 2 * β i ^ 2 * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
              L ^ 2 * β i ^ 2 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ +
              2 * L ^ 3 * β i ^ 3 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ)) ≤
      M_step * ((k : ℝ) ^ 2 * ε) := by
    have hterm : ∀ i ∈ Finset.Ico 1 k,
        (B i * β i / (1 - α i) + B i * β i / α i) * L * β i * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
          ((C i * B i - C i * (1 - α i) * B (i + 1)) / (2 - 2 * α i)) *
            ∫ ω, ‖ζFull i ω‖ ^ 2 ∂μ +
          (B i * β i / (2 * α i) + B i * β i / (2 - 2 * α i)) *
            (L ^ 2 * β i ^ 2 * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
              L ^ 2 * β i ^ 2 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ +
              2 * L ^ 3 * β i ^ 3 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ) ≤
          M_step * ((k : ℝ) * ε) := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      have hi1 : 1 ≤ i := hi.1; have hik : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hi.2.le
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
      have hir : (0 : ℝ) < (i : ℝ) + r := by linarith
      have hi1r : (0 : ℝ) < (i : ℝ) + 1 + r := by linarith
      have hsimp :
          (B i * β i / (1 - α i) + B i * β i / α i) * L * β i * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
            ((C i * B i - C i * (1 - α i) * B (i + 1)) / (2 - 2 * α i)) *
              ∫ ω, ‖ζFull i ω‖ ^ 2 ∂μ +
            (B i * β i / (2 * α i) + B i * β i / (2 - 2 * α i)) *
              (L ^ 2 * β i ^ 2 * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
                L ^ 2 * β i ^ 2 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ +
                2 * L ^ 3 * β i ^ 3 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ) =
          (3 * D * ((i : ℝ) + r) ^ 2 / (2 * L)) * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
            (D ^ 2 * (r - 1) / 2) * ∫ ω, ‖ζFull i ω‖ ^ 2 ∂μ +
            (3 * D * (i : ℝ) ^ 2 / (2 * L)) * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ := by
        dsimp only [α, β, C, B]; push_cast
        field_simp [hi_pos.ne', hr0.ne', hL.ne', hir.ne', hi1r.ne']; ring
      rw [hsimp]
      have hb1 := (mul_le_mul_of_nonneg_left (hσHalf i) (by positivity :
          0 ≤ 3 * D * ((i : ℝ) + r) ^ 2 / (2 * L))).trans_eq
        (by field_simp [hr0.ne', hL.ne', hir.ne'] :
          (3 * D * ((i : ℝ) + r) ^ 2 / (2 * L)) * (E₂ * ε / (r * ((i : ℝ) + r))) =
            (3 * D * E₂ / (2 * L * r)) * ((i : ℝ) + r) * ε)
      have hleF : E₁ * ε / (r * ((i : ℝ) + 1)) ≤ E₁ * ε / r :=
        div_le_div_of_nonneg_left (mul_nonneg hE₁.le hε) hr0
          (le_mul_of_one_le_right hr0.le (by linarith))
      have hb2 := (mul_le_mul_of_nonneg_left ((hσFull i).trans hleF)
          (by positivity : 0 ≤ D ^ 2 * (r - 1) / 2)).trans_eq
        (by ring : (D ^ 2 * (r - 1) / 2) * (E₁ * ε / r) = ((D ^ 2 * (r - 1) * E₁) / (2 * r)) * ε)
      have hb3 := (mul_le_mul_of_nonneg_left (hσ i hi1) (by positivity :
          0 ≤ 3 * D * (i : ℝ) ^ 2 / (2 * L))).trans_eq
        (by field_simp [hi_pos.ne', hr0.ne', hL.ne'] :
          (3 * D * (i : ℝ) ^ 2 / (2 * L)) * (E₁ * ε / (r * (i : ℝ))) =
            ((3 * D * E₁) / (2 * L * r)) * (i : ℝ) * ε)
      have hir_le : (i : ℝ) + r ≤ (1 + r) * (k : ℝ) :=
        (add_le_add hik (le_mul_of_one_le_right hr0.le hk_ge1)).trans_eq (by ring)
      have hb1k := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hir_le
          (by positivity : 0 ≤ 3 * D * E₂ / (2 * L * r))) hε).trans_eq
        (by ring : (3 * D * E₂ / (2 * L * r)) * ((1 + r) * (k : ℝ)) * ε =
          (3 * D * E₂ / (2 * L * r)) * (1 + r) * ((k : ℝ) * ε))
      have hb2k := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε hk_ge1)
        (by positivity : 0 ≤ (D ^ 2 * (r - 1) * E₁) / (2 * r))
      have hb3k := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hik
          (by positivity : 0 ≤ (3 * D * E₁) / (2 * L * r))) hε).trans_eq
        (by ring : ((3 * D * E₁) / (2 * L * r)) * (k : ℝ) * ε =
          ((3 * D * E₁) / (2 * L * r)) * ((k : ℝ) * ε))
      dsimp only [M_step]; linarith
    calc ∑ i ∈ Finset.Ico 1 k,
          ((B i * β i / (1 - α i) + B i * β i / α i) * L * β i * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
            ((C i * B i - C i * (1 - α i) * B (i + 1)) / (2 - 2 * α i)) *
              ∫ ω, ‖ζFull i ω‖ ^ 2 ∂μ +
            (B i * β i / (2 * α i) + B i * β i / (2 - 2 * α i)) *
              (L ^ 2 * β i ^ 2 * ∫ ω, ‖ζHalf i ω‖ ^ 2 ∂μ +
                L ^ 2 * β i ^ 2 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ +
                2 * L ^ 3 * β i ^ 3 * (1 - α i) ^ 2 * ∫ ω, ‖ζ i ω‖ ^ 2 ∂μ))
        ≤ ∑ _i ∈ Finset.Ico 1 k, (M_step * ((k : ℝ) * ε)) := Finset.sum_le_sum hterm
      _ = ((k - 1 : ℕ) : ℝ) * (M_step * ((k : ℝ) * ε)) := by
          simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (M_step * ((k : ℝ) * ε)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1))
            (mul_nonneg hM_step_nn (mul_nonneg hk_pos.le hε))
      _ = M_step * ((k : ℝ) ^ 2 * ε) := by ring
  have hLyap0 :
      ∫ ω, ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star 0 ∂μ =
        ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 := by
    simp_rw [ssegPlusLyap_zero]; rw [integral_const, probReal_univ, one_smul]
  have hLyap_k_lb :
      (D * (k : ℝ) ^ 2 / (2 * L)) * (1 - D * L / (r - 1)) *
          ∫ ω, ‖F (ssegPlusZ F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)‖ ^ 2 ∂μ ≤
        ∫ ω, ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star k ∂μ := by
    have hzk_L2 :
        MemLp (fun ω ↦ ssegPlusZ F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) 2 μ := by
      simp_rw [ssegPlusZ_def]
      exact (memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ k).1
    have huk_L2 :
        MemLp (fun ω ↦ ssegPlusU F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k) 2 μ := by
      simp_rw [ssegPlusU_def]
      exact (memLp_sseg_all hL.le hF_lip α β C hζ_L2 hζHalf_L2 hζFull_L2 z₀ k).2.1
    have hFzk_L2 := memLp_two_comp_lipschitz hL.le hF_lip hzk_L2
    have hlyapk_int : Integrable
        (fun ω ↦ ssegPlusLyap F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ z_star k) μ := by
      simp_rw [ssegPlusLyap_def]
      exact int_add (int_add (int_mul _ (integrable_norm_sq hFzk_L2))
          (int_mul _ (integrable_inner hFzk_L2 (memLp_sub_fn hzk_L2 huk_L2))))
        (int_mul _ (integrable_norm_sq (memLp_sub_fn huk_L2 (memLp_const z_star))))
    rw [← integral_const_mul]
    refine integral_mono (int_mul _ (integrable_norm_sq hFzk_L2)) hlyapk_int fun ω ↦ ?_
    rw [ssegPlusLyap_def]
    exact ssegPlusLyap_lower_bound hL hr hD0 hF_mono hz_star (Nat.cast_nonneg k) _ _
  have hcomb :
      (D * (k : ℝ) ^ 2 / (2 * L)) * (1 - D * L / (r - 1)) *
          ∫ ω, ‖F (ssegPlusZ F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)‖ ^ 2 ∂μ ≤
        ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 + C_noise * ((k : ℝ) ^ 2 * ε) := by
    dsimp only [C_noise, M_step]; linarith [hLyap_k_lb, hIco, hstep0, hLyap0, hnoise0, hnoise_sum]
  rw [← le_div_iff₀' (by positivity : 0 < (D * (k : ℝ) ^ 2 / (2 * L)) * (1 - D * L / (r - 1)))]
    at hcomb
  refine hcomb.trans_eq ?_
  dsimp only [E₃]; field_simp [hL.ne', hD0.ne', hdenom_pos.ne', hk_pos.ne']

/-- Simplified `O(1 / k^2) + E_3 ε` expected rate for `0 < D ≤ (r - 1) / (2 * L)`, where
`1 - D * L / (r - 1) ≥ 1 / 2` yields the explicit factor `2 * L * (r ^ 3 - r ^ 2) / (D * k ^ 2)`. -/
theorem ssegPlus_expected_rate_half {F : H → H} {L r D E₁ E₂ : ℝ} (hL : 0 < L)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) (hF_mono : IsMonotoneOperator F)
    (hzero : (zeroSet (ofFun F)).Nonempty) (hr : 1 < r) (hD0 : 0 < D)
    (hD_half : D ≤ (r - 1) / (2 * L)) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    ∃ E₃ > 0, ∀ (ε : ℝ) (_ : 0 ≤ ε)
      (ζ ζHalf ζFull : ℕ → Ω → H) (ℱ : Filtration ℕ mΩ),
      IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ →
      (∀ k, MemLp (ζ k) 2 μ) →
      (∀ k, MemLp (ζHalf k) 2 μ) →
      (∀ k, MemLp (ζFull k) 2 μ) →
      (∀ k, 1 ≤ k → ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ ≤ E₁ * ε / (r * (k : ℝ))) →
      (∀ k, ∫ ω, ‖ζHalf k ω‖ ^ 2 ∂μ ≤ E₂ * ε / (r * ((k : ℝ) + r))) →
      (∀ k, ∫ ω, ‖ζFull k ω‖ ^ 2 ∂μ ≤ E₁ * ε / (r * ((k : ℝ) + 1))) →
      ∀ (z₀ : H) (k : ℕ), 1 ≤ k →
        ∫ ω, ‖F (ssegPlusZ F L r D (ζ · ω) (ζHalf · ω) (ζFull · ω) z₀ k)‖ ^ 2 ∂μ ≤
          (2 * L * (r ^ 3 - r ^ 2) / (D * (k : ℝ) ^ 2)) *
              (infDist z₀ (zeroSet (ofFun F))) ^ 2 +
            E₃ * ε := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hr3_pos : 0 < r ^ 3 - r ^ 2 := by
    rw [show r ^ 3 - r ^ 2 = r ^ 2 * (r - 1) by ring]
    exact mul_pos (sq_pos_of_pos (by linarith)) hr1
  have hDL2 : D * (2 * L) ≤ r - 1 := (le_div_iff₀ (by positivity)).mp hD_half
  have hD_hi : D < (r - 1) / L := by rw [lt_div_iff₀ hL]; nlinarith [mul_pos hD0 hL]
  obtain ⟨E₃, hE₃, hrate⟩ :=
    ssegPlus_expected_rate (μ := μ) hL hF_lip hF_mono hzero hr hD0 hD_hi hE₁ hE₂
  refine ⟨E₃, hE₃, fun ε hε ζ ζHalf ζFull ℱ hd hζ hζH hζF hσ hσH hσF z₀ k hk1 ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 - D * L / (r - 1) := by
    rw [le_sub_comm, div_le_iff₀ hr1]; linarith
  have hden_le : (1 / 2 : ℝ) * (D * (k : ℝ) ^ 2) ≤ D * (1 - D * L / (r - 1)) * (k : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf_le hD0.le)
      (sq_nonneg (k : ℝ))
    linarith
  have hcoef_le : L * (r ^ 3 - r ^ 2) / (D * (1 - D * L / (r - 1)) * (k : ℝ) ^ 2) ≤
      2 * L * (r ^ 3 - r ^ 2) / (D * (k : ℝ) ^ 2) :=
    (div_le_div_of_nonneg_left (mul_pos hL hr3_pos).le (by positivity)
      hden_le).trans_eq (by field_simp [hD0.ne', hk_pos.ne'])
  have h1 := hrate ε hε ζ ζHalf ζFull ℱ hd hζ hζH hζF hσ hσH hσF z₀ k hk1
  have h2 := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg (infDist z₀ (zeroSet (ofFun F))))
  linarith

end SSEGPlusRate

section SSEGPlusCounterexamples

private noncomputable def skew2D (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(c * z 1), c * z 0]

private lemma skew2D_zero (c : ℝ) : skew2D c 0 = 0 := by ext i; fin_cases i <;> simp [skew2D]

private lemma norm_skew2D_sq (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖skew2D c z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by
  simp only [skew2D, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]; ring

private lemma skew2D_lip {c : ℝ} (hc : 0 ≤ c) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖skew2D c x - skew2D c y‖ ≤ c * ‖x - y‖ := by
  rw [show skew2D c x - skew2D c y = skew2D c (x - y) by
    ext i; fin_cases i <;> simp [skew2D] <;> ring]
  exact le_of_sq_le_sq (by rw [norm_skew2D_sq]; ring_nf; rfl) (mul_nonneg hc (norm_nonneg _))

private lemma skew2D_mono (c : ℝ) : IsMonotoneOperator (skew2D c) := by
  rw [isMonotoneOperator_iff]; intro x y
  simp only [skew2D, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]; ring_nf; rfl

private lemma zeroSet_skew2D {c : ℝ} (hc : c ≠ 0) :
    zeroSet (ofFun (skew2D c)) = {(0 : EuclideanSpace ℝ (Fin 2))} := by
  ext z; simp only [zeroSet_ofFun, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by subst hz; exact skew2D_zero c⟩
  have h0 : (skew2D c z) 0 = 0 := by rw [hz]; rfl
  have h1 : (skew2D c z) 1 = 0 := by rw [hz]; rfl
  simp only [skew2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_eq_zero, mul_eq_zero, hc, false_or] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

private lemma skew2D_toLp (c a b : ℝ) :
    skew2D c (WithLp.toLp 2 ![a, b]) = WithLp.toLp 2 ![-(c * b), c * a] := by
  ext i; fin_cases i <;> simp [skew2D]

private lemma toLp2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![a₂, b₂] =
      WithLp.toLp 2 ![a₁ - a₂, b₁ - b₂] := by ext i; fin_cases i <;> simp

private lemma toLp2_add (a₁ b₁ a₂ b₂ : ℝ) :
    (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) + WithLp.toLp 2 ![a₂, b₂] =
      WithLp.toLp 2 ![a₁ + a₂, b₁ + b₂] := by ext i; fin_cases i <;> simp

private lemma toLp2_smul (t a b : ℝ) :
    t • (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![t * a, t * b] := by
  ext i; fin_cases i <;> simp

private lemma toLp2_eq_of_coords {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![a₂, b₂] := by
  subst ha; subst hb; rfl

private lemma infDist_toLp10_skew2D {c : ℝ} (hc : c ≠ 0) :
    infDist (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
      (zeroSet (ofFun (skew2D c))) = 1 := by
  rw [zeroSet_skew2D hc, infDist_singleton, dist_zero_right, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

private lemma ssegPlus_L1_step2_bound :
    ((1 : ℝ) * ((2 : ℝ) ^ 3 - (2 : ℝ) ^ 2) / ((1 : ℝ) * (2 : ℕ) ^ 2)) *
        (infDist (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
          (zeroSet (ofFun (skew2D 1)))) ^ 2 <
      ‖skew2D 1 (ssegPlusZ (skew2D 1) 1 2 1 0 0 0 (WithLp.toLp 2 ![1, 0]) 2)‖ ^ 2 := by
  rw [infDist_toLp10_skew2D one_ne_zero]
  let α : ℕ → ℝ := fun i ↦ 2 / ((i : ℝ) + 2)
  let β : ℕ → ℝ := fun _ ↦ 1 / (1 : ℝ); let C : ℕ → ℝ := fun _ ↦ 1 / (2 : ℝ)
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hz1 : ssegZ (skew2D 1) α β C 0 0 0 z₀ 1 = WithLp.toLp 2 ![1, -1] := by
    rw [ssegZ_succ, ssegZHalf_def, ssegZTilde_def, ssegZ_zero, ssegU_zero]
    simp only [α, β, z₀, Pi.zero_apply, add_zero, skew2D_toLp, toLp2_smul, toLp2_add, toLp2_sub]
    exact toLp2_eq_of_coords (by norm_num) (by norm_num)
  have hu1 : ssegU (skew2D 1) α β C 0 0 0 z₀ 1 = WithLp.toLp 2 ![1 / 2, -1 / 2] := by
    rw [ssegU_succ, ssegU_zero, hz1]
    simp only [C, z₀, Pi.zero_apply, add_zero, skew2D_toLp, toLp2_smul, toLp2_sub]
    exact toLp2_eq_of_coords (by norm_num) (by norm_num)
  have hzH1 : ssegZHalf (skew2D 1) α β C 0 0 0 z₀ 1 = WithLp.toLp 2 ![1 / 3, -1] := by
    rw [ssegZHalf_def, ssegZTilde_def, hz1, hu1]
    simp only [α, β, Pi.zero_apply, add_zero, skew2D_toLp, toLp2_smul, toLp2_add, toLp2_sub]
    exact toLp2_eq_of_coords (by norm_num) (by norm_num)
  have hz2 : ssegPlusZ (skew2D 1) 1 2 1 0 0 0 z₀ 2 = WithLp.toLp 2 ![-(1 / 3), -1] := by
    rw [ssegPlusZ_def, ssegZ_succ, ssegZTilde_def, hz1, hu1, hzH1]
    simp only [Pi.zero_apply, add_zero, skew2D_toLp, toLp2_smul, toLp2_add, toLp2_sub]
    exact toLp2_eq_of_coords (by norm_num) (by norm_num)
  rw [hz2, norm_skew2D_sq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]; norm_num

private lemma ssegPlus_L10_step1_bound :
    ((10 : ℝ) * ((2 : ℝ) ^ 3 - (2 : ℝ) ^ 2) / ((1 : ℝ) * (1 : ℕ) ^ 2)) *
        (infDist (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
          (zeroSet (ofFun (skew2D 10)))) ^ 2 <
      ‖skew2D 10 (ssegPlusZ (skew2D 10) 10 2 1 0 0 0 (WithLp.toLp 2 ![1, 0]) 1)‖ ^ 2 := by
  rw [infDist_toLp10_skew2D (by positivity : (10 : ℝ) ≠ 0)]
  have hz1 : ssegPlusZ (skew2D 10) 10 2 1 0 0 0 (WithLp.toLp 2 ![1, 0]) 1 =
      WithLp.toLp 2 ![(1 : ℝ), -1] := by
    rw [ssegPlusZ_def, ssegZ_succ, ssegZHalf_def, ssegZTilde_def, ssegZ_zero, ssegU_zero]
    simp only [Pi.zero_apply, add_zero, skew2D_toLp, toLp2_smul, toLp2_add, toLp2_sub]
    exact toLp2_eq_of_coords (by norm_num) (by norm_num)
  rw [hz1, norm_skew2D_sq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]; norm_num

/-- Counterexample to literal `coro:sseg+` (`Manuscript.tex:1391-1397`) at `L = 1`, `r = 2`,
`D = 1` (which satisfies `0 < D ≤ 1` and `D = (r - 1) / L`, missing the `(1 - D * L / (r - 1))`
denominator factor): on `EuclideanSpace ℝ (Fin 2)` with the `1`-Lipschitz monotone skew rotation
`F(x, y) = (-y, x)`, `z₀ = (1, 0)`, and deterministic noise `ζ = 0` (`ε = 0`), at `k = 2` we have
`‖F(z_2)‖^2 = 10 / 9 > 1 = L (r^3 - r^2) / (D * 2^2) * dist(z_0, zero(F))^2`. -/
theorem ssegPlus_D_le_one_L1_counterexample :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![-(z 1), z 0]
    let L : ℝ := 1
    let r : ℝ := 2
    let D : ℝ := 1
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧ IsMonotoneOperator F ∧ (zeroSet (ofFun F)).Nonempty ∧
    2 ≤ r ∧ 0 < D ∧ D ≤ 1 ∧
    (L * (r ^ 3 - r ^ 2) / (D * (2 : ℕ) ^ 2)) * (infDist z₀ (zeroSet (ofFun F))) ^ 2 <
      ‖F (ssegPlusZ F L r D 0 0 0 z₀ 2)‖ ^ 2 := by
  have hF_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 1), z 0]) = skew2D 1 := by
    ext z i; fin_cases i <;> simp [skew2D]
  change
      (∀ x y, ‖(fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 1), z 0]) x -
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 1), z 0]) y‖ ≤
        (1 : ℝ) * ‖x - y‖) ∧
      IsMonotoneOperator (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 1), z 0]) ∧
      (zeroSet (ofFun (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 1), z 0]))).Nonempty ∧
      (2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      ((1 : ℝ) * ((2 : ℝ) ^ 3 - (2 : ℝ) ^ 2) / ((1 : ℝ) * (2 : ℕ) ^ 2)) *
          (infDist (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
            (zeroSet (ofFun (fun z : EuclideanSpace ℝ (Fin 2) ↦
              WithLp.toLp 2 ![-(z 1), z 0])))) ^ 2 <
        ‖(fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 1), z 0])
          (ssegPlusZ (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 1), z 0])
            1 2 1 0 0 0 (WithLp.toLp 2 ![1, 0]) 2)‖ ^ 2
  rw [hF_eq]
  exact ⟨skew2D_lip zero_le_one, skew2D_mono 1, ⟨0, by simp [zeroSet_ofFun, skew2D_zero]⟩,
    le_rfl, zero_lt_one, le_rfl, ssegPlus_L1_step2_bound⟩

/-- Counterexample to literal `coro:sseg+` (`Manuscript.tex:1391-1397`) at `L = 10`, `r = 2`,
`D = 1` (which satisfies `0 < D ≤ 1` but violates `D < (r - 1) / L = 1 / 10`): on
`EuclideanSpace ℝ (Fin 2)` with `F(x, y) = (-10 y, 10 x)`, `z₀ = (1, 0)`, and deterministic
noise `ζ = 0` (`ε = 0`), at `k = 1` we have
`‖F(z_1)‖^2 = 200 > 40 = L (r^3 - r^2) / (D * 1^2) * dist(z_0, zero(F))^2`. -/
theorem ssegPlus_D_le_one_L10_counterexample :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![-(10 * z 1), 10 * z 0]
    let L : ℝ := 10
    let r : ℝ := 2
    let D : ℝ := 1
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧ IsMonotoneOperator F ∧ (zeroSet (ofFun F)).Nonempty ∧
    2 ≤ r ∧ 0 < D ∧ D ≤ 1 ∧
    (L * (r ^ 3 - r ^ 2) / (D * (1 : ℕ) ^ 2)) * (infDist z₀ (zeroSet (ofFun F))) ^ 2 <
      ‖F (ssegPlusZ F L r D 0 0 0 z₀ 1)‖ ^ 2 := by
  have hF_eq :
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(10 * z 1), 10 * z 0]) = skew2D 10 := rfl
  dsimp only; rw [hF_eq]
  exact ⟨skew2D_lip (by positivity), skew2D_mono 10, ⟨0, by simp [zeroSet_ofFun, skew2D_zero]⟩,
    le_rfl, zero_lt_one, le_rfl, ssegPlus_L10_step1_bound⟩

end SSEGPlusCounterexamples

/-! ## Stochastic Rademacher Non-Vacuity Witness on `Bool` -/

section SSEGNonVacuityWitness

/-- Non-vacuity witness on the nontrivial fair-coin probability space over `Bool`: for `H = ℝ`,
`F = id`, `L = 1`, `r = 2`, `D = 1 / 2`, `z₀ = 1`, `z_star = 0`, `ε = 4`, and Rademacher
half-step noise `ζHalf 0 = boolRademacher`, the oracle stream `ssegOracleSeq` is a genuine
`MeasureTheory.IsMartingaleDifference`, all variance and parameter hypotheses of `lem:sseglemma`,
`thm:ssegrate` (for `k ≥ 1`), and `coro:sseg+` hold simultaneously, and the step-`1` iterate has
strictly positive expected squared residual `∫ b, ‖F (ssegPlusZ ... b 1)‖ ^ 2 ∂μ = 1`. -/
theorem sseg_stochastic_rademacher_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (ζ ζHalf ζFull : ℕ → Bool → ℝ),
      IsMartingaleDifference (ssegOracleSeq ζ ζHalf ζFull) ℱ μ ∧
      (∀ k, MemLp (ζ k) 2 μ) ∧ (∀ k, MemLp (ζHalf k) 2 μ) ∧ (∀ k, MemLp (ζFull k) 2 μ) ∧
      (∀ k, 1 ≤ k → ∫ b, ‖ζ k b‖ ^ 2 ∂μ ≤ 1 * (4 : ℝ) / (2 * (k : ℝ))) ∧
      (∀ k, ∫ b, ‖ζHalf k b‖ ^ 2 ∂μ ≤ 1 * (4 : ℝ) / (2 * ((k : ℝ) + 2))) ∧
      (∀ k, ∫ b, ‖ζFull k b‖ ^ 2 ∂μ ≤ 1 * (4 : ℝ) / (2 * ((k : ℝ) + 1))) ∧
      ∫ b, ‖(fun x : ℝ ↦ x)
        (ssegPlusZ (fun x : ℝ ↦ x) 1 2 (1 / 2)
          (ζ · b) (ζHalf · b) (ζFull · b) 1 1)‖ ^ 2 ∂μ = 1 := by
  let : IsProbabilityMeasure boolFairMeasure := isProbabilityMeasure_boolFairMeasure
  let ζ : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let ζHalf : ℕ → Bool → ℝ := fun k b ↦ if k = 0 then boolRademacher b else 0
  let ζFull : ℕ → Bool → ℝ := fun _ _ ↦ 0
  refine ⟨boolFairMeasure, isProbabilityMeasure_boolFairMeasure, boolCutoffFiltration 2,
    ζ, ζHalf, ζFull, boolSingleRademacher_isMartingaleDifference 1
      (by ext b; simp [ssegOracleSeq_def, ζHalf]) (fun n hn ↦ ?_),
    fun _ ↦ memLp_const _, fun _ ↦ MemLp.of_discrete, fun _ ↦ memLp_const _,
    fun _ _ ↦ by simp only [ζ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]; positivity,
    fun k ↦ ?_,
    fun _ ↦ by simp only [ζFull, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]; positivity,
    ?_⟩
  · ext b; by_cases h0 : n % 3 = 0
    · simp [ssegOracleSeq_def, ζ, h0]
    · by_cases h1 : n % 3 = 1
      · simp [ssegOracleSeq_def, ζHalf, h1, show n / 3 ≠ 0 by omega]
      · simp [ssegOracleSeq_def, ζFull, h0, h1]
  · cases k with
    | zero => rw [integral_boolFairMeasure]; norm_num [ζHalf, boolRademacher_def]
    | succ _ =>
      simp only [ζHalf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]; positivity
  · simp only [integral_boolFairMeasure]
    norm_num [ζ, ζHalf, ζFull, boolRademacher_def, ssegPlusZ_def, ssegZ_succ, ssegZHalf_def,
      ssegZTilde_def, ssegZ_zero, ssegU_zero]

end SSEGNonVacuityWitness

end Papers.arxiv_2406_10793

end
