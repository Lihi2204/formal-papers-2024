module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.LagrangeSampling

/-!
# Sufficiency of the Lower Beurling Density Condition (Theorem 5)

Formalization of Theorem 5 (`\label{suff}`, `L1050`–`L1054`, `L1264`–`L1323`) from Section 3.2 of
`Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`): every
cylindrically separated set `Z ⊆ cylinderStrip` with `α / π < cylinderLowerBeurlingDensity Z` is
a sampling set for `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`
(`IsCylinderFockSamplingSet.of_lowerBeurlingDensity_gt`).

## Main declarations

- `IsCylinderFockSamplingSet.of_lowerBeurlingDensity_gt`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Theorem 5 (`L1050`–`L1054`, `L1264`–`L1323`):
  `IsCylinderFockSamplingSet.of_lowerBeurlingDensity_gt`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise

namespace Papers.arxiv_2412_21094

/-! ### Sufficiency of the Lower Beurling Density Condition (Theorem 5, `\label{suff}`) -/

private lemma tsum_mul_sq_le_tsum_sq_mul_tsum_sq {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha_sum : Summable (fun i ↦ a i ^ 2)) (hb_sum : Summable (fun i ↦ b i ^ 2)) :
    Summable (fun i ↦ a i * b i) ∧
      (∑' i : ι, a i * b i) ^ 2 ≤ (∑' i : ι, a i ^ 2) * (∑' i : ι, b i ^ 2) := by
  have hab_sum : Summable (fun i ↦ a i * b i) :=
    ((ha_sum.add hb_sum).div_const 2).of_nonneg_of_le (fun i ↦ mul_nonneg (ha i) (hb i))
      (fun i ↦ by nlinarith [sq_nonneg (a i - b i)])
  refine ⟨hab_sum, le_of_tendsto (hab_sum.hasSum.pow 2) (Eventually.of_forall fun s ↦ ?_)⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have ha_le : ∑ i ∈ s, a i ^ 2 ≤ ∑' i : ι, a i ^ 2 :=
    ha_sum.sum_le_tsum s (fun i _ ↦ sq_nonneg (a i))
  have hb_le : ∑ i ∈ s, b i ^ 2 ≤ ∑' i : ι, b i ^ 2 :=
    hb_sum.sum_le_tsum s (fun i _ ↦ sq_nonneg (b i))
  exact hcs.trans (mul_le_mul ha_le hb_le
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i)) (tsum_nonneg fun i ↦ sq_nonneg (a i)))

private lemma lagrange_kernel_tile_bound {α β Q C₁_G γ_plus : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hC₁_G : 0 < C₁_G) (hγ_plus : 0 < γ_plus)
    {ζ : ℤ → ℂ} (hZ : IsUniformlyCloseToStripLattice β Q ζ)
    (hG_up : ∀ z : ℂ, ‖cylinderWeierstrassProd β ζ z‖ * Real.exp (-(β / 2) * ‖z‖ ^ 2) ≤
      C₁_G * Real.exp (γ_plus * |z.im|)) :
    ∀ (n : ℤ) (z : ℂ),
      0 ≤ z.re → z.re < 1 → 0 ≤ z.im → z.im < Real.pi / α →
      ‖(cylinderWeierstrassProd β ζ z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z)))‖ ^ 2 *
        Real.exp (-α * ‖z‖ ^ 2) ≤
        (4 * (C₁_G * Real.exp ((β / 2) * (2 + Real.pi / α) ^ 2 +
          γ_plus * (2 + Real.pi / α) + ((β - α) / 2) * (2 + Real.pi / α) ^ 2)) /
          Classical.choose norm_one_sub_cexp_two_pi_I_ge) ^ 2 := by
  have hβ : 0 < β := hα.trans hαβ
  have hc₀_spec := Classical.choose_spec norm_one_sub_cexp_two_pi_I_ge
  let c₀ : ℝ := Classical.choose norm_one_sub_cexp_two_pi_I_ge
  have hc₀_pos : 0 < c₀ := hc₀_spec.1
  have hc₀ : ∀ u : ℂ, c₀ * min 1 ‖u - (round u.re : ℂ)‖ ≤
      ‖1 - Complex.exp (2 * Real.pi * Complex.I * u)‖ := hc₀_spec.2.2
  let R_bd : ℝ := 2 + Real.pi / α
  have hR_pos : 0 < R_bd := by dsimp [R_bd]; positivity
  let M_Ψ : ℝ := C₁_G * Real.exp ((β / 2) * R_bd ^ 2 + γ_plus * R_bd +
    ((β - α) / 2) * R_bd ^ 2)
  have hMΨ_pos : 0 < M_Ψ := by dsimp [M_Ψ]; positivity
  let Ψ : ℂ → ℂ := fun u ↦
    cylinderWeierstrassProd β ζ u * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * u ^ 2)
  have hΨ_diff : Differentiable ℂ Ψ := by
    have := differentiable_cylinderWeierstrassProd hZ; dsimp [Ψ]; fun_prop
  have hΨ_bd : ∀ u : ℂ, ‖u‖ ≤ R_bd → ‖Ψ u‖ ≤ M_Ψ := by
    intro u hu
    dsimp [Ψ]; rw [norm_mul, Complex.norm_exp]
    have hre_u2 : (-(((β - α : ℝ) : ℂ) / 2) * u ^ 2).re =
        -((β - α) / 2) * (u.re ^ 2 - u.im ^ 2) := by
      simp [sq, Complex.mul_re, Complex.mul_im]
    rw [hre_u2]
    have hGu : ‖cylinderWeierstrassProd β ζ u‖ ≤
        C₁_G * Real.exp ((β / 2) * ‖u‖ ^ 2 + γ_plus * |u.im|) := by
      calc ‖cylinderWeierstrassProd β ζ u‖
          = (‖cylinderWeierstrassProd β ζ u‖ * Real.exp (-(β / 2) * ‖u‖ ^ 2)) *
              Real.exp ((β / 2) * ‖u‖ ^ 2) := by rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ (C₁_G * Real.exp (γ_plus * |u.im|)) * Real.exp ((β / 2) * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hG_up u) (Real.exp_pos _).le
        _ = C₁_G * Real.exp ((β / 2) * ‖u‖ ^ 2 + γ_plus * |u.im|) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
    refine (mul_le_mul hGu le_rfl (Real.exp_pos _).le (by positivity)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁_G.le
    have hu_sq : ‖u‖ ^ 2 ≤ R_bd ^ 2 :=
      (sq_le_sq₀ (norm_nonneg u) hR_pos.le).mpr hu
    have him_le : |u.im| ≤ R_bd := (Complex.abs_im_le_norm u).trans hu
    have him_sq : u.im ^ 2 ≤ R_bd ^ 2 := by
      rw [← sq_abs u.im]; exact (sq_le_sq₀ (abs_nonneg u.im) hR_pos.le).mpr him_le
    have hba : 0 ≤ (β - α) / 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hu_sq (show 0 ≤ β / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left him_le hγ_plus.le
    have h3 := mul_le_mul_of_nonneg_left him_sq hba
    nlinarith [sq_nonneg u.re]
  intro n z hz_re0 hz_re1 hz_im0 hz_im1
  have hz_norm : ‖z‖ ≤ 1 + Real.pi / α := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = z.re + z.im := by rw [abs_of_nonneg hz_re0, abs_of_nonneg hz_im0]
      _ ≤ 1 + Real.pi / α := by linarith
  have hexp_z_le1 : Real.exp (-α * ‖z‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  let m : ℤ := round (ζ n - z).re
  let w₀ : ℂ := ζ n - (m : ℂ)
  have hden_ge : c₀ * min 1 ‖w₀ - z‖ ≤
      ‖1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z))‖ := by
    have h1 := hc₀ (ζ n - z)
    have hsub_eq : (ζ n - z) - (round (ζ n - z).re : ℂ) = w₀ - z := by dsimp [w₀, m]; ring
    rwa [hsub_eq] at h1
  have hquot_le : ‖Ψ z / (1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z)))‖ ≤
      4 * M_Ψ / c₀ := by
    by_cases hfar : 1 / 4 ≤ ‖w₀ - z‖
    · have hmin : (1 / 4 : ℝ) ≤ min 1 ‖w₀ - z‖ := le_min (by norm_num) hfar
      have hden_pos : 0 < c₀ * (1 / 4) := by positivity
      have hden_low : c₀ * (1 / 4) ≤
          ‖1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z))‖ :=
        (mul_le_mul_of_nonneg_left hmin hc₀_pos.le).trans hden_ge
      rw [norm_div]
      refine (div_le_div₀ hMΨ_pos.le (hΨ_bd z (by dsimp [R_bd]; linarith)) hden_pos
        hden_low).trans_eq ?_
      ring
    · push Not at hfar
      by_cases hwz : w₀ = z
      · have hden0 : 1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z)) = 0 := by
          have hsub : ζ n - z = (m : ℂ) := by dsimp [w₀] at hwz; linear_combination hwz
          rw [hsub, mul_comm (2 * (Real.pi : ℂ) * Complex.I),
            Complex.exp_int_mul_two_pi_mul_I, sub_self]
        rw [hden0, div_zero, norm_zero]; positivity
      · have hwz_pos : 0 < ‖w₀ - z‖ := norm_sub_pos_iff.mpr hwz
        have hmin : min 1 ‖w₀ - z‖ = ‖w₀ - z‖ := min_eq_right (by linarith)
        rw [hmin] at hden_ge
        have hw₀_mem : w₀ ∈ cylinderLift (Set.range ζ) :=
          mem_cylinderLift_iff.mpr ⟨ζ n, Set.mem_range_self n, -m, by dsimp [w₀]; push_cast; ring⟩
        have hΨw₀ : Ψ w₀ = 0 := by
          dsimp [Ψ]; rw [(cylinderWeierstrassProd_eq_zero_iff hZ w₀).mpr hw₀_mem, zero_mul]
        have hderiv_le : ∀ ξ ∈ Metric.closedBall w₀ (1 / 4), ‖deriv Ψ ξ‖ ≤ 4 * M_Ψ := by
          intro ξ hξ
          have hsph : ∀ u ∈ Metric.sphere ξ (1 / 4), ‖Ψ u‖ ≤ M_Ψ := by
            intro u hu
            rw [Metric.mem_sphere, dist_eq_norm] at hu
            rw [Metric.mem_closedBall, dist_eq_norm] at hξ
            refine hΨ_bd u ?_
            calc ‖u‖ = ‖(u - ξ) + (ξ - w₀) + (w₀ - z) + z‖ := by ring_nf
              _ ≤ ‖(u - ξ) + (ξ - w₀) + (w₀ - z)‖ + ‖z‖ := norm_add_le _ _
              _ ≤ ‖(u - ξ) + (ξ - w₀)‖ + ‖w₀ - z‖ + ‖z‖ := by
                  linarith [norm_add_le ((u - ξ) + (ξ - w₀)) (w₀ - z)]
              _ ≤ ‖u - ξ‖ + ‖ξ - w₀‖ + ‖w₀ - z‖ + ‖z‖ := by
                  linarith [norm_add_le (u - ξ) (ξ - w₀)]
              _ ≤ 1 / 4 + 1 / 4 + 1 / 4 + (1 + Real.pi / α) := by linarith
              _ ≤ R_bd := by dsimp [R_bd]; linarith
          have hcd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
            (by norm_num : (0 : ℝ) < 1 / 4) hΨ_diff.diffContOnCl hsph
          refine hcd.trans_eq ?_; ring
        have hlip : ‖Ψ z‖ ≤ (4 * M_Ψ) * ‖w₀ - z‖ := by
          have hz_mem : z ∈ Metric.closedBall w₀ (1 / 4) := by
            rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hfar.le
          have hmv := (convex_closedBall w₀ (1 / 4)).norm_image_sub_le_of_norm_deriv_le
            (fun ξ _ ↦ hΨ_diff.differentiableAt) hderiv_le
            (Metric.mem_closedBall_self (by norm_num)) hz_mem
          rwa [hΨw₀, sub_zero, norm_sub_rev] at hmv
        rw [norm_div]
        refine (div_le_div₀ (by positivity) hlip (by positivity) hden_ge).trans_eq ?_
        field_simp [hc₀_pos.ne', hwz_pos.ne']
  calc ‖Ψ z / (1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z)))‖ ^ 2 *
        Real.exp (-α * ‖z‖ ^ 2)
      ≤ (4 * M_Ψ / c₀) ^ 2 * 1 :=
        mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hquot_le)
          hexp_z_le1 (Real.exp_pos _).le (by positivity)
    _ = _ := by dsimp [M_Ψ, R_bd, c₀]; ring

private lemma tile_lintegral_bound_of_sampling_series {α β Q C₁_G γ_plus c₁_d γ_d : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hQ : 0 ≤ Q)
    (hC₁_G : 0 < C₁_G) (hγ_plus : 0 < γ_plus) (hc₁_d : 0 < c₁_d) (hγ_d : 0 < γ_d) :
    ∃ C_tile > 0, ∀ {ζ : ℤ → ℂ},
      IsUniformlyCloseToStripLattice β Q ζ →
      IsCylinderSeparated (Set.range ζ) →
      Function.Injective ζ →
      (∀ z : ℂ, ‖cylinderWeierstrassProd β ζ z‖ * Real.exp (-(β / 2) * ‖z‖ ^ 2) ≤
        C₁_G * Real.exp (γ_plus * |z.im|)) →
      (∀ n : ℤ, c₁_d * Real.exp (-γ_d * |(ζ n).im|) ≤
        ‖deriv (cylinderWeierstrassProd β ζ) (ζ n)‖ * Real.exp (-(β / 2) * ‖ζ n‖ ^ 2)) →
      ∀ {F : ℂ → ℂ}, MemCylinderFockInf α 0 F →
        (∫⁻ z in {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < Real.pi / α},
            ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))) ≤
          ENNReal.ofReal (C_tile * ∑' n : ℤ,
            (‖F (ζ n)‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2)) *
              Real.exp (-(β - α) * (ζ n).im ^ 2 + 2 * γ_d * |(ζ n).im|)) := by
  have hβ : 0 < β := hα.trans hαβ
  have hba_pos : 0 < β - α := by linarith
  obtain ⟨B_q0, hBq0_pos, hBq0⟩ := exists_uniform_tsum_exp_neg_quad_shift
    (show 0 < (β - α) / 2 by positivity) le_rfl (div_pos Real.pi_pos hβ)
  obtain ⟨B_q1, hBq1_pos, hBq1⟩ := exists_uniform_tsum_exp_neg_quad_shift
    (show 0 < (β - α) / 2 by positivity) (show 0 ≤ 2 * γ_d by positivity) (div_pos Real.pi_pos hβ)
  let M_ker0 : ℝ :=
    (4 * (C₁_G * Real.exp ((β / 2) * (2 + Real.pi / α) ^ 2 +
      γ_plus * (2 + Real.pi / α) + ((β - α) / 2) * (2 + Real.pi / α) ^ 2)) /
      Classical.choose norm_one_sub_cexp_two_pi_I_ge) ^ 2
  have hc₀_pos : 0 < Classical.choose norm_one_sub_cexp_two_pi_I_ge :=
    (Classical.choose_spec norm_one_sub_cexp_two_pi_I_ge).1
  have hMker0_pos : 0 < M_ker0 := by dsimp [M_ker0]; positivity
  let C_a : ℝ := (2 * Real.pi * Real.exp ((β - α) / 2) / c₁_d) ^ 2
  let C_b : ℝ := M_ker0 * (Real.exp ((β - α) * Q ^ 2) * B_q0)
  let C_tile : ℝ := (Real.pi / α) * C_b * C_a
  refine ⟨C_tile, by dsimp [C_tile, C_a, C_b]; positivity,
    fun {ζ} hZ hsep hinj hG_up hGd_lo {F} hF ↦ ?_⟩
  have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ
  have hIm := fun n ↦ (hZ'.2.2 n).2
  have hRe := fun n ↦ (hZ'.2.2 n).1
  have hker_bd := lagrange_kernel_tile_bound hα hαβ hC₁_G hγ_plus hZ hG_up
  let Ω_α : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < Real.pi / α}
  have hΩ_meas : MeasurableSet Ω_α := by
    have heq : Ω_α = (Complex.re ⁻¹' Ico 0 1) ∩ (Complex.im ⁻¹' Ico 0 (Real.pi / α)) := by
      ext z; simp [Ω_α, Ico, and_assoc]
    rw [heq]
    exact (continuous_re.measurable measurableSet_Ico).inter
      (continuous_im.measurable measurableSet_Ico)
  have hΩ_vol : volume Ω_α = ENNReal.ofReal (Real.pi / α) := by
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' Ω_α =
        Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) (Real.pi / α) := by
      ext p; simp [Ω_α, Ico, and_assoc]
    rw [← Complex.volume_preserving_equiv_real_prod.symm.measure_preimage hΩ_meas.nullMeasurableSet,
      hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      sub_zero, sub_zero, ENNReal.ofReal_one, one_mul]
  let a : ℤ → ℝ := fun n ↦
    (2 * Real.pi * Real.exp ((β - α) / 2) / c₁_d) *
      (‖F (ζ n)‖ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2)) *
      Real.exp (-((β - α) / 2) * (ζ n).im ^ 2 + γ_d * |(ζ n).im|)
  have ha_nn : ∀ n : ℤ, 0 ≤ a n := fun n ↦ by dsimp [a]; positivity
  have ha_sq_eq : ∀ n : ℤ, a n ^ 2 =
      C_a * (‖F (ζ n)‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2)) *
        Real.exp (-(β - α) * (ζ n).im ^ 2 + 2 * γ_d * |(ζ n).im|) := fun n ↦ by
    dsimp [a, C_a]
    rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 1
    · congr 1
      · congr 1; congr 1; ring
    · congr 1; ring
  have ha_sq_sum : Summable (fun n : ℤ ↦ a n ^ 2) := by
    let C_F : ℝ := cylinderFockInfNorm α F + 1
    have hCF_pos : 0 < C_F := by have := cylinderFockInfNorm_nonneg α F; dsimp [C_F]; linarith
    have hF_bd : ∀ n : ℤ, ‖F (ζ n)‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2) ≤ C_F ^ 2 := fun n ↦ by
      have h1 : ‖F (ζ n)‖ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2) ≤ C_F :=
        (hF.norm_mul_exp_le (ζ n)).trans (by dsimp [C_F]; linarith)
      have hsq := (sq_le_sq₀ (by positivity) hCF_pos.le).mpr h1
      rwa [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
        show (2 : ℝ) * (-(α / 2) * ‖ζ n‖ ^ 2) = -α * ‖ζ n‖ ^ 2 by ring] at hsq
    let C_sh1 : ℝ := Real.exp ((β - α) * Q ^ 2 + (2 * γ_d) * Q)
    refine (((hBq1 0).1.mul_left (C_a * C_F ^ 2 * C_sh1)).of_nonneg_of_le
      (fun n ↦ sq_nonneg (a n)) fun n ↦ ?_)
    rw [ha_sq_eq n]
    have h1 := mul_le_mul_of_nonneg_left (hF_bd n) (show 0 ≤ C_a by dsimp [C_a]; positivity)
    have h2 := exp_neg_quad_im_le_shift hba_pos (show 0 ≤ 2 * γ_d by positivity)
      (div_pos Real.pi_pos hβ) hQ (hIm n)
    calc C_a * (‖F (ζ n)‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2)) *
          Real.exp (-(β - α) * (ζ n).im ^ 2 + 2 * γ_d * |(ζ n).im|)
        ≤ (C_a * C_F ^ 2) * (C_sh1 *
            Real.exp (-((β - α) / 2) * (0 - (Real.pi / β) * (n : ℝ)) ^ 2 +
              (2 * γ_d) * |0 - (Real.pi / β) * (n : ℝ)|)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by dsimp [C_a]; positivity)
      _ = (C_a * C_F ^ 2 * C_sh1) * _ := by ring
  let b : ℂ → ℤ → ℝ := fun z n ↦
    Real.exp (-((β - α) / 2) * (ζ n).im ^ 2) *
      (‖(cylinderWeierstrassProd β ζ z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z)))‖ *
        Real.exp (-(α / 2) * ‖z‖ ^ 2))
  have hb_nn : ∀ (z : ℂ) (n : ℤ), 0 ≤ b z n := fun z n ↦ by dsimp [b]; positivity
  have hb_sq_bd : ∀ z ∈ Ω_α, Summable (fun n : ℤ ↦ b z n ^ 2) ∧
      (∑' n : ℤ, b z n ^ 2) ≤ C_b := by
    intro z hz
    have hpt : ∀ n : ℤ, b z n ^ 2 ≤ M_ker0 * Real.exp (-(β - α) * (ζ n).im ^ 2) := by
      intro n
      dsimp [b]
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat,
        show (2 : ℝ) * (-((β - α) / 2) * (ζ n).im ^ 2) = -(β - α) * (ζ n).im ^ 2 by ring,
        show (2 : ℝ) * (-(α / 2) * ‖z‖ ^ 2) = -α * ‖z‖ ^ 2 by ring, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hker_bd n z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2) (Real.exp_pos _).le
    let C_sh0 : ℝ := Real.exp ((β - α) * Q ^ 2 + 0 * Q)
    have hdom : Summable (fun n : ℤ ↦ (M_ker0 * C_sh0) *
        Real.exp (-((β - α) / 2) * (0 - (Real.pi / β) * (n : ℝ)) ^ 2 +
          0 * |0 - (Real.pi / β) * (n : ℝ)|)) :=
      (hBq0 0).1.mul_left (M_ker0 * C_sh0)
    have hpt2 : ∀ n : ℤ, b z n ^ 2 ≤ (M_ker0 * C_sh0) *
        Real.exp (-((β - α) / 2) * (0 - (Real.pi / β) * (n : ℝ)) ^ 2 +
          0 * |0 - (Real.pi / β) * (n : ℝ)|) := fun n ↦
      (hpt n).trans (by
        calc M_ker0 * Real.exp (-(β - α) * (ζ n).im ^ 2)
            = M_ker0 * Real.exp (-(β - α) * (ζ n).im ^ 2 + 0 * |(ζ n).im|) := by ring_nf
          _ ≤ M_ker0 * (C_sh0 *
                Real.exp (-((β - α) / 2) * (0 - (Real.pi / β) * (n : ℝ)) ^ 2 +
                  0 * |0 - (Real.pi / β) * (n : ℝ)|)) :=
              mul_le_mul_of_nonneg_left
                (exp_neg_quad_im_le_shift hba_pos le_rfl (div_pos Real.pi_pos hβ) hQ (hIm n))
                hMker0_pos.le
          _ = (M_ker0 * C_sh0) * _ := by ring)
    have hsum_b : Summable (fun n : ℤ ↦ b z n ^ 2) :=
      hdom.of_nonneg_of_le (fun n ↦ sq_nonneg (b z n)) hpt2
    refine ⟨hsum_b, (Summable.tsum_le_tsum hpt2 hsum_b hdom).trans ?_⟩
    rw [tsum_mul_left]
    have hCsh0 : C_sh0 = Real.exp ((β - α) * Q ^ 2) := by dsimp [C_sh0]; ring_nf
    rw [hCsh0, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hBq0 0).2 (Real.exp_pos _).le) hMker0_pos.le
  have hpt_F : ∀ z ∈ Ω_α, z ∉ cylinderLift (Set.range ζ) →
      ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) ≤ C_b * ∑' n : ℤ, a n ^ 2 := by
    intro z hz hz_lift
    have hhas := cylinderWeierstrass_sampling_series_hasSum_nuZero hα hαβ hZ hsep hinj hF z
    have hterm_le : ∀ n : ℤ,
        ‖cylinderWeierstrassLagrangeTerm α β ζ F n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
          a n * b z n := by
      intro n
      have hre_zn2 : (((β - α : ℝ) : ℂ) / 2 * (ζ n) ^ 2).re =
          ((β - α) / 2) * ((ζ n).re ^ 2 - (ζ n).im ^ 2) := by
        simp [sq, Complex.mul_re, Complex.mul_im]
      have hre_le1 : (ζ n).re ^ 2 ≤ 1 := by
        have h1 := (hRe n).1; have h2 := (hRe n).2; nlinarith
      have hnorm_sq_eq : ‖ζ n‖ ^ 2 = (ζ n).re ^ 2 + (ζ n).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      have hd_pos : 0 < c₁_d * Real.exp (-γ_d * |(ζ n).im| + (β / 2) * ‖ζ n‖ ^ 2) := by positivity
      have hd_low : c₁_d * Real.exp (-γ_d * |(ζ n).im| + (β / 2) * ‖ζ n‖ ^ 2) ≤
          ‖deriv (cylinderWeierstrassProd β ζ) (ζ n)‖ := by
        have h1 := mul_le_mul_of_nonneg_right (hGd_lo n) (Real.exp_pos ((β / 2) * ‖ζ n‖ ^ 2)).le
        rw [mul_assoc, ← Real.exp_add] at h1
        refine h1.trans_eq ?_
        rw [mul_assoc, ← Real.exp_add,
          show -(β / 2) * ‖ζ n‖ ^ 2 + (β / 2) * ‖ζ n‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one]
      have h2pi : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      have hnot_node : ∀ m : ℤ, z ≠ ζ n + (m : ℂ) := fun m hm ↦
        hz_lift (mem_cylinderLift_iff.mpr ⟨ζ n, Set.mem_range_self n, m, hm⟩)
      rw [cylinderWeierstrassLagrangeTerm_of_not_mem α β ζ F hnot_node,
        mul_div_assoc, norm_mul, norm_mul, norm_mul, h2pi, Complex.norm_exp, hre_zn2]
      have hnum_up : 2 * Real.pi * ‖F (ζ n)‖ *
          Real.exp (((β - α) / 2) * ((ζ n).re ^ 2 - (ζ n).im ^ 2)) ≤
          (2 * Real.pi * Real.exp ((β - α) / 2)) *
            (‖F (ζ n)‖ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2)) *
            Real.exp (-(β - α) * (ζ n).im ^ 2 + (β / 2) * ‖ζ n‖ ^ 2) := by
        have hexp_eq : Real.exp (((β - α) / 2) * ((ζ n).re ^ 2 - (ζ n).im ^ 2)) =
            Real.exp (-(α / 2) * ‖ζ n‖ ^ 2) *
              Real.exp (-(β - α) * (ζ n).im ^ 2 + (β / 2) * ‖ζ n‖ ^ 2) := by
          rw [← Real.exp_add]; congr 1; rw [hnorm_sq_eq]; ring
        rw [hexp_eq]
        have h1 : (1 : ℝ) ≤ Real.exp ((β - α) / 2) := Real.one_le_exp (by linarith)
        calc 2 * Real.pi * ‖F (ζ n)‖ *
              (Real.exp (-(α / 2) * ‖ζ n‖ ^ 2) *
                Real.exp (-(β - α) * (ζ n).im ^ 2 + (β / 2) * ‖ζ n‖ ^ 2))
            = (2 * Real.pi * 1) * (‖F (ζ n)‖ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2)) *
                Real.exp (-(β - α) * (ζ n).im ^ 2 + (β / 2) * ‖ζ n‖ ^ 2) := by ring
          _ ≤ (2 * Real.pi * Real.exp ((β - α) / 2)) *
                (‖F (ζ n)‖ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2)) *
                Real.exp (-(β - α) * (ζ n).im ^ 2 + (β / 2) * ‖ζ n‖ ^ 2) := by
              gcongr
      have hdiv_le : (2 * Real.pi * ‖F (ζ n)‖ *
            Real.exp (((β - α) / 2) * ((ζ n).re ^ 2 - (ζ n).im ^ 2))) /
            ‖deriv (cylinderWeierstrassProd β ζ) (ζ n)‖ ≤
          (2 * Real.pi * Real.exp ((β - α) / 2) / c₁_d) *
            (‖F (ζ n)‖ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2)) *
            Real.exp (-(β - α) * (ζ n).im ^ 2 + γ_d * |(ζ n).im|) := by
        refine (div_le_div₀ (by positivity) hnum_up hd_pos hd_low).trans_eq ?_
        have hexp_split : Real.exp (-(β - α) * (ζ n).im ^ 2 + (β / 2) * ‖ζ n‖ ^ 2) /
            Real.exp (-γ_d * |(ζ n).im| + (β / 2) * ‖ζ n‖ ^ 2) =
            Real.exp (-(β - α) * (ζ n).im ^ 2 + γ_d * |(ζ n).im|) := by
          rw [← Real.exp_sub]; congr 1; ring
        calc ((2 * Real.pi * Real.exp ((β - α) / 2)) *
                (‖F (ζ n)‖ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2)) *
                Real.exp (-(β - α) * (ζ n).im ^ 2 + (β / 2) * ‖ζ n‖ ^ 2)) /
              (c₁_d * Real.exp (-γ_d * |(ζ n).im| + (β / 2) * ‖ζ n‖ ^ 2))
            = (2 * Real.pi * Real.exp ((β - α) / 2) / c₁_d) *
                (‖F (ζ n)‖ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2)) *
                (Real.exp (-(β - α) * (ζ n).im ^ 2 + (β / 2) * ‖ζ n‖ ^ 2) /
                  Real.exp (-γ_d * |(ζ n).im| + (β / 2) * ‖ζ n‖ ^ 2)) := by ring
          _ = _ := by rw [hexp_split]
      rw [norm_div, norm_mul (deriv (cylinderWeierstrassProd β ζ) (ζ n)),
        show 2 * Real.pi * ‖F (ζ n)‖ *
            Real.exp (((β - α) / 2) * ((ζ n).re ^ 2 - (ζ n).im ^ 2)) *
            (‖cylinderWeierstrassProd β ζ z *
              Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖ /
              (‖deriv (cylinderWeierstrassProd β ζ) (ζ n)‖ *
                ‖1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z))‖)) *
            Real.exp (-(α / 2) * ‖z‖ ^ 2) =
          ((2 * Real.pi * ‖F (ζ n)‖ *
            Real.exp (((β - α) / 2) * ((ζ n).re ^ 2 - (ζ n).im ^ 2))) /
            ‖deriv (cylinderWeierstrassProd β ζ) (ζ n)‖) *
            ‖(cylinderWeierstrassProd β ζ z *
              Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) /
              (1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z)))‖ *
            Real.exp (-(α / 2) * ‖z‖ ^ 2) by rw [norm_div]; ring]
      have hker_nn : 0 ≤ ‖(cylinderWeierstrassProd β ζ z *
          Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z)))‖ := norm_nonneg _
      have hmul_le := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdiv_le hker_nn)
        (Real.exp_pos (-(α / 2) * ‖z‖ ^ 2)).le
      refine hmul_le.trans_eq ?_
      dsimp [a, b]
      have hexp2 : Real.exp (-(β - α) * (ζ n).im ^ 2 + γ_d * |(ζ n).im|) =
          Real.exp (-((β - α) / 2) * (ζ n).im ^ 2 + γ_d * |(ζ n).im|) *
            Real.exp (-((β - α) / 2) * (ζ n).im ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp2]; ring
    obtain ⟨hab_sum, hcs⟩ := tsum_mul_sq_le_tsum_sq_mul_tsum_sq ha_nn (hb_nn z)
      ha_sq_sum (hb_sq_bd z hz).1
    have hnorm_le : ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤ ∑' n : ℤ, a n * b z n := by
      rw [← hhas.tsum_eq]
      have hsum_term : Summable (fun n : ℤ ↦ ‖cylinderWeierstrassLagrangeTerm α β ζ F n z‖ *
          Real.exp (-(α / 2) * ‖z‖ ^ 2)) :=
        hab_sum.of_nonneg_of_le (fun n ↦ by positivity) hterm_le
      calc ‖∑' n : ℤ, cylinderWeierstrassLagrangeTerm α β ζ F n z‖ *
            Real.exp (-(α / 2) * ‖z‖ ^ 2)
          ≤ (∑' n : ℤ, ‖cylinderWeierstrassLagrangeTerm α β ζ F n z‖) *
              Real.exp (-(α / 2) * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hhas.summable.norm)
              (Real.exp_pos _).le
        _ = ∑' n : ℤ, ‖cylinderWeierstrassLagrangeTerm α β ζ F n z‖ *
              Real.exp (-(α / 2) * ‖z‖ ^ 2) := tsum_mul_right.symm
        _ ≤ ∑' n : ℤ, a n * b z n := Summable.tsum_le_tsum hterm_le hsum_term hab_sum
    have hsq := (sq_le_sq₀ (by positivity) (tsum_nonneg fun n ↦ mul_nonneg (ha_nn n) (hb_nn z
      n))).mpr
      hnorm_le
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (-(α / 2) * ‖z‖ ^ 2) = -α * ‖z‖ ^ 2 by ring] at hsq
    calc ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)
        ≤ (∑' n : ℤ, a n * b z n) ^ 2 := hsq
      _ ≤ (∑' n : ℤ, a n ^ 2) * (∑' n : ℤ, b z n ^ 2) := hcs
      _ ≤ (∑' n : ℤ, a n ^ 2) * C_b :=
          mul_le_mul_of_nonneg_left (hb_sq_bd z hz).2 (tsum_nonneg fun _ ↦ sq_nonneg _)
      _ = C_b * ∑' n : ℤ, a n ^ 2 := mul_comm _ _
  have hae_not_lift : ∀ᵐ z ∂volume, z ∉ cylinderLift (Set.range ζ) := by
    have hcnt : (cylinderLift (Set.range ζ)).Countable := by
      have heq : cylinderLift (Set.range ζ) =
          ⋃ m : ℤ, (fun w : ℂ ↦ w + (m : ℂ)) '' Set.range ζ := by
        ext z
        constructor
        · intro hz'
          obtain ⟨_, ⟨n, rfl⟩, m, rfl⟩ := mem_cylinderLift_iff.mp hz'
          exact Set.mem_iUnion.mpr ⟨m, ⟨ζ n, Set.mem_range_self n, rfl⟩⟩
        · intro hz'
          obtain ⟨m, w, ⟨n, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hz'
          exact mem_cylinderLift_iff.mpr ⟨ζ n, Set.mem_range_self n, m, rfl⟩
      rw [heq]; exact Set.countable_iUnion fun _ ↦ (Set.countable_range ζ).image _
    exact compl_mem_ae_iff.mpr (hcnt.measure_zero volume)
  calc (∫⁻ z in Ω_α, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)))
      ≤ ∫⁻ _ in Ω_α, ENNReal.ofReal (C_b * ∑' n : ℤ, a n ^ 2) := by
        refine setLIntegral_mono_ae aemeasurable_const ?_
        filter_upwards [hae_not_lift] with z hzl hz
        exact ENNReal.ofReal_le_ofReal (hpt_F z hz hzl)
    _ = ENNReal.ofReal (C_b * ∑' n : ℤ, a n ^ 2) * volume Ω_α := setLIntegral_const Ω_α _
    _ = ENNReal.ofReal ((Real.pi / α) * C_b * ∑' n : ℤ, a n ^ 2) := by
        rw [hΩ_vol, ← ENNReal.ofReal_mul (by dsimp [C_b]; positivity)]
        congr 1; ring
    _ = ENNReal.ofReal (C_tile * ∑' n : ℤ,
          (‖F (ζ n)‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2)) *
            Real.exp (-(β - α) * (ζ n).im ^ 2 + 2 * γ_d * |(ζ n).im|)) := by
        have hsum_a : ∑' n : ℤ, a n ^ 2 = C_a * ∑' n : ℤ,
            (‖F (ζ n)‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2)) *
              Real.exp (-(β - α) * (ζ n).im ^ 2 + 2 * γ_d * |(ζ n).im|) := by
          simp_rw [ha_sq_eq, mul_assoc, tsum_mul_left]
        rw [hsum_a]; dsimp [C_tile]; congr 1; ring

private lemma summable_exp_quad_linear_mul_of_subseq {α β γ_d : ℝ}
    (hαβ : α < β) {Z₀ : Set ℂ} {ζ : ℤ → ℂ}
    (hinj : Function.Injective ζ) (hrange_sub : Set.range ζ ⊆ Z₀)
    {g : ℂ → ℝ} (hg_nn : ∀ z, 0 ≤ g z)
    (hsum_Z₀ : Summable (fun u : Z₀ ↦ g u)) (m : ℤ) :
    Summable (fun j : ℤ ↦ g (ζ j) *
      Real.exp (-(β - α) * ((ζ j).im - (Real.pi / α) * (m : ℝ)) ^ 2 +
        2 * γ_d * |(ζ j).im - (Real.pi / α) * (m : ℝ)|)) := by
  have hba : 0 < β - α := sub_pos.mpr hαβ
  have hdom_j : Summable (fun j : ℤ ↦ Real.exp (γ_d ^ 2 / (β - α)) * g (ζ j)) := by
    have hdom_Z₀ : Summable (fun u : Z₀ ↦ Real.exp (γ_d ^ 2 / (β - α)) * g u) :=
      hsum_Z₀.mul_left _
    let f_inj : ℤ → Z₀ := fun j ↦ ⟨ζ j, hrange_sub ⟨j, rfl⟩⟩
    have hf_inj : Function.Injective f_inj := fun j₁ j₂ h ↦ hinj (congrArg Subtype.val h)
    exact hdom_Z₀.comp_injective hf_inj
  refine hdom_j.of_nonneg_of_le (fun _ ↦ mul_nonneg (hg_nn _) (Real.exp_pos _).le) fun j ↦ ?_
  rw [mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hg_nn _)
  have hsq : 0 ≤ (Real.sqrt (β - α) * |(ζ j).im - (Real.pi / α) * (m : ℝ)| -
      γ_d / Real.sqrt (β - α)) ^ 2 := sq_nonneg _
  have hsq_rt : Real.sqrt (β - α) ^ 2 = β - α := Real.sq_sqrt hba.le
  have hne_rt : Real.sqrt (β - α) ≠ 0 := (Real.sqrt_pos.mpr hba).ne'
  have h1 : (Real.sqrt (β - α) * |(ζ j).im - (Real.pi / α) * (m : ℝ)| -
      γ_d / Real.sqrt (β - α)) ^ 2 =
      (β - α) * ((ζ j).im - (Real.pi / α) * (m : ℝ)) ^ 2 -
        2 * γ_d * |(ζ j).im - (Real.pi / α) * (m : ℝ)| + γ_d ^ 2 / (β - α) := by
    calc _ = Real.sqrt (β - α) ^ 2 * |(ζ j).im - (Real.pi / α) * (m : ℝ)| ^ 2 -
          2 * (Real.sqrt (β - α) * (γ_d / Real.sqrt (β - α))) *
            |(ζ j).im - (Real.pi / α) * (m : ℝ)| +
          γ_d ^ 2 / Real.sqrt (β - α) ^ 2 := by ring
      _ = _ := by rw [hsq_rt, mul_div_cancel₀ _ hne_rt, sq_abs]
  linarith

private lemma cylinder_tile_sum_le {α β Q Q₁ δ C_tile γ_d : ℝ}
    (hpos : 0 < α) (hαβ : α < β) (hQ₁ : 0 ≤ Q₁) (hδ : 0 < δ)
    (hC_tile : 0 < C_tile)
    {Z₀ : Set ℂ} (hZ₀_ud' : Metric.IsUniformlyDiscreteWith δ (cylinderLift Z₀))
    {ζ : ℤ → ℂ} (hinj : Function.Injective ζ) (hrange_sub : Set.range ζ ⊆ Z₀)
    (hZ_close : IsUniformlyCloseToStripLattice β Q ζ)
    (hQ₁_eq : Q₁ = Q + Real.pi / β)
    (htile_bd : ∀ {ζ' : ℤ → ℂ},
      IsUniformlyCloseToStripLattice β Q₁ ζ' →
      Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range ζ')) →
      Function.Injective ζ' →
      ∀ {F' : ℂ → ℂ}, MemCylinderFockInf α 0 F' →
        (∫⁻ z in {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < Real.pi / α},
            ENNReal.ofReal (‖F' z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))) ≤
          ENNReal.ofReal (C_tile * ∑' n : ℤ,
            (‖F' (ζ' n)‖ ^ 2 * Real.exp (-α * ‖ζ' n‖ ^ 2)) *
              Real.exp (-(β - α) * (ζ' n).im ^ 2 + 2 * γ_d * |(ζ' n).im|)))
    {F : ℂ → ℂ} (hFm_inf : MemCylinderFockInf α 0 F)
    (hsum_Z₀ : Summable (fun u : Z₀ ↦ ‖F u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2))) (m : ℤ) :
    (∫⁻ z in {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < Real.pi / α},
        ENNReal.ofReal (‖F (z + (((m : ℝ) * (Real.pi / α) : ℝ) : ℂ) * Complex.I)‖ ^ 2 *
          Real.exp (-α * ‖z + (((m : ℝ) * (Real.pi / α) : ℝ) : ℂ) * Complex.I‖ ^ 2))) ≤
      ENNReal.ofReal C_tile * ∑' j : ℤ,
        ENNReal.ofReal (‖F (ζ j)‖ ^ 2 * Real.exp (-α * ‖ζ j‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-(β - α) * ((ζ j).im - (Real.pi / α) * (m : ℝ)) ^ 2 +
            2 * γ_d * |(ζ j).im - (Real.pi / α) * (m : ℝ)|)) := by
  let w_m : ℂ := (((m : ℝ) * (Real.pi / α) : ℝ) : ℂ) * Complex.I
  let g : ℂ → ℝ := fun z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)
  have hβ : 0 < β := hpos.trans hαβ
  have hZ_close' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ_close
  have hIm_ζ := fun n ↦ (hZ_close'.2.2 n).2
  have hRe_ζ := fun n ↦ (hZ_close'.2.2 n).1
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ by dsimp [g]; positivity
  let k_m : ℤ := ⌊(β / α) * (m : ℝ)⌋
  let ζ_m : ℤ → ℂ := fun n ↦ ζ (n + k_m) - w_m
  have hZ_m : IsUniformlyCloseToStripLattice β Q₁ ζ_m := by
    rw [isUniformlyCloseToStripLattice_def]
    refine ⟨hβ, hQ₁, fun n ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
    · simpa [ζ_m, w_m] using (hRe_ζ (n + k_m)).1
    · simpa [ζ_m, w_m] using (hRe_ζ (n + k_m)).2
    · have him_eq : (ζ_m n).im - (Real.pi / β) * (n : ℝ) =
          ((ζ (n + k_m)).im - (Real.pi / β) * ((n + k_m : ℤ) : ℝ)) +
            ((Real.pi / β) * (k_m : ℝ) - (m : ℝ) * (Real.pi / α)) := by
        simp only [ζ_m, w_m, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
          add_zero, Int.cast_add]
        ring
      have hkm_lo : (m : ℝ) * (Real.pi / α) - Real.pi / β ≤ (Real.pi / β) * (k_m : ℝ) := by
        have h1 : (β / α) * (m : ℝ) - 1 ≤ (k_m : ℝ) := (Int.sub_one_lt_floor _).le
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.pi / β by positivity)
        rwa [mul_sub, mul_one,
          show (Real.pi / β) * ((β / α) * (m : ℝ)) = (m : ℝ) * (Real.pi / α) by
            field_simp [hβ.ne', hpos.ne', Real.pi_pos.ne']] at h2
      have hkm_hi : (Real.pi / β) * (k_m : ℝ) ≤ (m : ℝ) * (Real.pi / α) := by
        have h1 : (k_m : ℝ) ≤ (β / α) * (m : ℝ) := Int.floor_le _
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.pi / β by positivity)
        rwa [show (Real.pi / β) * ((β / α) * (m : ℝ)) = (m : ℝ) * (Real.pi / α) by
          field_simp [hβ.ne', hpos.ne', Real.pi_pos.ne']] at h2
      rw [him_eq, hQ₁_eq]
      refine (abs_add_le _ _).trans (add_le_add (hIm_ζ (n + k_m)) (abs_le.mpr ⟨?_, ?_⟩)) <;>
        linarith [div_pos Real.pi_pos hβ]
  have hinj_m : Function.Injective ζ_m := fun n₁ n₂ h ↦ by
    have h1 : ζ (n₁ + k_m) = ζ (n₂ + k_m) := by dsimp [ζ_m] at h; linear_combination h
    exact add_right_cancel (hinj h1)
  have hδ_m : Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range ζ_m)) := by
    refine Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ, fun u hu v hv hne ↦ ?_⟩
    obtain ⟨_, ⟨n₁, rfl⟩, r₁, rfl⟩ := mem_cylinderLift_iff.mp hu
    obtain ⟨_, ⟨n₂, rfl⟩, r₂, rfl⟩ := mem_cylinderLift_iff.mp hv
    have hu' : ζ (n₁ + k_m) + (r₁ : ℂ) ∈ cylinderLift Z₀ :=
      mem_cylinderLift_iff.mpr ⟨ζ (n₁ + k_m), hrange_sub ⟨n₁ + k_m, rfl⟩, r₁, rfl⟩
    have hv' : ζ (n₂ + k_m) + (r₂ : ℂ) ∈ cylinderLift Z₀ :=
      mem_cylinderLift_iff.mpr ⟨ζ (n₂ + k_m), hrange_sub ⟨n₂ + k_m, rfl⟩, r₂, rfl⟩
    have hne' : ζ (n₁ + k_m) + (r₁ : ℂ) ≠ ζ (n₂ + k_m) + (r₂ : ℂ) := fun h ↦ by
      apply hne; dsimp [ζ_m]; linear_combination h
    have hd := (Metric.isUniformlyDiscreteWith_iff.mp hZ₀_ud').2 _ hu' _ hv' hne'
    refine hd.trans_eq ?_; rw [dist_eq_norm, dist_eq_norm]; congr 1; dsimp [ζ_m]; ring
  let F_m : ℂ → ℂ := cylinderWeylRaw α (-w_m) F
  have hFm_mem : MemCylinderFockInf α 0 F_m := by
    have hraw := (memCylinderFockInf_cylinderWeylRaw hFm_inf (-w_m)).1
    have hnu : (0 : ℝ) - (α / Real.pi) * (-w_m).im = (0 : ℝ) + (m : ℝ) := by
      simp only [w_m, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
        add_zero]
      field_simp [hpos.ne', Real.pi_pos.ne']; ring
    exact (memCylinderFockInf_add_int_nu m).mp (hnu ▸ hraw)
  have hFm_eq : ∀ z : ℂ, ‖F_m z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) = g (z + w_m) := fun z ↦ by
    have h1 := norm_cylinderWeylRaw_mul_exp α (-w_m) F z
    rw [sub_neg_eq_add] at h1
    have hsq := congrArg (· ^ 2) h1
    dsimp [F_m, g] at hsq ⊢
    rwa [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (-(α / 2) * ‖z‖ ^ 2) = -α * ‖z‖ ^ 2 by ring,
      show (2 : ℝ) * (-(α / 2) * ‖z + w_m‖ ^ 2) = -α * ‖z + w_m‖ ^ 2 by ring] at hsq
  have hbd_m := htile_bd hZ_m hδ_m hinj_m hFm_mem
  simp_rw [hFm_eq] at hbd_m
  refine hbd_m.trans_eq ?_
  have hterm_id : ∀ n : ℤ,
      g (ζ_m n + w_m) * Real.exp (-(β - α) * (ζ_m n).im ^ 2 + 2 * γ_d * |(ζ_m n).im|) =
        g (ζ (n + k_m)) *
          Real.exp (-(β - α) * ((ζ (n + k_m)).im - (Real.pi / α) * (m : ℝ)) ^ 2 +
            2 * γ_d * |(ζ (n + k_m)).im - (Real.pi / α) * (m : ℝ)|) := fun n ↦ by
    have hz_eq : ζ_m n + w_m = ζ (n + k_m) := sub_add_cancel _ _
    have him_eq : (ζ_m n).im = (ζ (n + k_m)).im - (Real.pi / α) * (m : ℝ) := by
      simp only [ζ_m, w_m, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
        add_zero]; ring
    rw [hz_eq, him_eq]
  simp_rw [hterm_id]
  have hreidx : (∑' n : ℤ, g (ζ (n + k_m)) *
      Real.exp (-(β - α) * ((ζ (n + k_m)).im - (Real.pi / α) * (m : ℝ)) ^ 2 +
        2 * γ_d * |(ζ (n + k_m)).im - (Real.pi / α) * (m : ℝ)|)) =
      ∑' j : ℤ, g (ζ j) *
        Real.exp (-(β - α) * ((ζ j).im - (Real.pi / α) * (m : ℝ)) ^ 2 +
          2 * γ_d * |(ζ j).im - (Real.pi / α) * (m : ℝ)|) :=
    (Equiv.addRight k_m).tsum_eq (fun j : ℤ ↦ g (ζ j) *
      Real.exp (-(β - α) * ((ζ j).im - (Real.pi / α) * (m : ℝ)) ^ 2 +
        2 * γ_d * |(ζ j).im - (Real.pi / α) * (m : ℝ)|))
  rw [hreidx]
  have hw_sum := summable_exp_quad_linear_mul_of_subseq (γ_d := γ_d) hαβ hinj hrange_sub
    hg_nn hsum_Z₀ m
  rw [ENNReal.ofReal_mul hC_tile.le,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (hg_nn _) (Real.exp_pos _).le) hw_sum]
  congr 1; exact tsum_congr fun j ↦ ENNReal.ofReal_mul (hg_nn _)

private lemma lintegral_cylinderStrip_eq_tsum_tile {α : ℝ} (hpos : 0 < α)
    {g : ℂ → ℝ} (hg_nn : ∀ z, 0 ≤ g z) (hg_int : IntegrableOn g cylinderStrip volume) :
    ENNReal.ofReal (∫ z in cylinderStrip, g z) =
      ∑' m : ℤ,
        ∫⁻ z in {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < Real.pi / α},
          ENNReal.ofReal (g (z + (((m : ℝ) * (Real.pi / α) : ℝ) : ℂ) * Complex.I)) := by
  let Ω_α : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < Real.pi / α}
  let w_m : ℤ → ℂ := fun m ↦ (((m : ℝ) * (Real.pi / α) : ℝ) : ℂ) * Complex.I
  let tile : ℤ → Set ℂ := fun m ↦ (fun z : ℂ ↦ z + w_m m) '' Ω_α
  have htile_meas : ∀ m : ℤ, MeasurableSet (tile m) := fun m ↦ by
    have heq : tile m = (Complex.re ⁻¹' Ico 0 1) ∩
        (Complex.im ⁻¹' Ico ((m : ℝ) * (Real.pi / α)) (((m : ℝ) + 1) * (Real.pi / α))) := by
      ext z
      simp only [tile, Ω_α, w_m, mem_image, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ico]
      constructor
      · rintro ⟨u, ⟨hu1, hu2, hu3, hu4⟩, rfl⟩
        simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
          add_zero, add_im, mul_im]
        exact ⟨⟨hu1, hu2⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨hz1, hz2⟩, ⟨hz3, hz4⟩⟩
        refine ⟨z - w_m m, ⟨by simpa [w_m] using hz1, by simpa [w_m] using hz2,
          by simp only [w_m, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one,
            mul_zero, add_zero]; linarith,
          by simp only [w_m, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one,
            mul_zero, add_zero]; linarith⟩, sub_add_cancel z _⟩
    rw [heq]
    exact (continuous_re.measurable measurableSet_Ico).inter
      (continuous_im.measurable measurableSet_Ico)
  have htile_disj : Pairwise fun m₁ m₂ ↦ Disjoint (tile m₁) (tile m₂) := fun m₁ m₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
    have him := congrArg Complex.im heq
    simp only [w_m, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
      add_zero] at him
    have hlt1 : (m₁ : ℝ) * (Real.pi / α) < ((m₂ : ℝ) + 1) * (Real.pi / α) := by
      nlinarith [hu₁.2.2.1, hu₂.2.2.2]
    have hlt2 : (m₂ : ℝ) * (Real.pi / α) < ((m₁ : ℝ) + 1) * (Real.pi / α) := by
      nlinarith [hu₂.2.2.1, hu₁.2.2.2]
    have h1 : (m₁ : ℝ) < (m₂ : ℝ) + 1 :=
      lt_of_mul_lt_mul_right hlt1 (div_pos Real.pi_pos hpos).le
    have h2 : (m₂ : ℝ) < (m₁ : ℝ) + 1 :=
      lt_of_mul_lt_mul_right hlt2 (div_pos Real.pi_pos hpos).le
    have h1z : m₁ < m₂ + 1 := by exact_mod_cast h1
    have h2z : m₂ < m₁ + 1 := by exact_mod_cast h2
    omega
  have hstrip_eq : cylinderStrip = ⋃ m : ℤ, tile m := by
    ext z; simp only [mem_cylinderStrip_iff, mem_iUnion, tile, Ω_α, w_m, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨hz0, hz1⟩
      let m : ℤ := ⌊z.im / (Real.pi / α)⌋
      have hpi_a : 0 < Real.pi / α := div_pos Real.pi_pos hpos
      refine ⟨m, z - w_m m, ⟨by simpa [w_m] using hz0, by simpa [w_m] using hz1, ?_, ?_⟩,
        sub_add_cancel z _⟩
      · simp only [w_m, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
          add_zero]
        have := (le_div_iff₀ hpi_a).mp (Int.floor_le (z.im / (Real.pi / α))); dsimp [m]; linarith
      · simp only [w_m, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
          add_zero]
        have := (div_lt_iff₀ hpi_a).mp (Int.lt_floor_add_one (z.im / (Real.pi / α))); dsimp [m];
          linarith
    · rintro ⟨m, u, ⟨hu0, hu1, _, _⟩, rfl⟩
      exact ⟨by simpa [w_m] using hu0, by simpa [w_m] using hu1⟩
  rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
    hstrip_eq, lintegral_iUnion htile_meas htile_disj]
  refine tsum_congr fun m ↦ ?_
  have hmp := measurePreserving_add_right (volume : Measure ℂ) (w_m m)
  have hemb := (Homeomorph.addRight (w_m m)).measurableEmbedding
  calc ∫⁻ a in tile m, ENNReal.ofReal (g a)
      = ∫⁻ a in (fun z : ℂ ↦ z + w_m m) '' Ω_α, ENNReal.ofReal (g a) := rfl
    _ = ∫⁻ z in (fun z : ℂ ↦ z + w_m m) ⁻¹' ((fun z : ℂ ↦ z + w_m m) '' Ω_α),
          ENNReal.ofReal (g (z + w_m m)) :=
        (hmp.setLIntegral_comp_preimage_emb hemb (fun z ↦ ENNReal.ofReal (g z))
          ((fun z : ℂ ↦ z + w_m m) '' Ω_α)).symm
    _ = ∫⁻ z in Ω_α, ENNReal.ofReal (g (z + w_m m)) := by
        rw [preimage_image_eq Ω_α (add_left_injective (w_m m))]

private lemma ennreal_tsum_le_mul_of_tile_bound {u : ℤ → ℝ≥0∞} {a : ℤ → ℝ≥0∞}
    {w : ℤ → ℤ → ℝ≥0∞} {C B : ℝ≥0∞}
    (htile : ∀ m : ℤ, u m ≤ C * ∑' j : ℤ, a j * w j m)
    (hrow : ∀ j : ℤ, ∑' m : ℤ, w j m ≤ B) :
    ∑' m : ℤ, u m ≤ (C * B) * ∑' j : ℤ, a j := by
  calc ∑' m : ℤ, u m
      ≤ ∑' m : ℤ, C * ∑' j : ℤ, a j * w j m := tsum_le_tsum htile
    _ = C * ∑' m : ℤ, ∑' j : ℤ, a j * w j m := ENNReal.tsum_mul_left
    _ = C * ∑' j : ℤ, ∑' m : ℤ, a j * w j m := by rw [tsum_comm]
    _ = C * ∑' j : ℤ, a j * ∑' m : ℤ, w j m := by
        congr 1; exact tsum_congr fun _ ↦ ENNReal.tsum_mul_left
    _ ≤ C * ∑' j : ℤ, a j * B :=
        mul_le_mul_of_nonneg_left (tsum_le_tsum fun j ↦
          mul_le_mul_of_nonneg_left (hrow j) zero_le) zero_le
    _ = (C * B) * ∑' j : ℤ, a j := by
        rw [mul_assoc]; congr 1
        calc (∑' j : ℤ, a j * B) = ∑' j : ℤ, B * a j := tsum_congr fun _ ↦ mul_comm _ _
          _ = B * ∑' j : ℤ, a j := ENNReal.tsum_mul_left

private lemma cylinder_fock_sampling_lower_bound {α β C_tile B_m γ_d : ℝ}
    (hpos : 0 < α) (hC_tile : 0 < C_tile) (hBm_pos : 0 < B_m)
    {Z₀ : Set ℂ} {ζ : ℤ → ℂ} (hinj : Function.Injective ζ) (hrange_sub : Set.range ζ ⊆ Z₀)
    (hBm : ∀ y₀ : ℝ,
      (Summable fun k : ℤ ↦ Real.exp (-(β - α) * (y₀ - (Real.pi / α) * (k : ℝ)) ^ 2 +
        2 * γ_d * |y₀ - (Real.pi / α) * (k : ℝ)|)) ∧
      ∑' k : ℤ, Real.exp (-(β - α) * (y₀ - (Real.pi / α) * (k : ℝ)) ^ 2 +
        2 * γ_d * |y₀ - (Real.pi / α) * (k : ℝ)|) ≤ B_m)
    (g : ℂ → ℝ) (N_sq : ℝ)
    (hg_nn : ∀ z, 0 ≤ g z)
    (hg_int : IntegrableOn g cylinderStrip volume)
    (hnorm_eq : N_sq = ∫ z in cylinderStrip, g z)
    (hsum_Z₀ : Summable (fun u : Z₀ ↦ g u))
    (htile_sum_le : ∀ m : ℤ,
      (∫⁻ z in {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < Real.pi / α},
          ENNReal.ofReal (g (z + (((m : ℝ) * (Real.pi / α) : ℝ) : ℂ) * Complex.I))) ≤
        ENNReal.ofReal C_tile * ∑' j : ℤ,
          ENNReal.ofReal (g (ζ j)) *
            ENNReal.ofReal (Real.exp (-(β - α) * ((ζ j).im - (Real.pi / α) * (m : ℝ)) ^ 2 +
              2 * γ_d * |(ζ j).im - (Real.pi / α) * (m : ℝ)|))) :
    N_sq ≤ (C_tile * B_m) * ∑' u : Z₀, g u := by
  have hnorm_enn : ENNReal.ofReal N_sq =
      ∑' m : ℤ,
        ∫⁻ z in {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < Real.pi / α},
          ENNReal.ofReal (g (z + (((m : ℝ) * (Real.pi / α) : ℝ) : ℂ) * Complex.I)) := by
    rw [hnorm_eq]
    exact lintegral_cylinderStrip_eq_tsum_tile hpos hg_nn hg_int
  have hsum_all : ENNReal.ofReal N_sq ≤
      ENNReal.ofReal (C_tile * B_m) * ∑' j : ℤ, ENNReal.ofReal (g (ζ j)) := by
    rw [hnorm_enn, ENNReal.ofReal_mul hC_tile.le]
    exact ennreal_tsum_le_mul_of_tile_bound
      (a := fun j : ℤ ↦ ENNReal.ofReal (g (ζ j)))
      (w := fun (j m : ℤ) ↦ ENNReal.ofReal
        (Real.exp (-(β - α) * ((ζ j).im - (Real.pi / α) * (m : ℝ)) ^ 2 +
          2 * γ_d * |(ζ j).im - (Real.pi / α) * (m : ℝ)|)))
      htile_sum_le fun j ↦ by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) (hBm (ζ j).im).1]
        exact ENNReal.ofReal_le_ofReal (hBm (ζ j).im).2
  let f_inj : ℤ → Z₀ := fun j ↦ ⟨ζ j, hrange_sub ⟨j, rfl⟩⟩
  have hf_inj : Function.Injective f_inj := fun j₁ j₂ h ↦ hinj (congrArg Subtype.val h)
  have hsum_ζ : Summable (fun j : ℤ ↦ g (ζ j)) := hsum_Z₀.comp_injective hf_inj
  have htsum_ζ_le : (∑' j : ℤ, g (ζ j)) ≤ ∑' u : Z₀, g u :=
    Summable.tsum_le_tsum_of_inj f_inj hf_inj (fun _ _ ↦ hg_nn _) (fun _ ↦ le_refl _)
      hsum_ζ hsum_Z₀
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nn (ζ j)) hsum_ζ,
    ← ENNReal.ofReal_mul (mul_nonneg hC_tile.le hBm_pos.le)] at hsum_all
  have h1 : N_sq ≤ (C_tile * B_m) * ∑' j : ℤ, g (ζ j) :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hC_tile.le hBm_pos.le) (tsum_nonneg fun _ ↦ hg_nn _))).mp hsum_all
  exact h1.trans (mul_le_mul_of_nonneg_left htsum_ζ_le (mul_nonneg hC_tile.le hBm_pos.le))

/-- **Theorem 5 (`\label{suff}`, `L1050`–`L1054`, `L1264`–`L1323` of `arXiv:2412.21094v2`)**:
every cylindrically separated set `Z ⊆ cylinderStrip` whose lower cylindrical Beurling density
strictly exceeds `α / π` (`0 < α`) is a sampling set for
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`. -/
theorem IsCylinderFockSamplingSet.of_lowerBeurlingDensity_gt {α ν : ℝ} [hα : Fact (0 < α)]
    {Z : Set ℂ} (hsep : IsCylinderSeparated Z)
    (hdens : α / Real.pi < cylinderLowerBeurlingDensity Z) :
    IsCylinderFockSamplingSet α ν Z := by
  have hpos : 0 < α := hα.out
  have hZ_sub : Z ⊆ cylinderStrip := ((isCylinderSeparated_def Z).mp hsep).1
  let w₀ : ℂ := ((ν * Real.pi / α : ℝ) : ℂ) * Complex.I
  let Z₀ : Set ℂ := Papers.arxiv_2412_21094.reduceStripShift w₀ Z
  rw [isCylinderFockSamplingSet_nuZero_iff hZ_sub]
  change IsCylinderFockSamplingSet α 0 Z₀
  have hsep₀ : IsCylinderSeparated Z₀ := by
    dsimp [Z₀]; rw [reduceStripShift_def]; exact hsep.reduceStrip_add w₀
  have hZ₀_sub : Z₀ ⊆ cylinderStrip := ((isCylinderSeparated_def Z₀).mp hsep₀).1
  have hdens₀ : α / Real.pi < cylinderLowerBeurlingDensity Z₀ := by
    dsimp [Z₀]; rw [cylinderLowerBeurlingDensity_reduceStripShift hZ_sub w₀]; exact hdens
  obtain ⟨_, δ₀, hδ₀_pos, hZ₀_ud⟩ := (isCylinderSeparated_def Z₀).mp hsep₀
  let δ : ℝ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀_pos zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right δ₀ 1
  have hZ₀_ud' : Metric.IsUniformlyDiscreteWith δ (cylinderLift Z₀) :=
    Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ, fun u hu v hv hne ↦
      (min_le_left δ₀ 1).trans (hZ₀_ud hu hv hne)⟩
  let B' : ℝ := 3 * (α / Real.pi) * (Real.exp (α * (δ / 2) ^ 2) / (α * (δ / 2) ^ 2))
  have hB'_pos : 0 < B' := by dsimp [B']; positivity
  obtain ⟨β, Q, ζ, hαβ, hinj, hrange_sub, hZ_close⟩ :=
    exists_uniformlyClose_subseq_of_gt_lowerBeurlingDensity hsep₀.hasBoundedStripCounts hpos hdens₀
  have hZ_close' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ_close
  have hβ : 0 < β := hpos.trans hαβ
  have hQ : 0 ≤ Q := hZ_close'.2.1
  let Q₁ : ℝ := Q + Real.pi / β
  have hQ₁ : 0 ≤ Q₁ := by dsimp [Q₁]; positivity
  obtain ⟨C₁_G, hC₁_G, γ_plus, hγ_plus, hG_up_unif⟩ :=
    exists_uniform_cylinderWeierstrassProd_upper hβ hQ₁
  obtain ⟨c₁_d, hc₁_d, γ_d, hγ_d, hGd_lo_unif⟩ :=
    exists_uniform_deriv_cylinderWeierstrassProd_lower hβ hQ₁ hδ hδ1
  obtain ⟨C_tile, hC_tile, htile_bd⟩ := tile_lintegral_bound_of_sampling_series
    hpos hαβ hQ₁ hC₁_G hγ_plus hc₁_d hγ_d
  obtain ⟨B_m, hBm_pos, hBm⟩ := exists_uniform_tsum_exp_neg_quad_shift
    (show 0 < β - α by linarith) (show 0 ≤ 2 * γ_d by positivity) (div_pos Real.pi_pos hpos)
  have hC_bm_pos : 0 < C_tile * B_m := mul_pos hC_tile hBm_pos
  rw [isCylinderFockSamplingSet_iff_tsum]
  refine ⟨hZ₀_sub, min (C_tile * B_m)⁻¹ B', B', lt_min (inv_pos.mpr hC_bm_pos) hB'_pos,
    min_le_right _ _, fun F ↦ ?_⟩
  obtain ⟨hsum_Z₀, hbes_Z₀⟩ := tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith
    hδ hδ1 hZ₀_sub hZ₀_ud' F
  refine ⟨hsum_Z₀, ?_, hbes_Z₀⟩
  have hF_int : IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
      cylinderStrip volume := by
    simpa [smul_eq_mul, mul_comm] using
      (integrable_cylinderGaussianMeasure_iff α).mp F.integrable_norm_sq
  have hF_norm_eq : ‖F‖ ^ 2 =
      ∫ z in cylinderStrip, ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by
    rw [CylinderFockSpace.norm_sq_eq_integral, integral_cylinderGaussianMeasure]
    refine setIntegral_congr_fun measurableSet_cylinderStrip fun z _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  have hreal_final := cylinder_fock_sampling_lower_bound hpos hC_tile hBm_pos hinj hrange_sub hBm
    (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) (‖F‖ ^ 2)
    (fun _ ↦ by positivity) hF_int hF_norm_eq hsum_Z₀ fun m ↦
      cylinder_tile_sum_le hpos hαβ hQ₁ hδ hC_tile hZ₀_ud' hinj hrange_sub
        hZ_close rfl (fun {ζ'} hZ' hδ' hinj' {F'} hF' ↦
          have hZ'' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ'
          have hsep' : IsCylinderSeparated (Set.range ζ') :=
            (isCylinderSeparated_def _).mpr ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ (hZ''.2.2 n).1, δ, hδ'⟩
          htile_bd hZ' hsep' hinj' (hG_up_unif (fun n ↦ (hZ''.2.2 n).2))
            (hGd_lo_unif hZ' hδ' hinj') hF')
        (MemCylinderFockInf.of_cylinderFockSpace F) hsum_Z₀ m
  have hinv_le : min (C_tile * B_m)⁻¹ B' ≤ (C_tile * B_m)⁻¹ := min_le_left _ _
  calc min (C_tile * B_m)⁻¹ B' * ‖F‖ ^ 2
      ≤ (C_tile * B_m)⁻¹ * ‖F‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
    _ ≤ (C_tile * B_m)⁻¹ * ((C_tile * B_m) *
          ∑' u : Z₀, ‖F u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hreal_final (inv_nonneg.mpr hC_bm_pos.le)
    _ = ∑' u : Z₀, ‖F u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2) := by
        field_simp [hC_bm_pos.ne']

end Papers.arxiv_2412_21094
