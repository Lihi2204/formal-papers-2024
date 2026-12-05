module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.HeatKernelBasics

import Mathlib.Analysis.PSeries
import Papers.arxiv_2410_18614.SmallJumpDensity
import Papers.arxiv_2410_18614.SmallJumpLowerBound

/-!
# Unit-Time Two-Sided Heat Kernel and Iterated-Derivative Estimates (`\label{thm1}` at $t = 1$)

Unit-time ($t = 1$, $1 \le \kappa_0$) lower bound (`\label{TSE1}` at $t = 1$) and sharp
iterated-derivative upper bound $\|\nabla^j p_1^\nu(z)\| \le C \kappa_1^{3 + 4d + 3\alpha}
\mathcal{N}_{d + \alpha}(z)$ (`\label{TSE3}` at $t = 1$) for Haojie Hou and Xicheng Zhang,
*"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with
standard Lean axioms.

## Main declarations

* **Unit-time lower bound (`\label{TSE1}` at $t = 1, 1 \le \kappa_0$)**:
  `kineticHeatKernel_one_lowerBound`
* **Kernel-split $(1 + \|w\|)^{-2d}$ bound with $\kappa_1^d$ growth**:
  `norm_iteratedFDeriv_smallJumpDensity_le_pow_d`
* **Interpolated $(1 + \|w\|)^{-(3d + \alpha)}$ bound with $\kappa_1^{2d + \alpha + 1}$ growth**:
  `norm_iteratedFDeriv_smallJumpDensity_le_interp`
* **Unit-time iterated-derivative upper bound (`\label{TSE3}` at $t = 1, 1 \le \kappa_0$)**:
  `norm_iteratedFDeriv_kineticHeatKernel_one_le`,
  `kineticHeatKernel_one_upperBound`

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2: Proof of **Theorem 1.1** (`\label{thm1}`, lines 1207–1299),
    `\label{eq15}`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform Nat NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

section UnitTimeHeatKernelBounds

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

private lemma rpow_neg_le_mul_of_le {x y c p : ℝ} (hy : 0 < y) (hc : 0 < c) (hp : 0 ≤ p)
    (hxy : y ≤ c * x) : x ^ (-p) ≤ c ^ p * y ^ (-p) := by
  have hx : 0 < x := pos_of_mul_pos_right (lt_of_lt_of_le hy hxy) hc.le
  have h1 : (c * x) ^ (-p) ≤ y ^ (-p) := Real.rpow_le_rpow_of_nonpos hy hxy (neg_nonpos.2 hp)
  rw [Real.mul_rpow hc.le hx.le, Real.rpow_neg hc.le] at h1
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  calc x ^ (-p) = c ^ p * ((c ^ p)⁻¹ * x ^ (-p)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul]
    _ ≤ c ^ p * y ^ (-p) := mul_le_mul_of_nonneg_left h1 hcp.le

/-! ### Unit-Time Heat Kernel Lower Bound (`L1210–1218`) -/

/-- **Unit-time lower bound (`\label{TSE1}` under `\label{Con3}`, $t = 1, 1 \le \kappa_0$)**:
there exists $C = C(d, \alpha) > 0$ such that for every `IsStableLikeKernel κ` with
$1 \le \kappa_0$ and every $z \in \mathbb{R}^{2d}$,
$C e^{-c_0^* \kappa_1} \mathcal{N}_{d + \alpha}(z) \le p_1^\nu(z)$. -/
theorem kineticHeatKernel_one_lowerBound (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        C * Real.exp (-cZeroStar d α * hκ.κ₁) * kineticKernelN ((d : ℝ) + α) z ≤
          kineticHeatKernel (stableLikeLevyMeasure α κ) 1 z := by
  obtain ⟨C₁, hC₁_pos, hq_low⟩ := smallJumpDensity_lowerBound_phaseCube_one hd hα0 hα2
  obtain ⟨_, ⟨C₀, hC₀_pos, hp_low⟩⟩ := prob_prmFiniteJumpPath_largeJump_bounds hd hα0 hα2
  set C : ℝ := C₁ * C₀ with hC_def
  refine ⟨C, mul_pos hC₁_pos hC₀_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩
  have := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  let P := smallJumpPrmLaw (largeJumpMeasure1 α κ)
  obtain ⟨hint, heq⟩ := kineticHeatKernel_eq_expect_smallJumpDensity hd hα0 hα2 hκ zero_lt_one z
  have hq_nn : ∀ w : PhaseSpace d, 0 ≤ smallJumpDensity α κ 1 w :=
    (hasDensity_smallJumpLevyPath hd hα0 hα2 hκ zero_lt_one).2.1
  let Ev : Set (Measure (ℝ × Ed)) :=
    {ω | kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube 1 z}
  have hEv_meas : MeasurableSet Ev :=
    (measurableSet_phaseCube 1 z).preimage (measurable_kineticPath_prmFiniteJumpPath zero_le_one)
  have hprob := hp_low hκ hκ₀ z
  rw [heq]
  calc C * Real.exp (-cZeroStar d α * hκ.κ₁) * kineticKernelN ((d : ℝ) + α) z
      = (C₁ * Real.exp (-cHat d α * hκ.κ₁)) *
          (C₀ * Real.exp (-cZero d α * hκ.κ₁) * kineticKernelN ((d : ℝ) + α) z) := by
        rw [hC_def, cZeroStar_eq_cZero_add_cHat hd hα0,
          show -(cZero d α + cHat d α) * hκ.κ₁ =
            -cHat d α * hκ.κ₁ + -cZero d α * hκ.κ₁ by ring,
          Real.exp_add]
        ring
    _ ≤ (C₁ * Real.exp (-cHat d α * hκ.κ₁)) * P.real Ev :=
        mul_le_mul_of_nonneg_left hprob (by positivity)
    _ = ∫ _ω in Ev, (C₁ * Real.exp (-cHat d α * hκ.κ₁)) ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in Ev, smallJumpDensity α κ 1
          (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) ∂P := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          hint.integrableOn hEv_meas fun ω hω ↦
            hq_low hκ hκ₀ _ ((mem_phaseCube_iff_sub_mem_zero 1 z _).1 hω)
    _ ≤ ∫ ω, smallJumpDensity α κ 1
          (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) ∂P :=
        setIntegral_le_integral hint (ae_of_all _ fun _ ↦ hq_nn _)

/-! ### Kernel-Split & Interpolated Small-Jump Derivative Bounds -/

/-- **Bound A (kernel-split small-jump decay with $\kappa_1^d$ dependence)**:
combining $\nabla^j q_1(w) = \mathbb{E}[\nabla^j q_1^{(1)}(w - Z_1^{(0,1)})]$, Lemma 2.2 on
$\kappa \equiv 1$ at $\beta = 0, 2d$, and $\mathbb{E}[\|Z_1^{(0,1)}\|^{2d}] \le C_{\mathrm{mom}}
\kappa_1^d$ yields $\|\nabla^j q_1(w)\| \le C \kappa_1^d (1 + \|w\|)^{-2d}$. -/
theorem norm_iteratedFDeriv_smallJumpDensity_le_pow_d (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ w : PhaseSpace d,
        ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) w‖ ≤
          C * hκ.κ₁ ^ d * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) := by
  let h1_ker := isStableLikeKernel_const_one hd
  have h1_k0 : 1 ≤ h1_ker.κ₀ := le_rfl
  have h1_k1 : h1_ker.κ₁ = 1 := rfl
  obtain ⟨B₀, hB₀_pos, hB₀_raw⟩ :=
    norm_iteratedFDeriv_smallJumpDensity_le hd hα0 hα2 j (le_rfl : (0 : ℝ) ≤ 0)
  obtain ⟨B₂, hB₂_pos, hB₂_raw⟩ :=
    norm_iteratedFDeriv_smallJumpDensity_le hd hα0 hα2 j (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
  obtain ⟨C_mom, hC_mom_pos, hmom⟩ := integral_norm_pow_smallJump_kernelSplit_le hd hα0 hα2
  have hB₀ : ∀ u : PhaseSpace d,
      ‖iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1) u‖ ≤ B₀ := fun u ↦ by
    simpa [h1_k1] using hB₀_raw h1_ker h1_k0 u
  have hB₂ : ∀ u : PhaseSpace d,
      ‖iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1) u‖ ≤
        B₂ * (1 + ‖u‖) ^ (-(2 * (d : ℝ))) := fun u ↦ by
    simpa [h1_k1] using hB₂_raw h1_ker h1_k0 u
  set C_out : ℝ := (2 : ℝ) ^ (2 * d) * B₀ + (2 : ℝ) ^ (2 * d) * B₂ +
      (4 : ℝ) ^ (2 * d) * B₀ * C_mom with hC_out_def
  have hC_out_pos : 0 < C_out := by rw [hC_out_def]; positivity
  refine ⟨C_out, hC_out_pos, fun {κ} hκ hκ₀ w ↦ ?_⟩
  have hκ₁_ge1 : 1 ≤ hκ.κ₁ := hκ₀.trans hκ.κ₀_le_κ₁
  have hκ_pow1 : 1 ≤ hκ.κ₁ ^ d := one_le_pow₀ hκ₁_ge1
  let ν₀₁ := smallJumpMeasure0 α (fun x : Ed ↦ κ x - 1)
  have hm_sub : Measurable (fun x : Ed ↦ κ x - 1) := hκ.measurable_κ.sub measurable_const
  have hsh01 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2
    hm_sub (by linarith [hκ.κ₀_le_κ₁] : 0 ≤ hκ.κ₁)
    (fun x ↦ by linarith [hκ.upper x])
  have := sigmaFinite_of_isLevyMeasure hsh01.1
  let P := smallJumpPrmLaw ν₀₁
  obtain ⟨hint_sp, hsp_eq⟩ :=
    iteratedFDeriv_smallJumpDensity_eq_expect_split_kernel hd hα0 hα2 hκ hκ₀ j w
  change Integrable (fun ω ↦
      iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1)
        (w - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)) P at hint_sp
  change iteratedFDeriv ℝ j (smallJumpDensity α κ 1) w =
      ∫ ω, iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1)
        (w - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1) ∂P at hsp_eq
  obtain ⟨hint_Z, hZ_le⟩ := hmom hκ hκ₀
  change Integrable (fun ω ↦
      ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d)) P at hint_Z
  change ∫ ω, ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d) ∂P ≤
      C_mom * hκ.κ₁ ^ d at hZ_le
  have hnorm_le_int : ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) w‖ ≤
      ∫ ω, ‖iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1)
        (w - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)‖ ∂P := by
    rw [hsp_eq]; exact norm_integral_le_integral_norm _
  rcases le_or_gt ‖w‖ 1 with hw1 | hw1
  · -- Small ‖w‖ ≤ 1
    have hint_B₀ : ∫ ω, ‖iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1)
        (w - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)‖ ∂P ≤ B₀ := by
      calc ∫ ω, ‖iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1)
              (w - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)‖ ∂P
          ≤ ∫ _ω, B₀ ∂P := integral_mono hint_sp.norm (integrable_const B₀) fun _ ↦ hB₀ _
        _ = B₀ := by rw [integral_const, probReal_univ, one_smul]
    have hw_rpow : ((2 : ℝ) ^ (2 * d))⁻¹ ≤ (1 + ‖w‖) ^ (-(2 * (d : ℝ))) := by
      have h1 : 1 + ‖w‖ ≤ 2 * 1 := by linarith only [hw1]
      have h2 := rpow_neg_le_mul_of_le (x := 1) (y := 1 + ‖w‖) (c := 2) (p := 2 * (d : ℝ))
        (by linarith only [norm_nonneg w]) zero_lt_two (by positivity) h1
      rw [Real.one_rpow] at h2
      have h2p : (2 : ℝ) ^ (2 * (d : ℝ)) = (2 : ℝ) ^ (2 * d) := by
        rw [← Real.rpow_natCast 2 (2 * d)]; push_cast; rfl
      rw [h2p] at h2
      have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := by positivity
      calc ((2 : ℝ) ^ (2 * d))⁻¹
          ≤ ((2 : ℝ) ^ (2 * d))⁻¹ * ((2 : ℝ) ^ (2 * d) * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = (1 + ‖w‖) ^ (-(2 * (d : ℝ))) := inv_mul_cancel_left₀ hp_pos.ne' _
    have hC_ge : (2 : ℝ) ^ (2 * d) * B₀ ≤ C_out := by
      rw [hC_out_def]
      have h1 : 0 ≤ (2 : ℝ) ^ (2 * d) * B₂ + (4 : ℝ) ^ (2 * d) * B₀ * C_mom := by positivity
      linarith only [h1]
    calc ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) w‖
        ≤ B₀ := hnorm_le_int.trans hint_B₀
      _ = ((2 : ℝ) ^ (2 * d) * B₀) * 1 * ((2 : ℝ) ^ (2 * d))⁻¹ := by
          field_simp [show ((2 : ℝ) ^ (2 * d)) ≠ 0 by positivity]
      _ ≤ C_out * hκ.κ₁ ^ d * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) :=
          mul_le_mul (mul_le_mul hC_ge hκ_pow1 zero_le_one hC_out_pos.le)
            hw_rpow (by positivity) (by positivity)
  · -- Large ‖w‖ > 1: pointwise bound across ‖Z‖ ≤ ‖w‖/2 and ‖Z‖ > ‖w‖/2
    have hpt_ω : ∀ ω,
        ‖iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1)
          (w - kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)‖ ≤
          (1 + ‖w‖) ^ (-(2 * (d : ℝ))) *
            ((2 : ℝ) ^ (2 * d) * B₂ +
              (4 : ℝ) ^ (2 * d) * B₀ *
                ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d)) := fun ω ↦ by
      let y := kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1
      rcases le_or_gt ‖y‖ (‖w‖ / 2) with hy | hy
      · have htri : ‖w‖ ≤ ‖w - y‖ + ‖y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (w - y) y
        have h1w : 1 + ‖w‖ ≤ 2 * (1 + ‖w - y‖) := by linarith only [htri, hy]
        have hrp := rpow_neg_le_mul_of_le (x := 1 + ‖w - y‖) (y := 1 + ‖w‖) (c := 2)
          (p := 2 * (d : ℝ)) (by linarith only [hw1]) zero_lt_two (by positivity) h1w
        have h2p : (2 : ℝ) ^ (2 * (d : ℝ)) = (2 : ℝ) ^ (2 * d) := by
          rw [← Real.rpow_natCast 2 (2 * d)]; push_cast; rfl
        rw [h2p] at hrp
        have hnn_tail : 0 ≤ (4 : ℝ) ^ (2 * d) * B₀ * ‖y‖ ^ (2 * d) := by positivity
        calc ‖iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1) (w - y)‖
            ≤ B₂ * (1 + ‖w - y‖) ^ (-(2 * (d : ℝ))) := hB₂ (w - y)
          _ ≤ B₂ * ((2 : ℝ) ^ (2 * d) * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left hrp hB₂_pos.le
          _ = (1 + ‖w‖) ^ (-(2 * (d : ℝ))) * ((2 : ℝ) ^ (2 * d) * B₂) := by ring
          _ ≤ (1 + ‖w‖) ^ (-(2 * (d : ℝ))) *
                ((2 : ℝ) ^ (2 * d) * B₂ + (4 : ℝ) ^ (2 * d) * B₀ * ‖y‖ ^ (2 * d)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hnn_tail]) (by positivity)
      · have hy_pos : 0 < ‖y‖ := lt_trans (by linarith only [hw1]) hy
        have h1w_le : 1 + ‖w‖ ≤ 4 * ‖y‖ := by linarith only [hw1, hy]
        have hrp : 1 ≤ (4 : ℝ) ^ (2 * d) * ‖y‖ ^ (2 * d) * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) := by
          have hp_eq : (1 + ‖w‖) ^ (-(2 * (d : ℝ))) = ((1 + ‖w‖) ^ (2 * d))⁻¹ := by
            rw [Real.rpow_neg (by linarith only [hw1]), ← Real.rpow_natCast (1 + ‖w‖) (2 * d)]
            push_cast; rfl
          rw [hp_eq, ← mul_pow 4 ‖y‖ (2 * d)]
          have hpow_le : (1 + ‖w‖) ^ (2 * d) ≤ (4 * ‖y‖) ^ (2 * d) :=
            pow_le_pow_left₀ (by linarith only [hw1]) h1w_le (2 * d)
          exact (one_le_div (pow_pos (by linarith only [hw1]) (2 * d))).2 hpow_le
        have hnn_head : 0 ≤ (2 : ℝ) ^ (2 * d) * B₂ := by positivity
        calc ‖iteratedFDeriv ℝ j (smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1) (w - y)‖
            ≤ B₀ * 1 := by simpa using hB₀ (w - y)
          _ ≤ B₀ * ((4 : ℝ) ^ (2 * d) * ‖y‖ ^ (2 * d) * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left hrp hB₀_pos.le
          _ = (1 + ‖w‖) ^ (-(2 * (d : ℝ))) * ((4 : ℝ) ^ (2 * d) * B₀ * ‖y‖ ^ (2 * d)) := by ring
          _ ≤ (1 + ‖w‖) ^ (-(2 * (d : ℝ))) *
                ((2 : ℝ) ^ (2 * d) * B₂ + (4 : ℝ) ^ (2 * d) * B₀ * ‖y‖ ^ (2 * d)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hnn_head]) (by positivity)
    have hint_rhs : Integrable (fun ω ↦
        (1 + ‖w‖) ^ (-(2 * (d : ℝ))) *
          ((2 : ℝ) ^ (2 * d) * B₂ +
            (4 : ℝ) ^ (2 * d) * B₀ *
              ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d))) P :=
      ((integrable_const _).add (hint_Z.const_mul _)).const_mul _
    calc ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) w‖
        ≤ ∫ ω, (1 + ‖w‖) ^ (-(2 * (d : ℝ))) *
            ((2 : ℝ) ^ (2 * d) * B₂ +
              (4 : ℝ) ^ (2 * d) * B₀ *
                ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d)) ∂P :=
          hnorm_le_int.trans (integral_mono hint_sp.norm hint_rhs hpt_ω)
      _ = (1 + ‖w‖) ^ (-(2 * (d : ℝ))) *
            ((2 : ℝ) ^ (2 * d) * B₂ +
              (4 : ℝ) ^ (2 * d) * B₀ *
                ∫ ω, ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d) ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hint_Z.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ (1 + ‖w‖) ^ (-(2 * (d : ℝ))) *
            ((2 : ℝ) ^ (2 * d) * B₂ * hκ.κ₁ ^ d +
              (4 : ℝ) ^ (2 * d) * B₀ * (C_mom * hκ.κ₁ ^ d)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact le_mul_of_one_le_right (by positivity) hκ_pow1
          · exact mul_le_mul_of_nonneg_left hZ_le (by positivity)
      _ ≤ C_out * hκ.κ₁ ^ d * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) := by
          rw [hC_out_def]
          have hnn0 : 0 ≤ (2 : ℝ) ^ (2 * d) * B₀ * hκ.κ₁ ^ d *
              (1 + ‖w‖) ^ (-(2 * (d : ℝ))) := by positivity
          linarith only [hnn0]

/-- **Interpolated small-jump derivative bound**: interpolating
`norm_iteratedFDeriv_smallJumpDensity_le_pow_d` with weight $1 - \frac{1}{2d}$ and Lemma 2.2 at
$\beta_{\mathrm{big}} = 2d(d + \alpha + 1)$ with weight $\frac{1}{2d}$ gives
$\|\nabla^j q_1(w)\| \le C \kappa_1^{2d + \alpha + 1} (1 + \|w\|)^{-(3d + \alpha)}$. -/
theorem norm_iteratedFDeriv_smallJumpDensity_le_interp (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ w : PhaseSpace d,
        ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) w‖ ≤
          C * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) * (1 + ‖w‖) ^ (-(3 * (d : ℝ) + α)) := by
  let θ : ℝ := (2 * (d : ℝ))⁻¹
  let β_big : ℝ := 2 * (d : ℝ) * ((d : ℝ) + α + 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_le_half : θ ≤ 1 / 2 := by
    dsimp [θ]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [one_div]
    exact inv_anti₀ (zero_lt_two : (0 : ℝ) < 2) (by linarith only [hd1])
  have h1mθ_nn : 0 ≤ 1 - θ := by linarith only [hθ_le_half]
  have hβ_nn : 0 ≤ β_big := by dsimp [β_big]; positivity
  obtain ⟨C_A, hCA_pos, hA⟩ := norm_iteratedFDeriv_smallJumpDensity_le_pow_d hd hα0 hα2 j
  obtain ⟨C_B, hCB_pos, hB⟩ := norm_iteratedFDeriv_smallJumpDensity_le hd hα0 hα2 j hβ_nn
  set C_int : ℝ := C_A ^ (1 - θ) * C_B ^ θ with hC_int_def
  refine ⟨C_int, by rw [hC_int_def]; positivity, fun {κ} hκ hκ₀ w ↦ ?_⟩
  have hκ₁_ge1 : 1 ≤ hκ.κ₁ := hκ₀.trans hκ.κ₀_le_κ₁
  have hκ₁_pos : 0 < hκ.κ₁ := zero_lt_one.trans_le hκ₁_ge1
  let A_val : ℝ := ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) w‖
  by_cases hAz : A_val = 0
  · change A_val ≤ _; rw [hAz]; positivity
  · have hA_pos : 0 < A_val := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAz)
    have h1w_pos : 0 < 1 + ‖w‖ := by linarith only [norm_nonneg w]
    have h1 := Real.rpow_le_rpow hA_pos.le (hA hκ hκ₀ w) h1mθ_nn
    have h2 := Real.rpow_le_rpow hA_pos.le (hB hκ hκ₀ w) hθ_pos.le
    have hsplit_A : A_val = A_val ^ (1 - θ) * A_val ^ θ := by
      rw [← Real.rpow_add hA_pos, sub_add_cancel, Real.rpow_one]
    have hexp_k : (d : ℝ) * (1 - θ) + β_big * θ = 2 * (d : ℝ) + α + 1 / 2 := by
      dsimp [θ, β_big]; field_simp [hd_pos.ne']; ring
    have hexp_w : -(2 * (d : ℝ)) * (1 - θ) + -β_big * θ = -(3 * (d : ℝ) + α) := by
      dsimp [θ, β_big]; field_simp [hd_pos.ne']; ring
    have hrhs : (C_A * hκ.κ₁ ^ d * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) ^ (1 - θ) *
          (C_B * hκ.κ₁ ^ β_big * (1 + ‖w‖) ^ (-β_big)) ^ θ =
        C_int * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1 / 2) * (1 + ‖w‖) ^ (-(3 * (d : ℝ) + α)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hCA_pos.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hCB_pos.le (by positivity),
        ← Real.rpow_natCast hκ.κ₁ d, ← Real.rpow_mul hκ₁_pos.le, ← Real.rpow_mul hκ₁_pos.le,
        ← Real.rpow_mul h1w_pos.le, ← Real.rpow_mul h1w_pos.le]
      calc C_A ^ (1 - θ) * hκ.κ₁ ^ ((d : ℝ) * (1 - θ)) *
              (1 + ‖w‖) ^ (-(2 * (d : ℝ)) * (1 - θ)) *
              (C_B ^ θ * hκ.κ₁ ^ (β_big * θ) * (1 + ‖w‖) ^ (-β_big * θ))
          = (C_A ^ (1 - θ) * C_B ^ θ) *
              (hκ.κ₁ ^ ((d : ℝ) * (1 - θ)) * hκ.κ₁ ^ (β_big * θ)) *
              ((1 + ‖w‖) ^ (-(2 * (d : ℝ)) * (1 - θ)) * (1 + ‖w‖) ^ (-β_big * θ)) := by ring
        _ = C_int * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1 / 2) * (1 + ‖w‖) ^ (-(3 * (d : ℝ) + α)) := by
            rw [← hC_int_def, ← Real.rpow_add hκ₁_pos, ← Real.rpow_add h1w_pos, hexp_k, hexp_w]
    have hκ_mono : hκ.κ₁ ^ (2 * (d : ℝ) + α + 1 / 2) ≤ hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) :=
      Real.rpow_le_rpow_of_exponent_le hκ₁_ge1 (by linarith)
    change A_val ≤ _
    calc A_val = A_val ^ (1 - θ) * A_val ^ θ := hsplit_A
      _ ≤ (C_A * hκ.κ₁ ^ d * (1 + ‖w‖) ^ (-(2 * (d : ℝ)))) ^ (1 - θ) *
            (C_B * hκ.κ₁ ^ β_big * (1 + ‖w‖) ^ (-β_big)) ^ θ :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C_int * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1 / 2) *
            (1 + ‖w‖) ^ (-(3 * (d : ℝ) + α)) := hrhs
      _ ≤ C_int * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) *
            (1 + ‖w‖) ^ (-(3 * (d : ℝ) + α)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hκ_mono (by rw [hC_int_def]; positivity))
            (by positivity)

/-! ### Finite Lattice Covering of $Q_{\|z\|/2}(0)$ and Uniform Sum Bound -/

private def latCoord (step : ℝ) (k : Fin d → ℤ) : Ed :=
  WithLp.toLp 2 (fun i ↦ step * (k i : ℝ))

private def latPt (step : ℝ) (p : (Fin d → ℤ) × (Fin d → ℤ)) : PhaseSpace d :=
  phaseVec (latCoord step p.1) (latCoord step p.2)

private lemma abs_coord_le_norm_latPt {step : ℝ} (hstep : 0 ≤ step)
    (p : (Fin d → ℤ) × (Fin d → ℤ)) (i : Fin d) :
    step * |(p.1 i : ℝ)| ≤ ‖latPt step p‖ ∧ step * |(p.2 i : ℝ)| ≤ ‖latPt step p‖ := by
  have h1 : step * |(p.1 i : ℝ)| = ‖(latCoord step p.1) i‖ := by
    change step * |(p.1 i : ℝ)| = |step * (p.1 i : ℝ)|
    rw [abs_mul, abs_of_nonneg hstep]
  have h2 : step * |(p.2 i : ℝ)| = ‖(latCoord step p.2) i‖ := by
    change step * |(p.2 i : ℝ)| = |step * (p.2 i : ℝ)|
    rw [abs_mul, abs_of_nonneg hstep]
  refine ⟨?_, ?_⟩
  · calc step * |(p.1 i : ℝ)| = ‖(latCoord step p.1) i‖ := h1
      _ ≤ ‖latCoord step p.1‖ := PiLp.norm_apply_le (latCoord step p.1) i
      _ = ‖phasePos (latPt step p)‖ := rfl
      _ ≤ ‖latPt step p‖ := norm_phasePos_le _
  · calc step * |(p.2 i : ℝ)| = ‖(latCoord step p.2) i‖ := h2
      _ ≤ ‖latCoord step p.2‖ := PiLp.norm_apply_le (latCoord step p.2) i
      _ = ‖phaseVel (latPt step p)‖ := rfl
      _ ≤ ‖latPt step p‖ := norm_phaseVel_le _

private lemma exists_uniform_lattice_sum_bound (hd : 1 ≤ d) :
    let step : ℝ := ((d : ℝ) + 1)⁻¹
    ∃ S_lat : ℝ, 0 < S_lat ∧ ∀ (M : ℕ)
      (Λ : Finset ((Fin d → ℤ) × (Fin d → ℤ))),
      Λ ⊆ (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M) ×ˢ
        (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M) →
      ∑ p ∈ Λ, (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) ≤ S_lat := by
  intro step
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  let q_exp : ℝ := 1 + (2 * (d : ℝ))⁻¹
  have hq_gt1 : 1 < q_exp := by
    dsimp [q_exp]; linarith [show (0 : ℝ) < (2 * (d : ℝ))⁻¹ by positivity]
  let a_int : ℤ → ℝ := fun n ↦ (1 + step * |(n : ℝ)|) ^ (-q_exp)
  have ha_nn : ∀ n : ℤ, 0 ≤ a_int n := fun n ↦
    Real.rpow_nonneg (by positivity) _
  have ha_sum : Summable a_int := by
    have hnat : Summable fun m : ℕ ↦ a_int (m : ℤ) := by
      let g_dom : ℕ → ℝ := fun m ↦
        (if m = 0 then (1 : ℝ) else 0) + step ^ (-q_exp) * ((m : ℝ) ^ q_exp)⁻¹
      have hg_sum : Summable g_dom := by
        refine Summable.add ?_ ((Real.summable_nat_rpow_inv.2 hq_gt1).mul_left _)
        refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
        have hm0 : m ≠ 0 := by simpa using hm
        simp [hm0]
      refine Summable.of_nonneg_of_le (fun m ↦ ha_nn (m : ℤ)) (fun m ↦ ?_) hg_sum
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · change (1 + step * |((0 : ℕ) : ℝ)|) ^ (-q_exp) ≤
            1 + step ^ (-q_exp) * (((0 : ℕ) : ℝ) ^ q_exp)⁻¹
        rw [Nat.cast_zero, abs_zero, mul_zero, add_zero, Real.one_rpow]
        exact le_add_of_nonneg_right (by positivity)
      · have hm_ne : m ≠ 0 := hm_pos.ne'
        have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        dsimp [a_int, g_dom]
        simp only [hm_ne, ↓reduceIte, zero_add, Int.cast_natCast, abs_of_pos hm_r]
        have hle : step * (m : ℝ) ≤ 1 + step * (m : ℝ) := by linarith
        calc (1 + step * (m : ℝ)) ^ (-q_exp)
            ≤ (step * (m : ℝ)) ^ (-q_exp) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hstep_pos hm_r) hle (by linarith)
          _ = step ^ (-q_exp) * ((m : ℝ) ^ q_exp)⁻¹ := by
              rw [Real.mul_rpow hstep_pos.le hm_r.le, Real.rpow_neg hm_r.le]
    refine Summable.of_nat_of_neg hnat (hnat.congr fun m ↦ ?_)
    dsimp [a_int]; rw [Int.cast_neg, abs_neg]
  set A_sum : ℝ := ∑' n : ℤ, a_int n with hA_def
  have hA_ge1 : 1 ≤ A_sum := by
    have h0 : a_int 0 = 1 := by simp [a_int]
    rw [hA_def, ← h0]
    exact ha_sum.le_tsum 0 fun n _ ↦ ha_nn n
  set S_lat : ℝ := A_sum ^ (2 * d) with hS_def
  refine ⟨S_lat, by rw [hS_def]; positivity, fun M Λ hΛ ↦ ?_⟩
  let S_box := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M
  have hpt_le : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
      (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) ≤
        (∏ i : Fin d, a_int (p.1 i)) * ∏ i : Fin d, a_int (p.2 i) := fun p ↦ by
    have h1p : 0 < 1 + ‖latPt step p‖ := by linarith [norm_nonneg (latPt step p)]
    have hc1 : ∀ i : Fin d, (1 + ‖latPt step p‖) ^ (-q_exp) ≤ a_int (p.1 i) := fun i ↦ by
      have hi := (abs_coord_le_norm_latPt hstep_pos.le p i).1
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hc2 : ∀ i : Fin d, (1 + ‖latPt step p‖) ^ (-q_exp) ≤ a_int (p.2 i) := fun i ↦ by
      have hi := (abs_coord_le_norm_latPt hstep_pos.le p i).2
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hp1 : ((1 + ‖latPt step p‖) ^ (-q_exp)) ^ d ≤ ∏ i : Fin d, a_int (p.1 i) := by
      calc ((1 + ‖latPt step p‖) ^ (-q_exp)) ^ d
          = ∏ _i : Fin d, (1 + ‖latPt step p‖) ^ (-q_exp) := by simp
        _ ≤ ∏ i : Fin d, a_int (p.1 i) := by gcongr with i; exact hc1 i
    have hp2 : ((1 + ‖latPt step p‖) ^ (-q_exp)) ^ d ≤ ∏ i : Fin d, a_int (p.2 i) := by
      calc ((1 + ‖latPt step p‖) ^ (-q_exp)) ^ d
          = ∏ _i : Fin d, (1 + ‖latPt step p‖) ^ (-q_exp) := by simp
        _ ≤ ∏ i : Fin d, a_int (p.2 i) := by gcongr with i; exact hc2 i
    have hexp_eq : (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) =
        ((1 + ‖latPt step p‖) ^ (-q_exp)) ^ d * ((1 + ‖latPt step p‖) ^ (-q_exp)) ^ d := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul h1p.le, ← Real.rpow_add h1p]
      congr 1
      dsimp [q_exp]; field_simp [hd_pos.ne']; ring
    rw [hexp_eq]
    exact mul_le_mul hp1 hp2 (by positivity) (Finset.prod_nonneg fun i _ ↦ ha_nn _)
  have hbox_sum : ∑ k ∈ S_box, ∏ i : Fin d, a_int (k i) ≤ A_sum ^ d := by
    rw [← Finset.sum_pow' (Finset.Icc (-(M : ℤ)) M) a_int d]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun n _ ↦ ha_nn n)
      (ha_sum.sum_le_tsum (Finset.Icc (-(M : ℤ)) M) fun n _ ↦ ha_nn n) d
  calc ∑ p ∈ Λ, (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1))
      ≤ ∑ p ∈ S_box ×ˢ S_box, (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hΛ fun _ _ _ ↦ by positivity
    _ ≤ ∑ p ∈ S_box ×ˢ S_box,
          ((∏ i : Fin d, a_int (p.1 i)) * ∏ i : Fin d, a_int (p.2 i)) :=
        Finset.sum_le_sum fun p _ ↦ hpt_le p
    _ = (∑ k₁ ∈ S_box, ∏ i : Fin d, a_int (k₁ i)) *
          (∑ k₂ ∈ S_box, ∏ i : Fin d, a_int (k₂ i)) := by
        rw [Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum]
    _ ≤ A_sum ^ d * A_sum ^ d :=
        mul_le_mul hbox_sum hbox_sum
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ha_nn _) (by positivity)
    _ = S_lat := by rw [hS_def, two_mul, pow_add]

private lemma exists_mem_lattice_cover (hd : 1 ≤ d) (z y : PhaseSpace d)
    (hy : y ∈ phaseCube (‖z‖ / 2) 0) :
    let step : ℝ := ((d : ℝ) + 1)⁻¹
    let M : ℕ := ⌊(‖z‖ / 2) / step⌋₊ + 1
    let S_box := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M
    ∃ p ∈ (S_box ×ˢ S_box).filter (fun p ↦ ‖latPt step p‖ ≤ (3 / 4 : ℝ) * ‖z‖ + 2),
      y ∈ phaseCube 1 (latPt step p) := by
  intro step M S_box
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  let k_x : Fin d → ℤ := fun i ↦ ⌊(phasePos y) i / step⌋
  let k_v : Fin d → ℤ := fun i ↦ ⌊(phaseVel y) i / step⌋
  have hy_pos_le : ‖phasePos y‖ ≤ ‖z‖ / 2 := by
    have := hy.1; rwa [phasePos_zero, zero_sub, norm_neg] at this
  have hy_vel_le : ‖phaseVel y‖ ≤ ‖z‖ / 2 := by
    have := hy.2; rwa [phaseVel_zero, zero_sub, norm_neg] at this
  have hk_mem : ∀ (u : Ed), ‖u‖ ≤ ‖z‖ / 2 →
      (fun i : Fin d ↦ ⌊u i / step⌋) ∈ S_box := fun u hu ↦ by
    rw [Fintype.mem_piFinset]
    intro i
    have hui : |u i| ≤ ‖z‖ / 2 := by
      calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u‖ := PiLp.norm_apply_le u i
        _ ≤ ‖z‖ / 2 := hu
    have hdiv_le : |u i / step| ≤ (M : ℝ) := by
      rw [abs_div, abs_of_pos hstep_pos]
      have h1 : |u i| / step ≤ (‖z‖ / 2) / step := div_le_div_of_nonneg_right hui hstep_pos.le
      have h2 : (‖z‖ / 2) / step ≤ (M : ℝ) := by
        dsimp [M]; push_cast
        exact (Nat.lt_floor_add_one _).le
      exact h1.trans h2
    rw [abs_le] at hdiv_le
    rw [Finset.mem_Icc]
    refine ⟨Int.le_floor.2 (by push_cast; exact hdiv_le.1), ?_⟩
    exact Int.cast_le.1 ((Int.floor_le _).trans (by push_cast; exact hdiv_le.2))
  have hdist_le_one : ∀ (u : Ed),
      ‖latCoord step (fun i ↦ ⌊u i / step⌋) - u‖ ≤ 1 := fun u ↦ by
    have hcoord : ∀ i : Fin d, |(latCoord step (fun j ↦ ⌊u j / step⌋) - u) i| ≤ step := fun i ↦ by
      change |step * (⌊u i / step⌋ : ℝ) - u i| ≤ step
      have h1 := Int.floor_le (u i / step)
      have h2 := (Int.lt_floor_add_one (u i / step)).le
      have heq : |step * (⌊u i / step⌋ : ℝ) - u i| =
          |step * (⌊u i / step⌋ : ℝ) - step * (u i / step)| := by
        congr 2; field_simp [hstep_pos.ne']
      rw [heq, ← mul_sub, abs_mul, abs_of_pos hstep_pos]
      exact mul_le_of_le_one_right hstep_pos.le (abs_le.2 ⟨by linarith, by linarith⟩)
    have hsq : ‖latCoord step (fun i ↦ ⌊u i / step⌋) - u‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖(latCoord step (fun j ↦ ⌊u j / step⌋) - u) i‖ ^ 2
          ≤ ∑ _i : Fin d, step ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = (d : ℝ) * step ^ 2 := by simp
        _ ≤ 1 ^ 2 := by
            dsimp [step]
            have h1 : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
              have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              nlinarith only [hd_nn]
            rw [inv_pow, ← div_eq_mul_inv, one_pow]
            exact (div_le_one (by positivity)).2 h1
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq
  have hcube : y ∈ phaseCube 1 (latPt step (k_x, k_v)) :=
    ⟨hdist_le_one (phasePos y), hdist_le_one (phaseVel y)⟩
  have hnorm_p : ‖latPt step (k_x, k_v)‖ ≤ (3 / 4 : ℝ) * ‖z‖ + 2 := by
    have hy_norm : ‖y‖ ≤ (3 / 4 : ℝ) * ‖z‖ := by
      have h1 := norm_le_sqrt_two_mul_of_mem_phaseCube_zero (by positivity) hy
      have hrt : Real.sqrt 2 / 2 ≤ 3 / 4 := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
        rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
      calc ‖y‖ ≤ Real.sqrt 2 * (‖z‖ / 2) := h1
        _ = (Real.sqrt 2 / 2) * ‖z‖ := by ring
        _ ≤ (3 / 4 : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_right hrt (norm_nonneg z)
    have hdiff_norm : ‖latPt step (k_x, k_v) - y‖ ≤ 2 := by
      have hsq : ‖latPt step (k_x, k_v) - y‖ ^ 2 ≤ 2 ^ 2 := by
        rw [← phaseVec_phasePos_phaseVel (latPt step (k_x, k_v) - y), norm_phaseVec_sq]
        have hx1 : ‖phasePos (latPt step (k_x, k_v) - y)‖ ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by
            simpa [latPt] using hdist_le_one (phasePos y)) 2
        have hv1 : ‖phaseVel (latPt step (k_x, k_v) - y)‖ ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by
            simpa [latPt] using hdist_le_one (phaseVel y)) 2
        linarith only [hx1, hv1]
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_two hsq
    have htri : ‖latPt step (k_x, k_v)‖ ≤ ‖latPt step (k_x, k_v) - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (latPt step (k_x, k_v) - y) y
    linarith only [htri, hy_norm, hdiff_norm]
  refine ⟨(k_x, k_v), Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨hk_mem _ hy_pos_le, hk_mem _ hy_vel_le⟩, hnorm_p⟩, hcube⟩

/-! ### Shear-Profile Comparison -/

private lemma kineticKernelN_shift_le_of_norm_le (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (z w : PhaseSpace d) (hw : ‖w‖ ≤ (3 / 4 : ℝ) * ‖z‖ + 2) :
    (1 + ‖w‖) ^ (-((d : ℝ) + α - 1)) * kineticKernelN ((d : ℝ) + α) (z - w) ≤
      (9 : ℝ) ^ (2 * (d : ℝ) + 2 * α) * kineticKernelN ((d : ℝ) + α) z := by
  let β : ℝ := (d : ℝ) + α
  let γ : ℝ := β - 1
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγ_pos : 0 < γ := by dsimp [γ, β]; linarith only [hd1, hα0]
  have h1β_pos : 0 < 1 + β := by dsimp [β]; linarith only [hd1, hα0]
  -- Radial factor: (1 + ‖z - w‖)^{-(1 + β)} ≤ 9^{1 + β} (1 + ‖z‖)^{-(1 + β)}
  have hrad : (1 + ‖z - w‖) ^ (-(1 + β)) ≤ (9 : ℝ) ^ (1 + β) * (1 + ‖z‖) ^ (-(1 + β)) := by
    have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
      simpa only [add_sub_cancel] using norm_add_le w (z - w)
    have h1z : 1 + ‖z‖ ≤ 9 * (1 + ‖z - w‖) := by
      have hzw_nn := norm_nonneg (z - w)
      linarith only [htri, hw, hzw_nn]
    exact rpow_neg_le_mul_of_le (by linarith only [norm_nonneg z]) (by norm_num) h1β_pos.le h1z
  -- Shear factor: (1 + ‖w‖)^{-γ} M_β(z - w) ≤ 9^γ M_β(z) across K₀ ≤ 8, ‖w‖ > K₀/4, ‖w‖ ≤ K₀/4
  have hshear : (1 + ‖w‖) ^ (-γ) * shearFactor β (z - w) ≤
      (9 : ℝ) ^ γ * shearFactor β z := by
    let K₀ : ℝ := minShearNorm z
    have hK₀_nn : 0 ≤ K₀ := minShearNorm_nonneg z
    have h1w_le1 : (1 + ‖w‖) ^ (-γ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [norm_nonneg w]) (by linarith)
    have hsf_le1 : shearFactor β (z - w) ≤ 1 := by
      rw [shearFactor_def, show 1 - β = -γ from by dsimp [γ]; ring]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith only [minShearNorm_nonneg (z - w)]) (by linarith)
    have hsf_z_eq : shearFactor β z = (K₀ + 1) ^ (-γ) := by
      rw [shearFactor_def, show 1 - β = -γ from by dsimp [γ]; ring]
    rcases le_or_gt K₀ 8 with hK8 | hK8
    · -- Case 1: K₀ ≤ 8
      have h1 : 1 ≤ (9 : ℝ) ^ γ * shearFactor β z := by
        have hrp := rpow_neg_le_mul_of_le (x := 1) (y := K₀ + 1) (c := 9) (p := γ)
          (by linarith only [hK₀_nn]) (by norm_num) hγ_pos.le (by linarith only [hK8])
        rwa [Real.one_rpow, ← hsf_z_eq] at hrp
      calc (1 + ‖w‖) ^ (-γ) * shearFactor β (z - w)
          ≤ 1 * 1 := mul_le_mul h1w_le1 hsf_le1 (shearFactor_pos β _).le zero_le_one
        _ = 1 := one_mul 1
        _ ≤ (9 : ℝ) ^ γ * shearFactor β z := h1
    · rcases lt_or_ge (K₀ / 4) ‖w‖ with hw_big | hw_small
      · -- Case 2: K₀ > 8 and ‖w‖ > K₀ / 4
        have h1 : (1 + ‖w‖) ^ (-γ) ≤ (9 : ℝ) ^ γ * shearFactor β z := by
          rw [hsf_z_eq]
          exact rpow_neg_le_mul_of_le (by linarith only [hK₀_nn]) (by norm_num) hγ_pos.le
            (by linarith only [hK8, hw_big])
        calc (1 + ‖w‖) ^ (-γ) * shearFactor β (z - w)
            ≤ (1 + ‖w‖) ^ (-γ) * 1 := mul_le_mul_of_nonneg_left hsf_le1 (by positivity)
          _ = (1 + ‖w‖) ^ (-γ) := mul_one _
          _ ≤ (9 : ℝ) ^ γ * shearFactor β z := h1
      · -- Case 3: K₀ > 8 and ‖w‖ ≤ K₀ / 4
        have hmin_zw : K₀ / 2 ≤ minShearNorm (z - w) := by
          rw [le_minShearNorm_iff]
          intro s hs
          have hsz : K₀ ≤ ‖transportShear s z‖ := minShearNorm_le_of_mem_Icc z hs
          have hsw : ‖transportShear s w‖ ≤ 2 * ‖w‖ := norm_transportShear_le hs w
          have htri : ‖transportShear s z‖ ≤
              ‖transportShear s (z - w)‖ + ‖transportShear s w‖ := by
            have heq : transportShear s z = transportShear s (z - w) + transportShear s w := by
              rw [transportShear_sub, sub_add_cancel]
            rw [heq]; exact norm_add_le _ _
          linarith only [hsz, hsw, htri, hw_small]
        have hsf_cmp : shearFactor β (z - w) ≤ (9 : ℝ) ^ γ * shearFactor β z := by
          rw [shearFactor_def, hsf_z_eq, show 1 - β = -γ from by dsimp [γ]; ring]
          exact rpow_neg_le_mul_of_le (by linarith only [hK₀_nn]) (by norm_num) hγ_pos.le
            (by linarith only [hmin_zw, hK₀_nn])
        calc (1 + ‖w‖) ^ (-γ) * shearFactor β (z - w)
            ≤ 1 * shearFactor β (z - w) :=
              mul_le_mul_of_nonneg_right h1w_le1 (shearFactor_pos β _).le
          _ ≤ (9 : ℝ) ^ γ * shearFactor β z := by rw [one_mul]; exact hsf_cmp
  -- Multiply radial and shear bounds
  calc (1 + ‖w‖) ^ (-γ) * kineticKernelN β (z - w)
      = (1 + ‖z - w‖) ^ (-(1 + β)) * ((1 + ‖w‖) ^ (-γ) * shearFactor β (z - w)) := by
        rw [kineticKernelN_def]; ring
    _ ≤ ((9 : ℝ) ^ (1 + β) * (1 + ‖z‖) ^ (-(1 + β))) * ((9 : ℝ) ^ γ * shearFactor β z) :=
        mul_le_mul hrad hshear (mul_nonneg (by positivity) (shearFactor_pos β _).le) (by positivity)
    _ = ((9 : ℝ) ^ (1 + β) * (9 : ℝ) ^ γ) * ((1 + ‖z‖) ^ (-(1 + β)) * shearFactor β z) := by ring
    _ = (9 : ℝ) ^ (2 * (d : ℝ) + 2 * α) * kineticKernelN β z := by
        rw [← Real.rpow_add (by norm_num), ← kineticKernelN_def]
        congr 2; dsimp [γ, β]; ring

/-! ### Unit-Time Iterated-Derivative Upper Bound (`\label{TSE3}` at $t = 1, 1 \le \kappa_0$) -/

/-- **Unit-time iterated-derivative upper bound (`\label{TSE3}` under `\label{Con3}`)**:
for every $j \in \mathbb{N}$, there exists $C = C(d, \alpha, j) > 0$ such that for every
`IsStableLikeKernel κ` with $1 \le \kappa_0$ and every $z \in \mathbb{R}^{2d}$,
$\|\nabla^j p_1^\nu(z)\| \le C \kappa_1^{3 + 4d + 3\alpha} \mathcal{N}_{d + \alpha}(z)$. -/
theorem norm_iteratedFDeriv_kineticHeatKernel_one_le (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        ‖iteratedFDeriv ℝ j (kineticHeatKernel (stableLikeLevyMeasure α κ) 1) z‖ ≤
          C * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let β_tail : ℝ := 2 * (d : ℝ) + 2 * α
  have hβ_tail_nn : 0 ≤ β_tail := by dsimp [β_tail]; positivity
  obtain ⟨C_tail, hC_tail_pos, htail_q⟩ :=
    norm_iteratedFDeriv_smallJumpDensity_le hd hα0 hα2 j hβ_tail_nn
  obtain ⟨C_int, hC_int_pos, hint_q⟩ :=
    norm_iteratedFDeriv_smallJumpDensity_le_interp hd hα0 hα2 j
  obtain ⟨⟨C_lj, hC_lj_pos, hlj_up⟩, _⟩ := prob_prmFiniteJumpPath_largeJump_bounds hd hα0 hα2
  obtain ⟨S_lat, hS_lat_pos, hlat_sum⟩ := exists_uniform_lattice_sum_bound hd
  set C_I1 : ℝ := C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) * C_lj *
      (9 : ℝ) ^ (2 * (d : ℝ) + 2 * α) * S_lat with hCI1_def
  set C_I2 : ℝ := C_tail * (2 : ℝ) ^ (3 * (d : ℝ) + 3 * α - 1) with hCI2_def
  set C_tot : ℝ := C_I1 + C_I2 with hCtot_def
  have hCI1_pos : 0 < C_I1 := by rw [hCI1_def]; positivity
  have hCI2_pos : 0 < C_I2 := by rw [hCI2_def]; positivity
  refine ⟨C_tot, add_pos hCI1_pos hCI2_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩
  have hκ₁_ge1 : 1 ≤ hκ.κ₁ := hκ₀.trans hκ.κ₀_le_κ₁
  have hκ₁_pos : 0 < hκ.κ₁ := zero_lt_one.trans_le hκ₁_ge1
  have := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  let P := smallJumpPrmLaw (largeJumpMeasure1 α κ)
  obtain ⟨hint_exp, hexp_eq⟩ :=
    iteratedFDeriv_kineticHeatKernel_eq_expect_smallJumpDensity hd hα0 hα2 hκ zero_lt_one j z
  let f_ω : Measure (ℝ × Ed) → ℝ := fun ω ↦
    ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1)
      (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1)‖
  have hf_int : Integrable f_ω P := hint_exp.norm
  have hf_nn : ∀ ω, 0 ≤ f_ω ω := fun _ ↦ norm_nonneg _
  let E_in : Set (Measure (ℝ × Ed)) :=
    {ω | z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube (‖z‖ / 2) 0}
  have hE_in_meas : MeasurableSet E_in :=
    (measurableSet_phaseCube (‖z‖ / 2) 0).preimage
      (measurable_const.sub (measurable_kineticPath_prmFiniteJumpPath zero_le_one))
  -- Split expectation into E_in (near Q_{‖z‖/2}(0)) and E_inᶜ (outer tail)
  have hsplit_norm : ‖iteratedFDeriv ℝ j (kineticHeatKernel (stableLikeLevyMeasure α κ) 1) z‖ ≤
      (∫ ω in E_in, f_ω ω ∂P) + ∫ ω in E_inᶜ, f_ω ω ∂P := by
    rw [hexp_eq, integral_add_compl hE_in_meas hf_int]
    exact norm_integral_le_integral_norm _
  -- Outer tail E_inᶜ bound (\label{upper-bound-1} second term, L1223–1230)
  have hI2_le : ∫ ω in E_inᶜ, f_ω ω ∂P ≤
      C_I2 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z := by
    have hpt_out : ∀ ω ∈ E_inᶜ,
        f_ω ω ≤ C_I2 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z := by
      intro ω hω
      let w := z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1
      have hw_gt : ‖z‖ / 2 < ‖w‖ := by
        have hnot : w ∉ phaseCube (‖z‖ / 2) 0 := hω
        rw [mem_phaseCube, phasePos_zero, phaseVel_zero, zero_sub, zero_sub,
          norm_neg, norm_neg] at hnot
        rcases not_and_or.1 hnot with hx | hv
        · exact (not_le.1 hx).trans_le (norm_phasePos_le w)
        · exact (not_le.1 hv).trans_le (norm_phaseVel_le w)
      have h1z_le : 1 + ‖z‖ ≤ 2 * (1 + ‖w‖) := by linarith only [hw_gt]
      have hrp_w : (1 + ‖w‖) ^ (-β_tail) ≤ (2 : ℝ) ^ β_tail * (1 + ‖z‖) ^ (-β_tail) :=
        rpow_neg_le_mul_of_le (by linarith only [norm_nonneg z]) zero_lt_two hβ_tail_nn h1z_le
      have hz_split : (1 + ‖z‖) ^ (-β_tail) =
          (1 + ‖z‖) ^ (-(1 + ((d : ℝ) + α))) * (1 + ‖z‖) ^ (-((d : ℝ) + α - 1)) := by
        rw [← Real.rpow_add (by linarith only [norm_nonneg z])]
        congr 1; dsimp [β_tail]; ring
      have hshear_z : (1 + ‖z‖) ^ (-((d : ℝ) + α - 1)) ≤
          (2 : ℝ) ^ ((d : ℝ) + α - 1) * shearFactor ((d : ℝ) + α) z := by
        rw [shearFactor_def, show 1 - ((d : ℝ) + α) = -((d : ℝ) + α - 1) by ring]
        exact rpow_neg_le_mul_of_le (by linarith only [minShearNorm_nonneg z]) zero_lt_two
          (by linarith only [hd1, hα0]) (by linarith only [minShearNorm_le_two_mul_norm z])
      have hκ_up : hκ.κ₁ ^ β_tail ≤ hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) :=
        Real.rpow_le_rpow_of_exponent_le hκ₁_ge1 (by dsimp [β_tail]; linarith only [hd1, hα0])
      calc f_ω ω
          ≤ C_tail * hκ.κ₁ ^ β_tail * (1 + ‖w‖) ^ (-β_tail) := htail_q hκ hκ₀ w
        _ ≤ C_tail * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) *
              ((2 : ℝ) ^ β_tail * (1 + ‖z‖) ^ (-β_tail)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hκ_up hC_tail_pos.le) hrp_w
              (by positivity) (by positivity)
        _ = C_tail * (2 : ℝ) ^ β_tail * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) *
              (1 + ‖z‖) ^ (-(1 + ((d : ℝ) + α))) * (1 + ‖z‖) ^ (-((d : ℝ) + α - 1)) := by
            rw [hz_split]; ring
        _ ≤ C_tail * (2 : ℝ) ^ β_tail * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) *
              (1 + ‖z‖) ^ (-(1 + ((d : ℝ) + α))) *
              ((2 : ℝ) ^ ((d : ℝ) + α - 1) * shearFactor ((d : ℝ) + α) z) :=
            mul_le_mul_of_nonneg_left hshear_z (by positivity)
        _ = C_I2 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z := by
            rw [hCI2_def, kineticKernelN_def]
            have hpow2 : (2 : ℝ) ^ β_tail * (2 : ℝ) ^ ((d : ℝ) + α - 1) =
                (2 : ℝ) ^ (3 * (d : ℝ) + 3 * α - 1) := by
              rw [← Real.rpow_add zero_lt_two]; congr 1; dsimp [β_tail]; ring
            calc C_tail * (2 : ℝ) ^ β_tail * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) *
                    (1 + ‖z‖) ^ (-(1 + ((d : ℝ) + α))) *
                    ((2 : ℝ) ^ ((d : ℝ) + α - 1) * shearFactor ((d : ℝ) + α) z)
                = C_tail * ((2 : ℝ) ^ β_tail * (2 : ℝ) ^ ((d : ℝ) + α - 1)) *
                    hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) *
                    ((1 + ‖z‖) ^ (-(1 + ((d : ℝ) + α))) * shearFactor ((d : ℝ) + α) z) := by ring
              _ = _ := by rw [hpow2]
    calc ∫ ω in E_inᶜ, f_ω ω ∂P
        ≤ ∫ _ω in E_inᶜ,
            (C_I2 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z) ∂P :=
          setIntegral_mono_on hf_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hE_in_meas.compl hpt_out
      _ = P.real E_inᶜ *
            (C_I2 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (C_I2 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z) := by
          have hp1 : P.real E_inᶜ ≤ 1 := by
            rw [measureReal_def]
            exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
          exact mul_le_mul_of_nonneg_right hp1
            (mul_nonneg (by positivity) (kineticKernelN_pos _ z).le)
      _ = C_I2 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z := one_mul _
  -- Inner region E_in bound via finite lattice cover Λ_z (\label{HA1}, L1233–1294)
  let step : ℝ := ((d : ℝ) + 1)⁻¹
  let M : ℕ := ⌊(‖z‖ / 2) / step⌋₊ + 1
  let S_box := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M
  let Λ_z := (S_box ×ˢ S_box).filter (fun p ↦ ‖latPt step p‖ ≤ (3 / 4 : ℝ) * ‖z‖ + 2)
  have hΛ_sub : Λ_z ⊆ S_box ×ˢ S_box := Finset.filter_subset _ _
  let E_p : (Fin d → ℤ) × (Fin d → ℤ) → Set (Measure (ℝ × Ed)) := fun p ↦
    {ω | z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube 1 (latPt step p)}
  have hEp_meas : ∀ p, MeasurableSet (E_p p) := fun p ↦
    (measurableSet_phaseCube 1 (latPt step p)).preimage
      (measurable_const.sub (measurable_kineticPath_prmFiniteJumpPath zero_le_one))
  have hcov_pt : ∀ ω, E_in.indicator f_ω ω ≤
      ∑ p ∈ Λ_z, (E_p p).indicator f_ω ω := fun ω ↦ by
    by_cases hω : ω ∈ E_in
    · rw [Set.indicator_of_mem hω]
      obtain ⟨p₀, hp₀_mem, hp₀_cube⟩ := exists_mem_lattice_cover hd z _ hω
      have hω_p₀ : ω ∈ E_p p₀ := hp₀_cube
      calc f_ω ω = (E_p p₀).indicator f_ω ω := (Set.indicator_of_mem hω_p₀ f_ω).symm
        _ ≤ ∑ p ∈ Λ_z, (E_p p).indicator f_ω ω :=
            Finset.single_le_sum (f := fun p ↦ (E_p p).indicator f_ω ω)
              (fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) ω) hp₀_mem
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) ω
  have hterm_p : ∀ p ∈ Λ_z,
      ∫ ω in E_p p, f_ω ω ∂P ≤
        C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) * C_lj *
          (9 : ℝ) ^ (2 * (d : ℝ) + 2 * α) *
          hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) *
          kineticKernelN ((d : ℝ) + α) z *
          (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) := by
    intro p hp
    have hp_norm : ‖latPt step p‖ ≤ (3 / 4 : ℝ) * ‖z‖ + 2 := (Finset.mem_filter.1 hp).2
    -- Sup bound on f_ω ω over ω ∈ E_p p
    have hsup_p : ∀ ω ∈ E_p p,
        f_ω ω ≤ C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) *
          hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) *
          (1 + ‖latPt step p‖) ^ (-(3 * (d : ℝ) + α)) := fun ω hω ↦ by
      let w := z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1
      have hw_cube : latPt step p - w ∈ phaseCube 1 0 :=
        (mem_phaseCube_iff_sub_mem_zero 1 _ w).1 hω
      have hw_dist : ‖latPt step p - w‖ ≤ 2 := by
        have h1 := norm_le_sqrt_two_mul_of_mem_phaseCube_zero zero_le_one hw_cube
        have hrt : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        linarith only [h1, hrt]
      have htri : ‖latPt step p‖ ≤ ‖latPt step p - w‖ + ‖w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (latPt step p - w) w
      have h1p_le : 1 + ‖latPt step p‖ ≤ 3 * (1 + ‖w‖) := by
        linarith only [htri, hw_dist, norm_nonneg w]
      have hrp : (1 + ‖w‖) ^ (-(3 * (d : ℝ) + α)) ≤
          (3 : ℝ) ^ (3 * (d : ℝ) + α) * (1 + ‖latPt step p‖) ^ (-(3 * (d : ℝ) + α)) :=
        rpow_neg_le_mul_of_le (by linarith only [norm_nonneg (latPt step p)]) (by norm_num)
          (by positivity) h1p_le
      calc f_ω ω
          ≤ C_int * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) * (1 + ‖w‖) ^ (-(3 * (d : ℝ) + α)) :=
            hint_q hκ hκ₀ w
        _ ≤ C_int * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) *
              ((3 : ℝ) ^ (3 * (d : ℝ) + α) * (1 + ‖latPt step p‖) ^ (-(3 * (d : ℝ) + α))) :=
            mul_le_mul_of_nonneg_left hrp (by positivity)
        _ = C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) *
              (1 + ‖latPt step p‖) ^ (-(3 * (d : ℝ) + α)) := by ring
    -- Relate E_p p to {ω | Z_1^{(1)}(ω) ∈ phaseCube 1 (z - latPt step p)}
    have hEp_eq : E_p p =
        {ω | kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube 1 (z - latPt step p)} := by
      ext ω
      simp only [E_p, mem_ofPred_eq, mem_phaseCube, phasePos_sub, phaseVel_sub]
      constructor <;> intro ⟨hx, hv⟩ <;> refine ⟨?_, ?_⟩
      · rw [show phasePos z - phasePos (latPt step p) -
            phasePos (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) =
          -(phasePos (latPt step p) - (phasePos z -
            phasePos (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1))) by abel, norm_neg]
        exact hx
      · rw [show phaseVel z - phaseVel (latPt step p) -
            phaseVel (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) =
          -(phaseVel (latPt step p) - (phaseVel z -
            phaseVel (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1))) by abel, norm_neg]
        exact hv
      · rw [show phasePos (latPt step p) - (phasePos z -
            phasePos (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1)) =
          -(phasePos z - phasePos (latPt step p) -
            phasePos (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1)) by abel, norm_neg]
        exact hx
      · rw [show phaseVel (latPt step p) - (phaseVel z -
            phaseVel (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1)) =
          -(phaseVel z - phaseVel (latPt step p) -
            phaseVel (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1)) by abel, norm_neg]
        exact hv
    have hprob_p : P.real (E_p p) ≤
        C_lj * hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) *
          kineticKernelN ((d : ℝ) + α) (z - latPt step p) := by
      rw [hEp_eq]; exact hlj_up hκ hκ₀ (z - latPt step p)
    have hsplit_lat : (1 + ‖latPt step p‖) ^ (-(3 * (d : ℝ) + α)) =
        (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) *
          (1 + ‖latPt step p‖) ^ (-((d : ℝ) + α - 1)) := by
      rw [← Real.rpow_add (by linarith only [norm_nonneg (latPt step p)])]
      congr 1; ring
    have hshift_N := kineticKernelN_shift_le_of_norm_le hd hα0 z (latPt step p) hp_norm
    have hκ_prod : hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) * hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) =
        hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) := by
      rw [← Real.rpow_add hκ₁_pos]; congr 1; ring
    calc ∫ ω in E_p p, f_ω ω ∂P
        ≤ ∫ _ω in E_p p,
            (C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) *
              (1 + ‖latPt step p‖) ^ (-(3 * (d : ℝ) + α))) ∂P :=
          setIntegral_mono_on hf_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            (hEp_meas p) hsup_p
      _ = (C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) *
            (1 + ‖latPt step p‖) ^ (-(3 * (d : ℝ) + α))) * P.real (E_p p) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) * hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) *
            (1 + ‖latPt step p‖) ^ (-(3 * (d : ℝ) + α))) *
            (C_lj * hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) *
              kineticKernelN ((d : ℝ) + α) (z - latPt step p)) :=
          mul_le_mul_of_nonneg_left hprob_p (by positivity)
      _ = C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) * C_lj *
            (hκ.κ₁ ^ (2 * (d : ℝ) + α + 1) * hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α)) *
            (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) *
            ((1 + ‖latPt step p‖) ^ (-((d : ℝ) + α - 1)) *
              kineticKernelN ((d : ℝ) + α) (z - latPt step p)) := by
          rw [hsplit_lat]; ring
      _ ≤ C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) * C_lj *
            hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) *
            (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) *
            ((9 : ℝ) ^ (2 * (d : ℝ) + 2 * α) * kineticKernelN ((d : ℝ) + α) z) := by
          rw [hκ_prod]
          exact mul_le_mul_of_nonneg_left hshift_N (by positivity)
      _ = C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) * C_lj *
            (9 : ℝ) ^ (2 * (d : ℝ) + 2 * α) *
            hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) *
            kineticKernelN ((d : ℝ) + α) z *
            (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) := by ring
  have hI1_le : ∫ ω in E_in, f_ω ω ∂P ≤
      C_I1 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z := by
    let K_pref : ℝ := C_int * (3 : ℝ) ^ (3 * (d : ℝ) + α) * C_lj *
      (9 : ℝ) ^ (2 * (d : ℝ) + 2 * α) *
      hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z
    have hK_nn : 0 ≤ K_pref :=
      mul_nonneg (by positivity) (kineticKernelN_pos _ z).le
    calc ∫ ω in E_in, f_ω ω ∂P
        = ∫ ω, E_in.indicator f_ω ω ∂P := (integral_indicator hE_in_meas).symm
      _ ≤ ∫ ω, (∑ p ∈ Λ_z, (E_p p).indicator f_ω ω) ∂P :=
          integral_mono (hf_int.indicator hE_in_meas)
            (integrable_finsetSum _ fun p _ ↦ hf_int.indicator (hEp_meas p)) hcov_pt
      _ = ∑ p ∈ Λ_z, ∫ ω in E_p p, f_ω ω ∂P := by
          rw [integral_finsetSum _ fun p _ ↦ hf_int.indicator (hEp_meas p)]
          exact Finset.sum_congr rfl fun p _ ↦ integral_indicator (hEp_meas p)
      _ ≤ ∑ p ∈ Λ_z, K_pref * (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) :=
          Finset.sum_le_sum fun p hp ↦ hterm_p p hp
      _ = K_pref * ∑ p ∈ Λ_z, (1 + ‖latPt step p‖) ^ (-(2 * (d : ℝ) + 1)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ K_pref * S_lat := mul_le_mul_of_nonneg_left (hlat_sum M Λ_z hΛ_sub) hK_nn
      _ = C_I1 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z := by
          rw [hCI1_def]; dsimp only [K_pref]; ring
  calc ‖iteratedFDeriv ℝ j (kineticHeatKernel (stableLikeLevyMeasure α κ) 1) z‖
      ≤ (∫ ω in E_in, f_ω ω ∂P) + ∫ ω in E_inᶜ, f_ω ω ∂P := hsplit_norm
    _ ≤ C_I1 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z +
          C_I2 * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z :=
        add_le_add hI1_le hI2_le
    _ = C_tot * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z := by
        rw [hCtot_def]; ring

/-- **Unit-time scalar upper bound ($j = 0$)**:
$p_1^\nu(z) \le C \kappa_1^{3 + 4d + 3\alpha} \mathcal{N}_{d + \alpha}(z)$ for all $z \in
\mathbb{R}^{2d}$ when $1 \le \kappa_0$. -/
theorem kineticHeatKernel_one_upperBound (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        kineticHeatKernel (stableLikeLevyMeasure α κ) 1 z ≤
          C * hκ.κ₁ ^ (3 + 4 * (d : ℝ) + 3 * α) * kineticKernelN ((d : ℝ) + α) z := by
  obtain ⟨C, hC_pos, hC⟩ := norm_iteratedFDeriv_kineticHeatKernel_one_le hd hα0 hα2 0
  refine ⟨C, hC_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩
  have hnn := kineticHeatKernel_nonneg hd hα0 hα2 hκ zero_lt_one z
  have h0 := hC hκ hκ₀ z
  rwa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hnn] at h0

end UnitTimeHeatKernelBounds

end Papers.arxiv_2410_18614
