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

public import Papers.arxiv_2410_18614.HeatKernelConvolutions

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Rapid Decay of Small-Jump Density Derivatives (Lemma 2.2) and $Z_1^{(0,1)}$ Moments

**Lemma 2.2** (arbitrary-order polynomial decay of the small-jump
kinetic density $q_1(z)$ and all its iterated and mixed space-velocity Fréchet derivatives, with
sharp $\kappa_1^\beta$ constant dependence) and the uniform $2d$-th moment bound
$\mathbb{E}[\|Z_1^{(0,1)}\|^{2d}] \le C \kappa_1^d$ for Haojie Hou and Xicheng Zhang, *"Heat
kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with
standard Lean axioms.

## Main declarations

* **Lemma 2.2**:
  `pow_mul_norm_iteratedFDeriv_smallJumpDensity_le`,
  `norm_iteratedFDeriv_smallJumpDensity_le`,
  `norm_mixedSpaceVelFDeriv_smallJumpDensity_le`.
* **$2d$-th moment bound (`L1253` in Theorem 1.1(ii))**:
  `integral_norm_pow_smallJump_kernelSplit_le`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2: **Lemma 2.2** and $2d$-th moment estimate for
    $Z_1^{(0,1)}$ in proof of Theorem 1.1(ii).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform Nat NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

section SmallJumpRapidDecay

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-! ### Lemma 2.2 and $2d$-th Moment Bound for $Z_1^{(0,1)}$ -/

private def negMultPow (j : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ j ℂ).compContinuousLinearMap
    fun _ ↦ -ContinuousLinearMap.id ℝ ℂ

private lemma norm_negMultPow_le (j : ℕ) : ‖negMultPow j‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ j ℂ‖ ≤ 1 := by simp
  have hid : ‖-ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
    rw [norm_neg]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
  have hprod : ∏ _ : Fin j, ‖-ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hid
  calc ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ j ℂ‖ *
        ∏ _ : Fin j, ‖-ContinuousLinearMap.id ℝ ℂ‖
      ≤ 1 * 1 := mul_le_mul h1 hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma iteratedFDeriv_cexp_neg (j : ℕ) (u : ℂ) :
    iteratedFDeriv ℝ j (fun z : ℂ ↦ Complex.exp (-z)) u =
      Complex.exp (-u) • negMultPow j := by
  induction j generalizing u with
  | zero =>
      ext m
      simp [negMultPow, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  | succ j ih =>
      rw [iteratedFDeriv_succ_eq_comp_left]
      ext h
      have hfun : iteratedFDeriv ℝ j (fun z : ℂ ↦ Complex.exp (-z)) =
          fun z ↦ Complex.exp (-z) • negMultPow j := funext ih
      rw [hfun]
      have hexp_fd : HasFDerivAt (fun z : ℂ ↦ Complex.exp (-z))
          (Complex.exp (-u) • (-ContinuousLinearMap.id ℝ ℂ)) u := by
        refine (((Complex.hasDerivAt_exp (-u)).hasFDerivAt.restrictScalars ℝ).comp
          u (-ContinuousLinearMap.id ℝ ℂ).hasFDerivAt).congr_fderiv ?_
        ext v; simp [mul_comm]
      have hfd : HasFDerivAt (fun z : ℂ ↦ Complex.exp (-z) • negMultPow j)
          ((Complex.exp (-u) • (-ContinuousLinearMap.id ℝ ℂ)).smulRight (negMultPow j)) u :=
        hexp_fd.smul_const (negMultPow j)
      simp only [Function.comp_apply]
      rw [hfd.fderiv]
      simp [continuousMultilinearCurryLeftEquiv_symm_apply, ContinuousLinearMap.smulRight_apply,
        negMultPow, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, Fin.tail, mul_assoc]

private lemma norm_iteratedFDeriv_cexp_neg_le (j : ℕ) (u : ℂ) :
    ‖iteratedFDeriv ℝ j (fun z : ℂ ↦ Complex.exp (-z)) u‖ ≤ Real.exp (-u.re) := by
  rw [iteratedFDeriv_cexp_neg, norm_smul, Complex.norm_exp, Complex.neg_re]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_negMultPow_le j)

/-- Integer-exponent rapid decay of iterated derivatives of `smallJumpDensity α κ 1`
(uniform over all kernels $\kappa$ with $1 \le \kappa_0$). -/
theorem pow_mul_norm_iteratedFDeriv_smallJumpDensity_le (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (j m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        ‖z‖ ^ m * ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) z‖ ≤ C * hκ.κ₁ ^ m := by
  obtain ⟨c', hc'_pos, hc'⟩ := re_kineticFourierExponent_smallJump_ge_uniform hd hα0 hα2
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_gt1 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  set domExp : PhaseSpace d → ℝ := fun v ↦
    Real.exp (-(c' * min (‖(2 * Real.pi) • v‖ ^ 2) (‖(2 * Real.pi) • v‖ ^ α))) with hdomExp_def
  have hdomExp_cont : Continuous domExp := by
    have hn : Continuous (fun v : PhaseSpace d ↦ ‖(2 * Real.pi) • v‖) :=
      continuous_norm.comp (continuous_const_smul (2 * Real.pi))
    have hmin_c : Continuous (fun v : PhaseSpace d ↦
        min (‖(2 * Real.pi) • v‖ ^ 2) (‖(2 * Real.pi) • v‖ ^ α)) :=
      Continuous.min (hn.pow 2) (hn.rpow_const fun _ ↦ Or.inr hα0.le)
    rw [hdomExp_def]
    fun_prop
  have hdom_int : ∀ p n : ℕ,
      Integrable (fun v : PhaseSpace d ↦ ‖v‖ ^ p * (1 + ‖v‖) ^ n * domExp v) volume := by
    intro p n
    have hexp_bin : ∀ v : PhaseSpace d,
        (1 + ‖v‖) ^ n ≤ 2 ^ n * (1 + ‖v‖ ^ n) := fun v ↦ by
      rcases le_or_gt ‖v‖ 1 with hv1 | hv1
      · calc (1 + ‖v‖) ^ n ≤ (1 + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
          _ = 2 ^ n * 1 := by ring
          _ ≤ 2 ^ n * (1 + ‖v‖ ^ n) :=
              mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg v) n]) (by positivity)
      · calc (1 + ‖v‖) ^ n ≤ (2 * ‖v‖) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
          _ = 2 ^ n * ‖v‖ ^ n := mul_pow 2 ‖v‖ n
          _ ≤ 2 ^ n * (1 + ‖v‖ ^ n) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdom_q : ∀ q : ℕ, Integrable (fun v : PhaseSpace d ↦ ‖v‖ ^ q * domExp v) volume := by
      intro q
      have hcb : Integrable
          ((closedBall (0 : PhaseSpace d) 1).indicator fun _ ↦ (1 : ℝ)) volume :=
        (integrableOn_const (isCompact_closedBall (0 : PhaseSpace d) 1).measure_lt_top.ne)
          |>.integrable_indicator measurableSet_closedBall
      let c_eff : ℝ := c' * (2 * Real.pi) ^ α
      have hceff_pos : 0 < c_eff := by dsimp [c_eff]; positivity
      refine (hcb.add (integrable_pow_mul_exp_neg_rpow hα0 hceff_pos q)).mono'
        ((continuous_norm.pow q).mul hdomExp_cont).measurable.aestronglyMeasurable
        (ae_of_all _ fun v ↦ ?_)
      have hnn_d : 0 ≤ domExp v := by rw [hdomExp_def]; exact (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) q) hnn_d), Pi.add_apply]
      by_cases hv : v ∈ closedBall (0 : PhaseSpace d) 1
      · have hv1 : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hv
        rw [Set.indicator_of_mem hv]
        have h1 : ‖v‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg v) hv1
        have h2 : domExp v ≤ 1 := by
          rw [hdomExp_def]
          exact Real.exp_le_one_iff.2
            (neg_nonpos.2 (mul_nonneg hc'_pos.le
              (le_min (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))))
        calc ‖v‖ ^ q * domExp v ≤ 1 * 1 := mul_le_mul h1 h2 hnn_d zero_le_one
          _ ≤ 1 + ‖v‖ ^ q * Real.exp (-c_eff * ‖v‖ ^ α) := by
              linarith [mul_nonneg (pow_nonneg (norm_nonneg v) q)
                (Real.exp_pos (-c_eff * ‖v‖ ^ α)).le]
      · have hv1 : 1 < ‖v‖ := by simpa [Metric.mem_closedBall, not_le] using hv
        rw [Set.indicator_of_notMem hv, zero_add]
        have h2piv : 1 ≤ ‖(2 * Real.pi) • v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2pi_pos]
          nlinarith
        have hmin_eq : min (‖(2 * Real.pi) • v‖ ^ 2) (‖(2 * Real.pi) • v‖ ^ α) =
            (2 * Real.pi) ^ α * ‖v‖ ^ α := by
          have hr_le : ‖(2 * Real.pi) • v‖ ^ α ≤ ‖(2 * Real.pi) • v‖ ^ 2 := by
            rw [← Real.rpow_two]
            exact Real.rpow_le_rpow_of_exponent_le h2piv hα2.le
          rw [min_eq_right hr_le, norm_smul, Real.norm_eq_abs, abs_of_pos h2pi_pos,
            Real.mul_rpow h2pi_pos.le (norm_nonneg v)]
        rw [hdomExp_def]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg (norm_nonneg v) q)
        dsimp [c_eff]
        rw [hmin_eq]; linarith
    refine (((hdom_q p).add (hdom_q (p + n))).const_mul (2 ^ n)).mono'
      (((continuous_norm.pow p).mul ((continuous_const.add continuous_norm).pow n)).mul
        hdomExp_cont).measurable.aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)
    have hnn_d : 0 ≤ domExp v := by rw [hdomExp_def]; exact (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) p)
      (pow_nonneg (by positivity) n)) hnn_d)]
    calc ‖v‖ ^ p * (1 + ‖v‖) ^ n * domExp v
        ≤ ‖v‖ ^ p * (2 ^ n * (1 + ‖v‖ ^ n)) * domExp v :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hexp_bin v) (pow_nonneg (norm_nonneg v) p)) hnn_d
      _ = 2 ^ n * (‖v‖ ^ p * domExp v + ‖v‖ ^ (p + n) * domExp v) := by
          rw [pow_add]; ring
  choose B hB_pos hB using fun r : Fin m ↦
    norm_iteratedFDeriv_kineticFourierExponent_smallJump_le hd hα2 (r.1 + 1)
      (Nat.succ_le_succ (Nat.zero_le _))
  set M : ℝ := 1 + ∑ r : Fin m,
    (2 * Real.pi) ^ (r.1 + 1) * B r * ((2 * Real.pi) ^ (r.1 + 1) + 1) with hM_def
  have hM_ge1 : 1 ≤ M := by
    rw [hM_def]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ ?_)
    have := hB_pos r
    positivity
  set S_int : ℝ := ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (m + 1),
    (m ! : ℝ) * M ^ m * ∫ v : PhaseSpace d, ‖v‖ ^ p.1 * (1 + ‖v‖) ^ p.2 * domExp v with hS_def
  have hM_nn : 0 ≤ M := by linarith [hM_ge1]
  have hS_nn : 0 ≤ S_int := by
    rw [hS_def]
    exact Finset.sum_nonneg fun p _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_nn m))
        (integral_nonneg fun v ↦
          mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) _) (pow_nonneg (by positivity) _))
            (by rw [hdomExp_def]; exact (Real.exp_pos _).le))
  set C_out : ℝ := (2 * Real.pi) ^ j * ((2 : ℝ) * j + 2) ^ m * (S_int + 1) with hC_out_def
  have hC_out_pos : 0 < C_out := by
    rw [hC_out_def]
    exact mul_pos (mul_pos (pow_pos h2pi_pos j) (pow_pos (by positivity) m)) (by linarith [hS_nn])
  refine ⟨C_out, hC_out_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩
  have hκ₁_ge1 : 1 ≤ hκ.κ₁ := hκ₀.trans hκ.κ₀_le_κ₁
  have hκ₁_nn : 0 ≤ hκ.κ₁ := by linarith [hκ₁_ge1]
  set f : PhaseSpace d → ℂ := fun v ↦
    kineticFourierExponent (smallJumpMeasure0 α κ) 1 ((2 * Real.pi) • v) with hf_def
  set g : ℂ → ℂ := fun u ↦ Complex.exp (-u) with hg_def
  set F : PhaseSpace d → ℂ := g ∘ f with hF_def
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [hf_def]
    exact (contDiff_kineticFourierExponent_smallJump hd hα2 hκ).comp (contDiff_id.const_smul _)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [hg_def]; exact Complex.contDiff_exp.comp contDiff_neg
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [hF_def]; exact hg_smooth.comp hf_smooth
  -- Faà di Bruno pointwise bound on ‖iteratedFDeriv ℝ n F v‖ for all n ≤ m
  have hF_iter_le : ∀ n : ℕ, n ≤ m → ∀ v : PhaseSpace d,
      ‖iteratedFDeriv ℝ n F v‖ ≤
        (m ! : ℝ) * M ^ m * hκ.κ₁ ^ m * (1 + ‖v‖) ^ n * domExp v := by
    intro n hn v
    have hre_ge : c' * min (‖(2 * Real.pi) • v‖ ^ 2) (‖(2 * Real.pi) • v‖ ^ α) ≤ (f v).re := by
      have h1 := hc' hκ ((2 * Real.pi) • v)
      have hmin_nn : 0 ≤ min (‖(2 * Real.pi) • v‖ ^ 2) (‖(2 * Real.pi) • v‖ ^ α) :=
        le_min (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [hf_def]
      calc c' * min (‖(2 * Real.pi) • v‖ ^ 2) (‖(2 * Real.pi) • v‖ ^ α)
          = c' * 1 * min (‖(2 * Real.pi) • v‖ ^ 2) (‖(2 * Real.pi) • v‖ ^ α) := by ring
        _ ≤ c' * hκ.κ₀ * min (‖(2 * Real.pi) • v‖ ^ 2) (‖(2 * Real.pi) • v‖ ^ α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ₀ hc'_pos.le) hmin_nn
        _ ≤ (kineticFourierExponent (smallJumpMeasure0 α κ) 1 ((2 * Real.pi) • v)).re := h1
    have hexp_le : Real.exp (-(f v).re) ≤ domExp v := by
      rw [hdomExp_def]; exact Real.exp_le_exp.2 (neg_le_neg hre_ge)
    have hcomp_bound : ‖iteratedFDeriv ℝ n F v‖ ≤
        (n ! : ℝ) * Real.exp (-(f v).re) * (M * hκ.κ₁ * (1 + ‖v‖)) ^ n := by
      rw [hF_def]
      exact norm_iteratedFDeriv_comp_le (N := (⊤ : ℕ∞)) hg_smooth hf_smooth
        (WithTop.coe_le_coe.2 (le_top : (n : ℕ∞) ≤ ⊤)) v
        (C := Real.exp (-(f v).re))
        (D := M * hκ.κ₁ * (1 + ‖v‖))
        (fun i _ ↦ by rw [hg_def]; exact norm_iteratedFDeriv_cexp_neg_le i (f v))
        (fun i hi1 hin ↦ by
          let r : Fin m := ⟨i - 1, by omega⟩
          have hr_eq : r.1 + 1 = i := by dsimp [r]; omega
          have hsm := congrFun (iteratedFDeriv_comp_const_smul (i := i) (2 * Real.pi)
            ((contDiff_kineticFourierExponent_smallJump hd hα2 hκ).of_le
              (WithTop.coe_le_coe.2 le_top))) v
          have hnorm_f : ‖iteratedFDeriv ℝ i f v‖ =
              (2 * Real.pi) ^ i *
                ‖iteratedFDeriv ℝ i (kineticFourierExponent (smallJumpMeasure0 α κ) 1)
                  ((2 * Real.pi) • v)‖ := by
            rw [hf_def, hsm, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos h2pi_pos]
          have hbi := hB r hκ ((2 * Real.pi) • v)
          rw [hr_eq] at hbi
          have hMr_le : (2 * Real.pi) ^ i * B r * ((2 * Real.pi) ^ i + 1) ≤ M := by
            rw [hM_def]
            have hmem : (2 * Real.pi) ^ (r.1 + 1) * B r * ((2 * Real.pi) ^ (r.1 + 1) + 1) ≤
                ∑ s : Fin m, (2 * Real.pi) ^ (s.1 + 1) * B s *
                  ((2 * Real.pi) ^ (s.1 + 1) + 1) :=
              Finset.single_le_sum
                (f := fun s : Fin m ↦
                  (2 * Real.pi) ^ (s.1 + 1) * B s * ((2 * Real.pi) ^ (s.1 + 1) + 1))
                (fun s _ ↦ by have := hB_pos s; positivity) (Finset.mem_univ r)
            rw [hr_eq] at hmem
            linarith
          have h1v_pow : ‖v‖ ^ i ≤ (1 + ‖v‖) ^ i :=
            pow_le_pow_left₀ (norm_nonneg v) (by linarith) i
          have hone_pow : (1 : ℝ) ≤ (1 + ‖v‖) ^ i := one_le_pow₀ (by linarith [norm_nonneg v])
          have hpol : ‖(2 * Real.pi) • v‖ ^ i + 1 ≤
              ((2 * Real.pi) ^ i + 1) * (1 + ‖v‖) ^ i := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2pi_pos, mul_pow]
            nlinarith [pow_pos h2pi_pos i]
          have hstep : ‖iteratedFDeriv ℝ i f v‖ ≤ M * hκ.κ₁ * (1 + ‖v‖) ^ i := by
            rw [hnorm_f]
            calc (2 * Real.pi) ^ i *
                  ‖iteratedFDeriv ℝ i (kineticFourierExponent (smallJumpMeasure0 α κ) 1)
                    ((2 * Real.pi) • v)‖
                ≤ (2 * Real.pi) ^ i * (B r * hκ.κ₁ * (‖(2 * Real.pi) • v‖ ^ i + 1)) :=
                  mul_le_mul_of_nonneg_left hbi (by positivity)
              _ ≤ (2 * Real.pi) ^ i *
                    (B r * hκ.κ₁ * (((2 * Real.pi) ^ i + 1) * (1 + ‖v‖) ^ i)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hpol
                      (mul_nonneg (hB_pos r).le hκ₁_nn)) (by positivity)
              _ = ((2 * Real.pi) ^ i * B r * ((2 * Real.pi) ^ i + 1)) *
                    (hκ.κ₁ * (1 + ‖v‖) ^ i) := by ring
              _ ≤ M * (hκ.κ₁ * (1 + ‖v‖) ^ i) :=
                  mul_le_mul_of_nonneg_right hMr_le
                    (mul_nonneg hκ₁_nn (pow_nonneg (by positivity) i))
              _ = M * hκ.κ₁ * (1 + ‖v‖) ^ i := by ring
          have hM_pow : M ≤ M ^ i := le_self_pow₀ hM_ge1 (by omega)
          have hκ_pow : hκ.κ₁ ≤ hκ.κ₁ ^ i := le_self_pow₀ hκ₁_ge1 (by omega)
          calc ‖iteratedFDeriv ℝ i f v‖
              ≤ M * hκ.κ₁ * (1 + ‖v‖) ^ i := hstep
            _ ≤ M ^ i * hκ.κ₁ ^ i * (1 + ‖v‖) ^ i :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hM_pow hκ_pow hκ₁_nn (pow_nonneg hM_nn i)) (by positivity)
            _ = (M * hκ.κ₁ * (1 + ‖v‖)) ^ i := by rw [mul_pow, mul_pow])
    have hfac_le : (n ! : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_le hn
    have hM_le : M ^ n ≤ M ^ m := pow_le_pow_right₀ hM_ge1 hn
    have hκ_le : hκ.κ₁ ^ n ≤ hκ.κ₁ ^ m := pow_le_pow_right₀ hκ₁_ge1 hn
    calc ‖iteratedFDeriv ℝ n F v‖
        ≤ (n ! : ℝ) * Real.exp (-(f v).re) * (M * hκ.κ₁ * (1 + ‖v‖)) ^ n := hcomp_bound
      _ = ((n ! : ℝ) * M ^ n * hκ.κ₁ ^ n) * (1 + ‖v‖) ^ n * Real.exp (-(f v).re) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ ((m ! : ℝ) * M ^ m * hκ.κ₁ ^ m) * (1 + ‖v‖) ^ n * domExp v := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) n)) hexp_le
            (Real.exp_pos _).le
            (mul_nonneg
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_nn m))
                (pow_nonneg hκ₁_nn m))
              (pow_nonneg (by positivity) n))
          exact mul_le_mul
            (mul_le_mul hfac_le hM_le (pow_nonneg hM_nn n) (Nat.cast_nonneg _)) hκ_le
            (pow_nonneg hκ₁_nn n) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_nn m))
  have hF_int_all : ∀ (k n : ℕ), k ≤ (j : ℕ∞) → n ≤ (m : ℕ∞) →
      Integrable (fun v : PhaseSpace d ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n F v‖) volume := by
    intro k n _ hn
    have hn' : n ≤ m := WithTop.coe_le_coe.1 hn
    have hcont_fn : Continuous (fun v : PhaseSpace d ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n F v‖) :=
      (continuous_norm.pow k).mul
        ((hF_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).norm)
    refine ((hdom_int k n).const_mul ((m ! : ℝ) * M ^ m * hκ.κ₁ ^ m)).mono'
      hcont_fn.measurable.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) k) (norm_nonneg _))]
    calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ n F v‖
        ≤ ‖v‖ ^ k * ((m ! : ℝ) * M ^ m * hκ.κ₁ ^ m * (1 + ‖v‖) ^ n * domExp v) :=
          mul_le_mul_of_nonneg_left (hF_iter_le n hn' v) (pow_nonneg (norm_nonneg v) k)
      _ = ((m ! : ℝ) * M ^ m * hκ.κ₁ ^ m) * (‖v‖ ^ k * (1 + ‖v‖) ^ n * domExp v) := by ring
  have hfour_le := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (j : ℕ∞)) (N := (m : ℕ∞))
    (hF_smooth.of_le (WithTop.coe_le_coe.2 le_top)) hF_int_all le_rfl le_rfl z
  have hsd_iter : ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) z‖ ≤
      ‖iteratedFDeriv ℝ j (𝓕 F) z‖ := by
    have hF_fun : (fun v : PhaseSpace d ↦
        Complex.exp (-kineticFourierExponent (smallJumpMeasure0 α κ) 1 ((2 * Real.pi) • v))) =
        F := by
      ext v; rw [hF_def, Function.comp_apply, hg_def, hf_def]
    have hsd_eq : smallJumpDensity α κ 1 = Complex.reCLM ∘ 𝓕 F := by
      ext x; rw [smallJumpDensity_def, kineticHeatKernel_eq_re_fourier, hF_fun]; rfl
    have hF_c1 : ContDiff ℝ (⊤ : ℕ∞) (𝓕 F) :=
      Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun k _ ↦ by
        refine ((hdom_int k 0).const_mul ((m ! : ℝ) * M ^ m * hκ.κ₁ ^ m)).mono'
          ((continuous_norm.pow k).mul hF_smooth.continuous.norm).measurable.aestronglyMeasurable
          (ae_of_all _ fun v ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) k) (norm_nonneg _))]
        have h0 := hF_iter_le 0 (Nat.zero_le m) v
        rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h0
        calc ‖v‖ ^ k * ‖F v‖
            ≤ ‖v‖ ^ k * ((m ! : ℝ) * M ^ m * hκ.κ₁ ^ m * domExp v) :=
              mul_le_mul_of_nonneg_left h0 (pow_nonneg (norm_nonneg v) k)
          _ = ((m ! : ℝ) * M ^ m * hκ.κ₁ ^ m) * (‖v‖ ^ k * (1 + ‖v‖) ^ 0 * domExp v) := by ring
    rw [hsd_eq, Complex.reCLM.iteratedFDeriv_comp_left hF_c1.contDiffAt
      (WithTop.coe_le_coe.2 le_top)]
    have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
        simpa using Complex.abs_re_le_norm c
    exact (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hre_norm)
  have hsum_le : ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (m + 1),
      (∫ v : PhaseSpace d, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖) ≤
      (S_int + 1) * hκ.κ₁ ^ m := by
    calc ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (m + 1),
          (∫ v : PhaseSpace d, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖)
        ≤ ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (m + 1),
            ((m ! : ℝ) * M ^ m *
              (∫ v : PhaseSpace d, ‖v‖ ^ p.1 * (1 + ‖v‖) ^ p.2 * domExp v)) * hκ.κ₁ ^ m := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp1 : p.1 ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
          have hp2 : p.2 ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).2)
          have hint_lhs := hF_int_all p.1 p.2 (WithTop.coe_le_coe.2 hp1)
            (WithTop.coe_le_coe.2 hp2)
          have hint_rhs := (hdom_int p.1 p.2).const_mul ((m ! : ℝ) * M ^ m * hκ.κ₁ ^ m)
          have hmono := integral_mono hint_lhs hint_rhs fun v ↦ by
            dsimp only
            calc ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖
                ≤ ‖v‖ ^ p.1 * ((m ! : ℝ) * M ^ m * hκ.κ₁ ^ m * (1 + ‖v‖) ^ p.2 * domExp v) :=
                  mul_le_mul_of_nonneg_left (hF_iter_le p.2 hp2 v) (pow_nonneg (norm_nonneg v) _)
              _ = ((m ! : ℝ) * M ^ m * hκ.κ₁ ^ m) *
                    (‖v‖ ^ p.1 * (1 + ‖v‖) ^ p.2 * domExp v) := by ring
          rw [integral_const_mul] at hmono
          exact hmono.trans_eq (by ring)
      _ = S_int * hκ.κ₁ ^ m := by rw [hS_def, ← Finset.sum_mul]
      _ ≤ (S_int + 1) * hκ.κ₁ ^ m :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hκ₁_nn m)
  calc ‖z‖ ^ m * ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) z‖
      ≤ ‖z‖ ^ m * ‖iteratedFDeriv ℝ j (𝓕 F) z‖ :=
        mul_le_mul_of_nonneg_left hsd_iter (pow_nonneg (norm_nonneg z) m)
    _ ≤ (2 * Real.pi) ^ j * ((2 : ℝ) * j + 2) ^ m *
          ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (m + 1),
            ∫ v : PhaseSpace d, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 F v‖ := hfour_le
    _ ≤ (2 * Real.pi) ^ j * ((2 : ℝ) * j + 2) ^ m * ((S_int + 1) * hκ.κ₁ ^ m) :=
        mul_le_mul_of_nonneg_left hsum_le
          (mul_nonneg (pow_nonneg h2pi_pos.le j) (pow_nonneg (by positivity) m))
    _ = C_out * hκ.κ₁ ^ m := by rw [hC_out_def]; ring

/-- **Lemma 2.2**: Under `IsStableLikeKernel κ` with
$1 \le \kappa_0$, for every derivative order $j \in \mathbb{N}$ and every decay exponent
$\beta \ge 0$, there exists $C = C(d, \alpha, j, \beta) > 0$ (independent of $\kappa$ and $z$)
such that $\|\nabla^j q_1(z)\| \le C \, \kappa_1^\beta \, (1 + \|z\|)^{-\beta}$ for all
$z \in \mathbb{R}^{2d}$. -/
theorem norm_iteratedFDeriv_smallJumpDensity_le (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) z‖ ≤
          C * hκ.κ₁ ^ β * (1 + ‖z‖) ^ (-β) := by
  let k : ℕ := ⌊β⌋₊
  let θ : ℝ := β - k
  have hk_le : (k : ℝ) ≤ β := Nat.floor_le hβ
  have hβ_lt : β < (k : ℝ) + 1 := Nat.lt_floor_add_one β
  have hθ0 : 0 ≤ θ := sub_nonneg.2 hk_le
  have hθ1 : 0 ≤ 1 - θ := by dsimp [θ]; linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := pow_mul_norm_iteratedFDeriv_smallJumpDensity_le hd hα0 hα2 j 0
  obtain ⟨Ck, hCk_pos, hCk⟩ := pow_mul_norm_iteratedFDeriv_smallJumpDensity_le hd hα0 hα2 j k
  obtain ⟨Ck1, hCk1_pos, hCk1⟩ :=
    pow_mul_norm_iteratedFDeriv_smallJumpDensity_le hd hα0 hα2 j (k + 1)
  let C : ℝ := max (2 ^ β * C₀) (2 ^ β * Ck ^ (1 - θ) * Ck1 ^ θ)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {κ} hκ hκ₀ z ↦ ?_⟩
  have hκ₁_ge1 : 1 ≤ hκ.κ₁ := hκ₀.trans hκ.κ₀_le_κ₁
  let A : ℝ := ‖iteratedFDeriv ℝ j (smallJumpDensity α κ 1) z‖
  change A ≤ C * hκ.κ₁ ^ β * (1 + ‖z‖) ^ (-β)
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hA0 : A ≤ C₀ := by
      have h := hC₀ hκ hκ₀ z
      simpa [A] using h
    have h1z : (1 + ‖z‖) ^ β ≤ 2 ^ β :=
      Real.rpow_le_rpow (by positivity) (by linarith) hβ
    have hinv : (2 ^ β)⁻¹ ≤ (1 + ‖z‖) ^ (-β) := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) h1z
    have hκ_pow : 1 ≤ hκ.κ₁ ^ β := Real.one_le_rpow hκ₁_ge1 hβ
    calc A ≤ C₀ := hA0
      _ = (2 ^ β * C₀) * 1 * (2 ^ β)⁻¹ := by
          rw [mul_one, mul_comm (2 ^ β), mul_assoc,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two β).ne', mul_one]
      _ ≤ C * hκ.κ₁ ^ β * (1 + ‖z‖) ^ (-β) :=
          mul_le_mul (mul_le_mul (le_max_left _ _) hκ_pow zero_le_one
            (le_trans (by positivity) (le_max_left _ _))) hinv (by positivity) (by positivity)
  · by_cases hA_zero : A = 0
    · rw [hA_zero]; positivity
    · have hA_pos : 0 < A := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA_zero)
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
      have hAk : A ≤ Ck * hκ.κ₁ ^ k / ‖z‖ ^ k := by
        rw [le_div_iff₀ (pow_pos hz_pos k), mul_comm A]
        exact hCk hκ hκ₀ z
      have hAk1 : A ≤ Ck1 * hκ.κ₁ ^ (k + 1) / ‖z‖ ^ (k + 1) := by
        rw [le_div_iff₀ (pow_pos hz_pos (k + 1)), mul_comm A]
        exact hCk1 hκ hκ₀ z
      have hA_split : A = A ^ (1 - θ) * A ^ θ := by
        rw [← Real.rpow_add hA_pos, sub_add_cancel, Real.rpow_one]
      have h1 : A ^ (1 - θ) ≤ (Ck * hκ.κ₁ ^ k / ‖z‖ ^ k) ^ (1 - θ) :=
        Real.rpow_le_rpow hA_pos.le hAk hθ1
      have h2 : A ^ θ ≤ (Ck1 * hκ.κ₁ ^ (k + 1) / ‖z‖ ^ (k + 1)) ^ θ :=
        Real.rpow_le_rpow hA_pos.le hAk1 hθ0
      have hexp_comb : (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ) = β := by
        dsimp [θ]; push_cast; ring
      have hrhs_eq : (Ck * hκ.κ₁ ^ k / ‖z‖ ^ k) ^ (1 - θ) *
          (Ck1 * hκ.κ₁ ^ (k + 1) / ‖z‖ ^ (k + 1)) ^ θ =
          Ck ^ (1 - θ) * Ck1 ^ θ * hκ.κ₁ ^ β * ‖z‖ ^ (-β) := by
        have hκ_pos : 0 < hκ.κ₁ := zero_lt_one.trans_le hκ₁_ge1
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hCk_pos.le (by positivity),
          Real.mul_rpow hCk1_pos.le (by positivity),
          ← Real.rpow_natCast hκ.κ₁ k, ← Real.rpow_natCast hκ.κ₁ (k + 1),
          ← Real.rpow_natCast ‖z‖ k, ← Real.rpow_natCast ‖z‖ (k + 1),
          ← Real.rpow_mul hκ_pos.le, ← Real.rpow_mul hκ_pos.le,
          ← Real.rpow_mul hz_pos.le, ← Real.rpow_mul hz_pos.le,
          div_mul_div_comm,
          show Ck ^ (1 - θ) * hκ.κ₁ ^ ((k : ℝ) * (1 - θ)) *
              (Ck1 ^ θ * hκ.κ₁ ^ (((k + 1 : ℕ) : ℝ) * θ)) =
            Ck ^ (1 - θ) * Ck1 ^ θ *
              (hκ.κ₁ ^ ((1 - θ) * (k : ℝ)) * hκ.κ₁ ^ (θ * ((k + 1 : ℕ) : ℝ))) by
            rw [mul_comm (k : ℝ) (1 - θ), mul_comm ((k + 1 : ℕ) : ℝ) θ]; ring,
          ← Real.rpow_add hκ_pos, ← Real.rpow_add hz_pos,
          show (k : ℝ) * (1 - θ) + ((k + 1 : ℕ) : ℝ) * θ =
            (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ) by ring,
          hexp_comb, Real.rpow_neg hz_pos.le, div_eq_mul_inv]
      have hz_dom : ‖z‖ ^ (-β) ≤ 2 ^ β * (1 + ‖z‖) ^ (-β) := by
        rw [Real.rpow_neg hz_pos.le, Real.rpow_neg (by positivity),
          inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (Real.rpow_pos_of_pos hz_pos β)
            (Real.rpow_pos_of_pos (by positivity) β),
          one_mul, ← Real.mul_rpow zero_le_two hz_pos.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hβ
      calc A = A ^ (1 - θ) * A ^ θ := hA_split
        _ ≤ (Ck * hκ.κ₁ ^ k / ‖z‖ ^ k) ^ (1 - θ) *
              (Ck1 * hκ.κ₁ ^ (k + 1) / ‖z‖ ^ (k + 1)) ^ θ :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Ck ^ (1 - θ) * Ck1 ^ θ * hκ.κ₁ ^ β * ‖z‖ ^ (-β) := hrhs_eq
        _ ≤ Ck ^ (1 - θ) * Ck1 ^ θ * hκ.κ₁ ^ β * (2 ^ β * (1 + ‖z‖) ^ (-β)) :=
            mul_le_mul_of_nonneg_left hz_dom (by positivity)
        _ = (2 ^ β * Ck ^ (1 - θ) * Ck1 ^ θ) * hκ.κ₁ ^ β * (1 + ‖z‖) ^ (-β) := by ring
        _ ≤ C * hκ.κ₁ ^ β * (1 + ‖z‖) ^ (-β) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

/-- Mixed space-velocity derivative corollary of **Lemma 2.2**:
$\|\nabla_x^{j_x} \nabla_v^{j_v} q_1(z)\| \le C \, \kappa_1^\beta \, (1 + \|z\|)^{-\beta}$. -/
theorem norm_mixedSpaceVelFDeriv_smallJumpDensity_le (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (jx jv : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        ‖mixedSpaceVelFDeriv jx jv (smallJumpDensity α κ 1) z‖ ≤
          C * hκ.κ₁ ^ β * (1 + ‖z‖) ^ (-β) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    norm_iteratedFDeriv_smallJumpDensity_le hd hα0 hα2 (jx + jv) hβ
  refine ⟨C, hC_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩
  exact (norm_mixedSpaceVelFDeriv_le_iteratedFDeriv_of_contDiff jx jv
    (contDiff_smallJumpDensity hd hα0 hα2 hκ zero_lt_one) z).trans (hC hκ hκ₀ z)

private lemma pow_le_mul_self_add (m : ℕ) (hm : 1 ≤ m) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    (m : ℝ) * a ^ (m - 1) * u ≤ ((m : ℝ) - 1) * a ^ m + u ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk1 : 1 ≤ k := hk
        have hstep := ih hk1
        have hdiff : 0 ≤ (u - a) * (u ^ k - a ^ k) := by
          rcases le_or_gt a u with h | h
          · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (pow_le_pow_left₀ ha h k))
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h.le)
              (sub_nonpos.2 (pow_le_pow_left₀ hu h.le k))
        have hpow_a : a * a ^ k = a ^ (k + 1) := by rw [pow_succ']
        have hpow_u : u * u ^ k = u ^ (k + 1) := by rw [pow_succ']
        have hpow_ak : a * a ^ (k - 1) = a ^ k := by
          rcases k with _ | k'
          · omega
          · simp [pow_succ']
        simp only [Nat.add_sub_cancel]
        calc ((k + 1 : ℕ) : ℝ) * a ^ k * u
            = (k : ℝ) * (a * a ^ (k - 1)) * u + a ^ k * u := by rw [hpow_ak]; push_cast; ring
          _ = a * ((k : ℝ) * a ^ (k - 1) * u) + a ^ k * u := by ring
          _ ≤ a * (((k : ℝ) - 1) * a ^ k + u ^ k) + a ^ k * u :=
              add_le_add_left (mul_le_mul_of_nonneg_left hstep ha) _
          _ = (k : ℝ) * (a * a ^ k) + (u * u ^ k) - (u - a) * (u ^ k - a ^ k) := by ring
          _ ≤ (k : ℝ) * a ^ (k + 1) + u ^ (k + 1) := by rw [hpow_a, hpow_u]; linarith
          _ = (((k + 1 : ℕ) : ℝ) - 1) * a ^ (k + 1) + u ^ (k + 1) := by push_cast; ring

private lemma pow_setIntegral_Ioc_zero_one_le {g : ℝ → ℝ} (m : ℕ) (hm : 1 ≤ m)
    (hg_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ g s)
    (hg_int : IntegrableOn g (Ioc (0 : ℝ) 1) volume)
    (hgm_int : IntegrableOn (fun s ↦ (g s) ^ m) (Ioc (0 : ℝ) 1) volume) :
    (∫ s in Ioc (0 : ℝ) 1, g s) ^ m ≤ ∫ s in Ioc (0 : ℝ) 1, (g s) ^ m := by
  let a : ℝ := ∫ s in Ioc (0 : ℝ) 1, g s
  have ha_nn : 0 ≤ a := setIntegral_nonneg measurableSet_Ioc hg_nn
  have h1_int : IntegrableOn (fun _ : ℝ ↦ ((m : ℝ) - 1) * a ^ m) (Ioc (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hmono : ∫ s in Ioc (0 : ℝ) 1, ((m : ℝ) * a ^ (m - 1) * g s) ≤
      ∫ s in Ioc (0 : ℝ) 1, (((m : ℝ) - 1) * a ^ m + (g s) ^ m) :=
    setIntegral_mono_on (hg_int.const_mul _) (h1_int.add hgm_int) measurableSet_Ioc
      fun s hs ↦ pow_le_mul_self_add m hm ha_nn (hg_nn s hs)
  rw [integral_const_mul, integral_add h1_int hgm_int, setIntegral_const, smul_eq_mul] at hmono
  have hvol : volume.real (Ioc (0 : ℝ) 1) = 1 := by
    simp [measureReal_def, Real.volume_Ioc]
  rw [hvol, one_mul] at hmono
  change a ^ m ≤ _
  have ham : (m : ℝ) * a ^ (m - 1) * a = (m : ℝ) * a ^ m := by
    rcases m with _ | m'
    · omega
    · simp [pow_succ]; ring
  linarith

/-- **$2d$-th moment bound for $Z_1^{(0,1)}$ (`L1253` in proof of Theorem 1.1(ii))**:
when $1 \le \kappa_0$, the kernel-split small-jump trajectory $Z_1^{(0,1)}$ associated with
$\nu_{0,1} = \mathrm{smallJumpMeasure0}\,\alpha\,(\kappa - 1)$ satisfies
$\mathbb{E}[\|Z_1^{(0,1)}\|^{2d}] \le C \, \kappa_1^d$ with $C = C(d, \alpha) > 0$. -/
theorem integral_norm_pow_smallJump_kernelSplit_le (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀),
      let ν₀₁ := smallJumpMeasure0 α (fun x : Ed ↦ κ x - 1)
      let hsh01 := isLevyMeasure_and_shell_bound_smallJumpMeasure0 hd hα0 hα2
        (show Measurable fun x : Ed ↦ κ x - 1 from hκ.measurable_κ.sub measurable_const)
        (by linarith [hκ.κ₀_le_κ₁] : 0 ≤ hκ.κ₁)
        (fun x ↦ by linarith [hκ.upper x])
      let P := @smallJumpPrmLaw d ν₀₁ (sigmaFinite_of_isLevyMeasure hsh01.1)
      Integrable (fun ω ↦
        ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d)) P ∧
      ∫ ω, ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d) ∂P ≤
        C * hκ.κ₁ ^ d := by
  have : NeZero d := ⟨by omega⟩
  let J₂ : ℝ := ∫ x in closedBall (0 : Ed) 1, ‖x‖ ^ (2 - (d + α : ℝ))
  have hJ₂_nn : 0 ≤ J₂ := setIntegral_nonneg measurableSet_closedBall fun x _ ↦
    Real.rpow_nonneg (norm_nonneg x) _
  have hJ₂_int : IntegrableOn (fun x : Ed ↦ ‖x‖ ^ (2 - (d + α : ℝ)))
      (closedBall (0 : Ed) 1) volume := by
    let g : ℝ → ℝ := fun r ↦ if r ≤ 1 then r ^ (2 - (d + α : ℝ)) else 0
    have heq : (closedBall (0 : Ed) 1).indicator
        (fun x : Ed ↦ ‖x‖ ^ (2 - (d + α : ℝ))) = fun x ↦ g ‖x‖ := by
      ext x; simp [Set.indicator, Metric.mem_closedBall, g]
    rw [← integrable_indicator_iff measurableSet_closedBall, heq,
      integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi 1 := by
      ext r; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
      · intro hr; rcases le_or_gt r 1 with h | h <;> [exact Or.inl ⟨hr, h⟩; exact Or.inr h]
      · rintro (⟨hr, _⟩ | hr)
        · exact hr
        · exact lt_trans zero_lt_one hr
    rw [hunion, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hint1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Ioo (0 : ℝ) 1) := by
        rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]; linarith
      refine (hint1.congr_set_ae Ioo_ae_eq_Ioc.symm).congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
      have hr0 : 0 < r := hr.1
      dsimp only [g]
      rw [smul_eq_mul, ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h,
        ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr0, Nat.cast_sub hd, Nat.cast_one,
        show ((d : ℝ) - 1) + (2 - ((d : ℝ) + α)) = 1 - α by ring]
    · refine (integrableOn_zero (μ := volume) (s := Ioi 1)).congr_fun (fun r hr ↦ ?_)
        measurableSet_Ioi
      simp [g, not_le.2 hr]
  let C₁ : ℝ := 2 * (d : ℝ) ^ (d + 1) * ((2 * d)! : ℝ) * Real.exp (Real.exp 1 * J₂)
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg d) _)) (Nat.cast_nonneg _))
      (Real.exp_pos _).le
  let C_out : ℝ := 2 ^ (2 * d + 1) * (C₁ + 1)
  have hC_out_pos : 0 < C_out := mul_pos (pow_pos zero_lt_two _) (by linarith [hC₁_nn])
  refine ⟨C_out, hC_out_pos, fun {κ} hκ hκ₀ ↦ ?_⟩
  intro ν₀₁ hsh01
  have hκ₁_ge1 : 1 ≤ hκ.κ₁ := hκ₀.trans hκ.κ₀_le_κ₁
  have hκ₁_pos : 0 < hκ.κ₁ := zero_lt_one.trans_le hκ₁_ge1
  have hm_sub : Measurable (fun x : Ed ↦ κ x - 1) := hκ.measurable_κ.sub measurable_const
  obtain ⟨C₀₁, hC₀₁, hs01⟩ := hsh01.2.2
  have := sigmaFinite_of_isLevyMeasure hsh01.1
  let P := smallJumpPrmLaw ν₀₁
  -- Bound ∫ ‖x‖^2 ∂ν₀₁ ≤ hκ.κ₁ * J₂
  have hI₂_le : ∫ x : Ed, ‖x‖ ^ 2 ∂ν₀₁ ≤ hκ.κ₁ * J₂ := by
    have hsq := integrable_norm_sq_of_isLevyMeasure_closedBall hsh01.1 hsh01.2.1
    have hdk : Measurable fun x : Ed ↦
        ENNReal.ofReal (if x = 0 then 0 else (κ x - 1) * ‖x‖ ^ (-(d + α : ℝ))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (hm_sub.mul (continuous_norm.measurable.pow_const _)))
    have hsq' : Integrable (fun x : Ed ↦ ‖x‖ ^ 2) ν₀₁ := hsq
    rw [show ν₀₁ = smallJumpMeasure0 α (fun x ↦ κ x - 1) from rfl, smallJumpMeasure0_def,
      stableLikeLevyMeasure_def, restrict_withDensity measurableSet_closedBall,
      integrable_withDensity_iff hdk (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq'
    dsimp [ν₀₁, J₂]
    rw [smallJumpMeasure0_def, stableLikeLevyMeasure_def,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hdk
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall,
      ← integral_const_mul]
    refine setIntegral_mono_on (hsq'.congr (ae_of_all _ fun x ↦ mul_comm _ _))
      (hJ₂_int.const_mul hκ.κ₁) measurableSet_closedBall fun x _ ↦ ?_
    by_cases hx0 : x = 0
    · simp only [hx0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        smul_zero]
      exact mul_nonneg hκ₁_pos.le (Real.rpow_nonneg le_rfl _)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [ite_eq_right hx0, ENNReal.toReal_ofReal (mul_nonneg
        (sub_nonneg.2 (hκ₀.trans (hκ.lower x))) (Real.rpow_nonneg hx_pos.le _)), smul_eq_mul]
      calc ((κ x - 1) * ‖x‖ ^ (-(d + α : ℝ))) * ‖x‖ ^ 2
          = (κ x - 1) * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-(d + α : ℝ))) := by rw [Real.rpow_two]; ring
        _ = (κ x - 1) * ‖x‖ ^ (2 - (d + α : ℝ)) := by rw [← Real.rpow_add hx_pos]; ring_nf
        _ ≤ hκ.κ₁ * ‖x‖ ^ (2 - (d + α : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith [hκ.upper x]) (Real.rpow_nonneg hx_pos.le _)
  -- Exponential moment scaling at σ = hκ.κ₁ ^ (-1/2)
  let σ : ℝ := hκ.κ₁ ^ (-(1 / 2 : ℝ))
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hκ₁_pos _
  have hσ_le1 : σ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hκ₁_ge1 (by norm_num)
  have hσ_sq : σ ^ 2 = hκ.κ₁⁻¹ := by
    dsimp [σ]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hκ₁_pos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hσ_2d : σ ^ (2 * d) = (hκ.κ₁ ^ d)⁻¹ := by
    rw [pow_mul, hσ_sq, inv_pow]
  -- Pointwise time bound for E[‖L_s‖^(2d)] on s ∈ [0, 1]
  have hmom_s : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      Integrable (fun ω ↦ ‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) P ∧
      ∫ ω, ‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d) ∂P ≤ C₁ * hκ.κ₁ ^ d := by
    intro s hs0 hs1
    have hcoord : ∀ i : Fin d,
        Integrable (fun ω ↦ |smallJumpLevyPath ν₀₁ s ω i| ^ (2 * d)) P ∧
        ∫ ω, |smallJumpLevyPath ν₀₁ s ω i| ^ (2 * d) ∂P ≤
          2 * ((2 * d)! : ℝ) * Real.exp (Real.exp 1 * J₂) * hκ.κ₁ ^ d := by
      intro i
      let ei : Ed := EuclideanSpace.single i 1
      have hei_norm : ‖ei‖ = 1 := by simp [ei]
      let wp : Ed := σ • ei
      let wm : Ed := -(σ • ei)
      have hwp_norm : ‖wp‖ = σ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos, hei_norm, mul_one]
      have hwm_norm : ‖wm‖ = σ := by rw [norm_neg, hwp_norm]
      obtain ⟨hint_p, hle_p⟩ := integral_exp_inner_smallJumpLevyPath_le hsh01.1 hsh01.2.1
        (mul_nonneg hκ₁_pos.le hC₀₁) (sub_pos.2 hα2) hs01 hs0 wp
      obtain ⟨hint_m, hle_m⟩ := integral_exp_inner_smallJumpLevyPath_le hsh01.1 hsh01.2.1
        (mul_nonneg hκ₁_pos.le hC₀₁) (sub_pos.2 hα2) hs01 hs0 wm
      have hexp_arg_le : ∀ w : Ed, ‖w‖ = σ →
          s * ‖w‖ ^ 2 * Real.exp ‖w‖ * ∫ x : Ed, ‖x‖ ^ 2 ∂ν₀₁ ≤ Real.exp 1 * J₂ := by
        intro w hw
        have hI_nn : 0 ≤ ∫ x : Ed, ‖x‖ ^ 2 ∂ν₀₁ := integral_nonneg fun _ ↦ sq_nonneg _
        rw [hw, hσ_sq]
        calc s * hκ.κ₁⁻¹ * Real.exp σ * ∫ x : Ed, ‖x‖ ^ 2 ∂ν₀₁
            ≤ 1 * hκ.κ₁⁻¹ * Real.exp 1 * (hκ.κ₁ * J₂) := by
              refine mul_le_mul
                (mul_le_mul (mul_le_mul hs1 le_rfl (by positivity) zero_le_one)
                  (Real.exp_le_exp.2 hσ_le1) (Real.exp_pos _).le (by positivity))
                hI₂_le hI_nn (by positivity)
          _ = Real.exp 1 * J₂ := by
              rw [one_mul, mul_comm _ (Real.exp 1), mul_assoc, ← mul_assoc hκ.κ₁⁻¹,
                inv_mul_cancel₀ hκ₁_pos.ne', one_mul]
      have hp_bound : ∫ ω, Real.exp ⟪wp, smallJumpLevyPath ν₀₁ s ω⟫ ∂P ≤
          Real.exp (Real.exp 1 * J₂) :=
        hle_p.trans (Real.exp_le_exp.2 (hexp_arg_le wp hwp_norm))
      have hm_bound : ∫ ω, Real.exp ⟪wm, smallJumpLevyPath ν₀₁ s ω⟫ ∂P ≤
          Real.exp (Real.exp 1 * J₂) :=
        hle_m.trans (Real.exp_le_exp.2 (hexp_arg_le wm hwm_norm))
      have hpt : ∀ ω, |smallJumpLevyPath ν₀₁ s ω i| ^ (2 * d) ≤
          ((2 * d)! : ℝ) * hκ.κ₁ ^ d *
            (Real.exp ⟪wp, smallJumpLevyPath ν₀₁ s ω⟫ +
              Real.exp ⟪wm, smallJumpLevyPath ν₀₁ s ω⟫) := fun ω ↦ by
        let u := smallJumpLevyPath ν₀₁ s ω i
        have hin_p : ⟪wp, smallJumpLevyPath ν₀₁ s ω⟫ = σ * u := by
          simp [wp, ei, real_inner_smul_left, EuclideanSpace.inner_single_left, u]
        have hin_m : ⟪wm, smallJumpLevyPath ν₀₁ s ω⟫ = -(σ * u) := by
          simp [wm, wp, hin_p]
        have hfac := Real.pow_div_factorial_le_exp (σ * |u|) (by positivity) (2 * d)
        have hexp_abs : Real.exp (σ * |u|) ≤
            Real.exp (σ * u) + Real.exp (-(σ * u)) := by
          rcases le_or_gt 0 u with hu | hu
          · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-(σ * u))]
          · rw [abs_of_neg hu, mul_neg]; linarith [Real.exp_pos (σ * u)]
        have h1 : (σ * |u|) ^ (2 * d) ≤
            ((2 * d)! : ℝ) * (Real.exp (σ * u) + Real.exp (-(σ * u))) := by
          have := (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos (2 * d)))).1 hfac
          nlinarith [hexp_abs]
        rw [mul_pow, hσ_2d] at h1
        rw [hin_p, hin_m]
        have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hκ₁_pos.le d)
        rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hκ₁_pos.ne'), one_mul,
          show hκ.κ₁ ^ d * (((2 * d)! : ℝ) * (Real.exp (σ * u) + Real.exp (-(σ * u)))) =
            ((2 * d)! : ℝ) * hκ.κ₁ ^ d * (Real.exp (σ * u) + Real.exp (-(σ * u))) by ring]
          at this
      have hint_dom := (hint_p.add hint_m).const_mul (((2 * d)! : ℝ) * hκ.κ₁ ^ d)
      have hint_ci : Integrable (fun ω ↦ |smallJumpLevyPath ν₀₁ s ω i| ^ (2 * d)) P := by
        refine hint_dom.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
        · exact (continuous_abs.pow (2 * d)).measurable.comp
            ((EuclideanSpace.proj i).continuous.measurable.comp
              (measurable_smallJumpLevyPath ν₀₁ s)) |>.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact hpt ω
      refine ⟨hint_ci, ?_⟩
      calc ∫ ω, |smallJumpLevyPath ν₀₁ s ω i| ^ (2 * d) ∂P
          ≤ ∫ ω, ((2 * d)! : ℝ) * hκ.κ₁ ^ d *
              (Real.exp ⟪wp, smallJumpLevyPath ν₀₁ s ω⟫ +
                Real.exp ⟪wm, smallJumpLevyPath ν₀₁ s ω⟫) ∂P :=
            integral_mono hint_ci hint_dom hpt
        _ = ((2 * d)! : ℝ) * hκ.κ₁ ^ d *
              ((∫ ω, Real.exp ⟪wp, smallJumpLevyPath ν₀₁ s ω⟫ ∂P) +
                ∫ ω, Real.exp ⟪wm, smallJumpLevyPath ν₀₁ s ω⟫ ∂P) := by
            rw [integral_const_mul, integral_add hint_p hint_m]
        _ ≤ ((2 * d)! : ℝ) * hκ.κ₁ ^ d *
              (Real.exp (Real.exp 1 * J₂) + Real.exp (Real.exp 1 * J₂)) :=
            mul_le_mul_of_nonneg_left (add_le_add hp_bound hm_bound) (by positivity)
        _ = 2 * ((2 * d)! : ℝ) * Real.exp (Real.exp 1 * J₂) * hκ.κ₁ ^ d := by ring
    -- Bound ‖v‖^(2d) ≤ d^d * ∑ i, |v i|^(2d)
    have hnorm_2d : ∀ v : Ed,
        ‖v‖ ^ (2 * d) ≤ (d : ℝ) ^ d * ∑ i : Fin d, |v i| ^ (2 * d) := fun v ↦ by
      let Mv : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦ |v i| ^ 2
      have hMv_nn : 0 ≤ Mv :=
        le_trans (sq_nonneg _) (Finset.le_sup' (fun i : Fin d ↦ |v i| ^ 2) (Finset.mem_univ 0))
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : Fin d ↦ |v i| ^ 2)
      have hsq_sum : ‖v‖ ^ 2 ≤ (d : ℝ) * Mv := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖v i‖ ^ 2
            = ∑ i : Fin d, |v i| ^ 2 := by simp [Real.norm_eq_abs]
          _ ≤ ∑ _i : Fin d, Mv := Finset.sum_le_sum fun i _ ↦
              Finset.le_sup' (f := fun j : Fin d ↦ |v j| ^ 2) (Finset.mem_univ i)
          _ = (d : ℝ) * Mv := by simp
      calc ‖v‖ ^ (2 * d)
          = (‖v‖ ^ 2) ^ d := by rw [pow_mul]
        _ ≤ ((d : ℝ) * Mv) ^ d := pow_le_pow_left₀ (sq_nonneg _) hsq_sum d
        _ = (d : ℝ) ^ d * (|v i₀| ^ 2) ^ d := by rw [mul_pow, ← hi₀]
        _ = (d : ℝ) ^ d * |v i₀| ^ (2 * d) := by rw [← pow_mul]
        _ ≤ (d : ℝ) ^ d * ∑ i : Fin d, |v i| ^ (2 * d) :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j : Fin d ↦ |v j| ^ (2 * d))
                (fun j _ ↦ pow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀))
              (by positivity)
    have hint_sum : Integrable
        (fun ω ↦ (d : ℝ) ^ d * ∑ i : Fin d, |smallJumpLevyPath ν₀₁ s ω i| ^ (2 * d)) P :=
      (integrable_finsetSum _ fun i _ ↦ (hcoord i).1).const_mul _
    have hint_norm : Integrable (fun ω ↦ ‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) P :=
      hint_sum.mono'
        (((continuous_norm.pow (2 * d)).measurable.comp
          (measurable_smallJumpLevyPath ν₀₁ s)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact hnorm_2d _)
    refine ⟨hint_norm, ?_⟩
    calc ∫ ω, ‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d) ∂P
        ≤ ∫ ω, (d : ℝ) ^ d * ∑ i : Fin d, |smallJumpLevyPath ν₀₁ s ω i| ^ (2 * d) ∂P :=
          integral_mono hint_norm hint_sum fun ω ↦ hnorm_2d _
      _ = (d : ℝ) ^ d * ∑ i : Fin d, ∫ ω, |smallJumpLevyPath ν₀₁ s ω i| ^ (2 * d) ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hcoord i).1]
      _ ≤ (d : ℝ) ^ d * ∑ _i : Fin d,
            (2 * ((2 * d)! : ℝ) * Real.exp (Real.exp 1 * J₂) * hκ.κ₁ ^ d) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hcoord i).2) (by positivity)
      _ = C₁ * hκ.κ₁ ^ d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C₁,
            pow_succ]
          ring
  -- Combine time integral on (0, 1] and terminal value at s = 1 via Tonelli
  let μ_I : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hm_real : Measurable fun p : ℝ × Measure (ℝ × Ed) ↦ smallJumpLevyPath ν₀₁ p.1 p.2 := by
    have heq : (fun p : ℝ × Measure (ℝ × Ed) ↦ smallJumpLevyPath ν₀₁ p.1 p.2) =
        fun p ↦ if 0 ≤ p.1 then
          (fun q : ℝ≥0 × Measure (ℝ × Ed) ↦ smallJumpLevyPath ν₀₁ (q.1 : ℝ) q.2)
            (Real.toNNReal p.1, p.2)
        else 0 := by
      ext ⟨s, ω⟩
      by_cases hs : 0 ≤ s
      · simp [hs, Real.coe_toNNReal s hs]
      · simp [hs, smallJumpLevyPath_of_neg ν₀₁ (not_le.1 hs) ω]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      ((measurable_uncurry_smallJumpLevyPath ν₀₁).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
      measurable_const
  have hprod_meas : Measurable (Function.uncurry fun (s : ℝ) ω ↦
      ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d))) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.pow (2 * d)).measurable.comp hm_real)
  have htonelli : ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) ∂μ_I ∂P ≤
      ENNReal.ofReal (C₁ * hκ.κ₁ ^ d) := by
    rw [← lintegral_lintegral_swap hprod_meas.aemeasurable]
    have hslice : ∀ᵐ s ∂μ_I,
        ∫⁻ ω, ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) ∂P ≤
          ENNReal.ofReal (C₁ * hκ.κ₁ ^ d) := by
      dsimp [μ_I]
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs ↦ ?_
      obtain ⟨hint_s, hle_s⟩ := hmom_s hs.1.le hs.2
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal hle_s
    calc ∫⁻ s, ∫⁻ ω, ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) ∂P ∂μ_I
        ≤ ∫⁻ _s, ENNReal.ofReal (C₁ * hκ.κ₁ ^ d) ∂μ_I := lintegral_mono_ae hslice
      _ = ENNReal.ofReal (C₁ * hκ.κ₁ ^ d) := by
          simp [μ_I, Real.volume_Ioc]
  -- Pointwise bound ‖kineticPath ... 1‖^(2d) ≤ 2^(2d) * (∫_{Ioc 0 1} ‖L_s‖^(2d) ds + ‖L_1‖^(2d))
  have hkin_pt : ∀ ω,
      ENNReal.ofReal (‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
          ((∫⁻ s, ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) ∂μ_I) +
            ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ 1 ω‖ ^ (2 * d))) := fun ω ↦ by
    have hcad := isCadlag_smallJumpLevyPath ν₀₁ ω
    have hint_L : IntervalIntegrable (fun s ↦ smallJumpLevyPath ν₀₁ s ω) volume 0 1 := by
      refine (intervalIntegrable_of_isCadlag hcad zero_le_one).congr ?_
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      simp [Real.coe_toNNReal s hs.1.le]
    have hint_nL : IntegrableOn (fun s ↦ ‖smallJumpLevyPath ν₀₁ s ω‖) (Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint_L.norm
    have hgm_int : IntegrableOn (fun s ↦ ‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d))
        (Ioc (0 : ℝ) 1) volume := by
      let e0 : Ed := EuclideanSpace.single (0 : Fin d) 1
      have hφ : Continuous (fun v : Ed ↦ (‖v‖ ^ (2 * d)) • e0) :=
        (continuous_norm.pow (2 * d)).smul continuous_const
      have hy_cad : IsCadlag (fun t : ℝ≥0 ↦ (‖smallJumpLevyPath ν₀₁ (t : ℝ) ω‖ ^ (2 * d)) • e0) :=
        ⟨fun t ↦ (hφ.continuousAt.tendsto).comp (hcad.1 t),
         fun t ↦ let ⟨l, hl⟩ := hcad.2 t; ⟨_, (hφ.continuousAt.tendsto).comp hl⟩⟩
      have hy_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegrable_of_isCadlag hy_cad zero_le_one)
      let L0 : Ed →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin d)
      have hy_proj : IntegrableOn (fun s ↦ L0 ((‖smallJumpLevyPath ν₀₁ (Real.toNNReal s : ℝ) ω‖ ^
          (2 * d)) • e0)) (Ioc (0 : ℝ) 1) volume := L0.integrable_comp hy_int
      refine hy_proj.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
      simp [L0, e0, Real.coe_toNNReal s hs.1.le]
    have hpos_le : ‖phasePos (kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)‖ ^ (2 * d) ≤
        ∫ s in Ioc (0 : ℝ) 1, ‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d) := by
      have h1 : ‖∫ s in (0 : ℝ)..1, smallJumpLevyPath ν₀₁ s ω‖ ≤
          ∫ s in Ioc (0 : ℝ) 1, ‖smallJumpLevyPath ν₀₁ s ω‖ := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 (2 * d)).trans
        (pow_setIntegral_Ioc_zero_one_le (2 * d) (by omega) (fun _ _ ↦ norm_nonneg _)
          hint_nL hgm_int)
    have hZ_le : ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d) ≤
        (2 : ℝ) ^ (2 * d) *
          ((∫ s in Ioc (0 : ℝ) 1, ‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) +
            ‖smallJumpLevyPath ν₀₁ 1 ω‖ ^ (2 * d)) := by
      let px := ‖phasePos (kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)‖
      let pv := ‖phaseVel (kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1)‖
      have hsum_n : ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ≤ px + pv :=
        norm_le_norm_phasePos_add_norm_phaseVel _
      have hbin : (px + pv) ^ (2 * d) ≤ (2 : ℝ) ^ (2 * d) * (px ^ (2 * d) + pv ^ (2 * d)) := by
        calc (px + pv) ^ (2 * d)
            ≤ (2 * max px pv) ^ (2 * d) :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [le_max_left px pv, le_max_right px pv]) (2 * d)
          _ = (2 : ℝ) ^ (2 * d) * (max px pv) ^ (2 * d) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ (2 * d) * (px ^ (2 * d) + pv ^ (2 * d)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases max_cases px pv with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
              · linarith [pow_nonneg (norm_nonneg (phaseVel
                  (kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1))) (2 * d)]
              · linarith [pow_nonneg (norm_nonneg (phasePos
                  (kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1))) (2 * d)]
      calc ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d)
          ≤ (px + pv) ^ (2 * d) := pow_le_pow_left₀ (norm_nonneg _) hsum_n (2 * d)
        _ ≤ (2 : ℝ) ^ (2 * d) * (px ^ (2 * d) + pv ^ (2 * d)) := hbin
        _ ≤ (2 : ℝ) ^ (2 * d) *
              ((∫ s in Ioc (0 : ℝ) 1, ‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) +
                ‖smallJumpLevyPath ν₀₁ 1 ω‖ ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left (add_le_add hpos_le le_rfl) (by positivity)
    calc ENNReal.ofReal (‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d) *
            ((∫ s in Ioc (0 : ℝ) 1, ‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) +
              ‖smallJumpLevyPath ν₀₁ 1 ω‖ ^ (2 * d))) :=
          ENNReal.ofReal_le_ofReal hZ_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
            (ENNReal.ofReal (∫ s in Ioc (0 : ℝ) 1, ‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) +
              ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ 1 ω‖ ^ (2 * d))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity) (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
            ((∫⁻ s, ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) ∂μ_I) +
              ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ 1 ω‖ ^ (2 * d))) := by
          rw [ofReal_integral_eq_lintegral_ofReal hgm_int (ae_of_all _ fun _ ↦ by positivity)]
  obtain ⟨hint_1, hle_1⟩ := hmom_s zero_le_one le_rfl
  have hlint_Z : ∫⁻ ω,
      ENNReal.ofReal (‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d)) ∂P ≤
        ENNReal.ofReal (C_out * hκ.κ₁ ^ d) := by
    have hm_int : Measurable fun ω ↦
        ∫⁻ s, ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) ∂μ_I :=
      hprod_meas.lintegral_prod_left'
    have hm_1 : Measurable fun ω ↦
        ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ 1 ω‖ ^ (2 * d)) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_norm.pow (2 * d)).measurable.comp (measurable_smallJumpLevyPath ν₀₁ 1))
    calc ∫⁻ ω, ENNReal.ofReal (‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
            ((∫⁻ s, ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) ∂μ_I) +
              ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ 1 ω‖ ^ (2 * d))) ∂P :=
          lintegral_mono hkin_pt
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
            ((∫⁻ ω, ∫⁻ s, ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) ∂μ_I ∂P) +
              ∫⁻ ω, ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ 1 ω‖ ^ (2 * d)) ∂P) := by
          rw [lintegral_const_mul _ (show Measurable fun ω ↦
            (∫⁻ s, ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ s ω‖ ^ (2 * d)) ∂μ_I) +
              ENNReal.ofReal (‖smallJumpLevyPath ν₀₁ 1 ω‖ ^ (2 * d)) from hm_int.add hm_1),
            lintegral_add_left hm_int]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) *
            (ENNReal.ofReal (C₁ * hκ.κ₁ ^ d) + ENNReal.ofReal (C₁ * hκ.κ₁ ^ d)) := by
          gcongr
          rw [← ofReal_integral_eq_lintegral_ofReal hint_1 (ae_of_all _ fun _ ↦ by positivity)]
          exact ENNReal.ofReal_le_ofReal hle_1
      _ ≤ ENNReal.ofReal (C_out * hκ.κ₁ ^ d) := by
          have hC₁κ_nn : 0 ≤ C₁ * hκ.κ₁ ^ d := mul_nonneg hC₁_nn (pow_nonneg hκ₁_pos.le d)
          rw [← ENNReal.ofReal_add hC₁κ_nn hC₁κ_nn,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [C_out]
          rw [pow_succ, show (2 : ℝ) ^ (2 * d) * 2 * (C₁ + 1) * hκ.κ₁ ^ d =
            (2 : ℝ) ^ (2 * d) * (2 * (C₁ + 1) * hκ.κ₁ ^ d) by ring]
          exact mul_le_mul_of_nonneg_left (by linarith [pow_pos hκ₁_pos d]) (by positivity)
  have hm_Z : Measurable fun ω ↦
      ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d) :=
    (continuous_norm.pow (2 * d)).measurable.comp
      (measurable_kineticPath_smallJumpLevyPath ν₀₁ zero_le_one)
  have hint_Z : Integrable
      (fun ω ↦ ‖kineticPath (fun s ↦ smallJumpLevyPath ν₀₁ s ω) 1‖ ^ (2 * d)) P := by
    refine ⟨hm_Z.aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, ← ofReal_norm,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
      hlint_Z.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_Z, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
    hint_Z.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_Z).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC_out_pos.le (pow_nonneg hκ₁_pos.le d)))

end SmallJumpRapidDecay

end Papers.arxiv_2410_18614
