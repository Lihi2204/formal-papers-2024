module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, José M. Ramón, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Weighted Essentially Non-Oscillatory Shepard method",
   arXiv:2412.02286, https://arxiv.org/abs/2412.02286v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PMatrixScaling
public import Papers.arxiv_2412_02286.DiscontinuityCapture
public import Papers.arxiv_2412_02286.DiscontinuityCaptureC1
public import Papers.arxiv_2412_02286.NumericalExperiments

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Intended-Domain 2D Joint Witnesses for WENO-Shepard Discontinuity Capture

Non-degenerate 2D intended-domain joint witnesses under standard Lean axioms verifying every
hypothesis of the discontinuity-capture theorems simultaneously on `[0, 1]^2` with
`regularGrid2D 5`, `wendlandW2 (1 / 4)`, and `diagCurve`, strictly inside the diffusion zone
`(2 + 2 * eps₀) * h ≤ dist(x₀, Γ) < 4 * h` (`eps₀ = 1 / 4`, `dist(x₀, Γ) = (5 / 2) * h`) where
active opposite-side nodes enter the kernel sum with strictly positive weight and inhabit the
smoothness-indicator lower bound non-vacuously:

1. `intendedDomainWitness2D`: positive-side (`0 < diagCurve x₀`) diffusion-zone witness with
   nontrivial quadratic curvature (`M₂ = 2`) and active negative-side nodes inside
   `ball x₀ (4 * h)` instantiating `wenoShepardInterp_piecewise_error_of_dist_gt_two_h`.
2. `intendedDomainWitness2D_neg`: symmetric negative-side (`diagCurve x₀ < 0`) diffusion-zone
   witness instantiating `wenoShepardInterp_piecewise_error_neg_of_dist_gt_two_h`.
3. `intendedDomainWitness2D_unisolvent`: unisolvent jump-stencil witness instantiating
   `wenoShepardInterp_piecewise_error_of_unisolvent_jump` on `RadialBasis.euclideanPolyBasis 2 1`
   with an explicit $\Pi_1(\mathbb{R}^2)$-unisolvent smooth triangle $\tau$ and singular-value
   coercivity lower bound via `Matrix.le_singularValues_of_mul_norm_le`.
4. `intendedDomainWitness2D_c1`: genuinely $C^1 \setminus C^2$ diffusion-zone witness
   (`f₁(x, y) = 1 + (x - 7/16)|x - 7/16|`, `f₂(x, y) = (x - 7/16)|x - 7/16|`) proving
   `ContDiff ℝ 1 f₁`, `¬ ContDiffOn ℝ 2 f₁ {z ∈ unitSquare2D | 0 ≤ diagCurve z}`, and
   `wenoPiecewiseErrorLinearBoundC1` via
   `wenoShepardInterp_piecewise_error_c1_linear_of_dist_gt_two_h`.

## Main declarations

* `Papers.arxiv_2412_02286.intendedDomainWitness2D`
* `Papers.arxiv_2412_02286.intendedDomainWitness2D_neg`
* `Papers.arxiv_2412_02286.intendedDomainWitness2D_unisolvent`
* `Papers.arxiv_2412_02286.intendedDomainWitness2D_c1`

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v3`):
* Section 3, Theorem 3.3 and Section 4.2:
  `intendedDomainWitness2D`, `intendedDomainWitness2D_neg`,
  `intendedDomainWitness2D_unisolvent`, and `intendedDomainWitness2D_c1`.

## Formalization Notes

Statement discrepancies in `arXiv:2412.02286v3` are documented with standing-assumption
counterexamples and sharp repairs in `README.md#formalization-notes`. None of the witnesses in
this module rely on unverified assumptions.
-/

public section

namespace Papers.arxiv_2412_02286

section JointWitnesses2D

/-! ### 1. Kernel, Level-Set, Dyadic Grid, and Quadratic Helpers -/

private noncomputable def coordCLM2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma witness_kernel_props :
    let ω : ℝ → ℝ := fun r ↦ wendlandW2 (1 / 4) (max r 0)
    ω (4 - 1 / 4) = (19 / 262144 : ℝ) ∧
      (∀ r, 0 ≤ ω r) ∧ AntitoneOn ω (Set.Ici 0) ∧ (∀ r, 4 ≤ r → ω r = 0) := by
  refine ⟨?_, fun r ↦ wendlandW2_nonneg (by norm_num) (le_max_right r 0),
    fun r₁ hr₁ r₂ hr₂ hle ↦ ?_, fun r hr ↦ ?_⟩
  · dsimp only
    rw [show max ((4 : ℝ) - 1 / 4) 0 = 15 / 4 by norm_num, wendlandW2_def,
      max_eq_left (by norm_num)]
    norm_num
  · simp only [max_eq_left (hr₁ : 0 ≤ r₁), max_eq_left (hr₂ : 0 ≤ r₂)]
    exact wendlandW2_antitoneOn (by norm_num) hr₁ hr₂ hle
  · dsimp only
    rw [max_eq_left (by linarith : 0 ≤ r)]
    exact wendlandW2_of_one_le (by linarith)

private lemma shiftedWeight_witness_pos {h : ℝ} (hh : 0 < h)
    {x y : EuclideanSpace ℝ (Fin 2)} (hdist : ‖x - y‖ < 4 * h) :
    0 < shiftedWeight (fun r ↦ wendlandW2 (1 / 4) (max r 0)) h x y := by
  rw [shiftedWeight_def, wendlandW2_def]
  have hr_nn : 0 ≤ ‖x - y‖ / h := div_nonneg (norm_nonneg _) hh.le
  have hr_lt : ‖x - y‖ / h < 4 := (div_lt_iff₀ hh).mpr hdist
  rw [max_eq_left hr_nn, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - (1 / 4) * (‖x - y‖ / h))]
  have h1 : 0 < 1 - (1 / 4 : ℝ) * (‖x - y‖ / h) := by linarith
  have h2 : 0 < 4 * (1 / 4 : ℝ) * (‖x - y‖ / h) + 1 := by linarith
  positivity

private lemma diagCurve_closest_on_diag {x₀ z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ 0 + z₀ 1 = 1) (heq : x₀ 0 - z₀ 0 = x₀ 1 - z₀ 1) :
    diagCurve z₀ = 0 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), diagCurve z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖) := by
  refine ⟨by rw [diagCurve_def]; linarith, fun z hz ↦ ?_⟩
  have hz1 : z 1 = 1 - z 0 := by rw [diagCurve_def] at hz; linarith
  have hz₀1 : z₀ 1 = 1 - z₀ 0 := by linarith
  have hsq : ‖x₀ - z₀‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]
    have hdiff : (x₀ 0 - z 0) ^ 2 + (x₀ 1 - z 1) ^ 2 =
        (x₀ 0 - z₀ 0) ^ 2 + (x₀ 1 - z₀ 1) ^ 2 + 2 * (z 0 - z₀ 0) ^ 2 := by
      rw [hz1, hz₀1]
      linear_combination -2 * (z 0 - z₀ 0) * (by linarith : x₀ 0 - z₀ 0 - (x₀ 1 - (1 - z₀ 0)) = 0)
    linarith [sq_nonneg (z 0 - z₀ 0)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma diagCurve_fderiv_ge_and_hessian :
    (∀ z₀ : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ≤ ‖fderiv ℝ diagCurve z₀‖) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ 2 diagCurve z‖ ≤ 0) := by
  have hfn : diagCurve = fun p ↦ (1 : ℝ) + (-(coordCLM2 0 + coordCLM2 1)) p := by
    ext p; simp [diagCurve_def, coordCLM2]; ring
  have hfd_eq : ∀ z, fderiv ℝ diagCurve z = -(coordCLM2 0 + coordCLM2 1) := fun z ↦ by
    rw [hfn, fderiv_const_add]; exact ContinuousLinearMap.fderiv _
  refine ⟨fun z₀ ↦ ?_, fun z ↦ ?_⟩
  · let w : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [w]
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    calc (1 : ℝ) = ‖fderiv ℝ diagCurve z₀ w‖ := by rw [hfd_eq z₀]; simp [coordCLM2, w]
      _ ≤ ‖fderiv ℝ diagCurve z₀‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ diagCurve z₀‖ := by rw [hw_norm, mul_one]
  · have hfd : fderiv ℝ diagCurve = fun _ ↦ -(coordCLM2 0 + coordCLM2 1) := funext hfd_eq
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfd]; simp

private lemma regularGrid2D_val (a b : ℕ) (ha : a < 33) (hb : b < 33) :
    regularGrid2D 5 (finProdFinEquiv (⟨a, ha⟩, ⟨b, hb⟩)) =
      !₂[(a : ℝ) / 32, (b : ℝ) / 32] := by
  rw [regularGrid2D_def]; simp only [Equiv.symm_apply_apply]; norm_num

private lemma regularGrid2D_val_fin (ia ja : Fin 33) :
    regularGrid2D 5 (finProdFinEquiv (ia, ja)) = !₂[(ia.1 : ℝ) / 32, (ja.1 : ℝ) / 32] :=
  regularGrid2D_val ia.1 ja.1 ia.isLt ja.isLt

private lemma regularGrid2D_five_h :
    Metric.fillDistance (Set.range (regularGrid2D 5)) unitSquare2D = Real.sqrt 2 / 64 := by
  rw [fillDistance_regularGrid2D 5]; norm_num

private lemma regularGrid2D_five_q0 :
    let h := Metric.fillDistance (Set.range (regularGrid2D 5)) unitSquare2D
    (1 / Real.sqrt 2) * h ≤ Metric.separationRadius (Set.range (regularGrid2D 5)) := by
  dsimp only
  rw [regularGrid2D_five_h, separationRadius_regularGrid2D 5]
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp; norm_num

private lemma norm_diag_step_eq_five_halves_h {x₀ z₀ : EuclideanSpace ℝ (Fin 2)}
    (h0 : |x₀ 0 - z₀ 0| = 5 / 128) (h1 : |x₀ 1 - z₀ 1| = 5 / 128) :
    ‖x₀ - z₀‖ = (5 / 2 : ℝ) * Metric.fillDistance (Set.range (regularGrid2D 5)) unitSquare2D := by
  rw [regularGrid2D_five_h]
  have hsq : ‖x₀ - z₀‖ ^ 2 = ((5 / 2 : ℝ) * (Real.sqrt 2 / 64)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, div_pow, div_pow,
      Real.sq_sqrt (by norm_num)]
    simp only [PiLp.sub_apply]
    have hs0 : (x₀ 0 - z₀ 0) ^ 2 = (5 / 128 : ℝ) ^ 2 := by rw [← sq_abs, h0]
    have hs1 : (x₀ 1 - z₀ 1) ^ 2 = (5 / 128 : ℝ) ^ 2 := by rw [← sq_abs, h1]
    rw [hs0, hs1]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma regularGrid2D_unitSquare_normal_ball {x₀ z₀ : EuclideanSpace ℝ (Fin 2)}
    (hd₀ : ‖x₀ - z₀‖ = (5 / 2 : ℝ) * (Real.sqrt 2 / 64))
    (hx₀_bounds : x₀ 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧ x₀ 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    let h := Metric.fillDistance (Set.range (regularGrid2D 5)) unitSquare2D
    Metric.closedBall
      (x₀ + (((4 : ℝ) - 1 - 1 / 4) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((4 + 1) * h) ⊆
      unitSquare2D := by
  intro h y hy
  have hh_val : h = Real.sqrt 2 / 64 := regularGrid2D_five_h
  have hh_pos : 0 < h := by rw [hh_val]; positivity
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  set u := (1 / ‖x₀ - z₀‖) • (x₀ - z₀)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by rw [hd₀]; positivity),
      one_div_mul_cancel (by rw [hd₀]; positivity)]
  have hy_x₀ : ‖y - x₀‖ < 1 / 4 := by
    calc ‖y - x₀‖ = ‖(y - (x₀ + ((4 - 1 - 1 / 4) * h) • u)) +
          ((4 - 1 - 1 / 4) * h) • u‖ := by abel_nf
      _ ≤ ‖y - (x₀ + ((4 - 1 - 1 / 4) * h) • u)‖ + ‖((4 - 1 - 1 / 4) * h) • u‖ :=
          norm_add_le _ _
      _ ≤ (4 + 1) * h + (11 / 4) * h := by
          gcongr
          rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)]; ring_nf; rfl
      _ = (31 / 4) * (Real.sqrt 2 / 64) := by rw [hh_val]; ring
      _ < (31 / 4) * (2 / 64) := by gcongr
      _ < 1 / 4 := by norm_num
  have h0_le : |y 0 - x₀ 0| ≤ ‖y - x₀‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) 0
  have h1_le : |y 1 - x₀ 1| ≤ ‖y - x₀‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) 1
  obtain ⟨h0l, h0u⟩ := abs_lt.mp (h0_le.trans_lt hy_x₀)
  obtain ⟨h1l, h1u⟩ := abs_lt.mp (h1_le.trans_lt hy_x₀)
  exact ⟨⟨by linarith [hx₀_bounds.1.1], by linarith [hx₀_bounds.1.2]⟩,
    ⟨by linarith [hx₀_bounds.2.1], by linarith [hx₀_bounds.2.2]⟩⟩

private lemma ball_4h_coord0_mem_Icc {x₀ y : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (hy : y ∈ Metric.ball x₀
      (4 * Metric.fillDistance (Set.range (regularGrid2D 5)) unitSquare2D)) :
    y 0 ∈ Set.Icc (0 : ℝ) 1 := by
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [Metric.mem_ball, dist_eq_norm, regularGrid2D_five_h] at hy
  have h0_le : |y 0 - x₀ 0| ≤ ‖y - x₀‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) 0
  have h0 : |y 0 - x₀ 0| < 1 / 4 := by linarith [h0_le, hy, hsqrt2_lt]
  obtain ⟨hl, hu⟩ := abs_lt.mp h0
  exact ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩

private lemma diagCurve_grid_nonneg (a b : ℕ) (ha : a < 33) (hb : b < 33) (hab : a + b ≤ 32) :
    0 ≤ diagCurve (regularGrid2D 5 (finProdFinEquiv (⟨a, ha⟩, ⟨b, hb⟩))) := by
  rw [regularGrid2D_val a b ha hb, diagCurve_def]
  have hle : ((a : ℝ) + b) ≤ 32 := by exact_mod_cast hab
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith

private lemma diagCurve_grid_neg (a b : ℕ) (ha : a < 33) (hb : b < 33) (hab : 32 < a + b) :
    diagCurve (regularGrid2D 5 (finProdFinEquiv (⟨a, ha⟩, ⟨b, hb⟩))) < 0 := by
  rw [regularGrid2D_val a b ha hb, diagCurve_def]
  have hgt : (32 : ℝ) < (a : ℝ) + b := by exact_mod_cast hab
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith

private lemma grid_stencil_4h_unit_step (a₁ b₁ a₂ b₂ : ℕ) (ha₁ : a₁ < 33) (hb₁ : b₁ < 33)
    (ha₂ : a₂ < 33) (hb₂ : b₂ < 33)
    (ha_lo : a₂ ≤ a₁ + 1) (ha_hi : a₁ ≤ a₂ + 1) (hb_lo : b₂ ≤ b₁ + 1) (hb_hi : b₁ ≤ b₂ + 1) :
    let nodes := regularGrid2D 5
    let h := Metric.fillDistance (Set.range nodes) unitSquare2D
    nodes (finProdFinEquiv (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) ∈
      stencil nodes (4 * h) (finProdFinEquiv (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) := by
  dsimp only; rw [mem_stencil_iff]
  refine ⟨finProdFinEquiv (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩), ?_, rfl⟩
  rw [regularGrid2D_val a₁ b₁ ha₁ hb₁, regularGrid2D_val a₂ b₂ ha₂ hb₂, regularGrid2D_five_h]
  have hda_sq : ((a₁ : ℝ) - a₂) ^ 2 ≤ 1 := by
    have h1 : (a₂ : ℝ) ≤ (a₁ : ℝ) + 1 := by exact_mod_cast ha_lo
    have h2 : (a₁ : ℝ) ≤ (a₂ : ℝ) + 1 := by exact_mod_cast ha_hi
    nlinarith only [h1, h2]
  have hdb_sq : ((b₁ : ℝ) - b₂) ^ 2 ≤ 1 := by
    have h1 : (b₂ : ℝ) ≤ (b₁ : ℝ) + 1 := by exact_mod_cast hb_lo
    have h2 : (b₁ : ℝ) ≤ (b₂ : ℝ) + 1 := by exact_mod_cast hb_hi
    nlinarith only [h1, h2]
  have h4h_sq : (4 * (Real.sqrt 2 / 64)) ^ 2 = (1 / 128 : ℝ) := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnorm_sq : ‖(!₂[(a₁ : ℝ) / 32, (b₁ : ℝ) / 32] : EuclideanSpace ℝ (Fin 2)) -
      !₂[(a₂ : ℝ) / 32, (b₂ : ℝ) / 32]‖ ^ 2 < (4 * (Real.sqrt 2 / 64)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h4h_sq]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq

private lemma quad_const_add_sq_props (C : ℝ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ C + (p 0) ^ 2
    ContDiff ℝ 2 f ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ 2 f z‖ ≤ 2) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), x 0 ∈ Set.Icc (0 : ℝ) 1 → y 0 ∈ Set.Icc (0 : ℝ) 1 →
        |f y - f x| ≤ 2 * ‖y - x‖) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ C + (p 0) ^ 2
  have hf_cd : ContDiff ℝ 2 f := contDiff_const.add ((coordCLM2 0).contDiff.pow 2)
  have hf_fd : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ f z = (2 * z 0) • coordCLM2 0 := fun z ↦ by
    have h1 : HasFDerivAt (fun p ↦ (coordCLM2 0 p) ^ 2)
        (((2 : ℕ) • (coordCLM2 0 z) ^ 1) • coordCLM2 0) z :=
      (coordCLM2 0).hasFDerivAt.pow 2
    exact (by simpa [f, coordCLM2, nsmul_eq_mul] using h1.const_add C :
      HasFDerivAt f ((2 * z 0) • coordCLM2 0) z).fderiv
  refine ⟨hf_cd, fun z ↦ ?_, fun x y hx hy ↦ ?_⟩
  · let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      ((2 : ℝ) • coordCLM2 0).smulRight (coordCLM2 0)
    have hfd_eq : fderiv ℝ f = L := by ext p v; rw [hf_fd p]; rfl
    have hnormL : ‖L‖ ≤ 2 :=
      ContinuousLinearMap.opNorm_le_bound L (by norm_num) fun p ↦
        ContinuousLinearMap.opNorm_le_bound (L p) (by positivity) fun v ↦ by
          change ‖(2 * p 0) * v 0‖ ≤ 2 * ‖p‖ * ‖v‖
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hp : |p 0| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 0
          have hv : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
          nlinarith only [hp, hv, abs_nonneg (p 0), abs_nonneg (v 0)]
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfd_eq, L.fderiv]; exact hnormL
  · have hsub : f y - f x = (y 0 + x 0) * ((y - x) 0) := by simp only [f, PiLp.sub_apply]; ring
    rw [hsub, abs_mul]
    have hsum : |y 0 + x 0| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    calc |y 0 + x 0| * |(y - x) 0| ≤ 2 * ‖(y - x) 0‖ := by rw [Real.norm_eq_abs]; gcongr
      _ ≤ 2 * ‖y - x‖ := by gcongr; exact PiLp.norm_apply_le (y - x) 0

/-! ### 2. Jump-Cell Smoothness Indicator Bounds and Stencil Analysis -/

private lemma poly_fin_two_deg_one_form (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hp : p ∈ RadialBasis.euclideanPolySubspace 2 1) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), p x = c₀ + c₁ * x 0 + c₂ * x 1 := by
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    have h01 : α.1 0 + α.1 1 ≤ 1 := by simpa [Fin.sum_univ_two] using α.2
    rcases (show (α.1 0 = 0 ∧ α.1 1 = 0) ∨ (α.1 0 = 1 ∧ α.1 1 = 0) ∨
        (α.1 0 = 0 ∧ α.1 1 = 1) by omega) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨1, 0, 0, fun x ↦ by
        simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, h0, h1]⟩
    · exact ⟨0, 1, 0, fun x ↦ by
        simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, h0, h1]⟩
    · exact ⟨0, 0, 1, fun x ↦ by
        simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, h0, h1]⟩
  | zero => exact ⟨0, 0, 0, fun _ ↦ by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a₀, a₁, a₂, hu⟩ := hu; obtain ⟨b₀, b₁, b₂, hv⟩ := hv
    exact ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, fun x ↦ by simp [hu x, hv x]; ring⟩
  | smul c u _ hu =>
    obtain ⟨a₀, a₁, a₂, hu⟩ := hu
    exact ⟨c * a₀, c * a₁, c * a₂, fun x ↦ by simp [hu x]; ring⟩

private lemma regularGrid2D_diag_cell_jump_indicator (φ : ℝ → ℝ)
    (ia ja : Fin 33) (a0 b0 : ℕ) (ha0 : a0 + 1 < 33) (hb0 : b0 + 1 < 33)
    (hsum31 : a0 + b0 = 31)
    (ha_lo : a0 ≤ ia.1) (ha_hi : ia.1 ≤ a0 + 1) (hb_lo : b0 ≤ ja.1) (hb_hi : ja.1 ≤ b0 + 1) :
    let nodes := regularGrid2D 5
    let h := Metric.fillDistance (Set.range nodes) unitSquare2D
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + φ (p 0)
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ φ (p 0)
    (1 / 2600 : ℝ) ≤ smoothnessIndicator nodes (4 * h)
      (piecewiseJumpFunc diagCurve f₁ f₂) (finProdFinEquiv (ia, ja)) := by
  dsimp only
  set nodes := regularGrid2D 5
  set h := Metric.fillDistance (Set.range nodes) unitSquare2D
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + φ (p 0)
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ φ (p 0)
  set i : Fin (33 * 33) := finProdFinEquiv (ia, ja)
  have hh_val : h = Real.sqrt 2 / 64 := regularGrid2D_five_h
  have hh_pos : 0 < h := by rw [hh_val]; positivity
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨p, hp_ls⟩ := exists_isDiscretePolyLeastSquares 2 1 (stencil nodes (4 * h) i)
    (piecewiseJumpFunc diagCurve f₁ f₂)
  rw [smoothnessIndicator_def, smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hp_ls]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ |piecewiseJumpFunc diagCurve f₁ f₂ y - p y|
  let E : ℝ := ∑ y ∈ stencil nodes (4 * h) i, g y
  have h_res : ∀ y ∈ stencil nodes (4 * h) i, g y ≤ E := fun y hy ↦
    Finset.single_le_sum (f := g) (fun _ _ ↦ abs_nonneg _) hy
  obtain ⟨c₀, c₁, c₂, hpc⟩ :=
    poly_fin_two_deg_one_form p (isDiscretePolyLeastSquares_iff.mp hp_ls).1
  have hmem : ∀ (x y : ℕ) (hx : x < 33) (hy : y < 33),
      ia.1 ≤ x + 1 → x ≤ ia.1 + 1 → ja.1 ≤ y + 1 → y ≤ ja.1 + 1 →
      regularGrid2D 5 (finProdFinEquiv (⟨x, hx⟩, ⟨y, hy⟩)) ∈ stencil nodes (4 * h) i :=
    fun x y hx hy h1 h2 h3 h4 ↦
      grid_stencil_4h_unit_step x y ia.1 ja.1 hx hy ia.isLt ja.isLt h1 h2 h3 h4
  have r00 := h_res _
    (hmem a0 b0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have r10 := h_res _
    (hmem (a0 + 1) b0 ha0 (by omega) (by omega) (by omega) (by omega) (by omega))
  have r01 := h_res _
    (hmem a0 (b0 + 1) (by omega) hb0 (by omega) (by omega) (by omega) (by omega))
  have r11 := h_res _
    (hmem (a0 + 1) (b0 + 1) ha0 hb0 (by omega) (by omega) (by omega) (by omega))
  dsimp only [g] at r00 r10 r01 r11
  rw [piecewiseJumpFunc_of_nonneg f₁ f₂ (diagCurve_grid_nonneg a0 b0 (by omega) (by omega)
    (by omega)), regularGrid2D_val a0 b0 (by omega) (by omega), hpc] at r00
  rw [piecewiseJumpFunc_of_nonneg f₁ f₂ (diagCurve_grid_nonneg (a0 + 1) b0 ha0 (by omega)
    (by omega)), regularGrid2D_val (a0 + 1) b0 ha0 (by omega), hpc] at r10
  rw [piecewiseJumpFunc_of_nonneg f₁ f₂ (diagCurve_grid_nonneg a0 (b0 + 1) (by omega) hb0
    (by omega)), regularGrid2D_val a0 (b0 + 1) (by omega) hb0, hpc] at r01
  rw [piecewiseJumpFunc_of_neg f₁ f₂ (diagCurve_grid_neg (a0 + 1) (b0 + 1) ha0 hb0 (by omega)),
    regularGrid2D_val (a0 + 1) (b0 + 1) ha0 hb0, hpc] at r11
  simp only [f₁, f₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_add, Nat.cast_one] at r00 r10 r01 r11
  set d00 := (1 + φ ((a0 : ℝ) / 32)) - (c₀ + c₁ * ((a0 : ℝ) / 32) + c₂ * ((b0 : ℝ) / 32))
  set d10 := (1 + φ (((a0 : ℝ) + 1) / 32)) -
    (c₀ + c₁ * (((a0 : ℝ) + 1) / 32) + c₂ * ((b0 : ℝ) / 32))
  set d01 := (1 + φ ((a0 : ℝ) / 32)) -
    (c₀ + c₁ * ((a0 : ℝ) / 32) + c₂ * (((b0 : ℝ) + 1) / 32))
  set d11 := φ (((a0 : ℝ) + 1) / 32) -
    (c₀ + c₁ * (((a0 : ℝ) + 1) / 32) + c₂ * (((b0 : ℝ) + 1) / 32))
  have hE_ge : (1 / 4 : ℝ) ≤ E := by
    have hsum_eq : d00 - d10 - d01 + d11 = -1 := by dsimp [d00, d10, d01, d11]; ring
    have htri := abs_add_le (d00 - d10 - d01) d11
    rw [hsum_eq, abs_neg, abs_one] at htri
    linarith only [htri, abs_sub (d00 - d10) d01, abs_sub d00 d10, r00, r10, r01, r11]
  have hcard_le : ((stencil nodes (4 * h) i).card : ℝ) ≤ (1 + 4 / (1 / Real.sqrt 2)) ^ 2 := by
    have hle := card_stencil_le nodes (regularGrid2D_injective 5) (δ := 4 * h) (by positivity)
      (mul_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) hh_pos) regularGrid2D_five_q0 i
    rwa [mul_div_mul_right 4 (1 / Real.sqrt 2) hh_pos.ne'] at hle
  have hcard_lt : ((stencil nodes (4 * h) i).card : ℝ) ≤ 650 := by
    have hsqrt : 1 + 4 / (1 / Real.sqrt 2) < 9 := by
      rw [one_div, div_inv_eq_mul]; linarith [hsqrt2_lt]
    have hnn : 0 ≤ 1 + 4 / (1 / Real.sqrt 2) := by positivity
    nlinarith only [hcard_le, hsqrt, hnn]
  have hS_pos : (0 : ℝ) < (stencil nodes (4 * h) i).card :=
    Nat.cast_pos.mpr (card_stencil_pos nodes (by positivity) i)
  calc (1 / 2600 : ℝ) = (650 : ℝ)⁻¹ * (1 / 4 : ℝ) := by norm_num
    _ ≤ ((stencil nodes (4 * h) i).card : ℝ)⁻¹ * E :=
        mul_le_mul (inv_anti₀ hS_pos hcard_lt) hE_ge (by positivity) (inv_nonneg.mpr hS_pos.le)

private lemma regularGrid2D_ball_4h_coord_bounds (s : ℝ) {i : Fin (33 * 33)}
    (hi : ‖regularGrid2D 5 i - !₂[1 / 2 + s, 1 / 2 + s]‖ ≤
      4 * Metric.fillDistance (Set.range (regularGrid2D 5)) unitSquare2D) :
    ∃ ia ja : Fin 33, i = finProdFinEquiv (ia, ja) ∧
      |(ia.1 : ℝ) - (16 + 32 * s)| < 3 ∧
      |(ja.1 : ℝ) - (16 + 32 * s)| < 3 ∧
      |(ia.1 : ℝ) + ja.1 - (32 + 64 * s)| ≤ 4 := by
  obtain ⟨⟨ia, ja⟩, hia_ja⟩ : ∃ ij, finProdFinEquiv.symm i = ij := ⟨_, rfl⟩
  have hi_idx : i = finProdFinEquiv (ia, ja) := by
    apply finProdFinEquiv.symm.injective; rw [hia_ja, Equiv.symm_apply_apply]
  have hi_eq : regularGrid2D 5 i = !₂[(ia.1 : ℝ) / 32, (ja.1 : ℝ) / 32] := by
    rw [hi_idx, regularGrid2D_val_fin ia ja]
  have h4h_sq : (4 * Metric.fillDistance (Set.range (regularGrid2D 5)) unitSquare2D) ^ 2 =
      (1 / 128 : ℝ) := by
    rw [regularGrid2D_five_h, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq2 : ((ia.1 : ℝ) - (16 + 32 * s)) ^ 2 + ((ja.1 : ℝ) - (16 + 32 * s)) ^ 2 ≤ 8 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hi 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hi_eq, h4h_sq] at hsq
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    have hmul : (((ia.1 : ℝ) / 32 - (1 / 2 + s)) ^ 2 +
        ((ja.1 : ℝ) / 32 - (1 / 2 + s)) ^ 2) * 1024 ≤ (1 / 128 : ℝ) * 1024 := by
      linarith only [hsq]
    linarith only [hmul]
  have hia_sq : ((ia.1 : ℝ) - (16 + 32 * s)) ^ 2 < 3 ^ 2 := by
    linarith only [hsq2, sq_nonneg ((ja.1 : ℝ) - (16 + 32 * s))]
  have hja_sq : ((ja.1 : ℝ) - (16 + 32 * s)) ^ 2 < 3 ^ 2 := by
    linarith only [hsq2, sq_nonneg ((ia.1 : ℝ) - (16 + 32 * s))]
  have hsum_sq : ((ia.1 : ℝ) + ja.1 - (32 + 64 * s)) ^ 2 ≤ 4 ^ 2 := by
    nlinarith only [hsq2, sq_nonneg (((ia.1 : ℝ) - (16 + 32 * s)) - ((ja.1 : ℝ) - (16 + 32 * s)))]
  exact ⟨ia, ja, hi_idx, abs_lt.mpr (abs_lt_of_sq_lt_sq' hia_sq (by norm_num)),
    abs_lt.mpr (abs_lt_of_sq_lt_sq' hja_sq (by norm_num)),
    abs_le.mpr (abs_le_of_sq_le_sq' hsum_sq (by norm_num))⟩

private lemma regularGrid2D_pos_jump_coords {i : Fin (33 * 33)}
    (hi : ‖regularGrid2D 5 i - !₂[1 / 2 - 5 / 128, 1 / 2 - 5 / 128]‖ ≤
      4 * Metric.fillDistance (Set.range (regularGrid2D 5)) unitSquare2D)
    (hneg : diagCurve (regularGrid2D 5 i) < 0) :
    ∃ ia ja : Fin 33, i = finProdFinEquiv (ia, ja) ∧
      12 ≤ ia.1 ∧ ia.1 ≤ 17 ∧ 12 ≤ ja.1 ∧ ja.1 ≤ 17 ∧ ia.1 + ja.1 = 33 := by
  have hi' : ‖regularGrid2D 5 i - !₂[1 / 2 + (-5 / 128 : ℝ), 1 / 2 + (-5 / 128 : ℝ)]‖ ≤
      4 * Metric.fillDistance (Set.range (regularGrid2D 5)) unitSquare2D := by
    convert hi using 2; ext k; fin_cases k <;> simp <;> ring
  obtain ⟨ia, ja, hi_idx, hia, hja, hsum⟩ := regularGrid2D_ball_4h_coord_bounds (-5 / 128) hi'
  obtain ⟨hia_l, hia_u⟩ := abs_lt.mp hia
  obtain ⟨hja_l, hja_u⟩ := abs_lt.mp hja
  obtain ⟨_, hsum_u⟩ := abs_le.mp hsum
  have hdiag_ge : 33 ≤ ia.1 + ja.1 := by
    rw [hi_idx, regularGrid2D_val_fin ia ja, diagCurve_def] at hneg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hneg
    have hgt : (32 : ℝ) < ((ia.1 + ja.1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hgt
  have hsum_le : ia.1 + ja.1 ≤ 33 :=
    Nat.lt_succ_iff.mp (by exact_mod_cast (by push_cast; linarith : ((ia.1 + ja.1 : ℕ) : ℝ) < 34))
  exact ⟨ia, ja, hi_idx, by exact_mod_cast (by linarith : (11 : ℝ) < ia.1),
    Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (ia.1 : ℝ) < 18)),
    by exact_mod_cast (by linarith : (11 : ℝ) < ja.1),
    Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (ja.1 : ℝ) < 18)), by omega⟩

private lemma regularGrid2D_node_dist_lt_4h (a b : ℕ) (ha : a < 33) (hb : b < 33) (s : ℝ)
    (hsq : ((a : ℝ) / 32 - (1 / 2 + s)) ^ 2 + ((b : ℝ) / 32 - (1 / 2 + s)) ^ 2 < 1 / 128) :
    ‖regularGrid2D 5 (finProdFinEquiv (⟨a, ha⟩, ⟨b, hb⟩)) - !₂[1 / 2 + s, 1 / 2 + s]‖ <
      4 * Metric.fillDistance (Set.range (regularGrid2D 5)) unitSquare2D := by
  rw [regularGrid2D_val a b ha hb, regularGrid2D_five_h]
  refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, div_pow,
    Real.sq_sqrt (by norm_num)]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith

private lemma regularGrid2D_witness_pos_stencil :
    let nodes := regularGrid2D 5
    let h := Metric.fillDistance (Set.range nodes) unitSquare2D
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + (p 0) ^ 2
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2 - 5 / 128, 1 / 2 - 5 / 128]
    ∀ i : Fin (33 * 33), ‖nodes i - x₀‖ ≤ 4 * h → diagCurve (nodes i) < 0 →
      (1 / 2600 : ℝ) ≤ smoothnessIndicator nodes (4 * h)
        (piecewiseJumpFunc diagCurve f₁ f₂) i ∧ |f₁ x₀ - f₂ (nodes i)| ≤ 5 / 4 := by
  dsimp only; intro i hi hneg
  obtain ⟨ia, ja, hi_idx, hia_lo, hia_hi, hja_lo, hja_hi, heq33⟩ :=
    regularGrid2D_pos_jump_coords hi hneg
  refine ⟨?_, ?_⟩
  · rw [hi_idx]
    exact regularGrid2D_diag_cell_jump_indicator (fun u ↦ u ^ 2) ia ja (ia.1 - 1) (ja.1 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [hi_idx, regularGrid2D_val_fin ia ja]; simp only [Matrix.cons_val_zero]
    have hla : (12 : ℝ) ≤ ia.1 := by exact_mod_cast hia_lo
    have hua : (ia.1 : ℝ) ≤ 17 := by exact_mod_cast hia_hi
    have hsq0 : (12 / 32 : ℝ) ^ 2 ≤ ((ia.1 : ℝ) / 32) ^ 2 := by nlinarith only [hla]
    have hsq1 : ((ia.1 : ℝ) / 32) ^ 2 ≤ (17 / 32 : ℝ) ^ 2 := by nlinarith only [hla, hua]
    rw [abs_le]; constructor <;> linarith

private lemma regularGrid2D_witness_neg_stencil :
    let nodes := regularGrid2D 5
    let h := Metric.fillDistance (Set.range nodes) unitSquare2D
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + (p 0) ^ 2
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2 + 5 / 128, 1 / 2 + 5 / 128]
    (∃ iJump : Fin (33 * 33),
      ‖nodes iJump - x₀‖ < 4 * h ∧ 0 ≤ diagCurve (nodes iJump)) ∧
      ∀ i : Fin (33 * 33), ‖nodes i - x₀‖ ≤ 4 * h → 0 ≤ diagCurve (nodes i) →
        (1 / 2600 : ℝ) ≤ smoothnessIndicator nodes (4 * h)
          (piecewiseJumpFunc diagCurve f₁ f₂) i ∧ |f₂ x₀ - f₁ (nodes i)| ≤ 5 / 4 := by
  dsimp only
  refine ⟨⟨finProdFinEquiv (⟨16, by omega⟩, ⟨16, by omega⟩),
    regularGrid2D_node_dist_lt_4h 16 16 (by omega) (by omega) (5 / 128) (by norm_num),
    diagCurve_grid_nonneg 16 16 (by omega) (by omega) (by omega)⟩, fun i hi hpos ↦ ?_⟩
  obtain ⟨ia, ja, hi_idx, hia, hja, hsum⟩ := regularGrid2D_ball_4h_coord_bounds (5 / 128) hi
  obtain ⟨hia_l, hia_u⟩ := abs_lt.mp hia
  obtain ⟨_, hja_u⟩ := abs_lt.mp hja
  obtain ⟨hsum_l, _⟩ := abs_le.mp hsum
  have hdiag_le : ia.1 + ja.1 ≤ 32 := by
    rw [hi_idx, regularGrid2D_val_fin ia ja, diagCurve_def] at hpos
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hpos
    exact_mod_cast (by push_cast; linarith : ((ia.1 + ja.1 : ℕ) : ℝ) ≤ 32)
  have hia_lo : 15 ≤ ia.1 := by exact_mod_cast (by linarith : (14 : ℝ) < ia.1)
  have hia_hi : ia.1 ≤ 20 :=
    Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (ia.1 : ℝ) < 21))
  have hja_hi : ja.1 ≤ 20 :=
    Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (ja.1 : ℝ) < 21))
  have h31 : 31 ≤ ia.1 + ja.1 := by
    exact_mod_cast (by push_cast; linarith : (30 : ℝ) < ((ia.1 + ja.1 : ℕ) : ℝ))
  refine ⟨?_, ?_⟩
  · rw [hi_idx]
    rcases (show ia.1 + ja.1 = 31 ∨ ia.1 + ja.1 = 32 by omega) with heq31 | heq32
    · exact regularGrid2D_diag_cell_jump_indicator (fun u ↦ u ^ 2) ia ja ia.1 ja.1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact regularGrid2D_diag_cell_jump_indicator (fun u ↦ u ^ 2) ia ja (ia.1 - 1) ja.1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [hi_idx, regularGrid2D_val_fin ia ja]; simp only [Matrix.cons_val_zero]
    have hla : (15 : ℝ) ≤ ia.1 := by exact_mod_cast hia_lo
    have hua : (ia.1 : ℝ) ≤ 20 := by exact_mod_cast hia_hi
    have hsq0 : (15 / 32 : ℝ) ^ 2 ≤ ((ia.1 : ℝ) / 32) ^ 2 := by nlinarith only [hla]
    have hsq1 : ((ia.1 : ℝ) / 32) ^ 2 ≤ (20 / 32 : ℝ) ^ 2 := by nlinarith only [hla, hua]
    rw [abs_le]; constructor <;> linarith

/-! ### 3. Unisolvent Triangle Conditioning for `RadialBasis.euclideanPolyBasis 2 1` -/

private def pl00 : MvPolynomial.PrincipalLattice 2 1 := ⟨![0, 0], by simp [Fin.sum_univ_two]⟩
private def pl10 : MvPolynomial.PrincipalLattice 2 1 := ⟨![1, 0], by simp [Fin.sum_univ_two]⟩
private def pl01 : MvPolynomial.PrincipalLattice 2 1 := ⟨![0, 1], by simp [Fin.sum_univ_two]⟩

private lemma univ_principalLattice_2_1 :
    (Finset.univ : Finset (MvPolynomial.PrincipalLattice 2 1)) = {pl00, pl10, pl01} := by
  ext ⟨α, hα⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff,
    pl00, pl10, pl01]
  have hsum : α 0 + α 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hα
  rcases (show (α 0 = 0 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 0) ∨
      (α 0 = 0 ∧ α 1 = 1) by omega) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext j; fin_cases j <;> simp [h0, h1]
  · right; left; ext j; fin_cases j <;> simp [h0, h1]
  · right; right; ext j; fin_cases j <;> simp [h0, h1]

private lemma sum_principalLattice_2_1 {M : Type*} [AddCommMonoid M]
    (g : MvPolynomial.PrincipalLattice 2 1 → M) :
    ∑ α : MvPolynomial.PrincipalLattice 2 1, g α = g pl00 + g pl10 + g pl01 := by
  have h01 : pl00 ≠ pl10 := fun h ↦ by simpa [pl00, pl10] using congrArg (fun x ↦ x.1 0) h
  have h02 : pl00 ≠ pl01 := fun h ↦ by simpa [pl00, pl01] using congrArg (fun x ↦ x.1 1) h
  have h12 : pl10 ≠ pl01 := fun h ↦ by simpa [pl10, pl01] using congrArg (fun x ↦ x.1 0) h
  rw [univ_principalLattice_2_1, Finset.sum_insert (by simp [h01, h02]),
    Finset.sum_insert (by simp [h12]), Finset.sum_singleton, ← add_assoc]

private lemma polyBasis21_eval (u : EuclideanSpace ℝ (Fin 2)) :
    ((RadialBasis.euclideanPolyBasis 2 1 pl00 : EuclideanSpace ℝ (Fin 2) → ℝ) u = 1) ∧
      ((RadialBasis.euclideanPolyBasis 2 1 pl10 : EuclideanSpace ℝ (Fin 2) → ℝ) u = u 0) ∧
      ((RadialBasis.euclideanPolyBasis 2 1 pl01 : EuclideanSpace ℝ (Fin 2) → ℝ) u = u 1) := by
  simp [RadialBasis.coe_euclideanPolyBasis, RadialBasis.euclideanMonomial_def, Fin.prod_univ_two,
    pl00, pl10, pl01]

private lemma basisBallBound_poly21_four_le :
    Shepard.basisBallBound (RadialBasis.euclideanPolyBasis 2 1) 4 ≤ 5 := by
  rw [Shepard.basisBallBound_def]
  refine csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self (by norm_num), rfl⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩; dsimp only
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [sum_principalLattice_2_1]
  have hev := polyBasis21_eval z; rw [hev.1, hev.2.1, hev.2.2]
  have hnorm_sq : (z 0) ^ 2 + (z 1) ^ 2 ≤ 16 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq; linarith
  calc Real.sqrt (1 ^ 2 + (z 0) ^ 2 + (z 1) ^ 2)
      ≤ Real.sqrt (5 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 5 := Real.sqrt_sq (by norm_num)

private lemma lebesgueBound_poly21_four_le :
    Shepard.lebesgueBound (RadialBasis.euclideanPolyBasis 2 1) 4 (1 / 5) ≤ 50 := by
  have hch : (((2 + 1).choose 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [Shepard.lebesgueBound_def, hch]
  have hsqrt3 : Real.sqrt 3 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have hprod := mul_le_mul hsqrt3 basisBallBound_poly21_four_le
    (Shepard.basisBallBound_nonneg _ _) (by norm_num)
  linarith

private lemma scaledVandermonde_unit_triangle_minSV
    (ia ja : Fin 33) (hia_pos : 1 ≤ ia.1) (hja_pos : 1 ≤ ja.1) :
    let nodes := regularGrid2D 5
    let h := Metric.fillDistance (Set.range nodes) unitSquare2D
    let a0 := ia.1 - 1
    let b0 := ja.1 - 1
    let p00 := nodes (finProdFinEquiv (⟨a0, by omega⟩, ⟨b0, by omega⟩))
    let p10 := nodes (finProdFinEquiv (⟨a0 + 1, by omega⟩, ⟨b0, by omega⟩))
    let p01 := nodes (finProdFinEquiv (⟨a0, by omega⟩, ⟨b0 + 1, by omega⟩))
    let τ : Finset (EuclideanSpace ℝ (Fin 2)) := {p00, p10, p01}
    τ.card = (2 + 1).choose 1 ∧
      (1 / 5 : ℝ) ≤ (Shepard.scaledVandermonde (RadialBasis.euclideanPolyBasis 2 1)
        (nodes (finProdFinEquiv (ia, ja))) h τ).toEuclideanLin.singularValues
        ((2 + 1).choose 1 - 1) := by
  classical
  dsimp only
  set nodes := regularGrid2D 5
  set h := Metric.fillDistance (Set.range nodes) unitSquare2D
  set center := nodes (finProdFinEquiv (ia, ja))
  set a0 := ia.1 - 1; set b0 := ja.1 - 1
  set p00 := nodes (finProdFinEquiv (⟨a0, by omega⟩, ⟨b0, by omega⟩))
  set p10 := nodes (finProdFinEquiv (⟨a0 + 1, by omega⟩, ⟨b0, by omega⟩))
  set p01 := nodes (finProdFinEquiv (⟨a0, by omega⟩, ⟨b0 + 1, by omega⟩))
  let τ : Finset (EuclideanSpace ℝ (Fin 2)) := {p00, p10, p01}
  have hcent : center = !₂[(ia.1 : ℝ) / 32, (ja.1 : ℝ) / 32] := regularGrid2D_val_fin ia ja
  have ha0_eq : (a0 : ℝ) + 1 = ia.1 := by exact_mod_cast (by omega : a0 + 1 = ia.1)
  have hb0_eq : (b0 : ℝ) + 1 = ja.1 := by exact_mod_cast (by omega : b0 + 1 = ja.1)
  have hne : ∀ {x₁ y₁ x₂ y₂ : ℕ} (hx₁ : x₁ < 33) (hy₁ : y₁ < 33) (hx₂ : x₂ < 33) (hy₂ : y₂ < 33),
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) →
      nodes (finProdFinEquiv (⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩)) ≠
        nodes (finProdFinEquiv (⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩)) := fun _ _ _ _ hne heq ↦ by
    have := finProdFinEquiv.injective (regularGrid2D_injective 5 heq)
    simp only [Prod.mk.injEq, Fin.mk.injEq] at this; omega
  have hne01 : p00 ≠ p10 := hne _ _ _ _ (Or.inl (by omega))
  have hne02 : p00 ≠ p01 := hne _ _ _ _ (Or.inr (by omega))
  have hne12 : p10 ≠ p01 := hne _ _ _ _ (Or.inl (by omega))
  have hcard : τ.card = (2 + 1).choose 1 := by
    change ({p00, p10, p01} : Finset _).card = 3
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
      Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
  refine ⟨hcard, ?_⟩
  have hcard_pl : Fintype.card (MvPolynomial.PrincipalLattice 2 1) = 3 := by
    rw [MvPolynomial.card_principalLattice]; norm_num
  apply Matrix.le_singularValues_of_mul_norm_le _ (by rw [hcard_pl]; norm_num)
  intro v
  set V := Shepard.scaledVandermonde (RadialBasis.euclideanPolyBasis 2 1) center h τ
  set w := V.toEuclideanLin v
  set c₀ := v pl00; set c₁ := v pl10; set c₂ := v pl01
  have hv_sq : ‖v‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_principalLattice_2_1]
  have hh_inv : h⁻¹ / 32 = Real.sqrt 2 := by
    rw [show h = Real.sqrt 2 / 64 from regularGrid2D_five_h]
    have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp; nlinarith only [hsq2]
  have hw_at : ∀ (a b : ℕ) (ha : a < 33) (hb : b < 33)
      (hmem : nodes (finProdFinEquiv (⟨a, ha⟩, ⟨b, hb⟩)) ∈ τ),
      w ⟨nodes (finProdFinEquiv (⟨a, ha⟩, ⟨b, hb⟩)), hmem⟩ =
        c₀ + c₁ * (((a : ℝ) - ia.1) * Real.sqrt 2) +
          c₂ * (((b : ℝ) - ja.1) * Real.sqrt 2) := fun a b ha hb hmem ↦ by
    simp only [w, V, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Shepard.scaledVandermonde_apply]
    rw [sum_principalLattice_2_1]
    have hev := polyBasis21_eval (h⁻¹ • (nodes (finProdFinEquiv (⟨a, ha⟩, ⟨b, hb⟩)) - center))
    rw [hev.1, hev.2.1, hev.2.2]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, c₀, c₁, c₂]
    dsimp only [nodes]; rw [regularGrid2D_val a b ha hb, hcent]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : h⁻¹ * ((a : ℝ) / 32 - (ia.1 : ℝ) / 32) = ((a : ℝ) - ia.1) * Real.sqrt 2 := by
      rw [← hh_inv]; ring
    have h2 : h⁻¹ * ((b : ℝ) / 32 - (ja.1 : ℝ) / 32) = ((b : ℝ) - ja.1) * Real.sqrt 2 := by
      rw [← hh_inv]; ring
    rw [h1, h2]; ring
  have hmem00 : p00 ∈ τ := Finset.mem_insert_self p00 _
  have hmem10 : p10 ∈ τ := Finset.mem_insert_of_mem (Finset.mem_insert_self p10 _)
  have hmem01 : p01 ∈ τ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p01))
  set w00 := w ⟨p00, hmem00⟩; set w10 := w ⟨p10, hmem10⟩; set w01 := w ⟨p01, hmem01⟩
  have hw00 : w00 = c₀ - Real.sqrt 2 * c₁ - Real.sqrt 2 * c₂ := by
    rw [show w00 = _ from hw_at a0 b0 (by omega) (by omega) hmem00, ← ha0_eq, ← hb0_eq]; ring
  have hw10 : w10 = c₀ - Real.sqrt 2 * c₂ := by
    rw [show w10 = _ from hw_at (a0 + 1) b0 (by omega) (by omega) hmem10]
    simp only [Nat.cast_add, Nat.cast_one]; rw [ha0_eq, ← hb0_eq]; ring
  have hw01 : w01 = c₀ - Real.sqrt 2 * c₁ := by
    rw [show w01 = _ from hw_at a0 (b0 + 1) (by omega) (by omega) hmem01]
    simp only [Nat.cast_add, Nat.cast_one]; rw [← ha0_eq, hb0_eq]; ring
  have hw_sq_ge : w00 ^ 2 + w10 ^ 2 + w01 ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y : τ ↦ (w y) ^ 2)
      (Finset.subset_univ ({⟨p00, hmem00⟩, ⟨p10, hmem10⟩, ⟨p01, hmem01⟩} : Finset τ))
      fun _ _ _ ↦ sq_nonneg _
    have hne01' : (⟨p00, hmem00⟩ : τ) ≠ ⟨p10, hmem10⟩ := fun h ↦ hne01 (congrArg Subtype.val h)
    have hne02' : (⟨p00, hmem00⟩ : τ) ≠ ⟨p01, hmem01⟩ := fun h ↦ hne02 (congrArg Subtype.val h)
    have hne12' : (⟨p10, hmem10⟩ : τ) ≠ ⟨p01, hmem01⟩ := fun h ↦ hne12 (congrArg Subtype.val h)
    rw [Finset.sum_insert (by simp [hne01', hne02']),
      Finset.sum_insert (by simp [hne12']), Finset.sum_singleton, ← add_assoc] at hle
    exact hle
  have hc1_sq : c₁ ^ 2 ≤ w00 ^ 2 + w10 ^ 2 := by
    have h2 : 2 * c₁ ^ 2 = (w10 - w00) ^ 2 := by
      rw [show w10 - w00 = Real.sqrt 2 * c₁ by linarith only [hw00, hw10], mul_pow,
        Real.sq_sqrt (by norm_num)]
    nlinarith only [h2, sq_nonneg (w10 + w00)]
  have hc2_sq : c₂ ^ 2 ≤ w00 ^ 2 + w01 ^ 2 := by
    have h2 : 2 * c₂ ^ 2 = (w01 - w00) ^ 2 := by
      rw [show w01 - w00 = Real.sqrt 2 * c₂ by linarith only [hw00, hw01], mul_pow,
        Real.sq_sqrt (by norm_num)]
    nlinarith only [h2, sq_nonneg (w01 + w00)]
  have hc0_sq : c₀ ^ 2 ≤ 3 * (w10 ^ 2 + w01 ^ 2 + w00 ^ 2) := by
    rw [show c₀ = w10 + w01 - w00 by linarith only [hw00, hw10, hw01]]
    nlinarith only [sq_nonneg (w10 - w01), sq_nonneg (w10 + w00), sq_nonneg (w01 + w00)]
  have hsq_bound : ((1 / 5 : ℝ) * ‖v‖) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [mul_pow, hv_sq]
    linarith only [hw_sq_ge, hc0_sq, hc1_sq, hc2_sq, sq_nonneg w00, sq_nonneg w10, sq_nonneg w01]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg w)).mp hsq_bound

/-! ### 4. Intended-Domain 2D Joint Witness Theorems -/

private lemma witness_pos_geom :
    let nodes := regularGrid2D 5
    let h := Metric.fillDistance (Set.range nodes) unitSquare2D
    let ω : ℝ → ℝ := fun r ↦ wendlandW2 (1 / 4) (max r 0)
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2 - 5 / 128, 1 / 2 - 5 / 128]
    let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    0 < diagCurve x₀ ∧ diagCurve z₀ = 0 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), diagCurve z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖) ∧
      ‖x₀ - z₀‖ = (5 / 2 : ℝ) * h ∧
      (x₀ 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧ x₀ 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) ∧
      (∃ iJump : Fin (33 * 33),
        ‖nodes iJump - x₀‖ < 4 * h ∧
        0 < shiftedWeight ω h (nodes iJump) x₀ ∧
        diagCurve (nodes iJump) < 0) := by
  intro nodes h ω x₀ z₀
  have hh_pos : 0 < h := by rw [show h = Real.sqrt 2 / 64 from regularGrid2D_five_h]; positivity
  obtain ⟨hz₀_mem, hz₀_min⟩ := diagCurve_closest_on_diag (x₀ := x₀) (z₀ := z₀)
    (by simp [z₀]; norm_num) (by simp [x₀, z₀])
  let iJump : Fin (33 * 33) := finProdFinEquiv (⟨17, by omega⟩, ⟨16, by omega⟩)
  have hj_lt : ‖nodes iJump - x₀‖ < 4 * h := by
    convert regularGrid2D_node_dist_lt_4h 17 16 (by omega) (by omega) (-5 / 128) (by norm_num)
      using 2
    ext k; fin_cases k <;> simp [nodes, iJump, x₀] <;> norm_num
  exact ⟨by rw [diagCurve_def]; simp [x₀]; norm_num, hz₀_mem, hz₀_min,
    norm_diag_step_eq_five_halves_h (by simp [x₀, z₀]; norm_num) (by simp [x₀, z₀]; norm_num),
    by simp [x₀]; norm_num, ⟨iJump, hj_lt, shiftedWeight_witness_pos hh_pos hj_lt,
      diagCurve_grid_neg 17 16 (by omega) (by omega) (by omega)⟩⟩

/-- Positive-side 2D intended-domain joint witness on `unitSquare2D` with `regularGrid2D 5`,
`wendlandW2 (1 / 4)`, `diagCurve`, and quadratic jump functions `f₁(x, y) = 1 + x^2`,
`f₂(x, y) = x^2` at `x₀ = (1/2 - 5/128, 1/2 - 5/128)`. Verifies that `x₀` lies strictly inside
the diffusion zone `(2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖ < 4 * h` (`eps₀ = 1 / 4`), that an
opposite-side node enters `Metric.ball x₀ (4 * h)` with strictly positive kernel weight, and that
`wenoPiecewiseErrorBound` holds via `wenoShepardInterp_piecewise_error_of_dist_gt_two_h`. -/
theorem intendedDomainWitness2D :
    let nodes := regularGrid2D 5
    let h := Metric.fillDistance (Set.range nodes) unitSquare2D
    let ω : ℝ → ℝ := fun r ↦ wendlandW2 (1 / 4) (max r 0)
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + (p 0) ^ 2
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2 - 5 / 128, 1 / 2 - 5 / 128]
    let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    0 < diagCurve x₀ ∧ diagCurve z₀ = 0 ∧
      (2 + 2 * (1 / 4 : ℝ)) * h ≤ ‖x₀ - z₀‖ ∧ ‖x₀ - z₀‖ < 4 * h ∧
      (∃ iJump : Fin (33 * 33), ‖nodes iJump - x₀‖ < 4 * h ∧
        0 < shiftedWeight ω h (nodes iJump) x₀ ∧ diagCurve (nodes iJump) < 0) ∧
      wenoPiecewiseErrorBound diagCurve f₁ f₂ ω nodes 4 h (19 / 262144) (1 / Real.sqrt 2)
        2 2 1 (h ^ 2) 4 (1 / 2600) (5 / 4) x₀ := by
  dsimp only
  obtain ⟨hx₀_pos, hz₀_mem, hz₀_min, hdist_eq, hx₀_bounds, hJump⟩ := witness_pos_geom
  dsimp only at hx₀_pos hz₀_mem hz₀_min hdist_eq hx₀_bounds hJump
  set nodes := regularGrid2D 5
  set h := Metric.fillDistance (Set.range nodes) unitSquare2D
  set ω : ℝ → ℝ := fun r ↦ wendlandW2 (1 / 4) (max r 0)
  set f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + (p 0) ^ 2
  set f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0) ^ 2
  set x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2 - 5 / 128, 1 / 2 - 5 / 128]
  set z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  have hh_val : h = Real.sqrt 2 / 64 := regularGrid2D_five_h
  have hh_pos : 0 < h := by rw [hh_val]; positivity
  obtain ⟨hω_val, hω_nn, hω_anti, hω_supp⟩ := witness_kernel_props
  obtain ⟨hm₁_le, hM_γ⟩ := diagCurve_fderiv_ge_and_hessian
  obtain ⟨hf₁_cd, hf₁_M₂, hf₁_lip_Icc⟩ := quad_const_add_sq_props 1
  refine ⟨hx₀_pos, hz₀_mem, by linarith, by linarith, hJump, ?_⟩
  exact wenoShepardInterp_piecewise_error_of_dist_gt_two_h bounded_unitSquare2D diagCurve f₁ f₂
    contDiff_diagCurve ω nodes (regularGrid2D_injective 5) (c := 4) (h := h) (eps₀ := 1 / 4)
    (C₀ := 19 / 262144) (q₀ := 1 / Real.sqrt 2) (L₁ := 2) (M₂ := 2) (m₁ := 1) (M_γ := 0)
    (c_eps := 1) (eps := h ^ 2) (t := 4) (I_min := 1 / 2600) (M_jump := 5 / 4)
    (by norm_num) rfl hh_pos (by norm_num) (by norm_num) (by norm_num) (by positivity)
    regularGrid2D_five_q0 hω_nn hω_anti hω_supp (le_of_eq hω_val.symm)
    hz₀_mem hz₀_min hx₀_pos (by linarith) (by norm_num) (hm₁_le z₀) hM_γ (by norm_num)
    (regularGrid2D_unitSquare_normal_ball (hdist_eq.trans (by rw [hh_val])) hx₀_bounds)
    hf₁_cd.contDiffOn (fun y _ ↦ hf₁_M₂ y) (by norm_num)
    (fun y hy _ ↦ hf₁_lip_Icc x₀ y (by simp [x₀]; norm_num)
      (ball_4h_coord0_mem_Icc hx₀_bounds.1 hy))
    (by norm_num) (by norm_num) regularGrid2D_witness_pos_stencil
    (by norm_num) (sq_pos_of_pos hh_pos) (by linarith)

/-- Symmetric negative-side 2D intended-domain joint witness on `unitSquare2D` with
`regularGrid2D 5`, `wendlandW2 (1 / 4)`, `diagCurve`, and quadratic jump functions
`f₁(x, y) = 1 + x^2`, `f₂(x, y) = x^2` at `x₀ = (1/2 + 5/128, 1/2 + 5/128)`. Verifies that `x₀`
lies strictly inside the negative-side diffusion zone `(2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖ < 4 * h`
(`eps₀ = 1 / 4`), that a nonnegative-side node enters `Metric.ball x₀ (4 * h)` with strictly
positive kernel weight, and that `wenoPiecewiseErrorBound` holds via
`wenoShepardInterp_piecewise_error_neg_of_dist_gt_two_h`. -/
theorem intendedDomainWitness2D_neg :
    let nodes := regularGrid2D 5
    let h := Metric.fillDistance (Set.range nodes) unitSquare2D
    let ω : ℝ → ℝ := fun r ↦ wendlandW2 (1 / 4) (max r 0)
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + (p 0) ^ 2
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2 + 5 / 128, 1 / 2 + 5 / 128]
    let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    diagCurve x₀ < 0 ∧ diagCurve z₀ = 0 ∧
      (2 + 2 * (1 / 4 : ℝ)) * h ≤ ‖x₀ - z₀‖ ∧ ‖x₀ - z₀‖ < 4 * h ∧
      (∃ iJump : Fin (33 * 33), ‖nodes iJump - x₀‖ < 4 * h ∧
        0 < shiftedWeight ω h (nodes iJump) x₀ ∧ 0 ≤ diagCurve (nodes iJump)) ∧
      wenoPiecewiseErrorBound diagCurve f₁ f₂ ω nodes 4 h (19 / 262144) (1 / Real.sqrt 2)
        2 2 1 (h ^ 2) 4 (1 / 2600) (5 / 4) x₀ := by
  intro nodes h ω f₁ f₂ x₀ z₀
  have hh_val : h = Real.sqrt 2 / 64 := regularGrid2D_five_h
  have hh_pos : 0 < h := by rw [hh_val]; positivity
  obtain ⟨hω_val, hω_nn, hω_anti, hω_supp⟩ := witness_kernel_props
  obtain ⟨hz₀_mem, hz₀_min⟩ := diagCurve_closest_on_diag (x₀ := x₀) (z₀ := z₀)
    (by simp [z₀]; norm_num) (by simp [x₀, z₀])
  obtain ⟨hm₁_le, hM_γ⟩ := diagCurve_fderiv_ge_and_hessian
  have hf₂_eq : f₂ = fun p ↦ (0 : ℝ) + (p 0) ^ 2 := by ext p; simp [f₂]
  obtain ⟨hf₂_cd, hf₂_M₂, hf₂_lip_Icc⟩ := quad_const_add_sq_props 0
  rw [← hf₂_eq] at hf₂_cd hf₂_M₂ hf₂_lip_Icc
  have hx₀_neg : diagCurve x₀ < 0 := by rw [diagCurve_def]; simp [x₀]; norm_num
  have hdist_eq : ‖x₀ - z₀‖ = (5 / 2 : ℝ) * h :=
    norm_diag_step_eq_five_halves_h (by simp [x₀, z₀]; norm_num) (by simp [x₀, z₀]; norm_num)
  have hx₀_bounds : x₀ 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧ x₀ 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    simp [x₀]; norm_num
  obtain ⟨⟨iJump, hj_lt, hj_nn⟩, h_jump⟩ := regularGrid2D_witness_neg_stencil
  refine ⟨hx₀_neg, hz₀_mem, by linarith, by linarith,
    ⟨iJump, hj_lt, shiftedWeight_witness_pos hh_pos hj_lt, hj_nn⟩, ?_⟩
  exact wenoShepardInterp_piecewise_error_neg_of_dist_gt_two_h bounded_unitSquare2D diagCurve f₁
    f₂ contDiff_diagCurve ω nodes (regularGrid2D_injective 5) (c := 4) (h := h) (eps₀ := 1 / 4)
    (C₀ := 19 / 262144) (q₀ := 1 / Real.sqrt 2) (L₂ := 2) (M₂ := 2) (m₁ := 1) (M_γ := 0)
    (c_eps := 1) (eps := h ^ 2) (t := 4) (I_min := 1 / 2600) (M_jump := 5 / 4)
    (by norm_num) rfl hh_pos (by norm_num) (by norm_num) (by norm_num) (by positivity)
    regularGrid2D_five_q0 hω_nn hω_anti hω_supp (le_of_eq hω_val.symm)
    hz₀_mem hz₀_min hx₀_neg (by linarith) (by norm_num) (hm₁_le z₀) hM_γ (by norm_num)
    (regularGrid2D_unitSquare_normal_ball (hdist_eq.trans (by rw [hh_val])) hx₀_bounds)
    hf₂_cd.contDiffOn (fun y _ ↦ hf₂_M₂ y) (by norm_num)
    (fun y hy _ ↦ hf₂_lip_Icc x₀ y ⟨by linarith [hx₀_bounds.1.1], by linarith [hx₀_bounds.1.2]⟩
      (ball_4h_coord0_mem_Icc hx₀_bounds.1 hy))
    (by norm_num) (by norm_num) h_jump (by norm_num) (sq_pos_of_pos hh_pos) (by linarith)

/-- Positive-side 2D unisolvent jump-stencil witness on `unitSquare2D` with `regularGrid2D 5`,
`wendlandW2 (1 / 4)`, `diagCurve`, and quadratic jump functions `f₁(x, y) = 30 + x^2`,
`f₂(x, y) = x^2` at `x₀ = (1/2 - 5/128, 1/2 - 5/128)`. Instantiates
`wenoShepardInterp_piecewise_error_of_unisolvent_jump` directly on the canonical linear polynomial
basis `RadialBasis.euclideanPolyBasis 2 1` using explicit unit right-triangle smooth sub-stencils
with uniform singular-value coercivity bound `σ₀ = 1 / 5`. -/
theorem intendedDomainWitness2D_unisolvent :
    let B := RadialBasis.euclideanPolyBasis 2 1
    let nodes := regularGrid2D 5
    let h := Metric.fillDistance (Set.range nodes) unitSquare2D
    let ω : ℝ → ℝ := fun r ↦ wendlandW2 (1 / 4) (max r 0)
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 30 + (p 0) ^ 2
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2 - 5 / 128, 1 / 2 - 5 / 128]
    let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    let I_min :=
      (30 : ℝ) / (2 * (1 + Shepard.lebesgueBound B 4 (1 / 5)) * (1 + 4 / (1 / Real.sqrt 2)) ^ 2)
    0 < diagCurve x₀ ∧ diagCurve z₀ = 0 ∧
      (2 + 2 * (1 / 4 : ℝ)) * h ≤ ‖x₀ - z₀‖ ∧ ‖x₀ - z₀‖ < 4 * h ∧
      (∃ iJump : Fin (33 * 33), ‖nodes iJump - x₀‖ < 4 * h ∧
        0 < shiftedWeight ω h (nodes iJump) x₀ ∧ diagCurve (nodes iJump) < 0) ∧
      wenoPiecewiseErrorBound diagCurve f₁ f₂ ω nodes 4 h (19 / 262144) (1 / Real.sqrt 2)
        2 2 1 (h ^ 2) 4 I_min 31 x₀ := by
  dsimp only
  obtain ⟨hx₀_pos, hz₀_mem, hz₀_min, hdist_eq, hx₀_bounds, hJump⟩ := witness_pos_geom
  dsimp only at hx₀_pos hz₀_mem hz₀_min hdist_eq hx₀_bounds hJump
  set B := RadialBasis.euclideanPolyBasis 2 1
  set nodes := regularGrid2D 5
  set h := Metric.fillDistance (Set.range nodes) unitSquare2D
  set ω : ℝ → ℝ := fun r ↦ wendlandW2 (1 / 4) (max r 0)
  set f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 30 + (p 0) ^ 2
  set f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0) ^ 2
  set x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2 - 5 / 128, 1 / 2 - 5 / 128]
  set z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  have hh_val : h = Real.sqrt 2 / 64 := regularGrid2D_five_h
  have hh_pos : 0 < h := by rw [hh_val]; positivity
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨hω_val, hω_nn, hω_anti, hω_supp⟩ := witness_kernel_props
  obtain ⟨hm₁_le, hM_γ⟩ := diagCurve_fderiv_ge_and_hessian
  obtain ⟨hf₁_cd, hf₁_M₂, hf₁_lip_Icc⟩ := quad_const_add_sq_props 30
  refine ⟨hx₀_pos, hz₀_mem, by linarith, by linarith, hJump, ?_⟩
  have hsmall : (1 + Shepard.lebesgueBound B 4 (1 / 5)) * 2 * 4 * h ≤ 30 / 2 := by
    have hleb_le : Shepard.lebesgueBound B 4 (1 / 5) ≤ 50 := lebesgueBound_poly21_four_le
    have hleb_nn : 0 ≤ Shepard.lebesgueBound B 4 (1 / 5) :=
      Shepard.lebesgueBound_nonneg B 4 (by norm_num)
    have h8h : 2 * 4 * h ≤ 1 / 4 := by rw [hh_val]; linarith
    nlinarith only [hleb_le, hleb_nn, h8h, hh_pos]
  have h_unisolvent : ∀ i : Fin (33 * 33), ‖nodes i - x₀‖ ≤ 4 * h → diagCurve (nodes i) < 0 →
      (∃ τ : Finset (EuclideanSpace ℝ (Fin 2)),
        τ ⊆ stencil nodes (4 * h) i ∧
        τ.card = (2 + 1).choose 1 ∧
        (1 / 5 : ℝ) ≤ (Shepard.scaledVandermonde B (nodes i) h τ).toEuclideanLin.singularValues
          ((2 + 1).choose 1 - 1) ∧
        (∀ z ∈ τ, 0 ≤ diagCurve z) ∧
        (∀ z ∈ τ, |f₁ z - f₁ (nodes i)| ≤ 2 * (4 * h))) ∧
      (30 : ℝ) ≤ |f₁ (nodes i) - f₂ (nodes i)| ∧ |f₁ x₀ - f₂ (nodes i)| ≤ 31 := by
    intro i hi hneg
    obtain ⟨ia, ja, hi_idx, hia_lo, -, hja_lo, -, heq33⟩ := regularGrid2D_pos_jump_coords hi hneg
    refine ⟨?_, by dsimp [f₁, f₂]; norm_num, ?_⟩
    · let a0 := ia.1 - 1; let b0 := ja.1 - 1
      let τ : Finset (EuclideanSpace ℝ (Fin 2)) :=
        {nodes (finProdFinEquiv (⟨a0, by omega⟩, ⟨b0, by omega⟩)),
          nodes (finProdFinEquiv (⟨a0 + 1, by omega⟩, ⟨b0, by omega⟩)),
          nodes (finProdFinEquiv (⟨a0, by omega⟩, ⟨b0 + 1, by omega⟩))}
      obtain ⟨hcard, hsv⟩ := scaledVandermonde_unit_triangle_minSV ia ja (by omega) (by omega)
      have hsub : τ ⊆ stencil nodes (4 * h) i := by
        intro z hz; rw [hi_idx]; simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;>
          exact grid_stencil_4h_unit_step _ _ ia.1 ja.1 _ _ ia.isLt ja.isLt
            (by omega) (by omega) (by omega) (by omega)
      have hnn : ∀ z ∈ τ, 0 ≤ diagCurve z := by
        intro z hz; simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact diagCurve_grid_nonneg a0 b0 (by omega) (by omega) (by omega)
        · exact diagCurve_grid_nonneg (a0 + 1) b0 (by omega) (by omega) (by omega)
        · exact diagCurve_grid_nonneg a0 (b0 + 1) (by omega) (by omega) (by omega)
      refine ⟨τ, hsub, hcard, by simpa [hi_idx] using hsv, hnn, fun z hz ↦ ?_⟩
      obtain ⟨j, hj_dist, rfl⟩ := (mem_stencil_iff nodes (4 * h) i z).mp (hsub hz)
      have hlip := hf₁_lip_Icc (nodes i) (nodes j)
        (regularGrid2D_mem_unitSquare 5 i).1 (regularGrid2D_mem_unitSquare 5 j).1
      linarith
    · have hi_mem := (regularGrid2D_mem_unitSquare 5 i).1
      have hx0_sq : (x₀ 0) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by simp [x₀]; constructor <;> norm_num
      have hi_sq : ((nodes i) 0) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sq_nonneg _, by nlinarith only [hi_mem.1, hi_mem.2]⟩
      dsimp [f₁, f₂]; rw [abs_le]; constructor <;> linarith [hx0_sq.1, hx0_sq.2, hi_sq.1, hi_sq.2]
  exact wenoShepardInterp_piecewise_error_of_unisolvent_jump B bounded_unitSquare2D
    diagCurve f₁ f₂ contDiff_diagCurve ω nodes (regularGrid2D_injective 5) (c := 4) (h := h)
    (eps₀ := 1 / 4) (C₀ := 19 / 262144) (q₀ := 1 / Real.sqrt 2) (L₁ := 2) (M₂ := 2) (m₁ := 1)
    (M_γ := 0) (σ₀ := 1 / 5) (M₁ := 2) (Δ := 30) (M_jump := 31) (c_eps := 1) (eps := h ^ 2)
    (t := 4) (by norm_num) rfl hh_pos (by norm_num) (by norm_num) (by norm_num) (by positivity)
    regularGrid2D_five_q0 hω_nn hω_anti hω_supp (le_of_eq hω_val.symm)
    hz₀_mem hz₀_min hx₀_pos (by linarith) (by norm_num) (hm₁_le z₀) hM_γ (by norm_num)
    (regularGrid2D_unitSquare_normal_ball (hdist_eq.trans (by rw [hh_val])) hx₀_bounds)
    hf₁_cd.contDiffOn (fun y _ ↦ hf₁_M₂ y) (by norm_num)
    (fun y hy _ ↦ hf₁_lip_Icc x₀ y (by simp [x₀]; norm_num)
      (ball_4h_coord0_mem_Icc hx₀_bounds.1 hy))
    (by norm_num) (by norm_num) (by norm_num) hsmall h_unisolvent
    (by norm_num) (sq_pos_of_pos hh_pos) (by linarith)

private lemma hasDerivAt_mul_abs (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * |x|) (2 * |s|) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hmul : HasDerivAt (fun x : ℝ ↦ x * (-x)) (1 * (-s) + s * (-1)) s :=
      (hasDerivAt_id s).mul (hasDerivAt_id s).neg
    have hmul' : HasDerivAt (fun x : ℝ ↦ x * (-x)) (2 * |s|) s := by
      convert hmul using 1
      rw [abs_of_neg hs]; ring
    refine hmul'.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hs] with x hx
    rw [abs_of_neg hx]
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hEq : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * |0 + t| - 0 * |0|)) = fun t ↦ |t| := by
      ext t
      by_cases ht : t = 0
      · simp [ht]
      · simp [smul_eq_mul, inv_mul_cancel_left₀ ht]
    rw [hEq]
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * s + s * 1) s :=
      (hasDerivAt_id s).mul (hasDerivAt_id s)
    have hmul' : HasDerivAt (fun x : ℝ ↦ x * x) (2 * |s|) s := by
      convert hmul using 1
      rw [abs_of_pos hs]; ring
    refine hmul'.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with x hx
    rw [abs_of_pos hx]

private lemma uniqueDiffOn_unitSquare_diagPos :
    UniqueDiffOn ℝ {z ∈ unitSquare2D | 0 ≤ diagCurve z} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z ∈ unitSquare2D | 0 ≤ diagCurve z}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
    have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
    have hx0 := hx.1.1; have hx1 := hx.1.2; have hxd : 0 ≤ 1 - x 0 - x 1 := hx.2
    have hy0 := hy.1.1; have hy1 := hy.1.2; have hyd : 0 ≤ 1 - y 0 - y 1 := hy.2
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · rw [h0]; nlinarith [hx0.1, hy0.1]
    · rw [h0]; nlinarith [hx0.2, hy0.2]
    · rw [h1]; nlinarith [hx1.1, hy1.1]
    · rw [h1]; nlinarith [hx1.2, hy1.2]
    · change 0 ≤ 1 - (a • x + b • y) 0 - (a • x + b • y) 1
      rw [h0, h1]
      nlinarith [hxd, hyd]
  have hS_int : (interior S).Nonempty := by
    let p0 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 1 / 4]
    have hball : Metric.ball p0 (1 / 8) ⊆ S := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h0 : |z 0 - p0 0| < 1 / 8 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - p0) 0) hz
      have h1 : |z 1 - p0 1| < 1 / 8 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - p0) 1) hz
      obtain ⟨h0l, h0u⟩ := abs_lt.mp h0
      obtain ⟨h1l, h1u⟩ := abs_lt.mp h1
      simp only [p0, Matrix.cons_val_zero, Matrix.cons_val_one] at h0l h0u h1l h1u
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
      rw [diagCurve_def]
      linarith
    exact ⟨p0, (Metric.isOpen_ball.subset_interior_iff.mpr hball)
      (Metric.mem_ball_self (by norm_num))⟩
  exact uniqueDiffOn_convex hS_conv hS_int

private lemma c1_not_c2_branch_props :
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + (p 0 - 7 / 16) * |p 0 - 7 / 16|
    ContDiff ℝ 1 f₁ ∧
      (¬ ContDiffOn ℝ 2 f₁ {z ∈ unitSquare2D | 0 ≤ diagCurve z}) ∧
      (∀ y ∈ {z ∈ unitSquare2D | 0 ≤ diagCurve z},
        ‖fderivWithin ℝ f₁ {z ∈ unitSquare2D | 0 ≤ diagCurve z} y‖ ≤ 2) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), x 0 ∈ Set.Icc (0 : ℝ) 1 → y 0 ∈ Set.Icc (0 : ℝ) 1 →
        |f₁ y - f₁ x| ≤ 2 * ‖y - x‖) := by
  let φ : ℝ → ℝ := fun s ↦ s * |s|
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + (p 0 - 7 / 16) * |p 0 - 7 / 16|
  have hφ_diff : Differentiable ℝ φ := fun s ↦ (hasDerivAt_mul_abs s).differentiableAt
  have hφ_deriv : deriv φ = fun s ↦ 2 * |s| := funext fun s ↦ (hasDerivAt_mul_abs s).deriv
  have hφ_cd : ContDiff ℝ 1 φ :=
    contDiff_one_iff_deriv.mpr ⟨hφ_diff, hφ_deriv ▸ (continuous_const.mul continuous_abs)⟩
  have hf₁_eq : f₁ = fun p ↦ 1 + φ (coordCLM2 0 p - 7 / 16) := rfl
  have hf₁_cd : ContDiff ℝ 1 f₁ := by
    rw [hf₁_eq]
    exact contDiff_const.add (hφ_cd.comp ((coordCLM2 0).contDiff.sub contDiff_const))
  have hf₁_fd : ∀ p : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ f₁ p = (2 * |p 0 - 7 / 16|) • coordCLM2 0 := fun p ↦ by
    have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 - 7 / 16) (coordCLM2 0) p :=
      (coordCLM2 0).hasFDerivAt.sub_const (7 / 16)
    have hcomp := (hasDerivAt_mul_abs (p 0 - 7 / 16)).comp_hasFDerivAt p hlin
    exact (hcomp.const_add 1).fderiv
  have hcoord_norm : ‖coordCLM2 0‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [coordCLM2, one_mul] using PiLp.norm_apply_le v 0
  refine ⟨hf₁_cd, ?_, ?_, ?_⟩
  · intro h2
    let p0 : EuclideanSpace ℝ (Fin 2) := !₂[7 / 16, 7 / 16]
    have hball_sub : Metric.ball p0 (1 / 32) ⊆ {z ∈ unitSquare2D | 0 ≤ diagCurve z} := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h0 : |z 0 - p0 0| < 1 / 32 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - p0) 0) hz
      have h1 : |z 1 - p0 1| < 1 / 32 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - p0) 1) hz
      obtain ⟨h0l, h0u⟩ := abs_lt.mp h0
      obtain ⟨h1l, h1u⟩ := abs_lt.mp h1
      simp only [p0, Matrix.cons_val_zero, Matrix.cons_val_one] at h0l h0u h1l h1u
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
      rw [diagCurve_def]; linarith
    have h2_at : ContDiffAt ℝ 2 f₁ p0 := (h2.mono hball_sub).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ f₁) p0 := h2_at.fderiv_right (by norm_num)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f₁) p0 := hfd_cd.differentiableAt one_ne_zero
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    have hline_diff : DifferentiableAt ℝ (fun t : ℝ ↦ p0 + t • e₀) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add p0).differentiableAt
    have h0_eq : p0 + (0 : ℝ) • e₀ = p0 := by simp
    have hfd_diff0 : DifferentiableAt ℝ (fderiv ℝ f₁) (p0 + (0 : ℝ) • e₀) := by
      rw [h0_eq]; exact hfd_diff
    have hcomp_diff : DifferentiableAt ℝ (fun t : ℝ ↦ fderiv ℝ f₁ (p0 + t • e₀) e₀) 0 :=
      (hfd_diff0.comp 0 hline_diff).clm_apply (differentiableAt_const e₀)
    have hfun_eq : (fun t : ℝ ↦ fderiv ℝ f₁ (p0 + t • e₀) e₀) = fun t : ℝ ↦ 2 * |t| := by
      ext t
      rw [hf₁_fd]
      simp only [smul_apply, smul_eq_mul, coordCLM2, PiLp.proj_apply,
        PiLp.add_apply, PiLp.smul_apply, p0, e₀, Matrix.cons_val_zero]
      ring_nf
    rw [hfun_eq] at hcomp_diff
    have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have h := hcomp_diff.const_mul (1 / 2 : ℝ)
      have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (2 * |t|)) = abs := by ext t; ring
      rwa [heq] at h
    exact not_differentiableAt_abs_zero habs_diff
  · intro y hy
    rw [hf₁_cd.differentiable one_ne_zero y |>.fderivWithin (uniqueDiffOn_unitSquare_diagPos y hy),
      hf₁_fd y, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hy0 : |y 0 - 7 / 16| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hy.1.1.1, hy.1.1.2]
    calc 2 * |y 0 - 7 / 16| * ‖coordCLM2 0‖
        ≤ 2 * 1 * 1 := by gcongr
      _ = 2 := by norm_num
  · intro x y hx hy
    let ψ : ℝ → ℝ := fun u ↦ 1 + φ (u - 7 / 16)
    have hψ_hasDeriv : ∀ u : ℝ, HasDerivAt ψ (2 * |u - 7 / 16|) u := fun u ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ v - 7 / 16) 1 u := (hasDerivAt_id u).sub_const _
      have h2 := ((hasDerivAt_mul_abs (u - 7 / 16)).comp u h1).const_add 1
      simpa [ψ, mul_one] using h2
    have hψ_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ ψ u :=
      fun u _ ↦ (hψ_hasDeriv u).differentiableAt
    have hψ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖deriv ψ u‖ ≤ 2 := by
      intro u hu
      have hu_abs : |u - 7 / 16| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
      rw [(hψ_hasDeriv u).deriv, Real.norm_of_nonneg (by positivity)]
      linarith
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hψ_diff hψ_deriv hx hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have h0_le : |y 0 - x 0| ≤ ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
    exact hmv.trans (mul_le_mul_of_nonneg_left h0_le (by norm_num))

/-- Positive-side 2D intended-domain joint witness for the $C^1 \setminus C^2$ piecewise-smooth
branch functions `f₁(x, y) = 1 + (x - 7/16)|x - 7/16|`, `f₂(x, y) = (x - 7/16)|x - 7/16|` on
`unitSquare2D` with `regularGrid2D 5`, `wendlandW2 (1 / 4)`, and `diagCurve` at
`x₀ = (1/2 - 5/128, 1/2 - 5/128)`. Verifies global $C^1$ regularity, genuine failure of $C^2$
regularity on `{z ∈ unitSquare2D | 0 ≤ diagCurve z}`, diffusion-zone geometry with an active
negative-side node inside `Metric.ball x₀ (4 * h)`, and `wenoPiecewiseErrorLinearBoundC1` via
`wenoShepardInterp_piecewise_error_c1_linear_of_dist_gt_two_h`. -/
theorem intendedDomainWitness2D_c1 :
    let nodes := regularGrid2D 5
    let h := Metric.fillDistance (Set.range nodes) unitSquare2D
    let ω : ℝ → ℝ := fun r ↦ wendlandW2 (1 / 4) (max r 0)
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + (p 0 - 7 / 16) * |p 0 - 7 / 16|
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0 - 7 / 16) * |p 0 - 7 / 16|
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2 - 5 / 128, 1 / 2 - 5 / 128]
    let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    ContDiff ℝ 1 f₁ ∧
      ContDiffOn ℝ 1 f₁ (closure {z ∈ unitSquare2D | 0 ≤ diagCurve z}) ∧
      ¬ ContDiffOn ℝ 2 f₁ {z ∈ unitSquare2D | 0 ≤ diagCurve z} ∧
      0 < diagCurve x₀ ∧ diagCurve z₀ = 0 ∧
      (2 + 2 * (1 / 4 : ℝ)) * h ≤ ‖x₀ - z₀‖ ∧ ‖x₀ - z₀‖ < 4 * h ∧
      (∃ iJump : Fin (33 * 33), ‖nodes iJump - x₀‖ < 4 * h ∧
        0 < shiftedWeight ω h (nodes iJump) x₀ ∧ diagCurve (nodes iJump) < 0) ∧
      wenoPiecewiseErrorLinearBoundC1 diagCurve f₁ f₂ ω nodes 4 h (19 / 262144) (1 / Real.sqrt 2)
        2 1 (h ^ 2) 4 (1 / 2600) 2 x₀ := by
  dsimp only
  obtain ⟨hx₀_pos, hz₀_mem, hz₀_min, hdist_eq, hx₀_bounds, hJump⟩ := witness_pos_geom
  dsimp only at hx₀_pos hz₀_mem hz₀_min hdist_eq hx₀_bounds hJump
  set nodes := regularGrid2D 5
  set h := Metric.fillDistance (Set.range nodes) unitSquare2D
  set ω : ℝ → ℝ := fun r ↦ wendlandW2 (1 / 4) (max r 0)
  set f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + (p 0 - 7 / 16) * |p 0 - 7 / 16|
  set f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0 - 7 / 16) * |p 0 - 7 / 16|
  set x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2 - 5 / 128, 1 / 2 - 5 / 128]
  set z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  have hh_val : h = Real.sqrt 2 / 64 := regularGrid2D_five_h
  have hh_pos : 0 < h := by rw [hh_val]; positivity
  have hh_le : h ≤ 1 := by
    have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [hh_val]; linarith
  obtain ⟨hω_val, hω_nn, hω_anti, hω_supp⟩ := witness_kernel_props
  obtain ⟨hm₁_le, hM_γ⟩ := diagCurve_fderiv_ge_and_hessian
  obtain ⟨hf₁_cd, hf₁_not_c2, hf₁_df, hf₁_lip_Icc⟩ := c1_not_c2_branch_props
  have h_jump : ∀ i : Fin (33 * 33), ‖nodes i - x₀‖ ≤ 4 * h → diagCurve (nodes i) < 0 →
      (1 / 2600 : ℝ) ≤ smoothnessIndicator nodes (4 * h)
        (piecewiseJumpFunc diagCurve f₁ f₂) i ∧ |f₁ x₀ - f₂ (nodes i)| ≤ 2 := by
    intro i hi hneg
    obtain ⟨ia, ja, hi_idx, hia_lo, -, hja_lo, -, heq33⟩ := regularGrid2D_pos_jump_coords hi hneg
    refine ⟨?_, ?_⟩
    · rw [hi_idx]
      exact regularGrid2D_diag_cell_jump_indicator (fun u ↦ (u - 7 / 16) * |u - 7 / 16|)
        ia ja (ia.1 - 1) (ja.1 - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hi0 := (regularGrid2D_mem_unitSquare 5 i).1
      have hi_abs : |((nodes i 0 - 7 / 16) * |nodes i 0 - 7 / 16|)| ≤ 1 / 2 := by
        have h1 : |nodes i 0 - 7 / 16| ≤ 9 / 16 := by
          rw [abs_le]; constructor <;> linarith [hi0.1, hi0.2]
        rw [abs_mul, abs_abs]
        nlinarith [abs_nonneg (nodes i 0 - 7 / 16)]
      have hx0_abs : |((x₀ 0 - 7 / 16) * |x₀ 0 - 7 / 16|)| ≤ 1 / 2 := by
        have h1 : |x₀ 0 - 7 / 16| ≤ 9 / 16 := by
          simp [x₀, abs_le]; constructor <;> norm_num
        rw [abs_mul, abs_abs]
        nlinarith [abs_nonneg (x₀ 0 - 7 / 16)]
      have hf_eq : f₁ x₀ - f₂ (nodes i) = 1 + (x₀ 0 - 7 / 16) * |x₀ 0 - 7 / 16| -
          (nodes i 0 - 7 / 16) * |nodes i 0 - 7 / 16| := rfl
      rw [hf_eq, abs_le]
      obtain ⟨hl1, hu1⟩ := abs_le.mp hx0_abs
      obtain ⟨hl2, hu2⟩ := abs_le.mp hi_abs
      constructor <;> linarith
  refine ⟨hf₁_cd, hf₁_cd.contDiffOn, hf₁_not_c2, hx₀_pos, hz₀_mem, by linarith, by linarith,
    hJump, ?_⟩
  exact wenoShepardInterp_piecewise_error_c1_linear_of_dist_gt_two_h bounded_unitSquare2D
    diagCurve f₁ f₂ contDiff_diagCurve ω nodes (regularGrid2D_injective 5) (c := 4) (h := h)
    (eps₀ := 1 / 4) (C₀ := 19 / 262144) (q₀ := 1 / Real.sqrt 2) (L₁ := 2) (m₁ := 1) (M_γ := 0)
    (c_eps := 1) (eps := h ^ 2) (t := 4) (I_min := 1 / 2600) (M_jump := 2)
    (by norm_num) rfl hh_pos hh_le (by norm_num) (by norm_num) (by norm_num) (by positivity)
    regularGrid2D_five_q0 hω_nn hω_anti hω_supp (le_of_eq hω_val.symm)
    hz₀_mem hz₀_min hx₀_pos (by linarith) (by norm_num) (hm₁_le z₀) hM_γ (by norm_num)
    (regularGrid2D_unitSquare_normal_ball (hdist_eq.trans (by rw [hh_val])) hx₀_bounds)
    hf₁_cd.contDiffOn hf₁_df
    (fun y hy _ ↦ hf₁_lip_Icc x₀ y (by simp [x₀]; norm_num)
      (ball_4h_coord0_mem_Icc hx₀_bounds.1 hy))
    (by norm_num) (by norm_num) h_jump (by norm_num) (sq_pos_of_pos hh_pos) (by linarith)

end JointWitnesses2D

end Papers.arxiv_2412_02286
