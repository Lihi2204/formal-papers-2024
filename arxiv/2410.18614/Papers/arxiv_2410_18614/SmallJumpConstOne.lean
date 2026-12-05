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

public import Papers.arxiv_2410_18614.SmallJumpDensity

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Annulus Vector Decomposition (Lemma 2.4) and Reference Small-Jump Lower Bound (Lemma 2.5a)

Vector-sum annulus decomposition (**Lemma 2.4**) and the super-exponential lower
bound $C_0 e^{-\delta_0(\|z\|+2)\log(\|z\|+2)} \le q_1(z)$ when $\kappa \equiv 1$
(**Lemma 2.5** lower half) for Haojie Hou and Xicheng Zhang, *"Heat kernel
estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with standard Lean
axioms.

## Main declarations

* **Lemma 2.4**: `exists_sum_annulus_vectors`
* **Lemma 2.5 lower bound**: `smallJumpDensity_const_one_lowerBound`

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2: **Lemma 2.4** and **Lemma 2.5** (`\label{Goal1}`, lower bound).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform Nat NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

section SmallJumpBounds

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-! ### Lemma 2.4: Annulus Vector Decomposition -/

/-- **Lemma 2.4**: For any $d \ge 1$, integer $n \ge 2$, and
$u \in \mathbb{R}^d$ with $\|u\| \le n$, there exist $u_1, \dots, u_n \in \mathbb{R}^d$ such that
$\frac{1}{3} \le \|u_i\| \le 1$ for all $i$ and $\sum_{i=1}^n u_i = u$. -/
theorem exists_sum_annulus_vectors (hd : 1 ≤ d) {n : ℕ} (hn : 2 ≤ n) :
    ∀ {u : Ed}, ‖u‖ ≤ (n : ℝ) →
      ∃ y : Fin n → Ed, (∀ i : Fin n, (1 / 3 : ℝ) ≤ ‖y i‖ ∧ ‖y i‖ ≤ 1) ∧ ∑ i : Fin n, y i = u := by
  have : NeZero d := ⟨by omega⟩
  let e0 : Ed := EuclideanSpace.single (0 : Fin d) 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  refine Nat.le_induction ?_ ?_ n hn
  · -- Base case n = 2
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      let a : Ed := (1 / 2 : ℝ) • e0
      let b : Ed := -((1 / 2 : ℝ) • e0)
      refine ⟨Fin.cons a (fun _ : Fin 1 ↦ b), ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun _ ↦ ?_) i
        · simp only [Fin.cons_zero, a, norm_smul, Real.norm_eq_abs, he0, mul_one]
          norm_num
        · simp only [Fin.cons_succ, b, norm_neg, norm_smul, Real.norm_eq_abs, he0, mul_one]
          norm_num
      · simp [Fin.sum_univ_succ, a, b]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
      let ubar : Ed := ‖u‖⁻¹ • u
      have hubar_norm : ‖ubar‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
      rcases le_or_gt ‖u‖ (2 / 3 : ℝ) with hle | hgt
      · let a : Ed := (-(1 / 3 : ℝ)) • ubar
        let b : Ed := (‖u‖ + 1 / 3) • ubar
        refine ⟨Fin.cons a (fun _ : Fin 1 ↦ b), ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun _ ↦ ?_) i
          · simp only [Fin.cons_zero, a, norm_smul, Real.norm_eq_abs, hubar_norm, mul_one]
            norm_num
          · simp only [Fin.cons_succ, b, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith : 0 < ‖u‖ + 1 / 3), hubar_norm, mul_one]
            exact ⟨by linarith, by linarith⟩
        · rw [Fin.sum_univ_two]
          simp only [Fin.cons_zero, Fin.cons_one, a, b, ← add_smul]
          have h1 : (-(1 / 3 : ℝ) + (‖u‖ + 1 / 3)) = ‖u‖ := by ring
          rw [h1]
          dsimp [ubar]
          rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      · let a : Ed := (1 / 2 : ℝ) • u
        refine ⟨fun _ : Fin 2 ↦ a, fun _ ↦ ?_, ?_⟩
        · dsimp [a]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact ⟨by linarith, by push_cast at hu; linarith⟩
        · simp only [Fin.sum_univ_two, a, ← add_smul]
          norm_num
  · -- Inductive step m → m + 1 (with 2 ≤ m)
    intro m hm ih u hu
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    by_cases hu0 : u = 0
    · subst hu0
      have hneg_le : ‖-e0‖ ≤ (m : ℝ) := by rw [norm_neg, he0]; linarith
      obtain ⟨y', hy'_norm, hy'_sum⟩ := ih hneg_le
      refine ⟨Fin.cons e0 y', ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero, he0]; norm_num
        · simpa only [Fin.cons_succ] using hy'_norm j
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, hy'_sum, add_neg_cancel]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
      let ubar : Ed := ‖u‖⁻¹ • u
      have hubar_norm : ‖ubar‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
      have hu_eq : ‖u‖ • ubar = u := by
        dsimp [ubar]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      have hdiff_le : ‖u - ubar‖ ≤ (m : ℝ) := by
        have hsub : u - ubar = (‖u‖ - 1) • ubar := by
          rw [sub_smul, one_smul, hu_eq]
        rw [hsub, norm_smul, Real.norm_eq_abs, hubar_norm, mul_one, abs_le]
        push_cast at hu
        exact ⟨by linarith, by linarith⟩
      obtain ⟨y', hy'_norm, hy'_sum⟩ := ih hdiff_le
      refine ⟨Fin.cons ubar y', ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero, hubar_norm]; norm_num
        · simpa only [Fin.cons_succ] using hy'_norm j
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, hy'_sum, add_sub_cancel]

/-! ### Shifted Sub-Ball Inside the Annulus $\{1/3 < \|w\| \le 1\}$ (`L965`) -/

private lemma exists_ball_subset_annulus (u₀ : Ed) (hu₀1 : (1 / 3 : ℝ) ≤ ‖u₀‖)
    (hu₀2 : ‖u₀‖ ≤ 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4) :
    ∃ c : Ed, Metric.ball c (r / 2) ⊆
      {w : Ed | ‖w - u₀‖ ≤ r ∧ (1 / 3 : ℝ) < ‖w‖ ∧ ‖w‖ ≤ 1} := by
  have hu_pos : 0 < ‖u₀‖ := lt_of_lt_of_le (by norm_num) hu₀1
  let dir : Ed := ‖u₀‖⁻¹ • u₀
  have hdir : ‖dir‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have hu_dir : ‖u₀‖ • dir = u₀ := by
    dsimp [dir]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
  rcases le_or_gt ‖u₀‖ (2 / 3 : ℝ) with hle | hgt
  · let c : Ed := (‖u₀‖ + r / 2) • dir
    have hc_norm : ‖c‖ = ‖u₀‖ + r / 2 := by
      dsimp [c]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hdir, mul_one]
    have hc_sub : ‖c - u₀‖ = r / 2 := by
      have h1 : c - u₀ = (r / 2) • dir := by
        dsimp [c]; rw [add_smul, hu_dir, add_sub_cancel_left]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr0), hdir, mul_one]
    refine ⟨c, fun w hw ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_sub : ‖w - u₀‖ ≤ r := by
      calc ‖w - u₀‖ = ‖(w - c) + (c - u₀)‖ := by congr 1; abel
        _ ≤ ‖w - c‖ + ‖c - u₀‖ := norm_add_le _ _
        _ ≤ r / 2 + r / 2 := by linarith
        _ = r := add_halves r
    have hw_gt : (1 / 3 : ℝ) < ‖w‖ := by
      have htri : ‖c‖ ≤ ‖c - w‖ + ‖w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (c - w) w
      rw [norm_sub_rev] at htri
      linarith
    have hw_le : ‖w‖ ≤ 1 := by
      have htri : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - c) c
      linarith
    exact ⟨hw_sub, hw_gt, hw_le⟩
  · let c : Ed := (‖u₀‖ - r / 2) • dir
    have hc_pos : 0 < ‖u₀‖ - r / 2 := by linarith
    have hc_norm : ‖c‖ = ‖u₀‖ - r / 2 := by
      dsimp [c]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hdir, mul_one]
    have hc_sub : ‖c - u₀‖ = r / 2 := by
      have h1 : c - u₀ = (-(r / 2)) • dir := by
        dsimp [c]; rw [sub_smul, hu_dir, sub_sub_cancel_left, ← neg_smul]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr0), hdir, mul_one]
    refine ⟨c, fun w hw ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_sub : ‖w - u₀‖ ≤ r := by
      calc ‖w - u₀‖ = ‖(w - c) + (c - u₀)‖ := by congr 1; abel
        _ ≤ ‖w - c‖ + ‖c - u₀‖ := norm_add_le _ _
        _ ≤ r / 2 + r / 2 := by linarith
        _ = r := add_halves r
    have hw_gt : (1 / 3 : ℝ) < ‖w‖ := by
      have htri : ‖c‖ ≤ ‖c - w‖ + ‖w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (c - w) w
      rw [norm_sub_rev] at htri
      linarith
    have hw_le : ‖w‖ ≤ 1 := by
      have htri : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - c) c
      linarith
    exact ⟨hw_sub, hw_gt, hw_le⟩

/-! ### Lemma 2.5 Lower Bound (`\label{Goal1}` Lower Half) -/

/-- **Lemma 2.5 Lower Bound**: When $\kappa \equiv 1$, there exist constants
$C_0, \delta_0 > 0$ depending only on $d, \alpha$ such that
$C_0 \exp(-\delta_0 (\|z\| + 2) \log(\|z\| + 2)) \le q_1(z)$ for all $z \in \mathbb{R}^{2d}$. -/
theorem smallJumpDensity_const_one_lowerBound (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C₀ δ₀ : ℝ, 0 < C₀ ∧ 0 < δ₀ ∧ ∀ z : PhaseSpace d,
      C₀ * Real.exp (-δ₀ * (‖z‖ + 2) * Real.log (‖z‖ + 2)) ≤
        smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1 z := by
  have : NeZero d := ⟨by omega⟩
  let h1_ker := isStableLikeKernel_const_one hd
  set ν₀ : Measure Ed := smallJumpMeasure0 α (fun _ : Ed ↦ (1 : ℝ)) with hν₀_def
  set ν₀₀ : Measure Ed := ν₀.restrict (closedBall (0 : Ed) (1 / 3)) with hν₀₀_def
  set ν₀₁ : Measure Ed := ν₀.restrict {x : Ed | (1 / 3 : ℝ) < ‖x‖} with hν₀₁_def
  have hr₀ : (0 : ℝ) < 1 / 3 := by norm_num
  have hr₀1 : (1 / 3 : ℝ) ≤ 1 := by norm_num
  have hL0 := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 h1_ker
  have hL00 : IsLevyMeasure ν₀₀ := by
    rw [hν₀₀_def, hν₀_def]
    exact ⟨le_antisymm ((Measure.restrict_apply_le _ _).trans hL0.1.le) bot_le,
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hL0.2⟩
  have hfin01 : IsFiniteMeasure ν₀₁ :=
    ⟨lt_of_le_of_lt
      (by rw [hν₀₁_def, hν₀_def, Measure.restrict_apply_univ, smallJumpMeasure0_def]
          exact Measure.restrict_apply_le _ _)
      (measure_norm_gt_lt_top_of_isLevyMeasure
        (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 h1_ker) hr₀)⟩
  -- Continuity and origin positivity of q_1^{(0)} = kineticHeatKernel ν₀₀ 1
  have hq0_pos : 0 < kineticHeatKernel ν₀₀ 1 0 := by
    rw [hν₀₀_def, hν₀_def]
    exact kineticHeatKernel_smallJump_const_one_restrict_zero_pos hd hα0 hα2 hr₀ hr₀1
  have hq0_nn : ∀ w : PhaseSpace d, 0 ≤ kineticHeatKernel ν₀₀ 1 w := by
    have hd_props := hasDensity_smallJump_restrict hd hα0 hα2 h1_ker hr₀ hr₀1 zero_lt_one
    rw [hν₀₀_def, hν₀_def]
    exact hd_props.2.1
  have hq0_cont : Continuous (kineticHeatKernel ν₀₀ 1) := by
    let F₀₀ : PhaseSpace d → ℂ := fun v ↦
      Complex.exp (-kineticFourierExponent ν₀₀ 1 ((2 * Real.pi) • v))
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (𝓕 F₀₀) := by
      refine Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun n _ ↦ ?_
      have hint_base := integrable_pow_mul_cexp_neg_kineticFourierExponent hd hα0 hα2 h1_ker
        hr₀ hr₀1 hL00 (by rw [hν₀₀_def, hν₀_def]) zero_lt_one n
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hcomp := ( hint_base.comp_smul h2pi )
      refine (hcomp.const_mul ((2 * Real.pi)⁻¹ ^ n)).congr (ae_of_all _ fun v ↦ ?_)
      dsimp only [F₀₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow]
      have hne : (2 * Real.pi : ℝ) ^ n ≠ 0 := pow_ne_zero n h2pi
      rw [inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have heq : kineticHeatKernel ν₀₀ 1 = fun x ↦ Complex.reCLM (𝓕 F₀₀ x) := by
      rw [kineticHeatKernel_eq_re_fourier]
    rw [heq]
    exact Complex.reCLM.continuous.comp hF_smooth.continuous
  -- Extract cube half-width δ ∈ (0, 1/4] on which q_1^{(0)} ≥ q_1^{(0)}(0) / 2
  set c_low : ℝ := kineticHeatKernel ν₀₀ 1 0 / 2 with hc_low_def
  have hc_low_pos : 0 < c_low := by rw [hc_low_def]; linarith
  have hnhds : {w : PhaseSpace d | c_low < kineticHeatKernel ν₀₀ 1 w} ∈ 𝓝 (0 : PhaseSpace d) :=
    (isOpen_lt continuous_const hq0_cont).mem_nhds
      (by change c_low < kineticHeatKernel ν₀₀ 1 0; rw [hc_low_def]; linarith)
  obtain ⟨δ_raw, hδ_raw_pos, hδ_raw⟩ := Metric.mem_nhds_iff.1 hnhds
  set δ : ℝ := min (δ_raw / 4) (1 / 4) with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact lt_min (by linarith) (by norm_num)
  have hδ_le_qtr : δ ≤ 1 / 4 := by rw [hδ_def]; exact min_le_right _ _
  have hq0_on_cube : ∀ w ∈ phaseCube δ (0 : PhaseSpace d), c_low ≤ kineticHeatKernel ν₀₀ 1 w := by
    intro w hw
    have hw_le := norm_le_sqrt_two_mul_of_mem_phaseCube_zero hδ_pos.le hw
    have hw_lt : ‖w‖ < δ_raw := by
      have h4 : δ ≤ δ_raw / 4 := by rw [hδ_def]; exact min_le_left _ _
      have hrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      calc ‖w‖ ≤ Real.sqrt 2 * δ := hw_le
        _ ≤ 2 * (δ_raw / 4) := mul_le_mul hrt2 h4 hδ_pos.le zero_le_two
        _ < δ_raw := by linarith only [hδ_raw_pos]
    have hmem : w ∈ ball (0 : PhaseSpace d) δ_raw := by
      simpa [Metric.mem_ball, dist_zero_right] using hw_lt
    exact (hδ_raw hmem).le
  -- Lower bound ν₀₁ ≥ volume on {w | 1/3 < ‖w‖ ∧ ‖w‖ ≤ 1}, and positivity of lam₁ = ν₀₁.real univ
  have hν01_ge_vol : ∀ {B : Set Ed}, MeasurableSet B →
      B ⊆ {w : Ed | (1 / 3 : ℝ) < ‖w‖ ∧ ‖w‖ ≤ 1} → volume B ≤ ν₀₁ B := by
    intro B hB hB_sub
    have hcb : B ⊆ closedBall (0 : Ed) 1 := fun w hw ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hB_sub hw).2
    have hann : B ⊆ {w : Ed | (1 / 3 : ℝ) < ‖w‖} := fun w hw ↦ (hB_sub hw).1
    rw [hν₀₁_def, hν₀_def, Measure.restrict_apply hB, inter_eq_left.2 hann,
      smallJumpMeasure0_def, Measure.restrict_apply hB, inter_eq_left.2 hcb,
      stableLikeLevyMeasure_def, withDensity_apply _ hB]
    calc volume B
        = ∫⁻ _w in B, (1 : ℝ≥0∞) := by rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ w in B, ENNReal.ofReal
            (if w = 0 then 0 else (1 : ℝ) * ‖w‖ ^ (-(d + α : ℝ))) := by
          refine setLIntegral_mono' hB fun w hw ↦ ?_
          obtain ⟨hw1, hw2⟩ := hB_sub hw
          have hw_pos : 0 < ‖w‖ := lt_trans hr₀ hw1
          have hw_ne : w ≠ 0 := norm_pos_iff.1 hw_pos
          simp only [hw_ne, ↓reduceIte, one_mul, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw_pos hw2 (by linarith))
  set lam₁ : ℝ := ν₀₁.real univ with hlam₁_def
  have hlam₁_pos : 0 < lam₁ := by
    let e0 : Ed := EuclideanSpace.single (0 : Fin d) 1
    let B₀ := ball ((2 / 3 : ℝ) • e0) (1 / 6 : ℝ)
    have hB₀_sub : B₀ ⊆ {w : Ed | (1 / 3 : ℝ) < ‖w‖ ∧ ‖w‖ ≤ 1} := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have h23 : ‖(2 / 3 : ℝ) • e0‖ = 2 / 3 := by rw [norm_smul, he0]; norm_num
      have htri1 : ‖(2 / 3 : ℝ) • e0‖ ≤ ‖(2 / 3 : ℝ) • e0 - w‖ + ‖w‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((2 / 3 : ℝ) • e0 - w) w
      have htri2 : ‖w‖ ≤ ‖w - (2 / 3 : ℝ) • e0‖ + ‖(2 / 3 : ℝ) • e0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - (2 / 3 : ℝ) • e0) ((2 / 3 : ℝ) • e0)
      rw [norm_sub_rev] at htri1
      exact ⟨by linarith, by linarith⟩
    have hpos_B₀ : 0 < ν₀₁ B₀ :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume _ (by norm_num))
        (hν01_ge_vol measurableSet_ball hB₀_sub)
    have hpos_univ : 0 < ν₀₁ univ := lt_of_lt_of_le hpos_B₀ (measure_mono (subset_univ _))
    rw [hlam₁_def, measureReal_def]
    exact ENNReal.toReal_pos hpos_univ.ne' (measure_ne_top ν₀₁ univ)
  -- Constants for the final bound
  set V_d : ℝ := volume.real (ball (0 : Ed) 1) with hVd_def
  have hVd_pos : 0 < V_d := by
    rw [hVd_def, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  set B_const : ℝ := (δ / 2) ^ (d + 1) * V_d with hBc_def
  have hBc_pos : 0 < B_const := by rw [hBc_def]; positivity
  set B₀ : ℝ := min B_const 1 with hB₀_def
  have hB₀_pos : 0 < B₀ := by rw [hB₀_def]; exact lt_min hBc_pos zero_lt_one
  have hB₀_le1 : B₀ ≤ 1 := by rw [hB₀_def]; exact min_le_right _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set δ₀ : ℝ := 4 * (-Real.log B₀) / Real.log 2 + 12 * ((d : ℝ) + 2) + 1 with hδ₀_def
  have hδ₀_pos : 0 < δ₀ := by
    have hlogB₀_nonpos : Real.log B₀ ≤ 0 := Real.log_nonpos hB₀_pos.le hB₀_le1
    rw [hδ₀_def]
    have h1 : 0 ≤ 4 * (-Real.log B₀) / Real.log 2 :=
      div_nonneg (by linarith) hlog2_pos.le
    linarith
  set C₀ : ℝ := c_low * Real.exp (-lam₁) with hC₀_def
  have hC₀_pos : 0 < C₀ := by rw [hC₀_def]; positivity
  refine ⟨C₀, δ₀, hC₀_pos, hδ₀_pos, fun z ↦ ?_⟩
  -- Step 1: q_1(z) ≥ c_low * P(Z_1^{(0,1)} ∈ Q_δ(z))
  obtain ⟨hint_split, hsplit_eq⟩ :=
    smallJumpDensity_eq_expect_split_radius_const_one hd hα0 hα2 hr₀ hr₀1 z
  change Integrable (fun ω ↦ kineticHeatKernel ν₀₀ 1
      (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1)) (smallJumpPrmLaw ν₀₁) at hint_split
  change smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1 z =
      ∫ ω, kineticHeatKernel ν₀₀ 1
        (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) ∂smallJumpPrmLaw ν₀₁ at hsplit_eq
  let Ev : Set (Measure (ℝ × Ed)) :=
    {ω | kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube δ z}
  have hEv_meas : MeasurableSet Ev :=
    (measurableSet_phaseCube δ z).preimage (measurable_kineticPath_prmFiniteJumpPath zero_le_one)
  have hq1_ge_prob : c_low * (smallJumpPrmLaw ν₀₁).real Ev ≤
      smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1 z := by
    rw [hsplit_eq]
    calc c_low * (smallJumpPrmLaw ν₀₁).real Ev
        = ∫ _ω in Ev, c_low ∂smallJumpPrmLaw ν₀₁ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in Ev, kineticHeatKernel ν₀₀ 1
            (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) ∂smallJumpPrmLaw ν₀₁ := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hint_split.integrableOn hEv_meas fun ω hω ↦
              hq0_on_cube _ ((mem_phaseCube_iff_sub_mem_zero δ z _).1 hω)
      _ ≤ ∫ ω, kineticHeatKernel ν₀₀ 1
            (z - kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) ∂smallJumpPrmLaw ν₀₁ :=
          setIntegral_le_integral hint_split (ae_of_all _ fun _ ↦ hq0_nn _)
  -- Step 2: Lower bound P(Ev) by the (m = n + n)-th term of lintegral_kineticPath_prmFiniteJumpPath
  let n : ℕ := 2 * ⌊‖z‖⌋₊ + 2
  let m : ℕ := n + n
  have hn_ge2 : 2 ≤ n := by omega
  have hm_ne0 : m ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_eq_2n : (m : ℝ) = 2 * (n : ℝ) := by dsimp [m]; push_cast; ring
  have h2z_le_n : 2 * ‖z‖ ≤ (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one ‖z‖
    dsimp [n]; push_cast; linarith
  have hx_le_n : ‖phasePos z‖ ≤ (n : ℝ) :=
    (norm_phasePos_le z).trans (by linarith [norm_nonneg z])
  have hvx_le_n : ‖phaseVel z - phasePos z‖ ≤ (n : ℝ) := by
    calc ‖phaseVel z - phasePos z‖
        ≤ ‖phaseVel z‖ + ‖phasePos z‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ‖z‖ := add_le_add (norm_phaseVel_le z) (norm_phasePos_le z)
      _ ≤ (n : ℝ) := by linarith
  obtain ⟨u1, hu1_norm, hu1_sum⟩ := exists_sum_annulus_vectors hd hn_ge2 hx_le_n
  obtain ⟨u2, hu2_norm, hu2_sum⟩ := exists_sum_annulus_vectors hd hn_ge2 hvx_le_n
  let u_all : Fin (n + n) → Ed := Fin.append u1 u2
  have hu_all_norm : ∀ k : Fin (n + n), (1 / 3 : ℝ) ≤ ‖u_all k‖ ∧ ‖u_all k‖ ≤ 1 := by
    intro k
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := Fin.addCases (m := n) (n := n)
      (motive := fun k ↦ (∃ i, k = Fin.castAdd n i) ∨ (∃ i, k = Fin.natAdd n i))
      (fun i ↦ Or.inl ⟨i, rfl⟩) (fun i ↦ Or.inr ⟨i, rfl⟩) k
    · dsimp only [u_all]; rw [Fin.append_left]; exact hu1_norm i
    · dsimp only [u_all]; rw [Fin.append_right]; exact hu2_norm i
  let r_ball : ℝ := δ / (2 * (n : ℝ))
  have hr_ball_pos : 0 < r_ball := by dsimp [r_ball]; positivity
  have hr_ball_le : r_ball ≤ 1 / 4 := by
    dsimp [r_ball]
    rw [div_le_iff₀ (by positivity)]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    linarith [hδ_le_qtr]
  choose c_ball hc_ball using fun k : Fin (n + n) ↦
    exists_ball_subset_annulus (u_all k) (hu_all_norm k).1 (hu_all_norm k).2 hr_ball_pos hr_ball_le
  let ε_n : ℝ := δ / (4 * (n : ℝ))
  have hε_pos : 0 < ε_n := by dsimp [ε_n]; positivity
  have hε_le1 : ε_n ≤ 1 := by
    dsimp [ε_n]
    rw [div_le_iff₀ (by positivity)]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    linarith [hδ_le_qtr]
  have hhalf_r : r_ball / 2 = ε_n := by dsimp [r_ball, ε_n]; ring
  let Is : Fin (n + n) → Set ℝ :=
    Fin.append (fun _ : Fin n ↦ Icc (1 - ε_n) 1) (fun _ : Fin n ↦ Icc 0 ε_n)
  let By : Fin (n + n) → Set Ed := fun k ↦ ball (c_ball k) ε_n
  -- Inclusion: for s ∈ univ.pi Is and y ∈ univ.pi By, phaseVec (∑ s_k y_k) (∑ y_k) ∈ phaseCube δ z
  have hcube_mem : ∀ s ∈ (univ : Set (Fin (n + n))).pi Is,
      ∀ y ∈ (univ : Set (Fin (n + n))).pi By,
      phaseVec (∑ k : Fin (n + n), s k • y k) (∑ k : Fin (n + n), y k) ∈ phaseCube δ z := by
    intro s hs y hy
    have hy_prop : ∀ k : Fin (n + n), ‖y k - u_all k‖ ≤ r_ball ∧ ‖y k‖ ≤ 1 := fun k ↦ by
      have hmem : y k ∈ ball (c_ball k) (r_ball / 2) := by
        rw [hhalf_r]; exact hy k (mem_univ k)
      exact ⟨(hc_ball k hmem).1, (hc_ball k hmem).2.2⟩
    rw [mem_phaseCube, phasePos_phaseVec, phaseVel_phaseVec]
    refine ⟨?_, ?_⟩
    · -- Position sum bound
      have hsum_s : (∑ k : Fin (n + n), s k • y k) - phasePos z =
          (∑ i : Fin n, (s (Fin.castAdd n i) • y (Fin.castAdd n i) - u1 i)) +
            ∑ i : Fin n, s (Fin.natAdd n i) • y (Fin.natAdd n i) := by
        rw [Fin.sum_univ_add (f := fun k : Fin (n + n) ↦ s k • y k),
          ← hu1_sum, Finset.sum_sub_distrib]
        abel
      rw [norm_sub_rev, hsum_s]
      have hfirst : ‖∑ i : Fin n, (s (Fin.castAdd n i) • y (Fin.castAdd n i) - u1 i)‖ ≤
          3 * δ / 4 := by
        calc ‖∑ i : Fin n, (s (Fin.castAdd n i) • y (Fin.castAdd n i) - u1 i)‖
            ≤ ∑ i : Fin n, ‖s (Fin.castAdd n i) • y (Fin.castAdd n i) - u1 i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin n, (3 * δ / (4 * (n : ℝ))) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              let k : Fin (n + n) := Fin.castAdd n i
              have hsk : s k ∈ Icc (1 - ε_n) 1 := by
                have h := hs k (mem_univ k)
                dsimp only [Is, k] at h; rwa [Fin.append_left] at h
              have hu_eq : u1 i = u_all k := by dsimp only [u_all, k]; rw [Fin.append_left]
              rw [hu_eq]
              have hsplit_v : s k • y k - u_all k = (s k - 1) • y k + (y k - u_all k) := by
                rw [sub_smul, one_smul]; abel
              rw [hsplit_v]
              calc ‖(s k - 1) • y k + (y k - u_all k)‖
                  ≤ ‖(s k - 1) • y k‖ + ‖y k - u_all k‖ := norm_add_le _ _
                _ = |s k - 1| * ‖y k‖ + ‖y k - u_all k‖ := by rw [norm_smul, Real.norm_eq_abs]
                _ ≤ ε_n * 1 + r_ball := by
                    refine add_le_add (mul_le_mul ?_ (hy_prop k).2 (norm_nonneg _) hε_pos.le)
                      (hy_prop k).1
                    rw [abs_le]; exact ⟨by linarith [hsk.1], by linarith [hsk.2]⟩
                _ = 3 * δ / (4 * (n : ℝ)) := by dsimp [ε_n, r_ball]; ring
          _ = 3 * δ / 4 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_pos.ne']
      have hsecond : ‖∑ i : Fin n, s (Fin.natAdd n i) • y (Fin.natAdd n i)‖ ≤ δ / 4 := by
        calc ‖∑ i : Fin n, s (Fin.natAdd n i) • y (Fin.natAdd n i)‖
            ≤ ∑ i : Fin n, ‖s (Fin.natAdd n i) • y (Fin.natAdd n i)‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin n, ε_n := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              let k : Fin (n + n) := Fin.natAdd n i
              have hsk : s k ∈ Icc 0 ε_n := by
                have h := hs k (mem_univ k)
                dsimp only [Is, k] at h; rwa [Fin.append_right] at h
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsk.1]
              exact (mul_le_mul hsk.2 (hy_prop k).2 (norm_nonneg _) hε_pos.le).trans_eq (mul_one _)
          _ = δ / 4 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε_n]
              field_simp [hn_pos.ne']
      exact (norm_add_le _ _).trans (by linarith)
    · -- Velocity sum bound
      have hv_eq : ∑ k : Fin (n + n), u_all k = phaseVel z := by
        rw [Fin.sum_univ_add (f := u_all)]
        have h1 : (∑ i : Fin n, u_all (Fin.castAdd n i)) = ∑ i : Fin n, u1 i :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp only [u_all]; rw [Fin.append_left]
        have h2 : (∑ i : Fin n, u_all (Fin.natAdd n i)) = ∑ i : Fin n, u2 i :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp only [u_all]; rw [Fin.append_right]
        rw [h1, h2, hu1_sum, hu2_sum, add_sub_cancel]
      rw [norm_sub_rev, ← hv_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ k : Fin (n + n), (y k - u_all k)‖
          ≤ ∑ k : Fin (n + n), ‖y k - u_all k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (n + n), r_ball := Finset.sum_le_sum fun k _ ↦ (hy_prop k).1
        _ = δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r_ball]
            push_cast
            field_simp [hn_pos.ne']
            ring
  -- Evaluate product measures on univ.pi Is and univ.pi By
  let μ_prob : Measure Ed := (ENNReal.ofReal lam₁⁻¹) • ν₀₁
  have hBy_meas : ∀ k : Fin (n + n), μ_prob (By k) ≥
      ENNReal.ofReal (lam₁⁻¹ * (ε_n ^ d * V_d)) := fun k ↦ by
    have hsub_ann : By k ⊆ {w : Ed | (1 / 3 : ℝ) < ‖w‖ ∧ ‖w‖ ≤ 1} := fun w hw ↦ by
      have hw' : w ∈ ball (c_ball k) (r_ball / 2) := by rwa [hhalf_r]
      exact ⟨(hc_ball k hw').2.1, (hc_ball k hw').2.2⟩
    have hvol_ball : volume (By k) = ENNReal.ofReal (ε_n ^ d * V_d) := by
      dsimp [By]
      rw [Measure.addHaar_ball_of_pos volume (c_ball k) hε_pos, finrank_euclideanSpace_fin,
        hVd_def, measureReal_def, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    calc ENNReal.ofReal (lam₁⁻¹ * (ε_n ^ d * V_d))
        = ENNReal.ofReal lam₁⁻¹ * volume (By k) := by
          rw [hvol_ball, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal lam₁⁻¹ * ν₀₁ (By k) :=
          mul_le_mul_of_nonneg_left (hν01_ge_vol measurableSet_ball hsub_ann) zero_le
      _ = μ_prob (By k) := by simp [μ_prob]
  have hμ_cond : μ_prob = ProbabilityTheory.cond ν₀₁ univ := by
    have hne0 : ν₀₁ univ ≠ 0 := fun h0 ↦ by simp [hlam₁_def, measureReal_def, h0] at hlam₁_pos
    dsimp [μ_prob]
    rw [hlam₁_def, ProbabilityTheory.cond, Measure.restrict_univ, measureReal_def,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hne0 (measure_ne_top ν₀₁ univ)),
      ENNReal.ofReal_toReal (measure_ne_top ν₀₁ univ)]
  have : IsProbabilityMeasure μ_prob := hμ_cond ▸ cond_isProbabilityMeasure
    (fun h0 ↦ by simp [hlam₁_def, measureReal_def, h0] at hlam₁_pos)
  have hpi_By : ENNReal.ofReal ((lam₁⁻¹ * (ε_n ^ d * V_d)) ^ m) ≤
      (Measure.pi fun _ : Fin (n + n) ↦ μ_prob) ((univ : Set (Fin (n + n))).pi By) := by
    rw [Measure.pi_pi]
    calc ENNReal.ofReal ((lam₁⁻¹ * (ε_n ^ d * V_d)) ^ m)
        = ∏ _k : Fin (n + n), ENNReal.ofReal (lam₁⁻¹ * (ε_n ^ d * V_d)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            show n + n = m from rfl, ENNReal.ofReal_pow (by positivity)]
      _ ≤ ∏ k : Fin (n + n), μ_prob (By k) := by
          gcongr with k; exact hBy_meas k
  have hIs_sub : (univ : Set (Fin (n + n))).pi Is ⊆ Set.Icc (0 : Fin (n + n) → ℝ) 1 := by
    intro s hs
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := Fin.addCases (m := n) (n := n)
        (motive := fun k ↦ (∃ i, k = Fin.castAdd n i) ∨ (∃ i, k = Fin.natAdd n i))
        (fun i ↦ Or.inl ⟨i, rfl⟩) (fun i ↦ Or.inr ⟨i, rfl⟩) k
      · have h := hs (Fin.castAdd n i) (mem_univ _)
        dsimp only [Is] at h; rw [Fin.append_left] at h
        change 0 ≤ s (Fin.castAdd n i); linarith [h.1]
      · have h := hs (Fin.natAdd n i) (mem_univ _)
        dsimp only [Is] at h; rw [Fin.append_right] at h
        exact h.1
    · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := Fin.addCases (m := n) (n := n)
        (motive := fun k ↦ (∃ i, k = Fin.castAdd n i) ∨ (∃ i, k = Fin.natAdd n i))
        (fun i ↦ Or.inl ⟨i, rfl⟩) (fun i ↦ Or.inr ⟨i, rfl⟩) k
      · have h := hs (Fin.castAdd n i) (mem_univ _)
        dsimp only [Is] at h; rw [Fin.append_left] at h
        exact h.2
      · have h := hs (Fin.natAdd n i) (mem_univ _)
        dsimp only [Is] at h; rw [Fin.append_right] at h
        change s (Fin.natAdd n i) ≤ 1; linarith [h.2]
  have hIs_meas : MeasurableSet ((univ : Set (Fin (n + n))).pi Is) := by
    refine MeasurableSet.univ_pi fun k ↦ ?_
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := Fin.addCases (m := n) (n := n)
      (motive := fun k ↦ (∃ i, k = Fin.castAdd n i) ∨ (∃ i, k = Fin.natAdd n i))
      (fun i ↦ Or.inl ⟨i, rfl⟩) (fun i ↦ Or.inr ⟨i, rfl⟩) k
    · dsimp only [Is]; rw [Fin.append_left]; exact measurableSet_Icc
    · dsimp only [Is]; rw [Fin.append_right]; exact measurableSet_Icc
  have hIs_vol : (volume : Measure (Fin (n + n) → ℝ)) ((univ : Set (Fin (n + n))).pi Is) =
      ENNReal.ofReal (ε_n ^ m) := by
    rw [volume_pi, Measure.pi_pi]
    have hk_vol : ∀ k : Fin (n + n), volume (Is k) = ENNReal.ofReal ε_n := fun k ↦ by
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := Fin.addCases (m := n) (n := n)
        (motive := fun k ↦ (∃ i, k = Fin.castAdd n i) ∨ (∃ i, k = Fin.natAdd n i))
        (fun i ↦ Or.inl ⟨i, rfl⟩) (fun i ↦ Or.inr ⟨i, rfl⟩) k
      · dsimp only [Is]; rw [Fin.append_left, Real.volume_Icc]; ring_nf
      · dsimp only [Is]; rw [Fin.append_right, Real.volume_Icc, sub_zero]
    simp_rw [hk_vol]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show n + n = m from rfl, ENNReal.ofReal_pow hε_pos.le]
  -- Connect to lintegral_kineticPath_prmFiniteJumpPath
  have hlin := lintegral_kineticPath_prmFiniteJumpPath ν₀₁
    (by rwa [← hlam₁_def])
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator (measurableSet_phaseCube δ z))
  have hlhs_ev : (∫⁻ ω, (phaseCube δ z).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) ∂smallJumpPrmLaw ν₀₁) =
      smallJumpPrmLaw ν₀₁ Ev := by
    rw [← lintegral_indicator_one hEv_meas]
    refine lintegral_congr fun ω ↦ ?_
    by_cases h : ω ∈ Ev
    · have h' : kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube δ z := h
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h, Pi.one_apply]
    · have h' : kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∉ phaseCube δ z := h
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  rw [hlhs_ev] at hlin
  have hBy_mset : MeasurableSet ((univ : Set (Fin (n + n))).pi By) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_ball
  have hprob_enn : ENNReal.ofReal
      (Real.exp (-lam₁) * (B₀ / (m : ℝ) ^ (d + 2)) ^ m) ≤ smallJumpPrmLaw ν₀₁ Ev := by
    rw [hlin]
    refine le_trans ?_ (le_tsum _ (n + n))
    simp only [show n + n ≠ 0 from hm_ne0, ↓reduceIte, ← hlam₁_def]
    have hinterior : ENNReal.ofReal (ε_n ^ m) *
          ENNReal.ofReal ((lam₁⁻¹ * (ε_n ^ d * V_d)) ^ m) ≤
        ∫⁻ s in Set.Icc (0 : Fin (n + n) → ℝ) 1, ∫⁻ y : Fin (n + n) → Ed,
          (phaseCube δ z).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ_prob) := by
      calc ENNReal.ofReal (ε_n ^ m) * ENNReal.ofReal ((lam₁⁻¹ * (ε_n ^ d * V_d)) ^ m)
          = ∫⁻ _s in (univ : Set (Fin (n + n))).pi Is,
              ENNReal.ofReal ((lam₁⁻¹ * (ε_n ^ d * V_d)) ^ m) := by
            rw [setLIntegral_const, hIs_vol, mul_comm]
        _ ≤ ∫⁻ s in (univ : Set (Fin (n + n))).pi Is,
              ∫⁻ y : Fin (n + n) → Ed,
                (phaseCube δ z).indicator (fun _ ↦ (1 : ℝ≥0∞))
                  (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ_prob) := by
            refine setLIntegral_mono' hIs_meas fun s hs ↦ ?_
            calc ENNReal.ofReal ((lam₁⁻¹ * (ε_n ^ d * V_d)) ^ m)
                ≤ (Measure.pi fun _ : Fin (n + n) ↦ μ_prob)
                    ((univ : Set (Fin (n + n))).pi By) := hpi_By
              _ = ∫⁻ _y in (univ : Set (Fin (n + n))).pi By, (1 : ℝ≥0∞)
                    ∂(Measure.pi fun _ ↦ μ_prob) := by rw [setLIntegral_const, one_mul]
              _ ≤ ∫⁻ y in (univ : Set (Fin (n + n))).pi By,
                    (phaseCube δ z).indicator (fun _ ↦ (1 : ℝ≥0∞))
                      (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ_prob) := by
                    refine setLIntegral_mono' hBy_mset fun y hy ↦ ?_
                    rw [Set.indicator_of_mem (hcube_mem s hs y hy)]
              _ ≤ ∫⁻ y : Fin (n + n) → Ed,
                    (phaseCube δ z).indicator (fun _ ↦ (1 : ℝ≥0∞))
                      (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ_prob) :=
                    setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ s in Set.Icc (0 : Fin (n + n) → ℝ) 1,
              ∫⁻ y : Fin (n + n) → Ed,
                (phaseCube δ z).indicator (fun _ ↦ (1 : ℝ≥0∞))
                  (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ_prob) :=
            lintegral_mono_set hIs_sub
    change ENNReal.ofReal (Real.exp (-lam₁) * (B₀ / (m : ℝ) ^ (d + 2)) ^ m) ≤
      ENNReal.ofReal (lam₁ ^ m * Real.exp (-lam₁) / (m.factorial : ℝ)) * _
    calc ENNReal.ofReal (Real.exp (-lam₁) * (B₀ / (m : ℝ) ^ (d + 2)) ^ m)
        ≤ ENNReal.ofReal (lam₁ ^ m * Real.exp (-lam₁) / (m.factorial : ℝ)) *
            (ENNReal.ofReal (ε_n ^ m) * ENNReal.ofReal ((lam₁⁻¹ * (ε_n ^ d * V_d)) ^ m)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
          have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) :=
            Nat.cast_pos.2 (Nat.factorial_pos m)
          have hε_eq : ε_n = (δ / 2) / (m : ℝ) := by
            dsimp [ε_n]; rw [hm_eq_2n]; ring
          have hprod_eq : lam₁ ^ m * (ε_n ^ m * (lam₁⁻¹ * (ε_n ^ d * V_d)) ^ m) =
              (B_const / (m : ℝ) ^ (d + 1)) ^ m := by
            rw [hBc_def, hε_eq]
            have h1 : lam₁ * (δ / 2 / (m : ℝ) * (lam₁⁻¹ * ((δ / 2 / (m : ℝ)) ^ d * V_d))) =
                (δ / 2) ^ (d + 1) * V_d / (m : ℝ) ^ (d + 1) := by
              rw [div_pow, pow_succ, pow_succ]
              field_simp [hlam₁_pos.ne', hm_pos.ne']
            calc lam₁ ^ m * ((δ / 2 / (m : ℝ)) ^ m *
                  (lam₁⁻¹ * ((δ / 2 / (m : ℝ)) ^ d * V_d)) ^ m)
                = (lam₁ * (δ / 2 / (m : ℝ) *
                    (lam₁⁻¹ * ((δ / 2 / (m : ℝ)) ^ d * V_d)))) ^ m := by
                  rw [← mul_pow, ← mul_pow]
              _ = ((δ / 2) ^ (d + 1) * V_d / (m : ℝ) ^ (d + 1)) ^ m := by rw [h1]
          have hB₀_le_Bc : B₀ ≤ B_const := by rw [hB₀_def]; exact min_le_left _ _
          calc Real.exp (-lam₁) * (B₀ / (m : ℝ) ^ (d + 2)) ^ m
              ≤ Real.exp (-lam₁) * (B_const / (m : ℝ) ^ (d + 2)) ^ m :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity)
                    (div_le_div_of_nonneg_right hB₀_le_Bc (by positivity)) m)
                  (Real.exp_pos _).le
            _ = Real.exp (-lam₁) * ((B_const / (m : ℝ) ^ (d + 1)) ^ m / (m : ℝ) ^ m) := by
                congr 1
                rw [div_pow, div_pow, div_div, ← pow_mul, ← pow_mul, ← pow_add]
                ring_nf
            _ ≤ Real.exp (-lam₁) * ((B_const / (m : ℝ) ^ (d + 1)) ^ m / (m.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (by positivity) hfac_pos hfac)
                  (Real.exp_pos _).le
            _ = lam₁ ^ m * Real.exp (-lam₁) / (m.factorial : ℝ) *
                  (ε_n ^ m * (lam₁⁻¹ * (ε_n ^ d * V_d)) ^ m) := by
                rw [← hprod_eq]; ring
      _ ≤ ENNReal.ofReal (lam₁ ^ m * Real.exp (-lam₁) / (m.factorial : ℝ)) *
            ∫⁻ s in Set.Icc (0 : Fin (n + n) → ℝ) 1, ∫⁻ y : Fin (n + n) → Ed,
              (phaseCube δ z).indicator (fun _ ↦ (1 : ℝ≥0∞))
                (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ_prob) :=
          mul_le_mul_of_nonneg_left hinterior zero_le
  have hprob_real : Real.exp (-lam₁) * (B₀ / (m : ℝ) ^ (d + 2)) ^ m ≤
      (smallJumpPrmLaw ν₀₁).real Ev := by
    rw [measureReal_def]
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hprob_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  -- Step 3: Convert (B₀ / m^(d+2))^m ≥ exp(-δ₀ (‖z‖ + 2) log(‖z‖ + 2))
  set u : ℝ := ‖z‖ + 2 with hu_def
  have hu_ge2 : 2 ≤ u := by rw [hu_def]; linarith only [norm_nonneg z]
  have hu_pos : 0 < u := by linarith only [hu_ge2]
  have hlog_u_ge : Real.log 2 ≤ Real.log u := Real.log_le_log zero_lt_two hu_ge2
  have hlog_u_pos : 0 < Real.log u := lt_of_lt_of_le hlog2_pos hlog_u_ge
  have hm_le_4u : (m : ℝ) ≤ 4 * u := by
    have hfl : (⌊‖z‖⌋₊ : ℝ) ≤ ‖z‖ := Nat.floor_le (norm_nonneg z)
    rw [hu_def]; dsimp only [m, n]; push_cast; linarith only [hfl]
  have hm_le_u3 : (m : ℝ) ≤ u ^ 3 := by
    have h4_le : 4 ≤ u ^ 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ u ^ 2 := pow_le_pow_left₀ zero_le_two hu_ge2 2
    calc (m : ℝ) ≤ 4 * u := hm_le_4u
      _ = u * 4 := mul_comm 4 u
      _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left h4_le hu_pos.le
      _ = u ^ 3 := by ring
  have hlog_m_le : Real.log (m : ℝ) ≤ 3 * Real.log u := by
    calc Real.log (m : ℝ) ≤ Real.log (u ^ 3) := Real.log_le_log hm_pos hm_le_u3
      _ = 3 * Real.log u := by rw [Real.log_pow]; push_cast; rfl
  have hexp_pow : Real.exp (-δ₀ * u * Real.log u) ≤ (B₀ / (m : ℝ) ^ (d + 2)) ^ m := by
    have hbase_pos : 0 < B₀ / (m : ℝ) ^ (d + 2) := by positivity
    rw [← Real.rpow_natCast (B₀ / (m : ℝ) ^ (d + 2)) m, Real.rpow_def_of_pos hbase_pos,
      Real.log_div hB₀_pos.ne' (pow_ne_zero _ hm_pos.ne'), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have hlogB₀_nn : 0 ≤ -Real.log B₀ := neg_nonneg.2 (Real.log_nonpos hB₀_pos.le hB₀_le1)
    have ht1 : (m : ℝ) * (-Real.log B₀) ≤
        (4 * (-Real.log B₀) / Real.log 2) * (u * Real.log u) := by
      have hdiv : 1 ≤ Real.log u / Real.log 2 := (one_le_div hlog2_pos).2 hlog_u_ge
      calc (m : ℝ) * (-Real.log B₀)
          ≤ (4 * u) * (-Real.log B₀) := mul_le_mul_of_nonneg_right hm_le_4u hlogB₀_nn
        _ ≤ (4 * u * (-Real.log B₀)) * (Real.log u / Real.log 2) :=
            le_mul_of_one_le_right (by positivity) hdiv
        _ = (4 * (-Real.log B₀) / Real.log 2) * (u * Real.log u) := by ring
    have ht2 : (m : ℝ) * (((d + 2 : ℕ) : ℝ) * Real.log (m : ℝ)) ≤
        12 * ((d : ℝ) + 2) * (u * Real.log u) := by
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
      push_cast
      calc (m : ℝ) * (((d : ℝ) + 2) * Real.log (m : ℝ))
          = ((d : ℝ) + 2) * ((m : ℝ) * Real.log (m : ℝ)) := by ring
        _ ≤ ((d : ℝ) + 2) * ((4 * u) * (3 * Real.log u)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hm_le_4u hlog_m_le hlogm_nn (by positivity)) (by positivity)
        _ = 12 * ((d : ℝ) + 2) * (u * Real.log u) := by ring
    have hpos_ulog : 0 < u * Real.log u := mul_pos hu_pos hlog_u_pos
    rw [hδ₀_def]
    linarith only [ht1, ht2, hpos_ulog]
  calc C₀ * Real.exp (-δ₀ * (‖z‖ + 2) * Real.log (‖z‖ + 2))
      = c_low * (Real.exp (-lam₁) * Real.exp (-δ₀ * u * Real.log u)) := by
        rw [hC₀_def, ← hu_def]; ring
    _ ≤ c_low * (Real.exp (-lam₁) * (B₀ / (m : ℝ) ^ (d + 2)) ^ m) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_pow (Real.exp_pos _).le) hc_low_pos.le
    _ ≤ c_low * (smallJumpPrmLaw ν₀₁).real Ev :=
        mul_le_mul_of_nonneg_left hprob_real hc_low_pos.le
    _ ≤ smallJumpDensity α (fun _ : Ed ↦ (1 : ℝ)) 1 z := hq1_ge_prob

end SmallJumpBounds

end Papers.arxiv_2410_18614
