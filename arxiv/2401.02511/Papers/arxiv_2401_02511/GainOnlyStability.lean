module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Rafael
   Vazquez, Miroslav Krstic, "Gain Scheduling with a Neural Operator for a Transport PDE with
   Nonlinear Recirculation", arXiv:2401.02511 (v1), https://arxiv.org/abs/2401.02511. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02511.GainOnlyLyapunov

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Local Exponential Stability for the Gain-Only DeepONet Gain Scheduler

Formalizes target-system `H¹` stability (`\ref{lemma:loc_exp_stability_target_pbc}`),
exact-kernel norm equivalence (`\ref{lemma:equiv_norm_target_base_pbc}`), and the gain-only
closed-loop local exponential stabilization theorem (`\ref{theorem:loc_stability_base_exact_k}`)
of Section 8 (`\ref{sec:gain-only}`) of `arXiv:2401.02511v1`, together with the sharp all-`c > 0`
repair, the literal `∀ c > 0` small-`c` counterexample, and zero/nonzero non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2401_02511.targetNormSqPbc_le_eight_lyapVPbc`,
  `Papers.arxiv_2401_02511.lyapVPbc_le_targetNormSqPbc`
- `Papers.arxiv_2401_02511.lemma_loc_exp_stability_target_pbc`,
  `Papers.arxiv_2401_02511.lemma_equiv_norm_target_base_pbc`
- `Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k`,
  `Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k_deepONet`,
  `Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k_repaired`,
  `Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k_counterexample`,
  `Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k_nonvacuity_zero`,
  `Papers.arxiv_2401_02511.theorem_loc_stability_base_exact_k_nonvacuity_nonzero`

## Source correspondence

- `\label{lemma:loc_exp_stability_target_pbc}`: `lemma_loc_exp_stability_target_pbc`.
- `\label{lemma:equiv_norm_target_base_pbc}`: `lemma_equiv_norm_target_base_pbc`.
- `\label{theorem:loc_stability_base_exact_k}`: `theorem_loc_stability_base_exact_k`,
  `theorem_loc_stability_base_exact_k_deepONet`,
  `theorem_loc_stability_base_exact_k_repaired`,
  `theorem_loc_stability_base_exact_k_counterexample`.
-/

public section

namespace Papers.arxiv_2401_02511

open Filter MeasureTheory Metric Set Topology intervalIntegral

private lemma ii_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    IntervalIntegrable g volume 0 1 :=
  (hg.mono (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).subset).intervalIntegrable
private lemma slice_u_Ici {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : ContinuousOn (fun x ↦ g x t) (Icc (0 : ℝ) 1) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

/-! ### 3. Perturbed-Boundary Target Stability (`lemma:loc_exp_stability_target_pbc`) -/

section TargetStabilityPbc

/-- Lower equivalence `targetNormSqPbc w t ≤ 8 * lyapVPbc c w t` for `c ≥ 1`. -/
lemma targetNormSqPbc_le_eight_lyapVPbc {c : ℝ} (hc1 : 1 ≤ c) (w : ℝ → ℝ → ℝ) (t : ℝ)
    (hw : ContinuousOn (fun x ↦ w x t) (Icc (0 : ℝ) 1))
    (hwx : ContinuousOn (fun x ↦ dx w x t) (Icc (0 : ℝ) 1)) :
    targetNormSqPbc w t ≤ 8 * lyapVPbc c w t := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have h1 := (le_mul_of_one_le_left (l2Sq_nonneg _) hc1).trans
    (c_mul_l2Sq_le_two_lyapVPbc1 hc0 w t hw)
  have h2 : l2Sq (fun x ↦ dx w x t) ≤ 2 * lyapVPbc2 c w t :=
    (le_mul_of_one_le_left (l2Sq_nonneg _) hc1).trans (by
      simpa [lyapVPbc2_apply, lyapVPbc1_apply] using c_mul_l2Sq_le_two_lyapVPbc1 hc0 (dx w) t hwx)
  obtain ⟨hv1, hv2, _, _⟩ := lyapVPbc_parts_nonneg hc0 w t
  rw [targetNormSqPbc_apply, lyapVPbc_apply, lyapVPbc3_apply]; linarith

/-- Upper equivalence `lyapVPbc c w t ≤ (c * exp c / 2) * targetNormSqPbc w t` for `c ≥ 1`. -/
lemma lyapVPbc_le_targetNormSqPbc {c : ℝ} (hc1 : 1 ≤ c) (w : ℝ → ℝ → ℝ) (t : ℝ)
    (hw : ContinuousOn (fun x ↦ w x t) (Icc (0 : ℝ) 1))
    (hwx : ContinuousOn (fun x ↦ dx w x t) (Icc (0 : ℝ) 1)) :
    lyapVPbc c w t ≤ (c * Real.exp c / 2) * targetNormSqPbc w t := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have h1 : lyapVPbc1 c w t ≤ (c * Real.exp c / 2) * l2Sq (fun x ↦ w x t) := by
    rw [lyapVPbc1_apply]
    linarith [mul_le_mul_of_nonneg_left (pbc_integral_exp_sq_le_exp_l2Sq hc0 hw)
      (by positivity : 0 ≤ c / 2)]
  have h2 : lyapVPbc2 c w t ≤ (c * Real.exp c / 2) * l2Sq (fun x ↦ dx w x t) := by
    rw [lyapVPbc2_apply]
    linarith [mul_le_mul_of_nonneg_left (pbc_integral_exp_sq_le_exp_l2Sq hc0 hwx)
      (by positivity : 0 ≤ c / 2)]
  have h3 : lyapVPbc3 w t ≤ (c * Real.exp c / 2) * w 0 t ^ 2 := by
    have hce : (1 : ℝ) ≤ c * Real.exp c :=
      one_mul (1 : ℝ) ▸ mul_le_mul hc1 (Real.one_le_exp hc0) zero_le_one hc0
    rw [lyapVPbc3_apply]; nlinarith [sq_nonneg (w 0 t)]
  rw [lyapVPbc_apply, targetNormSqPbc_apply]; linarith

/-- Lemma `\ref{lemma:loc_exp_stability_target_pbc}`: local $H^1$ exponential stability of the
gain-only perturbed-boundary target system in `targetNormSqPbc` (`c ≥ 1`). -/
theorem lemma_loc_exp_stability_target_pbc {Bν c Bβ Bβν Bβx Bβxν ε : ℝ} (hBν : 0 < Bν)
    (hc1 : 1 ≤ c) (h0 : 0 ≤ Bβ) (h0ν : 0 ≤ Bβν) (h0x : 0 ≤ Bβx) (h0xν : 0 ≤ Bβxν)
    {β kHat u : ℝ → ℝ → ℝ} (hβ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β)
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHat_nu : ContinuousOn (Function.uncurry (dnu Bν kHat)) (domainRect Bν))
    (hkHat_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ kHat x η) (dnu Bν kHat x ν) (Icc (-Bν) Bν) ν)
    (hε_pos : 0 < ε) (hε_le : ε ≤ gainOnlyEpsStar c Bβ Bβν Bβx Bβxν)
    (herr : let k := backsteppingKernel β; ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| ≤ ε)
    (hsol : IsClosedLoopPlantSolution β kHat u)
    (hw0 : targetNormSqPbc (backsteppingTransform (backsteppingKernel β) u) 0 ≤
      gainOnlyPsi0 Bν c Bβ Bβν Bβx Bβxν) :
    (∀ t ∈ Ici (0 : ℝ),
      targetNormSqPbc (backsteppingTransform (backsteppingKernel β) u) t ≤
        4 * c * Real.exp c *
          targetNormSqPbc (backsteppingTransform (backsteppingKernel β) u) 0 *
          Real.exp (-(c / 2) * t)) ∧
    (∀ t ∈ Ici (0 : ℝ), |u 0 t| < Bν) := by
  have hc : 0 < c := zero_lt_one.trans_le hc1
  set w := backsteppingTransform (backsteppingKernel β) u
  have hu0_init : u 0 0 ∈ Icc (-Bν) Bν := by
    have hPsi_le : gainOnlyPsi0 Bν c Bβ Bβν Bβx Bβxν ≤ Bν ^ 2 := by
      have h1 : 2 * Real.exp (-c) / c ≤ 2 := by
        rw [div_le_iff₀ hc]; nlinarith [Real.exp_le_one_iff.mpr (by linarith : -c ≤ 0)]
      have h2 : gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν ≤ Bν ^ 2 / 16 :=
        gainOnlyR0_le_div_sixteen Bν c Bβ Bβν Bβx Bβxν
      rw [gainOnlyPsi0_def]
      nlinarith [gainOnlyR0_pos (Bβ := Bβ) (Bβν := Bβν) (Bβx := Bβx) (Bβxν := Bβxν) hBν hc]
    have hsq : |u 0 0| ^ 2 ≤ Bν ^ 2 := by
      rw [sq_abs, ← backsteppingTransform_exact_zero (backsteppingKernel β) u 0]
      rw [targetNormSqPbc_apply] at hw0
      linarith [l2Sq_nonneg (fun x ↦ w x 0), l2Sq_nonneg (fun x ↦ dx w x 0)]
    exact abs_le.mp (by nlinarith [abs_nonneg (u 0 0), hBν])
  obtain ⟨hw0_c, hwx0_c⟩ := exact_slices_x hβ.1.1 hsol le_rfl hu0_init
  have hV0_le : lyapVPbc c w 0 ≤ gainOnlyR0 Bν c Bβ Bβν Bβx Bβxν := by
    refine ((lyapVPbc_le_targetNormSqPbc hc1 w 0 hw0_c hwx0_c).trans
      (mul_le_mul_of_nonneg_left hw0 (by positivity))).trans_eq ?_
    rw [gainOnlyPsi0_def, Real.exp_neg]; field_simp
  obtain ⟨hV_dec, hu_lt⟩ := lemma_lyap_loc_estimate_pbc hBν hc1 h0 h0ν h0x h0xν hβ hkHat hkHat_nu
    hkHat_deriv hε_pos hε_le herr hsol hV0_le
  refine ⟨fun t ht ↦ ?_, hu_lt⟩
  obtain ⟨hw_t, hwx_t⟩ := exact_slices_x hβ.1.1 hsol ht (abs_le.mp (hu_lt t ht).le)
  calc targetNormSqPbc w t
      ≤ 8 * lyapVPbc c w t := targetNormSqPbc_le_eight_lyapVPbc hc1 w t hw_t hwx_t
    _ ≤ 8 * (lyapVPbc c w 0 * Real.exp (-(c / 2) * t)) :=
        mul_le_mul_of_nonneg_left (hV_dec t ht) (by norm_num)
    _ ≤ 8 * (((c * Real.exp c / 2) * targetNormSqPbc w 0) * Real.exp (-(c / 2) * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (lyapVPbc_le_targetNormSqPbc hc1 w 0 hw0_c hwx0_c) (Real.exp_pos _).le) (by norm_num)
    _ = 4 * c * Real.exp c * targetNormSqPbc w 0 * Real.exp (-(c / 2) * t) := by ring

end TargetStabilityPbc

/-! ### 4. Exact-Kernel $H^1$ Norm Equivalence (`lemma:equiv_norm_target_base_pbc`) -/

section NormEquivalencePbc

private lemma l1_sq_le_l2Sq {b : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, |b x|) ^ 2 ≤ l2Sq b := by
  have hb2 := ii_Icc (hb.fun_pow 2)
  have hb1 := ii_Icc hb.abs
  set A := ∫ x in (0 : ℝ)..1, b x ^ 2
  set B := ∫ x in (0 : ℝ)..1, |b x|
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (|b x| - B) ^ 2 :=
    intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ sq_nonneg _
  rw [intervalIntegral.integral_congr (g := fun x ↦ b x ^ 2 - 2 * B * |b x| + B ^ 2)
      (fun _ _ ↦ by rw [sub_sq, sq_abs]; ring),
    intervalIntegral.integral_add (hb2.sub (hb1.const_mul (2 * B))) intervalIntegrable_const,
    intervalIntegral.integral_sub hb2 (hb1.const_mul (2 * B)),
    intervalIntegral.integral_const_mul (μ := volume),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hnn
  rw [l2Sq_apply]; change 0 ≤ A - 2 * B * B + B ^ 2 at hnn; linarith

private lemma conv_sq_le_l2Sq {K b : ℝ → ℝ} (hK : ContinuousOn K (Icc (0 : ℝ) 1))
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) {CK : ℝ} (hCK : ∀ x ∈ Icc (0 : ℝ) 1, |K x| ≤ CK)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..x, K (x - y) * b y) ^ 2 ≤ CK ^ 2 * l2Sq b := by
  have hCK0 : 0 ≤ CK := (abs_nonneg _).trans (hCK 0 ⟨le_rfl, zero_le_one⟩)
  have h1 := abs_conv_le_integral hK hb hb.abs hCK (fun _ _ ↦ le_rfl) hx
  rw [intervalIntegral.integral_const_mul (μ := volume)] at h1
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hb.abs.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable
    (hb.abs.mono (uIcc_subset_Icc hx ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
  have hnn : 0 ≤ ∫ y in x..1, |b y| :=
    intervalIntegral.integral_nonneg (μ := volume) hx.2 fun y _ ↦ abs_nonneg (b y)
  have hint : |∫ y in (0 : ℝ)..x, K (x - y) * b y| ≤ CK * ∫ y in (0 : ℝ)..1, |b y| :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCK0)
  have hcs := l1_sq_le_l2Sq hb
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hint 2
  rw [sq_abs, mul_pow] at hsq; exact hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg CK))

private lemma l2Sq_add_conv_le {a K b : ℝ → ℝ} (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hK : ContinuousOn K (Icc (0 : ℝ) 1)) (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    {CK : ℝ} (hCK : ∀ x ∈ Icc (0 : ℝ) 1, |K x| ≤ CK) :
    l2Sq (fun x ↦ a x + ∫ y in (0 : ℝ)..x, K (x - y) * b y) ≤
      2 * l2Sq a + 2 * CK ^ 2 * l2Sq b := by
  have hlhs := (ha.add (continuousOn_conv_Icc hK hb)).congr
    (g := fun x ↦ a x + ∫ y in (0 : ℝ)..x, K (x - y) * b y) fun _ _ ↦ rfl
  have hi1 := ii_Icc ((continuousOn_const (c := (2 : ℝ))).fun_mul (ha.fun_pow 2))
  have hi2 := intervalIntegrable_const (c := 2 * CK ^ 2 * l2Sq b) (a := (0 : ℝ)) (b := 1)
    (μ := volume)
  have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (ii_Icc (hlhs.fun_pow 2))
    (hi1.add hi2) fun x hx ↦ by
      have hsq := conv_sq_le_l2Sq hK hb hCK hx
      nlinarith [sq_nonneg (a x - ∫ y in (0 : ℝ)..x, K (x - y) * b y)]
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul (μ := volume),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, ← l2Sq_apply, ← l2Sq_apply]
    at hm; exact hm

private lemma l2Sq_add_mul_conv_le {a Kx b : ℝ → ℝ} {K0 C0 Cx : ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hKx : ContinuousOn Kx (Icc (0 : ℝ) 1))
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hC0 : |K0| ≤ C0)
    (hCx : ∀ x ∈ Icc (0 : ℝ) 1, |Kx x| ≤ Cx) :
    l2Sq (fun x ↦ a x + K0 * b x + ∫ y in (0 : ℝ)..x, Kx (x - y) * b y) ≤
      4 * l2Sq a + (2 * C0 ^ 2 + 4 * Cx ^ 2) * l2Sq b := by
  have hlhs := ((ha.add (continuousOn_const.mul hb)).add (continuousOn_conv_Icc hKx hb)).congr
    (g := fun x ↦ a x + K0 * b x + ∫ y in (0 : ℝ)..x, Kx (x - y) * b y) fun _ _ ↦ rfl
  have hi1 := ii_Icc ((continuousOn_const (c := (4 : ℝ))).fun_mul (ha.fun_pow 2))
  have hi2 := ii_Icc ((continuousOn_const (c := 2 * C0 ^ 2)).fun_mul (hb.fun_pow 2))
  have hi3 := intervalIntegrable_const (c := 4 * Cx ^ 2 * l2Sq b) (a := (0 : ℝ)) (b := 1)
    (μ := volume)
  have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (ii_Icc (hlhs.fun_pow 2))
    ((hi1.add hi2).add hi3) fun x hx ↦ by
      have hsq := conv_sq_le_l2Sq hKx hb hCx hx
      have hK02 : K0 ^ 2 ≤ C0 ^ 2 := by
        rw [← sq_abs K0, ← sq_abs C0]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC0.trans (le_abs_self C0)) 2
      have hKb : (K0 * b x) ^ 2 ≤ C0 ^ 2 * b x ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hK02 (sq_nonneg _)
      set B := ∫ y in (0 : ℝ)..x, Kx (x - y) * b y
      nlinarith [sq_nonneg ((a x + B) - K0 * b x), sq_nonneg (a x - B)]
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul (μ := volume),
    intervalIntegral.integral_const_mul (μ := volume), intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, one_mul, ← l2Sq_apply, ← l2Sq_apply, ← l2Sq_apply] at hm; linarith

private lemma l2Sq_congr {f g : ℝ → ℝ} (h : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x) :
    l2Sq f = l2Sq g := by
  rw [l2Sq_apply, l2Sq_apply]
  exact intervalIntegral.integral_congr fun x hx ↦
    by rw [h _ (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)]

/-- Lemma `\ref{lemma:equiv_norm_target_base_pbc}`: equivalence of `plantNormSq u t` and
`targetNormSqPbc w t` whenever `|u 0 t| ≤ Bν`. -/
theorem lemma_equiv_norm_target_base_pbc {Bν Bβ Bβν Bβx Bβxν : ℝ} (hBν : 0 < Bν)
    {β kHat u : ℝ → ℝ → ℝ} (hβ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β)
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hu0 : |u 0 t| ≤ Bν) :
    let w := backsteppingTransform (backsteppingKernel β) u
    targetNormSqPbc w t ≤ gainOnlyDelta Bβ Bβx * plantNormSq u t ∧
      plantNormSq u t ≤ gainOnlyRho Bβ Bβx * targetNormSqPbc w t := by
  intro w
  set k := backsteppingKernel β; set l := inverseKernel k; set ν := u 0 t
  have hν : ν ∈ Icc (-Bν) Bν := abs_le.mp hu0
  have hBβ : 0 ≤ Bβ := (abs_nonneg _).trans (hβ.2 0 ⟨le_rfl, zero_le_one⟩ ν hν).1
  have hBβx : 0 ≤ Bβx := (abs_nonneg _).trans (hβ.2 0 ⟨le_rfl, zero_le_one⟩ ν hν).2.2.1
  have hu_t := slice_u_Ici hsol.1.continuousOn ht
  have hux_t := slice_u_Ici (plant_dx_info hsol).1 ht
  obtain ⟨hw_t, hwx_t⟩ := exact_slices_x hβ.1.1 hsol ht hν
  have hk_sl := slice_left_continuousOn (backsteppingKernel_continuousOn hβ.1.1) hν
  have hkx_sl := slice_left_continuousOn
    (backsteppingKernel_dx_continuousOn hβ.1.1 hβ.1.2.1 hβ.1.2.2.2.2.1) hν
  have hl_sl := slice_left_continuousOn (exactInverseKernel_continuousOn hβ.1.1) hν
  have hlx_sl := slice_left_continuousOn
    (exactInverseKernel_dx_continuousOn hβ.1.1 hβ.1.2.1 hβ.1.2.2.2.2.1) hν
  let kBar : ℝ := Bβ * Real.exp Bβ
  let kBarX : ℝ := Bβx + (Bβ + Bβx) * Bβ * Real.exp Bβ
  let lBar : ℝ := kBar * Real.exp kBar
  let lBarX : ℝ := kBarX + kBar * lBar + kBarX * lBar
  have hk_bd x (hx : x ∈ Icc (0 : ℝ) 1) : |k x ν| ≤ kBar :=
    (backsteppingKernel_abs_le hβ.1.1 (fun a ha b hb ↦ (hβ.2 a ha b hb).1) hx hν).trans
      (mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ hx) hBβ)
  have hkx_bd x (hx : x ∈ Icc (0 : ℝ) 1) : |dx k x ν| ≤ kBarX :=
    (backsteppingKernel_dx_abs_le hβ.1.1 hβ.1.2.1 hβ.1.2.2.2.2.1
      (fun a ha b hb ↦ (hβ.2 a ha b hb).1) (fun a ha b hb ↦ (hβ.2 a ha b hb).2.2.1) hx hν).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ hx) (by positivity)))
  have hl_bd x (hx : x ∈ Icc (0 : ℝ) 1) : |l x ν| ≤ lBar := (lemma_l_bound hBν hβ hx hν).1
  have hlx_bd x (hx : x ∈ Icc (0 : ℝ) 1) : |dx l x ν| ≤ lBarX :=
    (exactInverseKernel_dx_abs_le_bounds hBν hβ hx hν).trans_eq (by
      dsimp only [lBarX, lBar, kBarX, kBar]; ring)
  have hw_eq : l2Sq (fun x ↦ w x t) =
      l2Sq (fun x ↦ u x t + ∫ y in (0 : ℝ)..x, (-k (x - y) ν) * u y t) :=
    l2Sq_congr fun x _ ↦ by
      dsimp only [w]
      rw [backsteppingTransform_apply, sub_eq_add_neg, ← intervalIntegral.integral_neg]
      exact congrArg (u x t + ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring)
  have hwx_eq : l2Sq (fun x ↦ dx w x t) = l2Sq (fun x ↦ dx u x t + (-k 0 ν) * u x t +
      ∫ y in (0 : ℝ)..x, (-dx k (x - y) ν) * u y t) :=
    l2Sq_congr fun x hx ↦ by
      dsimp only [w]
      rw [backsteppingTransform_exact_dx_diff_k hβ.1.1 hβ.1.2.1 hβ.1.2.2.2.2.1 hsol hx ht hν,
        sub_eq_add_neg, sub_eq_add_neg, ← neg_mul, ← intervalIntegral.integral_neg]
      exact congrArg (fun z ↦ dx u x t + (-k 0 ν) * u x t + z)
        (intervalIntegral.integral_congr fun _ _ ↦ by ring)
  have hw_l2 : l2Sq (fun x ↦ w x t) ≤ (2 + 2 * kBar ^ 2) * l2Sq (fun x ↦ u x t) := by
    rw [hw_eq]; have hb := l2Sq_add_conv_le hu_t (K := fun ξ ↦ -k ξ ν) hk_sl.neg hu_t
      (fun x hx ↦ (abs_neg _).trans_le (hk_bd x hx)); linarith
  have hwx_l2 : l2Sq (fun x ↦ dx w x t) ≤ 4 * l2Sq (fun x ↦ dx u x t) +
      (2 * kBar ^ 2 + 4 * kBarX ^ 2) * l2Sq (fun x ↦ u x t) := by
    rw [hwx_eq]; exact l2Sq_add_mul_conv_le hux_t (Kx := fun ξ ↦ -dx k ξ ν) hkx_sl.neg hu_t
      ((abs_neg _).trans_le (hk_bd 0 ⟨le_rfl, zero_le_one⟩))
      (fun x hx ↦ (abs_neg _).trans_le (hkx_bd x hx))
  have hw0_eq : w 0 t = u 0 t := backsteppingTransform_exact_zero k u t
  have hDelta : targetNormSqPbc w t ≤ gainOnlyDelta Bβ Bβx * plantNormSq u t := by
    rw [targetNormSqPbc_apply, plantNormSq_apply, hw0_eq, gainOnlyDelta_def]
    have h0u := sq_nonneg (u 0 t); have h1u := l2Sq_nonneg (fun x ↦ u x t)
    have h2u := l2Sq_nonneg (fun x ↦ dx u x t)
    have hrem : 0 ≤ (5 + 4 * kBar ^ 2 + 4 * kBarX ^ 2) * u 0 t ^ 2 +
        4 * l2Sq (fun x ↦ u x t) +
        (2 + 4 * kBar ^ 2 + 4 * kBarX ^ 2) * l2Sq (fun x ↦ dx u x t) := by
      positivity
    linarith
  have hu_eq : l2Sq (fun x ↦ u x t) =
      l2Sq (fun x ↦ w x t + ∫ y in (0 : ℝ)..x, l (x - y) ν * w y t) :=
    l2Sq_congr fun x hx ↦ by
      dsimp only [w, l, ν]; rw [exactInverseKernel_transform_inv hβ.1.1 hu_t hν hx,
        backsteppingTransform_exact_zero]
  have hux_eq : l2Sq (fun x ↦ dx u x t) = l2Sq (fun x ↦ dx w x t + l 0 ν * w x t +
      ∫ y in (0 : ℝ)..x, dx l (x - y) ν * w y t) :=
    l2Sq_congr fun x hx ↦ by
      have hc0 : EqOn (fun ξ ↦ u ξ t)
          (fun ξ ↦ w ξ t + ∫ y in (0 : ℝ)..ξ, l (ξ - y) ν * w y t) (Icc (0 : ℝ) 1) :=
        fun ξ hξ ↦ by
          dsimp only [w, l, ν]; rw [exactInverseKernel_transform_inv hβ.1.1 hu_t hν hξ,
            backsteppingTransform_exact_zero]
      have hd_w := (backsteppingTransform_exact_hasDerivWithinAt_dx hβ.1.1 hsol hx ht
        hν).congr_deriv (backsteppingTransform_exact_dx_ibp hβ.1.1 hsol hx ht hν).symm
      have hd_inv := hd_w.add (hasDerivWithinAt_conv_left_Icc hl_sl hlx_sl (fun ξ hξ ↦ by
        rw [exactInverseKernel_dx_formula hβ.1.1 hβ.1.2.1 hβ.1.2.2.2.2.1 hξ hν]
        exact exactInverseKernel_hasDerivWithinAt_dx hβ.1.1 hβ.1.2.1 hβ.1.2.2.2.2.1 hξ hν)
        hw_t hx)
      rw [dx_apply, (hd_inv.congr hc0 (hc0 hx)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx),
        add_assoc]
  have hu_l2 : l2Sq (fun x ↦ u x t) ≤ (2 + 2 * lBar ^ 2) * l2Sq (fun x ↦ w x t) := by
    rw [hu_eq]; have hb := l2Sq_add_conv_le hw_t hl_sl hw_t hl_bd; linarith
  have hux_l2 : l2Sq (fun x ↦ dx u x t) ≤ 4 * l2Sq (fun x ↦ dx w x t) +
      (2 * lBar ^ 2 + 4 * lBarX ^ 2) * l2Sq (fun x ↦ w x t) := by
    rw [hux_eq]
    exact l2Sq_add_mul_conv_le hwx_t hlx_sl hw_t (hl_bd 0 ⟨le_rfl, zero_le_one⟩) hlx_bd
  have hRho : plantNormSq u t ≤ gainOnlyRho Bβ Bβx * targetNormSqPbc w t := by
    rw [plantNormSq_apply, targetNormSqPbc_apply, hw0_eq, gainOnlyRho_def]
    have h0u := sq_nonneg (u 0 t); have h1w := l2Sq_nonneg (fun x ↦ w x t)
    have h2w := l2Sq_nonneg (fun x ↦ dx w x t)
    have hrem : 0 ≤ (6 + 4 * lBar ^ 2 + 4 * lBarX ^ 2) * u 0 t ^ 2 +
        5 * l2Sq (fun x ↦ w x t) +
        (3 + 4 * lBar ^ 2 + 4 * lBarX ^ 2) * l2Sq (fun x ↦ dx w x t) := by
      positivity
    linarith
  exact ⟨hDelta, hRho⟩

end NormEquivalencePbc

/-! ### 5. Main Stabilization Theorems, Case-1 Repair, Counterexample, and Witnesses -/

section GainOnlyStability

/-- Theorem `\ref{theorem:loc_stability_base_exact_k}` (`c ≥ 1`): local $H^1$ exponential
stabilization of the closed-loop transport PDE by any gain-only approximator `k̂` with weak
`(k, ∂_ν k)` regularity and accuracy `ε ∈ (0, gainOnlyEpsStar)`. -/
theorem theorem_loc_stability_base_exact_k {K Bν Bβ Bβν Bβx Bβxν c : ℝ} (_hK : 0 < K)
    (hBν : 0 < Bν) (hBβ : 0 < Bβ) (hBβν : 0 < Bβν) (hBβx : 0 < Bβx) (hBβxν : 0 < Bβxν)
    (hc1 : 1 ≤ c) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : HasGlobalC1Regularity β ∧ IsAdmissibleGainWeak K Bν Bβ Bβν Bβx Bβxν β)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (gainOnlyEpsStar c Bβ Bβν Bβx Bβxν))
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHat_nu : ContinuousOn (Function.uncurry (dnu Bν kHat)) (domainRect Bν))
    (hkHat_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ kHat x η) (dnu Bν kHat x ν) (Icc (-Bν) Bν) ν)
    (herr : let k := backsteppingKernel β; ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| < ε)
    (hsol : IsClosedLoopPlantSolution β kHat u)
    (hu0_init : plantNormSq u 0 ≤ gainOnlyOmega0 Bν c Bβ Bβν Bβx Bβxν) :
    ∀ t ∈ Ici (0 : ℝ),
      plantNormSq u t ≤ gainOnlyM c Bβ Bβx * plantNormSq u 0 * Real.exp (-(c / 2) * t) := by
  have hc : 0 < c := zero_lt_one.trans_le hc1
  have hU0_sq : u 0 0 ^ 2 ≤ Bν ^ 2 := by
    rw [gainOnlyOmega0_def, plantNormSq_apply] at hu0_init
    linarith [hu0_init,
      min_le_right (gainOnlyPsi0 Bν c Bβ Bβν Bβx Bβxν / gainOnlyDelta Bβ Bβx) (Bν ^ 2),
      l2Sq_nonneg (fun x ↦ u x 0), l2Sq_nonneg (fun x ↦ dx u x 0)]
  have hu0_abs : |u 0 0| ≤ Bν := by nlinarith [abs_nonneg (u 0 0), sq_abs (u 0 0), hBν]
  have hw0_le := (lemma_equiv_norm_target_base_pbc hBν hβ.2.1 hsol le_rfl hu0_abs).1
  have hDelta_le : gainOnlyDelta Bβ Bβx * plantNormSq u 0 ≤ gainOnlyPsi0 Bν c Bβ Bβν Bβx Bβxν :=
    (mul_le_mul_of_nonneg_left
      (hu0_init.trans (gainOnlyOmega0_def Bν c Bβ Bβν Bβx Bβxν ▸ min_le_left _ _))
      (gainOnlyDelta_pos Bβ Bβx).le).trans_eq
      (mul_div_cancel₀ _ (gainOnlyDelta_pos Bβ Bβx).ne')
  obtain ⟨hw_dec, hu_lt⟩ := lemma_loc_exp_stability_target_pbc hBν hc1 hBβ.le hBβν.le hBβx.le
    hBβxν.le hβ.2.1 hkHat hkHat_nu hkHat_deriv hε.1 hε.2.le (fun x hx ν hν ↦ (herr x hx ν hν).le)
    hsol (hw0_le.trans hDelta_le)
  intro t ht
  have hRho := (lemma_equiv_norm_target_base_pbc hBν hβ.2.1 hsol ht (hu_lt t ht).le).2
  set w := backsteppingTransform (backsteppingKernel β) u
  calc plantNormSq u t
      ≤ gainOnlyRho Bβ Bβx * targetNormSqPbc w t := hRho
    _ ≤ gainOnlyRho Bβ Bβx * (4 * c * Real.exp c * targetNormSqPbc w 0 *
          Real.exp (-(c / 2) * t)) :=
        mul_le_mul_of_nonneg_left (hw_dec t ht) (gainOnlyRho_pos Bβ Bβx).le
    _ ≤ gainOnlyRho Bβ Bβx * (4 * c * Real.exp c * (gainOnlyDelta Bβ Bβx * plantNormSq u 0) *
          Real.exp (-(c / 2) * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw0_le (by positivity)) (Real.exp_pos _).le)
          (gainOnlyRho_pos Bβ Bβx).le
    _ = gainOnlyM c Bβ Bβx * plantNormSq u 0 * Real.exp (-(c / 2) * t) := by
        rw [gainOnlyM_def, gainOnlyF_def]; ring

/-- Closed-loop DeepONet variant of `\ref{theorem:loc_stability_base_exact_k}` (`c ≥ 1`),
instantiating a single uniform DeepONet `(sensors, D)` directly from `theorem_NO_k_weak_uniform`
that exponentially stabilizes every gain `β` in `IsAdmissibleGainWeak K Bν Bβ Bβν Bβx Bβxν`. -/
theorem theorem_loc_stability_base_exact_k_deepONet {K Bν Bβ Bβν Bβx Bβxν c : ℝ} (hK : 0 < K)
    (hBν : 0 < Bν) (hBβ : 0 < Bβ) (hBβν : 0 < Bβν) (hBβx : 0 < Bβx) (hBβxν : 0 < Bβxν)
    (hc1 : 1 ≤ c) {ε : ℝ} (hε : ε ∈ Ioo 0 (gainOnlyEpsStar c Bβ Bβν Bβx Bβxν)) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧ ∀ m ≥ mStar, ∀ p ≥ pStar,
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
        (D : DeepOperator.DeepONet (m * 1) 2 1 p),
        (∀ j, sensors j ∈ DeepOperator.rectBox 0 1 (-Bν) Bν) ∧
        ∀ β : ℝ → ℝ → ℝ, HasGlobalC1Regularity β → IsAdmissibleGainWeak K Bν Bβ Bβν Bβx Bβxν β →
          ∀ u : ℝ → ℝ → ℝ, IsClosedLoopPlantSolution β (evalDeepONetKernel sensors D β) u →
            plantNormSq u 0 ≤ gainOnlyOmega0 Bν c Bβ Bβν Bβx Bβxν →
              ∀ t ∈ Ici (0 : ℝ), plantNormSq u t ≤
                gainOnlyM c Bβ Bβx * plantNormSq u 0 * Real.exp (-(c / 2) * t) := by
  obtain ⟨mStar, pStar, hm, hp, happrox⟩ := theorem_NO_k_weak_uniform hK hBν hBβ hBβν hε.1
  refine ⟨mStar, pStar, hm, hp, fun m hm' p hp' ↦ ?_⟩
  obtain ⟨sensors, D, hsens, hall⟩ := happrox m hm' p hp'
  refine ⟨sensors, D, hsens, fun β hglob hadm u hsol hu0_init ↦ ?_⟩
  obtain ⟨_, hkHat_reg, herr⟩ := hall β hadm.toC01
  exact theorem_loc_stability_base_exact_k hK hBν hBβ hBβν hBβx hBβxν hc1 ⟨hglob, hadm⟩ hε
    hkHat_reg.1 hkHat_reg.2.2.1 hkHat_reg.2.2.2.2.2.1 herr hsol hu0_init

/-- Sharp all-`c > 0` repair of `\ref{theorem:loc_stability_base_exact_k}` using
`c_eff = max 1 c`, `gainOnlyOmega0Repaired`, `gainOnlyEpsStarRepaired`, and
`gainOnlyMRepaired c Bβ Bβx = 4 * exp 1 * ρ * δ * max 1 c * exp c`. -/
theorem theorem_loc_stability_base_exact_k_repaired {K Bν Bβ Bβν Bβx Bβxν c : ℝ} (hK : 0 < K)
    (hBν : 0 < Bν) (hBβ : 0 < Bβ) (hBβν : 0 < Bβν) (hBβx : 0 < Bβx) (hBβxν : 0 < Bβxν)
    (hc : 0 < c) {β kHat u : ℝ → ℝ → ℝ}
    (hβ : HasGlobalC1Regularity β ∧ IsAdmissibleGainWeak K Bν Bβ Bβν Bβx Bβxν β)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (gainOnlyEpsStarRepaired c Bβ Bβν Bβx Bβxν))
    (hkHat : ContinuousOn (Function.uncurry kHat) (domainRect Bν))
    (hkHat_nu : ContinuousOn (Function.uncurry (dnu Bν kHat)) (domainRect Bν))
    (hkHat_deriv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      HasDerivWithinAt (fun η ↦ kHat x η) (dnu Bν kHat x ν) (Icc (-Bν) Bν) ν)
    (herr : let k := backsteppingKernel β; ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| < ε)
    (hsol : IsClosedLoopPlantSolution β kHat u)
    (hu0_init : plantNormSq u 0 ≤ gainOnlyOmega0Repaired Bν c Bβ Bβν Bβx Bβxν) :
    ∀ t ∈ Ici (0 : ℝ),
      plantNormSq u t ≤ gainOnlyMRepaired c Bβ Bβx * plantNormSq u 0 * Real.exp (-(c / 2) * t) := by
  set cEff := max 1 c
  have hε' : ε ∈ Ioo 0 (gainOnlyEpsStar cEff Bβ Bβν Bβx Bβxν) := by
    simpa only [gainOnlyEpsStarRepaired_def] using hε
  have hu0' : plantNormSq u 0 ≤ gainOnlyOmega0 Bν cEff Bβ Bβν Bβx Bβxν := by
    simpa only [gainOnlyOmega0Repaired_def] using hu0_init
  have hdec := theorem_loc_stability_base_exact_k hK hBν hBβ hBβν hBβx hBβxν (le_max_left 1 c)
    hβ hε' hkHat hkHat_nu hkHat_deriv herr hsol hu0'
  intro t ht
  have hu0_nn : 0 ≤ plantNormSq u 0 := by
    rw [plantNormSq_apply]
    exact add_nonneg (add_nonneg (sq_nonneg _) (l2Sq_nonneg _)) (l2Sq_nonneg _)
  have hM_le : gainOnlyM cEff Bβ Bβx ≤ gainOnlyMRepaired c Bβ Bβx := by
    rw [gainOnlyM_def, gainOnlyF_def, gainOnlyMRepaired_def, gainOnlyFRepaired_def]
    have hce : Real.exp cEff ≤ Real.exp 1 * Real.exp c := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (max_le (by linarith) (by linarith))
    have hpos : 0 ≤ 4 * gainOnlyRho Bβ Bβx * gainOnlyDelta Bβ Bβx * cEff :=
      mul_nonneg (gainOnlyF_def Bβ Bβx ▸ (gainOnlyF_pos Bβ Bβx).le)
        (le_trans zero_le_one (le_max_left 1 c))
    exact (mul_le_mul_of_nonneg_left hce hpos).trans_eq (by ring)
  have hexp_le : Real.exp (-(cEff / 2) * t) ≤ Real.exp (-(c / 2) * t) :=
    Real.exp_le_exp.mpr (by nlinarith [le_max_right (1 : ℝ) c, show (0 : ℝ) ≤ t from ht])
  exact (hdec t ht).trans (mul_le_mul (mul_le_mul_of_nonneg_right hM_le hu0_nn) hexp_le
    (Real.exp_pos _).le (mul_nonneg (gainOnlyMRepaired_pos c Bβ Bβx).le hu0_nn))

private lemma zero_fun_derivs {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-1 : ℝ) 1) :
    dx (fun _ _ : ℝ ↦ 0) x ν = 0 ∧ dnu 1 (fun _ _ : ℝ ↦ 0) x ν = 0 ∧
      dxnu 1 (fun _ _ : ℝ ↦ 0) x ν = 0 := by
  have hdx r (hr : r ∈ Icc (0 : ℝ) 1) (η : ℝ) : dx (fun _ _ : ℝ ↦ 0) r η = 0 :=
    (hasDerivWithinAt_const r (Icc (0 : ℝ) 1) (0 : ℝ)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one r hr)
  refine ⟨hdx x hx ν, (hasDerivWithinAt_const ν (Icc (-1 : ℝ) 1) (0 : ℝ)).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) ν hν), ?_⟩
  rw [dxnu_apply, derivWithin_congr (fun η _ ↦ hdx x hx η) (hdx x hx ν)]
  exact (hasDerivWithinAt_const ν (Icc (-1 : ℝ) 1) (0 : ℝ)).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) ν hν)

private lemma zero_fun_hasRectC11Regularity : HasRectC11Regularity 1 (fun _ _ : ℝ ↦ 0) :=
  ⟨continuousOn_const,
    (continuousOn_const (c := (0 : ℝ))).congr fun _ hp ↦ (zero_fun_derivs hp.1 hp.2).1,
    (continuousOn_const (c := (0 : ℝ))).congr fun _ hp ↦ (zero_fun_derivs hp.1 hp.2).2.1,
    (continuousOn_const (c := (0 : ℝ))).congr fun _ hp ↦ (zero_fun_derivs hp.1 hp.2).2.2,
    fun x hx _ hν ↦ (zero_fun_derivs hx hν).1.symm ▸ hasDerivWithinAt_const x (Icc (0 : ℝ) 1) 0,
    fun _ hx ν hν ↦
      (zero_fun_derivs hx hν).2.1.symm ▸ hasDerivWithinAt_const ν (Icc (-1 : ℝ) 1) 0,
    fun _ hx ν hν ↦ (zero_fun_derivs hx hν).2.2.symm ▸
      (hasDerivWithinAt_const ν (Icc (-1 : ℝ) 1) 0).congr (fun _ hη ↦ (zero_fun_derivs hx hη).1)
        (zero_fun_derivs hx hν).1⟩

private lemma zero_gain_weak_admissible :
    HasGlobalC1Regularity (fun _ _ : ℝ ↦ 0) ∧
      IsAdmissibleGainWeak 1 1 1 1 1 1 (fun _ _ : ℝ ↦ 0) := by
  refine ⟨contDiffOn_const, ⟨zero_fun_hasRectC11Regularity, fun x hx ν hν ↦ ?_⟩,
    fun _ _ _ _ _ _ _ _ ↦ by simp, fun x₁ hx₁ ν₁ hν₁ x₂ hx₂ ν₂ hν₂ ↦ by
      rw [(zero_fun_derivs hx₁ hν₁).2.1, (zero_fun_derivs hx₂ hν₂).2.1]; simp⟩
  rw [(zero_fun_derivs hx hν).1, (zero_fun_derivs hx hν).2.1, (zero_fun_derivs hx hν).2.2]
  norm_num

private lemma zero_backsteppingKernel_c01 {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hν : ν ∈ Icc (-1 : ℝ) 1) :
    let k := backsteppingKernel (fun _ _ : ℝ ↦ 0)
    k x ν = 0 ∧ dnu 1 k x ν = 0 := by
  have hk_z r (hr : r ∈ Icc (0 : ℝ) 1) η (hη : η ∈ Icc (-1 : ℝ) 1) :
      backsteppingKernel (fun _ _ : ℝ ↦ 0) r η = 0 := by
    simpa using backsteppingKernel_abs_le (Bν := 1) (Bβ := 0) continuousOn_const
      (fun _ _ _ _ ↦ by simp) hr hη
  refine ⟨hk_z x hx ν hν, ?_⟩
  rw [dnu_apply, derivWithin_congr (fun η hη ↦ hk_z x hx η hη) (hk_z x hx ν hν)]
  exact (hasDerivWithinAt_const ν (Icc (-1 : ℝ) 1) 0).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) ν hν)

private lemma expNegInvGlue_shift_deriv (x t : ℝ) :
    HasDerivAt (fun ξ ↦ expNegInvGlue (1 - (ξ + t))) (-deriv expNegInvGlue (1 - (x + t))) x ∧
    HasDerivAt (fun τ ↦ expNegInvGlue (1 - (x + τ))) (-deriv expNegInvGlue (1 - (x + t))) t := by
  have hd : HasDerivAt (fun y ↦ expNegInvGlue y) (deriv expNegInvGlue (1 - (x + t)))
      (1 - (x + t)) :=
    ((expNegInvGlue.contDiff (n := (2 : ℕ∞))).differentiable (by simp) (1 - (x + t))).hasDerivAt
  have hx : HasDerivAt (fun ξ ↦ 1 - (ξ + t)) (-1) x :=
    (((hasDerivAt_id x).add_const t).const_sub 1).congr_deriv (by norm_num)
  have ht : HasDerivAt (fun τ ↦ 1 - (x + τ)) (-1) t :=
    (((hasDerivAt_id t).const_add x).const_sub 1).congr_deriv (by norm_num)
  have heq : deriv expNegInvGlue (1 - (x + t)) * (-1) = -deriv expNegInvGlue (1 - (x + t)) := by
    ring
  have h1 : HasDerivAt (fun ξ ↦ expNegInvGlue (1 - (ξ + t)))
      (-deriv expNegInvGlue (1 - (x + t))) x :=
    (HasDerivAt.comp (h := fun ξ ↦ 1 - (ξ + t)) x hd hx).congr_deriv heq
  have h2 : HasDerivAt (fun τ ↦ expNegInvGlue (1 - (x + τ)))
      (-deriv expNegInvGlue (1 - (x + t))) t :=
    (HasDerivAt.comp (h := fun τ ↦ 1 - (x + τ)) t hd ht).congr_deriv heq
  exact ⟨h1, h2⟩

private lemma travellingWave_witness {Ω₀ : ℝ} (hΩ₀ : 0 < Ω₀) :
    ∃ u : ℝ → ℝ → ℝ,
      IsClosedLoopPlantSolution (fun _ _ ↦ 0) (fun _ _ ↦ 0) u ∧
      0 < u 0 0 ∧ 0 < plantNormSq u 0 ∧ plantNormSq u 0 ≤ Ω₀ := by
  let uBase : ℝ → ℝ → ℝ := fun x t ↦ expNegInvGlue (1 - (x + t))
  let δ : ℝ := Real.sqrt (Ω₀ / (plantNormSq uBase 0 + 1))
  let u : ℝ → ℝ → ℝ := fun x t ↦ δ * uBase x t
  have hBase_nn : 0 ≤ plantNormSq uBase 0 := by
    rw [plantNormSq_apply]
    exact add_nonneg (add_nonneg (sq_nonneg _) (l2Sq_nonneg _)) (l2Sq_nonneg _)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hΩ₀ (by linarith))
  have hU_cd : ContDiffOn ℝ 2 (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    (contDiff_const.mul ((expNegInvGlue.contDiff (n := (2 : ℕ∞))).comp
      (contDiff_const.sub (contDiff_fst.add contDiff_snd)))).contDiffOn
  have hBase_dx {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      dx uBase x t = -deriv expNegInvGlue (1 - (x + t)) :=
    (expNegInvGlue_shift_deriv x t).1.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  have hU_dx {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : dx u x t = δ * dx uBase x t := by
    have hdu := ((expNegInvGlue_shift_deriv x t).1.const_mul δ).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
    change derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) x = _ at hdu
    rw [dx_apply, hdu, hBase_dx hx]
  have hsol : IsClosedLoopPlantSolution (fun _ _ ↦ 0) (fun _ _ ↦ 0) u :=
    ⟨hU_cd, fun x hx t ht ↦ by
      have hdt := ((expNegInvGlue_shift_deriv x t).2.const_mul δ).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 t ht)
      change derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t = _ at hdt
      rw [hdt, hU_dx hx, hBase_dx hx]; simp,
      fun t ht ↦ by
        rw [feedbackControl_apply]; simp only [zero_mul, intervalIntegral.integral_zero]
        dsimp only [u, uBase]
        rw [expNegInvGlue.zero_of_nonpos (by linarith [show (0 : ℝ) ≤ t from ht]), mul_zero]⟩
  have hu00_pos : 0 < u 0 0 := by
    dsimp only [u, uBase]; rw [add_zero, sub_zero]
    exact mul_pos hδ_pos (expNegInvGlue.pos_of_pos zero_lt_one)
  have hp_pos : 0 < plantNormSq u 0 := by
    rw [plantNormSq_apply]
    linarith [sq_pos_of_pos hu00_pos, l2Sq_nonneg (fun x ↦ u x 0), l2Sq_nonneg (fun x ↦ dx u x 0)]
  have hp_le : plantNormSq u 0 ≤ Ω₀ := by
    have h1 : l2Sq (fun x ↦ u x 0) = δ ^ 2 * l2Sq (fun x ↦ uBase x 0) := by
      rw [l2Sq_apply, l2Sq_apply, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [u]; ring
    have h2 : l2Sq (fun x ↦ dx u x 0) = δ ^ 2 * l2Sq (fun x ↦ dx uBase x 0) := by
      rw [l2Sq_apply, l2Sq_apply, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x hx ↦ by
        rw [hU_dx (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)]; ring
    have hp_eq : plantNormSq u 0 = δ ^ 2 * plantNormSq uBase 0 := by
      rw [plantNormSq_apply, plantNormSq_apply, h1, h2]; dsimp [u]; ring
    rw [hp_eq, Real.sq_sqrt (div_pos hΩ₀ (by linarith)).le, div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]
    nlinarith [hΩ₀]
  exact ⟨u, hsol, hu00_pos, hp_pos, hp_le⟩

/-- Genuine-carrier Case-1 counterexample refuting the literal `∀ c > 0` statement of
`\ref{theorem:loc_stability_base_exact_k}` (`main.tex:987-1008`) with `M(c, \breve{B}) =
f(\breve{B}) c e^c` for `f > 0` independent of `c`. -/
theorem theorem_loc_stability_base_exact_k_counterexample :
    ∀ f : ℝ, 0 < f →
      ∃ c : ℝ, 0 < c ∧
        ∀ Ω₀ εStar : ℝ, 0 < Ω₀ → 0 < εStar →
          ∃ (β kHat u : ℝ → ℝ → ℝ) (ε : ℝ),
            HasGlobalC1Regularity β ∧ IsAdmissibleGainWeak 1 1 1 1 1 1 β ∧
            ε ∈ Ioo 0 εStar ∧ HasRectC11Regularity 1 kHat ∧
            (let k := backsteppingKernel β; ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-1 : ℝ) 1,
              |k x ν - kHat x ν| + |dnu 1 k x ν - dnu 1 kHat x ν| < ε) ∧
            IsClosedLoopPlantSolution β kHat u ∧
            0 < plantNormSq u 0 ∧ plantNormSq u 0 ≤ Ω₀ ∧
            ¬ (∀ t ∈ Ici (0 : ℝ), plantNormSq u t ≤
              (f * c * Real.exp c) * plantNormSq u 0 * Real.exp (-(c / 2) * t)) := by
  intro f hf
  let c : ℝ := min (1 / 2 : ℝ) (1 / (2 * f * Real.exp 1))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c, hc_pos, fun Ω₀ εStar hΩ₀ hεStar ↦ ?_⟩
  obtain ⟨u, hsol, _, hp_pos, hp_le⟩ := travellingWave_witness hΩ₀
  obtain ⟨hglob, hadm⟩ := zero_gain_weak_admissible
  have herr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-1 : ℝ) 1,
      |backsteppingKernel (fun _ _ ↦ 0) x ν - (0 : ℝ)| +
        |dnu 1 (backsteppingKernel (fun _ _ ↦ 0)) x ν - dnu 1 (fun _ _ ↦ 0) x ν| < εStar / 2 :=
    fun x hx ν hν ↦ by
      obtain ⟨hkz, hdnuz⟩ := zero_backsteppingKernel_c01 hx hν
      rw [hkz, hdnuz, (zero_fun_derivs hx hν).2.1]; simpa using half_pos hεStar
  have hM_lt : f * c * Real.exp c ≤ 1 / 2 := by
    have hc1 : c ≤ 1 / 2 := min_le_left _ _
    have hc2 : c ≤ 1 / (2 * f * Real.exp 1) := min_le_right _ _
    have hexp : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    calc f * c * Real.exp c
        ≤ f * (1 / (2 * f * Real.exp 1)) * Real.exp 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc2 hf.le) hexp (Real.exp_pos _).le (by positivity)
      _ = 1 / 2 := by field_simp
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, u, εStar / 2, hglob, hadm,
    ⟨half_pos hεStar, half_lt_self hεStar⟩, zero_fun_hasRectC11Regularity, herr, hsol, hp_pos,
    hp_le, fun hbound ↦ ?_⟩
  have h0 := hbound 0 le_rfl; rw [mul_zero, Real.exp_zero, mul_one] at h0
  nlinarith [hM_lt, hp_pos]

/-- Non-vacuity witness 1 for `\ref{theorem:loc_stability_base_exact_k}`: equilibrium
`β ≡ 0, u ≡ 0` stabilized by a uniform DeepONet from
`theorem_loc_stability_base_exact_k_deepONet`. -/
theorem theorem_loc_stability_base_exact_k_nonvacuity_zero :
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    ∃ (m p : ℕ) (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
      (D : DeepOperator.DeepONet (m * 1) 2 1 p),
      let kHat := evalDeepONetKernel sensors D β
      HasGlobalC1Regularity β ∧ IsAdmissibleGainWeak 1 1 1 1 1 1 β ∧
      IsClosedLoopPlantSolution β kHat u ∧
      plantNormSq u 0 ≤ gainOnlyOmega0 1 1 1 1 1 1 ∧
      ∀ t ∈ Ici (0 : ℝ),
        plantNormSq u t ≤ gainOnlyM 1 1 1 * plantNormSq u 0 * Real.exp (-(1 / 2 : ℝ) * t) := by
  intro β u
  have hε_pos := gainOnlyEpsStar_pos (c := 1) (Bβ := 1) (Bβν := 1) (Bβx := 1) (Bβxν := 1)
    zero_le_one
  obtain ⟨mStar, pStar, _, _, happrox⟩ := theorem_loc_stability_base_exact_k_deepONet zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one le_rfl
    ⟨half_pos hε_pos, half_lt_self hε_pos⟩
  obtain ⟨sensors, D, _, hstab⟩ := happrox mStar le_rfl pStar le_rfl
  obtain ⟨hglob, hadm⟩ := zero_gain_weak_admissible
  have hsol : IsClosedLoopPlantSolution β (evalDeepONetKernel sensors D β) u :=
    ⟨contDiffOn_const, fun x hx t ht ↦ by
      rw [dx_apply, (hasDerivWithinAt_const t (Ici 0) 0).derivWithin (uniqueDiffOn_Ici 0 t ht),
        (hasDerivWithinAt_const x (Icc 0 1) 0).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
      simp [β], fun _ _ ↦ by simp [u, feedbackControl_apply]⟩
  have h0 : plantNormSq u 0 = 0 := by
    rw [plantNormSq_apply, l2Sq_apply, l2Sq_apply]; simp [u, dx_apply]
  have hu0 : plantNormSq u 0 ≤ gainOnlyOmega0 1 1 1 1 1 1 := h0.symm ▸ (gainOnlyOmega0_pos
    (Bβ := 1) (Bβν := 1) (Bβx := 1) (Bβxν := 1) zero_lt_one zero_lt_one).le
  exact ⟨mStar, pStar, sensors, D, hglob, hadm, hsol, hu0, hstab β hglob hadm u hsol hu0⟩

/-- Non-vacuity witness 2 for `\ref{theorem:loc_stability_base_exact_k}`: strictly nonzero `C^∞`
travelling-wave solution `u(x, t) = δ * expNegInvGlue (1 - (x + t))` with `β ≡ 0, kHat ≡ 0`,
`u 0 0 > 0`, `0 < plantNormSq u 0 ≤ gainOnlyOmega0`, and exponential decay. -/
theorem theorem_loc_stability_base_exact_k_nonvacuity_nonzero :
    ∃ (β kHat u : ℝ → ℝ → ℝ),
      HasGlobalC1Regularity β ∧ IsAdmissibleGainWeak 1 1 1 1 1 1 β ∧
      HasRectC11Regularity 1 kHat ∧ IsClosedLoopPlantSolution β kHat u ∧
      0 < u 0 0 ∧ 0 < plantNormSq u 0 ∧
      plantNormSq u 0 ≤ gainOnlyOmega0 1 1 1 1 1 1 ∧
      ∀ t ∈ Ici (0 : ℝ),
        plantNormSq u t ≤ gainOnlyM 1 1 1 * plantNormSq u 0 * Real.exp (-(1 / 2 : ℝ) * t) := by
  have hOm0_pos := gainOnlyOmega0_pos (Bν := 1) (c := 1) (Bβ := 1) (Bβν := 1) (Bβx := 1)
    (Bβxν := 1) zero_lt_one zero_lt_one
  obtain ⟨u, hsol, hu00_pos, hp_pos, hp_le⟩ := travellingWave_witness hOm0_pos
  obtain ⟨hglob, hadm⟩ := zero_gain_weak_admissible
  have hε_pos := gainOnlyEpsStar_pos (c := 1) (Bβ := 1) (Bβν := 1) (Bβx := 1) (Bβxν := 1)
    zero_le_one
  have herr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-1 : ℝ) 1,
      |backsteppingKernel (fun _ _ ↦ 0) x ν - (0 : ℝ)| +
        |dnu 1 (backsteppingKernel (fun _ _ ↦ 0)) x ν - dnu 1 (fun _ _ ↦ 0) x ν| <
        gainOnlyEpsStar 1 1 1 1 1 / 2 := fun x hx ν hν ↦ by
    obtain ⟨hkz, hdnuz⟩ := zero_backsteppingKernel_c01 hx hν
    rw [hkz, hdnuz, (zero_fun_derivs hx hν).2.1]; simpa using half_pos hε_pos
  exact ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, u, hglob, hadm, zero_fun_hasRectC11Regularity, hsol,
    hu00_pos, hp_pos, hp_le, theorem_loc_stability_base_exact_k zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one zero_lt_one le_rfl ⟨hglob, hadm⟩
      ⟨half_pos hε_pos, half_lt_self hε_pos⟩ zero_fun_hasRectC11Regularity.1
      zero_fun_hasRectC11Regularity.2.2.1 zero_fun_hasRectC11Regularity.2.2.2.2.2.1 herr hsol
      hp_le⟩

end GainOnlyStability

end Papers.arxiv_2401_02511
