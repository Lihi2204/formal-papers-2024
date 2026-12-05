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

public import Papers.arxiv_2401_02511.FullKernelLyapunov

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Local Exponential Stability for the Full-Kernel DeepONet Gain Scheduler

Formalizes target-system `H¹` exponential stability (`\ref{lemma:local_stability_target}`),
plant-target `H¹` norm equivalence (`\ref{lemma:equiv_norm_target_base}`), and the main
closed-loop local exponential stabilization theorem (`\ref{theorem:loc_stability_base}`) of
`arXiv:2401.02511v1`, together with its uniform DeepONet instantiation and zero/nonzero
non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2401_02511.lemma_local_stability_target`
- `Papers.arxiv_2401_02511.lemma_equiv_norm_target_base`
- `Papers.arxiv_2401_02511.theorem_loc_stability_base`
- `Papers.arxiv_2401_02511.theorem_loc_stability_base_deepONet`
- `Papers.arxiv_2401_02511.theorem_loc_stability_base_nonvacuity_zero`
- `Papers.arxiv_2401_02511.theorem_loc_stability_base_nonvacuity_nonzero`

## Source correspondence

- `\label{lemma:local_stability_target}`: `lemma_local_stability_target`.
- `\label{lemma:equiv_norm_target_base}`: `lemma_equiv_norm_target_base`.
- `\label{theorem:loc_stability_base}`: `theorem_loc_stability_base`,
  `theorem_loc_stability_base_deepONet`.
-/

public section

namespace Papers.arxiv_2401_02511

open Filter Metric Set Topology intervalIntegral
open MeasureTheory (volume)

private lemma two_mul_sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith only [sq_nonneg (a - b)]
private lemma cmul {X : Type*} [TopologicalSpace X] (a : ℝ) {f : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) : ContinuousOn (fun x ↦ a * f x) s := continuousOn_const.fun_mul hf
private lemma ii_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable g volume 0 1 :=
  (hg.mono (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).subset).intervalIntegrable
private lemma slice_u_Ici {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : ContinuousOn (fun x ↦ g x t) (Icc 0 1) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

/-! ### 3. Target-System $H^1$ Exponential Stability (`lemma:local_stability_target`) -/

section TargetStability

private lemma targetNormSq_le_two_lyapV {c : ℝ} (hc : 0 ≤ c) (w : ℝ → ℝ → ℝ) (t : ℝ)
    (hw : ContinuousOn (fun x ↦ w x t) (Icc 0 1))
    (hwx : ContinuousOn (fun x ↦ dx w x t) (Icc 0 1)) : targetNormSq w t ≤ 2 * lyapV c w t := by
  rw [targetNormSq_apply, lyapV_apply]
  linarith [l2Sq_le_two_lyapV1 hc w t hw, l2Sq_dx_le_two_lyapV2 hc w t hwx]

private lemma two_lyapV_le_exp_targetNormSq {c : ℝ} (hc : 0 ≤ c) (w : ℝ → ℝ → ℝ) (t : ℝ)
    (hw : ContinuousOn (fun x ↦ w x t) (Icc 0 1))
    (hwx : ContinuousOn (fun x ↦ dx w x t) (Icc 0 1)) :
    2 * lyapV c w t ≤ Real.exp c * targetNormSq w t := by
  rw [targetNormSq_apply, lyapV_apply, lyapV1_apply, lyapV2_apply]
  linarith [integral_exp_sq_le_exp_l2Sq hc hw, integral_exp_sq_le_exp_l2Sq hc hwx]

/-- Lemma `\ref{lemma:local_stability_target}`: local $H^1$ exponential stability of the
perturbed target system in `targetNormSq`. -/
theorem lemma_local_stability_target {Bν c Bβ Bβν Bβx Bβxν ε : ℝ} (hBν : 0 < Bν) (hc : 0 < c)
    (h0 : 0 ≤ Bβ) (h0ν : 0 ≤ Bβν) (h0x : 0 ≤ Bβx) (h0xν : 0 ≤ Bβxν)
    {β kHat u : ℝ → ℝ → ℝ} (hβ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β)
    (hkHat : HasRectC11Regularity Bν kHat) (hε_pos : 0 < ε)
    (hε_le : ε ≤ fullKernelEpsStar c Bβ Bβν Bβx Bβxν)
    (herr : let k := backsteppingKernel β; ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| +
        |dxnu Bν k x ν - dxnu Bν kHat x ν| + |dx k x ν - dx kHat x ν| ≤ ε)
    (hsol : IsClosedLoopPlantSolution β kHat u) (hu0_init : u 0 0 ∈ Icc (-Bν) Bν)
    (hw0 : targetNormSq (backsteppingTransform kHat u) 0 ≤
      fullKernelPsi0 Bν c Bβ Bβν Bβx Bβxν) :
    (∀ t ∈ Ici (0 : ℝ), targetNormSq (backsteppingTransform kHat u) t ≤
      Real.exp c * targetNormSq (backsteppingTransform kHat u) 0 * Real.exp (-(c / 2) * t)) ∧
    (∀ t ∈ Ici (0 : ℝ), |u 0 t| < Bν) := by
  set w := backsteppingTransform kHat u
  obtain ⟨hw0_c, hwx0_c⟩ := backsteppingTransform_continuousOn_x hkHat.1 hsol le_rfl hu0_init
  have hV0_exp := (two_lyapV_le_exp_targetNormSq hc.le w 0 hw0_c hwx0_c).trans
    (mul_le_mul_of_nonneg_left hw0 (Real.exp_pos c).le)
  have hPsi_eq : Real.exp c * fullKernelPsi0 Bν c Bβ Bβν Bβx Bβxν =
      2 * fullKernelR0 Bν c Bβ Bβν Bβx Bβxν := by
    rw [fullKernelPsi0_def]
    calc Real.exp c * (2 * Real.exp (-c) * fullKernelR0 Bν c Bβ Bβν Bβx Bβxν)
        = 2 * (Real.exp c * Real.exp (-c)) * fullKernelR0 Bν c Bβ Bβν Bβx Bβxν := by ring
      _ = 2 * fullKernelR0 Bν c Bβ Bβν Bβx Bβxν := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  obtain ⟨hV_dec, hu_lt⟩ := lemma_V_bound hBν hc h0 h0ν h0x h0xν hβ hkHat hε_pos hε_le herr
    hsol hu0_init (by linarith)
  refine ⟨fun t ht ↦ ?_, hu_lt⟩
  obtain ⟨hw_t, hwx_t⟩ :=
    backsteppingTransform_continuousOn_x hkHat.1 hsol ht (abs_le.mp (hu_lt t ht).le)
  calc targetNormSq w t ≤ 2 * lyapV c w t := targetNormSq_le_two_lyapV hc.le w t hw_t hwx_t
    _ ≤ (2 * lyapV c w 0) * Real.exp (-(c / 2) * t) :=
        (mul_le_mul_of_nonneg_left (hV_dec t ht) zero_le_two).trans_eq (by ring)
    _ ≤ (Real.exp c * targetNormSq w 0) * Real.exp (-(c / 2) * t) :=
        mul_le_mul_of_nonneg_right (two_lyapV_le_exp_targetNormSq hc.le w 0 hw0_c hwx0_c)
          (Real.exp_pos _).le

end TargetStability

/-! ### 4. $H^1$ Norm Equivalence (`lemma:equiv_norm_target_base`) -/

section NormEquivalence

private lemma abs_le_of_sub_le {a b M ε : ℝ} (hb : |b| ≤ M) (hab : |b - a| ≤ ε) :
    |a| ≤ M + ε := by
  have h := abs_sub_le a b 0; rw [sub_zero, sub_zero, abs_sub_comm] at h; linarith

private lemma l1_sq_le_l2Sq {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, |b x|) ^ 2 ≤ l2Sq b := by
  have hb2 := ii_Icc (hb.fun_pow 2)
  have hb1 := ii_Icc hb.abs
  set A := ∫ x in (0 : ℝ)..1, b x ^ 2
  set B := ∫ x in (0 : ℝ)..1, |b x|
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (|b x| - B) ^ 2 :=
    integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [integral_congr (g := fun x ↦ b x ^ 2 - 2 * B * |b x| + B ^ 2)
      (fun _ _ ↦ by rw [sub_sq, sq_abs]; ring),
    integral_add (hb2.sub (hb1.const_mul (2 * B))) intervalIntegrable_const,
    integral_sub hb2 (hb1.const_mul (2 * B)), integral_const_mul, integral_const,
    sub_zero, smul_eq_mul, one_mul] at hnn
  rw [l2Sq_apply]; change 0 ≤ A - 2 * B * B + B ^ 2 at hnn; linarith

private lemma conv_sq_le_l2Sq {K b : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) {CK : ℝ} (hCK : ∀ x ∈ Icc (0 : ℝ) 1, |K x| ≤ CK)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..x, K (x - y) * b y) ^ 2 ≤ CK ^ 2 * l2Sq b := by
  have hCK0 : 0 ≤ CK := (abs_nonneg _).trans (hCK 0 ⟨le_rfl, zero_le_one⟩)
  have h1 := abs_conv_le_integral hK hb hb.abs hCK (fun _ _ ↦ le_rfl) hx
  rw [integral_const_mul] at h1
  have hadd := integral_add_adjacent_intervals (μ := volume)
    (hb.abs.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable
    (hb.abs.mono (uIcc_subset_Icc hx ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
  have hnn : 0 ≤ ∫ y in x..1, |b y| := integral_nonneg (μ := volume) hx.2 fun _ _ ↦ abs_nonneg _
  have hbx : (∫ y in (0 : ℝ)..x, |b y|) ≤ ∫ y in (0 : ℝ)..1, |b y| := by linarith only [hadd, hnn]
  have hcs := l1_sq_le_l2Sq hb
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left hbx hCK0)) 2
  rw [sq_abs, mul_pow] at hsq; exact hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg CK))

private lemma l2Sq_add_conv_le {a K b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hK : ContinuousOn K (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    {CK : ℝ} (hCK : ∀ x ∈ Icc (0 : ℝ) 1, |K x| ≤ CK) :
    l2Sq (fun x ↦ a x + ∫ y in (0 : ℝ)..x, K (x - y) * b y) ≤
      2 * l2Sq a + 2 * CK ^ 2 * l2Sq b := by
  have hi1 := ii_Icc (cmul 2 (ha.fun_pow 2))
  have hi2 := intervalIntegrable_const (c := 2 * CK ^ 2 * l2Sq b) (a := (0 : ℝ)) (b := 1)
    (μ := volume)
  have hm := integral_mono_on zero_le_one
    (ii_Icc ((ha.fun_add (continuousOn_conv_Icc hK hb)).fun_pow 2)) (hi1.add hi2) fun x hx ↦ by
      linarith [two_mul_sq_add_le (a x) (∫ y in (0 : ℝ)..x, K (x - y) * b y),
        conv_sq_le_l2Sq hK hb hCK hx]
  simpa [integral_add hi1 hi2, integral_const_mul, ← l2Sq_apply] using hm

private lemma l2Sq_add_mul_conv_le {a Kx b : ℝ → ℝ} {K0 C0 Cx : ℝ}
    (ha : ContinuousOn a (Icc 0 1)) (hKx : ContinuousOn Kx (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) (hC0 : |K0| ≤ C0)
    (hCx : ∀ x ∈ Icc (0 : ℝ) 1, |Kx x| ≤ Cx) :
    l2Sq (fun x ↦ a x + K0 * b x + ∫ y in (0 : ℝ)..x, Kx (x - y) * b y) ≤
      4 * l2Sq a + (2 * C0 ^ 2 + 4 * Cx ^ 2) * l2Sq b := by
  have hi1 := ii_Icc (cmul 4 (ha.fun_pow 2))
  have hi2 := ii_Icc (cmul (2 * C0 ^ 2) (hb.fun_pow 2))
  have hi3 := intervalIntegrable_const (c := 4 * Cx ^ 2 * l2Sq b) (a := (0 : ℝ)) (b := 1)
    (μ := volume)
  have hm := integral_mono_on zero_le_one
    (ii_Icc (((ha.fun_add (cmul K0 hb)).fun_add (continuousOn_conv_Icc hKx hb)).fun_pow 2))
    ((hi1.add hi2).add hi3) fun x hx ↦ by
    have hK02 : K0 ^ 2 ≤ C0 ^ 2 := (sq_abs K0).symm.trans_le ((sq_abs C0).symm ▸
      pow_le_pow_left₀ (abs_nonneg _) (hC0.trans (le_abs_self C0)) 2)
    have hKb : (K0 * b x) ^ 2 ≤ C0 ^ 2 * b x ^ 2 :=
      (mul_pow K0 (b x) 2).symm ▸ mul_le_mul_of_nonneg_right hK02 (sq_nonneg _)
    set B := ∫ y in (0 : ℝ)..x, Kx (x - y) * b y
    have h1 := two_mul_sq_add_le (a x + B) (K0 * b x)
    rw [show a x + B + K0 * b x = a x + K0 * b x + B by ring] at h1
    linarith [h1, two_mul_sq_add_le (a x) B, conv_sq_le_l2Sq hKx hb hCx hx, hKb]
  rw [integral_add (hi1.add hi2) hi3, integral_add hi1 hi2, integral_const_mul,
    integral_const_mul, integral_const, sub_zero, smul_eq_mul, one_mul,
    ← l2Sq_apply, ← l2Sq_apply, ← l2Sq_apply] at hm; linarith

private lemma l2Sq_congr {f g : ℝ → ℝ} (h : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x) :
    l2Sq f = l2Sq g := by
  rw [l2Sq_apply, l2Sq_apply]
  exact integral_congr fun x hx ↦ by rw [h _ (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)]

/-- Lemma `\ref{lemma:equiv_norm_target_base}`: equivalence of the plant $H^1$ norm
`plantNormSq u t` and the full-kernel target $H^1$ norm `targetNormSq w t` whenever
`|u 0 t| ≤ Bν` and `ε ≤ 1`. -/
theorem lemma_equiv_norm_target_base {Bν Bβ Bβν Bβx Bβxν ε : ℝ}
    {β kHat u : ℝ → ℝ → ℝ} (hβ : HasRectC11Bounds Bν Bβ Bβν Bβx Bβxν β)
    (hkHat : HasRectC11Regularity Bν kHat) (hε_le : ε ≤ 1)
    (herr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |backsteppingKernel β x ν - kHat x ν| ≤ ε ∧
        |dx (backsteppingKernel β) x ν - dx kHat x ν| ≤ ε)
    (hsol : IsClosedLoopPlantSolution β kHat u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hu0 : |u 0 t| ≤ Bν) :
    let w := backsteppingTransform kHat u
    targetNormSq w t ≤ fullKernelDelta Bβ Bβx * plantNormSq u t ∧
      plantNormSq u t ≤ fullKernelRho Bβ Bβx * targetNormSq w t := by
  intro w; set k := backsteppingKernel β; set lHat := inverseKernel kHat; set ν := u 0 t
  have hν : ν ∈ Icc (-Bν) Bν := abs_le.mp hu0
  have hBβ : 0 ≤ Bβ := (abs_nonneg _).trans (hβ.2 0 ⟨le_rfl, zero_le_one⟩ ν hν).1
  have hBβx : 0 ≤ Bβx := (abs_nonneg _).trans (hβ.2 0 ⟨le_rfl, zero_le_one⟩ ν hν).2.2.1
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (herr 0 ⟨le_rfl, zero_le_one⟩ ν hν).1
  have hu_t := slice_u_Ici (isClosedLoopPlantSolution_continuousOn hsol) ht
  have hux_t := slice_u_Ici (isClosedLoopPlantSolution_dx_continuousOn hsol) ht
  obtain ⟨hw_t, hwx_t⟩ := backsteppingTransform_continuousOn_x hkHat.1 hsol ht hν
  change ContinuousOn (fun x ↦ w x t) (Icc 0 1) at hw_t
  change ContinuousOn (fun x ↦ dx w x t) (Icc 0 1) at hwx_t
  have hk_sl := slice_left_continuousOn hkHat.1 hν
  have hkx_sl := slice_left_continuousOn hkHat.2.1 hν
  have hl_sl := slice_left_continuousOn (inverseKernel_continuousOn hkHat.1) hν
  have hlx_sl := slice_left_continuousOn
    (dx_inverseKernel_continuousOn hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1) hν
  let kHatBar : ℝ := 1 + Bβ * Real.exp Bβ
  let kHatXBar : ℝ := 1 + (Bβx + Bβ ^ 2 * Real.exp Bβ + Bβx * Bβ * Real.exp Bβ)
  let lHatBar : ℝ := (Bβ + (1 + Bβ)) * Real.exp (1 + Bβ)
  let lHatXBar : ℝ := kHatXBar + kHatBar * lHatBar + kHatXBar * lHatBar
  have hk_all r (hr : r ∈ Icc (0 : ℝ) 1) η (hη : η ∈ Icc (-Bν) Bν) : |kHat r η| ≤ kHatBar :=
    (abs_le_of_sub_le ((backsteppingKernel_abs_le hβ.1.1 (fun a ha b hb ↦ (hβ.2 a ha b hb).1)
      hr hη).trans (mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ hr) hBβ))
      ((herr r hr η hη).1.trans hε_le)).trans_eq (by dsimp [kHatBar]; ring)
  have hkx_all r (hr : r ∈ Icc (0 : ℝ) 1) η (hη : η ∈ Icc (-Bν) Bν) :
      |dx kHat r η| ≤ kHatXBar := by
    have h1 : |dx k r η| ≤ Bβx + Bβ ^ 2 * Real.exp Bβ + Bβx * Bβ * Real.exp Bβ :=
      ((backsteppingKernel_dx_abs_le hβ.1.1 hβ.1.2.1 hβ.1.2.2.2.2.1
        (fun a ha b hb ↦ (hβ.2 a ha b hb).1) (fun a ha b hb ↦ (hβ.2 a ha b hb).2.2.1)
        hr hη).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_mul_le_exp hBβ hr)
          (by positivity)))).trans_eq (by ring)
    exact (abs_le_of_sub_le h1 ((herr r hr η hη).2.trans hε_le)).trans_eq (by
      dsimp [kHatXBar]; ring)
  have hl_all r (hr : r ∈ Icc (0 : ℝ) 1) η (hη : η ∈ Icc (-Bν) Bν) : |lHat r η| ≤ lHatBar := by
    have h1 : (1 + Bβ) * ε * r ≤ 1 + Bβ := (mul_le_of_le_one_right (mul_nonneg (by linarith) hε0)
      hr.2).trans (mul_le_of_le_one_right (by linarith) hε_le)
    have h2 : (1 + Bβ) * ε ≤ 1 + Bβ := mul_le_of_le_one_right (by linarith) hε_le
    refine (inverseKernel_abs_le hβ.1.1 hkHat.1 (fun a ha b hb ↦ (hβ.2 a ha b hb).1)
      (fun a ha b hb ↦ (herr a ha b hb).1) hr hη).trans ?_
    dsimp [lHatBar]; gcongr
  have hw_eq : l2Sq (fun x ↦ w x t) =
      l2Sq (fun x ↦ u x t + ∫ y in (0 : ℝ)..x, (-kHat (x - y) ν) * u y t) :=
    l2Sq_congr fun x _ ↦ by
      dsimp only [w]; rw [backsteppingTransform_apply, sub_eq_add_neg, ← integral_neg]
      exact congrArg (u x t + ·) (integral_congr fun _ _ ↦ by ring)
  have hwx_eq : l2Sq (fun x ↦ dx w x t) = l2Sq (fun x ↦ dx u x t + (-kHat 0 ν) * u x t +
      ∫ y in (0 : ℝ)..x, (-dx kHat (x - y) ν) * u y t) := l2Sq_congr fun x hx ↦ by
    have hcw : EqOn (fun ξ ↦ w ξ t)
        ((fun ξ ↦ u ξ t) - fun ξ ↦ ∫ y in (0 : ℝ)..ξ, kHat (ξ - y) ν * u y t) (Icc 0 1) :=
      fun ξ _ ↦ by dsimp only [w]; rw [backsteppingTransform_apply]; rfl
    have hd := (isClosedLoopPlantSolution_hasDerivWithinAt_dx hsol hx ht).sub
      (hasDerivWithinAt_conv_left_Icc hk_sl hkx_sl
        (fun ξ hξ ↦ hkHat.2.2.2.2.1 ξ hξ ν hν) hu_t hx)
    rw [dx_apply, (hd.congr hcw (hcw hx)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx),
      sub_eq_add_neg, neg_add, ← neg_mul, ← add_assoc, ← integral_neg]
    exact congrArg (fun z ↦ dx u x t + (-kHat 0 ν) * u x t + z) (integral_congr fun _ _ ↦ by ring)
  have hw_l2 := hw_eq.trans_le (l2Sq_add_conv_le hu_t hk_sl.neg hu_t
    fun x hx ↦ (abs_neg _).trans_le (hk_all x hx ν hν))
  have hwx_l2 := hwx_eq.trans_le (l2Sq_add_mul_conv_le hux_t hkx_sl.neg hu_t
    ((abs_neg _).trans_le (hk_all 0 ⟨le_rfl, zero_le_one⟩ ν hν))
    fun x hx ↦ (abs_neg _).trans_le (hkx_all x hx ν hν))
  have hDelta : targetNormSq w t ≤ fullKernelDelta Bβ Bβx * plantNormSq u t := by
    rw [targetNormSq_apply, plantNormSq_apply, fullKernelDelta_def]
    have := sq_nonneg (u 0 t); have := l2Sq_nonneg (fun x ↦ u x t)
    have := l2Sq_nonneg (fun x ↦ dx u x t)
    have hrem : 0 ≤ (6 + 4 * kHatBar ^ 2 + 4 * kHatXBar ^ 2) * u 0 t ^ 2 +
        4 * l2Sq (fun x ↦ u x t) +
        (2 + 4 * kHatBar ^ 2 + 4 * kHatXBar ^ 2) * l2Sq (fun x ↦ dx u x t) := by positivity
    linarith
  have hu_eq : l2Sq (fun x ↦ u x t) =
      l2Sq (fun x ↦ w x t + ∫ y in (0 : ℝ)..x, lHat (x - y) ν * w y t) := l2Sq_congr fun x hx ↦ by
    dsimp only [w, lHat]
    rw [backsteppingTransform_inverse_eq hkHat.1 rfl hu_t hν hx, backsteppingTransform_zero]
  have hux_eq : l2Sq (fun x ↦ dx u x t) = l2Sq (fun x ↦ dx w x t + lHat 0 ν * w x t +
      ∫ y in (0 : ℝ)..x, dx lHat (x - y) ν * w y t) := l2Sq_congr fun x hx ↦ by
    have hc0 : EqOn (fun ξ ↦ u ξ t)
        (fun ξ ↦ w ξ t + ∫ y in (0 : ℝ)..ξ, lHat (ξ - y) ν * w y t) (Icc 0 1) := fun ξ hξ ↦ by
      dsimp only [w, lHat]
      rw [backsteppingTransform_inverse_eq hkHat.1 rfl hu_t hν hξ, backsteppingTransform_zero]
    have hd_inv := (w_hasDeriv_dx hkHat.1 hsol ht hν hx).add
      (hasDerivWithinAt_conv_left_Icc hl_sl hlx_sl (fun ξ hξ ↦ by
        rw [dx_inverseKernel_formula hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1 hξ hν]
        exact inverseKernel_hasDerivWithinAt_dx hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1 hξ hν)
        hw_t hx)
    rw [dx_apply, (hd_inv.congr hc0 (hc0 hx)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx),
      add_assoc]
  have hu_l2 := hu_eq.trans_le (l2Sq_add_conv_le hw_t hl_sl hw_t fun x hx ↦ hl_all x hx ν hν)
  have hlx_bd x (hx : x ∈ Icc (0 : ℝ) 1) : |dx lHat x ν| ≤ lHatXBar :=
    dx_inverseKernel_abs_le hkHat.1 hkHat.2.1 hkHat.2.2.2.2.1 hk_all hkx_all hl_all hx hν
  have hux_l2 := hux_eq.trans_le (l2Sq_add_mul_conv_le hwx_t hlx_sl hw_t
    (hl_all 0 ⟨le_rfl, zero_le_one⟩ ν hν) hlx_bd)
  have hu0_ag : u 0 t ^ 2 ≤ targetNormSq w t := by
    have hag := (agmon_ineq_zero_of_one hw_t hwx_t
      (fun x hx ↦ w_hasDeriv_dx hkHat.1 hsol ht hν hx) (backsteppingTransform_one hsol ht)).2
    dsimp only [w] at hag; rwa [backsteppingTransform_zero, ← targetNormSq_apply] at hag
  have hRho : plantNormSq u t ≤ fullKernelRho Bβ Bβx * targetNormSq w t := by
    rw [plantNormSq_apply, targetNormSq_apply, fullKernelRho_def]
    have := l2Sq_nonneg (fun x ↦ w x t); have := l2Sq_nonneg (fun x ↦ dx w x t)
    have hrem : 0 ≤ 4 * l2Sq (fun x ↦ w x t) +
        (2 + 4 * lHatBar ^ 2 + 4 * lHatXBar ^ 2) * l2Sq (fun x ↦ dx w x t) := by positivity
    rw [targetNormSq_apply] at hu0_ag; linarith
  exact ⟨hDelta, hRho⟩

end NormEquivalence

/-! ### 5. Main Local Stabilization Theorems and Non-Vacuity Witnesses -/

section FullKernelStability

/-- Theorem `\ref{theorem:loc_stability_base}`: local $H^1$ exponential stabilization of the
closed-loop transport PDE with nonlinear recirculation by any `C^{1,1}` kernel approximator `k̂`
within accuracy `ε ∈ (0, fullKernelEpsStar)`. -/
theorem theorem_loc_stability_base {K Bν Bβ Bβν Bβx Bβxν c : ℝ} (_hK : 0 < K) (hBν : 0 < Bν)
    (hBβ : 0 < Bβ) (hBβν : 0 < Bβν) (hBβx : 0 < Bβx) (hBβxν : 0 < Bβxν) (hc : 0 < c)
    {β kHat u : ℝ → ℝ → ℝ}
    (hβ : HasGlobalC1Regularity β ∧ IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (fullKernelEpsStar c Bβ Bβν Bβx Bβxν))
    (hkHat : HasRectC11Regularity Bν kHat)
    (herr : let k := backsteppingKernel β; ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |k x ν - kHat x ν| + |dnu Bν k x ν - dnu Bν kHat x ν| +
        |dxnu Bν k x ν - dxnu Bν kHat x ν| + |dx k x ν - dx kHat x ν| < ε)
    (hsol : IsClosedLoopPlantSolution β kHat u)
    (hu0_init : plantNormSq u 0 ≤ fullKernelOmega0 Bν c Bβ Bβν Bβx Bβxν) :
    ∀ t ∈ Ici (0 : ℝ),
      plantNormSq u t ≤ fullKernelM c Bβ Bβx * plantNormSq u 0 * Real.exp (-(c / 2) * t) := by
  have hu0_abs : |u 0 0| ≤ Bν := by
    rw [fullKernelOmega0_def, plantNormSq_apply] at hu0_init
    have hmin := min_le_right (fullKernelPsi0 Bν c Bβ Bβν Bβx Bβxν / fullKernelDelta Bβ Bβx)
      (Bν ^ 2)
    have hU0_sq : u 0 0 ^ 2 ≤ Bν ^ 2 := by
      linarith [hu0_init, hmin, l2Sq_nonneg (fun x ↦ u x 0), l2Sq_nonneg (fun x ↦ dx u x 0)]
    nlinarith [abs_nonneg (u 0 0), sq_abs (u 0 0), hBν]
  have hε_le1 : ε ≤ 1 := hε.2.le.trans (fullKernelEpsStar_le_one c Bβ Bβν Bβx Bβxν)
  have herr2 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-Bν) Bν,
      |backsteppingKernel β x ν - kHat x ν| ≤ ε ∧
        |dx (backsteppingKernel β) x ν - dx kHat x ν| ≤ ε := fun x hx ν hν ↦ by
    have hlt := (herr x hx ν hν).le
    have := abs_nonneg (backsteppingKernel β x ν - kHat x ν)
    have := abs_nonneg (dnu Bν (backsteppingKernel β) x ν - dnu Bν kHat x ν)
    have := abs_nonneg (dxnu Bν (backsteppingKernel β) x ν - dxnu Bν kHat x ν)
    have := abs_nonneg (dx (backsteppingKernel β) x ν - dx kHat x ν)
    exact ⟨by linarith, by linarith⟩
  have hw0_le := (lemma_equiv_norm_target_base hβ.2.1 hkHat hε_le1 herr2 hsol le_rfl hu0_abs).1
  have hDelta_le : fullKernelDelta Bβ Bβx * plantNormSq u 0 ≤
      fullKernelPsi0 Bν c Bβ Bβν Bβx Bβxν := (mul_le_mul_of_nonneg_left
    (hu0_init.trans (fullKernelOmega0_def Bν c Bβ Bβν Bβx Bβxν ▸ min_le_left _ _))
    (fullKernelDelta_pos Bβ Bβx).le).trans_eq
    (mul_div_cancel₀ _ (fullKernelDelta_pos Bβ Bβx).ne')
  obtain ⟨hw_dec, hu_lt⟩ := lemma_local_stability_target hBν hc hBβ.le hBβν.le hBβx.le hBβxν.le
    hβ.2.1 hkHat hε.1 hε.2.le (fun x hx ν hν ↦ (herr x hx ν hν).le) hsol (abs_le.mp hu0_abs)
    (hw0_le.trans hDelta_le)
  intro t ht
  calc plantNormSq u t
      ≤ fullKernelRho Bβ Bβx * targetNormSq (backsteppingTransform kHat u) t :=
        (lemma_equiv_norm_target_base hβ.2.1 hkHat hε_le1 herr2 hsol ht (hu_lt t ht).le).2
    _ ≤ fullKernelRho Bβ Bβx * (Real.exp c * targetNormSq (backsteppingTransform kHat u) 0 *
          Real.exp (-(c / 2) * t)) :=
        mul_le_mul_of_nonneg_left (hw_dec t ht) (fullKernelRho_pos Bβ Bβx).le
    _ ≤ fullKernelRho Bβ Bβx * (Real.exp c * (fullKernelDelta Bβ Bβx * plantNormSq u 0) *
          Real.exp (-(c / 2) * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw0_le (Real.exp_pos c).le) (Real.exp_pos _).le)
          (fullKernelRho_pos Bβ Bβx).le
    _ = fullKernelM c Bβ Bβx * plantNormSq u 0 * Real.exp (-(c / 2) * t) := by
        rw [fullKernelM_def, fullKernelF_def]; ring

/-- Closed-loop DeepONet variant of `\ref{theorem:loc_stability_base}`, constructing a single
uniform DeepONet `(sensors, D)` via `theorem_NO_k_uniform` that exponentially stabilizes every
gain `β` in `IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν`. -/
theorem theorem_loc_stability_base_deepONet {K Bν Bβ Bβν Bβx Bβxν c : ℝ} (hK : 0 < K)
    (hBν : 0 < Bν) (hBβ : 0 < Bβ) (hBβν : 0 < Bβν) (hBβx : 0 < Bβx) (hBβxν : 0 < Bβxν)
    (hc : 0 < c) {ε : ℝ} (hε : ε ∈ Ioo 0 (fullKernelEpsStar c Bβ Bβν Bβx Bβxν)) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧ ∀ m ≥ mStar, ∀ p ≥ pStar,
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin 2)) (D : DeepOperator.DeepONet (m * 1) 2 1 p),
        (∀ j, sensors j ∈ DeepOperator.rectBox 0 1 (-Bν) Bν) ∧
        ∀ β : ℝ → ℝ → ℝ, HasGlobalC1Regularity β → IsAdmissibleGainFull K Bν Bβ Bβν Bβx Bβxν β →
          ∀ u : ℝ → ℝ → ℝ, IsClosedLoopPlantSolution β (evalDeepONetKernel sensors D β) u →
            plantNormSq u 0 ≤ fullKernelOmega0 Bν c Bβ Bβν Bβx Bβxν →
              ∀ t ∈ Ici (0 : ℝ), plantNormSq u t ≤
                fullKernelM c Bβ Bβx * plantNormSq u 0 * Real.exp (-(c / 2) * t) := by
  obtain ⟨mStar, pStar, hm, hp, happrox⟩ := theorem_NO_k_uniform hK hBν hBβ hBβν hBβx hBβxν hε.1
  refine ⟨mStar, pStar, hm, hp, fun m hm' p hp' ↦ ?_⟩
  obtain ⟨sensors, D, hsens, hall⟩ := happrox m hm' p hp'
  exact ⟨sensors, D, hsens, fun β hglob hadm u hsol hu0_init ↦
    let ⟨_, hkHat_reg, herr⟩ := hall β hadm
    theorem_loc_stability_base hK hBν hBβ hBβν hBβx hBβxν hc ⟨hglob, hadm⟩ hε
      hkHat_reg herr hsol hu0_init⟩

private lemma derivWithin_const0 {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) x = 0 :=
  (hasDerivWithinAt_const x (Icc a b) 0).derivWithin (uniqueDiffOn_Icc hab x hx)
private lemma zero_fun_derivs {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (-1 : ℝ) 1) :
    dx (fun _ _ : ℝ ↦ 0) x ν = 0 ∧ dnu 1 (fun _ _ : ℝ ↦ 0) x ν = 0 ∧
      dxnu 1 (fun _ _ : ℝ ↦ 0) x ν = 0 := by
  have hdx r (hr : r ∈ Icc (0 : ℝ) 1) (η : ℝ) : dx (fun _ _ : ℝ ↦ 0) r η = 0 :=
    derivWithin_const0 zero_lt_one hr
  refine ⟨hdx x hx ν, derivWithin_const0 (by norm_num) hν, ?_⟩
  rw [dxnu_apply, derivWithin_congr (fun η _ ↦ hdx x hx η) (hdx x hx ν)]
  exact derivWithin_const0 (by norm_num) hν
private lemma zero_fun_hasRectC11 : HasRectC11Regularity 1 (fun _ _ : ℝ ↦ 0) :=
  ⟨continuousOn_const, (continuousOn_const (c := (0 : ℝ))).congr fun _ p ↦ (zero_fun_derivs
      p.1 p.2).1, (continuousOn_const (c := (0 : ℝ))).congr fun _ p ↦ (zero_fun_derivs
      p.1 p.2).2.1, (continuousOn_const (c := (0 : ℝ))).congr fun _ p ↦ (zero_fun_derivs
      p.1 p.2).2.2,
    fun x hx _ hν ↦ (zero_fun_derivs hx hν).1.symm ▸ hasDerivWithinAt_const x (Icc 0 1) 0,
    fun _ hx ν hν ↦ (zero_fun_derivs hx hν).2.1.symm ▸ hasDerivWithinAt_const ν (Icc (-1) 1) 0,
    fun _ hx ν hν ↦ (zero_fun_derivs hx hν).2.2.symm ▸ (hasDerivWithinAt_const ν (Icc (-1) 1) 0
      ).congr (fun _ hη ↦ (zero_fun_derivs hx hη).1) (zero_fun_derivs hx hν).1⟩
private lemma zero_gain_admissible :
    HasGlobalC1Regularity (fun _ _ : ℝ ↦ 0) ∧
      IsAdmissibleGainFull 1 1 1 1 1 1 (fun _ _ : ℝ ↦ 0) := by
  refine ⟨contDiffOn_const, ⟨zero_fun_hasRectC11, fun x hx ν hν ↦ ?_⟩,
    fun _ _ _ _ _ _ _ _ ↦ by simp,
    fun _ hx₁ _ hν₁ _ hx₂ _ hν₂ ↦ by
      rw [(zero_fun_derivs hx₁ hν₁).2.1, (zero_fun_derivs hx₂ hν₂).2.1]; simp,
    fun _ hx₁ _ hν₁ _ hx₂ _ hν₂ ↦ by
      rw [(zero_fun_derivs hx₁ hν₁).1, (zero_fun_derivs hx₂ hν₂).1]; simp,
    fun _ hx₁ _ hν₁ _ hx₂ _ hν₂ ↦ by
      rw [(zero_fun_derivs hx₁ hν₁).2.2, (zero_fun_derivs hx₂ hν₂).2.2]; simp⟩
  rw [(zero_fun_derivs hx hν).1, (zero_fun_derivs hx hν).2.1, (zero_fun_derivs hx hν).2.2]
  norm_num

/-- Non-vacuity witness 1 for `\ref{theorem:loc_stability_base}`: the equilibrium `β ≡ 0, u ≡ 0`
stabilized by a uniform `DeepONet` approximator from `theorem_loc_stability_base_deepONet`. -/
theorem theorem_loc_stability_base_nonvacuity_zero :
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    ∃ (m p : ℕ) (sensors : Fin m → EuclideanSpace ℝ (Fin 2))
      (D : DeepOperator.DeepONet (m * 1) 2 1 p),
      let kHat := evalDeepONetKernel sensors D β
      HasGlobalC1Regularity β ∧ IsAdmissibleGainFull 1 1 1 1 1 1 β ∧
      IsClosedLoopPlantSolution β kHat u ∧ plantNormSq u 0 ≤ fullKernelOmega0 1 1 1 1 1 1 ∧
      ∀ t ∈ Ici (0 : ℝ),
        plantNormSq u t ≤ fullKernelM 1 1 1 * plantNormSq u 0 * Real.exp (-(1 / 2 : ℝ) * t) := by
  intro β u
  have hε_pos := fullKernelEpsStar_pos (Bβ := 1) (Bβν := 1) (Bβx := 1) (Bβxν := 1)
    zero_lt_one zero_le_one zero_le_one
  obtain ⟨mStar, pStar, _, _, happrox⟩ := theorem_loc_stability_base_deepONet zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    ⟨half_pos hε_pos, half_lt_self hε_pos⟩
  obtain ⟨sensors, D, _, hstab⟩ := happrox mStar le_rfl pStar le_rfl
  obtain ⟨hglob, hadm⟩ := zero_gain_admissible
  have hsol : IsClosedLoopPlantSolution β (evalDeepONetKernel sensors D β) u :=
    ⟨contDiffOn_const, fun x hx t ht ↦ by
      rw [dx_apply, (hasDerivWithinAt_const t (Ici 0) 0).derivWithin (uniqueDiffOn_Ici 0 t ht),
        derivWithin_const0 zero_lt_one hx]; simp [β],
      fun _ _ ↦ by simp [u, feedbackControl_apply]⟩
  have h0 : plantNormSq u 0 = 0 := by
    rw [plantNormSq_apply, l2Sq_apply, l2Sq_apply]; simp [u, dx_apply]
  have hu0 : plantNormSq u 0 ≤ fullKernelOmega0 1 1 1 1 1 1 := h0.symm ▸ (fullKernelOmega0_pos
    (Bβν := 1) (Bβx := 1) (Bβxν := 1) zero_lt_one zero_lt_one zero_le_one).le
  exact ⟨mStar, pStar, sensors, D, hglob, hadm, hsol, hu0, hstab β hglob hadm u hsol hu0⟩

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
  exact ⟨(HasDerivAt.comp (h := fun ξ ↦ 1 - (ξ + t)) x hd hx).congr_deriv (by ring),
    (HasDerivAt.comp (h := fun τ ↦ 1 - (x + τ)) t hd ht).congr_deriv (by ring)⟩

private lemma zero_backsteppingKernel_derivs {x ν : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hν : ν ∈ Icc (-1 : ℝ) 1) : let k := backsteppingKernel (fun _ _ : ℝ ↦ 0)
    k x ν = 0 ∧ dx k x ν = 0 ∧ dnu 1 k x ν = 0 ∧ dxnu 1 k x ν = 0 := by
  have hk_z r (hr : r ∈ Icc (0 : ℝ) 1) η (hη : η ∈ Icc (-1 : ℝ) 1) :
      backsteppingKernel (fun _ _ : ℝ ↦ 0) r η = 0 := by
    simpa using backsteppingKernel_abs_le (Bν := 1) (Bβ := 0) continuousOn_const
      (fun _ _ _ _ ↦ by simp) hr hη
  have hdx_z r (hr : r ∈ Icc (0 : ℝ) 1) η (hη : η ∈ Icc (-1 : ℝ) 1) :
      dx (backsteppingKernel (fun _ _ : ℝ ↦ 0)) r η = 0 := by
    rw [dx_apply, derivWithin_congr (fun ξ hξ ↦ hk_z ξ hξ η hη) (hk_z r hr η hη)]
    exact derivWithin_const0 zero_lt_one hr
  refine ⟨hk_z x hx ν hν, hdx_z x hx ν hν, ?_, ?_⟩
  · rw [dnu_apply, derivWithin_congr (fun η hη ↦ hk_z x hx η hη) (hk_z x hx ν hν)]
    exact derivWithin_const0 (by norm_num) hν
  · rw [dxnu_apply, derivWithin_congr (fun η hη ↦ hdx_z x hx η hη) (hdx_z x hx ν hν)]
    exact derivWithin_const0 (by norm_num) hν

/-- Non-vacuity witness 2 for `\ref{theorem:loc_stability_base}`: a strictly nonzero `C^∞`
travelling-wave solution `u(x, t) = δ * expNegInvGlue (1 - (x + t))` with `u 0 0 > 0`
and `plantNormSq u 0 > 0` satisfying `plantNormSq u 0 ≤ fullKernelOmega0` and decay. -/
theorem theorem_loc_stability_base_nonvacuity_nonzero :
    ∃ (β kHat u : ℝ → ℝ → ℝ),
      HasGlobalC1Regularity β ∧ IsAdmissibleGainFull 1 1 1 1 1 1 β ∧
      HasRectC11Regularity 1 kHat ∧ IsClosedLoopPlantSolution β kHat u ∧
      0 < u 0 0 ∧ 0 < plantNormSq u 0 ∧ plantNormSq u 0 ≤ fullKernelOmega0 1 1 1 1 1 1 ∧
      ∀ t ∈ Ici (0 : ℝ),
        plantNormSq u t ≤ fullKernelM 1 1 1 * plantNormSq u 0 * Real.exp (-(1 / 2 : ℝ) * t) := by
  let β : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let kHat : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let uBase : ℝ → ℝ → ℝ := fun x t ↦ expNegInvGlue (1 - (x + t))
  let δ : ℝ := Real.sqrt (fullKernelOmega0 1 1 1 1 1 1 / (plantNormSq uBase 0 + 1))
  let u : ℝ → ℝ → ℝ := fun x t ↦ δ * uBase x t
  have hOm0_pos := fullKernelOmega0_pos (Bν := 1) (c := 1) (Bβ := 1) (Bβν := 1) (Bβx := 1)
    (Bβxν := 1) zero_lt_one zero_lt_one zero_le_one
  have hBase_nn : 0 ≤ plantNormSq uBase 0 := by
    rw [plantNormSq_apply]
    linarith [sq_nonneg (uBase 0 0), l2Sq_nonneg (fun x ↦ uBase x 0),
      l2Sq_nonneg (fun x ↦ dx uBase x 0)]
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hOm0_pos (by linarith))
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
    change derivWithin (fun ξ ↦ u ξ t) (Icc 0 1) x = _ at hdu; rw [dx_apply, hdu, hBase_dx hx]
  have hsol : IsClosedLoopPlantSolution β kHat u :=
    ⟨hU_cd, fun x hx t ht ↦ by
      have hdt := ((expNegInvGlue_shift_deriv x t).2.const_mul δ).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 t ht)
      change derivWithin (fun τ ↦ u x τ) (Ici 0) t = _ at hdt
      rw [hdt, hU_dx hx, hBase_dx hx]; simp [β], fun t ht ↦ by
        dsimp [u, uBase, kHat]
        rw [feedbackControl_apply,
          expNegInvGlue.zero_of_nonpos (by linarith [show 0 ≤ t from ht])]; simp⟩
  have hu00_pos : 0 < u 0 0 := by
    dsimp [u, uBase]; rw [add_zero, sub_zero]
    exact mul_pos hδ_pos (expNegInvGlue.pos_of_pos zero_lt_one)
  have hp_pos : 0 < plantNormSq u 0 := by
    rw [plantNormSq_apply]
    linarith [sq_pos_of_pos hu00_pos, l2Sq_nonneg (fun x ↦ u x 0), l2Sq_nonneg (fun x ↦ dx u x 0)]
  have hp_le : plantNormSq u 0 ≤ fullKernelOmega0 1 1 1 1 1 1 := by
    have h1 : l2Sq (fun x ↦ u x 0) = δ ^ 2 * l2Sq (fun x ↦ uBase x 0) := by
      rw [l2Sq_apply, l2Sq_apply, ← integral_const_mul]
      exact integral_congr fun _ _ ↦ by dsimp [u]; ring
    have h2 : l2Sq (fun x ↦ dx u x 0) = δ ^ 2 * l2Sq (fun x ↦ dx uBase x 0) := by
      rw [l2Sq_apply, l2Sq_apply, ← integral_const_mul]; exact integral_congr fun x hx ↦ by
        rw [hU_dx (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)]; ring
    have hp_eq : plantNormSq u 0 = δ ^ 2 * plantNormSq uBase 0 := by
      rw [plantNormSq_apply, plantNormSq_apply, h1, h2]; dsimp [u]; ring
    rw [hp_eq, Real.sq_sqrt (div_pos hOm0_pos (by linarith)).le, div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]; nlinarith [hOm0_pos]
  obtain ⟨hglob, hadm⟩ := zero_gain_admissible
  have hε_pos := fullKernelEpsStar_pos (Bβ := 1) (Bβν := 1) (Bβx := 1) (Bβxν := 1)
    zero_lt_one zero_le_one zero_le_one
  have herr : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (-1 : ℝ) 1,
      |backsteppingKernel β x ν - kHat x ν| +
        |dnu 1 (backsteppingKernel β) x ν - dnu 1 kHat x ν| +
        |dxnu 1 (backsteppingKernel β) x ν - dxnu 1 kHat x ν| +
        |dx (backsteppingKernel β) x ν - dx kHat x ν| < fullKernelEpsStar 1 1 1 1 1 / 2 :=
    fun x hx ν hν ↦ by
      obtain ⟨hkz, hdxz, hdnuz, hdxnuz⟩ := zero_backsteppingKernel_derivs hx hν
      obtain ⟨hkx, hknu, hkxnu⟩ := zero_fun_derivs hx hν; rw [hkz, hdnuz, hdxnuz, hdxz]
      change |0 - (0 : ℝ)| + |0 - dnu 1 (fun _ _ ↦ 0) x ν| +
        |0 - dxnu 1 (fun _ _ ↦ 0) x ν| + |0 - dx (fun _ _ ↦ 0) x ν| < _
      rw [hkx, hknu, hkxnu]; simpa using half_pos hε_pos
  exact ⟨β, kHat, u, hglob, hadm, zero_fun_hasRectC11, hsol, hu00_pos, hp_pos, hp_le,
    theorem_loc_stability_base zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one ⟨hglob, hadm⟩ ⟨half_pos hε_pos, half_lt_self hε_pos⟩
      zero_fun_hasRectC11 herr hsol hp_le⟩

end FullKernelStability

end Papers.arxiv_2401_02511
