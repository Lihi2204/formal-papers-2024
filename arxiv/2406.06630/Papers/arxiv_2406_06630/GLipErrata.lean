module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SobolevDelay.Extension
public import Papers.arxiv_2406_06630.Assumptions
public import Papers.arxiv_2406_06630.Characteristics
public import Papers.arxiv_2406_06630.GLipErrataTrig
public import Papers.arxiv_2406_06630.MaturationDelay
public import Papers.arxiv_2406_06630.MaturationFactor

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Statement-Level Counterexample to `\label{GLip}` Without Bounded Weak Derivatives

Under `IsBasicAssumptions` (even `IsGlobalBasicAssumptions` with `I = J = univ`), Lemma 3.10 in
Aigner & Waurick (`arXiv:2406.06630`, lines 458–521) asserts that the
maturation factor `maturationFactor` is Lipschitz continuous on the entire open $C^0$-ball
around `φ : ODE.IntervalH1 (-h) 0` without restricting to a bounded-weak-derivative slice
`ODE.HasBoundedWeakDeriv α` or assuming joint local Lipschitzness of `d - partialDerivFst g`.

This module constructs an explicit global-assumptions counterexample (`erratum_glip_not_lipschitz`)
with $x_1 = 0$, $x_2 = 1$, $b = 4$, $\varepsilon = 1$, $K = 2$, $h = 2$, $q \equiv 0$,
$\beta \equiv 0$, $d(x, z) = \omega(x) z$ where $\omega(x) = \sum_{k=1}^\infty 2^{-k}
\sin(64^k \pi x)$, and $g(x, z) = \frac{3}{2} + \frac{1}{4}\chi(x)\sin(z)$ for a $C^1$ cutoff
$\chi$ vanishing on $(-\infty, 3/4]$ and equal to $1$ on $[7/8, \infty)$. Inside every $C^0$-ball
of radius $\delta > 0$ about $\phi = 0$, perturbing a mode supported on $[-1/2, -1/3]$ by a small
bump supported on $[-1/16, 0]$ achieves
$|\mathcal{G}(\varphi_M) - \mathcal{G}(\psi_M)| / \|\varphi_M - \psi_M\|_{H^1} \gtrsim 32^M \to
\infty$.

## Main declarations

* `Papers.arxiv_2406_06630.erratum_glip_not_lipschitz`: statement-level disproof of
  `\label{GLip}` on scalar $C^0$-balls under `IsGlobalBasicAssumptions` (zero extra regularity
  binders).

## Source correspondence

* Source: `arXiv:2406.06630` (Aigner & Waurick, `arXiv:2406.06630`).
* `\label{GLip}` (Lemma 3.10, lines 458–521): `erratum_glip_not_lipschitz`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_06630

private lemma exists_intervalH1_of_c1_bounds {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f') {M₀ M₁ : ℝ}
    (hM₀ : ∀ x ∈ Icc a b, |f x| ≤ M₀) (hM₁ : ∀ x ∈ Icc a b, |f' x| ≤ M₁) :
    ∃ u : ODE.IntervalH1 a b,
      (∀ t : Icc a b, TauCeti.W1p.intervalRepresentativeL hab u t = f t.1) ∧
      ‖u‖ ^ 2 ≤ (b - a) * (M₀ ^ 2 + M₁ ^ 2) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf_deriv x).continuousAt
  have hf_cd : ContDiff ℝ 1 f :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf_deriv x).differentiableAt, by
      rwa [show deriv f = f' from funext fun x ↦ (hf_deriv x).deriv]⟩
  obtain ⟨u, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)
      isOpen_univ hf_cd.contDiffOn isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  let w : C(Icc a b, ℝ) := ⟨fun t ↦ f t.1, hf_cont.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hab u = w :=
    (TauCeti.W1p.intervalRepresentativeL_eq_iff hab u w).mpr <| by
      filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
      have hpr : (projIcc a b hab.le t : ℝ) = t :=
        congrArg Subtype.val (projIcc_of_mem hab.le (Ioo_subset_Icc_self htIoo))
      simpa only [w, ContinuousMap.coe_mk, hpr] using ht
  have hgrad_ae : TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo a b)] f' := by
    filter_upwards [hu_grad] with t ht
    rw [ht, gradient_eq_deriv', (hf_deriv t).deriv]
  have hfin : (volume : Measure ℝ) (Ioo a b) ≠ ⊤ := Real.volume_Ioo.symm ▸ ENNReal.ofReal_ne_top
  have hv_sq : ∫ t in Ioo a b, (TauCeti.W1p.value u t) ^ 2 ≤ (b - a) * M₀ ^ 2 := by
    have h_ae : (fun t ↦ (TauCeti.W1p.value u t) ^ 2) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ f t ^ 2 := hu_val.mono fun t ht ↦ by simp only [ht]
    rw [integral_congr_ae h_ae]
    have hcont_sq : Continuous (fun t ↦ f t ^ 2) := (continuous_pow 2).comp hf_cont
    have hi := setIntegral_mono_on (μ := volume)
      (hcont_sq.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (hs := hfin) : IntegrableOn (fun _ ↦ M₀ ^ 2) (Ioo a b) volume)
      measurableSet_Ioo fun t ht ↦ by
        have h1 : |f t| ^ 2 ≤ M₀ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg (f t)) (hM₀ t (Ioo_subset_Icc_self ht)) 2
        rwa [sq_abs] at h1
    simpa only [setIntegral_const, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le,
      measureReal_def, smul_eq_mul] using hi
  have hg_sq : ∫ t in Ioo a b, ‖TauCeti.W1p.gradient u t‖ ^ 2 ≤ (b - a) * M₁ ^ 2 := by
    have h_ae : (fun t ↦ ‖TauCeti.W1p.gradient u t‖ ^ 2) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ f' t ^ 2 := hgrad_ae.mono fun t ht ↦ by simp only [ht, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae h_ae]
    have hcont_sq : Continuous (fun t ↦ f' t ^ 2) := (continuous_pow 2).comp hf'_cont
    have hi := setIntegral_mono_on (μ := volume)
      (hcont_sq.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (hs := hfin) : IntegrableOn (fun _ ↦ M₁ ^ 2) (Ioo a b) volume)
      measurableSet_Ioo fun t ht ↦ by
        have h1 : |f' t| ^ 2 ≤ M₁ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg (f' t)) (hM₁ t (Ioo_subset_Icc_self ht)) 2
        rwa [sq_abs] at h1
    simpa only [setIntegral_const, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le,
      measureReal_def, smul_eq_mul] using hi
  refine ⟨u, fun t ↦ by simp only [hrep, w, ContinuousMap.coe_mk], ?_⟩
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq
      (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩),
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
      (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)]
  exact (add_le_add hv_sq hg_sq).trans_eq (by ring)

private noncomputable def glipG (p : ℝ × ℝ) : ℝ :=
  3 / 2 + (1 / 4 : ℝ) * glipCosineRamp (8 * (p.1 - 3 / 4)) * Real.sin p.2

private lemma glipG_eq_three_halves {x z : ℝ} (hx : x ≤ 3 / 4) : glipG (x, z) = 3 / 2 := by
  dsimp only [glipG]
  rw [glipCosineRamp_eq_zero_of_le (by linarith), mul_zero, zero_mul, add_zero]

private lemma glipG_eq_seven_eighths {x z : ℝ} (hx : 7 / 8 ≤ x) :
    glipG (x, z) = 3 / 2 + (1 / 4 : ℝ) * Real.sin z := by
  dsimp only [glipG]; rw [glipCosineRamp_eq_one_of_ge (by linarith), mul_one]

private lemma glipG_eq_three_halves_of_zero (x : ℝ) : glipG (x, 0) = 3 / 2 := by
  simp [glipG]

private lemma glipG_bounds (p : ℝ × ℝ) : 1 ≤ glipG p ∧ glipG p ≤ 2 := by
  dsimp only [glipG]
  have hr := glipCosineRamp_bounds (8 * (p.1 - 3 / 4))
  have hs := abs_le.mp (Real.abs_sin_le_one p.2)
  have hlo : -1 ≤ glipCosineRamp (8 * (p.1 - 3 / 4)) * Real.sin p.2 := by
    nlinarith [hs.1, hr.1, hr.2]
  have hhi : glipCosineRamp (8 * (p.1 - 3 / 4)) * Real.sin p.2 ≤ 1 := by
    nlinarith [hs.2, hr.1, hr.2]
  exact ⟨by linarith, by linarith⟩

private lemma glipG_lip_fst (x₁ x₂ z : ℝ) : |glipG (x₁, z) - glipG (x₂, z)| ≤ 4 * |x₁ - x₂| := by
  dsimp only [glipG]
  have heq : (3 / 2 + (1 / 4 : ℝ) * glipCosineRamp (8 * (x₁ - 3 / 4)) * Real.sin z) -
      (3 / 2 + (1 / 4 : ℝ) * glipCosineRamp (8 * (x₂ - 3 / 4)) * Real.sin z) =
      (1 / 4 : ℝ) * (glipCosineRamp (8 * (x₁ - 3 / 4)) - glipCosineRamp (8 * (x₂ - 3 / 4))) *
        Real.sin z := by ring
  rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hc := lipschitzWith_glipCosineRamp.dist_le_mul (8 * (x₁ - 3 / 4)) (8 * (x₂ - 3 / 4))
  rw [Real.dist_eq, Real.dist_eq,
    show |8 * (x₁ - 3 / 4) - 8 * (x₂ - 3 / 4)| = 8 * |x₁ - x₂| by
      rw [show 8 * (x₁ - 3 / 4) - 8 * (x₂ - 3 / 4) = 8 * (x₁ - x₂) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]] at hc
  have h1 :
      1 / 4 * |glipCosineRamp (8 * (x₁ - 3 / 4)) - glipCosineRamp (8 * (x₂ - 3 / 4))| *
          |Real.sin z| ≤
        1 / 4 * ((2 : ℝ≥0) * (8 * |x₁ - x₂|)) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) (Real.abs_sin_le_one z)
      (abs_nonneg _) (by positivity)
  norm_num at h1; linarith

private lemma glipG_lip_snd (x z₁ z₂ : ℝ) :
    |glipG (x, z₁) - glipG (x, z₂)| ≤ (1 / 4) * |z₁ - z₂| := by
  dsimp only [glipG]
  have heq : (3 / 2 + (1 / 4 : ℝ) * glipCosineRamp (8 * (x - 3 / 4)) * Real.sin z₁) -
      (3 / 2 + (1 / 4 : ℝ) * glipCosineRamp (8 * (x - 3 / 4)) * Real.sin z₂) =
      (1 / 4 : ℝ) * glipCosineRamp (8 * (x - 3 / 4)) * (Real.sin z₁ - Real.sin z₂) := by ring
  rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hr := glipCosineRamp_bounds (8 * (x - 3 / 4))
  rw [abs_of_nonneg hr.1]
  have hs : |Real.sin z₁ - Real.sin z₂| ≤ |z₁ - z₂| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul z₁ z₂
  calc (1 / 4 : ℝ) * glipCosineRamp (8 * (x - 3 / 4)) * |Real.sin z₁ - Real.sin z₂|
      ≤ (1 / 4 : ℝ) * 1 * |z₁ - z₂| :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (by norm_num)) hs (abs_nonneg _) (by norm_num)
    _ = (1 / 4 : ℝ) * |z₁ - z₂| := by ring

private lemma glipG_lip : LipschitzWith 5 glipG := by
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  rw [Real.dist_eq, NNReal.coe_ofNat]
  have htri : |glipG p₁ - glipG p₂| ≤
      |glipG (p₁.1, p₁.2) - glipG (p₂.1, p₁.2)| +
        |glipG (p₂.1, p₁.2) - glipG (p₂.1, p₂.2)| := by
    simpa using abs_sub_le (glipG (p₁.1, p₁.2)) (glipG (p₂.1, p₁.2)) (glipG (p₂.1, p₂.2))
  have h1 := glipG_lip_fst p₁.1 p₂.1 p₁.2
  have h2 := glipG_lip_snd p₂.1 p₁.2 p₂.2
  have hd1 : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  linarith [dist_nonneg (x := p₁) (y := p₂)]

private lemma glipG_hasDerivAt (x z : ℝ) :
    HasDerivAt (fun u ↦ glipG (u, z))
      (2 * glipCosineRampDeriv (8 * (x - 3 / 4)) * Real.sin z) x := by
  have hlin : HasDerivAt (fun u ↦ 8 * (u - 3 / 4)) 8 x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).sub_const (3 / 4 : ℝ)).const_mul (8 : ℝ)
  have hr := (hasDerivAt_glipCosineRamp (8 * (x - 3 / 4))).comp x hlin
  have hfull := ((hr.const_mul (1 / 4 : ℝ)).mul_const (Real.sin z)).const_add (3 / 2 : ℝ)
  exact hfull.congr_deriv (by ring)

private lemma glipG_partialDerivFst (x z : ℝ) :
    partialDerivFst glipG (x, z) =
      2 * glipCosineRampDeriv (8 * (x - 3 / 4)) * Real.sin z := by
  rw [partialDerivFst_apply]; exact (glipG_hasDerivAt x z).deriv

private lemma glipG_partialDerivFst_zero_of_le {x z : ℝ} (hx : x ≤ 3 / 4) :
    partialDerivFst glipG (x, z) = 0 := by
  rw [glipG_partialDerivFst, glipCosineRampDeriv_eq_zero_of_le (by linarith), mul_zero, zero_mul]

private noncomputable def glipD (p : ℝ × ℝ) : ℝ := glipOmega p.1 * p.2

private lemma continuous_glipD : Continuous glipD :=
  (continuous_glipOmega.comp continuous_fst).mul continuous_snd

private lemma isLocallySecondLipschitzOn_glipD : IsLocallySecondLipschitzOn univ univ glipD := by
  rw [isLocallySecondLipschitzOn_iff]
  intro _ _ _ _
  refine ⟨univ, Filter.univ_mem, 1, fun x z₁ z₂ _ _ ↦ ?_⟩
  rw [show glipD (x, z₁) - glipD (x, z₂) = glipOmega x * (z₁ - z₂) by dsimp only [glipD]; ring,
    abs_mul, NNReal.coe_one, one_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (glipOmega_abs_le_one x)

private lemma isLocallySecondLipschitzOn_glipG_fst :
    IsLocallySecondLipschitzOn univ univ (partialDerivFst glipG) := by
  rw [isLocallySecondLipschitzOn_iff]
  intro _ _ _ _
  refine ⟨univ, Filter.univ_mem, 4, fun x z₁ z₂ _ _ ↦ ?_⟩
  rw [glipG_partialDerivFst, glipG_partialDerivFst,
    show 2 * glipCosineRampDeriv (8 * (x - 3 / 4)) * Real.sin z₁ -
      2 * glipCosineRampDeriv (8 * (x - 3 / 4)) * Real.sin z₂ =
      (2 * glipCosineRampDeriv (8 * (x - 3 / 4))) * (Real.sin z₁ - Real.sin z₂) by ring, abs_mul]
  have hs : |Real.sin z₁ - Real.sin z₂| ≤ |z₁ - z₂| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul z₁ z₂
  have hb : |2 * glipCosineRampDeriv (8 * (x - 3 / 4))| ≤ 4 := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    linarith [glipCosineRampDeriv_abs_le_two (8 * (x - 3 / 4))]
  exact (mul_le_mul hb hs (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private lemma glipG_basic :
    IsGlobalBasicAssumptions 0 1 4 1 2 (fun _ ↦ 0) (fun _ ↦ 0) glipD glipG := by
  rw [isGlobalBasicAssumptions_iff]
  refine ⟨(LipschitzWith.const 0).locallyLipschitz, (LipschitzWith.const 0).locallyLipschitz,
    continuous_glipD, isLocallySecondLipschitzOn_glipD, ⟨5, glipG_lip⟩,
    fun x z ↦ (glipG_hasDerivAt x z).differentiableAt, isLocallySecondLipschitzOn_glipG_fst,
    by norm_num, zero_lt_one, fun x _ y ↦ glipG_bounds (x, y), by norm_num [maturationHorizon_def]⟩

private lemma glip_half_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) * x ≤ Real.sin x := by
  have hpi3 : Real.pi / 3 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hm := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) 1)
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn (C := 1 / 2)
    (fun y hy ↦ by
      rw [interior_Icc] at hy
      rw [Real.deriv_sin, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hy.1.le, by linarith [hy.2, Real.pi_gt_three]⟩ hpi3
        (by linarith [hy.2, Real.pi_gt_three]))
    0 (left_mem_Icc.mpr zero_le_one) x ⟨hx0, hx1⟩ hx0
  simpa only [sub_zero, Real.sin_zero] using hm

private lemma exists_glipEtaAmp {c₀ Δ : ℝ} (hc₀ : 0 < c₀) (hc₀_half : c₀ ≤ 1 / 2)
    (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ c₀ / 256) :
    ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ c ≤ 256 * Δ ∧
      ∫ u in (0 : ℝ)..(1 / 16 : ℝ),
        (1 / 4 : ℝ) * Real.sin (c * glipCosineBump 0 (1 / 16) (by norm_num) u) = Δ := by
  let ζ := glipCosineBump 0 (1 / 16) (by norm_num)
  have hζ_cont : Continuous ζ := continuous_glipCosineBump (by norm_num)
  let F : ℝ → ℝ := fun c ↦ ∫ u in (0 : ℝ)..(1 / 16 : ℝ), (1 / 4 : ℝ) * Real.sin (c * ζ u)
  have hi : ∀ c : ℝ, IntervalIntegrable
      (fun u ↦ (1 / 4 : ℝ) * Real.sin (c * ζ u)) volume 0 (1 / 16) := fun c ↦
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul hζ_cont))).intervalIntegrable _ _
  have hF_lip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      ← intervalIntegral.integral_sub (hi c₁) (hi c₂)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / 4 : ℝ) * |c₁ - c₂|)
      (f := fun u ↦ (1 / 4 : ℝ) * Real.sin (c₁ * ζ u) - (1 / 4 : ℝ) * Real.sin (c₂ * ζ u))
      (a := (0 : ℝ)) (b := (1 / 16 : ℝ)) fun u _ ↦ by
        rw [Real.norm_eq_abs, show (1 / 4 : ℝ) * Real.sin (c₁ * ζ u) -
          (1 / 4 : ℝ) * Real.sin (c₂ * ζ u) =
            (1 / 4 : ℝ) * (Real.sin (c₁ * ζ u) - Real.sin (c₂ * ζ u)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have hs : |Real.sin (c₁ * ζ u) - Real.sin (c₂ * ζ u)| ≤ |c₁ * ζ u - c₂ * ζ u| := by
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
            Real.lipschitzWith_sin.dist_le_mul (c₁ * ζ u) (c₂ * ζ u)
        have hζ := glipCosineBump_bounds (by norm_num : (0 : ℝ) < 1 / 16) u
        have hmul : |c₁ * ζ u - c₂ * ζ u| ≤ |c₁ - c₂| := by
          rw [← sub_mul, abs_mul, abs_of_nonneg hζ.1]
          exact mul_le_of_le_one_right (abs_nonneg _) hζ.2
        exact mul_le_mul_of_nonneg_left (hs.trans hmul) (by norm_num)
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16 - 0)] at hnorm
    linarith [abs_nonneg (c₁ - c₂)]
  have hF_lower : ∀ c ∈ Icc (0 : ℝ) c₀, c / 256 ≤ F c := fun c hc ↦ by
    have hζ_val : ∫ u in (0 : ℝ)..(1 / 16 : ℝ), ζ u = 1 / 32 := by
      have hcongr : EqOn ζ (fun u ↦ (1 - Real.cos (32 * Real.pi * u)) / 2) (Icc 0 (1 / 16)) :=
        fun u hu ↦ by
          dsimp only [ζ]
          rw [glipCosineBump_eq_of_mem (by norm_num : (0 : ℝ) < 1 / 16) hu,
            show 2 * Real.pi * (u - 0) / (1 / 16 - 0) = 32 * Real.pi * u by ring]
      rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 16) ▸ hcongr)]
      have hsplit : (fun u ↦ (1 - Real.cos (32 * Real.pi * u)) / 2) =
          fun u ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (32 * Real.pi * u) := by ext u; ring
      have hcint : IntervalIntegrable (fun u ↦ (1 / 2 : ℝ) * Real.cos (32 * Real.pi * u))
          volume 0 (1 / 16) :=
        ((Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _
      rw [hsplit, intervalIntegral.integral_sub intervalIntegrable_const hcint,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left Real.cos (by positivity : (32 * Real.pi) ≠ 0),
        integral_cos]
      have h2pi : (32 : ℝ) * Real.pi * (1 / 16 : ℝ) = ((2 : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [mul_zero, h2pi, Real.sin_zero, Real.sin_int_mul_pi]; norm_num
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 16)
      ((hζ_cont.intervalIntegrable _ _).const_mul (c / 8)) (hi c) fun u _ ↦ by
        have hζu := glipCosineBump_bounds (by norm_num : (0 : ℝ) < 1 / 16) u
        have hsin := glip_half_mul_le_sin (mul_nonneg hc.1 hζu.1)
          ((mul_le_mul hc.2 hζu.2 hζu.1 (by linarith)).trans (by linarith))
        nlinarith
    rw [intervalIntegral.integral_const_mul, hζ_val] at hmono; linarith
  have hmem : Δ ∈ Icc (F 0) (F (min c₀ (256 * Δ))) := by
    have hlo := hF_lower (min c₀ (256 * Δ)) ⟨le_min hc₀.le (by positivity), min_le_left _ _⟩
    have hmin_eq : min c₀ (256 * Δ) = 256 * Δ := min_eq_right (by linarith)
    rw [hmin_eq] at hlo
    rw [show F 0 = 0 by simp [F], hmin_eq]
    exact ⟨hΔ_pos.le, by linarith⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc (le_min hc₀.le (by positivity)) hF_lip.continuous.continuousOn hmem
  have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 fun h0 ↦ by
    have hF0 : F 0 = 0 := by simp [F]
    rw [← h0, hF0] at hc_eq; linarith
  exact ⟨c, hc_pos, hc_mem.2.trans (min_le_left _ _), hc_mem.2.trans (min_le_right _ _), hc_eq⟩

private lemma glip_exp_neg_one_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
    have h2 : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_one : Real.exp 1 ≤ 4 := by
    have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg]
  exact ((one_div_le_one_div_of_le (Real.exp_pos 1) hexp_one).trans_eq (by norm_num)).trans_eq'
    (by simp [one_div])

private lemma glip_charFlow_phi {N : ℕ} {r : ℝ} :
    let hneg : -maturationHorizon 4 2 < 0 :=
      neg_lt_zero.mpr glipG_basic.isBasicAssumptions.pos_horizon
    let fφ : ℝ → ℝ := fun t ↦
      (r / 2) * glipCosineBump (1 / 3) (1 / 2) (by norm_num) (-t) *
        Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * (1 - 3 / 2 * (-t)))
    ∀ (φ : ODE.IntervalH1 (-maturationHorizon 4 2) 0),
      (∀ t : Icc (-maturationHorizon 4 2) 0,
        TauCeti.W1p.intervalRepresentativeL hneg φ t = fφ t.1) →
      (∀ s ∈ Icc (0 : ℝ) 2,
        charFlow glipG_basic.isBasicAssumptions (TauCeti.W1p.intervalRepresentativeL hneg φ)
          (fun _ ↦ mem_univ _) s = 1 - 3 / 2 * s) ∧
      maturationDelay glipG_basic.isBasicAssumptions (TauCeti.W1p.intervalRepresentativeL hneg φ)
        (fun _ ↦ mem_univ _) = 2 / 3 := by
  intro hneg fφ φ hφ_rep
  have hh : maturationHorizon 4 2 = 2 := by norm_num [maturationHorizon_def]
  let rep := TauCeti.W1p.intervalRepresentativeL hneg φ
  have hflow : EqOn (fun s ↦ 1 - 3 / 2 * s) (charFlow glipG_basic.isBasicAssumptions rep
      (fun _ ↦ mem_univ _)) (Icc 0 2) := by
    refine eqOn_charFlow_of_hasDerivWithinAt glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _)
      (by norm_num) hh.symm.le (by norm_num) fun s hs ↦ ?_
    have hd : HasDerivAt (fun x ↦ 1 - 3 / 2 * x) (-(3 / 2)) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (3 / 2 : ℝ)).const_sub (1 : ℝ)
    have hms : (-s : ℝ) ∈ Icc (-maturationHorizon 4 2) 0 := by
      rw [hh]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hrep_s : rep ⟨-s, hms⟩ = fφ (-s) := hφ_rep ⟨-s, hms⟩
    have hval : glipG (1 - 3 / 2 * s, rep ⟨-s, hms⟩) = 3 / 2 := by
      rcases le_or_gt s (1 / 3 : ℝ) with hs_le | hs_gt
      · have hf0 : fφ (-s) = 0 := by
          simp only [fφ, neg_neg,
            glipCosineBump_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 1 / 2) hs_le,
            mul_zero, zero_mul]
        rw [hrep_s, hf0, glipG_eq_three_halves_of_zero]
      · exact glipG_eq_three_halves (by linarith)
    rw [hval]; exact hd.hasDerivWithinAt
  have hflow' : ∀ s ∈ Icc (0 : ℝ) 2, charFlow glipG_basic.isBasicAssumptions rep
      (fun _ ↦ mem_univ _) s = 1 - 3 / 2 * s := fun s hs ↦ (hflow hs).symm
  have htau : maturationDelay glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) = 2 / 3 := by
    refine (eq_maturationDelay_of_charFlow_eq glipG_basic.isBasicAssumptions rep
      (fun _ ↦ mem_univ _) (by rw [hh]; norm_num) ?_).symm
    rw [hflow' (2 / 3) (by norm_num)]; norm_num
  exact ⟨hflow', htau⟩

private lemma glip_charFlow_psi {N : ℕ} {r c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) :
    let hneg : -maturationHorizon 4 2 < 0 :=
      neg_lt_zero.mpr glipG_basic.isBasicAssumptions.pos_horizon
    let ζ := glipCosineBump 0 (1 / 16) (by norm_num)
    let fφ : ℝ → ℝ := fun t ↦
      (r / 2) * glipCosineBump (1 / 3) (1 / 2) (by norm_num) (-t) *
        Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * (1 - 3 / 2 * (-t)))
    let fη : ℝ → ℝ := fun t ↦ c * ζ (-t)
    let Δ := ∫ u in (0 : ℝ)..(1 / 16 : ℝ), (1 / 4 : ℝ) * Real.sin (c * ζ u)
    (0 < Δ ∧ Δ ≤ 1 / 64) →
    ∀ (ψ : ODE.IntervalH1 (-maturationHorizon 4 2) 0),
      (∀ t : Icc (-maturationHorizon 4 2) 0,
        TauCeti.W1p.intervalRepresentativeL hneg ψ t = fφ t.1 + fη t.1) →
      (∀ s ∈ Icc (1 / 16 : ℝ) 2,
        charFlow glipG_basic.isBasicAssumptions (TauCeti.W1p.intervalRepresentativeL hneg ψ)
          (fun _ ↦ mem_univ _) s = 1 - 3 / 2 * s - Δ) ∧
      maturationDelay glipG_basic.isBasicAssumptions (TauCeti.W1p.intervalRepresentativeL hneg ψ)
        (fun _ ↦ mem_univ _) = 2 / 3 * (1 - Δ) := by
  intro hneg ζ fφ fη Δ ⟨_, hΔ_le⟩ ψ hψ_rep
  have hh : maturationHorizon 4 2 = 2 := by norm_num [maturationHorizon_def]
  let rep := TauCeti.W1p.intervalRepresentativeL hneg ψ
  let integrand : ℝ → ℝ := fun u ↦ (1 / 4 : ℝ) * Real.sin (c * ζ u)
  let yψ : ℝ → ℝ := fun s ↦ 1 - 3 / 2 * s - ∫ u in (0 : ℝ)..s, integrand u
  have hint_cont : Continuous integrand :=
    continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_glipCosineBump (by norm_num))))
  have h_int_const : ∀ s, 1 / 16 ≤ s → ∫ u in (0 : ℝ)..s, integrand u = Δ := fun s hs ↦ by
    have h2zero : ∫ u in (1 / 16 : ℝ)..s, integrand u = 0 := by
      have hc : EqOn integrand (fun _ ↦ 0) (Icc (1 / 16) s) := fun u hu ↦ by
        simp only [integrand, ζ, glipCosineBump_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 16) hu.1,
          mul_zero, Real.sin_zero]
      rw [intervalIntegral.integral_congr (uIcc_of_le hs ▸ hc), intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable _ _) (hint_cont.intervalIntegrable _ _), h2zero, add_zero]
  have h_int_bd : ∀ s ∈ Icc (0 : ℝ) (1 / 16), 0 ≤ ∫ u in (0 : ℝ)..s, integrand u ∧
      ∫ u in (0 : ℝ)..s, integrand u ≤ 1 / 64 := fun s hs ↦ by
    have hζ_nn : ∀ u, 0 ≤ integrand u := fun u ↦ by
      have hζu := glipCosineBump_bounds (by norm_num : (0 : ℝ) < 1 / 16) u
      exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hc0.le hζu.1)
        (by linarith [(mul_le_mul hc1 hζu.2 hζu.1 (by norm_num)).trans (by norm_num :
          (1 / 4 : ℝ) * 1 ≤ 1), Real.pi_gt_three]))
    have hlo : 0 ≤ ∫ u in (0 : ℝ)..s, integrand u := by
      simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on
        (μ := volume) hs.1 intervalIntegrable_const (hint_cont.intervalIntegrable _ _) fun u _ ↦
          hζ_nn u
    have hhi : ∫ u in (0 : ℝ)..s, integrand u ≤ 1 / 64 := by
      have h := intervalIntegral.integral_mono_on (μ := volume) hs.1
        (hint_cont.intervalIntegrable _ _) intervalIntegrable_const fun u _ ↦
          show integrand u ≤ 1 / 4 by
            have hs1 := (abs_le.mp (Real.abs_sin_le_one (c * ζ u))).2
            dsimp only [integrand]; linarith
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h; nlinarith [hs.2]
    exact ⟨hlo, hhi⟩
  have hflow : EqOn yψ (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _))
      (Icc 0 2) := by
    refine eqOn_charFlow_of_hasDerivWithinAt glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _)
      (by norm_num) hh.symm.le (by simp [yψ]) fun s hs ↦ ?_
    have hd_int : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, integrand u) (integrand s) s :=
      intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable _ _)
        (hint_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hint_cont.continuousAt
    have hd_lin : HasDerivAt (fun t ↦ 1 - 3 / 2 * t) (-(3 / 2)) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (3 / 2 : ℝ)).const_sub (1 : ℝ)
    have hms : (-s : ℝ) ∈ Icc (-maturationHorizon 4 2) 0 := by
      rw [hh]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hrep_s : rep ⟨-s, hms⟩ = fφ (-s) + fη (-s) := hψ_rep ⟨-s, hms⟩
    have hg_eq : 3 / 2 + integrand s = glipG (yψ s, rep ⟨-s, hms⟩) := by
      rcases le_or_gt s (1 / 16 : ℝ) with hs16 | hs16
      · have hy_ge : 7 / 8 ≤ yψ s := by dsimp only [yψ]; linarith [(h_int_bd s ⟨hs.1, hs16⟩).2]
        have hf0 : fφ (-s) = 0 := by
          have hcb0 := glipCosineBump_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 1 / 2)
            (by linarith : s ≤ 1 / 3)
          dsimp only [fφ]; rw [neg_neg, hcb0, mul_zero, zero_mul]
        rw [hrep_s, hf0, zero_add, glipG_eq_seven_eighths hy_ge]
        simp only [fη, neg_neg, integrand]
      · have hη0 : fη (-s) = 0 := by
          simp only [fη, neg_neg, ζ,
            glipCosineBump_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 16) hs16.le, mul_zero]
        have hint0 : integrand s = 0 := by
          simp only [integrand, ζ,
            glipCosineBump_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 16) hs16.le,
            mul_zero, Real.sin_zero]
        rw [hint0, add_zero, hrep_s, hη0, add_zero]
        rcases le_or_gt s (1 / 3 : ℝ) with hs3 | hs3
        · have hf0 : fφ (-s) = 0 := by
            simp only [fφ, neg_neg,
              glipCosineBump_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 1 / 2) hs3,
              mul_zero, zero_mul]
          rw [hf0, glipG_eq_three_halves_of_zero]
        · have hy_le : yψ s ≤ 3 / 4 := by
            dsimp only [yψ]; rw [h_int_const s (by linarith)]; linarith
          rw [glipG_eq_three_halves hy_le]
    exact (show -(3 / 2) - integrand s = -glipG (yψ s, rep ⟨-s, hms⟩) by linarith) ▸
      (hd_lin.sub hd_int).hasDerivWithinAt
  have hflow' : ∀ s ∈ Icc (1 / 16 : ℝ) 2,
      charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s = 1 - 3 / 2 * s - Δ :=
    fun s hs ↦ by
      rw [← hflow ⟨by linarith [hs.1], hs.2⟩]
      dsimp only [yψ]; rw [h_int_const s hs.1]
  have htau : maturationDelay glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) =
      2 / 3 * (1 - Δ) := by
    have hmem : 2 / 3 * (1 - Δ) ∈ Icc (1 / 16 : ℝ) 2 := ⟨by linarith, by linarith⟩
    refine (eq_maturationDelay_of_charFlow_eq glipG_basic.isBasicAssumptions rep
      (fun _ ↦ mem_univ _) (by rw [hh]; exact ⟨by linarith [hmem.1], hmem.2⟩) ?_).symm
    rw [hflow' _ hmem]; ring
  exact ⟨hflow', htau⟩

private lemma glip_exp_phi_eq {N : ℕ} {r : ℝ} :
    let hneg : -maturationHorizon 4 2 < 0 :=
      neg_lt_zero.mpr glipG_basic.isBasicAssumptions.pos_horizon
    let fφ : ℝ → ℝ := fun t ↦
      (r / 2) * glipCosineBump (1 / 3) (1 / 2) (by norm_num) (-t) *
        Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * (1 - 3 / 2 * (-t)))
    ∀ (φ : ODE.IntervalH1 (-maturationHorizon 4 2) 0),
      (∀ t : Icc (-maturationHorizon 4 2) 0,
        TauCeti.W1p.intervalRepresentativeL hneg φ t = fφ t.1) →
      maturationExponentC0 glipG_basic.isBasicAssumptions
          (TauCeti.W1p.intervalRepresentativeL hneg φ) (fun _ ↦ mem_univ _) =
        (r / 48 : ℝ) * (2 : ℝ) ^ (-(N + 1 : ℤ)) := by
  intro hneg fφ φ hφ_rep
  have hh : maturationHorizon 4 2 = 2 := by norm_num [maturationHorizon_def]
  let rep := TauCeti.W1p.intervalRepresentativeL hneg φ
  obtain ⟨hflow, htau⟩ := glip_charFlow_phi φ hφ_rep
  rw [maturationExponentC0_def, htau]
  have hcongr_full : EqOn (fun s ↦
      glipD (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s,
        rep (backTime glipG_basic.isBasicAssumptions.pos_horizon.le s)) -
      partialDerivFst glipG (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s,
        rep (backTime glipG_basic.isBasicAssumptions.pos_horizon.le s)))
      (fun s ↦ glipOmega (1 - 3 / 2 * s) * fφ (-s)) (Icc 0 (2 / 3)) := fun s hs ↦ by
    have hfl := hflow s ⟨hs.1, by linarith [hs.2]⟩
    have hms : (-s : ℝ) ∈ Icc (-maturationHorizon 4 2) 0 := by
      rw [hh]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hback := backTime_of_mem glipG_basic.isBasicAssumptions.pos_horizon.le hms
    dsimp only; rw [hfl, hback, hφ_rep ⟨-s, hms⟩]
    rcases le_or_gt s (1 / 3 : ℝ) with hs3 | hs3
    · have hf0 : fφ (-s) = 0 := by
        have hcb0 := glipCosineBump_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 1 / 2) hs3
        dsimp only [fφ]; rw [neg_neg, hcb0, mul_zero, zero_mul]
      rw [hf0, mul_zero]
      dsimp only [glipD]
      rw [mul_zero, zero_sub, glipG_partialDerivFst, Real.sin_zero, mul_zero, neg_zero]
    · rw [glipG_partialDerivFst_zero_of_le (by linarith), sub_zero, glipD]
  have hcont_i : Continuous (fun s ↦ glipOmega (1 - 3 / 2 * s) * fφ (-s)) := by
    dsimp only [fφ]
    exact (continuous_glipOmega.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).mul
      ((continuous_const.mul
          ((continuous_glipCosineBump (by norm_num : (1 / 3 : ℝ) < 1 / 2)).comp
            continuous_neg.neg)).mul
        (Real.continuous_sin.comp (continuous_const.mul
          (continuous_const.sub (continuous_const.mul continuous_neg.neg)))))
  rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 3) ▸ hcongr_full)]
  have hzero1 : ∫ s in (0 : ℝ)..(1 / 3 : ℝ), glipOmega (1 - 3 / 2 * s) * fφ (-s) = 0 := by
    have hc : EqOn (fun s ↦ glipOmega (1 - 3 / 2 * s) * fφ (-s)) (fun _ ↦ 0) (Icc 0 (1 / 3)) :=
      fun s hs ↦ by
        have hcb0 := glipCosineBump_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 1 / 2) hs.2
        dsimp only [fφ]; rw [neg_neg, hcb0, mul_zero, zero_mul, mul_zero]
    rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3) ▸ hc),
      intervalIntegral.integral_zero]
  have hzero3 : ∫ s in (1 / 2 : ℝ)..(2 / 3 : ℝ), glipOmega (1 - 3 / 2 * s) * fφ (-s) = 0 := by
    have hc : EqOn (fun s ↦ glipOmega (1 - 3 / 2 * s) * fφ (-s)) (fun _ ↦ 0)
        (Icc (1 / 2) (2 / 3)) := fun s hs ↦ by
      have hcb0 := glipCosineBump_eq_zero_of_ge (by norm_num : (1 / 3 : ℝ) < 1 / 2) hs.1
      dsimp only [fφ]; rw [neg_neg, hcb0, mul_zero, zero_mul, mul_zero]
    rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3) ▸ hc),
      intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcont_i.intervalIntegrable 0 (1 / 3)).trans (hcont_i.intervalIntegrable (1 / 3) (1 / 2)))
      (hcont_i.intervalIntegrable (1 / 2) (2 / 3)),
    hzero3, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_i.intervalIntegrable 0 (1 / 3)) (hcont_i.intervalIntegrable (1 / 3) (1 / 2)),
    hzero1, zero_add]
  have hcongr2 : EqOn (fun s ↦ glipOmega (1 - 3 / 2 * s) * fφ (-s)) (fun s ↦
      (r / 2 : ℝ) * (glipOmega (1 - 3 / 2 * s - 0) *
        (((1 - Real.cos (8 * Real.pi * (1 - 3 / 2 * s))) / 2) *
          Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * (1 - 3 / 2 * s))))) (Icc (1 / 3) (1 / 2)) := by
    intro s hs
    have hcb : glipCosineBump (1 / 3) (1 / 2) (by norm_num) s =
        (1 - Real.cos (2 * Real.pi * (s - 1 / 3) / (1 / 2 - 1 / 3))) / 2 :=
      glipCosineBump_eq_of_mem (by norm_num : (1 / 3 : ℝ) < 1 / 2) hs
    have hcos_eq : Real.cos (2 * Real.pi * (s - 1 / 3) / (1 / 2 - 1 / 3)) =
        Real.cos (8 * Real.pi * (1 - 3 / 2 * s)) := by
      have hper := Real.cos_add_int_mul_two_pi (-(8 * Real.pi * (1 - 3 / 2 * s))) 2
      push_cast at hper
      rw [show 2 * Real.pi * (s - 1 / 3) / (1 / 2 - 1 / 3) =
        -(8 * Real.pi * (1 - 3 / 2 * s)) + 2 * (2 * Real.pi) by ring, hper, Real.cos_neg]
    dsimp only [fφ]; rw [neg_neg, hcb, hcos_eq, sub_zero]; ring
  rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) ▸ hcongr2),
    intervalIntegral.integral_const_mul, glip_sub_one_three_half_integral N 0]
  simp only [mul_zero, Real.cos_zero, one_mul]; ring

private lemma glip_exp_psi_abs_le {N : ℕ} {r c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) :
    let hneg : -maturationHorizon 4 2 < 0 :=
      neg_lt_zero.mpr glipG_basic.isBasicAssumptions.pos_horizon
    let ζ := glipCosineBump 0 (1 / 16) (by norm_num)
    let fφ : ℝ → ℝ := fun t ↦
      (r / 2) * glipCosineBump (1 / 3) (1 / 2) (by norm_num) (-t) *
        Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * (1 - 3 / 2 * (-t)))
    let fη : ℝ → ℝ := fun t ↦ c * ζ (-t)
    let Δ := ∫ u in (0 : ℝ)..(1 / 16 : ℝ), (1 / 4 : ℝ) * Real.sin (c * ζ u)
    (Δ = (1 / 2 : ℝ) * (64 : ℝ) ^ (-(N + 1 : ℤ)) ∧ c ≤ 256 * Δ) →
    ∀ (ψ : ODE.IntervalH1 (-maturationHorizon 4 2) 0),
      (∀ t : Icc (-maturationHorizon 4 2) 0,
        TauCeti.W1p.intervalRepresentativeL hneg ψ t = fφ t.1 + fη t.1) →
      |maturationExponentC0 glipG_basic.isBasicAssumptions
        (TauCeti.W1p.intervalRepresentativeL hneg ψ) (fun _ ↦ mem_univ _)| ≤
        256 * (64 : ℝ) ^ (-(N + 1 : ℤ)) := by
  intro hneg ζ fφ fη Δ ⟨hΔ_eq, hc_le⟩ ψ hψ_rep
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  have hΔ_le : Δ ≤ 1 / 64 := by
    rw [hΔ_eq, show -(N + 1 : ℤ) = -((N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have h64 : (64 : ℝ) ≤ (64 : ℝ) ^ (N + 1) := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) (by omega : 1 ≤ N + 1))
    have hinv : ((64 : ℝ) ^ (N + 1))⁻¹ ≤ (1 / 64 : ℝ) :=
      ((inv_le_inv₀ (by positivity) (by norm_num)).mpr h64).trans_eq (by norm_num)
    linarith
  have hh : maturationHorizon 4 2 = 2 := by norm_num [maturationHorizon_def]
  let rep := TauCeti.W1p.intervalRepresentativeL hneg ψ
  obtain ⟨hflow, htau⟩ := glip_charFlow_psi hc0 hc1 ⟨hΔ_pos, hΔ_le⟩ ψ hψ_rep
  rw [maturationExponentC0_def]
  change |∫ s in (0 : ℝ)..maturationDelay glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _),
      glipD (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s,
        rep (backTime glipG_basic.isBasicAssumptions.pos_horizon.le s)) -
      partialDerivFst glipG (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s,
        rep (backTime glipG_basic.isBasicAssumptions.pos_horizon.le s))| ≤
    256 * (64 : ℝ) ^ (-(N + 1 : ℤ))
  rw [htau]
  let integr : ℝ → ℝ := fun s ↦
    glipD (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s,
      rep (backTime glipG_basic.isBasicAssumptions.pos_horizon.le s)) -
    partialDerivFst glipG (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s,
      rep (backTime glipG_basic.isBasicAssumptions.pos_horizon.le s))
  have hint_all : IntervalIntegrable integr volume 0 (2 / 3 * (1 - Δ)) := by
    have h := intervalIntegrable_maturationIntegrand glipG_basic.isBasicAssumptions rep
      (fun _ ↦ mem_univ _)
    rwa [htau] at h
  have h12_tau : (1 / 2 : ℝ) ≤ 2 / 3 * (1 - Δ) := by linarith
  have h0_tau : (0 : ℝ) ≤ 2 / 3 * (1 - Δ) := by linarith
  have hi_0_16 := hint_all.mono_set (show uIcc (0 : ℝ) (1 / 16) ⊆ uIcc 0 (2 / 3 * (1 - Δ)) by
    rw [uIcc_of_le (by norm_num), uIcc_of_le h0_tau]; exact Icc_subset_Icc le_rfl (by linarith))
  have hi_16_3 := hint_all.mono_set (show uIcc (1 / 16 : ℝ) (1 / 3) ⊆ uIcc 0 (2 / 3 * (1 - Δ)) by
    rw [uIcc_of_le (by norm_num), uIcc_of_le h0_tau]
    exact Icc_subset_Icc (by norm_num) (by linarith))
  have hi_3_12 := hint_all.mono_set (show uIcc (1 / 3 : ℝ) (1 / 2) ⊆ uIcc 0 (2 / 3 * (1 - Δ)) by
    rw [uIcc_of_le (by norm_num), uIcc_of_le h0_tau]; exact Icc_subset_Icc (by norm_num) h12_tau)
  have hi_12_tau := hint_all.mono_set (show uIcc (1 / 2 : ℝ) (2 / 3 * (1 - Δ)) ⊆
      uIcc 0 (2 / 3 * (1 - Δ)) by
    rw [uIcc_of_le h12_tau, uIcc_of_le h0_tau]; exact Icc_subset_Icc (by norm_num) le_rfl)
  have hsplit : ∫ s in (0 : ℝ)..(2 / 3 * (1 - Δ)), integr s =
      (∫ s in (0 : ℝ)..(1 / 16 : ℝ), integr s) +
      (∫ s in (1 / 16 : ℝ)..(1 / 3 : ℝ), integr s) +
      (∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), integr s) +
      (∫ s in (1 / 2 : ℝ)..(2 / 3 * (1 - Δ)), integr s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hi_0_16.trans hi_16_3).trans hi_3_12)
        hi_12_tau,
      ← intervalIntegral.integral_add_adjacent_intervals (hi_0_16.trans hi_16_3) hi_3_12,
      ← intervalIntegral.integral_add_adjacent_intervals hi_0_16 hi_16_3]
  have h_bd_0_16 : |∫ s in (0 : ℝ)..(1 / 16 : ℝ), integr s| ≤ 2 * c := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 5 * c) (f := integr)
      (a := (0 : ℝ)) (b := (1 / 16 : ℝ)) fun s hs ↦ by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 16)] at hs
        have hms : (-s : ℝ) ∈ Icc (-maturationHorizon 4 2) 0 := by
          rw [hh]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hback := backTime_of_mem glipG_basic.isBasicAssumptions.pos_horizon.le hms
        have hf0 : fφ (-s) = 0 := by
          have hcb0 := glipCosineBump_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 1 / 2)
            (by linarith [hs.2] : s ≤ 1 / 3)
          dsimp only [fφ]; rw [neg_neg, hcb0, mul_zero, zero_mul]
        have hrep_abs : |rep (backTime glipG_basic.isBasicAssumptions.pos_horizon.le s)| ≤ c := by
          rw [hback, hψ_rep ⟨-s, hms⟩, hf0, zero_add]
          dsimp only [fη]; rw [neg_neg, abs_mul, abs_of_nonneg hc0.le]
          have hζ := glipCosineBump_bounds (by norm_num : (0 : ℝ) < 1 / 16) s
          rw [abs_of_nonneg hζ.1]; exact mul_le_of_le_one_right hc0.le hζ.2
        have hd_bd : |glipD (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s,
            rep (backTime glipG_basic.isBasicAssumptions.pos_horizon.le s))| ≤ c := by
          dsimp only [glipD]; rw [abs_mul]
          exact (mul_le_mul (glipOmega_abs_le_one _) hrep_abs (abs_nonneg _) zero_le_one).trans_eq
            (one_mul c)
        have hdg_bd : |partialDerivFst glipG
            (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s,
              rep (backTime glipG_basic.isBasicAssumptions.pos_horizon.le s))| ≤ 4 * c := by
          rw [glipG_partialDerivFst, abs_mul, abs_mul]
          have hcr := glipCosineRampDeriv_abs_le_two
            (8 * (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s - 3 / 4))
          have h2c : |(2 : ℝ)| * |glipCosineRampDeriv
              (8 * (charFlow glipG_basic.isBasicAssumptions rep (fun _ ↦ mem_univ _) s -
                3 / 4))| ≤ 4 := by
            rw [abs_of_pos zero_lt_two]; linarith
          exact mul_le_mul h2c (Real.abs_sin_le_abs.trans hrep_abs) (abs_nonneg _) (by norm_num)
        dsimp only [integr]
        rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16 - 0)] at hnorm; linarith
  have h_zero_16_3 : ∫ s in (1 / 16 : ℝ)..(1 / 3 : ℝ), integr s = 0 := by
    have hc : EqOn integr (fun _ ↦ 0) (Icc (1 / 16) (1 / 3)) := fun s hs ↦ by
      have hms : (-s : ℝ) ∈ Icc (-maturationHorizon 4 2) 0 := by
        rw [hh]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hback := backTime_of_mem glipG_basic.isBasicAssumptions.pos_horizon.le hms
      have hf0 : fφ (-s) = 0 := by
        have hcb0 := glipCosineBump_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 1 / 2) hs.2
        dsimp only [fφ]; rw [neg_neg, hcb0, mul_zero, zero_mul]
      have hη0 : fη (-s) = 0 := by
        have hcb0 := glipCosineBump_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 16) hs.1
        dsimp only [fη, ζ]; rw [neg_neg, hcb0, mul_zero]
      dsimp only [integr]; rw [hback, hψ_rep ⟨-s, hms⟩, hf0, hη0, zero_add]
      dsimp only [glipD]
      rw [mul_zero, zero_sub, glipG_partialDerivFst, Real.sin_zero, mul_zero, neg_zero]
    rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : (1 / 16 : ℝ) ≤ 1 / 3) ▸ hc),
      intervalIntegral.integral_zero]
  have h_zero_12_tau : ∫ s in (1 / 2 : ℝ)..(2 / 3 * (1 - Δ)), integr s = 0 := by
    have hc : EqOn integr (fun _ ↦ 0) (Icc (1 / 2) (2 / 3 * (1 - Δ))) := fun s hs ↦ by
      have hms : (-s : ℝ) ∈ Icc (-maturationHorizon 4 2) 0 := by
        rw [hh]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hback := backTime_of_mem glipG_basic.isBasicAssumptions.pos_horizon.le hms
      have hf0 : fφ (-s) = 0 := by
        have hcb0 := glipCosineBump_eq_zero_of_ge (by norm_num : (1 / 3 : ℝ) < 1 / 2) hs.1
        dsimp only [fφ]; rw [neg_neg, hcb0, mul_zero, zero_mul]
      have hη0 : fη (-s) = 0 := by
        have hcb0 := glipCosineBump_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 16) (s := s)
          (by linarith [hs.1])
        dsimp only [fη, ζ]; rw [neg_neg, hcb0, mul_zero]
      dsimp only [integr]; rw [hback, hψ_rep ⟨-s, hms⟩, hf0, hη0, zero_add]
      dsimp only [glipD]
      rw [mul_zero, zero_sub, glipG_partialDerivFst, Real.sin_zero, mul_zero, neg_zero]
    rw [intervalIntegral.integral_congr (uIcc_of_le h12_tau ▸ hc), intervalIntegral.integral_zero]
  have h_eq_3_12 : ∫ s in (1 / 3 : ℝ)..(1 / 2 : ℝ), integr s =
      Real.cos ((64 : ℝ) ^ (N + 1) * Real.pi * Δ) * ((r / 48 : ℝ) * (2 : ℝ) ^ (-(N + 1 : ℤ))) := by
    have hc : EqOn integr (fun s ↦ (r / 2 : ℝ) * (glipOmega (1 - 3 / 2 * s - Δ) *
        (((1 - Real.cos (8 * Real.pi * (1 - 3 / 2 * s))) / 2) *
          Real.sin ((64 : ℝ) ^ (N + 1) * Real.pi * (1 - 3 / 2 * s))))) (Icc (1 / 3) (1 / 2)) := by
      intro s hs
      have hfl := hflow s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hms : (-s : ℝ) ∈ Icc (-maturationHorizon 4 2) 0 := by
        rw [hh]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hback := backTime_of_mem glipG_basic.isBasicAssumptions.pos_horizon.le hms
      have hη0 : fη (-s) = 0 := by
        have hcb0 := glipCosineBump_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 16) (s := s)
          (by linarith [hs.1])
        dsimp only [fη, ζ]; rw [neg_neg, hcb0, mul_zero]
      have hcb : glipCosineBump (1 / 3) (1 / 2) (by norm_num) s =
          (1 - Real.cos (2 * Real.pi * (s - 1 / 3) / (1 / 2 - 1 / 3))) / 2 :=
        glipCosineBump_eq_of_mem (by norm_num : (1 / 3 : ℝ) < 1 / 2) hs
      have hcos_eq : Real.cos (2 * Real.pi * (s - 1 / 3) / (1 / 2 - 1 / 3)) =
          Real.cos (8 * Real.pi * (1 - 3 / 2 * s)) := by
        have hper := Real.cos_add_int_mul_two_pi (-(8 * Real.pi * (1 - 3 / 2 * s))) 2
        push_cast at hper
        rw [show 2 * Real.pi * (s - 1 / 3) / (1 / 2 - 1 / 3) =
          -(8 * Real.pi * (1 - 3 / 2 * s)) + 2 * (2 * Real.pi) by ring, hper, Real.cos_neg]
      dsimp only [integr]
      rw [hfl, hback, hψ_rep ⟨-s, hms⟩, hη0, add_zero,
        glipG_partialDerivFst_zero_of_le (by linarith [hs.1]), sub_zero, glipD]
      dsimp only [fφ]; rw [neg_neg, hcb, hcos_eq]; ring
    rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) ▸ hc),
      intervalIntegral.integral_const_mul, glip_sub_one_three_half_integral N Δ]
    ring
  have hcos_zero : Real.cos ((64 : ℝ) ^ (N + 1) * Real.pi * Δ) = 0 := by
    have h64_cancel : (64 : ℝ) ^ (N + 1) * Real.pi * Δ = Real.pi / 2 := by
      rw [hΔ_eq, show -(N + 1 : ℤ) = -((N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      have hne : (64 : ℝ) ^ (N + 1) ≠ 0 := by positivity
      field_simp [hne]
    rw [h64_cancel, Real.cos_pi_div_two]
  change |∫ s in (0 : ℝ)..(2 / 3 * (1 - Δ)), integr s| ≤ 256 * (64 : ℝ) ^ (-(N + 1 : ℤ))
  rw [hsplit, h_zero_16_3, add_zero, h_zero_12_tau, add_zero, h_eq_3_12, hcos_zero, zero_mul,
    add_zero]
  have h2c : 2 * c ≤ 512 * Δ := by linarith
  rw [hΔ_eq] at h2c; linarith

private lemma glip_exp_diff_bound (M : ℝ) :
    ∀ x y : ℝ, -M ≤ x → x ≤ y → Real.exp (-M) * (y - x) ≤ Real.exp y - Real.exp x :=
  fun x y hx hxy ↦ Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x y)
    Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn (C := Real.exp (-M))
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [Real.deriv_exp, Real.exp_le_exp]
      exact hx.trans ht.1.le)
    x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy

private lemma glip_mode_pair {r δ : ℝ} (hr_pos : 0 < r) (hr_delta : r ≤ δ / 2)
    (hδ : 0 < δ) {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_quarter : c₀ ≤ 1 / 4) (hc₀_delta : c₀ ≤ δ / 4)
    (M : ℕ) (hM_delta : (1 / 2 : ℝ) * (64 : ℝ) ^ (-(M + 1 : ℤ)) ≤ c₀ / 256)
    (hM_gap : 256 * (64 : ℝ) ^ (-(M + 1 : ℤ)) ≤ (r / 96 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ)))
    (hr_half : r ≤ 1 / 2) :
    let hneg : -maturationHorizon 4 2 < 0 :=
      neg_lt_zero.mpr glipG_basic.isBasicAssumptions.pos_horizon
    ∃ uφ ψ : ODE.IntervalH1 (-maturationHorizon 4 2) 0,
      dist (TauCeti.W1p.intervalRepresentativeL hneg uφ) 0 < δ ∧
      dist (TauCeti.W1p.intervalRepresentativeL hneg ψ) 0 < δ ∧
      (1 / 256 : ℝ) * r * (2 : ℝ) ^ (-(M + 1 : ℤ)) ≤
        |maturationFactor glipG_basic.isBasicAssumptions uφ -
          maturationFactor glipG_basic.isBasicAssumptions ψ| ∧
      dist uφ ψ ≤ 256 * (1 + 16 * Real.pi) * (64 : ℝ) ^ (-(M + 1 : ℤ)) := by
  intro hneg
  have hh : maturationHorizon 4 2 = 2 := by norm_num [maturationHorizon_def]
  let Δ : ℝ := (1 / 2 : ℝ) * (64 : ℝ) ^ (-(M + 1 : ℤ))
  have hΔ_pos : 0 < Δ := by positivity
  obtain ⟨c, hc_pos, hc_le_c₀, hc_le_256Δ, hc_eq⟩ :=
    exists_glipEtaAmp hc₀_pos (hc₀_quarter.trans (by norm_num)) hΔ_pos hM_delta
  have hc1 : c ≤ 1 / 4 := hc_le_c₀.trans hc₀_quarter
  let ζ := glipCosineBump 0 (1 / 16) (by norm_num)
  let ζ' := glipCosineBumpDeriv 0 (1 / 16) (by norm_num)
  let bφ := glipCosineBump (1 / 3) (1 / 2) (by norm_num)
  let bφ' := glipCosineBumpDeriv (1 / 3) (1 / 2) (by norm_num)
  let fφ : ℝ → ℝ := fun t ↦
    (r / 2) * bφ (-t) * Real.sin ((64 : ℝ) ^ (M + 1) * Real.pi * (1 - 3 / 2 * (-t)))
  let fφ' : ℝ → ℝ := fun t ↦
    (r / 2) * ((-bφ' (-t)) * Real.sin ((64 : ℝ) ^ (M + 1) * Real.pi * (1 - 3 / 2 * (-t))) +
      bφ (-t) * (Real.cos ((64 : ℝ) ^ (M + 1) * Real.pi * (1 - 3 / 2 * (-t))) *
        ((64 : ℝ) ^ (M + 1) * Real.pi * (3 / 2))))
  have hfφ_deriv : ∀ t, HasDerivAt fφ (fφ' t) t := fun t ↦ by
    have hb_d : HasDerivAt (fun x ↦ bφ (-x)) (-bφ' (-t)) t := by
      have hc := (hasDerivAt_glipCosineBump (by norm_num : (1 / 3 : ℝ) < 1 / 2) (-t)).comp t
        (hasDerivAt_neg t)
      exact hc.congr_deriv (by ring)
    have ha_d : HasDerivAt (fun x ↦ (64 : ℝ) ^ (M + 1) * Real.pi * (1 - 3 / 2 * (-x)))
        ((64 : ℝ) ^ (M + 1) * Real.pi * (3 / 2)) t := by
      have h1 : HasDerivAt (fun x ↦ 1 - 3 / 2 * (-x)) (3 / 2) t := by
        simpa only [neg_neg, mul_one] using
          (((hasDerivAt_neg t).const_mul (3 / 2 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
      simpa only [mul_assoc] using h1.const_mul ((64 : ℝ) ^ (M + 1) * Real.pi)
    exact ((hb_d.const_mul (r / 2)).fun_mul ha_d.sin).congr_deriv (by dsimp only [fφ']; ring)
  have hfφ'_cont : Continuous fφ' :=
    continuous_const.mul
      ((((continuous_glipCosineBumpDeriv (by norm_num)).comp continuous_neg).neg.mul
        (Real.continuous_sin.comp (continuous_const.mul
          (continuous_const.sub (continuous_const.mul continuous_neg))))).add
        (((continuous_glipCosineBump (by norm_num)).comp continuous_neg).mul
          ((Real.continuous_cos.comp (continuous_const.mul
            (continuous_const.sub (continuous_const.mul continuous_neg)))).mul continuous_const)))
  have hfφ_bd : ∀ t, |fφ t| ≤ r / 2 := fun t ↦ by
    dsimp only [fφ]; rw [abs_mul, abs_mul, abs_of_pos (half_pos hr_pos)]
    have hb := glipCosineBump_bounds (by norm_num : (1 / 3 : ℝ) < 1 / 2) (-t)
    rw [abs_of_nonneg hb.1]
    have h1 := mul_le_of_le_one_right (half_pos hr_pos).le hb.2
    exact (mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) (half_pos hr_pos).le).trans_eq
      (mul_one _)
  have hfφ'_bd : ∀ t, |fφ' t| ≤ (r / 2) * (6 * Real.pi + (64 : ℝ) ^ (M + 1) * Real.pi * (3 / 2)) :=
    fun t ↦ by
      dsimp only [fφ']; rw [abs_mul, abs_of_pos (half_pos hr_pos)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
        (half_pos hr_pos).le
      · rw [abs_mul, abs_neg]
        have hbd := glipCosineBumpDeriv_abs_le (by norm_num : (1 / 3 : ℝ) < 1 / 2) (-t)
        rw [show Real.pi / (1 / 2 - 1 / 3) = 6 * Real.pi by ring] at hbd
        exact (mul_le_mul hbd (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      · rw [abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < (64 : ℝ) ^ (M + 1) * Real.pi * (3 / 2))]
        have hb := glipCosineBump_bounds (by norm_num : (1 / 3 : ℝ) < 1 / 2) (-t)
        rw [abs_of_nonneg hb.1]
        have hcos_bd :
            bφ (-t) * |Real.cos ((64 : ℝ) ^ (M + 1) * Real.pi * (1 - 3 / 2 * -t))| ≤ 1 :=
          (mul_le_mul hb.2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
        dsimp only [bφ] at hcos_bd
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hcos_bd (by positivity)).trans_eq (one_mul _)
  obtain ⟨uφ, huφ_rep, _⟩ := exists_intervalH1_of_c1_bounds hneg hfφ_deriv hfφ'_cont
    (fun t _ ↦ hfφ_bd t) (fun t _ ↦ hfφ'_bd t)
  let fη : ℝ → ℝ := fun t ↦ c * ζ (-t)
  let fη' : ℝ → ℝ := fun t ↦ c * (-ζ' (-t))
  have hfη_deriv : ∀ t, HasDerivAt fη (fη' t) t := fun t ↦ by
    have h1 := (hasDerivAt_glipCosineBump (by norm_num : (0 : ℝ) < 1 / 16) (-t)).comp t
      (hasDerivAt_neg t)
    simpa only [fη, fη', Function.comp_def, mul_neg, mul_one] using h1.const_mul c
  have hfη'_cont : Continuous fη' :=
    continuous_const.mul ((continuous_glipCosineBumpDeriv (by norm_num)).comp continuous_neg |>.neg)
  have hfη_bd : ∀ t, |fη t| ≤ c := fun t ↦ by
    dsimp only [fη]; rw [abs_mul, abs_of_pos hc_pos]
    have hζ := glipCosineBump_bounds (by norm_num : (0 : ℝ) < 1 / 16) (-t)
    rw [abs_of_nonneg hζ.1]; exact mul_le_of_le_one_right hc_pos.le hζ.2
  have hfη'_bd : ∀ t, |fη' t| ≤ 16 * Real.pi * c := fun t ↦ by
    dsimp only [fη']; rw [abs_mul, abs_neg, abs_of_pos hc_pos]
    have hbd := glipCosineBumpDeriv_abs_le (by norm_num : (0 : ℝ) < 1 / 16) (-t)
    rw [show Real.pi / (1 / 16 - 0) = 16 * Real.pi by ring] at hbd
    exact (mul_le_mul_of_nonneg_left hbd hc_pos.le).trans_eq (by ring)
  obtain ⟨uη, huη_rep, huη_norm⟩ := exists_intervalH1_of_c1_bounds hneg hfη_deriv hfη'_cont
    (fun t _ ↦ hfη_bd t) (fun t _ ↦ hfη'_bd t)
  let ψ : ODE.IntervalH1 (-maturationHorizon 4 2) 0 := uφ + uη
  have hψ_rep : ∀ t : Icc (-maturationHorizon 4 2) 0,
      TauCeti.W1p.intervalRepresentativeL hneg ψ t = fφ t.1 + fη t.1 := fun t ↦ by
    simp only [ψ, map_add, ContinuousMap.add_apply, huφ_rep t, huη_rep t]
  have huφ_ball : dist (TauCeti.W1p.intervalRepresentativeL hneg uφ) 0 < δ := by
    rw [dist_zero_right, ContinuousMap.norm_lt_iff _ hδ]
    intro t; rw [Real.norm_eq_abs, huφ_rep t]; exact (hfφ_bd t.1).trans_lt (by linarith)
  have hψ_ball : dist (TauCeti.W1p.intervalRepresentativeL hneg ψ) 0 < δ := by
    rw [dist_zero_right, ContinuousMap.norm_lt_iff _ hδ]
    intro t; rw [Real.norm_eq_abs, hψ_rep t]
    exact (abs_add_le _ _).trans_lt (by linarith [hfφ_bd t.1, hfη_bd t.1])
  have huφ_zero :
      TauCeti.W1p.intervalRepresentativeL hneg uφ ⟨0, right_mem_Icc.mpr hneg.le⟩ = 0 := by
    rw [huφ_rep ⟨0, _⟩]; dsimp only [fφ, bφ]
    rw [neg_zero, glipCosineBump_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num),
      mul_zero, zero_mul]
  have hψ_zero : TauCeti.W1p.intervalRepresentativeL hneg ψ ⟨0, right_mem_Icc.mpr hneg.le⟩ = 0 := by
    rw [hψ_rep ⟨0, _⟩]
    have h1 : fφ 0 = 0 := by
      dsimp only [fφ, bφ]
      rw [neg_zero, glipCosineBump_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num),
        mul_zero, zero_mul]
    have h2 : fη 0 = 0 := by
      dsimp only [fη, ζ]
      rw [neg_zero, glipCosineBump_eq_zero_of_le (by norm_num : (0 : ℝ) < 1 / 16) le_rfl, mul_zero]
    rw [h1, h2, add_zero]
  have hG_phi : maturationFactor glipG_basic.isBasicAssumptions uφ =
      (3 / 2 : ℝ) * Real.exp ((r / 48 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ))) := by
    rw [maturationFactor_eq _ (fun _ _ ↦ mem_univ _), maturationFactorC0_def,
      glip_exp_phi_eq uφ huφ_rep]
    have h0eq : TauCeti.W1p.intervalRepresentativeL hneg uφ
        ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr glipG_basic.isBasicAssumptions.pos_horizon.le)⟩ =
        0 := huφ_zero
    rw [h0eq, glipG_eq_three_halves_of_zero 1]
  have hG_psi : maturationFactor glipG_basic.isBasicAssumptions ψ =
      (3 / 2 : ℝ) * Real.exp (maturationExponentC0 glipG_basic.isBasicAssumptions
        (TauCeti.W1p.intervalRepresentativeL hneg ψ) (fun _ ↦ mem_univ _)) := by
    rw [maturationFactor_eq _ (fun _ _ ↦ mem_univ _), maturationFactorC0_def]
    have h0eq : TauCeti.W1p.intervalRepresentativeL hneg ψ
        ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr glipG_basic.isBasicAssumptions.pos_horizon.le)⟩ =
        0 := hψ_zero
    rw [h0eq, glipG_eq_three_halves_of_zero 1]
  have h2le : (2 : ℝ) ^ (-(M + 1 : ℤ)) ≤ 1 := by
    rw [show -(M + 1 : ℤ) = -((M + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hE_psi_abs : |maturationExponentC0 glipG_basic.isBasicAssumptions
      (TauCeti.W1p.intervalRepresentativeL hneg ψ) (fun _ ↦ mem_univ _)| ≤
      256 * (64 : ℝ) ^ (-(M + 1 : ℤ)) :=
    glip_exp_psi_abs_le hc_pos hc1 ⟨hc_eq, by rw [hc_eq]; exact hc_le_256Δ⟩ ψ hψ_rep
  have hE_psi_bd : |maturationExponentC0 glipG_basic.isBasicAssumptions
      (TauCeti.W1p.intervalRepresentativeL hneg ψ) (fun _ ↦ mem_univ _)| ≤ 1 :=
    hE_psi_abs.trans (hM_gap.trans (by nlinarith))
  have hG_lower : (1 / 256 : ℝ) * r * (2 : ℝ) ^ (-(M + 1 : ℤ)) ≤
      |maturationFactor glipG_basic.isBasicAssumptions uφ -
        maturationFactor glipG_basic.isBasicAssumptions ψ| := by
    have hexp_diff : (1 / 4 : ℝ) * ((r / 96 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ))) ≤
        Real.exp ((r / 48 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ))) -
          Real.exp (maturationExponentC0 glipG_basic.isBasicAssumptions
            (TauCeti.W1p.intervalRepresentativeL hneg ψ) (fun _ ↦ mem_univ _)) := by
      have hgap : (r / 96 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ)) ≤
          (r / 48 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ)) -
            maturationExponentC0 glipG_basic.isBasicAssumptions
              (TauCeti.W1p.intervalRepresentativeL hneg ψ) (fun _ ↦ mem_univ _) := by
        linarith [(abs_le.mp hE_psi_abs).2, hM_gap]
      have hxy : maturationExponentC0 glipG_basic.isBasicAssumptions
          (TauCeti.W1p.intervalRepresentativeL hneg ψ) (fun _ ↦ mem_univ _) ≤
          (r / 48 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ)) := by
        have hpos_term : (0 : ℝ) < (r / 96 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ)) := by positivity
        linarith
      have hdiff_ge := glip_exp_diff_bound 1
        (maturationExponentC0 glipG_basic.isBasicAssumptions
          (TauCeti.W1p.intervalRepresentativeL hneg ψ) (fun _ ↦ mem_univ _))
        ((r / 48 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ))) (abs_le.mp hE_psi_bd).1 hxy
      exact (mul_le_mul glip_exp_neg_one_ge hgap (by positivity) (by positivity)).trans hdiff_ge
    rw [hG_phi, hG_psi, ← mul_sub]
    have hmul_ge : (3 / 2 : ℝ) * ((1 / 4 : ℝ) * ((r / 96 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ)))) ≤
        (3 / 2 : ℝ) * (Real.exp ((r / 48 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ))) -
          Real.exp (maturationExponentC0 glipG_basic.isBasicAssumptions
            (TauCeti.W1p.intervalRepresentativeL hneg ψ) (fun _ ↦ mem_univ _))) :=
      mul_le_mul_of_nonneg_left hexp_diff (by norm_num)
    have h3 : (1 / 256 : ℝ) * r * (2 : ℝ) ^ (-(M + 1 : ℤ)) =
        (3 / 2 : ℝ) * ((1 / 4 : ℝ) * ((r / 96 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ)))) := by ring
    exact (h3.trans_le hmul_ge).trans (le_abs_self _)
  have hdist_le : dist uφ ψ ≤ Real.sqrt 2 * (1 + 16 * Real.pi) * c := by
    have hnorm_sub : uφ - ψ = -uη := by
      apply TauCeti.W1p.intervalRepresentativeL_injective hneg
      ext t
      rw [map_sub, map_neg, ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_neg,
        Pi.neg_apply, huφ_rep t, hψ_rep t, huη_rep t]
      ring
    rw [dist_eq_norm, hnorm_sub, norm_neg]
    rw [show (0 : ℝ) - (-maturationHorizon 4 2) = 2 by rw [hh]; norm_num] at huη_norm
    have hsq : ‖uη‖ ^ 2 ≤ (Real.sqrt 2 * (1 + 16 * Real.pi) * c) ^ 2 := by
      have h16 : c ^ 2 + (16 * Real.pi * c) ^ 2 ≤ ((1 + 16 * Real.pi) * c) ^ 2 := by
        have hpi : 0 ≤ 16 * Real.pi * c ^ 2 := by positivity
        linarith [show ((1 + 16 * Real.pi) * c) ^ 2 = c ^ 2 + (16 * Real.pi * c) ^ 2 +
          2 * (16 * Real.pi * c ^ 2) by ring]
      have h2r : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc ‖uη‖ ^ 2 ≤ 2 * (c ^ 2 + (16 * Real.pi * c) ^ 2) := huη_norm
        _ ≤ 2 * ((1 + 16 * Real.pi) * c) ^ 2 := by linarith
        _ = Real.sqrt 2 ^ 2 * ((1 + 16 * Real.pi) * c) ^ 2 := by rw [h2r]
        _ = (Real.sqrt 2 * (1 + 16 * Real.pi) * c) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hdist_2 : dist uφ ψ ≤ 256 * (1 + 16 * Real.pi) * (64 : ℝ) ^ (-(M + 1 : ℤ)) := by
    have h128 : c ≤ 128 * (64 : ℝ) ^ (-(M + 1 : ℤ)) := by
      have h' := hc_le_256Δ; dsimp only [Δ] at h'; linarith
    have h2_le_sqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hstep1 := hdist_le.trans (mul_le_mul_of_nonneg_left h128 (by positivity))
    have hstep2 : Real.sqrt 2 * (1 + 16 * Real.pi) * (128 * (64 : ℝ) ^ (-(M + 1 : ℤ))) ≤
        2 * (1 + 16 * Real.pi) * (128 * (64 : ℝ) ^ (-(M + 1 : ℤ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le_sqrt (by positivity))
        (by positivity)
    exact hstep1.trans (hstep2.trans_eq (by ring))
  exact ⟨uφ, ψ, huφ_ball, hψ_ball, hG_lower, hdist_2⟩

/-- **Statement-level counterexample to Lemma 3.10 without bounded weak
derivatives**: there exist `x₁, x₂, b, ε, K : ℝ` and rate functions `q, β, d, g` satisfying
`IsGlobalBasicAssumptions` (hence `IsBasicAssumptions` on `I = J = univ`) together with
`φ : ODE.IntervalH1 (-maturationHorizon b K) 0` (explicitly `φ = 0`) such that for EVERY radius
`δ > 0`, `maturationFactor` fails to be `LipschitzOnWith L` on the open $C^0$-ball
`{u | dist (intervalRepresentativeL hneg u) (intervalRepresentativeL hneg φ) < δ}` for every
`L : ℝ≥0`. -/
theorem erratum_glip_not_lipschitz :
    ∃ (x₁ x₂ b ε K : ℝ) (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ)
        (h_basic : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g)
        (φ : ODE.IntervalH1 (-maturationHorizon b K) 0),
      ∀ δ : ℝ, 0 < δ → ¬ ∃ L : ℝ≥0,
        LipschitzOnWith L (maturationFactor h_basic.isBasicAssumptions)
          {u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
            dist (TauCeti.W1p.intervalRepresentativeL
              (neg_lt_zero.mpr h_basic.isBasicAssumptions.pos_horizon) u)
              (TauCeti.W1p.intervalRepresentativeL
                (neg_lt_zero.mpr h_basic.isBasicAssumptions.pos_horizon) φ) < δ} := by
  refine ⟨0, 1, 4, 1, 2, fun _ ↦ 0, fun _ ↦ 0, glipD, glipG, glipG_basic, 0, ?_⟩
  intro δ hδ ⟨L, hLip⟩
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
  let c₀ : ℝ := min (1 / 4) (δ / 4)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by linarith)
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt
    ((L : ℝ) * (256 * (1 + 16 * Real.pi)) / ((1 / 256 : ℝ) * r) + 1) (by norm_num : (1 : ℝ) < 32)
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (1 / 2 / (c₀ / 256) + 1) (by norm_num : (1 : ℝ) < 64)
  obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt
    (2 * 384 * 256 / (r * 3 / 32) + 1) (by norm_num : (1 : ℝ) < 32)
  let M : ℕ := max N₀ (max N₁ N₂) + 1
  have hM_delta : (1 / 2 : ℝ) * (64 : ℝ) ^ (-(M + 1 : ℤ)) ≤ c₀ / 256 := by
    have hlt : (1 / 2 : ℝ) / (c₀ / 256) < (64 : ℝ) ^ (M + 1) :=
      (hN₁.trans_le (pow_le_pow_right₀ (by norm_num) (by omega : N₁ ≤ M + 1))).trans_le'
        (by linarith)
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [show -(M + 1 : ℤ) = -((M + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      mul_inv_le_iff₀ (by positivity)]
    linarith
  have hM_gap : 256 * (64 : ℝ) ^ (-(M + 1 : ℤ)) ≤ (r / 96 : ℝ) * (2 : ℝ) ^ (-(M + 1 : ℤ)) := by
    have hlt : 2 * 384 * 256 / (r * 3 / 32) < (32 : ℝ) ^ (M + 1) :=
      (hN₂.trans_le (pow_le_pow_right₀ (by norm_num) (by omega : N₂ ≤ M + 1))).trans_le'
        (by linarith)
    rw [div_lt_iff₀ (by positivity)] at hlt
    have hpow64 : (64 : ℝ) ^ (-(M + 1 : ℤ)) =
        (32 : ℝ) ^ (-(M + 1 : ℤ)) * (2 : ℝ) ^ (-(M + 1 : ℤ)) := by rw [← mul_zpow]; norm_num
    have h_inv : 256 * (32 : ℝ) ^ (-(M + 1 : ℤ)) ≤ r / 96 := by
      rw [show -(M + 1 : ℤ) = -((M + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        mul_comm (256 : ℝ), ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
      nlinarith
    rw [hpow64, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h_inv (by positivity)
  obtain ⟨uφ, ψ, huφ_ball, hψ_ball, hG_lower, hdist_2⟩ :=
    glip_mode_pair hr_pos (min_le_right _ _) hδ hc₀_pos (min_le_left _ _) (min_le_right _ _)
      M hM_delta hM_gap (min_le_left _ _)
  have hLip_d := hLip.dist_le_mul uφ (by simpa only [mem_ofPred_eq, map_zero] using huφ_ball) ψ
    (by simpa only [mem_ofPred_eq, map_zero] using hψ_ball)
  rw [Real.dist_eq] at hLip_d
  have hcombine : (1 / 256 : ℝ) * r * (2 : ℝ) ^ (-(M + 1 : ℤ)) ≤
      (L : ℝ) * (256 * (1 + 16 * Real.pi)) * (64 : ℝ) ^ (-(M + 1 : ℤ)) := by
    calc (1 / 256 : ℝ) * r * (2 : ℝ) ^ (-(M + 1 : ℤ))
        ≤ |maturationFactor glipG_basic.isBasicAssumptions uφ -
            maturationFactor glipG_basic.isBasicAssumptions ψ| := hG_lower
      _ ≤ (L : ℝ) * dist uφ ψ := hLip_d
      _ ≤ (L : ℝ) * (256 * (1 + 16 * Real.pi) * (64 : ℝ) ^ (-(M + 1 : ℤ))) :=
          mul_le_mul_of_nonneg_left hdist_2 L.coe_nonneg
      _ = (L : ℝ) * (256 * (1 + 16 * Real.pi)) * (64 : ℝ) ^ (-(M + 1 : ℤ)) := by ring
  have hpow64 : (64 : ℝ) ^ (-(M + 1 : ℤ)) =
      (32 : ℝ) ^ (-(M + 1 : ℤ)) * (2 : ℝ) ^ (-(M + 1 : ℤ)) := by rw [← mul_zpow]; norm_num
  rw [hpow64] at hcombine
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(M + 1 : ℤ)) := by positivity
  have h_drop2 : (1 / 256 : ℝ) * r ≤
      (L : ℝ) * (256 * (1 + 16 * Real.pi)) * (32 : ℝ) ^ (-(M + 1 : ℤ)) := by
    have hmul := mul_le_mul_of_nonneg_right hcombine (inv_nonneg.mpr h2pos.le)
    have hcancel := mul_inv_cancel₀ h2pos.ne'
    calc (1 / 256 : ℝ) * r
        = (1 / 256 : ℝ) * r * ((2 : ℝ) ^ (-(M + 1 : ℤ)) * ((2 : ℝ) ^ (-(M + 1 : ℤ)))⁻¹) := by
            rw [hcancel, mul_one]
      _ = (1 / 256 : ℝ) * r * (2 : ℝ) ^ (-(M + 1 : ℤ)) * ((2 : ℝ) ^ (-(M + 1 : ℤ)))⁻¹ := by ring
      _ ≤ (L : ℝ) * (256 * (1 + 16 * Real.pi)) * ((32 : ℝ) ^ (-(M + 1 : ℤ)) *
            (2 : ℝ) ^ (-(M + 1 : ℤ))) * ((2 : ℝ) ^ (-(M + 1 : ℤ)))⁻¹ := hmul
      _ = (L : ℝ) * (256 * (1 + 16 * Real.pi)) * (32 : ℝ) ^ (-(M + 1 : ℤ)) *
            ((2 : ℝ) ^ (-(M + 1 : ℤ)) * ((2 : ℝ) ^ (-(M + 1 : ℤ)))⁻¹) := by ring
      _ = (L : ℝ) * (256 * (1 + 16 * Real.pi)) * (32 : ℝ) ^ (-(M + 1 : ℤ)) := by
            rw [hcancel, mul_one]
  have hneg_cast : -(M + 1 : ℤ) = -((M + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hneg_cast, zpow_neg, zpow_natCast] at h_drop2
  have h32pos : (0 : ℝ) < (32 : ℝ) ^ (M + 1) := by positivity
  have h_final : (32 : ℝ) ^ (M + 1) ≤
      (L : ℝ) * (256 * (1 + 16 * Real.pi)) / ((1 / 256 : ℝ) * r) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 / 256 : ℝ) * r), mul_comm ((32 : ℝ) ^ (M + 1))]
    have hinv := mul_le_mul_of_nonneg_right h_drop2 h32pos.le
    calc (1 / 256 : ℝ) * r * (32 : ℝ) ^ (M + 1)
        ≤ (L : ℝ) * (256 * (1 + 16 * Real.pi)) * ((32 : ℝ) ^ (M + 1))⁻¹ *
            (32 : ℝ) ^ (M + 1) := hinv
      _ = (L : ℝ) * (256 * (1 + 16 * Real.pi)) *
            (((32 : ℝ) ^ (M + 1))⁻¹ * (32 : ℝ) ^ (M + 1)) := by ring
      _ = (L : ℝ) * (256 * (1 + 16 * Real.pi)) := by rw [inv_mul_cancel₀ h32pos.ne', mul_one]
  have hN0_lt : (L : ℝ) * (256 * (1 + 16 * Real.pi)) / ((1 / 256 : ℝ) * r) < (32 : ℝ) ^ (M + 1) :=
    (hN₀.trans_le (pow_le_pow_right₀ (by norm_num) (by omega : N₀ ≤ M + 1))).trans_le'
      (by linarith)
  linarith

end Papers.arxiv_2406_06630
