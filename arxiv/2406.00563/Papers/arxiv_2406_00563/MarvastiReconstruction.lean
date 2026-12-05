module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Johnny, Shahrokh Valaee, "Reflection
   Map Construction: Enhancing and Speeding Up Indoor Localization", arXiv:2406.00563 (v1),
   https://arxiv.org/abs/2406.00563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.SpecialFunctions.SincLp
public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2406_00563.ReflectorConstruction

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D Ideal Low-Pass Sinc Filtering and Marvasti Iterative Reconstruction

Formalizes Appendix B (`\label{recoverysetMsfromMd}`, `main.tex:923-961`, Eqs. (43)–(48)) of
Johnny and Valaee (`arXiv:2406.00563v1`) inside `namespace Papers.arxiv_2406_00563`.

## Main declarations

- Ideal 2D low-pass sinc kernel (Eq. (43)): `lowPassKernel2D`, `lowPassKernel2D_def`,
  `continuous_lowPassKernel2D`, `lowPassKernel2D_zero`, `lowPassKernel2D_neg`,
  `lowPassKernel2D_eq_sin_div`, `memLp_two_lowPassKernel2D`.
- Ideal 2D rectangular low-pass transfer function (Eq. (44)) and Fourier inversion:
  `lowPassTransfer2D`, `lowPassTransfer2D_def`, `lowPassTransfer2D_of_lt`,
  `lowPassTransfer2D_of_gt`, `integral_lowPassTransfer2D_mul_exp`.
- Canonical 2D low-pass convolution and reproducing-kernel fixed-point theorems:
  `lowPassConv2D`, `lowPassConv2D_def`, `lowPassConv2D_eq_integral`,
  `convolutionExists_lowPassKernel2D_of_memLp_two`, `lowPassConv2D_add`, `lowPassConv2D_smul`,
  `lowPassConv2D_sub`, `lowPassConv2D_eq_self_of_plancherel`,
  `lowPassConv2D_eq_self_of_bochnerFourier`, `lowPassConv2D_eq_self_of_isRealBandLimited`,
  `lowPassConv2D_lowPassKernel2D`.
- Discrete sampling operator and Marvasti iterative reconstruction (Eqs. (45)–(48)):
  `discreteSampleConv`, `discreteSampleConv_def`, `discreteSampleConv_eq_sum_lowPassKernel2D`,
  `discreteSampleConv_eq_integral_dirac`, `marvastiIterationStep`, `marvastiIterationStep_def`,
  `marvastiIterationStep_fixedPoint`, `marvasti_nonstrict_difference_counterexample`,
  `marvastiIteration_tendsto`, `marvastiIteration_L2_tendsto`,
  `marvastiReconstruction_nonvacuous`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2406_00563

/-! ### Planar coordinate isomorphism and Fubini helpers -/

private noncomputable def point2DToProd : Point2D ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem measurePreserving_point2DToProd : MeasurePreserving point2DToProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem point2DToProd_apply (p : Point2D) : point2DToProd p = (pointX p, pointY p) := by
  rw [pointX_def, pointY_def]; rfl

private theorem point2DToProd_symm_apply (q : ℝ × ℝ) :
    point2DToProd.symm q = point2D q.1 q.2 := by
  apply point2D_ext
  · have h := congrArg Prod.fst (point2DToProd.apply_symm_apply q)
    rwa [point2DToProd_apply] at h
  · have h := congrArg Prod.snd (point2DToProd.apply_symm_apply q)
    rwa [point2DToProd_apply] at h

private theorem integral_point2D_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Point2D → E) :
    (∫ p : Point2D, f p) = ∫ q : ℝ × ℝ, f (point2D q.1 q.2) ∂(volume.prod volume) := by
  rw [← Measure.volume_eq_prod, ← measurePreserving_point2DToProd.symm.integral_comp']
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  rw [point2DToProd_symm_apply]

private theorem inner_point2D (p q : Point2D) :
    ⟪p, q⟫_ℝ = pointX p * pointX q + pointY p * pointY q := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
  change pointX q * pointX p + pointY q * pointY p = pointX p * pointX q + pointY p * pointY q
  ring

/-! ### Ideal 2D low-pass sinc kernel `lowPassKernel2D` (Eq. (43)) -/

/-- Two-dimensional ideal low-pass sinc kernel with cutoff frequency $\lambda_{\mathrm{m}}$:
$l(x, y) = 4\lambda_{\mathrm{m}}^2 \mathrm{sinc}(2\pi \lambda_{\mathrm{m}} x)
\mathrm{sinc}(2\pi \lambda_{\mathrm{m}} y)$ (Eq. (43), `main.tex:931-933`). -/
noncomputable def lowPassKernel2D (lam_m : ℝ) (p : Point2D) : ℝ :=
  (2 * lam_m) * Real.sinc (2 * Real.pi * lam_m * pointX p) *
    ((2 * lam_m) * Real.sinc (2 * Real.pi * lam_m * pointY p))

theorem lowPassKernel2D_def (lam_m : ℝ) (p : Point2D) :
    lowPassKernel2D lam_m p =
      (2 * lam_m) * Real.sinc (2 * Real.pi * lam_m * pointX p) *
        ((2 * lam_m) * Real.sinc (2 * Real.pi * lam_m * pointY p)) := by
  unfold lowPassKernel2D; rfl

@[simp]
theorem lowPassKernel2D_point2D (lam_m x y : ℝ) :
    lowPassKernel2D lam_m (point2D x y) =
      (2 * lam_m) * Real.sinc (2 * Real.pi * lam_m * x) *
        ((2 * lam_m) * Real.sinc (2 * Real.pi * lam_m * y)) := by
  rw [lowPassKernel2D_def, pointX_point2D, pointY_point2D]

theorem continuous_lowPassKernel2D (lam_m : ℝ) : Continuous (lowPassKernel2D lam_m) := by
  simp_rw [funext (lowPassKernel2D_def lam_m), pointX_def, pointY_def]
  have h0 : Continuous fun p : Point2D ↦ p 0 := by fun_prop
  have h1 : Continuous fun p : Point2D ↦ p 1 := by fun_prop
  exact (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul h0))).mul
    (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul h1)))

@[simp]
theorem lowPassKernel2D_zero (lam_m : ℝ) : lowPassKernel2D lam_m 0 = 4 * lam_m ^ 2 := by
  rw [lowPassKernel2D_def, pointX_zero, pointY_zero, mul_zero, Real.sinc_zero]
  ring

@[simp]
theorem lowPassKernel2D_neg (lam_m : ℝ) (p : Point2D) :
    lowPassKernel2D lam_m (-p) = lowPassKernel2D lam_m p := by
  have hx : pointX (-p) = -pointX p := rfl
  have hy : pointY (-p) = -pointY p := rfl
  rw [lowPassKernel2D_def, lowPassKernel2D_def, hx, hy, mul_neg, mul_neg,
    Real.sinc_neg, Real.sinc_neg]

theorem lowPassKernel2D_eq_sin_div {lam_m : ℝ} (hlam : lam_m ≠ 0) {p : Point2D}
    (hx : pointX p ≠ 0) (hy : pointY p ≠ 0) :
    lowPassKernel2D lam_m p =
      Real.sin (2 * Real.pi * lam_m * pointX p) * Real.sin (2 * Real.pi * lam_m * pointY p) /
        (Real.pi ^ 2 * pointX p * pointY p) := by
  have h2px : 2 * Real.pi * lam_m * pointX p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam) hx
  have h2py : 2 * Real.pi * lam_m * pointY p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam) hy
  rw [lowPassKernel2D_def, Real.sinc_of_ne_zero h2px, Real.sinc_of_ne_zero h2py]
  field_simp [hlam, Real.pi_ne_zero, hx, hy]

/-! ### Ideal 2D low-pass transfer function `lowPassTransfer2D` (Eq. (44)) and Fourier inversion -/

/-- Ideal 2D rectangular low-pass transfer function $L(\lambda_1, \lambda_2) =
\mathbf{1}_{\{\lvert \lambda_1 \rvert < \lambda_{\mathrm{m}},\,
\lvert \lambda_2 \rvert < \lambda_{\mathrm{m}}\}}$ (Eq. (44), `main.tex:936-941`). -/
noncomputable def lowPassTransfer2D (lam_m lam₁ lam₂ : ℝ) : ℝ :=
  if |lam₁| < lam_m ∧ |lam₂| < lam_m then 1 else 0

theorem lowPassTransfer2D_def (lam_m lam₁ lam₂ : ℝ) :
    lowPassTransfer2D lam_m lam₁ lam₂ =
      if |lam₁| < lam_m ∧ |lam₂| < lam_m then 1 else 0 := by
  unfold lowPassTransfer2D; rfl

@[simp]
theorem lowPassTransfer2D_of_lt {lam_m lam₁ lam₂ : ℝ} (h₁ : |lam₁| < lam_m)
    (h₂ : |lam₂| < lam_m) : lowPassTransfer2D lam_m lam₁ lam₂ = 1 := by
  rw [lowPassTransfer2D_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨h₁, h₂⟩)

@[simp]
theorem lowPassTransfer2D_of_gt {lam_m lam₁ lam₂ : ℝ} (h : lam_m < |lam₁| ∨ lam_m < |lam₂|) :
    lowPassTransfer2D lam_m lam₁ lam₂ = 0 := by
  rw [lowPassTransfer2D_def]
  exact ite_eq_right_iff.mpr fun ⟨h₁, h₂⟩ ↦ by rcases h with hgt | hgt <;> linarith

private theorem integral_indicator_Icc_mul_exp {σ : ℝ} (hσ : 0 ≤ σ) (u : ℝ) :
    (∫ ξ : ℝ, (Set.Icc (-σ) σ).indicator (fun _ ↦ (1 : ℂ)) ξ *
      Complex.exp ((↑(ξ * u) : ℂ) * Complex.I)) =
      ((2 * σ * Real.sinc (σ * u) : ℝ) : ℂ) := by
  have hinv := MeasureTheory.bochnerFourierInv_indicator_Icc hσ u
  rw [MeasureTheory.bochnerFourierInv_def, Module.finrank_self ℝ] at hinv
  have h_eq : (fun ξ : ℝ ↦ Complex.exp ((⟪ξ, u⟫_ℝ : ℂ) * Complex.I) •
      (Set.Icc (-σ) σ).indicator (fun _ ↦ (1 : ℂ)) ξ) =
      fun ξ : ℝ ↦ (Set.Icc (-σ) σ).indicator (fun _ ↦ (1 : ℂ)) ξ *
        Complex.exp ((↑(ξ * u) : ℂ) * Complex.I) := by
    ext ξ; simp [RCLike.inner_apply, mul_comm]
  rw [h_eq, Complex.real_smul] at hinv
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmul := congrArg (fun z : ℂ ↦ (((2 * Real.pi) ^ ((1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) * z) hinv
  have h1 : (((2 * Real.pi) ^ ((1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpi]
    norm_num
  have h2 : (2 * Real.pi) ^ ((1 : ℕ) / 2 : ℝ) * Real.sqrt (2 / Real.pi) = 2 := by
    rw [show ((1 : ℕ) / 2 : ℝ) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul hpi.le, show 2 * Real.pi * (2 / Real.pi) = 2 ^ 2 by
        field_simp [Real.pi_ne_zero],
      Real.sqrt_sq (by norm_num)]
  rw [← mul_assoc, h1, one_mul] at hmul
  rw [hmul, ← Complex.ofReal_mul]
  congr 1
  calc (2 * Real.pi) ^ ((1 : ℕ) / 2 : ℝ) * (Real.sqrt (2 / Real.pi) * σ * Real.sinc (σ * u))
      = ((2 * Real.pi) ^ ((1 : ℕ) / 2 : ℝ) * Real.sqrt (2 / Real.pi)) * σ * Real.sinc (σ * u) := by
          ring
    _ = 2 * σ * Real.sinc (σ * u) := by rw [h2]

private theorem integral_indicator_Ioo_fourier2D {lam_m : ℝ} (hlam : 0 ≤ lam_m) (x : ℝ) :
    (∫ ξ : ℝ, (Set.Ioo (-lam_m) lam_m).indicator (fun _ ↦ (1 : ℂ)) ξ *
      Complex.exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * Complex.I)) =
      ((2 * lam_m * Real.sinc (2 * Real.pi * lam_m * x) : ℝ) : ℂ) := by
  have hae : (fun ξ : ℝ ↦ (Set.Ioo (-lam_m) lam_m).indicator (fun _ ↦ (1 : ℂ)) ξ *
      Complex.exp ((↑(2 * Real.pi * (ξ * x)) : ℂ) * Complex.I)) =ᵐ[volume]
      fun ξ : ℝ ↦ (Set.Icc (-lam_m) lam_m).indicator (fun _ ↦ (1 : ℂ)) ξ *
        Complex.exp ((↑(ξ * (2 * Real.pi * x)) : ℂ) * Complex.I) := by
    filter_upwards [MeasureTheory.Ioo_ae_eq_Icc (a := -lam_m) (b := lam_m)] with ξ hξ
    have hind : (Set.Ioo (-lam_m) lam_m).indicator (fun _ ↦ (1 : ℂ)) ξ =
        (Set.Icc (-lam_m) lam_m).indicator (fun _ ↦ (1 : ℂ)) ξ := by
      simp only [Set.indicator_apply, hξ]
    rw [hind, show 2 * Real.pi * (ξ * x) = ξ * (2 * Real.pi * x) by ring]
  rw [integral_congr_ae hae, integral_indicator_Icc_mul_exp hlam (2 * Real.pi * x),
    show lam_m * (2 * Real.pi * x) = 2 * Real.pi * lam_m * x by ring]

/-- Two-dimensional Fourier inversion linking `lowPassTransfer2D` (Eq. (44)) and
`lowPassKernel2D` (Eq. (43)) for $\lambda_{\mathrm{m}} \ge 0$. -/
theorem integral_lowPassTransfer2D_mul_exp {lam_m : ℝ} (hlam : 0 ≤ lam_m) (p : Point2D) :
    (∫ ξ : Point2D, (lowPassTransfer2D lam_m (pointX ξ) (pointY ξ) : ℂ) *
      Complex.exp (↑(2 * Real.pi * (pointX ξ * pointX p + pointY ξ * pointY p)) * Complex.I)) =
      (lowPassKernel2D lam_m p : ℂ) := by
  rw [integral_point2D_eq_prod]
  let f₁ : ℝ → ℂ := fun ξ₁ ↦ (Set.Ioo (-lam_m) lam_m).indicator (fun _ ↦ (1 : ℂ)) ξ₁ *
    Complex.exp ((↑(2 * Real.pi * (ξ₁ * pointX p)) : ℂ) * Complex.I)
  let f₂ : ℝ → ℂ := fun ξ₂ ↦ (Set.Ioo (-lam_m) lam_m).indicator (fun _ ↦ (1 : ℂ)) ξ₂ *
    Complex.exp ((↑(2 * Real.pi * (ξ₂ * pointY p)) : ℂ) * Complex.I)
  have hfactor : (fun q : ℝ × ℝ ↦
      (lowPassTransfer2D lam_m (pointX (point2D q.1 q.2)) (pointY (point2D q.1 q.2)) : ℂ) *
        Complex.exp (↑(2 * Real.pi *
          (pointX (point2D q.1 q.2) * pointX p + pointY (point2D q.1 q.2) * pointY p)) *
          Complex.I)) =
      fun q : ℝ × ℝ ↦ f₁ q.1 * f₂ q.2 := by
    ext q
    rw [pointX_point2D, pointY_point2D]
    have hexp : Complex.exp (↑(2 * Real.pi * (q.1 * pointX p + q.2 * pointY p)) * Complex.I) =
        Complex.exp ((↑(2 * Real.pi * (q.1 * pointX p)) : ℂ) * Complex.I) *
          Complex.exp ((↑(2 * Real.pi * (q.2 * pointY p)) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have htr : (lowPassTransfer2D lam_m q.1 q.2 : ℂ) =
        (Set.Ioo (-lam_m) lam_m).indicator (fun _ ↦ (1 : ℂ)) q.1 *
          (Set.Ioo (-lam_m) lam_m).indicator (fun _ ↦ (1 : ℂ)) q.2 := by
      rw [lowPassTransfer2D_def]
      by_cases h1 : |q.1| < lam_m <;> by_cases h2 : |q.2| < lam_m
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨h1, h2⟩),
          Set.indicator_of_mem (abs_lt.mp h1), Set.indicator_of_mem (abs_lt.mp h2)]
        norm_num
      · have m2 : q.2 ∉ Set.Ioo (-lam_m) lam_m := fun m ↦ h2 (abs_lt.mpr m)
        rw [ite_eq_right_iff.mpr fun ⟨_, hh2⟩ ↦ False.elim (h2 hh2), Set.indicator_of_notMem m2]
        norm_num
      · have m1 : q.1 ∉ Set.Ioo (-lam_m) lam_m := fun m ↦ h1 (abs_lt.mpr m)
        rw [ite_eq_right_iff.mpr fun ⟨hh1, _⟩ ↦ False.elim (h1 hh1), Set.indicator_of_notMem m1]
        norm_num
      · have m1 : q.1 ∉ Set.Ioo (-lam_m) lam_m := fun m ↦ h1 (abs_lt.mpr m)
        rw [ite_eq_right_iff.mpr fun ⟨hh1, _⟩ ↦ False.elim (h1 hh1), Set.indicator_of_notMem m1]
        norm_num
    dsimp only [f₁, f₂]
    rw [htr, hexp]
    ring
  rw [hfactor, integral_prod_mul (L := ℂ) f₁ f₂,
    integral_indicator_Ioo_fourier2D hlam (pointX p),
    integral_indicator_Ioo_fourier2D hlam (pointY p),
    ← Complex.ofReal_mul, lowPassKernel2D_def]

/-! ### Square-integrability of `lowPassKernel2D` and 2D convolution -/

private theorem memLp_two_dilated_sinc {b : ℝ} (hb : b ≠ 0) :
    MemLp (fun t : ℝ ↦ Real.sinc (b * t)) 2 volume := by
  have hel : eLpNorm (fun t : ℝ ↦ Real.sinc (b * t)) 2 volume =
      ENNReal.ofReal (|b| ^ (-(1 : ℝ) / 2)) * eLpNorm Real.sinc 2 volume := by
    have h := MeasureTheory.eLpNorm_comp_smul_two (E := ℝ) (H := ℝ)
      Real.continuous_sinc.aestronglyMeasurable hb
    simpa [smul_eq_mul, Module.finrank_self ℝ] using h
  refine memLp_iff.mpr ?_
  rw [hel]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top MeasureTheory.memLp_two_sinc.eLpNorm_lt_top

/-- The 2D ideal low-pass sinc kernel `lowPassKernel2D lam_m` belongs to $L^2(\mathbb{R}^2)$. -/
theorem memLp_two_lowPassKernel2D (lam_m : ℝ) : MemLp (lowPassKernel2D lam_m) 2 volume := by
  by_cases hlam : lam_m = 0
  · subst hlam
    have hzero : lowPassKernel2D 0 = 0 := by
      ext p; simp [lowPassKernel2D_def]
    rw [hzero]
    exact MemLp.zero
  · have hb : 2 * Real.pi * lam_m ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam
    let g : ℝ → ℝ := fun t ↦ (2 * lam_m) * Real.sinc (2 * Real.pi * lam_m * t)
    have hg : MemLp g 2 volume := (memLp_two_dilated_sinc hb).const_mul (2 * lam_m)
    have hg_sq : Integrable (fun t : ℝ ↦ g t ^ 2) volume := by
      have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
      refine hi.congr (.of_forall fun t ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
    have hprod_sq : Integrable (fun q : ℝ × ℝ ↦ g q.1 ^ 2 * g q.2 ^ 2) (volume.prod volume) :=
      hg_sq.mul_prod hg_sq
    have hpt_sq : Integrable (fun p : Point2D ↦ ‖lowPassKernel2D lam_m p‖ ^ 2) volume := by
      have hcomp : Integrable (fun p : Point2D ↦ g (pointX p) ^ 2 * g (pointY p) ^ 2) volume := by
        rw [← Measure.volume_eq_prod] at hprod_sq
        exact (measurePreserving_point2DToProd.integrable_comp_emb
          point2DToProd.measurableEmbedding).mpr hprod_sq
      refine hcomp.congr (.of_forall fun p ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs, lowPassKernel2D_def]
      dsimp only [g]
      ring
    exact (memLp_two_iff_integrable_sq_norm
      (continuous_lowPassKernel2D lam_m).aestronglyMeasurable).mpr hpt_sq

/-- Canonical 2D ideal low-pass convolution operator $f \mapsto l * f$ on `Point2D → ℝ`
(`main.tex:946-954`). -/
noncomputable def lowPassConv2D (lam_m : ℝ) (f : Point2D → ℝ) : Point2D → ℝ :=
  MeasureTheory.convolution (lowPassKernel2D lam_m) f (ContinuousLinearMap.mul ℝ ℝ) volume

theorem lowPassConv2D_def (lam_m : ℝ) (f : Point2D → ℝ) :
    lowPassConv2D lam_m f =
      MeasureTheory.convolution (lowPassKernel2D lam_m) f (ContinuousLinearMap.mul ℝ ℝ) volume := by
  unfold lowPassConv2D; rfl

theorem lowPassConv2D_eq_integral (lam_m : ℝ) (f : Point2D → ℝ) (p : Point2D) :
    lowPassConv2D lam_m f p = ∫ q : Point2D, lowPassKernel2D lam_m (p - q) * f q := by
  rw [lowPassConv2D_def, MeasureTheory.convolution_mul_swap]

theorem convolutionExists_lowPassKernel2D_of_memLp_two (lam_m : ℝ) {f : Point2D → ℝ}
    (hf : MemLp f 2 volume) :
    MeasureTheory.ConvolutionExists (lowPassKernel2D lam_m) f
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
  MeasureTheory.ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℝ ℝ)
    (memLp_two_lowPassKernel2D lam_m) hf

theorem lowPassConv2D_add (lam_m : ℝ) {f g : Point2D → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    lowPassConv2D lam_m (f + g) = lowPassConv2D lam_m f + lowPassConv2D lam_m g := by
  rw [lowPassConv2D_def, lowPassConv2D_def, lowPassConv2D_def]
  exact (convolutionExists_lowPassKernel2D_of_memLp_two lam_m hf).distrib_add
    (convolutionExists_lowPassKernel2D_of_memLp_two lam_m hg)

theorem lowPassConv2D_smul (lam_m c : ℝ) (f : Point2D → ℝ) :
    lowPassConv2D lam_m (c • f) = c • lowPassConv2D lam_m f := by
  rw [lowPassConv2D_def, lowPassConv2D_def]
  exact MeasureTheory.convolution_smul

theorem lowPassConv2D_sub (lam_m : ℝ) {f g : Point2D → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    lowPassConv2D lam_m (f - g) = lowPassConv2D lam_m f - lowPassConv2D lam_m g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g,
    lowPassConv2D_add lam_m hf (hg.const_smul (-1)), lowPassConv2D_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-! ### Reproducing-kernel and bandlimited fixed-point properties via Plancherel -/

private def freqBox (lam_m : ℝ) : Set Point2D :=
  {η : Point2D | |pointX η| ≤ 2 * Real.pi * lam_m ∧ |pointY η| ≤ 2 * Real.pi * lam_m}

private theorem mem_freqBox_iff (lam_m : ℝ) (η : Point2D) :
    η ∈ freqBox lam_m ↔ |pointX η| ≤ 2 * Real.pi * lam_m ∧ |pointY η| ≤ 2 * Real.pi * lam_m :=
  Iff.rfl

private theorem freqBox_eq_preimage (lam_m : ℝ) :
    freqBox lam_m = point2DToProd ⁻¹'
      (Set.Icc (-(2 * Real.pi * lam_m)) (2 * Real.pi * lam_m) ×ˢ
        Set.Icc (-(2 * Real.pi * lam_m)) (2 * Real.pi * lam_m)) := by
  ext η
  simp only [mem_freqBox_iff, Set.mem_preimage, Set.mem_prod, point2DToProd_apply, abs_le,
    Set.mem_Icc]

private theorem measurableSet_freqBox (lam_m : ℝ) : MeasurableSet (freqBox lam_m) := by
  rw [freqBox_eq_preimage]
  exact (measurableSet_Icc.prod measurableSet_Icc).preimage point2DToProd.measurable

private theorem volume_freqBox_lt_top (lam_m : ℝ) : volume (freqBox lam_m) < ⊤ := by
  rw [freqBox_eq_preimage, measurePreserving_point2DToProd.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod]
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

private noncomputable def spectralLowPassKernel (lam_m : ℝ) (p η : Point2D) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℂ) * (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η *
    Complex.exp ((↑(-⟪η, p⟫_ℝ) : ℂ) * Complex.I)

private theorem integrable_spectralLowPassKernel (lam_m : ℝ) (p : Point2D) :
    Integrable (spectralLowPassKernel lam_m p) volume := by
  have hdom : Integrable
      ((freqBox lam_m).indicator (fun _ ↦ (2 * Real.pi)⁻¹)) volume :=
    (integrableOn_const (volume_freqBox_lt_top lam_m).ne).integrable_indicator
      (measurableSet_freqBox lam_m)
  have hexp : Continuous fun η : Point2D ↦ Complex.exp ((↑(-⟪η, p⟫_ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have hasm : AEStronglyMeasurable (spectralLowPassKernel lam_m p) volume :=
    (((aestronglyMeasurable_const.indicator (measurableSet_freqBox lam_m)).const_mul
      ((2 * Real.pi)⁻¹ : ℂ)).mul hexp.aestronglyMeasurable)
  refine hdom.mono' hasm (.of_forall fun η ↦ ?_)
  dsimp only [spectralLowPassKernel]
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hη : η ∈ freqBox lam_m
  · simp [hη]
  · simp [hη]

private theorem memLp_two_spectralLowPassKernel (lam_m : ℝ) (p : Point2D) :
    MemLp (spectralLowPassKernel lam_m p) 2 volume := by
  have hint := integrable_spectralLowPassKernel lam_m p
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  have hdom : Integrable
      ((freqBox lam_m).indicator (fun _ ↦ ((2 * Real.pi)⁻¹ : ℝ) ^ 2)) volume :=
    (integrableOn_const (volume_freqBox_lt_top lam_m).ne).integrable_indicator
      (measurableSet_freqBox lam_m)
  refine hdom.mono' (hint.aestronglyMeasurable.norm.pow 2) (.of_forall fun η ↦ ?_)
  dsimp only [spectralLowPassKernel]
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one]
  by_cases hη : η ∈ freqBox lam_m
  · simp [hη]
  · simp [hη]

private theorem bochnerFourierInv_spectralLowPassKernel {lam_m : ℝ} (hlam : 0 ≤ lam_m)
    (p q : Point2D) :
    MeasureTheory.bochnerFourierInv (spectralLowPassKernel lam_m p) q =
      (lowPassKernel2D lam_m (p - q) : ℂ) := by
  rw [MeasureTheory.bochnerFourierInv_def]
  have hfin : Module.finrank ℝ Point2D = 2 := finrank_euclideanSpace_fin
  rw [hfin]
  have hpref : (((2 * Real.pi) ^ (-(2 : ℕ) / 2 : ℝ) : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) := by
    rw [show (-(2 : ℕ) / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, Complex.ofReal_inv]
    push_cast; rfl
  have hint_eq : (fun η : Point2D ↦ Complex.exp ((⟪η, q⟫_ℝ : ℂ) * Complex.I) •
      spectralLowPassKernel lam_m p η) =
      fun η : Point2D ↦ ((2 * Real.pi)⁻¹ : ℂ) *
        ((freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η *
          Complex.exp ((↑(⟪η, q - p⟫_ℝ) : ℂ) * Complex.I)) := by
    ext η
    dsimp only [spectralLowPassKernel]
    rw [smul_eq_mul, inner_sub_right]
    have hexp : Complex.exp ((⟪η, q⟫_ℝ : ℂ) * Complex.I) *
        Complex.exp ((↑(-⟪η, p⟫_ℝ) : ℂ) * Complex.I) =
        Complex.exp ((↑(⟪η, q⟫_ℝ - ⟪η, p⟫_ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp ((⟪η, q⟫_ℝ : ℂ) * Complex.I) *
          (((2 * Real.pi)⁻¹ : ℂ) * (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η *
            Complex.exp ((↑(-⟪η, p⟫_ℝ) : ℂ) * Complex.I))
        = ((2 * Real.pi)⁻¹ : ℂ) * ((freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η *
            (Complex.exp ((⟪η, q⟫_ℝ : ℂ) * Complex.I) *
              Complex.exp ((↑(-⟪η, p⟫_ℝ) : ℂ) * Complex.I))) := by ring
      _ = ((2 * Real.pi)⁻¹ : ℂ) * ((freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η *
            Complex.exp ((↑(⟪η, q⟫_ℝ - ⟪η, p⟫_ℝ) : ℂ) * Complex.I)) := by rw [hexp]
  rw [Complex.real_smul, hpref, hint_eq, integral_const_mul, integral_point2D_eq_prod]
  let σ : ℝ := 2 * Real.pi * lam_m
  have hσ : 0 ≤ σ := by positivity
  let g₁ : ℝ → ℂ := fun η₁ ↦ (Set.Icc (-σ) σ).indicator (fun _ ↦ (1 : ℂ)) η₁ *
    Complex.exp ((↑(η₁ * pointX (q - p)) : ℂ) * Complex.I)
  let g₂ : ℝ → ℂ := fun η₂ ↦ (Set.Icc (-σ) σ).indicator (fun _ ↦ (1 : ℂ)) η₂ *
    Complex.exp ((↑(η₂ * pointY (q - p)) : ℂ) * Complex.I)
  have hprod : (fun z : ℝ × ℝ ↦
      (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) (point2D z.1 z.2) *
        Complex.exp ((↑(⟪point2D z.1 z.2, q - p⟫_ℝ) : ℂ) * Complex.I)) =
      fun z : ℝ × ℝ ↦ g₁ z.1 * g₂ z.2 := by
    ext z
    rw [inner_point2D, pointX_point2D, pointY_point2D]
    have hexp : Complex.exp ((↑(z.1 * pointX (q - p) + z.2 * pointY (q - p)) : ℂ) *
        Complex.I) =
        Complex.exp ((↑(z.1 * pointX (q - p)) : ℂ) * Complex.I) *
          Complex.exp ((↑(z.2 * pointY (q - p)) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hind : (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) (point2D z.1 z.2) =
        (Set.Icc (-σ) σ).indicator (fun _ ↦ (1 : ℂ)) z.1 *
          (Set.Icc (-σ) σ).indicator (fun _ ↦ (1 : ℂ)) z.2 := by
      by_cases h1 : |z.1| ≤ σ <;> by_cases h2 : |z.2| ≤ σ
      · have m : point2D z.1 z.2 ∈ freqBox lam_m := by
          simp [mem_freqBox_iff, h1, h2, σ]
        rw [Set.indicator_of_mem m, Set.indicator_of_mem (abs_le.mp h1),
          Set.indicator_of_mem (abs_le.mp h2), mul_one]
      · have nm : point2D z.1 z.2 ∉ freqBox lam_m := by
          simp [mem_freqBox_iff, h2, σ]
        have nm2 : z.2 ∉ Set.Icc (-σ) σ := fun hm ↦ h2 (abs_le.mpr hm)
        rw [Set.indicator_of_notMem nm, Set.indicator_of_notMem nm2, mul_zero]
      · have nm : point2D z.1 z.2 ∉ freqBox lam_m := by
          simp [mem_freqBox_iff, h1, σ]
        have nm1 : z.1 ∉ Set.Icc (-σ) σ := fun hm ↦ h1 (abs_le.mpr hm)
        rw [Set.indicator_of_notMem nm, Set.indicator_of_notMem nm1, zero_mul]
      · have nm : point2D z.1 z.2 ∉ freqBox lam_m := by
          simp [mem_freqBox_iff, h1, σ]
        have nm1 : z.1 ∉ Set.Icc (-σ) σ := fun hm ↦ h1 (abs_le.mpr hm)
        rw [Set.indicator_of_notMem nm, Set.indicator_of_notMem nm1, zero_mul]
    dsimp only [g₁, g₂]
    rw [hind, hexp]
    ring
  rw [hprod, integral_prod_mul (L := ℂ) g₁ g₂,
    integral_indicator_Icc_mul_exp hσ (pointX (q - p)),
    integral_indicator_Icc_mul_exp hσ (pointY (q - p))]
  have hneg : lowPassKernel2D lam_m (q - p) = lowPassKernel2D lam_m (p - q) := by
    rw [← lowPassKernel2D_neg lam_m (p - q), neg_sub]
  rw [← hneg, lowPassKernel2D_def]
  push_cast
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  dsimp only [σ]
  push_cast
  field_simp [hpi]

private theorem lowPassConv2D_eq_bochnerFourierInv_freqBox {lam_m : ℝ} (hlam : 0 ≤ lam_m)
    {f : Point2D → ℝ} (hf₂ : MemLp f 2 volume) (p : Point2D) :
    let fℂ : Point2D → ℂ := fun q ↦ (f q : ℂ)
    let hfℂ₂ : MemLp fℂ 2 volume := Complex.ofRealCLM.comp_memLp' hf₂
    let fHat : Point2D → ℂ :=
      (Lp.bochnerPlancherelEquiv Point2D ℂ (hfℂ₂.toLp fℂ) : Point2D → ℂ)
    (lowPassConv2D lam_m f p : ℂ) =
      MeasureTheory.bochnerFourierInv
        (fun η : Point2D ↦ (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η * fHat η) p := by
  intro fℂ hfℂ₂ fHat
  have hψ_int := integrable_spectralLowPassKernel lam_m p
  have hψ₂ := memLp_two_spectralLowPassKernel lam_m p
  let ψHatLp : Lp ℂ 2 volume := hψ₂.toLp (spectralLowPassKernel lam_m p)
  let gLp : Lp ℂ 2 volume := (Lp.bochnerPlancherelEquiv Point2D ℂ).symm ψHatLp
  let fLp : Lp ℂ 2 volume := hfℂ₂.toLp fℂ
  have hparseval :
      ⟪Lp.bochnerPlancherelEquiv Point2D ℂ gLp, Lp.bochnerPlancherelEquiv Point2D ℂ fLp⟫_ℂ =
        ⟪gLp, fLp⟫_ℂ :=
    Lp.inner_bochnerPlancherelEquiv gLp fLp
  have hg_ae : (gLp : Point2D → ℂ) =ᵐ[volume] fun q ↦ (lowPassKernel2D lam_m (p - q) : ℂ) := by
    filter_upwards [hψ_int.coeFn_bochnerPlancherelEquiv_symm_toLp hψ₂] with q hq
    exact hq.trans (bochnerFourierInv_spectralLowPassKernel hlam p q)
  have hR : ⟪gLp, fLp⟫_ℂ = (lowPassConv2D lam_m f p : ℂ) := by
    rw [L2.inner_def]
    have hae : (fun q : Point2D ↦ ⟪gLp q, fLp q⟫_ℂ) =ᵐ[volume]
        fun q : Point2D ↦ ((lowPassKernel2D lam_m (p - q) * f q : ℝ) : ℂ) := by
      filter_upwards [hg_ae, hfℂ₂.coeFn_toLp] with q hq1 hq2
      dsimp only [fLp]
      rw [RCLike.inner_apply, hq1, hq2]
      dsimp only [fℂ]
      push_cast
      simp [mul_comm]
    have hint_conv : Integrable (fun q : Point2D ↦ lowPassKernel2D lam_m (p - q) * f q) volume :=
      (convolutionExists_lowPassKernel2D_of_memLp_two lam_m hf₂ p).integrable_swap
    rw [integral_congr_ae hae, lowPassConv2D_eq_integral]
    exact Complex.ofRealCLM.integral_comp_comm hint_conv
  have hψ_ae : (Lp.bochnerPlancherelEquiv Point2D ℂ gLp : Point2D → ℂ) =ᵐ[volume]
      spectralLowPassKernel lam_m p := by
    have happ : Lp.bochnerPlancherelEquiv Point2D ℂ gLp = ψHatLp :=
      (Lp.bochnerPlancherelEquiv Point2D ℂ).apply_symm_apply ψHatLp
    rw [happ]
    exact hψ₂.coeFn_toLp
  have hL : ⟪Lp.bochnerPlancherelEquiv Point2D ℂ gLp, Lp.bochnerPlancherelEquiv Point2D ℂ fLp⟫_ℂ =
      MeasureTheory.bochnerFourierInv
        (fun η : Point2D ↦ (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η * fHat η) p := by
    rw [L2.inner_def, MeasureTheory.bochnerFourierInv_def]
    have hfin : Module.finrank ℝ Point2D = 2 := finrank_euclideanSpace_fin
    rw [hfin]
    have hpref : (((2 * Real.pi) ^ (-(2 : ℕ) / 2 : ℝ) : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) := by
      rw [show (-(2 : ℕ) / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, Complex.ofReal_inv]
      push_cast; rfl
    rw [Complex.real_smul, hpref, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hψ_ae] with η hη
    dsimp only [fHat, fLp]
    rw [RCLike.inner_apply, hη]
    dsimp only [spectralLowPassKernel]
    rw [map_mul, map_mul, ← Complex.exp_conj]
    have hconj_pi : (starRingEnd ℂ) ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ := by
      simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
    have hconj_exp : (starRingEnd ℂ) ((↑(-⟪η, p⟫_ℝ) : ℂ) * Complex.I) =
        (⟪η, p⟫_ℝ : ℂ) * Complex.I := by
      simp
    have hconj_ind : (starRingEnd ℂ) ((freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η) =
        (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η := by
      by_cases hm : η ∈ freqBox lam_m <;> simp [hm]
    rw [hconj_pi, hconj_exp, hconj_ind, smul_eq_mul]
    ring
  rw [← hR, ← hL, hparseval]

private theorem integrable_freqBox_mul_lp {lam_m : ℝ} (fHat : Lp (α := Point2D) ℂ 2 volume) :
    Integrable (fun η : Point2D ↦ (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η * fHat η)
      volume := by
  have hs_fin : Fact (volume (freqBox lam_m) < ⊤) := ⟨volume_freqBox_lt_top lam_m⟩
  have hintOn : IntegrableOn (fHat : Point2D → ℂ) (freqBox lam_m) volume :=
    ((Lp.memLp fHat).restrict (freqBox lam_m)).integrable one_le_two
  refine (hintOn.integrable_indicator (measurableSet_freqBox lam_m)).congr (.of_forall fun η ↦ ?_)
  by_cases hm : η ∈ freqBox lam_m <;> simp [hm]

/-- Reproducing-kernel fixed-point theorem in terms of the $L^2$ Plancherel transform:
if $f : \mathrm{Point2D} \to \mathbb{R}$ is continuous, belongs to $L^2(\mathbb{R}^2)$, and its
2D Bochner–Plancherel transform vanishes a.e. outside $[-2\pi \lambda_{\mathrm{m}},
2\pi \lambda_{\mathrm{m}}]^2$, then `lowPassConv2D lam_m f = f`. -/
theorem lowPassConv2D_eq_self_of_plancherel {lam_m : ℝ} (hlam : 0 ≤ lam_m)
    {f : Point2D → ℝ} (hf_cont : Continuous f) (hf₂ : MemLp f 2 volume)
    (hsupp : ∀ᵐ η ∂volume, 2 * Real.pi * lam_m < |pointX η| ∨ 2 * Real.pi * lam_m < |pointY η| →
      (Lp.bochnerPlancherelEquiv Point2D ℂ
        ((Complex.ofRealCLM.comp_memLp' hf₂).toLp (fun q ↦ (f q : ℂ))) : Point2D → ℂ) η = 0) :
    lowPassConv2D lam_m f = f := by
  let fℂ : Point2D → ℂ := fun q ↦ (f q : ℂ)
  let hfℂ₂ : MemLp fℂ 2 volume := Complex.ofRealCLM.comp_memLp' hf₂
  let fHatLp : Lp ℂ 2 volume := Lp.bochnerPlancherelEquiv Point2D ℂ (hfℂ₂.toLp fℂ)
  have hae_box :
      (fun η : Point2D ↦ (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η * fHatLp η) =ᵐ[volume]
        (fHatLp : Point2D → ℂ) := by
    filter_upwards [hsupp] with η hη
    by_cases hm : η ∈ freqBox lam_m
    · rw [Set.indicator_of_mem hm, one_mul]
    · rw [mem_freqBox_iff, not_and_or, not_le, not_le] at hm
      rw [Set.indicator_of_notMem (by
        rw [mem_freqBox_iff, not_and_or, not_le, not_le]; exact hm), zero_mul, (hη hm).symm]
  have hfHat_int : Integrable (fHatLp : Point2D → ℂ) volume :=
    (integrable_freqBox_mul_lp fHatLp).congr hae_box
  have hinv_cont : Continuous (MeasureTheory.bochnerFourierInv (fHatLp : Point2D → ℂ)) := by
    rw [funext (MeasureTheory.bochnerFourierInv_eq_smul_fourierInv (fHatLp : Point2D → ℂ))]
    exact (hfHat_int.continuous_fourierInv.comp (continuous_const_smul _)).const_smul _
  have hinv_ae : MeasureTheory.bochnerFourierInv (fHatLp : Point2D → ℂ) =ᵐ[volume] fℂ := by
    have hsymm := hfHat_int.coeFn_bochnerPlancherelEquiv_symm_toLp (Lp.memLp fHatLp)
    rw [Lp.toLp_coeFn fHatLp (Lp.memLp fHatLp)] at hsymm
    have happ : (Lp.bochnerPlancherelEquiv Point2D ℂ).symm fHatLp = hfℂ₂.toLp fℂ :=
      (Lp.bochnerPlancherelEquiv Point2D ℂ).symm_apply_apply _
    rw [happ] at hsymm
    exact hsymm.symm.trans hfℂ₂.coeFn_toLp
  have hconv_ae : (fun p : Point2D ↦ (lowPassConv2D lam_m f p : ℂ)) =ᵐ[volume] fℂ := by
    filter_upwards [hinv_ae] with p hp
    rw [lowPassConv2D_eq_bochnerFourierInv_freqBox hlam hf₂ p]
    have hinv_eq : MeasureTheory.bochnerFourierInv
        (fun η : Point2D ↦ (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η * fHatLp η) p =
        MeasureTheory.bochnerFourierInv (fHatLp : Point2D → ℂ) p := by
      simp only [MeasureTheory.bochnerFourierInv_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hae_box] with η hη
      rw [hη]
    exact hinv_eq.trans hp
  have hconv_cont : Continuous (fun p : Point2D ↦ (lowPassConv2D lam_m f p : ℂ)) := by
    have h_eq : (fun p : Point2D ↦ (lowPassConv2D lam_m f p : ℂ)) =
        MeasureTheory.bochnerFourierInv
          (fun η : Point2D ↦ (freqBox lam_m).indicator (fun _ ↦ (1 : ℂ)) η * fHatLp η) :=
      funext fun p ↦ lowPassConv2D_eq_bochnerFourierInv_freqBox hlam hf₂ p
    rw [h_eq, funext (MeasureTheory.bochnerFourierInv_eq_smul_fourierInv _)]
    exact ((integrable_freqBox_mul_lp fHatLp).continuous_fourierInv.comp
      (continuous_const_smul _)).const_smul _
  have hℂ_eq : (fun p : Point2D ↦ (lowPassConv2D lam_m f p : ℂ)) = fℂ :=
    (hconv_cont.ae_eq_iff_eq volume (Complex.continuous_ofReal.comp hf_cont)).mp hconv_ae
  ext p
  exact Complex.ofReal_injective (congrFun hℂ_eq p)

/-- Reproducing-kernel fixed-point theorem for $f \in C(\mathbb{R}^2) \cap L^1(\mathbb{R}^2)
\cap L^2(\mathbb{R}^2)$ whose 2D `bochnerFourier` transform vanishes a.e. outside
$[-2\pi \lambda_{\mathrm{m}}, 2\pi \lambda_{\mathrm{m}}]^2$. -/
theorem lowPassConv2D_eq_self_of_bochnerFourier {lam_m : ℝ} (hlam : 0 ≤ lam_m)
    {f : Point2D → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf₂ : MemLp f 2 volume)
    (hsupp : ∀ᵐ η ∂volume, 2 * Real.pi * lam_m < |pointX η| ∨ 2 * Real.pi * lam_m < |pointY η| →
      MeasureTheory.bochnerFourier (fun q : Point2D ↦ (f q : ℂ)) η = 0) :
    lowPassConv2D lam_m f = f := by
  have hfℂ_int : Integrable (fun q : Point2D ↦ (f q : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hf_int
  have hfℂ₂ : MemLp (fun q : Point2D ↦ (f q : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hf₂
  have hcoe := hfℂ_int.coeFn_bochnerPlancherelEquiv_toLp hfℂ₂
  refine lowPassConv2D_eq_self_of_plancherel hlam hf_cont hf₂ ?_
  filter_upwards [hsupp, hcoe] with η hη1 hη2 hgt
  exact hη2.trans (hη1 hgt)

/-- Reproducing-kernel fixed-point theorem for continuous real `(2 * π * lam_m)`-bandlimited
functions (`MeasureTheory.IsRealBandLimited (2 * Real.pi * lam_m) f`). -/
theorem lowPassConv2D_eq_self_of_isRealBandLimited {lam_m : ℝ} (hlam : 0 ≤ lam_m)
    {f : Point2D → ℝ} (hf_cont : Continuous f)
    (hf_bl : MeasureTheory.IsRealBandLimited (2 * Real.pi * lam_m) f) :
    lowPassConv2D lam_m f = f := by
  have hf₂ : MemLp f 2 volume := hf_bl.memLp_two
  have hlp := hf_bl.toIsBandLimited.lp_isBandLimited
  rw [MeasureTheory.Lp.isBandLimited_iff] at hlp
  refine lowPassConv2D_eq_self_of_plancherel hlam hf_cont hf₂ ?_
  filter_upwards [hlp] with η hη hgt
  have hnorm_lt : 2 * Real.pi * lam_m < ‖η‖ := by
    have hsq : ‖η‖ ^ 2 = pointX η ^ 2 + pointY η ^ 2 := norm_sq_eq_pointX_sq_add_pointY_sq η
    have hx_le : |pointX η| ≤ ‖η‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg η), hsq]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (pointY η)])
    have hy_le : |pointY η| ≤ ‖η‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg η), hsq]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (pointX η)])
    rcases hgt with hlt | hlt <;> linarith
  have hto_eq : (Complex.ofRealCLM.comp_memLp' hf₂).toLp (fun q ↦ (f q : ℂ)) =
      hf_bl.toIsBandLimited.memLp_two.toLp (fun q ↦ (f q : ℂ)) :=
    Lp.ext ((Complex.ofRealCLM.comp_memLp' hf₂).coeFn_toLp.trans
      hf_bl.toIsBandLimited.memLp_two.coeFn_toLp.symm)
  rw [hto_eq]
  exact hη hnorm_lt

/-- The 2D ideal low-pass sinc kernel `lowPassKernel2D lam_m` is a reproducing kernel / fixed
point of `lowPassConv2D lam_m` for $\lambda_{\mathrm{m}} \ge 0$. -/
theorem lowPassConv2D_lowPassKernel2D {lam_m : ℝ} (hlam : 0 ≤ lam_m) :
    lowPassConv2D lam_m (lowPassKernel2D lam_m) = lowPassKernel2D lam_m := by
  have hk₂ := memLp_two_lowPassKernel2D lam_m
  have hψ_int := integrable_spectralLowPassKernel lam_m 0
  have hψ₂ := memLp_two_spectralLowPassKernel lam_m 0
  let ψHatLp : Lp ℂ 2 volume := hψ₂.toLp (spectralLowPassKernel lam_m 0)
  let gLp : Lp ℂ 2 volume := (Lp.bochnerPlancherelEquiv Point2D ℂ).symm ψHatLp
  let kℂLp : Lp ℂ 2 volume :=
    (Complex.ofRealCLM.comp_memLp' hk₂).toLp (fun q ↦ (lowPassKernel2D lam_m q : ℂ))
  have hk_coe : (kℂLp : Point2D → ℂ) =ᵐ[volume] fun q ↦ (lowPassKernel2D lam_m q : ℂ) :=
    (Complex.ofRealCLM.comp_memLp' hk₂).coeFn_toLp
  have hg_eq : gLp = kℂLp := by
    apply Lp.ext
    filter_upwards [hψ_int.coeFn_bochnerPlancherelEquiv_symm_toLp hψ₂, hk_coe] with q hq1 hq2
    rw [hq1, bochnerFourierInv_spectralLowPassKernel hlam 0 q, zero_sub, lowPassKernel2D_neg,
      ← hq2]
  have hspec_ae : (Lp.bochnerPlancherelEquiv Point2D ℂ kℂLp : Point2D → ℂ) =ᵐ[volume]
      spectralLowPassKernel lam_m 0 := by
    rw [← hg_eq, (Lp.bochnerPlancherelEquiv Point2D ℂ).apply_symm_apply ψHatLp]
    exact hψ₂.coeFn_toLp
  refine lowPassConv2D_eq_self_of_plancherel hlam (continuous_lowPassKernel2D lam_m) hk₂ ?_
  filter_upwards [hspec_ae] with η hη hgt
  rw [hη]
  dsimp only [spectralLowPassKernel]
  have nm : η ∉ freqBox lam_m := by
    rw [mem_freqBox_iff, not_and_or, not_le, not_le]
    exact hgt
  rw [Set.indicator_of_notMem nm, mul_zero, zero_mul]

/-! ### Discrete sampling convolution and Marvasti iterative reconstruction (Eqs. (45)–(48)) -/

/-- Discrete sampling convolution $l(x, y) * \sum_{i=1}^N g(x_i, y_i) \delta(x - x_i, y - y_i) =
\sum_{i=1}^N g(x_i, y_i) l(x - x_i, y - y_i)$ (Eqs. (45)–(46), `main.tex:946-954`). -/
noncomputable def discreteSampleConv (lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    (g : Point2D → ℝ) (p : Point2D) : ℝ :=
  ∑ i : Fin N, g (x i) * lowPassKernel2D lam_m (p - x i)

theorem discreteSampleConv_def (lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    (g : Point2D → ℝ) (p : Point2D) :
    discreteSampleConv lam_m x g p =
      ∑ i : Fin N, g (x i) * lowPassKernel2D lam_m (p - x i) := by
  unfold discreteSampleConv; rfl

theorem discreteSampleConv_eq_sum_lowPassKernel2D (lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    {g : Point2D → ℝ} (hg : ∀ i : Fin N, g (x i) = 1) (p : Point2D) :
    discreteSampleConv lam_m x g p = ∑ i : Fin N, lowPassKernel2D lam_m (p - x i) := by
  rw [discreteSampleConv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hg i, one_mul]

theorem discreteSampleConv_add (lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    (f g : Point2D → ℝ) (p : Point2D) :
    discreteSampleConv lam_m x (f + g) p =
      discreteSampleConv lam_m x f p + discreteSampleConv lam_m x g p := by
  simp only [discreteSampleConv_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem discreteSampleConv_smul (lam_m c : ℝ) {N : ℕ} (x : Fin N → Point2D)
    (g : Point2D → ℝ) (p : Point2D) :
    discreteSampleConv lam_m x (c • g) p = c * discreteSampleConv lam_m x g p := by
  simp only [discreteSampleConv_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem discreteSampleConv_sub (lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    (f g : Point2D → ℝ) (p : Point2D) :
    discreteSampleConv lam_m x (f - g) p =
      discreteSampleConv lam_m x f p - discreteSampleConv lam_m x g p := by
  simp only [discreteSampleConv_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem integral_finset_sum_dirac {N : ℕ} (x : Fin N → Point2D)
    (s : Finset (Fin N)) (φ : Point2D → ℝ) :
    Integrable φ (∑ i ∈ s, Measure.dirac (x i)) ∧
      (∫ q : Point2D, φ q ∂(∑ i ∈ s, Measure.dirac (x i))) = ∑ i ∈ s, φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_int : Integrable φ (Measure.dirac (x a)) := integrable_dirac eNorm_lt_top
    refine ⟨ha_int.add_measure ih.1, ?_⟩
    rw [integral_add_measure ha_int ih.1, integral_dirac, ih.2]

/-- Distributional interpretation of `discreteSampleConv` as integration against the sum of
Dirac point masses $\sum_{i=1}^N \delta_{\mathbf{x}_i}$ (Eqs. (42) and (46)). -/
theorem discreteSampleConv_eq_integral_dirac (lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    (g : Point2D → ℝ) (p : Point2D) :
    discreteSampleConv lam_m x g p =
      ∫ q : Point2D, lowPassKernel2D lam_m (p - q) * g q ∂(∑ i : Fin N, Measure.dirac (x i)) := by
  rw [(integral_finset_sum_dirac x Finset.univ (fun q ↦ lowPassKernel2D lam_m (p - q) * g q)).2,
    discreteSampleConv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Single iteration step of Marvasti's non-uniform sampling reconstruction algorithm
(Eq. (45), `main.tex:945-948`):
$M^{(k+1)} = \alpha (l * M_d) + l * M^{(k)} - \alpha (l * M^{(k)}_d)$. -/
noncomputable def marvastiIterationStep (α lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    (M_target M_k : Point2D → ℝ) (p : Point2D) : ℝ :=
  α * discreteSampleConv lam_m x M_target p + lowPassConv2D lam_m M_k p -
    α * discreteSampleConv lam_m x M_k p

theorem marvastiIterationStep_def (α lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    (M_target M_k : Point2D → ℝ) (p : Point2D) :
    marvastiIterationStep α lam_m x M_target M_k p =
      α * discreteSampleConv lam_m x M_target p + lowPassConv2D lam_m M_k p -
        α * discreteSampleConv lam_m x M_k p := by
  unfold marvastiIterationStep; rfl

/-- Any bandlimited fixed point `lowPassConv2D lam_m M = M` is a fixed point of
`marvastiIterationStep α lam_m x M`. -/
theorem marvastiIterationStep_fixedPoint (α lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    {M : Point2D → ℝ} (hM : lowPassConv2D lam_m M = M) :
    marvastiIterationStep α lam_m x M M = M := by
  ext p
  rw [marvastiIterationStep_def, hM]
  ring

/-- Linearized Marvasti error operator $h \mapsto l * h - \alpha (l * h_d)$. -/
noncomputable def marvastiErrorOp (α lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    (h : Point2D → ℝ) (p : Point2D) : ℝ :=
  lowPassConv2D lam_m h p - α * discreteSampleConv lam_m x h p

theorem marvastiErrorOp_def (α lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    (h : Point2D → ℝ) (p : Point2D) :
    marvastiErrorOp α lam_m x h p =
      lowPassConv2D lam_m h p - α * discreteSampleConv lam_m x h p := by
  unfold marvastiErrorOp; rfl

theorem marvastiIterationStep_sub_eq (α lam_m : ℝ) {N : ℕ} (x : Fin N → Point2D)
    {M g : Point2D → ℝ} (hfix : lowPassConv2D lam_m M = M)
    (hM₂ : MemLp M 2 volume) (hg₂ : MemLp g 2 volume) :
    marvastiIterationStep α lam_m x M g - M = marvastiErrorOp α lam_m x (g - M) := by
  ext p
  simp only [Pi.sub_apply, marvastiIterationStep_def, marvastiErrorOp_def,
    lowPassConv2D_sub lam_m hg₂ hM₂, discreteSampleConv_sub]
  rw [hfix]
  ring

/-- Counterexample showing that non-strict monotonicity of successive differences
$\lvert M^{(k+1)}(p) - M^{(k)}(p) \rvert \le \lvert M^{(k)}(p) - M^{(k-1)}(p) \rvert$
(Eq. (47), `main.tex:956-959`) does not by itself guarantee convergence to $M$: when the
sampling point $(1, 0)$ lies on the zero locus of the nonzero bandlimited target
$M = \mathrm{lowPassKernel2D}\;(1/2)$, the zero sequence $M^{(k)} \equiv 0$ is an exact
trajectory of `marvastiIterationStep` with non-increasing differences yet fails to converge to
$M(0, 0) = 1$. -/
theorem marvasti_nonstrict_difference_counterexample :
    let α : ℝ := 1 / 2
    let lam_m : ℝ := 1 / 2
    let x : Fin 1 → Point2D := ![point2D 1 0]
    let M : Point2D → ℝ := lowPassKernel2D lam_m
    let MSeq : ℕ → Point2D → ℝ := fun _ _ ↦ 0
    M 0 = 1 ∧
      lowPassConv2D lam_m M = M ∧
      (∀ k : ℕ, MSeq (k + 1) = marvastiIterationStep α lam_m x M (MSeq k)) ∧
      (∀ (k : ℕ) (p : Point2D),
        |MSeq (k + 1) p - MSeq k p| ≤ |MSeq k p - MSeq (k - 1) p|) ∧
      (∀ k : ℕ,
        eLpNorm (MSeq (k + 1) - MSeq k) 2 volume ≤
          eLpNorm (MSeq k - MSeq (k - 1)) 2 volume) ∧
      ¬ Filter.Tendsto (fun k : ℕ ↦ MSeq k 0) Filter.atTop (nhds (M 0)) := by
  intro α lam_m x M MSeq
  have hM0 : M 0 = 1 := by
    dsimp [M, lam_m]
    rw [lowPassKernel2D_zero]
    norm_num
  have hfix : lowPassConv2D lam_m M = M := lowPassConv2D_lowPassKernel2D (by norm_num)
  have hMx0 : M (x 0) = 0 := by
    dsimp [M, x, lam_m]
    rw [lowPassKernel2D_point2D]
    have hpi : 2 * Real.pi * (1 / 2 : ℝ) * 1 = Real.pi := by ring
    rw [hpi, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div, mul_zero, zero_mul]
  have hstep : ∀ k : ℕ, MSeq (k + 1) = marvastiIterationStep α lam_m x M (MSeq k) := by
    intro k
    ext p
    dsimp [MSeq]
    rw [marvastiIterationStep_def, discreteSampleConv_def, discreteSampleConv_def,
      lowPassConv2D_eq_integral]
    simp [hMx0]
  have hmono_pt : ∀ (k : ℕ) (p : Point2D),
      |MSeq (k + 1) p - MSeq k p| ≤ |MSeq k p - MSeq (k - 1) p| := fun _ _ ↦ by simp [MSeq]
  have hmono_L2 : ∀ k : ℕ,
      eLpNorm (MSeq (k + 1) - MSeq k) 2 volume ≤
        eLpNorm (MSeq k - MSeq (k - 1)) 2 volume := by
    intro k
    have h0 : (MSeq (k + 1) - MSeq k : Point2D → ℝ) = 0 := by ext p; simp [MSeq]
    rw [h0, eLpNorm_zero]
  have hnot : ¬ Filter.Tendsto (fun k : ℕ ↦ MSeq k 0) Filter.atTop (nhds (M 0)) := by
    rw [hM0]
    have hconst : (fun k : ℕ ↦ MSeq k 0) = fun _ ↦ (0 : ℝ) := rfl
    rw [hconst]
    intro hlim
    have h01 : (0 : ℝ) = 1 := tendsto_const_nhds_iff.mp hlim
    norm_num at h01
  exact ⟨hM0, hfix, hstep, hmono_pt, hmono_L2, hnot⟩

private theorem marvastiIteration_sub_mem {α lam_m : ℝ} {N : ℕ} (x : Fin N → Point2D)
    {M : Point2D → ℝ} (hfix : lowPassConv2D lam_m M = M) (hM₂ : MemLp M 2 volume)
    {S : Submodule ℝ (Point2D → ℝ)} (hM_mem : M ∈ S) (hS_memLp : ∀ h ∈ S, MemLp h 2 volume)
    (hS_inv : ∀ h ∈ S, marvastiErrorOp α lam_m x h ∈ S)
    {MSeq : ℕ → Point2D → ℝ} (h0 : MSeq 0 ∈ S)
    (hstep : ∀ k : ℕ, MSeq (k + 1) = marvastiIterationStep α lam_m x M (MSeq k)) :
    ∀ k : ℕ, MSeq k - M ∈ S ∧
      MSeq (k + 1) - M = marvastiErrorOp α lam_m x (MSeq k - M) := by
  intro k
  induction k with
  | zero =>
    have hmem0 : MSeq 0 - M ∈ S := S.sub_mem h0 hM_mem
    have hM0₂ : MemLp (MSeq 0) 2 volume := by
      have h_eq : MSeq 0 = (MSeq 0 - M) + M := (sub_add_cancel (MSeq 0) M).symm
      rw [h_eq]
      exact (hS_memLp _ hmem0).add hM₂
    exact ⟨hmem0, by rw [hstep 0, marvastiIterationStep_sub_eq α lam_m x hfix hM₂ hM0₂]⟩
  | succ k ih =>
    have hmemk : MSeq (k + 1) - M ∈ S := by
      rw [ih.2]
      exact hS_inv _ ih.1
    have hMk₂ : MemLp (MSeq (k + 1)) 2 volume := by
      have h_eq : MSeq (k + 1) = (MSeq (k + 1) - M) + M :=
        (sub_add_cancel (MSeq (k + 1)) M).symm
      rw [h_eq]
      exact (hS_memLp _ hmemk).add hM₂
    exact ⟨hmemk, by
      rw [hstep (k + 1), marvastiIterationStep_sub_eq α lam_m x hfix hM₂ hMk₂]⟩

/-- Pointwise geometric convergence of Marvasti's iterative reconstruction under a strict
contraction bound `0 ≤ q < 1` on a sampling-invariant bandlimited subspace `S` (Eqs. (45)–(48)). -/
theorem marvastiIteration_tendsto {α lam_m q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {N : ℕ} (x : Fin N → Point2D) {M : Point2D → ℝ} (hfix : lowPassConv2D lam_m M = M)
    (hM₂ : MemLp M 2 volume) {S : Submodule ℝ (Point2D → ℝ)}
    (hM_mem : M ∈ S) (hS_memLp : ∀ h ∈ S, MemLp h 2 volume)
    (hS_inv : ∀ h ∈ S, marvastiErrorOp α lam_m x h ∈ S)
    (hcontract : ∀ h ∈ S, ∀ p : Point2D, |marvastiErrorOp α lam_m x h p| ≤ q * |h p|)
    {MSeq : ℕ → Point2D → ℝ} (h0 : MSeq 0 ∈ S)
    (hstep : ∀ k : ℕ, MSeq (k + 1) = marvastiIterationStep α lam_m x M (MSeq k))
    (p : Point2D) :
    Filter.Tendsto (fun k : ℕ ↦ MSeq k p) Filter.atTop (nhds (M p)) := by
  have hsub := marvastiIteration_sub_mem x hfix hM₂ hM_mem hS_memLp hS_inv h0 hstep
  have hbound : ∀ k : ℕ, |MSeq k p - M p| ≤ q ^ k * |MSeq 0 p - M p| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : MSeq (k + 1) p - M p = marvastiErrorOp α lam_m x (MSeq k - M) p :=
        congrFun (hsub k).2 p
      rw [h1]
      calc |marvastiErrorOp α lam_m x (MSeq k - M) p|
          ≤ q * |(MSeq k - M) p| := hcontract _ (hsub k).1 p
        _ = q * |MSeq k p - M p| := rfl
        _ ≤ q * (q ^ k * |MSeq 0 p - M p|) :=
            mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (k + 1) * |MSeq 0 p - M p| := by ring
  have hlim_zero : Filter.Tendsto (fun k : ℕ ↦ |MSeq k p - M p|) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ q ^ k * |MSeq 0 p - M p|) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |MSeq 0 p - M p|
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun k ↦ abs_nonneg _) hbound
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hlim_zero)

/-- $L^2(\mathbb{R}^2)$ geometric convergence of Marvasti's iterative reconstruction under a
strict $L^2$ contraction bound `0 ≤ q < 1` (Eqs. (45)–(48)). -/
theorem marvastiIteration_L2_tendsto {α lam_m q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {N : ℕ} (x : Fin N → Point2D) {M : Point2D → ℝ} (hfix : lowPassConv2D lam_m M = M)
    (hM₂ : MemLp M 2 volume) {S : Submodule ℝ (Point2D → ℝ)}
    (hM_mem : M ∈ S) (hS_memLp : ∀ h ∈ S, MemLp h 2 volume)
    (hS_inv : ∀ h ∈ S, marvastiErrorOp α lam_m x h ∈ S)
    (hcontract : ∀ h ∈ S,
      eLpNorm (marvastiErrorOp α lam_m x h) 2 volume ≤
        ENNReal.ofReal q * eLpNorm h 2 volume)
    {MSeq : ℕ → Point2D → ℝ} (h0 : MSeq 0 ∈ S)
    (hstep : ∀ k : ℕ, MSeq (k + 1) = marvastiIterationStep α lam_m x M (MSeq k)) :
    Filter.Tendsto (fun k : ℕ ↦ eLpNorm (MSeq k - M) 2 volume) Filter.atTop (nhds 0) := by
  have hsub := marvastiIteration_sub_mem x hfix hM₂ hM_mem hS_memLp hS_inv h0 hstep
  have hbound : ∀ k : ℕ,
      eLpNorm (MSeq k - M) 2 volume ≤
        ENNReal.ofReal (q ^ k) * eLpNorm (MSeq 0 - M) 2 volume := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [(hsub k).2]
      calc eLpNorm (marvastiErrorOp α lam_m x (MSeq k - M)) 2 volume
          ≤ ENNReal.ofReal q * eLpNorm (MSeq k - M) 2 volume := hcontract _ (hsub k).1
        _ ≤ ENNReal.ofReal q * (ENNReal.ofReal (q ^ k) * eLpNorm (MSeq 0 - M) 2 volume) := by
            gcongr
        _ = ENNReal.ofReal (q ^ (k + 1)) * eLpNorm (MSeq 0 - M) 2 volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hq0, pow_succ']
  have h0_ne_top : eLpNorm (MSeq 0 - M) 2 volume ≠ ⊤ :=
    (hS_memLp _ (hsub 0).1).eLpNorm_lt_top.ne
  have hpow : Filter.Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal (q ^ k) * eLpNorm (MSeq 0 - M) 2 volume)
      Filter.atTop (nhds 0) := by
    have hq_pow : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (q ^ k)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    simpa using ENNReal.Tendsto.mul_const hq_pow (Or.inr h0_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ bot_le) hbound

/-- Non-vacuity witness for Appendix B (`marvastiIterationStep`, `marvastiIteration_tendsto`,
and `marvastiIteration_L2_tendsto`): for $\lambda_{\mathrm{m}} = 1/2$, $\alpha = 1/2$, single
sample $\mathbf{x}_0 = (0, 0)$, target $M = \mathrm{lowPassKernel2D}\;(1/2)$, and initial
iterate $M^{(0)} = 0$, we have $M(0, 0) = 1$, $\mathrm{lowPassConv2D}\;(1/2)\;M = M$, exact
error contraction with factor $q = 1/2 < 1$ both pointwise and in $L^2(\mathbb{R}^2)$, and
convergence $M^{(k)} \to M$ everywhere and in $L^2(\mathbb{R}^2)$. -/
theorem marvastiReconstruction_nonvacuous :
    let lam_m : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let x : Fin 1 → Point2D := ![0]
    let M : Point2D → ℝ := lowPassKernel2D lam_m
    let MSeq : ℕ → Point2D → ℝ :=
      Nat.rec 0 (fun _ prev ↦ marvastiIterationStep α lam_m x M prev)
    M 0 = 1 ∧
      lowPassConv2D lam_m M = M ∧
      (∀ (k : ℕ) (p : Point2D),
        |MSeq (k + 1) p - M p| = (1 / 2 : ℝ) * |MSeq k p - M p|) ∧
      (∀ k : ℕ,
        eLpNorm (MSeq (k + 1) - M) 2 volume =
          ENNReal.ofReal (1 / 2) * eLpNorm (MSeq k - M) 2 volume) ∧
      (∀ p : Point2D, Filter.Tendsto (fun k : ℕ ↦ MSeq k p) Filter.atTop (nhds (M p))) ∧
      Filter.Tendsto (fun k : ℕ ↦ eLpNorm (MSeq k - M) 2 volume) Filter.atTop (nhds 0) := by
  intro lam_m α x M MSeq
  have hM0 : M 0 = 1 := by
    dsimp [M, lam_m]
    rw [lowPassKernel2D_zero]
    norm_num
  have hfix : lowPassConv2D lam_m M = M := lowPassConv2D_lowPassKernel2D (by norm_num)
  have hM₂ : MemLp M 2 volume := memLp_two_lowPassKernel2D lam_m
  let S : Submodule ℝ (Point2D → ℝ) := Submodule.span ℝ {M}
  have hx0 : x 0 = 0 := rfl
  have herr_smul : ∀ c : ℝ, marvastiErrorOp α lam_m x (c • M) = (c / 2) • M := by
    intro c
    ext p
    rw [marvastiErrorOp_def, lowPassConv2D_smul, hfix, discreteSampleConv_smul,
      discreteSampleConv_def, Fin.sum_univ_one, hx0, sub_zero, hM0]
    simp only [Pi.smul_apply, smul_eq_mul]
    dsimp [α]
    ring
  have hS_memLp : ∀ h ∈ S, MemLp h 2 volume := by
    intro h hh
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
    exact hM₂.const_smul c
  have hS_inv : ∀ h ∈ S, marvastiErrorOp α lam_m x h ∈ S := by
    intro h hh
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
    rw [herr_smul c]
    exact Submodule.smul_mem S (c / 2) (Submodule.subset_span (Set.mem_singleton M))
  have hcontract_pt : ∀ h ∈ S, ∀ p : Point2D,
      |marvastiErrorOp α lam_m x h p| ≤ (1 / 2 : ℝ) * |h p| := by
    intro h hh p
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
    rw [herr_smul c, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      show c / 2 * M p = (1 / 2 : ℝ) * (c * M p) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hcontract_L2 : ∀ h ∈ S,
      eLpNorm (marvastiErrorOp α lam_m x h) 2 volume ≤
        ENNReal.ofReal (1 / 2) * eLpNorm h 2 volume := by
    intro h hh
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
    rw [herr_smul c, show (c / 2) • M = (1 / 2 : ℝ) • (c • M) by ext p; simp; ring,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num)]
  have h0_mem : MSeq 0 ∈ S := S.zero_mem
  have hstep : ∀ k : ℕ, MSeq (k + 1) = marvastiIterationStep α lam_m x M (MSeq k) := fun _ ↦ rfl
  have hsub := marvastiIteration_sub_mem x hfix hM₂
    (Submodule.subset_span (Set.mem_singleton M)) hS_memLp hS_inv h0_mem hstep
  have hexact_pt : ∀ (k : ℕ) (p : Point2D),
      |MSeq (k + 1) p - M p| = (1 / 2 : ℝ) * |MSeq k p - M p| := by
    intro k p
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsub k).1
    have h1 : MSeq (k + 1) p - M p = marvastiErrorOp α lam_m x (MSeq k - M) p :=
      congrFun (hsub k).2 p
    have hkp : MSeq k p - M p = c * M p := by
      rw [← Pi.sub_apply, ← hc, Pi.smul_apply, smul_eq_mul]
    rw [h1, ← hc, herr_smul c]
    change |(c / 2) * M p| = (1 / 2 : ℝ) * |MSeq k p - M p|
    rw [hkp, show c / 2 * M p = (1 / 2 : ℝ) * (c * M p) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hexact_L2 : ∀ k : ℕ,
      eLpNorm (MSeq (k + 1) - M) 2 volume =
        ENNReal.ofReal (1 / 2) * eLpNorm (MSeq k - M) 2 volume := by
    intro k
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsub k).1
    rw [(hsub k).2, ← hc, herr_smul c,
      show (c / 2) • M = (1 / 2 : ℝ) • (c • M) by ext p; simp; ring,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num)]
  have htend_pt : ∀ p : Point2D,
      Filter.Tendsto (fun k : ℕ ↦ MSeq k p) Filter.atTop (nhds (M p)) :=
    marvastiIteration_tendsto (by norm_num) (by norm_num) x hfix hM₂
      (Submodule.subset_span (Set.mem_singleton M)) hS_memLp hS_inv hcontract_pt h0_mem hstep
  have htend_L2 :
      Filter.Tendsto (fun k : ℕ ↦ eLpNorm (MSeq k - M) 2 volume) Filter.atTop (nhds 0) :=
    marvastiIteration_L2_tendsto (by norm_num) (by norm_num) x hfix hM₂
      (Submodule.subset_span (Set.mem_singleton M)) hS_memLp hS_inv hcontract_L2 h0_mem hstep
  exact ⟨hM0, hfix, hexact_pt, hexact_L2, htend_pt, htend_L2⟩

end Papers.arxiv_2406_00563
