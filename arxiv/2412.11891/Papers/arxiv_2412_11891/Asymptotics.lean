module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongxiao Zhao, Hussein Aluie, "Calculating
   Spectra by Sequential High-Pass Filtering", arXiv:2412.11891 (v2),
   https://arxiv.org/abs/2412.11891v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2412_11891.Kernels

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Asymptotic Scaling of the High-Pass Filtering Spectrum

Formalization of Section 3.3 eqs. (19)–(20) and Appendix A eqs. (26)–(28) of Zhao and Aluie
(arXiv:2412.11891v2): high-pass transfer
function $|1 - \widehat{G}(s)|^2$, continuous spectral representation
$\frac{d}{dk_\ell}\mathcal{E}'(k_\ell) = -\overline{E}'(k_\ell)$, periodic torus Fourier
multiplier $(1 - \widehat{G}(2\pi m / k_\ell))\,\hat{u}(m)$, wavenumber split
$\overline{E}'(k_\ell) = \mathrm{I} + \mathrm{II}$, shallow ($\alpha < 2p + 3$) vs. steep
($\alpha > 2p + 3$) asymptotic scaling, and $p = 1, 3$ corollaries. Note: the first display line
of eq. (19) / eq. (26) in `ex_article.tex` omits $\frac{d}{dk_\ell}$, which reappears on the
second display line.
-/

public section

open MeasureTheory Set Filter Topology
open scoped FourierTransform Real

namespace Papers.arxiv_2412_11891
/-! ### High-Pass Spectral Transfer Function, Smoothness, and Wavenumber Decay -/
section TransferFunction
private lemma continuous_deriv_of_contDiff_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (deriv f) := by
  rw [← iteratedDeriv_one]; exact hf.continuous_iteratedDeriv 1 (WithTop.coe_le_coe.mpr le_top)
private lemma differentiable_of_contDiff_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Differentiable ℝ f := hf.differentiable (by simp)
/-- High-pass spectral transfer function $|1 - \widehat{G}(s)|^2$ at dimensionless wavenumber
$s = k / k_\ell$ (Section 3.3, eq. (19); Appendix A, eqs. (26)–(28)). -/
@[nolint defsWithUnderscore, expose] noncomputable def highPassTransferFn (G : ℝ → ℝ) (s : ℝ) : ℝ :=
  ‖(1 : ℂ) - kernelFourier1D G s‖ ^ 2
theorem highPassTransferFn_def (G : ℝ → ℝ) (s : ℝ) :
    highPassTransferFn G s = ‖(1 : ℂ) - kernelFourier1D G s‖ ^ 2 := rfl
theorem highPassTransferFn_nonneg (G : ℝ → ℝ) (s : ℝ) : 0 ≤ highPassTransferFn G s := sq_nonneg _
/-- For an even rapidly-decaying kernel $G$, $\widehat{G}(s)$ is real-valued and
$|1 - \widehat{G}(s)|^2 = (1 - \mathrm{Re}\widehat{G}(s))^2$. -/
theorem highPassTransferFn_eq_sq {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) (s : ℝ) :
    highPassTransferFn G s = (1 - (kernelFourier1D G s).re) ^ 2 := by
  rw [highPassTransferFn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [kernelFourier1D_im_eq_zero_of_even hG.integrable heven s, sq]
private theorem contDiff_re_kernelFourier1D {G : ℝ → ℝ} (hG : HasRapidDecay1D G) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (kernelFourier1D G s).re) :=
  (Complex.reCLM.contDiff.of_le le_top).comp (contDiff_kernelFourier1D hG)
/-- Smoothness of $|1 - \widehat{G}(s)|^2 \in C^\infty(\mathbb{R}, \mathbb{R})$ for any even
rapidly-decaying kernel $G$. -/
theorem contDiff_highPassTransferFn {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) : ContDiff ℝ (⊤ : ℕ∞) (highPassTransferFn G) := by
  rw [show highPassTransferFn G = fun s : ℝ => (1 - (kernelFourier1D G s).re) ^ 2 from
    funext (highPassTransferFn_eq_sq hG heven)]
  exact (contDiff_const.sub (contDiff_re_kernelFourier1D hG)).pow 2
/-- Derivative of the high-pass spectral transfer function:
$\frac{d}{ds}|1 - \widehat{G}(s)|^2 = -2(1 - \mathrm{Re}\widehat{G}(s))\,
\frac{d}{ds}\mathrm{Re}\widehat{G}(s)$. -/
theorem hasDerivAt_highPassTransferFn {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) (s : ℝ) :
    HasDerivAt (highPassTransferFn G)
      (-2 * (1 - (kernelFourier1D G s).re) * deriv (fun t => (kernelFourier1D G t).re) s) s := by
  rw [show highPassTransferFn G = fun t : ℝ => (1 - (kernelFourier1D G t).re) ^ 2 from
    funext (highPassTransferFn_eq_sq hG heven)]
  have h1 := ((differentiable_of_contDiff_top (contDiff_re_kernelFourier1D hG))
    s).hasDerivAt.const_sub (1 : ℝ)
  simpa [Nat.cast_ofNat] using (h1.fun_pow 2).congr_deriv (by simp [Nat.cast_ofNat])
theorem deriv_highPassTransferFn_eq {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) (s : ℝ) :
    deriv (highPassTransferFn G) s =
      -2 * (1 - (kernelFourier1D G s).re) * deriv (fun t => (kernelFourier1D G t).re) s :=
  (hasDerivAt_highPassTransferFn hG heven s).deriv
private lemma norm_cexp_neg_I_mul (s x : ℝ) :
    ‖Complex.exp (-Complex.I * (s : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (s : ℂ) * (x : ℂ) = ((-s * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
/-- Uniform bound $|\widehat{G}(s)| \le \int_{-\infty}^\infty |G(x)|\,\mathrm{d}x$. -/
theorem norm_kernelFourier1D_le (G : ℝ → ℝ) (s : ℝ) : ‖kernelFourier1D G s‖ ≤ ∫ x : ℝ, |G x| := by
  rw [kernelFourier1D_def]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only; rw [norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
private lemma abs_one_sub_re_kernelFourier1D_le (G : ℝ → ℝ) (s : ℝ) :
    |1 - (kernelFourier1D G s).re| ≤ 1 + ∫ x : ℝ, |G x| := by
  have h1 := abs_sub (1 : ℝ) (kernelFourier1D G s).re; rw [abs_one] at h1
  linarith [Complex.abs_re_le_norm (kernelFourier1D G s), norm_kernelFourier1D_le G s]
private lemma highPassTransferFn_le_sq {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) (s : ℝ) : highPassTransferFn G s ≤ (1 + ∫ x : ℝ, |G x|) ^ 2 := by
  rw [highPassTransferFn_eq_sq hG heven s, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_one_sub_re_kernelFourier1D_le G s) 2
private lemma abs_deriv_highPassTransferFn_le_of_re {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) {s R : ℝ} (hd : |deriv (fun t => (kernelFourier1D G t).re) s| ≤ R) :
    |deriv (highPassTransferFn G) s| ≤ 2 * (1 + ∫ x : ℝ, |G x|) * R := by
  rw [deriv_highPassTransferFn_eq hG heven s, abs_mul, abs_mul, abs_neg,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_one_sub_re_kernelFourier1D_le G s) two_pos.le)
    hd (abs_nonneg _) (by positivity)
private theorem deriv_kernelFourier1D_eq {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (s : ℝ) :
    deriv (kernelFourier1D G) s =
      ∫ x : ℝ, (-Complex.I * (x : ℂ) * (G x : ℂ)) * Complex.exp (-Complex.I * s * x) := by
  let F : ℝ → ℝ → ℂ := fun u x => (G x : ℂ) * Complex.exp (-Complex.I * u * x)
  let F' : ℝ → ℝ → ℂ := fun u x =>
    (-Complex.I * (x : ℂ) * (G x : ℂ)) * Complex.exp (-Complex.I * u * x)
  have h_diff : ∀ᵐ x ∂volume, ∀ u ∈ (univ : Set ℝ), HasDerivAt (fun v => F v x) (F' u x) u :=
    ae_of_all _ fun x u _ =>
      ((Complex.hasDerivAt_exp (-Complex.I * (u : ℂ) * (x : ℂ))).scomp u
        (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-Complex.I)).mul_const
          (x : ℂ)) |>.const_mul (G x : ℂ)).congr_deriv (by dsimp only [F']; simp; ring)
  have h_bound : ∀ᵐ x ∂volume, ∀ u ∈ (univ : Set ℝ), ‖F' u x‖ ≤ |x| ^ 1 * |G x| := by
    refine ae_of_all _ fun x u _ => ?_; dsimp only [F']
    rw [norm_mul, norm_cexp_neg_I_mul, mul_one, norm_mul, norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, pow_one]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall fun u => by
      simpa [F] using (hG.integrable_pow_mul_cexp 0 u).aestronglyMeasurable)
    (by simpa [F] using hG.integrable_pow_mul_cexp 0 s)
    (by simpa [F', pow_one] using (hG.integrable_pow_mul_cexp 1 s).aestronglyMeasurable)
    h_bound (hG.integrable_pow_mul_abs 1) h_diff).2.deriv
/-- Uniform bound $\left|\frac{d}{ds}\mathrm{Re}\widehat{G}(s)\right| \le
\int_{-\infty}^\infty |x|\,|G(x)|\,\mathrm{d}x$ for any rapidly-decaying kernel $G$. -/
theorem abs_deriv_re_kernelFourier1D_le {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (s : ℝ) :
    |deriv (fun t => (kernelFourier1D G t).re) s| ≤ ∫ x : ℝ, |x| * |G x| := by
  have hre : deriv (fun t => (kernelFourier1D G t).re) s = (deriv (kernelFourier1D G) s).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((differentiable_of_contDiff_top (contDiff_kernelFourier1D hG)) s).hasDerivAt).deriv
  rw [hre]; refine (Complex.abs_re_le_norm _).trans ?_; rw [deriv_kernelFourier1D_eq hG s]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only; rw [norm_mul, norm_cexp_neg_I_mul, mul_one, norm_mul, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
/-- Uniform bound on $\left|\frac{d}{ds}|1 - \widehat{G}(s)|^2\right|$ for any even
rapidly-decaying kernel $G$. -/
theorem abs_deriv_highPassTransferFn_le {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, |deriv (highPassTransferFn G) s| ≤ B :=
  ⟨2 * (1 + ∫ x : ℝ, |G x|) * (∫ x : ℝ, |x| * |G x|), by positivity,
    fun s => abs_deriv_highPassTransferFn_le_of_re hG heven (abs_deriv_re_kernelFourier1D_le hG s)⟩

private lemma hasDerivAt_exp_neg_mul_sq (b s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2)) (-2 * b * s * Real.exp (-b * s ^ 2)) s :=
  ((((hasDerivAt_id s).fun_pow 2).const_mul (-b)).exp).congr_deriv (by simp; ring)
private theorem gaussian_exp_tail_bound {b : ℝ} (hb : 0 < b) {m : ℕ} (_hm : 1 ≤ m) {s : ℝ}
    (hs : 1 ≤ s) :
    |s| * Real.exp (-b * s ^ 2) ≤ ((Nat.factorial m : ℝ) / b ^ m) * s ^ (-(m : ℝ)) := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hexp_bound : (b * s ^ 2) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (b * s ^ 2) :=
    (Finset.single_le_sum (fun i _ => by positivity) (Finset.self_mem_range_succ m)).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (m + 1))
  have h1 : s ^ (2 * m) ≤ ((Nat.factorial m : ℝ) / b ^ m) * Real.exp (b * s ^ 2) := by
    rw [show s ^ (2 * m) = (b * s ^ 2) ^ m / b ^ m by
      rw [mul_pow, ← pow_mul, mul_comm 2 m]; field_simp [hb.ne'], div_le_iff₀ (pow_pos hb m)]
    exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp_bound).trans_eq
      (by field_simp [hb.ne'])
  rw [abs_of_pos hs_pos, Real.rpow_neg hs_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hs_pos m)]
  calc s * Real.exp (-b * s ^ 2) * s ^ m = s ^ (m + 1) * Real.exp (-b * s ^ 2) := by
        rw [pow_succ']; ring
    _ ≤ (((Nat.factorial m : ℝ) / b ^ m) * Real.exp (b * s ^ 2)) * Real.exp (-b * s ^ 2) :=
        mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hs (by omega)).trans h1) (Real.exp_pos _).le
    _ = (Nat.factorial m : ℝ) / b ^ m := by
        rw [mul_assoc, ← Real.exp_add, show b * s ^ 2 + -b * s ^ 2 = 0 by ring,
          Real.exp_zero, mul_one]
private lemma exists_nat_exp_gt_two_sub (α : ℝ) : ∃ m : ℕ, 1 ≤ m ∧ 2 - α < (m : ℝ) := by
  let m : ℕ := max 1 (Nat.ceil (max 0 (3 - α)))
  have hm : max 0 (3 - α) ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact ⟨m, le_max_left _ _, by linarith [le_max_right (0 : ℝ) (3 - α)]⟩

/-- Super-polynomial power-law tail decay of $\left|\frac{d}{ds}|1 - \widehat{G}_1(s)|^2\right|$
for the unit 1D Gaussian kernel $G_1$, valid for every spectral slope $\alpha \in \mathbb{R}$. -/
theorem gaussianKernel1D_one_tail_decay_rpow (α : ℝ) :
    ∃ (γ C : ℝ), 2 - α < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn (gaussianKernel1D 1)) s| ≤ C * s ^ (-γ) := by
  obtain ⟨m, hm1, hm⟩ := exists_nat_exp_gt_two_sub α
  refine ⟨(m : ℝ), 2 * (1 + ∫ x : ℝ, |gaussianKernel1D 1 x|) *
    ((1 / 12) * ((Nat.factorial m : ℝ) / (1 / 24 : ℝ) ^ m)), hm, fun s hs => ?_⟩
  have hre_eq : (fun t : ℝ => (kernelFourier1D (gaussianKernel1D 1) t).re) =
      fun t : ℝ => Real.exp (-(1 / 24 : ℝ) * t ^ 2) := by
    ext t; rw [kernelFourier1D_gaussianKernel1D zero_lt_one t, Complex.ofReal_re]; congr 1; ring
  have hd_re_b : |deriv (fun t => (kernelFourier1D (gaussianKernel1D 1) t).re) s| ≤
      (1 / 12) * ((Nat.factorial m : ℝ) / (1 / 24 : ℝ) ^ m) * s ^ (-(m : ℝ)) := by
    rw [hre_eq, (hasDerivAt_exp_neg_mul_sq (1 / 24) s).deriv, abs_mul, abs_mul, neg_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 * (1 / 24)), abs_of_pos (Real.exp_pos _), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (gaussian_exp_tail_bound (by norm_num) hm1 hs)
      (by norm_num)).trans_eq (by ring)
  exact (abs_deriv_highPassTransferFn_le_of_re (hasRapidDecay1D_gaussianKernel1D 1)
    (gaussianKernel1D_neg 1) hd_re_b).trans_eq (by ring)

private theorem kernelFourier1D_gaussian_shift (ℓ' d t : ℝ) :
    kernelFourier1D (fun x => gaussianKernel1D ℓ' (x + d)) t =
      Complex.exp (Complex.I * t * d) * kernelFourier1D (gaussianKernel1D ℓ') t := by
  rw [kernelFourier1D_def, kernelFourier1D_def, ← integral_const_mul]
  have heq : (fun x : ℝ => (gaussianKernel1D ℓ' (x + d) : ℂ) * Complex.exp (-Complex.I * t * x)) =
      fun x : ℝ => (fun u : ℝ => (gaussianKernel1D ℓ' u : ℂ) *
        Complex.exp (-Complex.I * t * (u - d))) (x + d) := by
    ext x; dsimp only; congr 2; push_cast; ring
  rw [heq, integral_add_right_eq_self (fun u : ℝ =>
    (gaussianKernel1D ℓ' u : ℂ) * Complex.exp (-Complex.I * t * (u - d))) d]
  refine integral_congr_ae (ae_of_all _ fun u => ?_); dsimp only
  rw [show Complex.exp (-Complex.I * (t : ℂ) * ((u : ℂ) - (d : ℂ))) =
    Complex.exp (Complex.I * (t : ℂ) * (d : ℂ)) *
      Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]; ring

/-- Super-polynomial power-law tail decay of
$\left|\frac{d}{ds}|1 - \widehat{G}^{\mathrm{p3}}_\ell(s)|^2\right|$ for the 3rd-order
multi-Gaussian kernel, valid for every spectral slope $\alpha \in \mathbb{R}$. -/
theorem multiGaussianP3Kernel_tail_decay_rpow {ℓ ℓ' c : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') (α : ℝ) :
    ∃ (γ C : ℝ), 2 - α < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn (multiGaussianP3Kernel ℓ ℓ' c)) s| ≤ C * s ^ (-γ) := by
  obtain ⟨m, hm1, hm⟩ := exists_nat_exp_gt_two_sub α
  let b : ℝ := ℓ ^ 2 / 24; let b' : ℝ := ℓ' ^ 2 / 24
  have hb : 0 < b := by dsimp only [b]; positivity
  have hb' : 0 < b' := by dsimp only [b']; positivity
  let c' : ℝ := (c - 1) / 2; let x0 : ℝ := Real.sqrt (c * ℓ ^ 2 / (12 * (c - 1)) - ℓ' ^ 2 / 12)
  let K₁ : ℝ := |c| * (2 * b) * ((Nat.factorial m : ℝ) / b ^ m)
  let K₂ : ℝ := |c - 1| * (2 * b' + |x0|) * ((Nat.factorial m : ℝ) / b' ^ m)
  refine ⟨(m : ℝ), 2 * (1 + ∫ x : ℝ, |multiGaussianP3Kernel ℓ ℓ' c x|) * (K₁ + K₂), hm,
    fun s hs => ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hre_eq : (fun t : ℝ => (kernelFourier1D (multiGaussianP3Kernel ℓ ℓ' c) t).re) =
      fun t : ℝ =>
        c * Real.exp (-b * t ^ 2) - (c - 1) * Real.cos (t * x0) * Real.exp (-b' * t ^ 2) := by
    ext t; have hG := hasRapidDecay1D_gaussianKernel1D ℓ
    have hG' := hasRapidDecay1D_gaussianKernel1D ℓ'
    let e : ℝ → ℂ := fun x => Complex.exp (-Complex.I * t * x)
    let g0 : ℝ → ℂ := fun x => (c : ℂ) * ((gaussianKernel1D ℓ x : ℂ) * e x)
    let g1 : ℝ → ℂ := fun x => (c' : ℂ) * ((gaussianKernel1D ℓ' (x - x0) : ℂ) * e x)
    let g2 : ℝ → ℂ := fun x => (c' : ℂ) * ((gaussianKernel1D ℓ' (x + x0) : ℂ) * e x)
    have hi0 : Integrable g0 volume := by
      simpa [g0, e] using (hG.integrable_pow_mul_cexp 0 t).const_mul (c : ℂ)
    have hi1 : Integrable g1 volume := by
      simpa [g1, e] using ((hG'.comp_sub_const x0).integrable_pow_mul_cexp 0 t).const_mul (c' : ℂ)
    have hi2 : Integrable g2 volume := by
      simpa [g2, e] using ((hG'.comp_add_const x0).integrable_pow_mul_cexp 0 t).const_mul (c' : ℂ)
    have hsub1 : (∫ x, (g0 x - g1 x) - g2 x) = (∫ x, g0 x - g1 x) - ∫ x, g2 x :=
      integral_sub (hi0.sub hi1) hi2
    have hsub2 : (∫ x, g0 x - g1 x) = (∫ x, g0 x) - ∫ x, g1 x := integral_sub hi0 hi1
    have hp3_def : ∀ x : ℝ, multiGaussianP3Kernel ℓ ℓ' c x =
        c * gaussianKernel1D ℓ x - c' * gaussianKernel1D ℓ' (x - x0) -
          c' * gaussianKernel1D ℓ' (x + x0) := fun _ => rfl
    rw [kernelFourier1D_def, show (fun x : ℝ =>
        (multiGaussianP3Kernel ℓ ℓ' c x : ℂ) * Complex.exp (-Complex.I * t * x)) =
        fun x : ℝ => (g0 x - g1 x) - g2 x by
      ext x; rw [hp3_def]; simp only [g0, g1, g2, e, Complex.ofReal_sub, Complex.ofReal_mul]; ring,
      hsub1, hsub2]
    dsimp only [g0, g1, g2]; rw [integral_const_mul, integral_const_mul, integral_const_mul]
    simp_rw [sub_eq_add_neg _ x0]
    change (((c : ℂ) * kernelFourier1D (gaussianKernel1D ℓ) t -
        (c' : ℂ) * kernelFourier1D (fun x => gaussianKernel1D ℓ' (x + -x0)) t) -
        (c' : ℂ) * kernelFourier1D (fun x => gaussianKernel1D ℓ' (x + x0)) t).re = _
    rw [kernelFourier1D_gaussian_shift ℓ' (-x0) t, kernelFourier1D_gaussian_shift ℓ' x0 t,
      kernelFourier1D_gaussianKernel1D hℓ t, kernelFourier1D_gaussianKernel1D hℓ' t]
    have hcos : Complex.exp (Complex.I * (t : ℂ) * ((-x0 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * (t : ℂ) * (x0 : ℂ)) = 2 * ((Real.cos (t * x0) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.cos, Complex.ofReal_neg,
        show Complex.I * (t : ℂ) * -(x0 : ℂ) = -((t : ℂ) * (x0 : ℂ)) * Complex.I by ring,
        show Complex.I * (t : ℂ) * (x0 : ℂ) = ((t : ℂ) * (x0 : ℂ)) * Complex.I by ring]; ring
    rw [sub_sub, ← mul_add, ← add_mul, hcos]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, zero_mul, sub_zero, mul_zero]; dsimp only [c', b, b']; field_simp
  have hd1 := (hasDerivAt_exp_neg_mul_sq b s).const_mul c
  have hd2 : HasDerivAt (fun t : ℝ => (c - 1) * (Real.cos (t * x0) * Real.exp (-b' * t ^ 2)))
      ((c - 1) * (-Real.sin (s * x0) * x0 * Real.exp (-b' * s ^ 2) +
        Real.cos (s * x0) * (-2 * b' * s * Real.exp (-b' * s ^ 2)))) s :=
    (((by simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (s * x0)).comp s ((hasDerivAt_id s).mul_const x0) :
          HasDerivAt (fun t : ℝ => Real.cos (t * x0)) (-Real.sin (s * x0) * x0) s).mul
        (hasDerivAt_exp_neg_mul_sq b' s)).const_mul (c - 1)).congr_deriv (by ring)
  have hd12 := hd1.sub hd2
  have hd_re_b : |deriv (fun t => (kernelFourier1D (multiGaussianP3Kernel ℓ ℓ' c) t).re) s| ≤
      (K₁ + K₂) * s ^ (-(m : ℝ)) := by
    rw [hre_eq, show (fun t : ℝ => c * Real.exp (-b * t ^ 2) -
        (c - 1) * Real.cos (t * x0) * Real.exp (-b' * t ^ 2)) =
      (fun y => c * Real.exp (-b * y ^ 2)) -
        (fun t => (c - 1) * (Real.cos (t * x0) * Real.exp (-b' * t ^ 2))) by
      ext y; simp only [Pi.sub_apply]; ring, hd12.deriv]
    have hb1 : |c * (-2 * b * s * Real.exp (-b * s ^ 2))| ≤ K₁ * s ^ (-(m : ℝ)) := by
      calc |c * (-2 * b * s * Real.exp (-b * s ^ 2))|
          = |c| * (2 * b) * (|s| * Real.exp (-b * s ^ 2)) := by
            rw [show c * (-2 * b * s * Real.exp (-b * s ^ 2)) =
                -(c * (2 * b) * (s * Real.exp (-b * s ^ 2))) by ring,
              abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * b),
              abs_of_pos (mul_pos hs_pos (Real.exp_pos _)), abs_of_pos hs_pos]
        _ ≤ |c| * (2 * b) * (((Nat.factorial m : ℝ) / b ^ m) * s ^ (-(m : ℝ))) :=
            mul_le_mul_of_nonneg_left (gaussian_exp_tail_bound hb hm1 hs) (by positivity)
        _ = K₁ * s ^ (-(m : ℝ)) := by dsimp only [K₁]; ring
    have hb2 : |(c - 1) * (-Real.sin (s * x0) * x0 * Real.exp (-b' * s ^ 2) +
        Real.cos (s * x0) * (-2 * b' * s * Real.exp (-b' * s ^ 2)))| ≤ K₂ * s ^ (-(m : ℝ)) := by
      have hs1 : |(-Real.sin (s * x0) * x0) * Real.exp (-b' * s ^ 2)| ≤
          |x0| * (|s| * Real.exp (-b' * s ^ 2)) := by
        calc |(-Real.sin (s * x0) * x0) * Real.exp (-b' * s ^ 2)|
            = |Real.sin (s * x0)| * (|x0| * Real.exp (-b' * s ^ 2)) := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]; ring
          _ ≤ 1 * (|x0| * Real.exp (-b' * s ^ 2)) :=
              mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (s * x0)) (by positivity)
          _ ≤ s * (|x0| * Real.exp (-b' * s ^ 2)) :=
              mul_le_mul_of_nonneg_right hs (by positivity)
          _ = |x0| * (|s| * Real.exp (-b' * s ^ 2)) := by rw [abs_of_pos hs_pos]; ring
      have hs2 : |Real.cos (s * x0) * (-2 * b' * s * Real.exp (-b' * s ^ 2))| ≤
          (2 * b') * (|s| * Real.exp (-b' * s ^ 2)) := by
        calc |Real.cos (s * x0) * (-2 * b' * s * Real.exp (-b' * s ^ 2))|
            = |Real.cos (s * x0)| * ((2 * b') * (|s| * Real.exp (-b' * s ^ 2))) := by
              rw [show Real.cos (s * x0) * (-2 * b' * s * Real.exp (-b' * s ^ 2)) =
                  -(Real.cos (s * x0) * (2 * b') * (s * Real.exp (-b' * s ^ 2))) by ring,
                abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * b'),
                abs_of_pos (mul_pos hs_pos (Real.exp_pos _)), abs_of_pos hs_pos]; ring
          _ ≤ 1 * ((2 * b') * (|s| * Real.exp (-b' * s ^ 2))) :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (s * x0)) (by positivity)
          _ = (2 * b') * (|s| * Real.exp (-b' * s ^ 2)) := one_mul _
      calc |(c - 1) * (-Real.sin (s * x0) * x0 * Real.exp (-b' * s ^ 2) +
              Real.cos (s * x0) * (-2 * b' * s * Real.exp (-b' * s ^ 2)))|
          ≤ |c - 1| * ((2 * b' + |x0|) * (|s| * Real.exp (-b' * s ^ 2))) := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith))
              (abs_nonneg _)
        _ ≤ |c - 1| * ((2 * b' + |x0|) * (((Nat.factorial m : ℝ) / b' ^ m) * s ^ (-(m : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (gaussian_exp_tail_bound hb' hm1 hs) (by positivity)) (abs_nonneg _)
        _ = K₂ * s ^ (-(m : ℝ)) := by dsimp only [K₂]; ring
    exact (abs_sub _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
  exact (abs_deriv_highPassTransferFn_le_of_re (hasRapidDecay1D_multiGaussianP3Kernel ℓ ℓ' c)
    (multiGaussianP3Kernel_neg ℓ ℓ' c) hd_re_b).trans_eq (by ring)

/-- Explicit $O(s^{-1})$ tail decay of $\left|\frac{d}{ds}|1 - \widehat{H}_1(s)|^2\right|$ for
the unit top-hat kernel $H_1$, yielding integrability for every spectral slope $\alpha > 1$. -/
theorem topHatKernel_one_tail_decay_rpow {α : ℝ} (hα : 1 < α) :
    ∃ (γ C : ℝ), 2 - α < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn (topHatKernel 1)) s| ≤ C * s ^ (-γ) := by
  refine ⟨1, 2 * (1 + ∫ x : ℝ, |topHatKernel 1 x|) * 3, by linarith, fun s hs => ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hd_re_val : HasDerivAt (fun t => (kernelFourier1D (topHatKernel 1) t).re)
      ((Real.cos (s / 2) * (1 / 2) * (s / 2) - Real.sin (s / 2) * (1 / 2)) / (s / 2) ^ 2) s := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (by
      filter_upwards [Ioi_mem_nhds hs_pos] with t (ht : 0 < t)
      rw [kernelFourier1D_topHatKernel_one ht.ne', Complex.ofReal_re])
    have hhalf : HasDerivAt (· / 2) (1 / 2) s := by simpa using (hasDerivAt_id s).div_const 2
    exact ((Real.hasDerivAt_sin (s / 2)).comp s hhalf).div hhalf (by positivity)
  have hd_re_bound : |deriv (fun t => (kernelFourier1D (topHatKernel 1) t).re) s| ≤ 3 * s⁻¹ := by
    rw [hd_re_val.deriv, abs_div, abs_of_pos (sq_pos_of_pos (half_pos hs_pos)),
      div_le_iff₀ (sq_pos_of_pos (half_pos hs_pos)),
      show 3 * s⁻¹ * (s / 2) ^ 2 = (3 / 4) * s by field_simp [hs_pos.ne']; ring]
    have hb1 : |Real.cos (s / 2) * (1 / 2) * (s / 2)| ≤ s / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (half_pos hs_pos)]; nlinarith [Real.abs_cos_le_one (s / 2)]
    have hb2 : |Real.sin (s / 2) * (1 / 2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [Real.abs_sin_le_one (s / 2)]
    exact (abs_sub _ _).trans (by linarith)
  rw [Real.rpow_neg_one]
  exact (abs_deriv_highPassTransferFn_le_of_re (hasRapidDecay1D_topHatKernel 1)
    (topHatKernel_neg 1) hd_re_bound).trans_eq (by ring)
end TransferFunction
/-! ### Continuous Spectral Representation and Periodic Fourier Multiplier (eqs. 19, 26) -/
section ContinuousRepresentation
private lemma continuous_deriv_highPassTransferFn {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) : Continuous (deriv (highPassTransferFn G)) :=
  continuous_deriv_of_contDiff_top (contDiff_highPassTransferFn hG heven)
/-- Continuous-wavenumber cumulative high-pass energy
$\mathcal{E}'(k_\ell) = \int_0^\infty |1 - \widehat{G}(k/k_\ell)|^2 E(k)\,\mathrm{d}k$
(Section 3.3, eq. (19); Appendix A, eq. (26)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def spectralCumHighPassEnergy (G : ℝ → ℝ) (E : ℝ → ℝ) (kℓ : ℝ) : ℝ :=
  ∫ k in Set.Ioi (0 : ℝ), highPassTransferFn G (k / kℓ) * E k
/-- Spectral integral representation of the high-pass filtering spectrum
$\overline{E}'(k_\ell) = -\int_0^\infty \frac{d}{dk_\ell}
|1 - \widehat{G}(k/k_\ell)|^2 E(k)\,\mathrm{d}k$
(Section 3.3, eq. (19); Appendix A, eq. (26)).
Note: the first display line of eq. (19) / eq. (26) in `ex_article.tex` omits $\frac{d}{dk_\ell}$,
which immediately reappears on the second display line. -/
@[nolint defsWithUnderscore, expose]
noncomputable def spectralHighPassSpectrum (G : ℝ → ℝ) (E : ℝ → ℝ) (kℓ : ℝ) : ℝ :=
  -∫ k in Set.Ioi (0 : ℝ), deriv (fun κ => highPassTransferFn G (k / κ)) kℓ * E k
theorem spectralHighPassSpectrum_def (G : ℝ → ℝ) (E : ℝ → ℝ) (kℓ : ℝ) :
    spectralHighPassSpectrum G E kℓ =
      -∫ k in Set.Ioi (0 : ℝ), deriv (fun κ => highPassTransferFn G (k / κ)) kℓ * E k := rfl
private theorem hasDerivAt_highPassTransferFn_div {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) (k : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (fun u : ℝ => highPassTransferFn G (k / u))
      (deriv (highPassTransferFn G) (k / κ) * (-k / κ ^ 2)) κ := by
  have hdiv : HasDerivAt (fun u : ℝ => k / u) (-k / κ ^ 2) κ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hκ).const_mul k
  exact ((differentiable_of_contDiff_top (contDiff_highPassTransferFn hG heven))
    (k / κ)).hasDerivAt.comp κ hdiv
/-- Uniform bound on $|s\,\frac{d}{ds}|1 - \widehat{G}(s)|^2|$ when the transfer-function
derivative decays at least as $O(s^{-1})$ for large $|s|$. -/
theorem abs_mul_deriv_highPassTransferFn_le {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x)
    (hTailDecay : ∃ (γ C : ℝ), 1 ≤ γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |s * deriv (highPassTransferFn G) s| ≤ M := by
  obtain ⟨B, hB0, hB⟩ := abs_deriv_highPassTransferFn_le hG heven
  obtain ⟨γ, C, hγ, hC⟩ := hTailDecay
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 1 le_rfl)
  have hnonneg : ∀ s ≥ 0, |s * deriv (highPassTransferFn G) s| ≤ max B C := fun s hs => by
    rw [abs_mul, abs_of_nonneg hs]
    rcases le_or_gt 1 s with hs1 | hs1
    · calc s * |deriv (highPassTransferFn G) s| ≤ s * (C * s ^ (-γ)) :=
            mul_le_mul_of_nonneg_left (hC s hs1) hs
        _ = C * (s ^ (1 : ℝ) * s ^ (-γ)) := by rw [Real.rpow_one]; ring
        _ = C * s ^ (1 - γ) := by rw [← Real.rpow_add (by linarith), sub_eq_add_neg]
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)) hC0
        _ ≤ max B C := by rw [mul_one]; exact le_max_right B C
    · exact ((mul_le_mul hs1.le (hB s) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)).trans
        (le_max_left B C)
  refine ⟨max B C, le_trans hB0 (le_max_left _ _), fun s => ?_⟩
  rcases le_or_gt 0 s with hs | hs
  · exact hnonneg s hs
  · have hcomp := ((differentiable_of_contDiff_top (contDiff_highPassTransferFn hG heven))
        (-s)).hasDerivAt.comp s ((hasDerivAt_id s).neg)
    have hcomp' : HasDerivAt (fun t => highPassTransferFn G (-t))
        (-deriv (highPassTransferFn G) (-s)) s := hcomp.congr_deriv (by ring)
    have hcomp'' : HasDerivAt (highPassTransferFn G) (-deriv (highPassTransferFn G) (-s)) s :=
      hcomp'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp [highPassTransferFn, kernelFourier1D_neg_of_even heven])
    have hd_neg : deriv (highPassTransferFn G) s = -deriv (highPassTransferFn G) (-s) :=
      hcomp''.deriv
    simpa [hd_neg, neg_mul, mul_neg, abs_neg] using hnonneg (-s) (by linarith)
/-- Differentiation under the integral sign establishing
$\frac{d}{dk_\ell}\mathcal{E}'(k_\ell) = -\overline{E}'(k_\ell)$ for the continuous-wavenumber
spectral representation across all integrable spectra $E \in L^1(0, \infty)$ (including
$1 < \alpha \le 2$ such as Kolmogorov $\alpha = 5/3$, Section 3.3, eqs. (18)–(19)). -/
theorem hasDerivAt_spectralCumHighPassEnergy {G E : ℝ → ℝ} {kℓ : ℝ}
    (hkℓ : 0 < kℓ) (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x)
    (hTailDecay : ∃ (γ C : ℝ), 1 ≤ γ ∧ ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (hE_int : IntegrableOn E (Set.Ioi 0)) :
    HasDerivAt (spectralCumHighPassEnergy G E) (-spectralHighPassSpectrum G E kℓ) kℓ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  obtain ⟨M, _, hM⟩ := abs_mul_deriv_highPassTransferFn_le hG heven hTailDecay
  let F : ℝ → ℝ → ℝ := fun κ k => highPassTransferFn G (k / κ) * E k
  let F' : ℝ → ℝ → ℝ := fun κ k => deriv (fun u => highPassTransferFn G (k / u)) κ * E k
  have hF_int : ∀ κ : ℝ, Integrable (F κ) μ := fun κ =>
    hE_int.bdd_mul (c := (1 + ∫ x : ℝ, |G x|) ^ 2)
      (((contDiff_highPassTransferFn hG heven).continuous.comp
        (continuous_id.div_const κ)).aestronglyMeasurable) (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (highPassTransferFn_nonneg G (k / κ))]
        exact highPassTransferFn_le_sq hG heven (k / κ))
  have hF'_meas : AEStronglyMeasurable (F' kℓ) μ :=
    (((continuous_deriv_highPassTransferFn hG heven).comp (continuous_id.div_const kℓ)).mul
      (continuous_id.neg.div_const (kℓ ^ 2))).aestronglyMeasurable.mul
      hE_int.aestronglyMeasurable |>.congr (ae_of_all _ fun k => by
        simp only [F', Pi.mul_apply, Pi.neg_apply, Function.comp_apply, id_eq]
        rw [(hasDerivAt_highPassTransferFn_div hG heven k hkℓ.ne').deriv])
  have h_diff : ∀ᵐ k ∂μ, ∀ κ ∈ Set.Ioo (kℓ / 2) (2 * kℓ),
      HasDerivAt (fun u => F u k) (F' κ k) κ := ae_of_all _ fun k κ hκ => by
    have hκ_pos : 0 < κ := lt_trans (half_pos hkℓ) hκ.1; dsimp only [F, F']
    rw [(hasDerivAt_highPassTransferFn_div hG heven k hκ_pos.ne').deriv]
    exact (hasDerivAt_highPassTransferFn_div hG heven k hκ_pos.ne').mul_const (E k)
  have h_bound : ∀ᵐ k ∂μ, ∀ κ ∈ Set.Ioo (kℓ / 2) (2 * kℓ), ‖F' κ k‖ ≤ (2 * M / kℓ) * ‖E k‖ :=
    ae_of_all _ fun k κ hκ => by
      have hκ_pos : 0 < κ := lt_trans (half_pos hkℓ) hκ.1; dsimp only [F']
      rw [(hasDerivAt_highPassTransferFn_div hG heven k hκ_pos.ne').deriv, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, show deriv (highPassTransferFn G) (k / κ) * (-k / κ ^ 2) =
          -(κ⁻¹ * ((k / κ) * deriv (highPassTransferFn G) (k / κ))) by field_simp [hκ_pos.ne'],
        abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
      have hinv : κ⁻¹ ≤ 2 / kℓ := by rw [← one_div, div_le_div_iff₀ hκ_pos hkℓ]; linarith [hκ.1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hinv (hM (k / κ)) (abs_nonneg _)
        (by positivity)) (abs_nonneg _)).trans_eq (by ring)
  have h_res := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun κ => (hF_int κ).aestronglyMeasurable) (hF_int kℓ)
    hF'_meas h_bound (hE_int.norm.const_mul (2 * M / kℓ)) h_diff).2
  dsimp only [spectralCumHighPassEnergy, spectralHighPassSpectrum, μ, F, F'] at h_res ⊢
  rwa [neg_neg]
/-- Corollary: $\overline{E}'(k_\ell) = -\frac{d}{dk_\ell}\mathcal{E}'(k_\ell) =
`spectralHighPassSpectrum G E kℓ` for all $E \in L^1(0, \infty)$. -/
theorem highPassSpectrum_spectralCumHighPassEnergy {G E : ℝ → ℝ} {kℓ : ℝ}
    (hkℓ : 0 < kℓ) (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x)
    (hTailDecay : ∃ (γ C : ℝ), 1 ≤ γ ∧ ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (hE_int : IntegrableOn E (Set.Ioi 0)) :
    highPassSpectrum (spectralCumHighPassEnergy G E) kℓ = spectralHighPassSpectrum G E kℓ := by
  rw [highPassSpectrum_def,
    (hasDerivAt_spectralCumHighPassEnergy hkℓ hG heven hTailDecay hE_int).deriv, neg_neg]
/-! #### Periodic Torus Low-Pass and High-Pass Fourier Multiplier Identity -/

/-- One-dimensional low-pass filter on $f : \mathbb{R} \to \mathbb{C}$:
$\overline{f}_\ell(x) = \int_{-\infty}^\infty G_\ell(x - r)\,f(r)\,\mathrm{d}r$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def lowPassFilter1DComplex (G : ℝ → ℝ) (ℓ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ r : ℝ, (dilatedKernel1D G ℓ (x - r) : ℂ) * f r

private lemma unitAddCircle_add_one (t : ℝ) :
    ((t + 1 : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  rw [QuotientAddGroup.mk_add, AddCircle.coe_period (1 : ℝ), add_zero]
theorem lowPassFilter1DComplex_periodic_lift (G : ℝ → ℝ) (ℓ : ℝ)
    (u : C(UnitAddTorus (Fin 1), ℂ)) :
    Function.Periodic
      (fun x : ℝ => lowPassFilter1DComplex G ℓ (fun t => u (fun _ => (t : UnitAddCircle))) x)
      1 := by
  intro x; dsimp only [lowPassFilter1DComplex]
  refine (integral_add_right_eq_self (μ := volume) (fun r : ℝ =>
    (dilatedKernel1D G ℓ (x + 1 - r) : ℂ) * u (fun _ : Fin 1 => (r : UnitAddCircle))) 1).symm.trans
    (integral_congr_ae (ae_of_all _ fun r => ?_))
  dsimp only; simp [show x + 1 - (r + 1) = x - r by ring, unitAddCircle_add_one r]
/-- Low-pass filtered field $\overline{u}_\ell$ on `UnitAddTorus (Fin 1)` ($L = 1$). -/
@[nolint defsWithUnderscore, expose]
noncomputable def torusLowPassFilter1D (G : ℝ → ℝ) (ℓ : ℝ)
    (u : C(UnitAddTorus (Fin 1), ℂ)) (y : UnitAddTorus (Fin 1)) : ℂ :=
  Function.Periodic.lift
    (f := fun x : ℝ => lowPassFilter1DComplex G ℓ (fun t => u (fun _ => (t : UnitAddCircle))) x)
    (lowPassFilter1DComplex_periodic_lift G ℓ u) (y 0)
/-- High-pass (subscale) residual $u'_\ell = u - \overline{u}_\ell$ on `UnitAddTorus (Fin 1)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def torusHighPassFilter1D (G : ℝ → ℝ) (ℓ : ℝ)
    (u : C(UnitAddTorus (Fin 1), ℂ)) (y : UnitAddTorus (Fin 1)) : ℂ :=
  u y - torusLowPassFilter1D G ℓ u y
private lemma torusLowPassFilter1D_coe_eq (G : ℝ → ℝ) (ℓ : ℝ)
    (u : C(UnitAddTorus (Fin 1), ℂ)) (x : ℝ) :
    torusLowPassFilter1D G ℓ u (fun _ : Fin 1 => (x : UnitAddCircle)) =
      ∫ y : ℝ, (dilatedKernel1D G ℓ y : ℂ) *
        u (fun _ : Fin 1 => ((x - y : ℝ) : UnitAddCircle)) := by
  dsimp only [torusLowPassFilter1D]; rw [Function.Periodic.lift_coe]
  dsimp only [lowPassFilter1DComplex]
  simpa [sub_sub_self] using integral_sub_left_eq_self (μ := volume) (fun y : ℝ =>
    (dilatedKernel1D G ℓ y : ℂ) * u (fun _ : Fin 1 => ((x - y : ℝ) : UnitAddCircle))) x
private lemma norm_cexp_neg_two_pi_I_mul (m : ℤ) (x : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show -2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) =
    ((-2 * Real.pi * m * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private lemma mFourierCoeff_fin1_eq_intervalIntegral (f : UnitAddTorus (Fin 1) → ℂ) (m : ℤ) :
    UnitAddTorus.mFourierCoeff f ![m] =
      ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * m * x) *
        f (fun _ => (x : UnitAddCircle)) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral f ![m] (fun _ => 0),
    intervalIntegral.integral_of_le zero_le_one]; simp only [zero_add]
  let g : ℝ → ℂ := fun x =>
    Complex.exp (-2 * Real.pi * Complex.I * m * x) * f (fun _ => (x : UnitAddCircle))
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioc (0 : ℝ) 1 =
      {x : Fin 1 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by ext x; simp [MeasurableEquiv.funUnique]
  rw [← (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g (Set.Ioc 0 1), hpre]
  refine setIntegral_congr_fun
    (hpre ▸ measurableSet_Ioc.preimage (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable)
    fun x _ => ?_
  have hpi : (fun i : Fin 1 => ((x i : ℝ) : UnitAddCircle)) =
      fun _ : Fin 1 => ((x 0 : ℝ) : UnitAddCircle) := by ext i; rw [Subsingleton.elim i 0]
  simp only [g, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, hpi, smul_eq_mul,
    UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton, Pi.neg_apply, Matrix.cons_val_zero, fourier_coe_apply]
  push_cast; ring_nf
theorem continuous_torusLowPassFilter1D_lift {G : ℝ → ℝ} (hG : Integrable G volume)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u : C(UnitAddTorus (Fin 1), ℂ)) :
    Continuous
      (fun x : ℝ => torusLowPassFilter1D G ℓ u (fun _ : Fin 1 => (x : UnitAddCircle))) := by
  let uL : ℝ → ℂ := fun x => u (fun _ : Fin 1 => (x : UnitAddCircle))
  have huL_cont : Continuous uL :=
    u.continuous.comp (continuous_pi fun _ => AddCircle.continuous_mk' 1)
  have hdil_int : Integrable (dilatedKernel1D G ℓ) volume := (hG.comp_div hℓ.ne').const_mul ℓ⁻¹
  simp_rw [torusLowPassFilter1D_coe_eq]; rw [continuous_iff_continuousAt]; intro x₀
  refine continuousAt_of_dominated (bound := fun y : ℝ => ‖u‖ * |dilatedKernel1D G ℓ y|)
    (Eventually.of_forall fun _ => (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hdil_int.aestronglyMeasurable).mul
      (huL_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm _) (abs_nonneg _))
    (hdil_int.norm.const_mul ‖u‖)
    (ae_of_all _ fun y => (continuous_const.mul
      (huL_cont.comp (continuous_id.sub continuous_const))).continuousAt)
/-- **Periodic low-pass Fourier multiplier identity**: for a continuous periodic field
$u \in C(\mathbb{T}^1, \mathbb{C})$ on the unit-period torus ($L = 1$) and filtering scale
$\ell > 0$ ($k_\ell = 1/\ell$), the $m$-th Fourier coefficient of $\overline{u}_\ell$ is
$\widehat{\overline{u}_\ell}(m) = \widehat{G}\!\left(\frac{2\pi m}{k_\ell}\right) \hat{u}(m)$. -/
theorem mFourierCoeff_torusLowPassFilter1D {G : ℝ → ℝ} (hG : Integrable G volume)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u : C(UnitAddTorus (Fin 1), ℂ)) (m : ℤ) :
    UnitAddTorus.mFourierCoeff (torusLowPassFilter1D G ℓ u) ![m] =
      kernelFourier1D G (2 * Real.pi * m / filteringWavenumber 1 ℓ) *
        UnitAddTorus.mFourierCoeff u ![m] := by
  let uL : ℝ → ℂ := fun t => u (fun _ : Fin 1 => (t : UnitAddCircle))
  let e : ℝ → ℂ := fun t => Complex.exp (-2 * Real.pi * Complex.I * m * t)
  have huL_cont : Continuous uL :=
    u.continuous.comp (continuous_pi fun _ => AddCircle.continuous_mk' 1)
  have hdil_int : Integrable (dilatedKernel1D G ℓ) volume := (hG.comp_div hℓ.ne').const_mul ℓ⁻¹
  have he_add : ∀ a b : ℝ, e (a + b) = e a * e b := fun a b => by
    dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hper : Function.Periodic (fun t : ℝ => e t * uL t) 1 := fun t => by
    have h1 : e 1 = 1 := by
      dsimp only [e]; rw [show -2 * Real.pi * Complex.I * (m : ℂ) * (1 : ℝ) =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    dsimp only [uL]; rw [unitAddCircle_add_one t, he_add, h1, mul_one]
  rw [mFourierCoeff_fin1_eq_intervalIntegral, mFourierCoeff_fin1_eq_intervalIntegral]
  simp_rw [torusLowPassFilter1D_coe_eq, intervalIntegral.integral_of_le zero_le_one]
  let H : ℝ × ℝ → ℂ := fun p => e p.1 * ((dilatedKernel1D G ℓ p.2 : ℂ) * uL (p.1 - p.2))
  have hH_meas : AEStronglyMeasurable H ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
    have h1 : Continuous (fun p : ℝ × ℝ => e p.1 * uL (p.1 - p.2)) :=
      (Complex.continuous_exp.comp ((continuous_const (y := -2 * Real.pi * Complex.I * (m : ℂ))).mul
        (Complex.continuous_ofReal.comp continuous_fst))).mul
        (huL_cont.comp (continuous_fst.sub continuous_snd))
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => (dilatedKernel1D G ℓ p.2 : ℂ))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hdil_int.aestronglyMeasurable).comp_snd
    exact (h1.aestronglyMeasurable.mul h2).congr
      (ae_of_all _ fun p => by simp only [Pi.mul_apply, H]; ring)
  have hH_int : Integrable H ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) :=
    (Integrable.comp_snd (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (hdil_int.norm.const_mul ‖u‖)).mono' hH_meas (ae_of_all _ fun p => by
        dsimp only [H, uL, e]; rw [norm_mul, norm_cexp_neg_two_pi_I_mul, one_mul, norm_mul,
          Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm _) (norm_nonneg _))
  rw [setIntegral_congr_fun measurableSet_Ioc
        (fun x _ => by dsimp only [H]; rw [integral_const_mul] :
          ∀ x ∈ Set.Ioc (0 : ℝ) 1, e x *
            ∫ y : ℝ, (dilatedKernel1D G ℓ y : ℂ) * uL (x - y) = ∫ y : ℝ, H (x, y)),
    MeasureTheory.integral_integral_swap hH_int]
  simp_rw [show ∀ y : ℝ, (∫ x in Set.Ioc (0 : ℝ) 1, H (x, y)) =
        ((dilatedKernel1D G ℓ y : ℂ) * e y) * ∫ x in Set.Ioc (0 : ℝ) 1, e x * uL x by
      intro y; simp_rw [show ∀ x : ℝ, H (x, y) =
          ((dilatedKernel1D G ℓ y : ℂ) * e y) * (e (x - y) * uL (x - y)) from fun x => by
            dsimp only [H]; rw [show e x = e y * e (x - y) by
              rw [← he_add]; congr 1; ring]; ring, integral_const_mul]
      congr 1; rw [← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_right (fun t => e t * uL t) y]
      simpa [sub_eq_add_neg, add_comm] using (hper.intervalIntegral_add_eq 0 (-y)).symm,
    integral_mul_const]; congr 1
  have hℓC : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
  have hcomp := Measure.integral_comp_mul_left (fun y : ℝ => (dilatedKernel1D G ℓ y : ℂ) * e y) ℓ
  rw [Complex.real_smul, abs_inv, abs_of_pos hℓ, Complex.ofReal_inv,
    eq_inv_mul_iff_mul_eq₀ hℓC] at hcomp
  rw [← hcomp, ← integral_const_mul, kernelFourier1D_def]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [dilatedKernel1D_def, filteringWavenumber_def, mul_div_cancel_left₀ z hℓ.ne',
    Complex.ofReal_mul, Complex.ofReal_inv, e]
  rw [show -2 * Real.pi * Complex.I * (m : ℂ) * ((ℓ : ℂ) * (z : ℂ)) =
    -Complex.I * ((2 * Real.pi * (m : ℝ) / (1 / ℓ) : ℝ) : ℂ) * (z : ℂ) by
      push_cast; field_simp [hℓC], ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hℓC, one_mul]
/-- **Periodic high-pass Fourier multiplier identity**: for $u \in C(\mathbb{T}^1, \mathbb{C})$ and
$\ell > 0$ ($k_\ell = 1/\ell$), the $m$-th Fourier coefficient of $u'_\ell = u - \overline{u}_\ell$
is $\widehat{u'_\ell}(m) = (1 - \widehat{G}(2\pi m / k_\ell))\,\hat{u}(m)$, connecting the
physical-space high-pass filter directly to the Fourier multiplier $1 - \widehat{G}(k / k_\ell)$
(Section 3.3, eq. (19)). -/
theorem mFourierCoeff_torusHighPassFilter1D {G : ℝ → ℝ} (hG : Integrable G volume)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u : C(UnitAddTorus (Fin 1), ℂ)) (m : ℤ) :
    UnitAddTorus.mFourierCoeff (torusHighPassFilter1D G ℓ u) ![m] =
      (1 - kernelFourier1D G (2 * Real.pi * m / filteringWavenumber 1 ℓ)) *
        UnitAddTorus.mFourierCoeff u ![m] := by
  let e : ℝ → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * m * x)
  let uL : ℝ → ℂ := fun x => u (fun _ => (x : UnitAddCircle))
  let fL : ℝ → ℂ := fun x => torusLowPassFilter1D G ℓ u (fun _ => (x : UnitAddCircle))
  have hi : ∀ f : ℝ → ℂ, Continuous f → IntegrableOn (fun x => e x * f x) (Set.Ioc 0 1) :=
    fun f hf => ((Continuous.mul (by fun_prop) hf).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hsub : (∫ x in Set.Ioc (0 : ℝ) 1, e x * uL x - e x * fL x) =
      (∫ x in Set.Ioc (0 : ℝ) 1, e x * uL x) - ∫ x in Set.Ioc (0 : ℝ) 1, e x * fL x :=
    integral_sub (hi uL (u.continuous.comp (continuous_pi fun _ => AddCircle.continuous_mk' 1)))
      (hi fL (continuous_torusLowPassFilter1D_lift hG hℓ u))
  rw [mFourierCoeff_fin1_eq_intervalIntegral, mFourierCoeff_fin1_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc (fun (x : ℝ) _ =>
      show e x * torusHighPassFilter1D G ℓ u (fun _ => (x : UnitAddCircle)) =
        e x * uL x - e x * fL x by simp only [torusHighPassFilter1D, mul_sub, e, uL, fL]),
    hsub, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← mFourierCoeff_fin1_eq_intervalIntegral, ← mFourierCoeff_fin1_eq_intervalIntegral,
    mFourierCoeff_torusLowPassFilter1D hG hℓ u m]; ring

end ContinuousRepresentation

/-! ### Low/High Wavenumber Split and Term I Scaling (Appendix A, eqs. 26–27) -/

section TermIScaling

private lemma integrableOn_Ioc_rpow_of_lt_aux {r a b : ℝ} (hr : -1 < r) (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioc a b) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (intervalIntegral.intervalIntegrable_rpow' hr)
private lemma measurable_rpow_of_pos {s : Set ℝ} (hs : MeasurableSet s)
    (hpos : ∀ x ∈ s, 0 < x) (r : ℝ) :
    AEStronglyMeasurable (fun x : ℝ => x ^ r) (volume.restrict s) :=
  ContinuousOn.aestronglyMeasurable
    (fun x hx => (Real.continuousAt_rpow_const x r (Or.inl (hpos x hx).ne')).continuousWithinAt) hs
private lemma continuousOn_mul_rpow_Icc {f : ℝ → ℝ} {a b r : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Set.Icc a b)) : ContinuousOn (fun s => f s * s ^ r) (Set.Icc a b) :=
  hf.mul fun s hs => (Real.continuousAt_rpow_const s r
    (Or.inl (lt_of_lt_of_le ha hs.1).ne')).continuousWithinAt
private lemma integrableOn_Ioc_mul_rpow_of_le {f : ℝ → ℝ} (hf : Continuous f)
    {C r1 r2 : ℝ} (hr : -1 < r1 + r2) (hb : ∀ s ∈ Set.Ioc (0 : ℝ) 1, |f s| ≤ C * s ^ r1) :
    IntegrableOn (fun s => f s * s ^ r2) (Set.Ioc 0 1) := by
  refine ((integrableOn_Ioc_rpow_of_lt_aux hr zero_le_one).const_mul C).mono'
    (hf.aestronglyMeasurable.mul
      (measurable_rpow_of_pos measurableSet_Ioc (fun _ hs => hs.1) r2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _),
    Real.rpow_add hs.1 r1 r2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb s hs) (Real.rpow_nonneg hs.1.le _)
private lemma integrableOn_Ioi_mul_rpow_of_le {f : ℝ → ℝ} (hf : Continuous f)
    {a C r1 r2 : ℝ} (ha : 0 < a) (hr : r1 + r2 < -1) (hb : ∀ s ∈ Set.Ioi a, |f s| ≤ C * s ^ r1) :
    IntegrableOn (fun s => f s * s ^ r2) (Set.Ioi a) := by
  refine ((integrableOn_Ioi_rpow_of_lt hr ha).const_mul C).mono'
    (hf.aestronglyMeasurable.mul
      (measurable_rpow_of_pos measurableSet_Ioi (fun _ hs => lt_trans ha hs) r2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := lt_trans ha hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _),
    Real.rpow_add hs0 r1 r2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb s hs) (Real.rpow_nonneg hs0.le _)
private lemma exists_bound_phi_and_deriv {G : ℝ → ℝ} (hG : HasRapidDecay1D G) (p : ℕ) (b : ℝ) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ s ∈ Set.Icc (0 : ℝ) b,
      |kernelRemainderPhi G p s| ≤ M₁ ∧ |deriv (kernelRemainderPhi G p) s| ≤ M₂ := by
  have hcd := contDiff_kernelRemainderPhi hG p
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd.continuous.continuousOn (s := Set.Icc (0 : ℝ) b))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_deriv_of_contDiff_top hcd).continuousOn (s := Set.Icc (0 : ℝ) b))
  exact ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, fun s hs =>
    ⟨(hC₁ s hs).trans (le_max_left _ _), (hC₂ s hs).trans (le_max_left _ _)⟩⟩
/-- Low-wavenumber contribution (Term I) over $(0, k_a]$ (Appendix A, eqs. (26)–(27)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def highPassTermI (G : ℝ → ℝ) (E : ℝ → ℝ) (ka kℓ : ℝ) : ℝ :=
  -∫ k in Set.Ioc (0 : ℝ) ka, deriv (fun κ => highPassTransferFn G (k / κ)) kℓ * E k
/-- High-wavenumber contribution (Term II) over $(k_a, \infty)$ (Appendix A, eqs. (26)). -/
@[nolint defsWithUnderscore, expose]
noncomputable def highPassTermII (G : ℝ → ℝ) (E : ℝ → ℝ) (ka kℓ : ℝ) : ℝ :=
  -∫ k in Set.Ioi ka, deriv (fun κ => highPassTransferFn G (k / κ)) kℓ * E k
/-- Exact decomposition $\overline{E}'(k_\ell) = \mathrm{I} + \mathrm{II}$ across $k_a > 0$
(Section 3.3, eq. (19); Appendix A, eq. (26)). -/
theorem spectralHighPassSpectrum_eq_termI_add_termII {G E : ℝ → ℝ} {ka kℓ : ℝ} (hka : 0 < ka)
    (hint : IntegrableOn (fun k => deriv (fun κ => highPassTransferFn G (k / κ)) kℓ * E k)
      (Set.Ioi 0)) :
    spectralHighPassSpectrum G E kℓ = highPassTermI G E ka kℓ + highPassTermII G E ka kℓ := by
  rw [spectralHighPassSpectrum, highPassTermI, highPassTermII, ← Set.Ioc_union_Ioi_eq_Ioi hka.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hka.le))]; ring
/-- Taylor remainder factorization $|1 - \widehat{G}(s)|^2 = s^{2p+2}\,\phi(s)^2$
(Appendix A, eq. (27)). -/
theorem highPassTransferFn_eq_pow_mul_phi_sq {G : ℝ → ℝ} {p : ℕ}
    (hG : IsPthOrderKernel G p) (s : ℝ) :
    highPassTransferFn G s = s ^ (2 * p + 2) * (kernelRemainderPhi G p s) ^ 2 := by
  rw [highPassTransferFn_eq_sq hG.rapidDecay hG.even s,
    kernelFourier1D_re_eq_one_add_pow_mul_phi hG s,
    show 2 * p + 2 = (p + 1) * 2 by omega, pow_mul]; ring
/-- Derivative $\frac{d}{ds}|1 - \widehat{G}(s)|^2 = (2p+2)\,s^{2p+1}\,\phi(s)^2 +
2\,s^{2p+2}\,\phi(s)\,\phi'(s)$ for a $p$-th order kernel. -/
theorem deriv_highPassTransferFn_eq_phi {G : ℝ → ℝ} {p : ℕ} (hG : IsPthOrderKernel G p) (s : ℝ) :
    deriv (highPassTransferFn G) s =
      (2 * (p : ℝ) + 2) * s ^ (2 * p + 1) * (kernelRemainderPhi G p s) ^ 2 +
        2 * s ^ (2 * p + 2) * kernelRemainderPhi G p s * deriv (kernelRemainderPhi G p) s := by
  let φ : ℝ → ℝ := kernelRemainderPhi G p; have hφ_cd := contDiff_kernelRemainderPhi hG.rapidDecay p
  rw [show highPassTransferFn G = fun t : ℝ => t ^ (2 * p + 2) * (φ t) ^ 2 from
    funext (highPassTransferFn_eq_pow_mul_phi_sq hG)]
  have hmul := (by simpa using (hasDerivAt_id s).fun_pow (2 * p + 2) :
      HasDerivAt (fun t : ℝ => t ^ (2 * p + 2)) (((2 * p + 2 : ℕ) : ℝ) * s ^ (2 * p + 1)) s).mul
    (by simpa [Nat.cast_ofNat] using ((differentiable_of_contDiff_top hφ_cd) s).hasDerivAt.fun_pow 2
      : HasDerivAt (fun t : ℝ => (φ t) ^ 2) (2 * φ s * deriv φ s) s)
  change HasDerivAt (fun t : ℝ => t ^ (2 * p + 2) * (φ t) ^ 2) _ s at hmul
  rw [hmul.deriv]; push_cast; ring
/-- Exact derivative decomposition of $-\frac{d}{dk_\ell}|1 - \widehat{G}(k/k_\ell)|^2$ into the
leading $\mathrm{I}_a$ and subleading $\mathrm{I}_b$ integrands (Appendix A, eq. (27)):
$$-\frac{d}{dk_\ell}\left[\left(\frac{k}{k_\ell}\right)^{2p+2}\phi^2\!\left(\frac{k}{k_\ell}\right)
\right] = \frac{(2p+2)\,k^{2p+2}\,\phi^2(k/k_\ell)}{k_\ell^{2p+3}} +
\frac{2\,k^{2p+3}\,\phi(k/k_\ell)\,\phi'(k/k_\ell)}{k_\ell^{2p+4}}.$$ -/
theorem neg_deriv_highPassTransferFn_div_eq_termIa_add_termIb
    {G : ℝ → ℝ} {p : ℕ} (hG : IsPthOrderKernel G p) (k : ℝ) {kℓ : ℝ} (hkℓ : kℓ ≠ 0) :
    -deriv (fun κ => highPassTransferFn G (k / κ)) kℓ =
      (2 * (p : ℝ) + 2) * k ^ (2 * p + 2) * (kernelRemainderPhi G p (k / kℓ)) ^ 2 /
        kℓ ^ (2 * p + 3) +
      2 * k ^ (2 * p + 3) * kernelRemainderPhi G p (k / kℓ) *
        deriv (kernelRemainderPhi G p) (k / kℓ) / kℓ ^ (2 * p + 4) := by
  rw [(hasDerivAt_highPassTransferFn_div hG.rapidDecay hG.even k hkℓ).deriv,
    deriv_highPassTransferFn_eq_phi hG (k / kℓ), div_pow, div_pow,
    show 2 * p + 3 = (2 * p + 1) + 2 by omega, show 2 * p + 4 = (2 * p + 2) + 2 by omega,
    pow_add, pow_add]; field_simp [hkℓ]; ring
/-- **Term I asymptotic scaling** (Appendix A, eq. (27)): for any
even $p$-th order kernel $G$, transition wavenumber $k_a > 0$, and $E \in L^1(0, k_a]$,
$$\lim_{k_\ell \to \infty} k_\ell^{2p+3}\,\mathrm{I}(k_\ell) =
(2p + 2)\,\phi(0)^2 \int_0^{k_a} k^{2p+2} E(k)\,\mathrm{d}k.$$ -/
theorem tendsto_highPassTermI_mul_rpow {G E : ℝ → ℝ} {p : ℕ} (hG : IsPthOrderKernel G p)
    {ka : ℝ} (hka : 0 < ka) (hE : IntegrableOn E (Set.Ioc 0 ka)) :
    Tendsto (fun kℓ => kℓ ^ (2 * (p : ℝ) + 3) * highPassTermI G E ka kℓ) atTop
      (nhds ((2 * (p : ℝ) + 2) * (kernelRemainderPhi G p 0) ^ 2 *
        ∫ k in Set.Ioc (0 : ℝ) ka, k ^ (2 * p + 2) * E k)) := by
  let φ : ℝ → ℝ := kernelRemainderPhi G p; have hφ_cd := contDiff_kernelRemainderPhi hG.rapidDecay p
  obtain ⟨M₁', M₂', _, _, hM⟩ := exists_bound_phi_and_deriv hG.rapidDecay p ka
  let C_dom : ℝ :=
    (2 * (p : ℝ) + 2) * ka ^ (2 * p + 2) * M₁' ^ 2 + 2 * ka ^ (2 * p + 3) * M₁' * M₂'
  have h_eq : (fun kℓ => kℓ ^ (2 * (p : ℝ) + 3) * highPassTermI G E ka kℓ) =ᶠ[atTop]
      (fun kℓ => ∫ k in Set.Ioc (0 : ℝ) ka,
        ((2 * (p : ℝ) + 2) * k ^ (2 * p + 2) * (φ (k / kℓ)) ^ 2 +
          2 * k ^ (2 * p + 3) * φ (k / kℓ) * deriv φ (k / kℓ) * kℓ⁻¹) * E k) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with kℓ (hkℓ1 : 1 ≤ kℓ)
    have hkℓ : 0 < kℓ := lt_of_lt_of_le zero_lt_one hkℓ1
    rw [highPassTermI, show (2 * (p : ℝ) + 3) = ((2 * p + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, mul_neg, ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun k _ => ?_
    rw [show -(kℓ ^ (2 * p + 3) * (deriv (fun κ => highPassTransferFn G (k / κ)) kℓ * E k)) =
        (kℓ ^ (2 * p + 3) * (-deriv (fun κ => highPassTransferFn G (k / κ)) kℓ)) * E k by ring,
      neg_deriv_highPassTransferFn_div_eq_termIa_add_termIb hG k hkℓ.ne', pow_succ kℓ (2 * p + 3)]
    dsimp only [φ] at *; congr 1; field_simp [hkℓ.ne']
  refine Tendsto.congr' h_eq.symm ?_
  rw [show ((2 * (p : ℝ) + 2) * (φ 0) ^ 2 * ∫ k in Set.Ioc (0 : ℝ) ka, k ^ (2 * p + 2) * E k) =
      ∫ k in Set.Ioc (0 : ℝ) ka, (2 * (p : ℝ) + 2) * k ^ (2 * p + 2) * (φ 0) ^ 2 * E k by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioc fun k _ => by ring]
  refine tendsto_integral_filter_of_dominated_convergence (fun k => C_dom * ‖E k‖)
    (Eventually.of_forall fun kℓ => ?_) ?_ (hE.norm.const_mul C_dom) ?_
  · have h1 := hφ_cd.continuous.comp (continuous_id.div_const kℓ)
    have h2 := (continuous_deriv_of_contDiff_top hφ_cd).comp (continuous_id.div_const kℓ)
    exact (by fun_prop : Continuous fun k : ℝ =>
      (2 * (p : ℝ) + 2) * k ^ (2 * p + 2) * (φ (k / kℓ)) ^ 2 +
        2 * k ^ (2 * p + 3) * φ (k / kℓ) * deriv φ (k / kℓ) * kℓ⁻¹).aestronglyMeasurable.mul
      hE.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with kℓ (hkℓ1 : 1 ≤ kℓ)
    have hkℓ : 0 < kℓ := lt_of_lt_of_le zero_lt_one hkℓ1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k ⟨hk0, hk_ka⟩
    obtain ⟨hφ_b, hdφ_b⟩ :=
      hM (k / kℓ) ⟨div_nonneg hk0.le hkℓ.le, (div_le_iff₀ hkℓ).mpr (by nlinarith)⟩
    have hinv_b : |kℓ⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr hkℓ)]; exact inv_le_one_of_one_le₀ hkℓ1
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (by dsimp only [C_dom]))) (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_pow, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ) + 2), abs_of_pos hk0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0.le hk_ka _)
        (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hφ_b 2) (pow_nonneg (abs_nonneg _) 2)
        (by positivity)
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos hk0]
      exact ((mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hk0.le hk_ka _) two_pos.le) hφ_b (abs_nonneg _) (by positivity))
        hdφ_b (abs_nonneg _) (by positivity)) hinv_b (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with k _
    have hdiv_lim : Tendsto (fun kℓ : ℝ => k / kℓ) atTop (nhds (0 : ℝ)) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := k)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hsum := (((((hφ_cd.continuous.tendsto (0 : ℝ)).comp hdiv_lim).pow 2).const_mul
      ((2 * (p : ℝ) + 2) * k ^ (2 * p + 2))).add
      (((((hφ_cd.continuous.tendsto (0 : ℝ)).comp hdiv_lim).const_mul (2 * k ^ (2 * p + 3))).mul
        (((continuous_deriv_of_contDiff_top hφ_cd).tendsto (0 : ℝ)).comp hdiv_lim)).mul
        (tendsto_inv_atTop_zero (𝕜 := ℝ)))).mul_const (E k)
    rw [deriv_kernelRemainderPhi_zero hG] at hsum; simpa [mul_assoc] using hsum
end TermIScaling
/-! ### Term II Rescaling and Asymptotic Scaling Regimes (Appendix A, eq. 26) -/
section TermIIScaling
private lemma mul_rpow_neg_eq_rpow_one_sub {k α : ℝ} (hk : 0 < k) : k * k ^ (-α) = k ^ (1 - α) := by
  nth_rw 1 [← Real.rpow_one k]; rw [← Real.rpow_add hk, sub_eq_add_neg]
private lemma tendsto_setIntegral_Ioi_of_tendsto_zero {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi (0 : ℝ)))
    {c : ι → ℝ} (hc_pos : ∀ᶠ t in l, 0 < c t) (hc_lim : Tendsto c l (nhds 0)) :
    Tendsto (fun t => ∫ s in Set.Ioi (c t), g s) l (nhds (∫ s in Set.Ioi (0 : ℝ), g s)) := by
  have heq : (fun t => ∫ s in Set.Ioi (0 : ℝ), (Set.Ioi (c t)).indicator g s) =ᶠ[l]
      (fun t => ∫ s in Set.Ioi (c t), g s) := by
    filter_upwards [hc_pos] with t ht
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ht.le)]
  refine Tendsto.congr' heq ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖g s‖)
    (Eventually.of_forall fun t => hg.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun _ => ae_of_all _ fun s => norm_indicator_le_norm_self g s) hg.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc_lim (Iio_mem_nhds hs)] with t (ht : c t < s)
  exact (Set.indicator_of_mem (a := s) (s := Set.Ioi (c t)) ht g).symm
private lemma deriv_highPassTransferFn_div_mul_tail {G : ℝ → ℝ} (hG : HasRapidDecay1D G)
    (heven : ∀ x, G (-x) = G x) {k kℓ C₀ α : ℝ} (hk : 0 < k) (hkℓ : 0 < kℓ) :
    deriv (fun κ => highPassTransferFn G (k / κ)) kℓ * (C₀ * k ^ (-α)) =
      -(C₀ * kℓ ^ (-2 : ℝ)) * (deriv (highPassTransferFn G) (k / kℓ) * k ^ (1 - α)) := by
  rw [(hasDerivAt_highPassTransferFn_div hG heven k hkℓ.ne').deriv,
    show kℓ ^ (-2 : ℝ) = (kℓ ^ 2)⁻¹ by rw [Real.rpow_neg hkℓ.le, Real.rpow_two],
    show deriv (highPassTransferFn G) (k / kℓ) * (-k / kℓ ^ 2) * (C₀ * k ^ (-α)) =
      -(C₀ * (kℓ ^ 2)⁻¹) * (deriv (highPassTransferFn G) (k / kℓ) * (k * k ^ (-α))) by ring,
    mul_rpow_neg_eq_rpow_one_sub hk]
/-- **Term II dimensionless rescaling** (Appendix A): when $E(k) = C_0 k^{-\alpha}$
for $k > k_a > 0$, substituting $s = k / k_\ell$ yields
$\mathrm{II}(k_\ell) = C_0\,k_\ell^{-\alpha} \int_{k_a / k_\ell}^\infty
\frac{d}{ds}|1 - \widehat{G}(s)|^2 s^{1 - \alpha}\,\mathrm{d}s$. -/
theorem highPassTermII_eq_rescale {G E : ℝ → ℝ} {ka kℓ C₀ α : ℝ} (hka : 0 < ka) (hkℓ : 0 < kℓ)
    (hG : HasRapidDecay1D G) (heven : ∀ x, G (-x) = G x)
    (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    highPassTermII G E ka kℓ =
      C₀ * kℓ ^ (-α) * ∫ s in Set.Ioi (ka / kℓ), deriv (highPassTransferFn G) s * s ^ (1 - α) := by
  rw [highPassTermII, setIntegral_congr_fun measurableSet_Ioi (fun k (hk : ka < k) => by
      rw [hE_tail k hk, deriv_highPassTransferFn_div_mul_tail hG heven (lt_trans hka hk) hkℓ] :
      ∀ k ∈ Set.Ioi ka, deriv (fun κ => highPassTransferFn G (k / κ)) kℓ * E k =
        -(C₀ * kℓ ^ (-2 : ℝ)) * (deriv (highPassTransferFn G) (k / kℓ) * k ^ (1 - α))),
    integral_const_mul (r := -(C₀ * kℓ ^ (-2 : ℝ)))]
  let f_s : ℝ → ℝ := fun s => deriv (highPassTransferFn G) s * s ^ (1 - α)
  have hcomp := (Measure.integral_comp_mul_left (fun k => (Set.Ioi ka).indicator
    (fun k => deriv (highPassTransferFn G) (k / kℓ) * k ^ (1 - α)) k) kℓ).symm
  rw [abs_inv, abs_of_pos hkℓ, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hkℓ.ne'] at hcomp
  have hsub : (∫ k in Set.Ioi ka, deriv (highPassTransferFn G) (k / kℓ) * k ^ (1 - α)) =
      kℓ * (kℓ ^ (1 - α) * ∫ s in Set.Ioi (ka / kℓ), f_s s) := by
    rw [← integral_indicator measurableSet_Ioi, hcomp, ← integral_indicator measurableSet_Ioi,
      ← integral_const_mul (r := kℓ ^ (1 - α)), ← integral_const_mul (r := kℓ), integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : ka / kℓ < s
    · have hk : ka < kℓ * s := by nlinarith [(div_lt_iff₀ hkℓ).mp hs]
      simp only [Set.mem_Ioi, hk, hs, Set.indicator_of_mem, f_s]
      rw [mul_div_cancel_left₀ s hkℓ.ne', Real.mul_rpow hkℓ.le (lt_trans (div_pos hka hkℓ) hs).le]
      ring
    · have hk : ¬ ka < kℓ * s := fun h => hs ((div_lt_iff₀ hkℓ).mpr (by nlinarith))
      simp only [Set.mem_Ioi, hk, hs, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
  rw [hsub,
    show -(-(C₀ * kℓ ^ (-2 : ℝ)) * (kℓ * (kℓ ^ (1 - α) * ∫ s in Set.Ioi (ka / kℓ), f_s s))) =
      C₀ * (kℓ ^ (-2 : ℝ) * (kℓ * kℓ ^ (1 - α))) * ∫ s in Set.Ioi (ka / kℓ), f_s s by ring,
    show kℓ ^ (-2 : ℝ) * (kℓ * kℓ ^ (1 - α)) = kℓ ^ (-α) by
      nth_rw 2 [← Real.rpow_one kℓ]; rw [← Real.rpow_add hkℓ, ← Real.rpow_add hkℓ]; congr 1; ring]
/-- Integrability of $\frac{d}{ds}|1 - \widehat{G}(s)|^2\,s^{1 - \alpha}$ on $(0, \infty)$ for
any even $p$-th order kernel $G$ when $\alpha < 2p + 3$ and the transfer-function derivative
decays faster than $s^{-(2 - \alpha)}$ at infinity (Appendix A). -/
theorem integrableOn_deriv_highPassTransferFn_mul_rpow {G : ℝ → ℝ} {p : ℕ} {α : ℝ}
    (hG : IsPthOrderKernel G p) (hα : α < (2 * (p : ℝ) + 3 : ℝ))
    (hTailDecay : ∃ (γ C : ℝ), 2 - α < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ)) :
    IntegrableOn (fun s : ℝ => deriv (highPassTransferFn G) s * s ^ (1 - α)) (Set.Ioi (0 : ℝ)) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · let φ : ℝ → ℝ := kernelRemainderPhi G p
    obtain ⟨M₁', M₂', _, _, hM⟩ := exists_bound_phi_and_deriv hG.rapidDecay p 1
    let C₀ : ℝ := (2 * (p : ℝ) + 2) * M₁' ^ 2 + 2 * M₁' * M₂'
    refine integrableOn_Ioc_mul_rpow_of_le (C := C₀)
      (continuous_deriv_highPassTransferFn hG.rapidDecay hG.even)
      (by push_cast; linarith : -1 < ((2 * p + 1 : ℕ) : ℝ) + (1 - α)) ?_
    intro s ⟨hs0, hs1⟩; obtain ⟨hφ_b, hdφ_b⟩ := hM s ⟨hs0.le, hs1⟩
    have hs_pow : s ^ (2 * p + 2) ≤ s ^ (2 * p + 1) := pow_le_pow_of_le_one hs0.le hs1 (by omega)
    rw [deriv_highPassTransferFn_eq_phi hG s, Real.rpow_natCast]
    refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq
      (show (2 * (p : ℝ) + 2) * s ^ (2 * p + 1) * M₁' ^ 2 + 2 * s ^ (2 * p + 1) * M₁' * M₂' =
        C₀ * s ^ (2 * p + 1) by dsimp only [C₀]; ring))
    · rw [abs_mul, abs_mul, abs_pow, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ) + 2), abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hφ_b 2) (by positivity)
    · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hs0]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs_pow two_pos.le)
        hφ_b (abs_nonneg _) (by positivity)) hdφ_b (abs_nonneg _) (by positivity)
  · obtain ⟨γ, C, _, hC⟩ := hTailDecay
    exact integrableOn_Ioi_mul_rpow_of_le (C := C)
      (continuous_deriv_highPassTransferFn hG.rapidDecay hG.even)
      zero_lt_one (by linarith : -γ + (1 - α) < -1) fun s hs1 => hC s hs1.le
/-- **Term II shallow-spectrum scaling ($\alpha < 2p + 3$)** (Appendix A): when
$E(k) = C_0 k^{-\alpha}$ for $k > k_a > 0$ with $\alpha < 2p + 3$,
$\lim_{k_\ell \to \infty} k_\ell^\alpha\,\mathrm{II}(k_\ell) =
C_0 \int_0^\infty \frac{d}{ds}|1 - \widehat{G}(s)|^2 s^{1 - \alpha}\,\mathrm{d}s$. -/
theorem tendsto_highPassTermII_mul_rpow_shallow {G E : ℝ → ℝ} {p : ℕ} {ka C₀ α : ℝ}
    (hG : IsPthOrderKernel G p)
    (hTailDecay : ∃ (γ C : ℝ), 2 - α < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (hka : 0 < ka) (hα : α < (2 * (p : ℝ) + 3 : ℝ))
    (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ α * highPassTermII G E ka kℓ) atTop
      (nhds (C₀ * ∫ s in Set.Ioi (0 : ℝ), deriv (highPassTransferFn G) s * s ^ (1 - α))) := by
  let f_s : ℝ → ℝ := fun s => deriv (highPassTransferFn G) s * s ^ (1 - α)
  have hf_int := integrableOn_deriv_highPassTransferFn_mul_rpow hG hα hTailDecay
  have h_eq : (fun kℓ => kℓ ^ α * highPassTermII G E ka kℓ) =ᶠ[atTop]
      (fun kℓ => C₀ * ∫ s in Set.Ioi (ka / kℓ), f_s s) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with kℓ (hkℓ : 0 < kℓ)
    rw [highPassTermII_eq_rescale hka hkℓ hG.rapidDecay hG.even hE_tail,
      show kℓ ^ α * (C₀ * kℓ ^ (-α) * ∫ s in Set.Ioi (ka / kℓ), f_s s) =
        C₀ * (kℓ ^ α * kℓ ^ (-α)) * ∫ s in Set.Ioi (ka / kℓ), f_s s by ring,
      ← Real.rpow_add hkℓ, add_neg_cancel, Real.rpow_zero, mul_one]
  refine Tendsto.congr' h_eq.symm ((tendsto_setIntegral_Ioi_of_tendsto_zero hf_int
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ hkℓ; exact div_pos hka hkℓ)
    ((tendsto_const_nhds (x := ka)).div_atTop tendsto_id)).const_mul C₀)
private lemma tendsto_rpow_mul_Ioc_rem_zero {rem_s : ℝ → ℝ} {ka C₀ C_R γ : ℝ}
    (hka : 0 < ka) (hγ_neg : γ < 0) (hC_R : 0 ≤ C_R)
    (hcont : ∀ kℓ : ℝ, ka < kℓ → ContinuousOn rem_s (Set.Icc (ka / kℓ) 1))
    (hrem_bound : ∀ s ∈ Set.Ioc (0 : ℝ) 1, |rem_s s| ≤ C_R * s ^ γ) :
    Tendsto (fun kℓ : ℝ => C₀ * kℓ ^ γ * ∫ s in Set.Ioc (ka / kℓ) 1, rem_s s) atTop (nhds 0) := by
  have hint_le : ∀ kℓ : ℝ, ka < kℓ →
      |∫ s in Set.Ioc (ka / kℓ) 1, rem_s s| ≤ C_R * ∫ s in (ka / kℓ)..1, s ^ γ := fun kℓ hkℓ => by
    have hkℓ_pos : 0 < kℓ := lt_trans hka hkℓ; have hdiv_pos : 0 < ka / kℓ := div_pos hka hkℓ_pos
    rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le ((div_lt_one hkℓ_pos).mpr hkℓ).le,
      ← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      ((hcont kℓ hkℓ).integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
      ((continuousOn_mul_rpow_Icc hdiv_pos continuousOn_const).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) measurableSet_Ioc
      fun s hs => by rw [Real.norm_eq_abs]; exact hrem_bound s ⟨lt_trans hdiv_pos hs.1, hs.2⟩)
  by_cases hγ_m1 : γ = -1
  · refine squeeze_zero_norm' (a := fun kℓ : ℝ =>
      |C₀| * C_R * (Real.log kℓ / kℓ) - |C₀| * C_R * Real.log ka * kℓ⁻¹) (by
        filter_upwards [eventually_gt_atTop (max ka 1)] with kℓ hkℓ
        have hkℓ_ka : ka < kℓ := lt_of_le_of_lt (le_max_left _ _) hkℓ
        have hkℓ_pos : 0 < kℓ := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right _ _) hkℓ)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hkℓ_pos γ)]
        have hl := hint_le kℓ hkℓ_ka; simp_rw [hγ_m1, Real.rpow_neg_one] at hl ⊢
        rw [integral_inv_of_pos (div_pos hka hkℓ_pos) zero_lt_one, one_div, Real.log_inv,
          Real.log_div hka.ne' hkℓ_pos.ne'] at hl
        exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring)) ?_
    simpa using ((by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
        Tendsto (fun kℓ : ℝ => Real.log kℓ / kℓ) atTop (nhds 0)).const_mul (|C₀| * C_R)).sub
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (|C₀| * C_R * Real.log ka))
  · refine squeeze_zero_norm' (a := fun kℓ : ℝ => (|C₀| * C_R / |γ + 1|) * kℓ ^ γ +
      (|C₀| * C_R * ka ^ (γ + 1) / |γ + 1|) * kℓ ^ (-1 : ℝ)) (by
        filter_upwards [eventually_gt_atTop ka] with kℓ hkℓ
        have hkℓ_pos : 0 < kℓ := lt_trans hka hkℓ
        have hdiv_pos : 0 < ka / kℓ := div_pos hka hkℓ_pos
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hkℓ_pos γ)]
        have hl := hint_le kℓ hkℓ
        rw [integral_rpow (Or.inr ⟨fun h0 => hγ_m1 (by linarith), fun h0 => by
          rcases Set.mem_uIcc.mp h0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith⟩), Real.one_rpow] at hl
        have hdiv_bound :
            (1 - (ka / kℓ) ^ (γ + 1)) / (γ + 1) ≤ (1 + (ka / kℓ) ^ (γ + 1)) / |γ + 1| :=
          (le_abs_self _).trans ((abs_div _ _).le.trans (div_le_div_of_nonneg_right
            ((abs_sub _ _).trans_eq (by
              rw [abs_one, abs_of_nonneg (Real.rpow_nonneg hdiv_pos.le _)])) (abs_nonneg _)))
        have hcancel : kℓ ^ γ * ((ka / kℓ) ^ (γ + 1)) = ka ^ (γ + 1) * kℓ ^ (-1 : ℝ) := by
          rw [Real.div_rpow hka.le hkℓ_pos.le,
            show kℓ ^ γ * (ka ^ (γ + 1) / kℓ ^ (γ + 1)) =
              ka ^ (γ + 1) * (kℓ ^ γ * (kℓ ^ (γ + 1))⁻¹) by ring,
            ← Real.rpow_neg hkℓ_pos.le, ← Real.rpow_add hkℓ_pos]; congr 2; ring
        exact (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hdiv_bound hC_R))
          (by positivity)).trans_eq (by
            rw [show |C₀| * kℓ ^ γ * (C_R * ((1 + (ka / kℓ) ^ (γ + 1)) / |γ + 1|)) =
              (|C₀| * C_R / |γ + 1|) * kℓ ^ γ +
                (|C₀| * C_R / |γ + 1|) * (kℓ ^ γ * (ka / kℓ) ^ (γ + 1)) by ring, hcancel]; ring)) ?_
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < -γ)).const_mul (|C₀| * C_R / |γ + 1|)
    have h2 := (tendsto_rpow_neg_atTop zero_lt_one).const_mul (|C₀| * C_R * ka ^ (γ + 1) / |γ + 1|)
    rw [neg_neg, mul_zero] at h1; rw [mul_zero] at h2; simpa using h1.add h2
/-- **Term II steep-spectrum scaling ($\alpha > 2p + 3$)** (Appendix A, eqs. (26), (28)): when
$E(k) = C_0 k^{-\alpha}$ for $k > k_a > 0$ with $\alpha > 2p + 3$, the lower cutoff $k_a / k_\ell$
in $\mathrm{II}(k_\ell)$ generates an additional $O(k_\ell^{-(2p+3)})$ contribution:
$\lim_{k_\ell \to \infty} k_\ell^{2p+3}\,\mathrm{II}(k_\ell) =
C_0\,\frac{2p + 2}{\alpha - (2p + 3)}\,\phi(0)^2\,k_a^{2p + 3 - \alpha}$. -/
theorem tendsto_highPassTermII_mul_rpow_steep {G E : ℝ → ℝ} {p : ℕ} {ka C₀ α : ℝ}
    (hG : IsPthOrderKernel G p) (hka : 0 < ka) (hα : (2 * (p : ℝ) + 3 : ℝ) < α)
    (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ (2 * (p : ℝ) + 3) * highPassTermII G E ka kℓ) atTop
      (nhds (C₀ * ((2 * (p : ℝ) + 2) / (α - (2 * (p : ℝ) + 3))) *
        (kernelRemainderPhi G p 0) ^ 2 * ka ^ ((2 * (p : ℝ) + 3) - α))) := by
  let φ : ℝ → ℝ := kernelRemainderPhi G p; have hφ_cd := contDiff_kernelRemainderPhi hG.rapidDecay p
  let f_s : ℝ → ℝ := fun s => deriv (highPassTransferFn G) s * s ^ (1 - α)
  let lead_s : ℝ → ℝ := fun s => ((2 * (p : ℝ) + 2) * (φ 0) ^ 2) * s ^ ((2 * (p : ℝ) + 2) - α)
  let rem_s : ℝ → ℝ := fun s => f_s s - lead_s s
  obtain ⟨B, _, hB⟩ := abs_deriv_highPassTransferFn_le hG.rapidDecay hG.even
  have hf_tail_int : IntegrableOn f_s (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_mul_rpow_of_le (continuous_deriv_highPassTransferFn hG.rapidDecay hG.even)
      zero_lt_one (by linarith : 0 + (1 - α) < -1) fun s _ => by simpa using hB s
  obtain ⟨M₁', M₂', _, _, hM⟩ := exists_bound_phi_and_deriv hG.rapidDecay p 1
  let C_R : ℝ := (2 * (p : ℝ) + 2) * (2 * M₁' * M₂') + 2 * M₁' * M₂'
  have hrem_bound : ∀ s ∈ Set.Ioc (0 : ℝ) 1, |rem_s s| ≤ C_R * s ^ ((2 * (p : ℝ) + 3) - α) := by
    intro s ⟨hs0, hs1⟩; obtain ⟨hφ_b, hdφ_b⟩ := hM s ⟨hs0.le, hs1⟩
    have hlip : |φ s - φ 0| ≤ M₂' * s := by
      simpa [Real.norm_eq_abs, abs_of_pos hs0] using Convex.norm_image_sub_le_of_norm_deriv_le
        (f := φ) (s := Set.Icc (0 : ℝ) 1) (C := M₂')
        (fun x _ => (differentiable_of_contDiff_top hφ_cd) x) (fun x hx => (hM x hx).2)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨hs0.le, hs1⟩
    have hsq_diff : |(φ s) ^ 2 - (φ 0) ^ 2| ≤ 2 * M₁' * M₂' * s := by
      have h0 := (hM 0 ⟨le_rfl, zero_le_one⟩).1; dsimp only [φ] at hφ_b ⊢
      have hsum_le : |kernelRemainderPhi G p s + kernelRemainderPhi G p 0| ≤ 2 * M₁' :=
        (abs_add_le _ _).trans (by linarith)
      rw [show (kernelRemainderPhi G p s) ^ 2 - (kernelRemainderPhi G p 0) ^ 2 =
        (kernelRemainderPhi G p s + kernelRemainderPhi G p 0) *
          (kernelRemainderPhi G p s - kernelRemainderPhi G p 0) by ring, abs_mul]
      exact (mul_le_mul hsum_le hlip (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hrem_eq : rem_s s = ((2 * (p : ℝ) + 2) * ((φ s) ^ 2 - (φ 0) ^ 2) * s ^ (2 * p + 1) +
        2 * φ s * deriv φ s * s ^ (2 * p + 2)) * s ^ (1 - α) := by
      dsimp only [rem_s, f_s, lead_s]; rw [deriv_highPassTransferFn_eq_phi hG s,
        show s ^ ((2 * (p : ℝ) + 2) - α) = s ^ (2 * p + 1) * s ^ (1 - α) by
          rw [← Real.rpow_natCast s (2 * p + 1), ← Real.rpow_add hs0]; congr 1; push_cast; ring]
      ring
    rw [hrem_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      ← show s ^ ((2 * p + 2 : ℕ) : ℝ) * s ^ (1 - α) = s ^ ((2 * (p : ℝ) + 3) - α) by
        rw [← Real.rpow_add hs0]; congr 1; push_cast; ring, Real.rpow_natCast, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq
      (show (2 * (p : ℝ) + 2) * (2 * M₁' * M₂') * s ^ (2 * p + 2) +
        2 * M₁' * M₂' * s ^ (2 * p + 2) = C_R * s ^ (2 * p + 2) by dsimp only [C_R]; ring)))
      (Real.rpow_nonneg hs0.le _)
    · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ) + 2),
        abs_pow, abs_of_pos hs0]
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_diff (by positivity))
        (pow_nonneg hs0.le _)).trans_eq (by rw [pow_succ]; ring))
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_pow, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hφ_b two_pos.le)
        hdφ_b (abs_nonneg _) (by positivity)) (pow_nonneg hs0.le _)
  let γ : ℝ := (2 * (p : ℝ) + 3) - α; have hγ_neg : γ < 0 := by dsimp only [γ]; linarith
  have h_lead_eq : (fun kℓ : ℝ => (C₀ * ((2 * (p : ℝ) + 2) * (φ 0) ^ 2) / γ) * kℓ ^ γ +
      C₀ * ((2 * (p : ℝ) + 2) / (α - (2 * (p : ℝ) + 3))) * (φ 0) ^ 2 * ka ^ γ) =ᶠ[atTop]
      (fun kℓ : ℝ => C₀ * kℓ ^ γ * ∫ s in Set.Ioc (ka / kℓ) 1, lead_s s) := by
    filter_upwards [eventually_gt_atTop ka] with kℓ (hkℓ : ka < kℓ)
    have hkℓ_pos : 0 < kℓ := lt_trans hka hkℓ
    rw [← intervalIntegral.integral_of_le ((div_lt_one hkℓ_pos).mpr hkℓ).le]; dsimp only [lead_s]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith [hγ_neg],
      fun h0 => by rcases Set.mem_uIcc.mp h0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        linarith [div_pos hka hkℓ_pos]⟩),
      show (2 * (p : ℝ) + 2) - α + 1 = γ by dsimp only [γ]; ring,
      Real.one_rpow, Real.div_rpow hka.le hkℓ_pos.le,
      show C₀ * kℓ ^ γ * (((2 * (p : ℝ) + 2) * (φ 0) ^ 2) * ((1 - ka ^ γ / kℓ ^ γ) / γ)) =
        (C₀ * ((2 * (p : ℝ) + 2) * (φ 0) ^ 2) / γ) * (kℓ ^ γ - kℓ ^ γ * (ka ^ γ / kℓ ^ γ)) by
        ring, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hkℓ_pos γ).ne']
    have hneg_γ : -γ = α - (2 * (p : ℝ) + 3) := by dsimp only [γ]; ring
    have hγ_ne : γ ≠ 0 := hγ_neg.ne; have hng_ne : -γ ≠ 0 := neg_ne_zero.mpr hγ_ne
    rw [← hneg_γ]; field_simp [hγ_ne, hng_ne]; ring
  have h_lead_lim : Tendsto (fun kℓ : ℝ => C₀ * kℓ ^ γ * ∫ s in Set.Ioc (ka / kℓ) 1, lead_s s)
      atTop (nhds (C₀ * ((2 * (p : ℝ) + 2) / (α - (2 * (p : ℝ) + 3))) * (φ 0) ^ 2 * ka ^ γ)) := by
    refine Tendsto.congr' h_lead_eq ?_
    have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < -γ)).const_mul
      (C₀ * ((2 * (p : ℝ) + 2) * (φ 0) ^ 2) / γ)
    rw [neg_neg, mul_zero] at h0; simpa using h0.add_const _
  have h_tot_eq : (fun kℓ : ℝ => (C₀ * kℓ ^ γ * ∫ s in Set.Ioc (ka / kℓ) 1, lead_s s) +
      (C₀ * kℓ ^ γ * ∫ s in Set.Ioc (ka / kℓ) 1, rem_s s) +
      C₀ * kℓ ^ γ * ∫ s in Set.Ioi (1 : ℝ), f_s s) =ᶠ[atTop]
      (fun kℓ => kℓ ^ (2 * (p : ℝ) + 3) * highPassTermII G E ka kℓ) := by
    filter_upwards [eventually_gt_atTop ka] with kℓ (hkℓ : ka < kℓ)
    have hkℓ_pos : 0 < kℓ := lt_trans hka hkℓ; have hdiv_pos : 0 < ka / kℓ := div_pos hka hkℓ_pos
    have hf_ioc_int : IntegrableOn f_s (Set.Ioc (ka / kℓ) 1) :=
      ((continuousOn_mul_rpow_Icc hdiv_pos (continuous_deriv_highPassTransferFn
        hG.rapidDecay hG.even).continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hlead_ioc_int : IntegrableOn lead_s (Set.Ioc (ka / kℓ) 1) :=
      ((continuousOn_mul_rpow_Icc hdiv_pos continuousOn_const).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hsplit : (∫ s in Set.Ioc (ka / kℓ) 1, f_s s) =
        (∫ s in Set.Ioc (ka / kℓ) 1, lead_s s) + (∫ s in Set.Ioc (ka / kℓ) 1, rem_s s) := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun s _ => by dsimp only [rem_s]; ring :
        ∀ s ∈ Set.Ioc (ka / kℓ) 1, f_s s = lead_s s + rem_s s)]
      exact integral_add hlead_ioc_int (hf_ioc_int.sub hlead_ioc_int)
    rw [highPassTermII_eq_rescale hka hkℓ_pos hG.rapidDecay hG.even hE_tail, ← mul_assoc,
      show kℓ ^ (2 * (p : ℝ) + 3) * (C₀ * kℓ ^ (-α)) = C₀ * kℓ ^ γ by
        rw [mul_left_comm, ← Real.rpow_add hkℓ_pos, ← sub_eq_add_neg],
      ← Set.Ioc_union_Ioi_eq_Ioi ((div_lt_one hkℓ_pos).mpr hkℓ).le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf_ioc_int hf_tail_int, hsplit]
    ring
  have h_rem_lim := tendsto_rpow_mul_Ioc_rem_zero (C₀ := C₀) hka hγ_neg (by positivity)
    (fun kℓ hkℓ => (continuousOn_mul_rpow_Icc (div_pos hka (lt_trans hka hkℓ))
      (continuous_deriv_highPassTransferFn hG.rapidDecay hG.even).continuousOn).sub
      (continuousOn_mul_rpow_Icc (div_pos hka (lt_trans hka hkℓ)) continuousOn_const)) hrem_bound
  have h_tail_lim : Tendsto (fun kℓ : ℝ => C₀ * kℓ ^ γ * ∫ s in Set.Ioi (1 : ℝ), f_s s)
      atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < -γ)).const_mul C₀
    rw [neg_neg] at h1; simpa [mul_zero] using h1.mul_const (∫ s in Set.Ioi (1 : ℝ), f_s s)
  refine Tendsto.congr' h_tot_eq ?_; simpa using (h_lead_lim.add h_rem_lim).add h_tail_lim
end TermIIScaling

/-! ### Main Asymptotic Scaling Theorem and $p = 1, 3$ Corollaries (Section 3.3 & Appendix A) -/
section MainScalingTheorem
private lemma rpow_nat_mul_rpow_eq {s : ℝ} (hs : 0 < s) (n : ℕ) (r : ℝ) :
    s ^ n * s ^ r = s ^ ((n : ℝ) + r) := by rw [← Real.rpow_natCast s n, ← Real.rpow_add hs]
private lemma integrableOn_highPassSpectrum_of_tail {G E : ℝ → ℝ} {p : ℕ} {ka kℓ C₀ α : ℝ}
    (hG : IsPthOrderKernel G p) (hka : 0 < ka) (hkℓ : 0 < kℓ)
    (hE_loc : IntegrableOn E (Set.Ioc 0 ka)) (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α))
    (hTail : IntegrableOn (fun s => deriv (highPassTransferFn G) s * s ^ (1 - α))
      (Set.Ioi (ka / kℓ))) :
    IntegrableOn (fun k => deriv (fun κ => highPassTransferFn G (k / κ)) kℓ * E k) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hka.le]; refine IntegrableOn.union ?_ ?_
  · obtain ⟨B, hB0, hB⟩ := abs_deriv_highPassTransferFn_le hG.rapidDecay hG.even
    refine (hE_loc.norm.const_mul (B * ka / kℓ ^ 2)).mono'
      ((((continuous_deriv_highPassTransferFn hG.rapidDecay hG.even).comp
        (continuous_id.div_const kℓ)).mul
        (continuous_id.neg.div_const (kℓ ^ 2))).aestronglyMeasurable.mul
        hE_loc.aestronglyMeasurable |>.congr (ae_of_all _ fun k => by
          simp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply, id_eq]
          rw [(hasDerivAt_highPassTransferFn_div hG.rapidDecay hG.even k hkℓ.ne').deriv])) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k ⟨hk0, hk_ka⟩
    rw [(hasDerivAt_highPassTransferFn_div hG.rapidDecay hG.even k hkℓ.ne').deriv,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos hk0,
      abs_of_pos (sq_pos_of_pos hkℓ), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (hB (k / kℓ))
      (div_le_div_of_nonneg_right hk_ka (sq_nonneg kℓ)) (by positivity) hB0).trans_eq (by ring))
      (abs_nonneg _)
  · have hint_k : IntegrableOn (fun k => deriv (highPassTransferFn G) (k / kℓ) * k ^ (1 - α))
        (Set.Ioi ka) := by
      have hiff := integrableOn_Ioi_comp_mul_left_iff
        (fun k => deriv (highPassTransferFn G) (k / kℓ) * k ^ (1 - α)) (ka / kℓ) hkℓ
      rw [mul_div_cancel₀ ka hkℓ.ne'] at hiff; rw [← hiff]
      refine IntegrableOn.congr_fun (Integrable.const_mul hTail (kℓ ^ (1 - α)))
        (fun s (hs : s ∈ Set.Ioi (ka / kℓ)) => ?_) measurableSet_Ioi
      rw [mul_div_cancel_left₀ s hkℓ.ne', Real.mul_rpow hkℓ.le (lt_trans (div_pos hka hkℓ) hs).le]
      ring
    exact IntegrableOn.congr_fun (Integrable.const_mul hint_k (-(C₀ * kℓ ^ (-2 : ℝ))))
      (fun k (hk : k ∈ Set.Ioi ka) => by
        rw [hE_tail k hk, deriv_highPassTransferFn_div_mul_tail hG.rapidDecay hG.even
          (lt_trans hka hk) hkℓ]) measurableSet_Ioi
private lemma integrableOn_highPassTransferFn_mul_rpow {G : ℝ → ℝ} {p : ℕ} {α : ℝ}
    (hG : IsPthOrderKernel G p) (hα1 : 1 < α) (hα2 : α < (2 * (p : ℝ) + 3 : ℝ)) :
    IntegrableOn (fun s : ℝ => highPassTransferFn G s * s ^ (-α)) (Set.Ioi (0 : ℝ)) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · obtain ⟨M₁', _, _, _, hM⟩ := exists_bound_phi_and_deriv hG.rapidDecay p 1
    refine integrableOn_Ioc_mul_rpow_of_le (C := M₁' ^ 2)
      (contDiff_highPassTransferFn hG.rapidDecay hG.even).continuous
      (by push_cast; linarith : -1 < ((2 * p + 2 : ℕ) : ℝ) + (-α)) fun s ⟨hs0, hs1⟩ => ?_
    have hsq_le : (kernelRemainderPhi G p s) ^ 2 ≤ M₁' ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM s ⟨hs0.le, hs1⟩).1 2
    rw [abs_of_nonneg (highPassTransferFn_nonneg G s), highPassTransferFn_eq_pow_mul_phi_sq hG s,
      Real.rpow_natCast]; nlinarith [pow_nonneg hs0.le (2 * p + 2)]
  · refine integrableOn_Ioi_mul_rpow_of_le (C := (1 + ∫ x : ℝ, |G x|) ^ 2)
      (contDiff_highPassTransferFn hG.rapidDecay hG.even).continuous
      zero_lt_one (by linarith : 0 + (-α) < -1) fun s _ => ?_
    rw [abs_of_nonneg (highPassTransferFn_nonneg G s), Real.rpow_zero, mul_one]
    exact highPassTransferFn_le_sq hG.rapidDecay hG.even s
/-- Integration-by-parts identity for the shallow-spectrum scaling constant when
$1 < \alpha < 2p + 3$:
$\int_0^\infty \frac{d}{ds}|1 - \widehat{G}(s)|^2 s^{1 - \alpha}\,\mathrm{d}s =
(\alpha - 1) \int_0^\infty |1 - \widehat{G}(s)|^2 s^{-\alpha}\,\mathrm{d}s$. -/
theorem integral_deriv_highPassTransferFn_mul_rpow_eq_sub_one_mul
    {G : ℝ → ℝ} {p : ℕ} {α : ℝ} (hG : IsPthOrderKernel G p)
    (hα1 : 1 < α) (hα2 : α < (2 * (p : ℝ) + 3 : ℝ))
    (hTailDecay : ∃ (γ C : ℝ), 2 - α < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ)) :
    (∫ s in Set.Ioi (0 : ℝ), deriv (highPassTransferFn G) s * s ^ (1 - α)) =
      (α - 1) * ∫ s in Set.Ioi (0 : ℝ), highPassTransferFn G s * s ^ (-α) := by
  let f1 : ℝ → ℝ := fun s => deriv (highPassTransferFn G) s * s ^ (1 - α)
  let f2 : ℝ → ℝ := fun s => (1 - α) * (highPassTransferFn G s * s ^ (-α))
  have hf1_int := integrableOn_deriv_highPassTransferFn_mul_rpow hG hα2 hTailDecay
  have hf2_int := (integrableOn_highPassTransferFn_mul_rpow hG hα1 hα2).const_mul (1 - α)
  have hsum_zero : ∫ s in Set.Ioi (0 : ℝ), (f1 s + f2 s) = 0 := by
    have h_val : ∀ a : ℝ, 0 < a →
        ∫ s in Set.Ioi a, (f1 s + f2 s) = -(highPassTransferFn G a * a ^ (1 - α)) := fun a ha => by
      have hd : ∀ x ∈ Set.Ici a,
          HasDerivAt (fun s : ℝ => highPassTransferFn G s * s ^ (1 - α)) (f1 x + f2 x) x :=
        fun x hx => (((differentiable_of_contDiff_top (contDiff_highPassTransferFn hG.rapidDecay
          hG.even)) x).hasDerivAt.mul (Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_lt_of_le ha hx).ne'))).congr_deriv (by
            dsimp only [f1, f2]; rw [show (1 - α) - 1 = -α by ring]; ring)
      have ht_inf :
          Tendsto (fun s : ℝ => highPassTransferFn G s * s ^ (1 - α)) atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun s : ℝ => (1 + ∫ x : ℝ, |G x|) ^ 2 * s ^ (1 - α))
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs0
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (highPassTransferFn_nonneg G s),
                abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
              exact mul_le_mul_of_nonneg_right (highPassTransferFn_le_sq hG.rapidDecay hG.even s)
                (Real.rpow_nonneg hs0.le _)) ?_
        simpa [sub_eq_add_neg, neg_sub] using
          ((tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).const_mul ((1 + ∫ x : ℝ, |G x|) ^ 2))
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd
        ((hf1_int.add hf2_int).mono_set (Set.Ioi_subset_Ioi ha.le)) ht_inf
    have h_tendsto_bdry : Tendsto (fun a : ℝ => -(highPassTransferFn G a * a ^ (1 - α)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      obtain ⟨M₁', _, _, _, hM⟩ := exists_bound_phi_and_deriv hG.rapidDecay p 1
      refine squeeze_zero_norm' (a := fun a : ℝ => M₁' ^ 2 * a ^ ((2 * (p : ℝ) + 3) - α))
        (by filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with a ⟨ha0, ha1⟩
            have hsq_le : (kernelRemainderPhi G p a) ^ 2 ≤ M₁' ^ 2 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM a ⟨ha0.le, ha1.le⟩).1 2
            rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (highPassTransferFn_nonneg G a),
              abs_of_pos (Real.rpow_pos_of_pos ha0 _), highPassTransferFn_eq_pow_mul_phi_sq hG a,
              ← show a ^ (2 * p + 2) * a ^ (1 - α) = a ^ ((2 * (p : ℝ) + 3) - α) by
                rw [rpow_nat_mul_rpow_eq ha0]; congr 1; push_cast; ring]
            have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_le
              (Real.rpow_nonneg ha0.le (1 - α))) (pow_nonneg ha0.le (2 * p + 2))
            linarith) ?_
      have hpos : 0 < (2 * (p : ℝ) + 3) - α := by linarith
      have hlim := ((Real.continuous_rpow_const hpos.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [Real.zero_rpow hpos.ne'] at hlim; simpa using hlim.const_mul (M₁' ^ 2)
    have h_id_lim : Tendsto (fun a : ℝ => a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have : Filter.NeBot (nhdsWithin (0 : ℝ) {x | 0 < x}) := nhdsGT_neBot (0 : ℝ)
    refine tendsto_nhds_unique (Tendsto.congr'
      (by filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a); exact h_val a ha)
      (tendsto_setIntegral_Ioi_of_tendsto_zero (hf1_int.add hf2_int)
        self_mem_nhdsWithin h_id_lim)) h_tendsto_bdry
  rw [integral_add hf1_int hf2_int, integral_const_mul] at hsum_zero; linarith
/-- Strict positivity of the shallow-spectrum scaling constant when $1 < \alpha < 2p + 3$ and
$C_0 > 0$. -/
theorem highPassSpectrum_scaling_shallow_const_pos {G : ℝ → ℝ} {p : ℕ} {C₀ α : ℝ}
    (hG : IsPthOrderKernel G p) (hC₀ : 0 < C₀) (hα1 : 1 < α) (hα2 : α < (2 * (p : ℝ) + 3 : ℝ))
    (hTailDecay : ∃ (γ C : ℝ), 2 - α < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ)) :
    0 < C₀ * ∫ s in Set.Ioi (0 : ℝ), deriv (highPassTransferFn G) s * s ^ (1 - α) := by
  rw [integral_deriv_highPassTransferFn_mul_rpow_eq_sub_one_mul hG hα1 hα2 hTailDecay]
  refine mul_pos hC₀ (mul_pos (by linarith) ?_)
  let φ : ℝ → ℝ := kernelRemainderPhi G p; have hφ0_ne := kernelRemainderPhi_zero_ne_zero hG
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp
    (contDiff_kernelRemainderPhi hG.rapidDecay p).continuous.continuousAt
    (|φ 0| / 2) (half_pos (abs_pos.mpr hφ0_ne))
  let b : ℝ := min (δ / 2) 1; have hb0 : 0 < b := lt_min (half_pos hδ0) zero_lt_one
  have hf2_int := integrableOn_highPassTransferFn_mul_rpow hG hα1 hα2
  refine lt_of_lt_of_le (lt_of_lt_of_le ?_ (setIntegral_mono_on
      ((integrableOn_Ioc_rpow_of_lt_aux (r := (2 * (p : ℝ) + 2) - α) (by linarith) hb0.le).const_mul
        ((φ 0) ^ 2 / 4))
      (hf2_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun s ⟨hs0, _⟩ => ?_))
    (setIntegral_mono_set hf2_int (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      mul_nonneg (highPassTransferFn_nonneg G s) (Real.rpow_nonneg hs.le _))
      (Eventually.of_forall Set.Ioc_subset_Ioi_self))
  · rw [← intervalIntegral.integral_of_le hb0.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < (2 * (p : ℝ) + 2) - α)),
      Real.zero_rpow (by linarith : (2 * (p : ℝ) + 2) - α + 1 ≠ 0), sub_zero]
    exact mul_pos (div_pos (sq_pos_of_ne_zero hφ0_ne) (by norm_num))
      (div_pos (Real.rpow_pos_of_pos hb0 _) (by linarith))
  · have hφs : |φ s - φ 0| < |φ 0| / 2 := by
      simpa [Real.dist_eq, abs_of_pos hs0] using hδ (show dist s 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; linarith [min_le_left (δ / 2) 1])
    have hφ_lower : |φ 0| / 2 ≤ |φ s| := by
      have := abs_sub_abs_le_abs_sub (φ 0) (φ s); rw [abs_sub_comm] at this; linarith
    have hφ_sq : (φ 0) ^ 2 / 4 ≤ (φ s) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ |φ 0| / 2) hφ_lower 2
      rw [div_pow, sq_abs, sq_abs] at h1; linarith
    rw [highPassTransferFn_eq_pow_mul_phi_sq hG s,
      show (2 * (p : ℝ) + 2) - α = ((2 * p + 2 : ℕ) : ℝ) + (-α) by push_cast; ring,
      ← rpow_nat_mul_rpow_eq hs0]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφ_sq
      (Real.rpow_nonneg hs0.le (-α))) (pow_nonneg hs0.le (2 * p + 2))
    dsimp only [φ]; linarith
private lemma tendsto_highPassSpectrum_add_terms {G E : ℝ → ℝ} {p : ℕ} {ka C₀ α β L₁ L₂ : ℝ}
    (hG : IsPthOrderKernel G p) (hka : 0 < ka) (hE_loc : IntegrableOn E (Set.Ioc 0 ka))
    (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α))
    (hTail : ∀ kℓ > 0, IntegrableOn (fun s => deriv (highPassTransferFn G) s * s ^ (1 - α))
      (Set.Ioi (ka / kℓ)))
    (h1 : Tendsto (fun kℓ => kℓ ^ β * highPassTermI G E ka kℓ) atTop (nhds L₁))
    (h2 : Tendsto (fun kℓ => kℓ ^ β * highPassTermII G E ka kℓ) atTop (nhds L₂)) :
    Tendsto (fun kℓ => kℓ ^ β * spectralHighPassSpectrum G E kℓ) atTop (nhds (L₁ + L₂)) :=
  Tendsto.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with kℓ hkℓ
    rw [spectralHighPassSpectrum_eq_termI_add_termII hka
      (integrableOn_highPassSpectrum_of_tail hG hka hkℓ hE_loc hE_tail (hTail kℓ hkℓ))]; ring)
    (h1.add h2)
/-- **Main Asymptotic Scaling Theorem — Shallow-Spectrum Regime ($\alpha < 2p + 3$)**
(Section 3.3, eq. (20); Appendix A, eq. (28)): when $G$ is an
even $p$-th order kernel and $E(k) = C_0 k^{-\alpha}$ for $k > k_a$ with $\alpha < 2p + 3$,
$\lim_{k_\ell \to \infty} k_\ell^\alpha\,\overline{E}'(k_\ell) =
C_0 \int_0^\infty \frac{d}{ds}\left|1 - \widehat{G}(s)\right|^2 s^{1 - \alpha}\,\mathrm{d}s$. -/
theorem highPassSpectrum_scaling_shallow {G E : ℝ → ℝ} {p : ℕ} {ka C₀ α : ℝ}
    (hG : IsPthOrderKernel G p)
    (hTailDecay : ∃ (γ C : ℝ), 2 - α < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (hka : 0 < ka) (hα : α < (2 * (p : ℝ) + 3 : ℝ)) (hE_loc : IntegrableOn E (Set.Ioc 0 ka))
    (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ α * spectralHighPassSpectrum G E kℓ) atTop
      (nhds (C₀ * ∫ s in Set.Ioi (0 : ℝ), deriv (highPassTransferFn G) s * s ^ (1 - α))) := by
  have hf_int := integrableOn_deriv_highPassTransferFn_mul_rpow hG hα hTailDecay
  have hprod : Tendsto (fun kℓ : ℝ => kℓ ^ (α - (2 * (p : ℝ) + 3)) *
      (kℓ ^ (2 * (p : ℝ) + 3) * highPassTermI G E ka kℓ)) atTop (nhds 0) := by
    simpa [sub_eq_add_neg, neg_sub] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < (2 * (p : ℝ) + 3) - α)).mul
        (tendsto_highPassTermI_mul_rpow hG hka hE_loc)
  simpa using tendsto_highPassSpectrum_add_terms hG hka hE_loc hE_tail
    (fun kℓ hkℓ => hf_int.mono_set (Set.Ioi_subset_Ioi (div_pos hka hkℓ).le))
    (Tendsto.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with kℓ hkℓ
      rw [← mul_assoc, ← Real.rpow_add hkℓ,
        show α - (2 * (p : ℝ) + 3) + (2 * (p : ℝ) + 3) = α by ring]) hprod)
    (tendsto_highPassTermII_mul_rpow_shallow hG hTailDecay hka hα hE_tail)
/-- Strict positivity of the steep-spectrum lock-in constant when $\alpha > 2p + 3$, $C_0 > 0$,
and $E(k) \ge 0$ on $(0, k_a]$. -/
theorem highPassSpectrum_scaling_steep_const_pos {G E : ℝ → ℝ} {p : ℕ} {ka C₀ α : ℝ}
    (hG : IsPthOrderKernel G p) (hka : 0 < ka) (hα : (2 * (p : ℝ) + 3 : ℝ) < α) (hC₀ : 0 < C₀)
    (hE_nonneg : ∀ k ∈ Set.Ioc (0 : ℝ) ka, 0 ≤ E k) :
    0 < (2 * (p : ℝ) + 2) * (kernelRemainderPhi G p 0) ^ 2 *
      ((∫ k in Set.Ioc (0 : ℝ) ka, k ^ (2 * p + 2) * E k) +
        C₀ * ka ^ ((2 * (p : ℝ) + 3) - α) / (α - (2 * (p : ℝ) + 3))) :=
  mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (kernelRemainderPhi_zero_ne_zero hG)))
    (add_pos_of_nonneg_of_pos (setIntegral_nonneg measurableSet_Ioc fun k hk =>
      mul_nonneg (pow_nonneg hk.1.le _) (hE_nonneg k hk))
      (div_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hka _)) (by linarith)))
/-- **Main Asymptotic Scaling Theorem — Steep-Spectrum Lock-In Regime ($\alpha > 2p + 3$)**
(Section 3.3, eq. (20); Appendix A, eq. (28)): when $G$ is an
even $p$-th order kernel and $E(k) = C_0 k^{-\alpha}$ for $k > k_a$ with $\alpha > 2p + 3$,
$\lim_{k_\ell \to \infty} k_\ell^{2p+3}\,\overline{E}'(k_\ell) =
(2p + 2)\,\phi(0)^2 (\int_0^{k_a} k^{2p+2} E(k)\,\mathrm{d}k +
C_0\,k_a^{2p + 3 - \alpha} / (\alpha - (2p + 3)))$. -/
theorem highPassSpectrum_scaling_steep {G E : ℝ → ℝ} {p : ℕ} {ka C₀ α : ℝ}
    (hG : IsPthOrderKernel G p) (hka : 0 < ka) (hα : (2 * (p : ℝ) + 3 : ℝ) < α)
    (hE_loc : IntegrableOn E (Set.Ioc 0 ka)) (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ (2 * (p : ℝ) + 3) * spectralHighPassSpectrum G E kℓ) atTop
      (nhds ((2 * (p : ℝ) + 2) * (kernelRemainderPhi G p 0) ^ 2 *
        ((∫ k in Set.Ioc (0 : ℝ) ka, k ^ (2 * p + 2) * E k) +
          C₀ * ka ^ ((2 * (p : ℝ) + 3) - α) / (α - (2 * (p : ℝ) + 3))))) := by
  obtain ⟨B, _, hB⟩ := abs_deriv_highPassTransferFn_le hG.rapidDecay hG.even
  convert tendsto_highPassSpectrum_add_terms hG hka hE_loc hE_tail
    (fun kℓ hkℓ => integrableOn_Ioi_mul_rpow_of_le
      (continuous_deriv_highPassTransferFn hG.rapidDecay hG.even) (div_pos hka hkℓ)
      (by linarith : 0 + (1 - α) < -1) fun s _ => by simpa using hB s)
    (tendsto_highPassTermI_mul_rpow hG hka hE_loc)
    (tendsto_highPassTermII_mul_rpow_steep hG hka hα hE_tail) using 2; ring
private lemma integrableOn_Ioi_of_tail_rpow {E : ℝ → ℝ} {C₀ ka α : ℝ}
    (hka : 0 < ka) (hα : 1 < α) (hE_loc : IntegrableOn E (Set.Ioc 0 ka))
    (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) : IntegrableOn E (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hka.le]
  exact hE_loc.union (IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by linarith :
    -α < -1) hka).const_mul C₀) (fun k hk => (hE_tail k hk).symm) measurableSet_Ioi)
/-- **Shallow-spectrum scaling directly for `highPassSpectrum (spectralCumHighPassEnergy G E)`**
(Section 3.3, eqs. (18)–(20)): removes the spurious $\alpha > 2$ restriction from the derivative
bridge and holds for all $1 < \alpha < 2p + 3$ (including Kolmogorov $\alpha = 5/3$). -/
theorem highPassSpectrum_cumEnergy_scaling_shallow {G E : ℝ → ℝ} {p : ℕ} {ka C₀ α : ℝ}
    (hG : IsPthOrderKernel G p)
    (hTailDecay : ∃ (γ C : ℝ), 1 ≤ γ ∧ 2 - α < γ ∧
      ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (hka : 0 < ka) (hα1 : 1 < α) (hα2 : α < (2 * (p : ℝ) + 3 : ℝ))
    (hE_loc : IntegrableOn E (Set.Ioc 0 ka)) (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ α * highPassSpectrum (spectralCumHighPassEnergy G E) kℓ) atTop
      (nhds (C₀ * ∫ s in Set.Ioi (0 : ℝ), deriv (highPassTransferFn G) s * s ^ (1 - α))) := by
  obtain ⟨γ, C, hγ1, hγα, hC⟩ := hTailDecay
  have hE_int := integrableOn_Ioi_of_tail_rpow hka hα1 hE_loc hE_tail
  refine (highPassSpectrum_scaling_shallow hG ⟨γ, C, hγα, hC⟩ hka hα2 hE_loc hE_tail).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with kℓ hkℓ
  rw [highPassSpectrum_spectralCumHighPassEnergy hkℓ hG.rapidDecay hG.even ⟨γ, C, hγ1, hC⟩ hE_int]
/-- **Steep-spectrum lock-in scaling directly for
`highPassSpectrum (spectralCumHighPassEnergy G E)`** (Section 3.3, eqs. (18)–(20)). -/
theorem highPassSpectrum_cumEnergy_scaling_steep {G E : ℝ → ℝ} {p : ℕ} {ka C₀ α : ℝ}
    (hG : IsPthOrderKernel G p)
    (hTailDecay : ∃ (γ C : ℝ), 1 ≤ γ ∧ ∀ s ≥ 1, |deriv (highPassTransferFn G) s| ≤ C * s ^ (-γ))
    (hka : 0 < ka) (hα : (2 * (p : ℝ) + 3 : ℝ) < α)
    (hE_loc : IntegrableOn E (Set.Ioc 0 ka)) (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ (2 * (p : ℝ) + 3) * highPassSpectrum (spectralCumHighPassEnergy G E) kℓ)
      atTop (nhds ((2 * (p : ℝ) + 2) * (kernelRemainderPhi G p 0) ^ 2 *
        ((∫ k in Set.Ioc (0 : ℝ) ka, k ^ (2 * p + 2) * E k) +
          C₀ * ka ^ ((2 * (p : ℝ) + 3) - α) / (α - (2 * (p : ℝ) + 3))))) := by
  have hα1 : 1 < α := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hE_int := integrableOn_Ioi_of_tail_rpow hka hα1 hE_loc hE_tail
  refine (highPassSpectrum_scaling_steep hG hka hα hE_loc hE_tail).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with kℓ hkℓ
  rw [highPassSpectrum_spectralCumHighPassEnergy hkℓ hG.rapidDecay hG.even hTailDecay hE_int]
/-! #### Specialization to $p = 1$ (Gaussian and Top-Hat) and $p = 3$ ($G^{\mathrm{p3}}_\ell$) -/
/-- Unit 1D Gaussian kernel $G_1$ ($p = 1$) extracts any power-law spectrum with $\alpha < 5$. -/
theorem gaussianKernel1D_one_scaling_shallow {E : ℝ → ℝ} {ka C₀ α : ℝ} (hka : 0 < ka) (hα : α < 5)
    (hE_loc : IntegrableOn E (Set.Ioc 0 ka)) (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ α * spectralHighPassSpectrum (gaussianKernel1D 1) E kℓ) atTop
      (nhds (C₀ * ∫ s in Set.Ioi (0 : ℝ),
        deriv (highPassTransferFn (gaussianKernel1D 1)) s * s ^ (1 - α))) :=
  highPassSpectrum_scaling_shallow isPthOrderKernel_gaussianKernel1D_one
    (gaussianKernel1D_one_tail_decay_rpow α) hka (by norm_num; exact hα) hE_loc hE_tail
/-- Unit 1D Gaussian kernel $G_1$ ($p = 1$) locks onto $k_\ell^{-5}$ for $\alpha > 5$. -/
theorem gaussianKernel1D_one_scaling_steep {E : ℝ → ℝ} {ka C₀ α : ℝ} (hka : 0 < ka) (hα : 5 < α)
    (hE_loc : IntegrableOn E (Set.Ioc 0 ka)) (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ (5 : ℝ) * spectralHighPassSpectrum (gaussianKernel1D 1) E kℓ) atTop
      (nhds (4 * (kernelRemainderPhi (gaussianKernel1D 1) 1 0) ^ 2 *
        ((∫ k in Set.Ioc (0 : ℝ) ka, k ^ 4 * E k) + C₀ * ka ^ (5 - α) / (α - 5)))) := by
  convert highPassSpectrum_scaling_steep isPthOrderKernel_gaussianKernel1D_one hka
    (by norm_num; exact hα) hE_loc hE_tail using 2 <;> norm_num
/-- Unit top-hat kernel $H_1$ ($p = 1$) extracts any power-law spectrum with $1 < \alpha < 5$. -/
theorem topHatKernel_one_scaling_shallow {E : ℝ → ℝ} {ka C₀ α : ℝ} (hka : 0 < ka) (hα1 : 1 < α)
    (hα5 : α < 5) (hE_loc : IntegrableOn E (Set.Ioc 0 ka))
    (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ α * spectralHighPassSpectrum (topHatKernel 1) E kℓ) atTop
      (nhds (C₀ * ∫ s in Set.Ioi (0 : ℝ),
        deriv (highPassTransferFn (topHatKernel 1)) s * s ^ (1 - α))) :=
  highPassSpectrum_scaling_shallow isPthOrderKernel_topHatKernel_one
    (topHatKernel_one_tail_decay_rpow hα1) hka (by norm_num; exact hα5) hE_loc hE_tail
/-- Unit top-hat kernel $H_1$ ($p = 1$) locks onto $k_\ell^{-5}$ for $\alpha > 5$. -/
theorem topHatKernel_one_scaling_steep {E : ℝ → ℝ} {ka C₀ α : ℝ} (hka : 0 < ka) (hα : 5 < α)
    (hE_loc : IntegrableOn E (Set.Ioc 0 ka)) (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ (5 : ℝ) * spectralHighPassSpectrum (topHatKernel 1) E kℓ) atTop
      (nhds (4 * (kernelRemainderPhi (topHatKernel 1) 1 0) ^ 2 *
        ((∫ k in Set.Ioc (0 : ℝ) ka, k ^ 4 * E k) + C₀ * ka ^ (5 - α) / (α - 5)))) := by
  convert highPassSpectrum_scaling_steep isPthOrderKernel_topHatKernel_one hka
    (by norm_num; exact hα) hE_loc hE_tail using 2 <;> norm_num
/-- Third-order multi-Gaussian kernel $G^{\mathrm{p3}}_\ell$ extracts $\alpha < 9$ (Fig. 3). -/
theorem multiGaussianP3Kernel_scaling_shallow {ℓ ℓ' c : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') (hc : 1 < c)
    (hbound : ℓ' ^ 2 < c * ℓ ^ 2 / (c - 1))
    (h4 : (2 * c ^ 2 - 3 * c) * ℓ ^ 4 - (4 * c ^ 2 - 4 * c) * ℓ ^ 2 * ℓ' ^ 2 +
      (2 * c ^ 2 - 4 * c + 2) * ℓ' ^ 4 ≠ 0) {E : ℝ → ℝ} {ka C₀ α : ℝ} (hka : 0 < ka) (hα : α < 9)
    (hE_loc : IntegrableOn E (Set.Ioc 0 ka)) (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ α * spectralHighPassSpectrum (multiGaussianP3Kernel ℓ ℓ' c) E kℓ) atTop
      (nhds (C₀ * ∫ s in Set.Ioi (0 : ℝ),
        deriv (highPassTransferFn (multiGaussianP3Kernel ℓ ℓ' c)) s * s ^ (1 - α))) :=
  highPassSpectrum_scaling_shallow (isPthOrderKernel_multiGaussianP3Kernel hℓ hℓ' hc hbound h4)
    (multiGaussianP3Kernel_tail_decay_rpow hℓ hℓ' α) hka (by norm_num; exact hα) hE_loc hE_tail
/-- Third-order multi-Gaussian kernel $G^{\mathrm{p3}}_\ell$ locks onto $k_\ell^{-9}$ for
$\alpha > 9$ (Fig. 3(d), $\alpha = 12$). -/
theorem multiGaussianP3Kernel_scaling_steep {ℓ ℓ' c : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') (hc : 1 < c)
    (hbound : ℓ' ^ 2 < c * ℓ ^ 2 / (c - 1))
    (h4 : (2 * c ^ 2 - 3 * c) * ℓ ^ 4 - (4 * c ^ 2 - 4 * c) * ℓ ^ 2 * ℓ' ^ 2 +
      (2 * c ^ 2 - 4 * c + 2) * ℓ' ^ 4 ≠ 0) {E : ℝ → ℝ} {ka C₀ α : ℝ} (hka : 0 < ka) (hα : 9 < α)
    (hE_loc : IntegrableOn E (Set.Ioc 0 ka)) (hE_tail : ∀ k ∈ Set.Ioi ka, E k = C₀ * k ^ (-α)) :
    Tendsto (fun kℓ => kℓ ^ (9 : ℝ) * spectralHighPassSpectrum (multiGaussianP3Kernel ℓ ℓ' c) E kℓ)
      atTop (nhds (8 * (kernelRemainderPhi (multiGaussianP3Kernel ℓ ℓ' c) 3 0) ^ 2 *
        ((∫ k in Set.Ioc (0 : ℝ) ka, k ^ 8 * E k) + C₀ * ka ^ (9 - α) / (α - 9)))) := by
  convert highPassSpectrum_scaling_steep
    (isPthOrderKernel_multiGaussianP3Kernel hℓ hℓ' hc hbound h4) hka (by norm_num; exact hα)
    hE_loc hE_tail using 2 <;> norm_num
/-- Joint non-vacuity witness: for $E_\alpha(k) = \mathbf{1}_{k \le 1} + k^{-\alpha}
\mathbf{1}_{k > 1}$, both $\alpha = 5/3 < 9$ and $\alpha = 12 > 9$ of $G^{\mathrm{p3}}_1$
($c = 1.1$, $\ell/\ell' = 2$) have strictly positive scaling constants. -/
theorem multiGaussianP3Kernel_joint_scaling_inhabited :
    let G := multiGaussianP3Kernel 1 (1 / 2) (11 / 10)
    let E : ℝ → ℝ → ℝ := fun α k => if k ≤ 1 then 1 else k ^ (-α)
    (0 < ∫ s in Set.Ioi (0 : ℝ), deriv (highPassTransferFn G) s * s ^ (1 - (5 / 3 : ℝ))) ∧
    Tendsto (fun kℓ => kℓ ^ (5 / 3 : ℝ) * spectralHighPassSpectrum G (E (5 / 3)) kℓ) atTop
      (nhds (∫ s in Set.Ioi (0 : ℝ), deriv (highPassTransferFn G) s * s ^ (1 - (5 / 3 : ℝ)))) ∧
    Tendsto (fun kℓ => kℓ ^ (9 : ℝ) * spectralHighPassSpectrum G (E 12) kℓ) atTop
      (nhds (8 * (kernelRemainderPhi G 3 0) ^ 2 *
        ((∫ k in Set.Ioc (0 : ℝ) 1, k ^ 8 * E 12 k) + 1 / 3))) := by
  intro G E
  have hG : IsPthOrderKernel G 3 := isPthOrderKernel_multiGaussianP3Kernel_paper_params zero_lt_one
  have hE_loc : ∀ α, IntegrableOn (E α) (Set.Ioc 0 1) := fun α =>
    IntegrableOn.congr_fun (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      (fun k hk => (ite_eq_left_iff.mpr fun h => absurd hk.2 h).symm) measurableSet_Ioc
  have hE_tail : ∀ α, ∀ k ∈ Set.Ioi (1 : ℝ), E α k = 1 * k ^ (-α) := fun α k hk => by
    dsimp only [E]; rw [one_mul]; exact ite_eq_right_iff.mpr fun h => absurd hk (not_lt.mpr h)
  refine ⟨?_, ?_, ?_⟩
  · simpa using highPassSpectrum_scaling_shallow_const_pos hG zero_lt_one (by norm_num)
      (by norm_num) (multiGaussianP3Kernel_tail_decay_rpow zero_lt_one (by norm_num) (5 / 3))
  · simpa using highPassSpectrum_scaling_shallow hG
      (multiGaussianP3Kernel_tail_decay_rpow zero_lt_one (by norm_num) (5 / 3))
      zero_lt_one (by norm_num) (hE_loc (5 / 3)) (hE_tail (5 / 3))
  · convert highPassSpectrum_scaling_steep hG zero_lt_one (by norm_num : (2 * (3 : ℝ) + 3) < 12)
      (hE_loc 12) (hE_tail 12) using 2 <;> norm_num
end MainScalingTheorem
end Papers.arxiv_2412_11891
