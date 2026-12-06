module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.Defs
public import Papers.arxiv_2410_12137.Preliminaries
public import Papers.arxiv_2410_12137.KernelProperties

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Non-Tangential Angular Jump Behavior of $\alpha$-Poisson Integrals

This module formalizes Section 1.2 and Section 3 (`Proof of Theorem \ref{Th1.3}`)
of Bo-Yong Long's paper *Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér
inequalities* (`arXiv:2410.12137`), establishing the sharp angular jump limit for general
$\alpha > -1$ and providing an explicit counterexample showing why the harmonic weight $\gamma/\pi$
requires correction when $\alpha \neq 0$ and $\gamma \neq \pi/2$.

## Main declarations

* `Papers.arxiv_2410_12137.angularChordPoint`,
  `Papers.arxiv_2410_12137.angularChordPoint_mem_unitDisk`: parameterization
  $z(s) = e^{i\theta_0} + s i e^{i(\theta_0 + \gamma)}$ of the interior chord at angle
  $\gamma \in (0, \pi)$ with the forward tangent line at $e^{i\theta_0}$.
* `Papers.arxiv_2410_12137.alphaJumpWeight`,
  `Papers.arxiv_2410_12137.alphaJumpWeight_zero`,
  `Papers.arxiv_2410_12137.alphaJumpWeight_pi_div_two`: the angular jump asymmetry weight
  $W_\alpha(\gamma) = \frac{\int_0^{\gamma - \pi/2} (\cos\psi)^\alpha\,d\psi}
  {\int_{-\pi/2}^{\pi/2} (\cos\psi)^\alpha\,d\psi}$ and its specialization at $\alpha = 0$
  and at normal approach $\gamma = \pi/2$.
* `Papers.arxiv_2410_12137.theorem_1_3_repaired`,
  `Papers.arxiv_2410_12137.theorem_1_3_harmonic_or_normal`: exact angular jump limit
  $\lim_{s \to 0^+} P_\alpha[f](z(s)) = (\frac{1}{2} + W_\alpha(\gamma)) L_- +
  (\frac{1}{2} - W_\alpha(\gamma)) L_+$ and recovery of the harmonic weight when
  $\alpha = 0$ or $\gamma = \pi/2$.
* `Papers.arxiv_2410_12137.jumpCounterexampleFn`,
  `Papers.arxiv_2410_12137.theorem_1_3_counterexample`: explicit counterexample at
  $\alpha = 2$, $\theta_0 = 0$, $\gamma = \pi/4$ where the limit is
  $\frac{3}{4} + \frac{1}{2\pi} \neq \frac{3}{4}$.

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 1.2 and Section 3 (`Proof of Theorem \ref{Th1.3}`):
  `angularChordPoint`, `alphaJumpWeight`, `theorem_1_3_repaired`,
  `theorem_1_3_harmonic_or_normal`, `theorem_1_3_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_12137

open Complex Filter Metric MeasureTheory Real Set
open scoped Real Topology

/-! ### Angular chord parameterization $z(s) = e^{i\theta_0} + s i e^{i(\theta_0 + \gamma)}$ -/

/-- Point along the interior linear segment approaching $e^{i\theta_0} \in \mathbb{T}$ at angle
$\gamma \in (0, \pi)$ with the forward tangent line $i e^{i\theta_0}$:
$$z(s) = e^{i\theta_0} + s \cdot i e^{i(\theta_0 + \gamma)}.$$ -/
def angularChordPoint (θ₀ γ s : ℝ) : ℂ :=
  Complex.exp ((θ₀ : ℂ) * Complex.I) +
    (s : ℂ) * Complex.I * Complex.exp (((θ₀ + γ : ℝ) : ℂ) * Complex.I)

/-- Unfolding lemma for `angularChordPoint`. -/
theorem angularChordPoint_def (θ₀ γ s : ℝ) :
    angularChordPoint θ₀ γ s =
      Complex.exp ((θ₀ : ℂ) * Complex.I) +
        (s : ℂ) * Complex.I * Complex.exp (((θ₀ + γ : ℝ) : ℂ) * Complex.I) :=
  rfl

private lemma angularChordPoint_eq_exp_mul (θ₀ γ s : ℝ) :
    angularChordPoint θ₀ γ s =
      Complex.exp ((θ₀ : ℂ) * Complex.I) *
        (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) := by
  rw [angularChordPoint_def]
  have hexp : Complex.exp (((θ₀ + γ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.exp ((γ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add]
  rw [hexp]
  ring

private lemma one_sub_norm_sq_angularChordPoint (θ₀ γ s : ℝ) :
    1 - ‖angularChordPoint θ₀ γ s‖ ^ 2 = s * (2 * Real.sin γ - s) := by
  rw [angularChordPoint_eq_exp_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let w : ℂ := 1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)
  have hw_re : w.re = 1 - s * Real.sin γ := by
    dsimp only [w]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hw_im : w.im = s * Real.cos γ := by
    dsimp only [w]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm_sq, hw_re, hw_im]
  have hsc : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
  calc
    1 - ((1 - s * Real.sin γ) ^ 2 + (s * Real.cos γ) ^ 2)
      = 2 * s * Real.sin γ - s ^ 2 * (Real.sin γ ^ 2 + Real.cos γ ^ 2) := by ring
    _ = s * (2 * Real.sin γ - s) := by rw [hsc]; ring

/-- For $\gamma \in (0, \pi)$ and $0 < s < 2\sin\gamma$, the chord point
$z(s) = e^{i\theta_0} + s i e^{i(\theta_0 + \gamma)}$ lies in the open unit disk $\mathbb{D}$. -/
theorem angularChordPoint_mem_unitDisk (θ₀ : ℝ) {γ s : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ < π) (hs0 : 0 < s) (hs : s < 2 * Real.sin γ) :
    angularChordPoint θ₀ γ s ∈ unitDisk := by
  have hsin_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  rw [mem_unitDisk_iff]
  have h1r : 0 < 1 - ‖angularChordPoint θ₀ γ s‖ ^ 2 := by
    rw [one_sub_norm_sq_angularChordPoint]
    exact mul_pos hs0 (sub_pos.mpr hs)
  nlinarith [norm_nonneg (angularChordPoint θ₀ γ s), hsin_pos]

private lemma tendsto_norm_angularChordPoint_one (θ₀ : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ < π) :
    Tendsto (fun s : ℝ ↦ ‖angularChordPoint θ₀ γ s‖) (𝓝[>] 0) (𝓝[<] 1) := by
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun s : ℝ ↦ ‖angularChordPoint θ₀ γ s‖) := by
      unfold angularChordPoint
      fun_prop
    have h0 : ‖angularChordPoint θ₀ γ 0‖ = 1 := by
      simp [angularChordPoint_def]
    simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos hsin)] with s hs
    exact mem_unitDisk_iff.mp (angularChordPoint_mem_unitDisk θ₀ hγ0 hγπ hs.1 hs.2)

/-! ### The angular jump weight $W_\alpha(\gamma)$ and tangent substitution -/

/-- The $\alpha$-dependent angular jump asymmetry weight for $\alpha > -1$ and
$\gamma \in (0, \pi)$:
$$W_\alpha(\gamma) = \frac{\int_0^{\gamma - \pi/2} (\cos\psi)^\alpha\,d\psi}
  {\int_{-\pi/2}^{\pi/2} (\cos\psi)^\alpha\,d\psi}.$$ -/
def alphaJumpWeight (α γ : ℝ) : ℝ :=
  (∫ ψ in (0 : ℝ)..(γ - π / 2), (Real.cos ψ) ^ α) /
    (∫ ψ in (-π / 2)..(π / 2), (Real.cos ψ) ^ α)

/-- Unfolding lemma for `alphaJumpWeight`. -/
theorem alphaJumpWeight_def (α γ : ℝ) :
    alphaJumpWeight α γ =
      (∫ ψ in (0 : ℝ)..(γ - π / 2), (Real.cos ψ) ^ α) /
        (∫ ψ in (-π / 2)..(π / 2), (Real.cos ψ) ^ α) :=
  rfl

/-- At $\alpha = 0$ (the harmonic case), $W_0(\gamma) = \gamma/\pi - 1/2$. -/
theorem alphaJumpWeight_zero (γ : ℝ) :
    alphaJumpWeight 0 γ = γ / π - 1 / 2 := by
  simp only [alphaJumpWeight_def, Real.rpow_zero, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sub_zero]
  have hden : π / 2 - -π / 2 = π := by ring
  rw [hden]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- At normal approach $\gamma = \pi / 2$, $W_\alpha(\pi / 2) = 0$ for every
$\alpha \in \mathbb{R}$. -/
theorem alphaJumpWeight_pi_div_two (α : ℝ) :
    alphaJumpWeight α (π / 2) = 0 := by
  simp [alphaJumpWeight_def]

/-- The limiting rescaled Poisson kernel $Q_{\alpha,\gamma}(v)$ on $\mathbb{R}$. -/
private def scaledLimitKernel (α γ v : ℝ) : ℝ :=
  alphaNormConst α * (2 * Real.sin γ) ^ (α + 1) /
    ((v - Real.cos γ) ^ 2 + Real.sin γ ^ 2) ^ (α / 2 + 1)

private lemma scaledLimitKernel_pos {α γ : ℝ} (hα : -1 < α) (hγ0 : 0 < γ) (hγπ : γ < π)
    (v : ℝ) : 0 < scaledLimitKernel α γ v := by
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hden : 0 < (v - Real.cos γ) ^ 2 + Real.sin γ ^ 2 := by positivity
  rw [scaledLimitKernel]
  exact div_pos (mul_pos (alphaNormConst_pos hα) (Real.rpow_pos_of_pos (by linarith) _))
    (Real.rpow_pos_of_pos hden _)

private lemma integrable_scaledLimitKernel {α γ : ℝ} (hα : -1 < α) (hγ0 : 0 < γ) (hγπ : γ < π) :
    Integrable (scaledLimitKernel α γ) volume := by
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  let s : ℝ := Real.sin γ
  let g : ℝ → ℝ := fun u : ℝ ↦ (1 + u ^ 2) ^ (-(α + 2) / 2)
  have hg : Integrable g volume := by
    have h1 := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := α + 2)
      (by simp [Module.finrank_self]; linarith)
    exact h1.congr (Eventually.of_forall fun u ↦ by dsimp only [g]; rw [Real.norm_eq_abs, sq_abs])
  have hg_shift : Integrable (fun v : ℝ ↦ g (s⁻¹ * (v - Real.cos γ))) volume :=
    (hg.comp_mul_left' (inv_ne_zero hsin.ne')).comp_sub_right (Real.cos γ)
  let C : ℝ := alphaNormConst α * (2 * s) ^ (α + 1) * (s ^ 2) ^ (-(α / 2 + 1))
  have hrew : scaledLimitKernel α γ = fun v : ℝ ↦ C * g (s⁻¹ * (v - Real.cos γ)) := by
    ext v
    dsimp only [scaledLimitKernel, g, C, s]
    have hfac : (v - Real.cos γ) ^ 2 + Real.sin γ ^ 2 =
        Real.sin γ ^ 2 * (1 + ((Real.sin γ)⁻¹ * (v - Real.cos γ)) ^ 2) := by
      field_simp [hsin.ne']; ring
    rw [hfac, Real.mul_rpow (sq_nonneg _) (by positivity), div_eq_mul_inv, mul_inv_rev,
      ← Real.rpow_neg (sq_nonneg _), ← Real.rpow_neg (by positivity)]
    have hexp : -(α / 2 + 1) = -(α + 2) / 2 := by ring
    rw [hexp]; ring
  rw [hrew]
  exact hg_shift.const_mul C

private def tanChordMap (γ ψ : ℝ) : ℝ :=
  Real.cos γ + Real.sin γ * Real.tan ψ

private lemma hasDerivAt_tanChordMap {γ ψ : ℝ} (hcos : Real.cos ψ ≠ 0) :
    HasDerivAt (tanChordMap γ) (Real.sin γ / Real.cos ψ ^ 2) ψ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.cos γ + Real.sin γ * Real.tan x)
      (Real.sin γ * (1 / Real.cos ψ ^ 2)) ψ :=
    ((Real.hasDerivAt_tan hcos).const_mul (Real.sin γ)).const_add (Real.cos γ)
  have h2 : Real.sin γ * (1 / Real.cos ψ ^ 2) = Real.sin γ / Real.cos ψ ^ 2 := by ring
  rwa [h2] at h1

private lemma strictMonoOn_tanChordMap {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π) :
    StrictMonoOn (tanChordMap γ) (Ioo (-π / 2) (π / 2)) := by
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hpi2 : -π / 2 = -(π / 2) := by ring
  intro x hx y hy hxy
  dsimp only [tanChordMap]
  gcongr
  exact Real.strictMonoOn_tan (hpi2 ▸ hx) (hpi2 ▸ hy) hxy

private lemma image_tanChordMap_Ioo {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π) :
    tanChordMap γ '' Ioo (-π / 2) (π / 2) = univ := by
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  ext v
  simp only [mem_image, mem_Ioo, mem_univ, iff_true]
  refine ⟨Real.arctan ((v - Real.cos γ) / Real.sin γ), ⟨?_, Real.arctan_lt_pi_div_two _⟩, ?_⟩
  · have h := Real.neg_pi_div_two_lt_arctan ((v - Real.cos γ) / Real.sin γ); linarith
  · dsimp only [tanChordMap]; rw [Real.tan_arctan, mul_div_cancel₀ _ hsin.ne']; ring

private lemma image_tanChordMap_left {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π) :
    tanChordMap γ '' Ioo (-π / 2) (γ - π / 2) = Iio 0 := by
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hmono := strictMonoOn_tanChordMap hγ0 hγπ
  have hval : tanChordMap γ (γ - π / 2) = 0 := by
    dsimp only [tanChordMap]
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
    field_simp [hsin.ne']; ring
  ext v
  simp only [mem_image, mem_Ioo, mem_Iio]
  constructor
  · rintro ⟨ψ, ⟨hψ1, hψ2⟩, rfl⟩
    rw [← hval]
    exact hmono ⟨hψ1, by linarith⟩ ⟨by linarith, by linarith⟩ hψ2
  · intro hv
    obtain ⟨ψ, hψ, rfl⟩ := (image_tanChordMap_Ioo hγ0 hγπ).symm ▸ mem_univ v
    refine ⟨ψ, ⟨hψ.1, ?_⟩, rfl⟩
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [hval]
    · have := hmono ⟨by linarith, by linarith⟩ hψ hlt; linarith [hval]

private lemma scaledLimitKernel_jac {α γ ψ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π)
    (hψ1 : -π / 2 < ψ) (hψ2 : ψ < π / 2) :
    |Real.sin γ / Real.cos ψ ^ 2| * scaledLimitKernel α γ (tanChordMap γ ψ) =
      (2 ^ (α + 1) * alphaNormConst α) * (Real.cos ψ) ^ α := by
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hpi2 : -π / 2 = -(π / 2) := by ring
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨hpi2 ▸ hψ1, hψ2⟩
  have habs : |Real.sin γ / Real.cos ψ ^ 2| = Real.sin γ / Real.cos ψ ^ 2 :=
    abs_of_pos (div_pos hsin (sq_pos_of_pos hcos))
  have hden : (tanChordMap γ ψ - Real.cos γ) ^ 2 + Real.sin γ ^ 2 =
      (Real.sin γ / Real.cos ψ) ^ 2 := by
    dsimp only [tanChordMap]
    rw [Real.tan_eq_sin_div_cos]
    have hsc : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
    field_simp [hcos.ne']
    calc
      (Real.cos γ * Real.cos ψ + Real.sin γ * Real.sin ψ - Real.cos γ * Real.cos ψ) ^ 2 +
          Real.sin γ ^ 2 * Real.cos ψ ^ 2
        = Real.sin γ ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
      _ = Real.sin γ ^ 2 := by rw [hsc, mul_one]
  rw [habs, scaledLimitKernel, hden]
  have hratio_pos : 0 < Real.sin γ / Real.cos ψ := div_pos hsin hcos
  have hpow_den : ((Real.sin γ / Real.cos ψ) ^ 2) ^ (α / 2 + 1) =
      (Real.sin γ) ^ (α + 2) * (Real.cos ψ) ^ (-(α + 2)) := by
    rw [← Real.rpow_natCast (Real.sin γ / Real.cos ψ) 2,
      ← Real.rpow_mul hratio_pos.le, Real.div_rpow hsin.le hcos.le,
      div_eq_mul_inv, ← Real.rpow_neg hcos.le]
    congr 2 <;> ring
  have hpow_2sin : (2 * Real.sin γ) ^ (α + 1) = (2 : ℝ) ^ (α + 1) * (Real.sin γ) ^ (α + 1) :=
    Real.mul_rpow zero_le_two hsin.le
  have hdiv_eq :
      alphaNormConst α * ((2 : ℝ) ^ (α + 1) * (Real.sin γ) ^ (α + 1)) /
          ((Real.sin γ) ^ (α + 2) * (Real.cos ψ) ^ (-(α + 2))) =
        alphaNormConst α * ((2 : ℝ) ^ (α + 1) * (Real.sin γ) ^ (α + 1)) *
          ((Real.cos ψ) ^ (-(-(α + 2))) * (Real.sin γ) ^ (-(α + 2))) := by
    rw [div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg hsin.le, ← Real.rpow_neg hcos.le]
  rw [hpow_den, hpow_2sin, hdiv_eq]
  have hsin_comb : Real.sin γ * ((Real.sin γ) ^ (α + 1) * (Real.sin γ) ^ (-(α + 2))) = 1 := by
    conv_lhs => arg 1; rw [← Real.rpow_one (Real.sin γ)]
    rw [← Real.rpow_add hsin, ← Real.rpow_add hsin]
    have : (1 : ℝ) + ((α + 1) + -(α + 2)) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hcos_comb : (Real.cos ψ ^ 2)⁻¹ * (Real.cos ψ) ^ (-(-(α + 2))) = (Real.cos ψ) ^ α := by
    rw [← Real.rpow_natCast (Real.cos ψ) 2, ← Real.rpow_neg hcos.le, ← Real.rpow_add hcos]
    congr 1; ring
  calc
    Real.sin γ / Real.cos ψ ^ 2 *
        (alphaNormConst α * ((2 : ℝ) ^ (α + 1) * (Real.sin γ) ^ (α + 1)) *
          ((Real.cos ψ) ^ (-(-(α + 2))) * (Real.sin γ) ^ (-(α + 2))))
      = (2 ^ (α + 1) * alphaNormConst α) *
          (Real.sin γ * ((Real.sin γ) ^ (α + 1) * (Real.sin γ) ^ (-(α + 2)))) *
          ((Real.cos ψ ^ 2)⁻¹ * (Real.cos ψ) ^ (-(-(α + 2)))) := by
        rw [div_eq_mul_inv]; ring
    _ = (2 ^ (α + 1) * alphaNormConst α) * (Real.cos ψ) ^ α := by
        rw [hsin_comb, mul_one, hcos_comb]

private lemma alphaJumpWeight_ratios {α γ : ℝ} (hα : -1 < α) (hγ0 : 0 < γ) (hγπ : γ < π) :
    (∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v) / (∫ v : ℝ, scaledLimitKernel α γ v) =
      1 / 2 + alphaJumpWeight α γ ∧
    (∫ v in Ioi (0 : ℝ), scaledLimitKernel α γ v) / (∫ v : ℝ, scaledLimitKernel α γ v) =
      1 / 2 - alphaJumpWeight α γ := by
  have hint_Q : Integrable (scaledLimitKernel α γ) volume := integrable_scaledLimitKernel hα hγ0 hγπ
  have hmono := strictMonoOn_tanChordMap hγ0 hγπ
  have hpi2 : -π / 2 = -(π / 2) := by ring
  have hd_all : ∀ ψ ∈ Ioo (-π / 2) (π / 2),
      HasDerivWithinAt (tanChordMap γ) (Real.sin γ / Real.cos ψ ^ 2) (Ioo (-π / 2) (π / 2)) ψ :=
    fun ψ hψ ↦
      (hasDerivAt_tanChordMap (Real.cos_pos_of_mem_Ioo ⟨hpi2 ▸ hψ.1, hψ.2⟩).ne').hasDerivWithinAt
  have hd_left : ∀ ψ ∈ Ioo (-π / 2) (γ - π / 2),
      HasDerivWithinAt (tanChordMap γ) (Real.sin γ / Real.cos ψ ^ 2)
        (Ioo (-π / 2) (γ - π / 2)) ψ :=
    fun ψ hψ ↦ (hasDerivAt_tanChordMap
      (Real.cos_pos_of_mem_Ioo ⟨hpi2 ▸ hψ.1, by linarith [hψ.2]⟩).ne').hasDerivWithinAt
  let c : ℝ := 2 ^ (α + 1) * alphaNormConst α
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (alphaNormConst_pos hα)
  have hint_cos_Ioo :
      IntegrableOn (fun ψ : ℝ ↦ (Real.cos ψ) ^ α) (Ioo (-π / 2) (π / 2)) volume := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd_all
      hmono.injOn (scaledLimitKernel α γ)).mp hint_Q.integrableOn
    have h2 : IntegrableOn (fun ψ : ℝ ↦ c * (Real.cos ψ) ^ α) (Ioo (-π / 2) (π / 2)) volume := by
      refine h1.congr_fun (fun ψ hψ ↦ ?_) measurableSet_Ioo
      simpa only [smul_eq_mul, c] using scaledLimitKernel_jac hγ0 hγπ hψ.1 hψ.2
    have h3 : IntegrableOn (fun ψ : ℝ ↦ c⁻¹ * (c * (Real.cos ψ) ^ α))
        (Ioo (-π / 2) (π / 2)) volume := h2.const_mul c⁻¹
    refine h3.congr_fun (fun ψ _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hint_cos_int :
      IntervalIntegrable (fun ψ : ℝ ↦ (Real.cos ψ) ^ α) volume (-π / 2) (π / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    exact hint_cos_Ioo
  have huicc : uIcc (-π / 2) (π / 2) = Icc (-π / 2) (π / 2) :=
    uIcc_of_le (by linarith [Real.pi_pos])
  have hint_cos_half_int :
      IntervalIntegrable (fun ψ : ℝ ↦ (Real.cos ψ) ^ α) volume (-π / 2) 0 :=
    hint_cos_int.mono_set (uIcc_subset_uIcc_left
      (huicc ▸ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩))
  have hint_cos_zero_mid :
      IntervalIntegrable (fun ψ : ℝ ↦ (Real.cos ψ) ^ α) volume 0 (γ - π / 2) :=
    hint_cos_int.mono_set (uIcc_subset_uIcc
      (huicc ▸ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      (huicc ▸ ⟨by linarith, by linarith⟩))
  have hQ_all : ∫ v : ℝ, scaledLimitKernel α γ v =
      c * ∫ ψ in (-π / 2)..(π / 2), (Real.cos ψ) ^ α := by
    rw [← setIntegral_univ, ← image_tanChordMap_Ioo hγ0 hγπ,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_all hmono.injOn]
    have hcongr : EqOn (fun ψ : ℝ ↦ |Real.sin γ / Real.cos ψ ^ 2| •
          scaledLimitKernel α γ (tanChordMap γ ψ))
        (fun ψ : ℝ ↦ c * (Real.cos ψ) ^ α) (Ioo (-π / 2) (π / 2)) :=
      fun ψ hψ ↦ by simpa only [smul_eq_mul, c] using scaledLimitKernel_jac hγ0 hγπ hψ.1 hψ.2
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo]
  have hQ_left : ∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v =
      c * ∫ ψ in (-π / 2)..(γ - π / 2), (Real.cos ψ) ^ α := by
    rw [← image_tanChordMap_left hγ0 hγπ,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_left
        (hmono.mono (Ioo_subset_Ioo_right (by linarith))).injOn]
    have hcongr : EqOn (fun ψ : ℝ ↦ |Real.sin γ / Real.cos ψ ^ 2| •
          scaledLimitKernel α γ (tanChordMap γ ψ))
        (fun ψ : ℝ ↦ c * (Real.cos ψ) ^ α) (Ioo (-π / 2) (γ - π / 2)) :=
      fun ψ hψ ↦ by
        simpa only [smul_eq_mul, c] using scaledLimitKernel_jac hγ0 hγπ hψ.1 (by linarith [hψ.2])
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hcont_Q : Continuous (scaledLimitKernel α γ) := by
    have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
    have hpos_v : ∀ v : ℝ, 0 < (id v - Real.cos γ) ^ 2 + Real.sin γ ^ 2 := fun v ↦ by
      dsimp only [id_eq]; positivity
    refine continuous_const.div ?_ fun v ↦ (Real.rpow_pos_of_pos (hpos_v v) _).ne'
    exact (((continuous_id.sub continuous_const).pow 2).add continuous_const).rpow_const
      fun v ↦ Or.inl (hpos_v v).ne'
  have hQ_all_pos : 0 < ∫ v : ℝ, scaledLimitKernel α γ v :=
    integral_pos_of_integrable_nonneg_ne_zero hcont_Q hint_Q
      (fun v ↦ (scaledLimitKernel_pos hα hγ0 hγπ v).le)
      (scaledLimitKernel_pos hα hγ0 hγπ 0).ne'
  have hcos_all_pos : 0 < ∫ ψ in (-π / 2)..(π / 2), (Real.cos ψ) ^ α := by
    rw [hQ_all] at hQ_all_pos
    exact pos_of_mul_pos_right hQ_all_pos hc_pos.le
  have hcos_even : ∫ ψ in (-π / 2)..(0 : ℝ), (Real.cos ψ) ^ α =
      (1 / 2 : ℝ) * ∫ ψ in (-π / 2)..(π / 2), (Real.cos ψ) ^ α := by
    have hsym : ∫ ψ in (0 : ℝ)..(π / 2), (Real.cos ψ) ^ α =
        ∫ ψ in (-π / 2)..(0 : ℝ), (Real.cos ψ) ^ α := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -π / 2) (b := 0)
        (fun ψ : ℝ ↦ (Real.cos ψ) ^ α)
      simp only [Real.cos_neg, neg_zero, neg_div, neg_neg] at hcomp
      rw [hpi2]
      exact hcomp.symm
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_cos_half_int
      (hint_cos_int.mono_set (uIcc_subset_uIcc_right
        (huicc ▸ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)))
    linarith
  have hleft_ratio :
      (∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v) / (∫ v : ℝ, scaledLimitKernel α γ v) =
        1 / 2 + alphaJumpWeight α γ := by
    rw [hQ_left, hQ_all, mul_div_mul_left _ _ hc_pos.ne',
      ← intervalIntegral.integral_add_adjacent_intervals hint_cos_half_int hint_cos_zero_mid,
      hcos_even, add_div, mul_div_cancel_right₀ _ hcos_all_pos.ne', alphaJumpWeight_def]
  have hQ_split : ∫ v : ℝ, scaledLimitKernel α γ v =
      (∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v) +
        ∫ v in Ioi (0 : ℝ), scaledLimitKernel α γ v := by
    have hu : Iio (0 : ℝ) ∪ Ici (0 : ℝ) = univ := Iio_union_Ici
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ici (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1
    rw [← setIntegral_univ, ← hu, setIntegral_union hdisj measurableSet_Ici
      hint_Q.integrableOn hint_Q.integrableOn, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hright_ratio :
      (∫ v in Ioi (0 : ℝ), scaledLimitKernel α γ v) / (∫ v : ℝ, scaledLimitKernel α γ v) =
        1 / 2 - alphaJumpWeight α γ := by
    have h1 : (∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v) / (∫ v : ℝ, scaledLimitKernel α γ v) +
        (∫ v in Ioi (0 : ℝ), scaledLimitKernel α γ v) / (∫ v : ℝ, scaledLimitKernel α γ v) = 1 := by
      rw [← add_div, ← hQ_split, div_self hQ_all_pos.ne']
    linarith
  exact ⟨hleft_ratio, hright_ratio⟩

/-! ### Rescaled kernel convergence and uniform dominated bound -/

private lemma norm_sq_one_sub_chord_mul_exp (γ s u : ℝ) :
    ‖1 - (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) *
      Complex.exp (-(u : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin (u / 2) - s * Real.cos (γ - u / 2)) ^ 2 +
        (s * Real.sin (γ - u / 2)) ^ 2 := by
  let w : ℂ := 1 - (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) *
    Complex.exp (-(u : ℂ) * Complex.I)
  have hexp_prod : Complex.exp ((γ : ℂ) * Complex.I) * Complex.exp (-(u : ℂ) * Complex.I) =
      Complex.exp (((γ - u : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hw_eq : w = 1 - Complex.exp (((-u : ℝ) : ℂ) * Complex.I) -
      (s : ℂ) * Complex.I * Complex.exp (((γ - u : ℝ) : ℂ) * Complex.I) := by
    dsimp only [w]
    calc
      1 - (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) *
          Complex.exp (-(u : ℂ) * Complex.I)
        = 1 - Complex.exp (-(u : ℂ) * Complex.I) -
            (s : ℂ) * Complex.I * (Complex.exp ((γ : ℂ) * Complex.I) *
              Complex.exp (-(u : ℂ) * Complex.I)) := by ring
      _ = 1 - Complex.exp (((-u : ℝ) : ℂ) * Complex.I) -
            (s : ℂ) * Complex.I * Complex.exp (((γ - u : ℝ) : ℂ) * Complex.I) := by
          rw [hexp_prod]; push_cast; ring
  have hw_re : w.re = (1 - Real.cos u) + s * Real.sin (γ - u) := by
    rw [hw_eq, Complex.sub_re, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg]
    ring
  have hw_im : w.im = Real.sin u - s * Real.cos (γ - u) := by
    rw [hw_eq, Complex.sub_im, Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im,
      Complex.mul_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg]
    ring
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm_sq, hw_re, hw_im]
  have h1_cos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    linarith
  have hsin_u : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
    have h := Real.sin_two_mul (u / 2)
    rwa [show 2 * (u / 2) = u by ring] at h
  have hsin_gu : Real.sin (γ - u) =
      Real.sin (γ - u / 2) * Real.cos (u / 2) - Real.cos (γ - u / 2) * Real.sin (u / 2) := by
    rw [show γ - u = (γ - u / 2) - u / 2 by ring, Real.sin_sub]
  have hcos_gu : Real.cos (γ - u) =
      Real.cos (γ - u / 2) * Real.cos (u / 2) + Real.sin (γ - u / 2) * Real.sin (u / 2) := by
    rw [show γ - u = (γ - u / 2) - u / 2 by ring, Real.cos_sub]
  have hsc1 : Real.sin (u / 2) ^ 2 + Real.cos (u / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (u / 2)
  have hsc2 : Real.sin (γ - u / 2) ^ 2 + Real.cos (γ - u / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (γ - u / 2)
  rw [h1_cos, hsin_u, hsin_gu, hcos_gu]
  calc
    (2 * Real.sin (u / 2) ^ 2 +
        s * (Real.sin (γ - u / 2) * Real.cos (u / 2) -
          Real.cos (γ - u / 2) * Real.sin (u / 2))) ^ 2 +
      (2 * Real.sin (u / 2) * Real.cos (u / 2) -
        s * (Real.cos (γ - u / 2) * Real.cos (u / 2) +
          Real.sin (γ - u / 2) * Real.sin (u / 2))) ^ 2
      = 4 * Real.sin (u / 2) ^ 2 * (Real.sin (u / 2) ^ 2 + Real.cos (u / 2) ^ 2) -
          4 * s * Real.sin (u / 2) * Real.cos (γ - u / 2) *
            (Real.sin (u / 2) ^ 2 + Real.cos (u / 2) ^ 2) +
          s ^ 2 * (Real.sin (γ - u / 2) ^ 2 + Real.cos (γ - u / 2) ^ 2) *
            (Real.sin (u / 2) ^ 2 + Real.cos (u / 2) ^ 2) := by ring
    _ = 4 * Real.sin (u / 2) ^ 2 - 4 * s * Real.sin (u / 2) * Real.cos (γ - u / 2) +
          s ^ 2 * (Real.sin (γ - u / 2) ^ 2 + Real.cos (γ - u / 2) ^ 2) := by
        rw [hsc1, mul_one, mul_one, mul_one]
    _ = (2 * Real.sin (u / 2) - s * Real.cos (γ - u / 2)) ^ 2 +
          (s * Real.sin (γ - u / 2)) ^ 2 := by ring

private lemma chord_mul_star_circleMap_eq (θ₀ γ s u : ℝ) :
    angularChordPoint θ₀ γ s * star (circleMap 0 1 (θ₀ + u)) =
      (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) *
        Complex.exp (-(u : ℂ) * Complex.I) := by
  have hcmap : star (circleMap 0 1 (θ₀ + u)) =
      Complex.exp (-((θ₀ + u : ℝ) : ℂ) * Complex.I) := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.star_def,
      ← Complex.exp_conj]
    simp; congr 1; ring
  rw [angularChordPoint_eq_exp_mul, hcmap]
  have hexp : Complex.exp ((θ₀ : ℂ) * Complex.I) *
      Complex.exp (-((θ₀ + u : ℝ) : ℂ) * Complex.I) = Complex.exp (-(u : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc
    Complex.exp ((θ₀ : ℂ) * Complex.I) *
        (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) *
        Complex.exp (-((θ₀ + u : ℝ) : ℂ) * Complex.I)
      = (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) *
          (Complex.exp ((θ₀ : ℂ) * Complex.I) *
            Complex.exp (-((θ₀ + u : ℝ) : ℂ) * Complex.I)) := by ring
    _ = (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) *
          Complex.exp (-(u : ℂ) * Complex.I) := by rw [hexp]

private lemma norm_one_sub_chord_rpow (γ s v α : ℝ) :
    ‖1 - (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) *
      Complex.exp (-((s * v : ℝ) : ℂ) * Complex.I)‖ ^ (α + 2) =
      ((2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 +
        (s * Real.sin (γ - s * v / 2)) ^ 2) ^ (α / 2 + 1) := by
  have hsq :
      ‖1 - (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) *
        Complex.exp (-((s * v : ℝ) : ℂ) * Complex.I)‖ ^ (α + 2) =
      (‖1 - (1 + (s : ℂ) * Complex.I * Complex.exp ((γ : ℂ) * Complex.I)) *
        Complex.exp (-((s * v : ℝ) : ℂ) * Complex.I)‖ ^ 2) ^ (α / 2 + 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [hsq, norm_sq_one_sub_chord_mul_exp]

private lemma scaled_kernel_eq (θ₀ : ℝ) {α γ s v : ℝ} (hs : 0 < s) (hs2 : s < 2 * Real.sin γ) :
    s * alphaPoissonKernel α (angularChordPoint θ₀ γ s * star (circleMap 0 1 (θ₀ + s * v))) =
      alphaNormConst α * (2 * Real.sin γ - s) ^ (α + 1) /
        ((2 * Real.sin (s * v / 2) / s - Real.cos (γ - s * v / 2)) ^ 2 +
          Real.sin (γ - s * v / 2) ^ 2) ^ (α / 2 + 1) := by
  rw [alphaPoissonKernel_def,
    norm_mul_star_of_mem_unitCircle _ (circleMap_mem_sphere 0 zero_le_one _),
    one_sub_norm_sq_angularChordPoint, chord_mul_star_circleMap_eq, norm_one_sub_chord_rpow]
  let B : ℝ := (2 * Real.sin (s * v / 2) / s - Real.cos (γ - s * v / 2)) ^ 2 +
    Real.sin (γ - s * v / 2) ^ 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hsq : (2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 +
      (s * Real.sin (γ - s * v / 2)) ^ 2 = s ^ 2 * B := by
    dsimp only [B]; field_simp [hs.ne']
  rw [hsq, Real.mul_rpow hs.le (by linarith), Real.mul_rpow (sq_nonneg s) hB_nn,
    ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
  push_cast
  have h1 : (2 : ℝ) * (α / 2 + 1) = α + 2 := by ring
  rw [h1, div_eq_mul_inv, mul_inv_rev,
    ← Real.rpow_neg hs.le]
  have hscancel : s * (s ^ (α + 1) * s ^ (-(α + 2))) = 1 := by
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]
    have : (1 : ℝ) + ((α + 1) + -(α + 2)) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc
    s * (alphaNormConst α * (s ^ (α + 1) * (2 * Real.sin γ - s) ^ (α + 1)) *
        ((B ^ (α / 2 + 1))⁻¹ * s ^ (-(α + 2))))
      = alphaNormConst α * (2 * Real.sin γ - s) ^ (α + 1) *
          (s * (s ^ (α + 1) * s ^ (-(α + 2)))) * (B ^ (α / 2 + 1))⁻¹ := by ring
    _ = alphaNormConst α * (2 * Real.sin γ - s) ^ (α + 1) / B ^ (α / 2 + 1) := by
        rw [hscancel, mul_one, ← div_eq_mul_inv]

private lemma tendsto_scaled_kernel_pointwise (θ₀ : ℝ) {α γ v : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ < π) :
    Tendsto
      (fun s : ℝ ↦ s * alphaPoissonKernel α
        (angularChordPoint θ₀ γ s * star (circleMap 0 1 (θ₀ + s * v))))
      (𝓝[>] 0) (𝓝 (scaledLimitKernel α γ v)) := by
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hnum : Tendsto (fun s : ℝ ↦ alphaNormConst α * (2 * Real.sin γ - s) ^ (α + 1))
      (𝓝[>] 0) (𝓝 (alphaNormConst α * (2 * Real.sin γ) ^ (α + 1))) := by
    refine Tendsto.const_mul _ ?_
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (α + 1)) (2 * Real.sin γ) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))
    have hlin : Tendsto (fun s : ℝ ↦ 2 * Real.sin γ - s) (𝓝[>] 0) (𝓝 (2 * Real.sin γ)) := by
      have hc0 : Continuous (fun s : ℝ ↦ 2 * Real.sin γ - s) := by fun_prop
      simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp hlin
  have hsin_div : Tendsto (fun s : ℝ ↦ 2 * Real.sin (s * v / 2) / s) (𝓝[>] 0) (𝓝 v) := by
    by_cases hv : v = 0
    · subst hv; simp only [mul_zero, zero_div, Real.sin_zero]; exact tendsto_const_nhds
    · have hd : HasDerivAt (fun s : ℝ ↦ 2 * Real.sin (s * v / 2)) v 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s * v / 2) (v / 2) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).div_const 2
        have h2 := ((Real.hasDerivAt_sin (0 * v / 2)).comp 0 h1).const_mul 2
        exact h2.congr_deriv (by rw [zero_mul, zero_div, Real.cos_zero]; ring)
      have hsl := hd.tendsto_slope_zero
      refine (hsl.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [div_eq_mul_inv, mul_comm]
  have hcos_lim : Tendsto (fun s : ℝ ↦ Real.cos (γ - s * v / 2)) (𝓝[>] 0) (𝓝 (Real.cos γ)) := by
    have hc : Continuous (fun s : ℝ ↦ Real.cos (γ - s * v / 2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsin_lim : Tendsto (fun s : ℝ ↦ Real.sin (γ - s * v / 2)) (𝓝[>] 0) (𝓝 (Real.sin γ)) := by
    have hc : Continuous (fun s : ℝ ↦ Real.sin (γ - s * v / 2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden :
      Tendsto (fun s : ℝ ↦
        ((2 * Real.sin (s * v / 2) / s - Real.cos (γ - s * v / 2)) ^ 2 +
          Real.sin (γ - s * v / 2) ^ 2) ^ (α / 2 + 1))
      (𝓝[>] 0) (𝓝 (((v - Real.cos γ) ^ 2 + Real.sin γ ^ 2) ^ (α / 2 + 1))) := by
    have hbase := ((hsin_div.sub hcos_lim).pow 2).add (hsin_lim.pow 2)
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (α / 2 + 1))
        ((v - Real.cos γ) ^ 2 + Real.sin γ ^ 2) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))
    exact hc.tendsto.comp hbase
  have hden_ne : ((v - Real.cos γ) ^ 2 + Real.sin γ ^ 2) ^ (α / 2 + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  refine (hnum.div hden hden_ne).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos hsin)] with s hs
  exact (scaled_kernel_eq θ₀ hs.1 hs.2).symm

private lemma jordan_abs_sin_half {u : ℝ} (hu : |u| ≤ π) :
    (2 / π) * |u| ≤ |2 * Real.sin (u / 2)| := by
  have hj := Real.mul_le_sin (by positivity : 0 ≤ |u| / 2) (by linarith : |u| / 2 ≤ π / 2)
  have habs_sin : |Real.sin (u / 2)| = Real.sin (|u| / 2) := by
    rcases le_total 0 u with h | h
    · have hu_le : u ≤ π := by rwa [abs_of_nonneg h] at hu
      rw [abs_of_nonneg h,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    · have hneg_le : -u ≤ π := by rwa [abs_of_nonpos h] at hu
      have hsin_nn : 0 ≤ -Real.sin (u / 2) := by
        rw [← Real.sin_neg, ← neg_div]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [abs_of_nonpos h, neg_div, Real.sin_neg]
      exact (abs_neg (Real.sin (u / 2))).symm.trans (abs_of_nonneg hsin_nn)
  rw [abs_mul, Nat.abs_ofNat, habs_sin]; linarith

private lemma exists_scaled_kernel_domination (θ₀ : ℝ) {α γ : ℝ}
    (hα : -1 < α) (hγ0 : 0 < γ) (hγπ : γ < π) :
    ∃ s₀ > 0, ∃ C > 0, s₀ < 2 * Real.sin γ ∧
      ∀ s ∈ Ioc (0 : ℝ) s₀, ∀ v : ℝ, |s * v| ≤ π →
        0 ≤ s * alphaPoissonKernel α
          (angularChordPoint θ₀ γ s * star (circleMap 0 1 (θ₀ + s * v))) ∧
        s * alphaPoissonKernel α
          (angularChordPoint θ₀ γ s * star (circleMap 0 1 (θ₀ + s * v))) ≤
          C * (1 + v ^ 2) ^ (-(α + 2) / 2) := by
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  let δ₀ : ℝ := min γ (π - γ)
  have hδ₀_pos : 0 < δ₀ := lt_min hγ0 (sub_pos.mpr hγπ)
  have hδ₀_le_half : δ₀ / 2 ≤ π / 2 := by
    have := min_le_left γ (π - γ); have := min_le_right γ (π - γ); linarith
  let σ : ℝ := Real.sin (δ₀ / 2)
  have hσ_pos : 0 < σ := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ₀_pos) (by linarith)
  have hσ_le_one : σ ≤ 1 := Real.sin_le_one _
  let s₀ : ℝ := min (Real.sin γ) (δ₀ / π)
  have hs₀_pos : 0 < s₀ := lt_min hsin (div_pos hδ₀_pos Real.pi_pos)
  have hs₀_lt : s₀ < 2 * Real.sin γ := by have := min_le_left (Real.sin γ) (δ₀ / π); linarith
  let c₁ : ℝ := min (σ ^ 2 / (2 * π ^ 2)) (δ₀ ^ 2 / (π ^ 2 * (1 + π ^ 2)))
  have hc₁_pos : 0 < c₁ := lt_min (div_pos (sq_pos_of_pos hσ_pos) (by positivity))
    (div_pos (sq_pos_of_pos hδ₀_pos) (by positivity))
  let C : ℝ := alphaNormConst α * (2 : ℝ) ^ (α + 1) * c₁ ^ (-(α + 2) / 2)
  have hC_pos : 0 < C := mul_pos
    (mul_pos (alphaNormConst_pos hα) (Real.rpow_pos_of_pos zero_lt_two _))
    (Real.rpow_pos_of_pos hc₁_pos _)
  refine ⟨s₀, hs₀_pos, C, hC_pos, hs₀_lt, fun s hs v huv ↦ ?_⟩
  have hz_mem : angularChordPoint θ₀ γ s ∈ unitDisk :=
    angularChordPoint_mem_unitDisk θ₀ hγ0 hγπ hs.1 (hs.2.trans_lt hs₀_lt)
  have hzw_mem : angularChordPoint θ₀ γ s * star (circleMap 0 1 (θ₀ + s * v)) ∈ unitDisk := by
    rw [mem_unitDisk_iff,
      norm_mul_star_of_mem_unitCircle _ (circleMap_mem_sphere 0 zero_le_one _)]
    exact mem_unitDisk_iff.mp hz_mem
  refine ⟨mul_nonneg hs.1.le (alphaPoissonKernel_nonneg hα hzw_mem), ?_⟩
  have hlower : c₁ * s ^ 2 * (1 + v ^ 2) ≤
      (2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 +
        (s * Real.sin (γ - s * v / 2)) ^ 2 := by
    by_cases hcase : |s * v| ≤ δ₀
    · have hγ_lo : δ₀ / 2 ≤ γ - s * v / 2 := by
        have := (abs_le.mp hcase).2; have := min_le_left γ (π - γ); linarith
      have hγ_hi : γ - s * v / 2 ≤ π - δ₀ / 2 := by
        have := (abs_le.mp hcase).1; have := min_le_right γ (π - γ); linarith
      have hsin_ge : σ ≤ Real.sin (γ - s * v / 2) := by
        rcases le_total (γ - s * v / 2) (π / 2) with hle | hge
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hγ_lo
        · rw [← Real.sin_pi_sub]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hZ_sq : σ ^ 2 * s ^ 2 ≤ (s * Real.sin (γ - s * v / 2)) ^ 2 := by
        rw [mul_pow, mul_comm (σ ^ 2)]
        exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_nonneg hσ_pos.le,
          abs_of_nonneg (hσ_pos.le.trans hsin_ge)])) (sq_nonneg s)
      have hj := jordan_abs_sin_half huv
      rw [abs_mul, abs_of_pos hs.1] at hj
      have hv_bound : (σ ^ 2 / π ^ 2) * (s ^ 2 * v ^ 2) ≤
          (2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 +
            (s * Real.sin (γ - s * v / 2)) ^ 2 := by
        by_cases hbig : 2 * s ≤ |2 * Real.sin (s * v / 2)|
        · have hcos_le : |s * Real.cos (γ - s * v / 2)| ≤ s := by
            rw [abs_mul, abs_of_pos hs.1]
            exact mul_le_of_le_one_right hs.1.le (Real.abs_cos_le_one _)
          have hdiff : s * |v| / π ≤ |2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)| := by
            have htri := abs_sub_abs_le_abs_sub (2 * Real.sin (s * v / 2))
              (s * Real.cos (γ - s * v / 2))
            have h1 : 2 * (s * |v|) / π ≤ |2 * Real.sin (s * v / 2)| := by
              calc 2 * (s * |v|) / π = (2 / π) * (s * |v|) := by ring
                _ ≤ |2 * Real.sin (s * v / 2)| := hj
            have h2 : s * |v| / π = (2 * (s * |v|) / π) / 2 := by ring
            linarith
          have hsq1 : (s * |v| / π) ^ 2 ≤
              (2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 := by
            have hnn : 0 ≤ s * |v| / π :=
              div_nonneg (mul_nonneg hs.1.le (abs_nonneg v)) Real.pi_pos.le
            exact sq_le_sq.mpr (by rwa [abs_of_nonneg hnn])
          have hσ_sq_le : σ ^ 2 ≤ 1 := by nlinarith
          calc
            (σ ^ 2 / π ^ 2) * (s ^ 2 * v ^ 2) ≤ (1 / π ^ 2) * (s ^ 2 * v ^ 2) := by gcongr
            _ = (s * |v| / π) ^ 2 := by rw [div_pow, mul_pow, sq_abs]; ring
            _ ≤ (2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 := hsq1
            _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)
        · push Not at hbig
          have hv_lt : |v| < π := by
            have h1 : (2 / π) * (s * |v|) < 2 * s := hj.trans_lt hbig
            rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos] at h1
            nlinarith [hs.1, Real.pi_pos]
          have hv_sq : v ^ 2 ≤ π ^ 2 := by
            rw [← sq_abs]
            exact sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg v),
              abs_of_nonneg Real.pi_pos.le]; exact hv_lt.le)
          calc
            (σ ^ 2 / π ^ 2) * (s ^ 2 * v ^ 2) = σ ^ 2 * s ^ 2 * (v ^ 2 / π ^ 2) := by ring
            _ ≤ σ ^ 2 * s ^ 2 * 1 := by
              gcongr; rwa [div_le_one (sq_pos_of_pos Real.pi_pos)]
            _ = σ ^ 2 * s ^ 2 := mul_one _
            _ ≤ (s * Real.sin (γ - s * v / 2)) ^ 2 := hZ_sq
            _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
      have hc₁_le : c₁ ≤ σ ^ 2 / (2 * π ^ 2) := min_le_left _ _
      have htot : (σ ^ 2 / (2 * π ^ 2)) * s ^ 2 * (1 + v ^ 2) ≤
          (2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 +
            (s * Real.sin (γ - s * v / 2)) ^ 2 := by
        have hpi2 : 1 ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
        have h1 : (σ ^ 2 / π ^ 2) * s ^ 2 ≤
            (2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 +
              (s * Real.sin (γ - s * v / 2)) ^ 2 := by
          have : σ ^ 2 / π ^ 2 ≤ σ ^ 2 := div_le_self (sq_nonneg σ) hpi2
          nlinarith [sq_nonneg s]
        have h2 : (σ ^ 2 / (2 * π ^ 2)) * s ^ 2 * (1 + v ^ 2) =
            (1 / 2 : ℝ) * ((σ ^ 2 / π ^ 2) * s ^ 2 + (σ ^ 2 / π ^ 2) * (s ^ 2 * v ^ 2)) := by ring
        linarith
      calc c₁ * s ^ 2 * (1 + v ^ 2) ≤ (σ ^ 2 / (2 * π ^ 2)) * s ^ 2 * (1 + v ^ 2) := by gcongr
        _ ≤ _ := htot
    · push Not at hcase
      have hj := jordan_abs_sin_half huv
      have hs_le_δ : s ≤ δ₀ / π := hs.2.trans (min_le_right _ _)
      have hcos_le : |s * Real.cos (γ - s * v / 2)| ≤ s := by
        rw [abs_mul, abs_of_pos hs.1]; exact mul_le_of_le_one_right hs.1.le (Real.abs_cos_le_one _)
      have hdiff : δ₀ / π ≤ |2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)| := by
        have htri := abs_sub_abs_le_abs_sub (2 * Real.sin (s * v / 2))
          (s * Real.cos (γ - s * v / 2))
        have h1 : (2 / π) * δ₀ ≤ |2 * Real.sin (s * v / 2)| :=
          (mul_le_mul_of_nonneg_left hcase.le (by positivity)).trans hj
        have h2 : (2 / π) * δ₀ = 2 * (δ₀ / π) := by ring
        linarith
      have hsq1 : (δ₀ / π) ^ 2 ≤
          (2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity)])
      have hs_sq_le_one : s ^ 2 ≤ 1 := by
        have hδ_le_pi : δ₀ ≤ π := by have := min_le_left γ (π - γ); linarith
        have : s ≤ 1 := hs_le_δ.trans ((div_le_one Real.pi_pos).mpr hδ_le_pi)
        nlinarith [hs.1]
      have hsv_sq : s ^ 2 * v ^ 2 ≤ π ^ 2 := by
        have hsq : |s * v| ^ 2 ≤ π ^ 2 := by nlinarith [abs_nonneg (s * v), Real.pi_pos]
        rw [sq_abs] at hsq
        linarith [show (s * v) ^ 2 = s ^ 2 * v ^ 2 by ring]
      have hc₁_le : c₁ ≤ δ₀ ^ 2 / (π ^ 2 * (1 + π ^ 2)) := min_le_right _ _
      calc
        c₁ * s ^ 2 * (1 + v ^ 2)
          ≤ (δ₀ ^ 2 / (π ^ 2 * (1 + π ^ 2))) * (s ^ 2 + s ^ 2 * v ^ 2) := by
            have : c₁ * s ^ 2 * (1 + v ^ 2) = c₁ * (s ^ 2 + s ^ 2 * v ^ 2) := by ring
            rw [this]; gcongr
        _ ≤ (δ₀ ^ 2 / (π ^ 2 * (1 + π ^ 2))) * (1 + π ^ 2) := by gcongr
        _ = (δ₀ / π) ^ 2 := by field_simp [Real.pi_ne_zero]
        _ ≤ (2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 := hsq1
        _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)
  rw [alphaPoissonKernel_def,
    norm_mul_star_of_mem_unitCircle _ (circleMap_mem_sphere 0 zero_le_one _),
    one_sub_norm_sq_angularChordPoint, chord_mul_star_circleMap_eq, norm_one_sub_chord_rpow]
  have h2s_pos : 0 < 2 * Real.sin γ - s := by linarith [hs.2.trans_lt hs₀_lt]
  have h2s_le : 2 * Real.sin γ - s ≤ 2 := by linarith [Real.sin_le_one γ, hs.1]
  have hnum_le : (s * (2 * Real.sin γ - s)) ^ (α + 1) ≤ s ^ (α + 1) * (2 : ℝ) ^ (α + 1) := by
    rw [Real.mul_rpow hs.1.le h2s_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h2s_pos.le h2s_le (by linarith))
      (Real.rpow_nonneg hs.1.le _)
  have hden_ge : (c₁ * s ^ 2 * (1 + v ^ 2)) ^ (α / 2 + 1) ≤
      ((2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 +
        (s * Real.sin (γ - s * v / 2)) ^ 2) ^ (α / 2 + 1) :=
    Real.rpow_le_rpow (by positivity) hlower (by linarith)
  have hden_pos : 0 < (c₁ * s ^ 2 * (1 + v ^ 2)) ^ (α / 2 + 1) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos hc₁_pos (sq_pos_of_pos hs.1)) (by positivity)) _
  have hrhs_num_nn : 0 ≤ alphaNormConst α * (s ^ (α + 1) * (2 : ℝ) ^ (α + 1)) :=
    mul_nonneg (alphaNormConst_pos hα).le
      (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg zero_le_two _))
  have hquot := div_le_div₀ hrhs_num_nn
    (mul_le_mul_of_nonneg_left hnum_le (alphaNormConst_pos hα).le) hden_pos hden_ge
  calc
    s * (alphaNormConst α * (s * (2 * Real.sin γ - s)) ^ (α + 1) /
        ((2 * Real.sin (s * v / 2) - s * Real.cos (γ - s * v / 2)) ^ 2 +
          (s * Real.sin (γ - s * v / 2)) ^ 2) ^ (α / 2 + 1))
      ≤ s * (alphaNormConst α * (s ^ (α + 1) * (2 : ℝ) ^ (α + 1)) /
          (c₁ * s ^ 2 * (1 + v ^ 2)) ^ (α / 2 + 1)) :=
        mul_le_mul_of_nonneg_left hquot hs.1.le
    _ = C * (1 + v ^ 2) ^ (-(α + 2) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hc₁_pos.le (sq_nonneg s),
          ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.1.le]
        push_cast
        have h2a : (2 : ℝ) * (α / 2 + 1) = α + 2 := by ring
        have ha2 : -(α / 2 + 1) = -(α + 2) / 2 := by ring
        rw [h2a, div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hc₁_pos.le,
          ← Real.rpow_neg hs.1.le, ← Real.rpow_neg (by positivity), ha2]
        have hscancel : s * (s ^ (α + 1) * s ^ (-(α + 2))) = 1 := by
          conv_lhs => arg 1; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs.1, ← Real.rpow_add hs.1]
          have : (1 : ℝ) + ((α + 1) + -(α + 2)) = 0 := by ring
          rw [this, Real.rpow_zero]
        dsimp only [C]
        calc
          s * (alphaNormConst α * (s ^ (α + 1) * (2 : ℝ) ^ (α + 1)) *
              (c₁ ^ (-(α + 2) / 2) * s ^ (-(α + 2)) * (1 + v ^ 2) ^ (-(α + 2) / 2)))
            = alphaNormConst α * (2 : ℝ) ^ (α + 1) * c₁ ^ (-(α + 2) / 2) *
                (s * (s ^ (α + 1) * s ^ (-(α + 2)))) * (1 + v ^ 2) ^ (-(α + 2) / 2) := by ring
          _ = alphaNormConst α * (2 : ℝ) ^ (α + 1) * c₁ ^ (-(α + 2) / 2) *
                (1 + v ^ 2) ^ (-(α + 2) / 2) := by rw [hscancel, mul_one]

/-! ### Rescaled integral convergence on the two half-lines -/

private lemma continuousOn_alphaPoissonKernel_mul_star (α : ℝ) {z : ℂ} (hz : z ∈ unitDisk) :
    ContinuousOn (fun ζ ↦ (alphaPoissonKernel α (z * star ζ) : ℂ)) (sphere 0 |1|) := by
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  rw [mem_unitDisk_iff] at hz
  have hfun : (fun ζ ↦ alphaPoissonKernel α (z * star ζ)) =
      fun ζ ↦ alphaNormConst α * (1 - ‖z * star ζ‖ ^ 2) ^ (α + 1) /
        ‖1 - z * star ζ‖ ^ (α + 2) := by
    ext ζ; exact alphaPoissonKernel_def α (z * star ζ)
  rw [hfun]
  refine ContinuousOn.div ?_ ?_ ?_
  · refine ContinuousOn.mul continuousOn_const ?_
    have hnorm : ∀ ζ ∈ sphere (0 : ℂ) |1|, 1 - ‖z * star ζ‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
      intro ζ hζ
      rw [abs_one] at hζ
      rw [norm_mul_star_of_mem_unitCircle z (mem_unitCircle_iff.mpr (by simpa using hζ))]
    exact continuousOn_const.congr fun ζ hζ ↦ by rw [hnorm ζ hζ]
  · refine ContinuousOn.rpow_const ?_ fun ζ hζ ↦ Or.inl ?_
    · fun_prop
    · rw [abs_one] at hζ; rw [norm_ne_zero_iff, sub_ne_zero]
      intro h
      have h1 : ‖z * star ζ‖ = 1 := by rw [← h, norm_one]
      rw [norm_mul_star_of_mem_unitCircle z (mem_unitCircle_iff.mpr (by simpa using hζ))] at h1
      linarith
  · intro ζ hζ
    rw [abs_one] at hζ; apply ne_of_gt; refine Real.rpow_pos_of_pos ?_ _
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    have h1 : ‖z * star ζ‖ = 1 := by rw [← h, norm_one]
    rw [norm_mul_star_of_mem_unitCircle z (mem_unitCircle_iff.mpr (by simpa using hζ))] at h1
    linarith

private lemma periodic_kernel_mul_circleMap (α : ℝ) (z : ℂ) (f : ℂ → ℂ) :
    Function.Periodic (fun t : ℝ ↦
      (alphaPoissonKernel α (z * star (circleMap 0 1 t)) : ℂ) * f (circleMap 0 1 t)) (2 * π) := by
  intro t
  have hcmap : circleMap 0 1 (t + 2 * π) = circleMap 0 1 t := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [hcmap]

private lemma intervalIntegrable_kernel_mul_circleMap (α : ℝ) {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) {z : ℂ} (hz : z ∈ unitDisk) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦
      (alphaPoissonKernel α (z * star (circleMap 0 1 t)) : ℂ) * f (circleMap 0 1 t))
      volume a b := by
  have h0 : IntervalIntegrable (fun t : ℝ ↦
      (alphaPoissonKernel α (z * star (circleMap 0 1 t)) : ℂ) * f (circleMap 0 1 t))
      volume 0 (2 * π) :=
    hf.continuousOn_smul (continuousOn_alphaPoissonKernel_mul_star α hz)
  exact (periodic_kernel_mul_circleMap α z f).intervalIntegrable₀ (by positivity) h0 a b

private lemma integral_circle_shift_split (α : ℝ) {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    {z : ℂ} (hz : z ∈ unitDisk) (θ₀ : ℝ) :
    alphaPoissonIntegral α f z =
      (((2 * π)⁻¹ : ℝ) • ∫ t in (θ₀ - π)..θ₀,
          (alphaPoissonKernel α (z * star (circleMap 0 1 t)) : ℂ) * f (circleMap 0 1 t)) +
        (((2 * π)⁻¹ : ℝ) • ∫ t in θ₀..(θ₀ + π),
          (alphaPoissonKernel α (z * star (circleMap 0 1 t)) : ℂ) * f (circleMap 0 1 t)) := by
  rw [alphaPoissonIntegral_def, circleAverage_def]
  have hshift := (periodic_kernel_mul_circleMap α z f).intervalIntegral_add_eq 0 (θ₀ - π)
  rw [zero_add, show θ₀ - π + 2 * π = θ₀ + π by ring] at hshift
  have h1 := intervalIntegrable_kernel_mul_circleMap α hf hz (θ₀ - π) θ₀
  have h2 := intervalIntegrable_kernel_mul_circleMap α hf hz θ₀ (θ₀ + π)
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, smul_add]

private lemma tendsto_right_half_integral {α γ θ₀ : ℝ} {f : ℂ → ℂ} {L_pos : ℂ}
    (hα : -1 < α) (hγ0 : 0 < γ) (hγπ : γ < π)
    (hf_int : CircleIntegrable f 0 1)
    (hbdd : ∃ M : ℝ, ∀ ζ ∈ unitCircle, ‖f ζ‖ ≤ M)
    (hpos : Tendsto (fun θ ↦ f (circleMap 0 1 θ)) (𝓝[>] θ₀) (𝓝 L_pos)) :
    Tendsto (fun s : ℝ ↦ ((2 * π)⁻¹ : ℝ) • ∫ t in θ₀..(θ₀ + π),
        (alphaPoissonKernel α (angularChordPoint θ₀ γ s * star (circleMap 0 1 t)) : ℂ) *
          f (circleMap 0 1 t))
      (𝓝[>] 0)
      (𝓝 (((((2 * π)⁻¹ * ∫ v in Ioi (0 : ℝ), scaledLimitKernel α γ v : ℝ) : ℂ)) * L_pos)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM_nn : 0 ≤ M := (norm_nonneg (f (circleMap 0 1 0))).trans
    (hM _ (circleMap_mem_sphere 0 zero_le_one 0))
  obtain ⟨s₀, hs₀, C, hC, hs₀_lt, hdom⟩ := exists_scaled_kernel_domination θ₀ hα hγ0 hγπ
  let gdom : ℝ → ℝ := fun v : ℝ ↦ C * (1 + v ^ 2) ^ (-(α + 2) / 2) * M
  have hgdom_int : IntegrableOn gdom (Ioi (0 : ℝ)) volume := by
    have h1 := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := α + 2)
      (by simp [Module.finrank_self]; linarith)
    exact ((h1.congr (Eventually.of_forall fun v ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])).const_mul C |>.mul_const M).integrableOn
  let F : ℝ → ℝ → ℂ := fun s v ↦
    if v < π / s then
      ((s * alphaPoissonKernel α
        (angularChordPoint θ₀ γ s * star (circleMap 0 1 (θ₀ + s * v))) : ℝ) : ℂ) *
        f (circleMap 0 1 (θ₀ + s * v))
    else 0
  let F₀ : ℝ → ℂ := fun v ↦ (scaledLimitKernel α γ v : ℂ) * L_pos
  have hF_parts : ∀ s ∈ Ioc (0 : ℝ) s₀,
      IntegrableOn (F s) (Ioo (0 : ℝ) (π / s)) volume ∧
      IntegrableOn (F s) (Ici (π / s)) volume ∧
      (∫ t in θ₀..(θ₀ + π),
        (alphaPoissonKernel α (angularChordPoint θ₀ γ s * star (circleMap 0 1 t)) : ℂ) *
          f (circleMap 0 1 t)) = ∫ v in Ioi (0 : ℝ), F s v := by
    intro s hs
    have hbij : (fun v : ℝ ↦ θ₀ + s * v) '' Ioo (0 : ℝ) (π / s) = Ioo θ₀ (θ₀ + π) := by
      ext t; simp only [mem_image, mem_Ioo]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
        have h1 : 0 < s * v := mul_pos hs.1 hv1
        have h2 : s * v < π := (lt_div_iff₀' hs.1).mp hv2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨ht1, ht2⟩
        refine ⟨(t - θ₀) / s, ⟨div_pos (by linarith) hs.1,
          div_lt_div_of_pos_right (by linarith) hs.1⟩, ?_⟩
        rw [mul_div_cancel₀ _ hs.1.ne']; ring
    have hd : ∀ v ∈ Ioo (0 : ℝ) (π / s),
        HasDerivWithinAt (fun x : ℝ ↦ θ₀ + s * x) s (Ioo (0 : ℝ) (π / s)) v := fun v _ ↦ by
      simpa using (((hasDerivAt_id v).const_mul s).const_add θ₀).hasDerivWithinAt
    have hinj : InjOn (fun x : ℝ ↦ θ₀ + s * x) (Ioo (0 : ℝ) (π / s)) := fun x _ y _ hxy ↦
      mul_left_cancel₀ hs.1.ne' (add_left_cancel hxy)
    have hz := angularChordPoint_mem_unitDisk θ₀ hγ0 hγπ hs.1 (hs.2.trans_lt hs₀_lt)
    have hf_ioo : IntegrableOn (fun t : ℝ ↦
        (alphaPoissonKernel α (angularChordPoint θ₀ γ s * star (circleMap 0 1 t)) : ℂ) *
          f (circleMap 0 1 t)) (Ioo θ₀ (θ₀ + π)) volume :=
      (intervalIntegrable_kernel_mul_circleMap α hf_int hz θ₀ (θ₀ + π)).1.mono_set
        Ioo_subset_Ioc_self
    have hF_int_Ioo : IntegrableOn (F s) (Ioo (0 : ℝ) (π / s)) volume := by
      rw [← hbij, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj]
        at hf_ioo
      refine hf_ioo.congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
      dsimp only [F]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hv.2 hnot), abs_of_pos hs.1,
        Complex.real_smul, Complex.ofReal_mul]; ring
    have hF_int_Ici : IntegrableOn (F s) (Ici (π / s)) volume :=
      (integrableOn_zero (μ := volume) (s := Ici (π / s))).congr_fun (fun v hv ↦ by
        dsimp only [F]; rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hv (not_le.mpr hlt)])
        measurableSet_Ici
    refine ⟨hF_int_Ioo, hF_int_Ici, ?_⟩
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, ← hbij,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
    have hsplit_Ioi : Ioi (0 : ℝ) = Ioo (0 : ℝ) (π / s) ∪ Ici (π / s) :=
      (Ioo_union_Ici_eq_Ioi (div_pos Real.pi_pos hs.1)).symm
    have hdisj : Disjoint (Ioo (0 : ℝ) (π / s)) (Ici (π / s)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1.2
    rw [hsplit_Ioi, setIntegral_union hdisj measurableSet_Ici hF_int_Ioo hF_int_Ici]
    have hzero_Ici : ∫ v in Ici (π / s), F s v = 0 := by
      have h0 : EqOn (F s) (fun _ ↦ 0) (Ici (π / s)) := fun v hv ↦ by
        dsimp only [F]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hv (not_le.mpr hlt)
      rw [setIntegral_congr_fun measurableSet_Ici h0, integral_zero]
    rw [hzero_Ici, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    dsimp only [F]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hv.2 hnot), abs_of_pos hs.1,
      Complex.real_smul, Complex.ofReal_mul]; ring
  refine tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
  rw [tendsto_nhdsWithin_iff] at hu
  have hu_ev : ∀ᶠ n in atTop, u n ∈ Ioc (0 : ℝ) s₀ := by
    filter_upwards [hu.2, hu.1.eventually (gt_mem_nhds hs₀)] with n hn0 hns
    exact ⟨hn0, hns.le⟩
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ v in Ioi (0 : ℝ), F (u n) v) atTop
      (𝓝 (∫ v in Ioi (0 : ℝ), F₀ v)) := by
    refine tendsto_integral_filter_of_dominated_convergence gdom ?_ ?_ hgdom_int ?_
    · filter_upwards [hu_ev] with n hn
      have h_on : IntegrableOn (F (u n)) (Ioi (0 : ℝ)) volume := by
        rw [(Ioo_union_Ici_eq_Ioi (div_pos Real.pi_pos hn.1)).symm]
        exact (hF_parts (u n) hn).1.union (hF_parts (u n) hn).2.1
      exact h_on.aestronglyMeasurable
    · filter_upwards [hu_ev] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      dsimp only [F, gdom]
      split_ifs with hlt
      · have huv_le : |u n * v| ≤ π := by
          rw [abs_of_pos (mul_pos hn.1 hv)]; exact ((lt_div_iff₀' hn.1).mp hlt).le
        obtain ⟨hk_nn, hk_le⟩ := hdom (u n) hn v huv_le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_nn]
        exact mul_le_mul hk_le (hM _ (circleMap_mem_sphere 0 zero_le_one _))
          (norm_nonneg _) (by positivity)
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)) hM_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have hlim_K := (tendsto_scaled_kernel_pointwise θ₀ (α := α) (v := v) hγ0 hγπ).comp
        (tendsto_nhdsWithin_iff.mpr hu)
      have hlim_arg : Tendsto (fun n : ℕ ↦ θ₀ + u n * v) atTop (𝓝[>] θ₀) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add (hu.1.mul_const v),
          ?_⟩
        filter_upwards [hu.2] with n hn0; simp only [mem_Ioi]; linarith [mul_pos hn0 hv]
      have hlim_prod := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_K).mul
        (hpos.comp hlim_arg)
      have hev_lt : ∀ᶠ n in atTop, v < π / u n := by
        filter_upwards [hu.2, hu.1.eventually (gt_mem_nhds (div_pos Real.pi_pos hv))] with n hn0 hnu
        have h1 : v * u n < π := by rw [mul_comm]; exact (lt_div_iff₀ hv).mp hnu
        exact (lt_div_iff₀ hn0).mpr h1
      refine hlim_prod.congr' ?_
      filter_upwards [hev_lt] with n hlt
      dsimp only [F]; exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot).symm
  have hsmul := hlim_int.const_smul ((2 * π)⁻¹ : ℝ)
  have hint_Q := (integrable_scaledLimitKernel hα hγ0 hγπ).integrableOn (s := Ioi (0 : ℝ))
  have hc_int : ∫ v in Ioi (0 : ℝ), (scaledLimitKernel α γ v : ℂ) =
      ((∫ v in Ioi (0 : ℝ), scaledLimitKernel α γ v : ℝ) : ℂ) := by
    have hc := Complex.ofRealCLM.integral_comp_comm hint_Q
    simpa only [Complex.ofRealCLM_apply] using hc
  have hF₀_int : ((2 * π)⁻¹ : ℝ) • ∫ v in Ioi (0 : ℝ), F₀ v =
      ((((2 * π)⁻¹ * ∫ v in Ioi (0 : ℝ), scaledLimitKernel α γ v : ℝ) : ℂ)) * L_pos := by
    dsimp only [F₀]
    rw [integral_mul_const, hc_int, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rw [hF₀_int] at hsmul
  refine hsmul.congr' ?_
  filter_upwards [hu_ev] with n hn
  dsimp only [Function.comp_def]
  rw [(hF_parts (u n) hn).2.2]

private lemma tendsto_left_half_integral {α γ θ₀ : ℝ} {f : ℂ → ℂ} {L_neg : ℂ}
    (hα : -1 < α) (hγ0 : 0 < γ) (hγπ : γ < π)
    (hf_int : CircleIntegrable f 0 1)
    (hbdd : ∃ M : ℝ, ∀ ζ ∈ unitCircle, ‖f ζ‖ ≤ M)
    (hneg : Tendsto (fun θ ↦ f (circleMap 0 1 θ)) (𝓝[<] θ₀) (𝓝 L_neg)) :
    Tendsto (fun s : ℝ ↦ ((2 * π)⁻¹ : ℝ) • ∫ t in (θ₀ - π)..θ₀,
        (alphaPoissonKernel α (angularChordPoint θ₀ γ s * star (circleMap 0 1 t)) : ℂ) *
          f (circleMap 0 1 t))
      (𝓝[>] 0)
      (𝓝 (((((2 * π)⁻¹ * ∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v : ℝ) : ℂ)) * L_neg)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM_nn : 0 ≤ M := (norm_nonneg (f (circleMap 0 1 0))).trans
    (hM _ (circleMap_mem_sphere 0 zero_le_one 0))
  obtain ⟨s₀, hs₀, C, hC, hs₀_lt, hdom⟩ := exists_scaled_kernel_domination θ₀ hα hγ0 hγπ
  let gdom : ℝ → ℝ := fun v : ℝ ↦ C * (1 + v ^ 2) ^ (-(α + 2) / 2) * M
  have hgdom_int : IntegrableOn gdom (Iio (0 : ℝ)) volume := by
    have h1 := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := α + 2)
      (by simp [Module.finrank_self]; linarith)
    exact ((h1.congr (Eventually.of_forall fun v ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])).const_mul C |>.mul_const M).integrableOn
  let F : ℝ → ℝ → ℂ := fun s v ↦
    if -π / s < v then
      ((s * alphaPoissonKernel α
        (angularChordPoint θ₀ γ s * star (circleMap 0 1 (θ₀ + s * v))) : ℝ) : ℂ) *
        f (circleMap 0 1 (θ₀ + s * v))
    else 0
  let F₀ : ℝ → ℂ := fun v ↦ (scaledLimitKernel α γ v : ℂ) * L_neg
  have hF_parts : ∀ s ∈ Ioc (0 : ℝ) s₀,
      IntegrableOn (F s) (Ioo (-π / s) 0) volume ∧
      IntegrableOn (F s) (Iic (-π / s)) volume ∧
      (∫ t in (θ₀ - π)..θ₀,
        (alphaPoissonKernel α (angularChordPoint θ₀ γ s * star (circleMap 0 1 t)) : ℂ) *
          f (circleMap 0 1 t)) = ∫ v in Iio (0 : ℝ), F s v := by
    intro s hs
    have hbij : (fun v : ℝ ↦ θ₀ + s * v) '' Ioo (-π / s) 0 = Ioo (θ₀ - π) θ₀ := by
      ext t; simp only [mem_image, mem_Ioo]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
        have h1 : -π < s * v := (div_lt_iff₀' hs.1).mp hv1
        have h2 : s * v < 0 := mul_neg_of_pos_of_neg hs.1 hv2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨ht1, ht2⟩
        refine ⟨(t - θ₀) / s, ⟨div_lt_div_of_pos_right (by linarith) hs.1,
          div_neg_of_neg_of_pos (by linarith) hs.1⟩, ?_⟩
        rw [mul_div_cancel₀ _ hs.1.ne']; ring
    have hd : ∀ v ∈ Ioo (-π / s) 0,
        HasDerivWithinAt (fun x : ℝ ↦ θ₀ + s * x) s (Ioo (-π / s) 0) v := fun v _ ↦ by
      simpa using (((hasDerivAt_id v).const_mul s).const_add θ₀).hasDerivWithinAt
    have hinj : InjOn (fun x : ℝ ↦ θ₀ + s * x) (Ioo (-π / s) 0) := fun x _ y _ hxy ↦
      mul_left_cancel₀ hs.1.ne' (add_left_cancel hxy)
    have hz := angularChordPoint_mem_unitDisk θ₀ hγ0 hγπ hs.1 (hs.2.trans_lt hs₀_lt)
    have hf_ioo : IntegrableOn (fun t : ℝ ↦
        (alphaPoissonKernel α (angularChordPoint θ₀ γ s * star (circleMap 0 1 t)) : ℂ) *
          f (circleMap 0 1 t)) (Ioo (θ₀ - π) θ₀) volume :=
      (intervalIntegrable_kernel_mul_circleMap α hf_int hz (θ₀ - π) θ₀).1.mono_set
        Ioo_subset_Ioc_self
    have hF_int_Ioo : IntegrableOn (F s) (Ioo (-π / s) 0) volume := by
      rw [← hbij, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj]
        at hf_ioo
      refine hf_ioo.congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
      dsimp only [F]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hv.1 hnot), abs_of_pos hs.1,
        Complex.real_smul, Complex.ofReal_mul]; ring
    have hF_int_Iic : IntegrableOn (F s) (Iic (-π / s)) volume :=
      (integrableOn_zero (μ := volume) (s := Iic (-π / s))).congr_fun (fun v hv ↦ by
        dsimp only [F]; rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hv (not_le.mpr hlt)])
        measurableSet_Iic
    refine ⟨hF_int_Ioo, hF_int_Iic, ?_⟩
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, ← hbij,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
    have hneg_lt : -π / s < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hs.1
    have hsplit_Iio : Iio (0 : ℝ) = Iic (-π / s) ∪ Ioo (-π / s) 0 :=
      (Iic_union_Ioo_eq_Iio hneg_lt).symm
    have hdisj : Disjoint (Iic (-π / s)) (Ioo (-π / s) 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    rw [hsplit_Iio, setIntegral_union hdisj measurableSet_Ioo hF_int_Iic hF_int_Ioo]
    have hzero_Iic : ∫ v in Iic (-π / s), F s v = 0 := by
      have h0 : EqOn (F s) (fun _ ↦ 0) (Iic (-π / s)) := fun v hv ↦ by
        dsimp only [F]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hv (not_le.mpr hlt)
      rw [setIntegral_congr_fun measurableSet_Iic h0, integral_zero]
    rw [hzero_Iic, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    dsimp only [F]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hv.1 hnot), abs_of_pos hs.1,
      Complex.real_smul, Complex.ofReal_mul]; ring
  refine tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
  rw [tendsto_nhdsWithin_iff] at hu
  have hu_ev : ∀ᶠ n in atTop, u n ∈ Ioc (0 : ℝ) s₀ := by
    filter_upwards [hu.2, hu.1.eventually (gt_mem_nhds hs₀)] with n hn0 hns
    exact ⟨hn0, hns.le⟩
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ v in Iio (0 : ℝ), F (u n) v) atTop
      (𝓝 (∫ v in Iio (0 : ℝ), F₀ v)) := by
    refine tendsto_integral_filter_of_dominated_convergence gdom ?_ ?_ hgdom_int ?_
    · filter_upwards [hu_ev] with n hn
      have hneg_lt : -π / u n < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hn.1
      have h_on : IntegrableOn (F (u n)) (Iio (0 : ℝ)) volume := by
        rw [(Iic_union_Ioo_eq_Iio hneg_lt).symm]
        exact (hF_parts (u n) hn).2.1.union (hF_parts (u n) hn).1
      exact h_on.aestronglyMeasurable
    · filter_upwards [hu_ev] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Iio] with v (hv : v < 0)
      dsimp only [F, gdom]
      split_ifs with hlt
      · have huv_le : |u n * v| ≤ π := by
          rw [abs_of_neg (mul_neg_of_pos_of_neg hn.1 hv)]
          have h1 : -π < u n * v := (div_lt_iff₀' hn.1).mp hlt
          linarith
        obtain ⟨hk_nn, hk_le⟩ := hdom (u n) hn v huv_le
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_nn]
        exact mul_le_mul hk_le (hM _ (circleMap_mem_sphere 0 zero_le_one _))
          (norm_nonneg _) (by positivity)
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)) hM_nn
    · filter_upwards [ae_restrict_mem measurableSet_Iio] with v (hv : v < 0)
      have hlim_K := (tendsto_scaled_kernel_pointwise θ₀ (α := α) (v := v) hγ0 hγπ).comp
        (tendsto_nhdsWithin_iff.mpr hu)
      have hlim_arg : Tendsto (fun n : ℕ ↦ θ₀ + u n * v) atTop (𝓝[<] θ₀) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add (hu.1.mul_const v),
          ?_⟩
        filter_upwards [hu.2] with n hn0
        simp only [mem_Iio]; linarith [mul_neg_of_pos_of_neg hn0 hv]
      have hlim_prod := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_K).mul
        (hneg.comp hlim_arg)
      have hev_lt : ∀ᶠ n in atTop, -π / u n < v := by
        have hv_neg : 0 < -v := neg_pos.mpr hv
        filter_upwards [hu.2, hu.1.eventually (gt_mem_nhds (div_pos Real.pi_pos hv_neg))] with
          n hn0 hnu
        have h1 : u n * (-v) < π := (lt_div_iff₀ hv_neg).mp hnu
        rw [div_lt_iff₀' hn0]; linarith
      refine hlim_prod.congr' ?_
      filter_upwards [hev_lt] with n hlt
      dsimp only [F]; exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot).symm
  have hsmul := hlim_int.const_smul ((2 * π)⁻¹ : ℝ)
  have hint_Q := (integrable_scaledLimitKernel hα hγ0 hγπ).integrableOn (s := Iio (0 : ℝ))
  have hc_int : ∫ v in Iio (0 : ℝ), (scaledLimitKernel α γ v : ℂ) =
      ((∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v : ℝ) : ℂ) := by
    have hc := Complex.ofRealCLM.integral_comp_comm hint_Q
    simpa only [Complex.ofRealCLM_apply] using hc
  have hF₀_int : ((2 * π)⁻¹ : ℝ) • ∫ v in Iio (0 : ℝ), F₀ v =
      ((((2 * π)⁻¹ * ∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v : ℝ) : ℂ)) * L_neg := by
    dsimp only [F₀]
    rw [integral_mul_const, hc_int, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rw [hF₀_int] at hsmul
  refine hsmul.congr' ?_
  filter_upwards [hu_ev] with n hn
  dsimp only [Function.comp_def]
  rw [(hF_parts (u n) hn).2.2]

private lemma integral_scaledLimitKernel_eq_two_pi {α γ : ℝ}
    (hα : -1 < α) (hγ0 : 0 < γ) (hγπ : γ < π) :
    ∫ v : ℝ, scaledLimitKernel α γ v = 2 * π := by
  have hint_Q := integrable_scaledLimitKernel hα hγ0 hγπ
  have hf_int : CircleIntegrable (fun _ : ℂ ↦ (1 : ℂ)) 0 1 := by
    rw [CircleIntegrable]; exact intervalIntegrable_const
  have h1 := tendsto_left_half_integral (θ₀ := 0) (L_neg := 1) hα hγ0 hγπ hf_int
    ⟨1, fun _ _ ↦ by simp⟩ tendsto_const_nhds
  have h2 := tendsto_right_half_integral (θ₀ := 0) (L_pos := 1) hα hγ0 hγπ hf_int
    ⟨1, fun _ _ ↦ by simp⟩ tendsto_const_nhds
  have hsum : Tendsto (fun s : ℝ ↦ alphaPoissonIntegral α (fun _ : ℂ ↦ (1 : ℂ))
      (angularChordPoint 0 γ s)) (𝓝[>] 0)
      (𝓝 (((((2 * π)⁻¹ * ∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v : ℝ) : ℂ)) * 1 +
        ((((2 * π)⁻¹ * ∫ v in Ioi (0 : ℝ), scaledLimitKernel α γ v : ℝ) : ℂ)) * 1)) := by
    have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
    refine (h1.add h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos hsin)] with s hs
    exact (integral_circle_shift_split α hf_int
      (angularChordPoint_mem_unitDisk 0 hγ0 hγπ hs.1 hs.2) 0).symm
  have hmean : Tendsto (fun s : ℝ ↦ alphaPoissonIntegral α (fun _ : ℂ ↦ (1 : ℂ))
      (angularChordPoint 0 γ s)) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
    have hlim_r :=
      (tendsto_alphaKernelMean_one hα).comp (tendsto_norm_angularChordPoint_one 0 hγ0 hγπ)
    have hlim_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_r
    simp only [Function.comp_def, Complex.ofReal_one] at hlim_c
    refine hlim_c.congr fun s ↦ ?_
    change ((alphaKernelMean α ‖angularChordPoint 0 γ s‖ : ℝ) : ℂ) =
      alphaPoissonIntegral α (fun ζ : ℂ ↦ ((1 : ℝ) : ℂ)) (angularChordPoint 0 γ s)
    rw [alphaPoissonIntegral_ofReal, alphaPoissonIntegralReal_def]
    simp only [mul_one, circleAverage_alphaPoissonKernel_mul_star]
  have heq := tendsto_nhds_unique hsum hmean
  have hre := congrArg Complex.re heq
  simp only [mul_one, Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
  have hQ_split : ∫ v : ℝ, scaledLimitKernel α γ v =
      (∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v) +
        ∫ v in Ioi (0 : ℝ), scaledLimitKernel α γ v := by
    have hu : Iio (0 : ℝ) ∪ Ici (0 : ℝ) = univ := Iio_union_Ici
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ici (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1
    rw [← setIntegral_univ, ← hu, setIntegral_union hdisj measurableSet_Ici
      hint_Q.integrableOn hint_Q.integrableOn, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hQ_split]
  field_simp [hpi] at hre ⊢
  linarith

/-! ### Theorem 1.3: Non-tangential angular jump limit -/

/-- **Theorem 1.3 (Repaired angular jump behavior of $\alpha$-Poisson integrals)**:
let $\alpha > -1$, let $f : \mathbb{C} \to \mathbb{C}$ be circle-integrable and bounded on
$\mathbb{T}$, and suppose $f(e^{i\theta})$ has right- and left-hand limits $L_+$ and $L_-$ as
$\theta \to \theta_0^+$ and $\theta \to \theta_0^-$. As
$z(s) = e^{i\theta_0} + s i e^{i(\theta_0 + \gamma)}$ approaches $e^{i\theta_0}$ along the
interior segment at angle $\gamma \in (0, \pi)$ with the tangent line,
$$\lim_{s \to 0^+} P_\alpha[f](z(s))
  = \left(\frac{1}{2} + W_\alpha(\gamma)\right) L_- +
    \left(\frac{1}{2} - W_\alpha(\gamma)\right) L_+,$$
where $W_\alpha(\gamma) = \frac{\int_0^{\gamma - \pi/2} (\cos\psi)^\alpha\,d\psi}
{\int_{-\pi/2}^{\pi/2} (\cos\psi)^\alpha\,d\psi}$. -/
theorem theorem_1_3_repaired {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf_int : CircleIntegrable f 0 1)
    (hbdd : ∃ M : ℝ, ∀ ζ ∈ unitCircle, ‖f ζ‖ ≤ M)
    (θ₀ : ℝ) {L_pos L_neg : ℂ}
    (hpos : Tendsto (fun θ ↦ f (circleMap 0 1 θ)) (𝓝[>] θ₀) (𝓝 L_pos))
    (hneg : Tendsto (fun θ ↦ f (circleMap 0 1 θ)) (𝓝[<] θ₀) (𝓝 L_neg))
    {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π) :
    Tendsto (fun s ↦ alphaPoissonIntegral α f (angularChordPoint θ₀ γ s)) (𝓝[>] 0)
      (𝓝 (((1 / 2 + alphaJumpWeight α γ : ℝ) : ℂ) * L_neg +
        ((1 / 2 - alphaJumpWeight α γ : ℝ) : ℂ) * L_pos)) := by
  have hleft := tendsto_left_half_integral (θ₀ := θ₀) hα hγ0 hγπ hf_int hbdd hneg
  have hright := tendsto_right_half_integral (θ₀ := θ₀) hα hγ0 hγπ hf_int hbdd hpos
  have hQ_int := integral_scaledLimitKernel_eq_two_pi hα hγ0 hγπ
  obtain ⟨hrat_left, hrat_right⟩ := alphaJumpWeight_ratios hα hγ0 hγπ
  have hw_left : (2 * π)⁻¹ * ∫ v in Iio (0 : ℝ), scaledLimitKernel α γ v =
      1 / 2 + alphaJumpWeight α γ := by
    rw [← div_eq_inv_mul, ← hQ_int, hrat_left]
  have hw_right : (2 * π)⁻¹ * ∫ v in Ioi (0 : ℝ), scaledLimitKernel α γ v =
      1 / 2 - alphaJumpWeight α γ := by
    rw [← div_eq_inv_mul, ← hQ_int, hrat_right]
  rw [hw_left] at hleft
  rw [hw_right] at hright
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  refine (hleft.add hright).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos hsin)] with s hs
  exact (integral_circle_shift_split α hf_int
    (angularChordPoint_mem_unitDisk θ₀ hγ0 hγπ hs.1 hs.2) θ₀).symm

/-- **Corollary (Harmonic and normal cases of Theorem 1.3)**: when $\alpha = 0$ (the classical
harmonic Poisson integral) or $\gamma = \pi / 2$ (radial/normal approach), the angular jump weight
simplifies so that
$$\lim_{s \to 0^+} P_\alpha[f](z(s))
  = \frac{\gamma}{\pi} L_- + \left(1 - \frac{\gamma}{\pi}\right) L_+,$$
matching the formula stated in Theorem 1.3 of `arXiv:2410.12137`. -/
theorem theorem_1_3_harmonic_or_normal {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf_int : CircleIntegrable f 0 1)
    (hbdd : ∃ M : ℝ, ∀ ζ ∈ unitCircle, ‖f ζ‖ ≤ M)
    (θ₀ : ℝ) {L_pos L_neg : ℂ}
    (hpos : Tendsto (fun θ ↦ f (circleMap 0 1 θ)) (𝓝[>] θ₀) (𝓝 L_pos))
    (hneg : Tendsto (fun θ ↦ f (circleMap 0 1 θ)) (𝓝[<] θ₀) (𝓝 L_neg))
    {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π)
    (hcase : α = 0 ∨ γ = π / 2) :
    Tendsto (fun s ↦ alphaPoissonIntegral α f (angularChordPoint θ₀ γ s)) (𝓝[>] 0)
      (𝓝 (((γ / π : ℝ) : ℂ) * L_neg + ((1 - γ / π : ℝ) : ℂ) * L_pos)) := by
  have hmain := theorem_1_3_repaired hα hf_int hbdd θ₀ hpos hneg hγ0 hγπ
  rcases hcase with rfl | rfl
  · have hw := alphaJumpWeight_zero γ
    have h1 : 1 / 2 + alphaJumpWeight 0 γ = γ / π := by linarith
    have h2 : 1 / 2 - alphaJumpWeight 0 γ = 1 - γ / π := by linarith
    rwa [h1, h2] at hmain
  · have hw := alphaJumpWeight_pi_div_two α
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have h1 : 1 / 2 + alphaJumpWeight α (π / 2) = (π / 2) / π := by
      rw [hw]; field_simp [hpi]; ring
    have h2 : 1 / 2 - alphaJumpWeight α (π / 2) = 1 - (π / 2) / π := by
      rw [hw]; field_simp [hpi]; ring
    rwa [h1, h2] at hmain

/-! ### Explicit counterexample to the uncorrected harmonic weight -/

/-- Step function on $\mathbb{C}$ taking value $1$ on the open upper semicircle
$\{e^{it} : t \in (0, \pi)\}$ and $0$ on the lower semicircle $\{e^{it} : t \in [\pi, 2\pi)\}$. -/
def jumpCounterexampleFn (z : ℂ) : ℂ :=
  if 0 < z.im then 1 else 0

/-- On $[0, 2\pi)$, `jumpCounterexampleFn (circleMap 0 1 t)` equals `1` for $t \in (0, \pi)$ and
`0` otherwise. -/
theorem jumpCounterexampleFn_circleMap_eq {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2 * π) :
    jumpCounterexampleFn (circleMap 0 1 t) = if 0 < t ∧ t < π then 1 else 0 := by
  have him : (circleMap 0 1 t).im = Real.sin t := by
    simp [circleMap, Complex.exp_ofReal_mul_I_im]
  dsimp only [jumpCounterexampleFn]
  rw [him]
  by_cases h : 0 < t ∧ t < π
  · have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hsin hnot,
      ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
  · have hsin : ¬ 0 < Real.sin t := by
      rw [not_and_or] at h
      rcases h with hle | hge
      · have ht_eq : t = 0 := le_antisymm (not_lt.mp hle) ht0
        simp [ht_eq]
      · have hpi_le : π ≤ t := not_lt.mp hge
        have hsin_eq : Real.sin t = -Real.sin (t - π) := by
          have := Real.sin_add (t - π) π
          simp only [sub_add_cancel, Real.sin_pi, mul_zero, Real.cos_pi, mul_neg, mul_one,
            add_zero] at this
          exact this
        have hnonneg : 0 ≤ Real.sin (t - π) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hsin,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Exact evaluation $W_2(\pi / 4) = -\left(\frac{1}{4} + \frac{1}{2\pi}\right)$. -/
theorem alphaJumpWeight_two_pi_div_four :
    alphaJumpWeight 2 (π / 4) = -(1 / 4 + 1 / (2 * π)) := by
  rw [alphaJumpWeight_def]
  have hcos2 : (fun ψ : ℝ ↦ (Real.cos ψ) ^ (2 : ℝ)) = fun ψ : ℝ ↦ Real.cos ψ ^ 2 := by
    ext ψ; exact Real.rpow_two (Real.cos ψ)
  rw [hcos2, integral_cos_sq, integral_cos_sq]
  rw [show π / 4 - π / 2 = -(π / 4) by ring]
  have hcos_neg : Real.cos (-(π / 4)) = √2 / 2 := by
    rw [Real.cos_neg, Real.cos_pi_div_four]
  have hsin_neg : Real.sin (-(π / 4)) = -(√2 / 2) := by
    rw [Real.sin_neg, Real.sin_pi_div_four]
  have hcos_half : Real.cos (π / 2) = 0 := Real.cos_pi_div_two
  have hcos_neg_half : Real.cos (-π / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  rw [hcos_neg, hsin_neg, hcos_half, hcos_neg_half]
  simp only [Real.cos_zero, Real.sin_zero, mul_zero, sub_zero, zero_mul]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hnum : (√2 / 2 * -(√2 / 2) + -(π / 4)) / 2 = -(1 / 4 + π / 8) := by
    nlinarith [hsq2]
  have hden : (0 + π / 2 - -π / 2) / 2 = π / 2 := by ring
  rw [hnum, hden]
  field_simp [hpi]
  ring

/-- **Counterexample to the uncorrected harmonic weight in Theorem 1.3**: for $\alpha = 2$,
$\theta_0 = 0$, $\gamma = \pi / 4$, and $f(e^{it}) = \mathbf{1}_{(0, \pi)}(t)$ on $[0, 2\pi)$, all
hypotheses of Theorem 1.3 hold with $L_+ = 1 \neq 0 = L_-$, while the angular chord limit is
$$\lim_{s \to 0^+} P_2[f](1 + s i e^{i\pi/4}) = \frac{3}{4} + \frac{1}{2\pi} \neq \frac{3}{4}.$$ -/
theorem theorem_1_3_counterexample :
    (∀ t ∈ Ico (0 : ℝ) (2 * π),
      jumpCounterexampleFn (circleMap 0 1 t) = if 0 < t ∧ t < π then 1 else 0) ∧
    CircleIntegrable jumpCounterexampleFn 0 1 ∧
    (∃ M : ℝ, ∀ ζ ∈ unitCircle, ‖jumpCounterexampleFn ζ‖ ≤ M) ∧
    Tendsto (fun θ ↦ jumpCounterexampleFn (circleMap 0 1 θ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) ∧
    Tendsto (fun θ ↦ jumpCounterexampleFn (circleMap 0 1 θ)) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℂ)) ∧
    (1 : ℂ) ≠ (0 : ℂ) ∧
    Tendsto (fun s ↦ alphaPoissonIntegral 2 jumpCounterexampleFn (angularChordPoint 0 (π / 4) s))
      (𝓝[>] 0) (𝓝 ((3 / 4 + 1 / (2 * π) : ℂ))) ∧
    ((3 / 4 + 1 / (2 * π) : ℂ) ≠
      (((π / 4) / π : ℝ) : ℂ) * (0 : ℂ) + ((1 - (π / 4) / π : ℝ) : ℂ) * (1 : ℂ)) ∧
    ((3 / 4 + 1 / (2 * π) : ℂ) ≠ (3 / 4 : ℂ)) := by
  have hf_eq : ∀ t ∈ Ico (0 : ℝ) (2 * π),
      jumpCounterexampleFn (circleMap 0 1 t) = if 0 < t ∧ t < π then 1 else 0 :=
    fun _ ht ↦ jumpCounterexampleFn_circleMap_eq ht.1 ht.2
  have hf_bdd : ∃ M : ℝ, ∀ ζ ∈ unitCircle, ‖jumpCounterexampleFn ζ‖ ≤ M := by
    refine ⟨1, fun ζ _ ↦ ?_⟩
    dsimp only [jumpCounterexampleFn]
    split_ifs <;> simp
  have hf_int : CircleIntegrable jumpCounterexampleFn 0 1 := by
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hmeas_set : MeasurableSet {t : ℝ | 0 < (circleMap 0 1 t).im} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hmeas : Measurable (fun t : ℝ ↦ jumpCounterexampleFn (circleMap 0 1 t)) :=
      Measurable.ite hmeas_set measurable_const measurable_const
    refine Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hmeas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    dsimp only [jumpCounterexampleFn]
    split_ifs <;> simp
  have hpos :
      Tendsto (fun θ ↦ jumpCounterexampleFn (circleMap 0 1 θ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    have hsin : 0 < (circleMap 0 1 θ).im := by
      simpa [circleMap, Complex.exp_ofReal_mul_I_im] using Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    dsimp only [jumpCounterexampleFn]
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hsin hnot).symm
  have hneg :
      Tendsto (fun θ ↦ jumpCounterexampleFn (circleMap 0 1 θ)) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)] with θ hθ
    have hsin : ¬ 0 < (circleMap 0 1 θ).im := by
      have him : (circleMap 0 1 θ).im = Real.sin θ := by
        simp [circleMap, Complex.exp_ofReal_mul_I_im]
      rw [him]
      have hsin_neg : 0 < Real.sin (-θ) :=
        Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hθ.2) (by linarith [hθ.1])
      rw [Real.sin_neg] at hsin_neg
      linarith
    dsimp only [jumpCounterexampleFn]
    exact (ite_eq_right_iff.mpr fun hp ↦ absurd hp hsin).symm
  have hlim := theorem_1_3_repaired (by norm_num : (-1 : ℝ) < 2) hf_int hf_bdd 0 hpos hneg
    (by positivity : (0 : ℝ) < π / 4) (by linarith [Real.pi_pos])
  rw [alphaJumpWeight_two_pi_div_four] at hlim
  have hval_eq :
      ((1 / 2 + -(1 / 4 + 1 / (2 * π)) : ℝ) : ℂ) * (0 : ℂ) +
        ((1 / 2 - -(1 / 4 + 1 / (2 * π)) : ℝ) : ℂ) * (1 : ℂ) =
      (3 / 4 + 1 / (2 * π) : ℂ) := by
    push_cast; ring
  rw [hval_eq] at hlim
  have hne_34 : (3 / 4 + 1 / (2 * π) : ℂ) ≠ (3 / 4 : ℂ) := by
    intro heq
    have hre := congrArg Complex.re heq
    have hre_lhs : (3 / 4 + 1 / (2 * π) : ℂ).re = 3 / 4 + 1 / (2 * π) := by
      norm_num [Complex.add_re, Complex.div_ofReal_re]
    have hre_rhs : (3 / 4 : ℂ).re = 3 / 4 := by norm_num
    rw [hre_lhs, hre_rhs] at hre
    have hpos_term : 0 < 1 / (2 * π) := by positivity
    linarith
  have hpaper_eq :
      (((π / 4) / π : ℝ) : ℂ) * (0 : ℂ) + ((1 - (π / 4) / π : ℝ) : ℂ) * (1 : ℂ) = (3 / 4 : ℂ) := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hr : (1 - (π / 4) / π : ℝ) = 3 / 4 := by field_simp [hpi]; ring
    rw [hr]; push_cast; ring
  refine ⟨hf_eq, hf_int, hf_bdd, hpos, hneg, one_ne_zero, hlim, ?_, hne_34⟩
  rw [hpaper_eq]
  exact hne_34

end Papers.arxiv_2410_12137
