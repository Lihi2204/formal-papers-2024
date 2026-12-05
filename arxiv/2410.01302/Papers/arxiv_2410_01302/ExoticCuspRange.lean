module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\\mathrm{SL}(2,\\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2410_01302.BulkExtensionExamples
public import Papers.arxiv_2410_01302.Uniformisation
public import Papers.arxiv_2410_01302.VirasoroExoticOrbits

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Range of the Exotic Cusp Uniformisation Map $z_{L_{+,1}}$ (Appendix C)

Formalization of Appendix C (`main.tex:5832–5986`, including `fig:cst_rho_curves_par`) of Blau
and Youmans (`arXiv:2410.01302v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- Turning-point analysis of constant-$\rho$ curves $\gamma_\rho(\varphi) = z_{L_{+,1}}(\rho,
  \varphi)$, boundary extrema at $\varphi \in \{0, \pm\pi\}$, horizontal and vertical tangent
  points $\pm\varphi_*(\rho) \to \pm\pi$, and horizontal divergence
  $\mathrm{Re}(\gamma_\rho(\pm\varphi_*)) \to \pm\infty$.

## Source correspondence & formalization notes

- `main.tex` Appendix C (lines 5832–5986).
- **App. C eq. (C.6) (`main.tex:5877`)**: reverses $\frac{1}{2} e^{-\rho} F'(\varphi_+)$ sign
  from $-$ to $+$ (`erratum_eq_C6_sign`; repaired in `re_exoticCuspCurve_phiStar`).
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Set
open scoped ComplexConjugate ContDiff Topology

private lemma hasDerivAt_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (hf.differentiable (by simp)).differentiableAt.hasDerivAt
private lemma cdiv_re_im (a b c d : ℝ) :
    (((a : ℂ) + Complex.I * b) / ((c : ℂ) + Complex.I * d)).re =
      (a * c + b * d) / (c ^ 2 + d ^ 2) ∧
    (((a : ℂ) + Complex.I * b) / ((c : ℂ) + Complex.I * d)).im =
      (b * c - a * d) / (c ^ 2 + d ^ 2) ∧
    Complex.normSq ((c : ℂ) + Complex.I * d) = c ^ 2 + d ^ 2 := by
  have hns : Complex.normSq ((c : ℂ) + Complex.I * d) = c ^ 2 + d ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  exact ⟨by rw [Complex.div_re, hns]; simp; ring, by rw [Complex.div_im, hns]; simp; ring, hns⟩
/-! ### Appendix C: Range of $z_{L_{+,1}}$ -/

/-- Standard Hill basis for the deformed exotic parabolic representative $L_{+,1}$ ($s=t=n=1$). -/
noncomputable def exoticCuspBasis : ODE.HillBasis (exoticParPotDeformed 1 1 1) :=
  exoticParBasis 1 1 1 le_rfl (by simp only [Nat.cast_one, mul_one]; linarith [Real.pi_pos])
theorem exoticCuspBasis_def : exoticCuspBasis = exoticParBasis 1 1 1 le_rfl
    (by simp only [Nat.cast_one, mul_one]; linarith [Real.pi_pos]) := by rfl
/-- Constant-$\rho$ curve $\gamma_\rho(\varphi) = z_{L_{+,1}}(\rho, \varphi)$ (`main.tex:5836`). -/
noncomputable def exoticCuspCurve (ρ φ : ℝ) : ℂ :=
  (uniformisationMap exoticCuspBasis (ρ, φ) : ℂ)
theorem exoticCuspCurve_def :
    exoticCuspCurve = fun ρ φ ↦ (uniformisationMap exoticCuspBasis (ρ, φ) : ℂ) := by rfl
@[simp, grind =] theorem exoticCuspCurve_apply (ρ φ : ℝ) :
    exoticCuspCurve ρ φ = (uniformisationMap exoticCuspBasis (ρ, φ) : ℂ) := by rfl
private lemma exoticParDenom_one_apply (φ : ℝ) :
    exoticParDenom 1 1 1 φ = 1 / 2 + 1 / (2 * Real.pi) * Real.cos (φ / 2) ^ 2 := by
  simp [exoticParDenom_apply]
private lemma exoticParDenom_one_pos (φ : ℝ) : 0 < exoticParDenom 1 1 1 φ :=
  exoticParDenom_pos le_rfl (by simp; linarith [Real.pi_pos]) φ
private lemma exoticCuspBasis_psi1_apply (φ : ℝ) :
    exoticCuspBasis.ψ₁ φ = Real.cos (φ / 2) / Real.sqrt (exoticParDenom 1 1 1 φ) := by
  rw [exoticCuspBasis, exoticParBasis_ψ₁, exoticParDenom_one_apply]; simp
private lemma exoticCuspBasis_psi2_apply (φ : ℝ) :
    exoticCuspBasis.ψ₂ φ = (Real.sin (φ / 2) + 1 / (2 * Real.pi) * φ * Real.cos (φ / 2)) /
      Real.sqrt (exoticParDenom 1 1 1 φ) := by
  rw [exoticCuspBasis, exoticParBasis_ψ₂, exoticParDenom_one_apply]; simp
private lemma hasDerivAt_cos_half (x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (t / 2)) (-1 / 2 * Real.sin (x / 2)) x :=
  ((hasDerivAt_id' x).div_const 2).cos.congr_deriv (by ring)
/-- Uniform bounds $0 < L_{+,1}(\varphi) < 1 / 2$ for the deformed parabolic potential. -/
theorem exoticParPotDeformed_one_bounds (φ : ℝ) :
    0 < exoticParPotDeformed 1 1 1 φ ∧ exoticParPotDeformed 1 1 1 φ < 1 / 2 := by
  rw [exoticParPotDeformed_apply]; simp only [Nat.cast_one, one_mul, mul_one, one_pow]
  set a : ℝ := 1 / (2 * Real.pi); set c : ℝ := Real.cos (φ / 2) ^ 2
  have ha : 0 < a := by positivity
  have hlt : 3 * a < 1 / 2 := by
    dsimp [a]; rw [mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]
    linarith [Real.pi_gt_three]
  have hc0 : 0 ≤ c := sq_nonneg _; have hc1 : c ≤ 1 := Real.cos_sq_le_one _
  exact ⟨div_pos (mul_pos (by norm_num) (by nlinarith)) (by positivity),
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (a * c)])⟩
private lemma hasDerivAt_exoticCuspBasis_psi1 (φ : ℝ) :
    HasDerivAt exoticCuspBasis.ψ₁ (-Real.sin (φ / 2) /
      (4 * exoticParDenom 1 1 1 φ * Real.sqrt (exoticParDenom 1 1 1 φ))) φ := by
  have hc := hasDerivAt_cos_half φ; have hdp := exoticParDenom_one_pos φ
  rw [exoticParDenom_one_apply] at hdp
  rw [show exoticCuspBasis.ψ₁ = fun x ↦ Real.cos (x / 2) / Real.sqrt (1 / 2 +
      1 / (2 * Real.pi) * Real.cos (x / 2) ^ 2) from funext fun x ↦
    exoticCuspBasis_psi1_apply x ▸ exoticParDenom_one_apply x ▸ rfl]
  refine (hc.fun_div (((hasDerivAt_const φ (1 / 2 : ℝ)).fun_add ((hc.fun_pow 2).const_mul
    (1 / (2 * Real.pi)))).sqrt hdp.ne') (Real.sqrt_pos.mpr hdp).ne').congr_deriv ?_
  rw [exoticParDenom_one_apply]
  have hsq : Real.sqrt (1 / 2 + 1 / (2 * Real.pi) * Real.cos (φ / 2) ^ 2) ^ 2 =
      1 / 2 + 1 / (2 * Real.pi) * Real.cos (φ / 2) ^ 2 := Real.sq_sqrt hdp.le
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [(Real.sqrt_pos.mpr hdp).ne', hdp.ne', Real.pi_ne_zero]
  rw [Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero]
  ring
/-- Exact derivative $\psi_1'(\varphi)$ for `exoticCuspBasis`. -/
theorem deriv_exoticCuspBasis_psi1 (φ : ℝ) : deriv exoticCuspBasis.ψ₁ φ =
    -Real.sin (φ / 2) / (4 * exoticParDenom 1 1 1 φ * Real.sqrt (exoticParDenom 1 1 1 φ)) :=
  (hasDerivAt_exoticCuspBasis_psi1 φ).deriv
private lemma hasDerivAt_exoticParFDeformed_one {φ : ℝ} (hc : Real.cos (φ / 2) ≠ 0) :
    HasDerivAt (exoticParFDeformed 1 1 1) (exoticParDenom 1 1 1 φ / Real.cos (φ / 2) ^ 2) φ := by
  have ht : HasDerivAt (fun x ↦ Real.tan (x / 2)) (1 / (2 * Real.cos (φ / 2) ^ 2)) φ :=
    ((Real.hasDerivAt_tan hc).comp φ ((hasDerivAt_id' φ).div_const 2) :
      HasDerivAt (Real.tan ∘ fun x : ℝ ↦ x / 2) _ φ).congr_deriv (by ring)
  rw [show exoticParFDeformed 1 1 1 = fun x ↦ Real.tan (x / 2) + 1 / (2 * Real.pi) * x from
    funext fun x ↦ by simp [exoticParFDeformed_apply]]
  refine (ht.fun_add ((hasDerivAt_id' φ).const_mul (1 / (2 * Real.pi)))).congr_deriv ?_
  rw [exoticParDenom_one_apply]; field_simp [hc, Real.pi_ne_zero]
/-- Exact derivative $F'(\varphi)$ of `exoticParFDeformed 1 1 1` where $\cos(\varphi/2) \ne 0$. -/
theorem deriv_exoticParFDeformed_one {φ : ℝ} (hc : Real.cos (φ / 2) ≠ 0) :
    deriv (exoticParFDeformed 1 1 1) φ = exoticParDenom 1 1 1 φ / Real.cos (φ / 2) ^ 2 :=
  (hasDerivAt_exoticParFDeformed_one hc).deriv
/-- Closed form $F''(\varphi) / F'(\varphi) = \pi \tan(\varphi/2) / (\pi + \cos^2(\varphi/2))$
for $\cos(\varphi/2) \ne 0$ (`main.tex:5861`). -/
theorem logDeriv2_exoticParFDeformed_one {φ : ℝ} (hc : Real.cos (φ / 2) ≠ 0) :
    logDeriv2 (exoticParFDeformed 1 1 1) φ =
      Real.pi * Real.tan (φ / 2) / (Real.pi + Real.cos (φ / 2) ^ 2) := by
  have hdeq : deriv (exoticParFDeformed 1 1 1) =ᶠ[𝓝 φ]
      fun x ↦ (1 / 2 : ℝ) * (Real.cos (x / 2))⁻¹ ^ 2 + 1 / (2 * Real.pi) :=
    (isOpen_ne.preimage (Real.continuous_cos.comp
      (continuous_id'.div_const 2))).eventually_mem hc |>.mono fun x hx ↦ by
      change Real.cos (x / 2) ≠ 0 at hx; dsimp only
      rw [deriv_exoticParFDeformed_one hx, exoticParDenom_one_apply]; field_simp [hx]
  have hd2 : iteratedDeriv 2 (exoticParFDeformed 1 1 1) φ =
      Real.sin (φ / 2) / (2 * Real.cos (φ / 2) ^ 3) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdeq.deriv_eq,
      (((((hasDerivAt_cos_half φ).fun_inv hc).fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
        (hasDerivAt_const φ (1 / (2 * Real.pi)))).deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, add_zero]; field_simp [hc]
  rw [logDeriv2_apply, hd2, deriv_exoticParFDeformed_one hc, exoticParDenom_one_apply,
    Real.tan_eq_sin_div_cos]
  field_simp [hc, Real.pi_ne_zero,
    (by positivity : 1 / 2 + 1 / (2 * Real.pi) * Real.cos (φ / 2) ^ 2 ≠ 0)]
private lemma deriv_div_exoticCuspBasis_psi1 {φ : ℝ} (hc : Real.cos (φ / 2) ≠ 0) :
    deriv exoticCuspBasis.ψ₁ φ / exoticCuspBasis.ψ₁ φ =
      -(1 / 2 : ℝ) * logDeriv2 (exoticParFDeformed 1 1 1) φ := by
  have hdp := exoticParDenom_one_pos φ; rw [exoticParDenom_one_apply] at hdp
  rw [deriv_exoticCuspBasis_psi1, exoticCuspBasis_psi1_apply, logDeriv2_exoticParFDeformed_one hc,
    Real.tan_eq_sin_div_cos, exoticParDenom_one_apply]
  field_simp [hc, Real.pi_ne_zero, hdp.ne', (Real.sqrt_pos.mpr hdp).ne',
    (by positivity : Real.pi + Real.cos (φ / 2) ^ 2 ≠ 0)]; ring
private lemma exoticCuspBasis_psi2_eq_mul {φ : ℝ} (hc : Real.cos (φ / 2) ≠ 0) :
    exoticCuspBasis.ψ₂ φ = exoticParFDeformed 1 1 1 φ * exoticCuspBasis.ψ₁ φ := by
  rw [exoticCuspBasis_psi2_apply, exoticCuspBasis_psi1_apply, exoticParFDeformed_apply,
    Real.tan_eq_sin_div_cos]; simp only [Nat.cast_one, one_mul, mul_one]; field_simp [hc]
private lemma deriv_exoticCuspBasis_psi2_of_cos_ne_zero {φ : ℝ} (hc : Real.cos (φ / 2) ≠ 0) :
    deriv exoticCuspBasis.ψ₂ φ = deriv (exoticParFDeformed 1 1 1) φ * exoticCuspBasis.ψ₁ φ +
      exoticParFDeformed 1 1 1 φ * deriv exoticCuspBasis.ψ₁ φ := by
  have hev : exoticCuspBasis.ψ₂ =ᶠ[𝓝 φ] exoticParFDeformed 1 1 1 * exoticCuspBasis.ψ₁ :=
    Filter.Eventually.mono ((isOpen_ne.preimage (Real.continuous_cos.comp
      (continuous_id'.div_const 2))).mem_nhds hc) fun _ hx ↦ exoticCuspBasis_psi2_eq_mul hx
  rw [deriv_exoticParFDeformed_one hc, deriv_exoticCuspBasis_psi1]
  exact hev.deriv_eq.trans ((hasDerivAt_exoticParFDeformed_one hc).mul
    (hasDerivAt_exoticCuspBasis_psi1 φ)).deriv
private lemma exoticCuspBasis_psi1_neg (φ : ℝ) : exoticCuspBasis.ψ₁ (-φ) =
    exoticCuspBasis.ψ₁ φ := by simp [exoticCuspBasis_psi1_apply, neg_div]
private lemma exoticCuspBasis_psi2_neg (φ : ℝ) : exoticCuspBasis.ψ₂ (-φ) =
    -exoticCuspBasis.ψ₂ φ := by simp [exoticCuspBasis_psi2_apply, neg_div]; ring
private lemma deriv_exoticCuspBasis_psi1_neg (φ : ℝ) : deriv exoticCuspBasis.ψ₁ (-φ) =
    -deriv exoticCuspBasis.ψ₁ φ := by simp [deriv_exoticCuspBasis_psi1, neg_div]
/-- Odd–conjugate reflection symmetry $\gamma_\rho(-\varphi) = -\overline{\gamma_\rho(\varphi)}$.
-/
theorem exoticCuspCurve_neg (ρ φ : ℝ) :
    exoticCuspCurve ρ (-φ) = -starRingEnd ℂ (exoticCuspCurve ρ φ) := by
  have h1 := (hasDerivAt_infty exoticCuspBasis.contDiff_ψ₂ (-φ)).comp φ (hasDerivAt_neg φ)
  rw [show exoticCuspBasis.ψ₂ ∘ Neg.neg = -exoticCuspBasis.ψ₂ from
    funext exoticCuspBasis_psi2_neg] at h1
  have hd2n : deriv exoticCuspBasis.ψ₂ (-φ) = deriv exoticCuspBasis.ψ₂ φ := by
    linarith [h1.unique (hasDerivAt_infty exoticCuspBasis.contDiff_ψ₂ φ).neg]
  simp only [exoticCuspCurve_apply, coe_uniformisationMap, exoticCuspBasis_psi1_neg,
    exoticCuspBasis_psi2_neg, deriv_exoticCuspBasis_psi1_neg, hd2n, map_div₀, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul, ← neg_div]
  congr 1; ring
/-- Tangent vector $\partial_\varphi \gamma_\rho(\varphi) = \dot\gamma_\rho(\varphi)$ (C.1). -/
theorem partialPhi_exoticCuspCurve (ρ φ : ℝ) :
    partialPhi (fun q ↦ exoticCuspCurve q.1 q.2) (ρ, φ) =
      ((Real.exp (2 * ρ) - exoticParPotDeformed 1 1 1 φ : ℝ) : ℂ) /
        (((Real.exp ρ * exoticCuspBasis.ψ₁ φ : ℝ) : ℂ) +
          Complex.I * deriv exoticCuspBasis.ψ₁ φ) ^ 2 := by
  simp only [exoticCuspCurve_apply, partialPhi_uniformisationMap, ← Complex.ofReal_mul]
private lemma ofReal_div_add_I_sq (a b c : ℝ) :
    ((a : ℂ) / ((b : ℂ) + Complex.I * c) ^ 2).re = a * (b ^ 2 - c ^ 2) / (b ^ 2 + c ^ 2) ^ 2 ∧
    ((a : ℂ) / ((b : ℂ) + Complex.I * c) ^ 2).im = -(2 * a * b * c) / (b ^ 2 + c ^ 2) ^ 2 := by
  rw [show (a : ℂ) / ((b : ℂ) + Complex.I * c) ^ 2 = (((a : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) /
      (((b ^ 2 - c ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * b * c : ℝ) : ℂ)) by
    push_cast; ring_nf; simp only [Complex.I_sq]; ring]
  obtain ⟨hr, hi, _⟩ := cdiv_re_im a 0 (b ^ 2 - c ^ 2) (2 * b * c)
  exact ⟨hr.trans (by congr 1 <;> ring), hi.trans (by congr 1 <;> ring)⟩
private lemma exoticCusp_re_im_nonzero (ρ φ : ℝ) :
    (Real.exp ρ * exoticCuspBasis.ψ₁ φ) ^ 2 + deriv exoticCuspBasis.ψ₁ φ ^ 2 ≠ 0 := fun h0 ↦ by
  have hdp := exoticParDenom_one_pos φ
  have h1 : exoticCuspBasis.ψ₁ φ = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (deriv exoticCuspBasis.ψ₁ φ)]))).resolve_left (Real.exp_pos ρ).ne'
  have h2 : deriv exoticCuspBasis.ψ₁ φ = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.exp ρ * exoticCuspBasis.ψ₁ φ)])
  rw [exoticCuspBasis_psi1_apply, div_eq_zero_iff, or_iff_left (by positivity)] at h1
  rw [deriv_exoticCuspBasis_psi1, div_eq_zero_iff, or_iff_left (by positivity), neg_eq_zero] at h2
  nlinarith [Real.sin_sq_add_cos_sq (φ / 2)]
private lemma exoticCusp_num_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    0 < Real.exp (2 * ρ) - exoticParPotDeformed 1 1 1 φ := by
  linarith [Real.one_le_exp (by linarith : 0 ≤ 2 * ρ), (exoticParPotDeformed_one_bounds φ).2]
/-- On $[-\pi, \pi]$ for $\rho \ge 0$, horizontal tangents ($\mathrm{Im}\,\dot\gamma_\rho = 0$)
occur precisely at $\varphi \in \{0, \pi, -\pi\}$ (`main.tex:5844–5848`). -/
theorem im_partialPhi_exoticCuspCurve_eq_zero_iff {ρ : ℝ} (hρ : 0 ≤ ρ) {φ : ℝ}
    (hφ : φ ∈ Icc (-Real.pi) Real.pi) :
    (partialPhi (fun q ↦ exoticCuspCurve q.1 q.2) (ρ, φ)).im = 0 ↔
      φ = 0 ∨ φ = Real.pi ∨ φ = -Real.pi := by
  have hdp := exoticParDenom_one_pos φ; have hpi := Real.pi_pos
  rw [partialPhi_exoticCuspCurve, (ofReal_div_add_I_sq _ _ _).2, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 (exoticCusp_re_im_nonzero ρ φ)), neg_eq_zero]
  simp only [mul_eq_zero, two_ne_zero, false_or, (exoticCusp_num_pos hρ φ).ne',
    (Real.exp_pos ρ).ne', exoticCuspBasis_psi1_apply, deriv_exoticCuspBasis_psi1,
    div_eq_zero_iff, neg_eq_zero, (Real.sqrt_pos.mpr hdp).ne',
    (by positivity : 4 * exoticParDenom 1 1 1 φ * Real.sqrt (exoticParDenom 1 1 1 φ) ≠ 0),
    or_false]
  refine ⟨fun h ↦ h.elim (fun hc ↦ Or.inr (by
    by_contra hne; push Not at hne
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [lt_of_le_of_ne hφ.1 hne.2.symm],
      by linarith [lt_of_le_of_ne hφ.2 hne.1]⟩).ne' hc)) fun hs ↦ Or.inl <| by
    linarith [Real.strictMonoOn_sin.injOn ⟨by linarith [hφ.1, hpi], by linarith [hφ.2, hpi]⟩
      ⟨by linarith [hpi], by linarith [hpi]⟩ (hs.trans Real.sin_zero.symm)],
    fun h ↦ by rcases h with rfl | rfl | rfl <;> simp [neg_div, Real.cos_pi_div_two]⟩
/-- Rightward tangent at $\varphi = 0$ (`Min` in `fig:cst_rho_curves_par`). -/
theorem partialPhi_exoticCuspCurve_zero_re_pos {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < (partialPhi (fun q ↦ exoticCuspCurve q.1 q.2) (ρ, 0)).re := by
  have hψ1 : exoticCuspBasis.ψ₁ 0 ≠ 0 := exoticCuspBasis_psi1_apply 0 ▸
    div_ne_zero (by simp) (Real.sqrt_pos.mpr (exoticParDenom_one_pos 0)).ne'
  rw [partialPhi_exoticCuspCurve, (ofReal_div_add_I_sq _ _ _).1, deriv_exoticCuspBasis_psi1]
  simp only [zero_div, Real.sin_zero, neg_zero, zero_pow two_ne_zero, sub_zero, add_zero]
  have hsq : 0 < (Real.exp ρ * exoticCuspBasis.ψ₁ 0) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (Real.exp_pos ρ).ne' hψ1)
  exact div_pos (mul_pos (exoticCusp_num_pos hρ 0) hsq) (pow_pos hsq 2)
/-- Leftward tangent at $\varphi = \pm\pi$ (`VR`, `VL` in `fig:cst_rho_curves_par`). -/
theorem partialPhi_exoticCuspCurve_pi_re_neg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (partialPhi (fun q ↦ exoticCuspCurve q.1 q.2) (ρ, Real.pi)).re < 0 ∧
    (partialPhi (fun q ↦ exoticCuspCurve q.1 q.2) (ρ, -Real.pi)).re < 0 := by
  have hd : deriv exoticCuspBasis.ψ₁ Real.pi ≠ 0 := by
    have := exoticParDenom_one_pos Real.pi
    rw [deriv_exoticCuspBasis_psi1, Real.sin_pi_div_two]; positivity
  refine ⟨?_, ?_⟩ <;>
  · rw [partialPhi_exoticCuspCurve, (ofReal_div_add_I_sq _ _ _).1]
    try rw [exoticCuspBasis_psi1_neg, deriv_exoticCuspBasis_psi1_neg, neg_sq]
    simp only [exoticCuspBasis_psi1_apply, Real.cos_pi_div_two, zero_div, mul_zero,
      zero_pow two_ne_zero, zero_sub, zero_add]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (exoticCusp_num_pos hρ _)
      (neg_lt_zero.mpr (sq_pos_of_ne_zero hd))) (pow_pos (sq_pos_of_ne_zero hd) 2)
/-- Unique turning-point parameter $\varphi_*(\rho) \in (0, \pi)$ solving
$\frac{1}{2} F''(\varphi)/F'(\varphi) = e^\rho$ (`main.tex:5855–5863`). -/
theorem existsUnique_exoticCuspPhiStar (ρ : ℝ) :
    ∃! φ ∈ Ioo (0 : ℝ) Real.pi,
      (1 / 2 : ℝ) * logDeriv2 (exoticParFDeformed 1 1 1) φ = Real.exp ρ := by
  let g : ℝ → ℝ := fun φ ↦ Real.pi * Real.tan (φ / 2) / (2 * (Real.pi + Real.cos (φ / 2) ^ 2))
  have hg (φ : ℝ) (hc : Real.cos (φ / 2) ≠ 0) :
      g φ = (1 / 2 : ℝ) * logDeriv2 (exoticParFDeformed 1 1 1) φ := by
    rw [logDeriv2_exoticParFDeformed_one hc]; dsimp [g]
    field_simp [(by positivity : Real.pi + Real.cos (φ / 2) ^ 2 ≠ 0)]
  have hpi := Real.pi_pos
  have hcp {x : ℝ} (h1 : 0 ≤ x) (h2 : x < Real.pi) : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h1, hpi], by linarith [h2]⟩
  have hmono : StrictMonoOn g (Ico 0 Real.pi) := fun x hx y hy hxy ↦ by
    have htan := Real.strictMonoOn_tan ⟨by linarith [hx.1, hpi], by linarith [hx.2]⟩
      ⟨by linarith [hy.1, hpi], by linarith [hy.2]⟩ (by linarith : x / 2 < y / 2)
    have htx0 := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (x := x / 2)
      (by linarith [hx.1]) (by linarith [hx.2])
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hy.2])
      (by linarith : x / 2 ≤ y / 2)
    have hcy := (hcp hy.1 hy.2).le; have hdy : 0 < 2 * (Real.pi + Real.cos (y / 2) ^ 2) := by
      positivity
    exact (div_le_div_of_nonneg_left (mul_nonneg hpi.le htx0) hdy (by nlinarith)).trans_lt
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left htan hpi) hdy)
  set b : ℝ := 2 * Real.arctan (4 * Real.exp ρ)
  have hbpi : b < Real.pi := by linarith [Real.arctan_lt_pi_div_two (4 * Real.exp ρ)]
  have hcont : ContinuousOn g (Icc 0 b) :=
    (continuousOn_const.mul (Real.continuousOn_tan.comp (continuous_id'.div_const 2).continuousOn
      fun x (hx : x ∈ Icc 0 b) ↦ (hcp hx.1 (lt_of_le_of_lt hx.2 hbpi)).ne')).div
      (Continuous.continuousOn (by continuity)) fun _ _ ↦ by positivity
  have hb : Real.exp ρ ≤ g b := by
    dsimp [g]; rw [show b / 2 = Real.arctan (4 * Real.exp ρ) by ring, Real.tan_arctan,
      le_div_iff₀ (by positivity)]
    nlinarith [Real.cos_sq_le_one (Real.arctan (4 * Real.exp ρ)), Real.pi_gt_three,
      Real.exp_pos ρ]
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := intermediate_value_Icc
    (mul_pos two_pos (Real.arctan_pos.mpr (by positivity))).le hcont
    ⟨by simp [g, (Real.exp_pos ρ).le], hb⟩
  have hφ_Ioo : φ ∈ Ioo 0 Real.pi := ⟨lt_of_le_of_ne hφ_mem.1 fun h0 ↦
    absurd (by simpa [g, ← h0] using hφ_eq.symm) (Real.exp_pos ρ).ne',
    lt_of_le_of_lt hφ_mem.2 hbpi⟩
  refine ⟨φ, ⟨hφ_Ioo, (hg φ (hcp hφ_Ioo.1.le hφ_Ioo.2).ne').symm.trans hφ_eq⟩,
    fun ψ ⟨hψ, hψ_eq⟩ ↦ hmono.injOn ⟨hψ.1.le, hψ.2⟩ ⟨hφ_Ioo.1.le, hφ_Ioo.2⟩
      (by rw [hg ψ (hcp hψ.1.le hψ.2).ne', hψ_eq, ← hφ_eq])⟩
/-- Positive vertical-tangent coordinate $\varphi_*(\rho) \in (0, \pi)$ (`main.tex:5863`). -/
noncomputable def exoticCuspPhiStar (ρ : ℝ) : ℝ :=
  Classical.choose (existsUnique_exoticCuspPhiStar ρ).exists
theorem exoticCuspPhiStar_mem_Ioo (ρ : ℝ) : exoticCuspPhiStar ρ ∈ Ioo (0 : ℝ) Real.pi :=
  (Classical.choose_spec (existsUnique_exoticCuspPhiStar ρ).exists).1
theorem half_logDeriv2_exoticCuspPhiStar (ρ : ℝ) :
    (1 / 2 : ℝ) * logDeriv2 (exoticParFDeformed 1 1 1) (exoticCuspPhiStar ρ) = Real.exp ρ :=
  (Classical.choose_spec (existsUnique_exoticCuspPhiStar ρ).exists).2
private lemma cos_half_exoticCuspPhiStar_pos (ρ : ℝ) : 0 < Real.cos (exoticCuspPhiStar ρ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(exoticCuspPhiStar_mem_Ioo ρ).1, Real.pi_pos],
    by linarith [(exoticCuspPhiStar_mem_Ioo ρ).2]⟩
/-- Exact relation $\psi_1'(\varphi_*) = -e^\rho \psi_1(\varphi_*)$ (cf. eq. (C.3)). -/
theorem deriv_psi1_exoticCuspPhiStar (ρ : ℝ) :
    deriv exoticCuspBasis.ψ₁ (exoticCuspPhiStar ρ) =
      -(Real.exp ρ * exoticCuspBasis.ψ₁ (exoticCuspPhiStar ρ)) := by
  have hψ1 : exoticCuspBasis.ψ₁ (exoticCuspPhiStar ρ) ≠ 0 := exoticCuspBasis_psi1_apply _ ▸
    (div_pos (cos_half_exoticCuspPhiStar_pos ρ)
      (Real.sqrt_pos.mpr (exoticParDenom_one_pos _))).ne'
  rw [← div_mul_cancel₀ (deriv exoticCuspBasis.ψ₁ (exoticCuspPhiStar ρ)) hψ1,
    deriv_div_exoticCuspBasis_psi1 (cos_half_exoticCuspPhiStar_pos ρ).ne', neg_mul,
    half_logDeriv2_exoticCuspPhiStar, neg_mul]
private lemma half_logDeriv2_pos_of_eq_exp {θ : ℝ} (hlo : -Real.pi ≤ θ)
    (hc : Real.cos (θ / 2) ≠ 0) {ρ : ℝ}
    (heq : (1 / 2 : ℝ) * logDeriv2 (exoticParFDeformed 1 1 1) θ = Real.exp ρ) : 0 < θ := by
  by_contra hle; push Not at hle
  have := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
    (Real.tan_nonpos_of_nonpos_of_neg_pi_div_two_le (x := θ / 2) (by linarith) (by linarith)))
    (by positivity : 0 ≤ Real.pi + Real.cos (θ / 2) ^ 2)
  rw [logDeriv2_exoticParFDeformed_one hc] at heq; linarith [Real.exp_pos ρ]
/-- On $[-\pi, \pi]$ for $\rho \ge 0$, vertical tangents ($\mathrm{Re}\,\dot\gamma_\rho = 0$)
occur precisely at $\varphi = \pm\varphi_*(\rho)$ (`main.tex:5849–5863`). -/
theorem re_partialPhi_exoticCuspCurve_eq_zero_iff {ρ : ℝ} (hρ : 0 ≤ ρ) {φ : ℝ}
    (hφ : φ ∈ Icc (-Real.pi) Real.pi) :
    (partialPhi (fun q ↦ exoticCuspCurve q.1 q.2) (ρ, φ)).re = 0 ↔
      φ = exoticCuspPhiStar ρ ∨ φ = -exoticCuspPhiStar ρ := by
  have ha := exoticCusp_num_pos hρ φ; have hbc := exoticCusp_re_im_nonzero ρ φ
  rw [partialPhi_exoticCuspCurve, (ofReal_div_add_I_sq _ _ _).1, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 hbc), mul_eq_zero, or_iff_right ha.ne', sub_eq_zero]
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have hc0 : Real.cos (φ / 2) ≠ 0 := fun hc ↦ hbc <| by
      rw [exoticCuspBasis_psi1_apply, hc, zero_div, mul_zero] at heq ⊢; linarith
    have hgt : -Real.pi < φ := lt_of_le_of_ne hφ.1 fun h ↦ hc0 (by simp [← h, neg_div])
    have hlt : φ < Real.pi := lt_of_le_of_ne hφ.2 fun h ↦ hc0 (by simp [h])
    have hcos : 0 < Real.cos (φ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hgt, Real.pi_pos], by linarith [hlt]⟩
    have hψ1 : exoticCuspBasis.ψ₁ φ ≠ 0 := exoticCuspBasis_psi1_apply _ ▸
      (div_pos hcos (Real.sqrt_pos.mpr (exoticParDenom_one_pos φ))).ne'
    have hsq : Real.exp ρ ^ 2 = ((1 / 2 : ℝ) * logDeriv2 (exoticParFDeformed 1 1 1) φ) ^ 2 := by
      have h2 := deriv_div_exoticCuspBasis_psi1 hcos.ne'; rw [div_eq_iff hψ1] at h2
      rw [← mul_left_inj' (sq_pos_of_ne_zero hψ1).ne', ← mul_pow, heq, h2]; ring
    have huniq {θ : ℝ} (hlo : -Real.pi ≤ θ) (hhi : θ < Real.pi) (hc : Real.cos (θ / 2) ≠ 0)
        (hln : (1 / 2 : ℝ) * logDeriv2 (exoticParFDeformed 1 1 1) θ = Real.exp ρ) :
        θ = exoticCuspPhiStar ρ := (existsUnique_exoticCuspPhiStar ρ).unique
      ⟨⟨half_logDeriv2_pos_of_eq_exp hlo hc hln, hhi⟩, hln⟩
      ⟨exoticCuspPhiStar_mem_Ioo ρ, half_logDeriv2_exoticCuspPhiStar ρ⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact Or.inl (huniq hφ.1 hlt hcos.ne' hpos.symm)
    · have hcn : Real.cos (-φ / 2) ≠ 0 := by simpa [neg_div] using hcos.ne'
      refine Or.inr (by linarith [huniq (by linarith [hφ.2]) (by linarith) hcn (by
        rw [logDeriv2_exoticParFDeformed_one hcn, neg_div, Real.tan_neg, Real.cos_neg]
        rw [logDeriv2_exoticParFDeformed_one hcos.ne'] at hneg; rw [hneg]; ring)])
  · rcases h with rfl | rfl <;> simp [exoticCuspBasis_psi1_neg, deriv_exoticCuspBasis_psi1_neg,
      deriv_psi1_exoticCuspPhiStar, mul_pow]
/-- Upward/downward tangent signs at $\pm\varphi_*$ (`HR`/`HL` in `fig:cst_rho_curves_par`). -/
theorem im_partialPhi_exoticCuspCurve_phiStar_signs {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < (partialPhi (fun q ↦ exoticCuspCurve q.1 q.2) (ρ, exoticCuspPhiStar ρ)).im ∧
    (partialPhi (fun q ↦ exoticCuspCurve q.1 q.2) (ρ, -exoticCuspPhiStar ρ)).im < 0 := by
  have hψ1 : 0 < exoticCuspBasis.ψ₁ (exoticCuspPhiStar ρ) := exoticCuspBasis_psi1_apply _ ▸
    div_pos (cos_half_exoticCuspPhiStar_pos ρ) (Real.sqrt_pos.mpr (exoticParDenom_one_pos _))
  have hmul := mul_pos (Real.exp_pos ρ) hψ1
  have h1 := mul_pos (exoticCusp_num_pos hρ (exoticCuspPhiStar ρ)) (sq_pos_of_pos hmul)
  have h2 := mul_pos (exoticCusp_num_pos hρ (-exoticCuspPhiStar ρ)) (sq_pos_of_pos hmul)
  refine ⟨?_, ?_⟩
  · rw [partialPhi_exoticCuspCurve, (ofReal_div_add_I_sq _ _ _).2, deriv_psi1_exoticCuspPhiStar]
    exact div_pos (by ring_nf at h1 ⊢; linarith) (by positivity)
  · rw [partialPhi_exoticCuspCurve, (ofReal_div_add_I_sq _ _ _).2, exoticCuspBasis_psi1_neg,
      deriv_exoticCuspBasis_psi1_neg, deriv_psi1_exoticCuspPhiStar]
    exact div_neg_of_neg_of_pos (by ring_nf at h2 ⊢; linarith) (by positivity)
/-- Limit $\lim_{\rho \to \infty} \varphi_*(\rho) = \pi$ (`main.tex:5864`). -/
theorem tendsto_exoticCuspPhiStar_atTop : Tendsto exoticCuspPhiStar atTop (𝓝 Real.pi) := by
  have hle : ∀ ρ : ℝ, 2 * Real.arctan (2 * Real.exp ρ) ≤ exoticCuspPhiStar ρ := fun ρ ↦ by
    have hm := exoticCuspPhiStar_mem_Ioo ρ; have h1 := half_logDeriv2_exoticCuspPhiStar ρ
    rw [logDeriv2_exoticParFDeformed_one (cos_half_exoticCuspPhiStar_pos ρ).ne'] at h1
    have htan : 2 * Real.exp ρ ≤ Real.tan (exoticCuspPhiStar ρ / 2) := by
      have h2 : Real.pi * Real.tan (exoticCuspPhiStar ρ / 2) =
          2 * Real.exp ρ * (Real.pi + Real.cos (exoticCuspPhiStar ρ / 2) ^ 2) := by
        rw [← h1]
        field_simp [(by positivity : Real.pi + Real.cos (exoticCuspPhiStar ρ / 2) ^ 2 ≠ 0)]
      nlinarith [Real.pi_pos, Real.exp_pos ρ, sq_nonneg (Real.cos (exoticCuspPhiStar ρ / 2))]
    have h2 := Real.arctan_mono htan
    rw [Real.arctan_tan (by linarith [hm.1, Real.pi_pos]) (by linarith [hm.2])] at h2; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hle
    fun ρ ↦ (exoticCuspPhiStar_mem_Ioo ρ).2.le
  rw [show Real.pi = 2 * (Real.pi / 2) by ring]
  exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (Real.tendsto_exp_atTop.const_mul_atTop two_pos)).const_mul 2
/-- Special values $\gamma_\rho(0)$, $\gamma_\rho(\pi)$, and $\gamma_\rho(-\pi)$ (`main.tex:5868`).
-/
theorem exoticCuspCurve_special_values (ρ : ℝ) :
    exoticCuspCurve ρ 0 = Complex.I * Real.exp (-ρ) * (1 / (2 * Real.pi) + 1 / 2) ∧
    exoticCuspCurve ρ Real.pi = 1 / 2 + 2 * Complex.I * Real.exp ρ ∧
    exoticCuspCurve ρ (-Real.pi) = -(1 / 2) + 2 * Complex.I * Real.exp ρ := by
  have hden0 : 0 < 1 / 2 + 1 / (2 * Real.pi) := by positivity
  have hsqd : Real.sqrt (1 / 2 + 1 / (2 * Real.pi)) ^ 2 = 1 / 2 + 1 / (2 * Real.pi) :=
    Real.sq_sqrt hden0.le
  have hψ2d : deriv exoticCuspBasis.ψ₂ 0 = Real.sqrt (1 / 2 + 1 / (2 * Real.pi)) := by
    rw [deriv_exoticCuspBasis_psi2_of_cos_ne_zero (by simp), deriv_exoticParFDeformed_one (by simp),
      exoticCuspBasis_psi1_apply, deriv_exoticCuspBasis_psi1, exoticParDenom_one_apply]
    simp only [zero_div, Real.cos_zero, Real.sin_zero, one_pow, mul_one,
      neg_zero, mul_zero, add_zero]
    field_simp [(Real.sqrt_pos.mpr hden0).ne']
    rw [Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero]
  have hs2 : Real.sqrt (1 / 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hpi : exoticCuspCurve ρ Real.pi = 1 / 2 + 2 * Complex.I * Real.exp ρ := by
    have hnum : HasDerivAt (fun x ↦ Real.sin (x / 2) + 1 / (2 * Real.pi) * x * Real.cos (x / 2))
        (-1 / 4) Real.pi := ((((hasDerivAt_id' Real.pi).div_const 2).sin).fun_add
      (((hasDerivAt_id' Real.pi).const_mul (1 / (2 * Real.pi))).mul
        (hasDerivAt_cos_half Real.pi))).congr_deriv (by
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; field_simp [Real.pi_ne_zero]; ring)
    have hden : HasDerivAt (fun x ↦ Real.sqrt (exoticParDenom 1 1 1 x)) 0 Real.pi := by
      simpa [exoticParDenom_one_apply, Real.cos_pi_div_two] using
        ((hasDerivAt_const Real.pi (1 / 2 : ℝ)).fun_add (((hasDerivAt_cos_half Real.pi).fun_pow
          2).const_mul (1 / (2 * Real.pi)))).sqrt (by positivity)
    have hd2pi : deriv exoticCuspBasis.ψ₂ Real.pi = -(1 / 2) * Real.sqrt (1 / 2) := by
      rw [funext exoticCuspBasis_psi2_apply,
        (hnum.fun_div hden (Real.sqrt_pos.mpr (exoticParDenom_one_pos Real.pi)).ne').deriv,
        exoticParDenom_one_apply, Real.sin_pi_div_two, Real.cos_pi_div_two]
      simp only [zero_pow two_ne_zero, mul_zero, add_zero, sub_zero]
      field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]; ring
    rw [exoticCuspCurve_apply, coe_uniformisationMap, exoticCuspBasis_psi1_apply,
      exoticCuspBasis_psi2_apply, deriv_exoticCuspBasis_psi1, hd2pi, exoticParDenom_one_apply]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_pow two_ne_zero, mul_zero,
      add_zero, zero_div, Complex.ofReal_zero]; push_cast; field_simp [Complex.I_ne_zero, hs2]
    rw [show ((Real.sqrt (1 / 2) : ℝ) : ℂ) ^ 2 = ((1 / 2 : ℝ) : ℂ) from by
      exact_mod_cast Real.sq_sqrt (by norm_num)]; ring_nf; simp [Complex.I_sq]; ring
  refine ⟨?_, hpi, by rw [exoticCuspCurve_neg, hpi]; simp only [map_add, map_mul, map_div₀,
    map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring⟩
  rw [exoticCuspCurve_apply, coe_uniformisationMap, exoticCuspBasis_psi1_apply,
    exoticCuspBasis_psi2_apply, deriv_exoticCuspBasis_psi1, hψ2d, exoticParDenom_one_apply,
    Real.exp_neg]
  simp only [zero_div, Real.cos_zero, Real.sin_zero, one_pow, mul_one, mul_zero, add_zero,
    zero_add, neg_zero, Complex.ofReal_zero]
  push_cast; field_simp [Real.exp_ne_zero ρ, (Real.sqrt_pos.mpr hden0).ne']
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast
  field_simp [Real.pi_ne_zero]; ring
/-- Exact real part $\mathrm{Re}(\gamma_\rho(\pm\varphi_*)) = F(\pm\varphi_*) \mp \frac{1}{2}
e^{-\rho} F'(\pm\varphi_*)$ (repairing the $\pm$ sign in eq. (C.6), `main.tex:5877`). -/
theorem re_exoticCuspCurve_phiStar (ρ : ℝ) :
    (exoticCuspCurve ρ (exoticCuspPhiStar ρ)).re =
      exoticParFDeformed 1 1 1 (exoticCuspPhiStar ρ) -
        (1 / 2 : ℝ) * Real.exp (-ρ) * deriv (exoticParFDeformed 1 1 1) (exoticCuspPhiStar ρ) ∧
    (exoticCuspCurve ρ (-exoticCuspPhiStar ρ)).re =
      exoticParFDeformed 1 1 1 (-exoticCuspPhiStar ρ) +
        (1 / 2 : ℝ) * Real.exp (-ρ) * deriv (exoticParFDeformed 1 1 1) (-exoticCuspPhiStar ρ) := by
  set φs := exoticCuspPhiStar ρ; have hc := (cos_half_exoticCuspPhiStar_pos ρ).ne'
  have hψ1 : exoticCuspBasis.ψ₁ φs ≠ 0 := exoticCuspBasis_psi1_apply φs ▸
    div_ne_zero hc (Real.sqrt_pos.mpr (exoticParDenom_one_pos φs)).ne'
  have hre : (exoticCuspCurve ρ φs).re = exoticParFDeformed 1 1 1 φs -
      (1 / 2 : ℝ) * Real.exp (-ρ) * deriv (exoticParFDeformed 1 1 1) φs := by
    rw [exoticCuspCurve_apply, coe_uniformisationMap]; dsimp only
    rw [exoticCuspBasis_psi2_eq_mul hc, deriv_exoticCuspBasis_psi2_of_cos_ne_zero hc,
      deriv_psi1_exoticCuspPhiStar]; simp only [← Complex.ofReal_mul]
    rw [(cdiv_re_im _ _ _ _).1, Real.exp_neg]; field_simp [Real.exp_ne_zero ρ, hψ1]; ring
  have hFdneg : deriv (exoticParFDeformed 1 1 1) (-φs) = deriv (exoticParFDeformed 1 1 1) φs := by
    rw [deriv_exoticParFDeformed_one (by simpa [neg_div] using hc),
      deriv_exoticParFDeformed_one hc, exoticParDenom_one_apply, exoticParDenom_one_apply,
      neg_div, Real.cos_neg]
  exact ⟨hre, by rw [exoticCuspCurve_neg, Complex.neg_re, Complex.conj_re, hre, hFdneg,
    show exoticParFDeformed 1 1 1 (-φs) = -exoticParFDeformed 1 1 1 φs by
      simp [exoticParFDeformed_apply, neg_div, Real.tan_neg]; ring]; ring⟩
/-- **Erratum for eq. (C.6) (`main.tex:5877`)**: the literal $+$ sign at $\varphi_+$ disagrees
with $\mathrm{Re}(\gamma_\rho(\varphi_*))$ for every $\rho \in \mathbb{R}$. -/
theorem erratum_eq_C6_sign (ρ : ℝ) :
    (exoticCuspCurve ρ (exoticCuspPhiStar ρ)).re ≠ 1 / 2 *
      (2 * exoticParFDeformed 1 1 1 (exoticCuspPhiStar ρ) +
        Real.exp (-ρ) * deriv (exoticParFDeformed 1 1 1) (exoticCuspPhiStar ρ)) := by
  have hc := (cos_half_exoticCuspPhiStar_pos ρ).ne'
  rw [(re_exoticCuspCurve_phiStar ρ).1, deriv_exoticParFDeformed_one hc]
  have := div_pos (exoticParDenom_one_pos (exoticCuspPhiStar ρ)) (sq_pos_of_ne_zero hc)
  intro heq; have := Real.exp_pos (-ρ); nlinarith
/-- Horizontal divergence $\lim_{\rho \to \infty} \mathrm{Re}(\gamma_\rho(\pm\varphi_*(\rho))) =
\pm\infty$ (`main.tex:5882`, proved under the repaired eq. (C.6) sign). -/
theorem tendsto_re_exoticCuspCurve_phiStar :
    Tendsto (fun ρ ↦ (exoticCuspCurve ρ (exoticCuspPhiStar ρ)).re) atTop atTop ∧
    Tendsto (fun ρ ↦ (exoticCuspCurve ρ (-exoticCuspPhiStar ρ)).re) atTop atBot := by
  have hbound : ∀ᶠ ρ in atTop, (1 / 4 : ℝ) * Real.exp ρ ≤
      (exoticCuspCurve ρ (exoticCuspPhiStar ρ)).re := by
    refine (tendsto_exoticCuspPhiStar_atTop.eventually
      (le_mem_nhds (by linarith [Real.pi_pos] : 2 * Real.pi / 3 < Real.pi))).mono fun ρ hge ↦ ?_
    set s := Real.sin (exoticCuspPhiStar ρ / 2); set c := Real.cos (exoticCuspPhiStar ρ / 2)
    have hs_rfl : Real.sin (exoticCuspPhiStar ρ / 2) = s := rfl
    have hc_rfl : Real.cos (exoticCuspPhiStar ρ / 2) = c := rfl
    have hm := exoticCuspPhiStar_mem_Ioo ρ; have hc_pos := cos_half_exoticCuspPhiStar_pos ρ
    have hcn : c ≠ 0 := hc_pos.ne'
    have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith [hm.1]) (by linarith [hm.2])
    have hc_le : c ≤ 1 / 2 := Real.cos_pi_div_three ▸ Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos]) (by linarith [hm.2]) (by linarith)
    have hpi_c : Real.pi + c ^ 2 ≠ 0 := by positivity
    have hhalf := half_logDeriv2_exoticCuspPhiStar ρ
    rw [logDeriv2_exoticParFDeformed_one hcn, Real.tan_eq_sin_div_cos, hs_rfl, hc_rfl] at hhalf
    have htan_ge : 2 * Real.exp ρ ≤ s / c := by
      have h2 : Real.pi * (s / c) = 2 * Real.exp ρ * (Real.pi + c ^ 2) := by
        rw [← hhalf]; field_simp [hpi_c]
      nlinarith [Real.pi_pos, Real.exp_pos ρ, sq_nonneg c]
    have hexp_neg : Real.exp (-ρ) = 2 * c * (Real.pi + c ^ 2) / (Real.pi * s) := by
      rw [Real.exp_neg, ← hhalf]; field_simp [Real.pi_ne_zero, hcn, hs_pos.ne', hpi_c]
    have hre_eq : (exoticCuspCurve ρ (exoticCuspPhiStar ρ)).re =
        (2 * Real.pi ^ 2 * s ^ 2 - (Real.pi + c ^ 2) ^ 2) / (2 * Real.pi ^ 2 * s * c) +
          exoticCuspPhiStar ρ / (2 * Real.pi) := by
      rw [(re_exoticCuspCurve_phiStar ρ).1, deriv_exoticParFDeformed_one hcn, hexp_neg,
        exoticParFDeformed_apply, exoticParDenom_one_apply, Real.tan_eq_sin_div_cos]
      simp only [Nat.cast_one, one_mul, mul_one]; rw [hs_rfl, hc_rfl]
      field_simp [Real.pi_ne_zero, hcn, hs_pos.ne', hpi_c]; ring
    have h1 : (1 / 8 : ℝ) * (s / c) ≤
        (2 * Real.pi ^ 2 * s ^ 2 - (Real.pi + c ^ 2) ^ 2) / (2 * Real.pi ^ 2 * s * c) := by
      rw [le_div_iff₀ (by positivity), show 1 / 8 * (s / c) * (2 * Real.pi ^ 2 * s * c) =
        1 / 4 * Real.pi ^ 2 * s ^ 2 by field_simp [hcn]; ring]
      have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith [hc_pos.le]
      have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (exoticCuspPhiStar ρ / 2)
      nlinarith [Real.pi_pos, Real.pi_gt_three]
    linarith [hre_eq, h1, div_nonneg hm.1.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), htan_ge]
  have htop := tendsto_atTop_mono' atTop hbound
    (Real.tendsto_exp_atTop.const_mul_atTop (by norm_num))
  exact ⟨htop, by simpa only [Function.comp_def, exoticCuspCurve_neg, Complex.neg_re,
    Complex.conj_re] using Filter.tendsto_neg_atTop_atBot.comp htop⟩

end Papers.arxiv_2410_01302
