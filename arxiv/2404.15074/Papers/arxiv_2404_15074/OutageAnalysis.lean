module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mounir Bensalem, Admela Jukan, "Outage
   Probability Analysis of Wireless Paths with Faulty Reconfigurable Intelligent Surfaces",
   arXiv:2404.15074 (v1), https://arxiv.org/abs/2404.15074. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_15074.SystemModel
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

/-!
# Outage Probability Analysis and Element-Failure Reliability (`arXiv:2404.15074v1`, Sections IV–V)

This module formalizes Sections IV and V of Mounir Bensalem and Admela Jukan,
*"Outage Probability Analysis of Wireless Paths with Faulty Reconfigurable Intelligent Surfaces"*
(`arXiv:2404.15074v1`):

1. **Outage threshold, effective path gain $\Upsilon_{U,k,j}$, and integral reduction**
   (Section IV preamble and Section IV.A):
   target SNR threshold $\gamma_T = 2^{2r} - 1$ for data rate $r$, deterministic path parameter
   $\Upsilon_{U,k,j}$ (Eq. (12)) satisfying $\overline{\iota}_{U(R_{k,j})} =
   |g_{UR_{k,j}}|^2 |g_{R_{k,j}B}|^2 \Upsilon_{U,k,j}$, and the outage integral functional
   $\int_0^\infty F_{|g_{UR_{k,j}}|^2}\left(\frac{\gamma_T}{y \Upsilon_{U,k,j}}\right)
   f_{|g_{R_{k,j}B}|^2}(y)\,dy$.
2. **Single-link and order-statistic distributions of outdated CSI**
   (Section IV.A):
   exponential density $f_{|\tilde{g}|^2}(x) = \lambda_U^{-1} e^{-x/\lambda_U}$ and CDF
   $F_{|\tilde{g}|^2}(x) = 1 - e^{-x/\lambda_U}$, correlated-exponential joint and conditional
   densities involving $I_0$ (`Real.besselI 0`), and the order-statistic CDF and PDF of the maximum
   of $NJ$ i.i.d. exponential gains across all RIS blocks.
3. **Gradshteyn & Ryzhik Bessel integral identities** (Section IV.A, lines 457 and 468):
   - Gradshteyn & Ryzhik Eq. (6.643.4):
     $\int_0^\infty e^{-\alpha y} I_0(2 \beta \sqrt{y})\,dy = \frac{1}{\alpha} e^{\beta^2/\alpha}$
     for $\alpha > 0$, proved from the noncentral $\chi^2(2)$ normalization in `TauCeti`.
   - Gradshteyn & Ryzhik Eq. (3.324.1):
     $\int_0^\infty \exp\left(-\frac{\beta}{4y} - \gamma y\right)\,dy =
     \sqrt{\frac{\beta}{\gamma}} K_1(\sqrt{\beta\gamma})$ for $\beta, \gamma > 0$, proved from the
     order-$1$ generalized inverse Gaussian normalization in `PaperLib`.
4. **Proposition 2: closed-form outage probability in terms of $K_1$**
   (Section IV.A):
   - **Displayed derivation**: formalizes the paper's displayed instantaneous CSI density Eq.
     (24), CDF Eq. (25), and closed-form outage expression
     Eq. (16), proving that $\int_0^x f^{\mathrm{disp}}(u)\,du =
     F^{\mathrm{disp}}(x)$ and that substituting Eq. (24) and Eq. (25) into the outage integral
     Eq. (11) yields Eq. (16) via Gradshteyn &
     Ryzhik 3.324.1; together with the exact evaluation of Eq. (23) via
     Gradshteyn & Ryzhik 6.643.4 and a compiling counterexample showing that the displayed density
     in Eq. (24) integrates to $\frac{1}{2} \neq 1$ at $N = J = 1, \lambda_U = 1, \rho_1 = 0$.
   - **Repaired normalized derivation**: formalizes the properly normalized correlated-exponential
     conditional density (with $\rho_1$ inside $I_0$), proves that marginalizing it against the
     order-statistic density Eq. (22) via Gradshteyn & Ryzhik 6.643.4 yields the
     normalized instantaneous CSI density $f^{\mathrm{rep}}$ with $\int_0^\infty f^{\mathrm{rep}} =
     1$ and CDF $F^{\mathrm{rep}}(x) = \int_0^x f^{\mathrm{rep}}(u)\,du$, and proves the repaired
     Proposition 2 closed-form outage probability in terms of $K_1$ via Gradshteyn & Ryzhik 3.324.1.
5. **Outage considering element failure and Section V analytical laws**
   (Section IV.B, Eq. (26), and Section V):
   active-element gain parameter $\Upsilon_{U,k,j}^{(q)}$ when the first $q$ out of $M'$ elements
   fail, the law-of-total-probability outage formula
   $F(\gamma_T) = \sum_{q=0}^{M'} P(Q = q) F^q(\gamma_T)$, boundary specializations at $p = 0$ and
   $p = 1$, monotonicity in $\gamma_T$, $\Upsilon_{U,k,j}$, link distances, obstacle attenuation
   $\nu$, and failure probability $p$, and joint non-vacuity verification on the concrete Section V
   benchmark ($N = 4, J = 4, M' = 30, P = 1000, N_0 = 10, \rho_1 = \rho_2 = 1/10, d_{UR} = d_{RB}
   = 4$).

## Main declarations

- `Papers.arxiv_2404_15074.snrThreshold`,
  `Papers.arxiv_2404_15074.upsilonParam`,
  `Papers.arxiv_2404_15074.pathSNR_eq_gains_mul_upsilonParam`,
  `Papers.arxiv_2404_15074.outageIntegral`:
  target SNR threshold $\gamma_T = 2^{2r} - 1$, deterministic path gain $\Upsilon_{U,k,j}$, and
  outage integral functional.
- `Papers.arxiv_2404_15074.expLinkPDF`,
  `Papers.arxiv_2404_15074.expLinkCDF`,
  `Papers.arxiv_2404_15074.outdatedMaxPDF`,
  `Papers.arxiv_2404_15074.outdatedMaxCDF`,
  `Papers.arxiv_2404_15074.integral_outdatedMaxPDF_eq_outdatedMaxCDF`,
  `Papers.arxiv_2404_15074.hasDerivAt_outdatedMaxCDF`:
  single-link and order-statistic distributions of outdated CSI.
- `Papers.arxiv_2404_15074.integral_exp_mul_besselI_zero`,
  `Papers.arxiv_2404_15074.integral_exp_inv_add_linear_eq_besselK_one`:
  Gradshteyn & Ryzhik Eqs. (6.643.4) and (3.324.1).
- `Papers.arxiv_2404_15074.displayedInstantPDF`,
  `Papers.arxiv_2404_15074.displayedInstantCDF`,
  `Papers.arxiv_2404_15074.displayedOutageProb`,
  `Papers.arxiv_2404_15074.prop_two_displayed_outage_eq_integral`,
  `Papers.arxiv_2404_15074.counterexample_displayedInstantPDF_not_normalized`:
  displayed Proposition 2 derivation and normalization counterexample.
- `Papers.arxiv_2404_15074.repairedInstantPDF`,
  `Papers.arxiv_2404_15074.repairedInstantCDF`,
  `Papers.arxiv_2404_15074.repairedOutageProb`,
  `Papers.arxiv_2404_15074.integral_repairedCondPDF_mul_outdatedMaxPDF`,
  `Papers.arxiv_2404_15074.integral_repairedInstantPDF_Ioi_eq_one`,
  `Papers.arxiv_2404_15074.prop_two_repaired_outage_eq_integral`:
  repaired normalized Proposition 2 derivation.
- `Papers.arxiv_2404_15074.upsilonParamActive`,
  `Papers.arxiv_2404_15074.totalOutageProb`,
  `Papers.arxiv_2404_15074.totalOutageProb_eq_integral_binomial`,
  `Papers.arxiv_2404_15074.sectionFiveBenchmark_nonvacuous`:
  element-failure total outage probability (Section IV.B) and Section V benchmark verification.

## Source correspondence

- `outage24.tex` (`arXiv:2404.15074v1`):
  - Line 374 (target SNR threshold $\gamma_T = 2^{2r} - 1$): `snrThreshold`,
    `snrThreshold_strictMono`.
  - Lines 384–393 (Section IV.A, Eq. (12)): `upsilonParam`,
    `upsilonParam_eq_normSq`, `pathSNR_eq_gains_mul_upsilonParam`, `outageIntegral`.
  - Lines 397–408, 425–432: `expLinkPDF`, `expLinkCDF`, `displayedJointPDF`,
    `displayedCondPDF`, `displayedCondPDF_eq_div`, `repairedJointPDF`, `repairedCondPDF`,
    `repairedCondPDF_eq_div`.
  - Lines 433–449: `outdatedMaxCDF`, `outdatedMaxPDF`,
    `integral_outdatedMaxPDF_eq_outdatedMaxCDF`, `hasDerivAt_outdatedMaxCDF`.
  - Lines 452–469, 377–379, 412–417 (Proposition 2): `integral_exp_mul_besselI_zero`,
    `integral_exp_inv_add_linear_eq_besselK_one`, `displayedInstantPDF`, `displayedInstantCDF`,
    `displayedOutageProb`, `integral_displayedInstantPDF_eq_displayedInstantCDF`,
    `prop_two_displayed_outage_eq_integral`, `integral_displayed_pdf11_eq`,
    `counterexample_displayedInstantPDF_not_normalized`, `repairedInstantPDF`, `repairedInstantCDF`,
    `repairedOutageProb`, `integral_repairedCondPDF_mul_outdatedMaxPDF`,
    `integral_repairedInstantPDF_eq_repairedInstantCDF`, `integral_repairedInstantPDF_Ioi_eq_one`,
    `prop_two_repaired_outage_eq_integral`.
  - Lines 475–485 (Section IV.B, Eq. (26)): `upsilonParamActive`, `totalOutageProb`,
    `totalOutageProb_eq_integral_binomial`, `totalOutageProb_zero_prob`,
    `totalOutageProb_one_prob`.
  - Lines 488–543 (Section V, numerical evaluation & qualitative laws):
    `outageIntegral_mono_threshold`, `outageIntegral_anti_upsilon`,
    `sectionFiveBenchmark_nonvacuous`.

## Formalization Notes

- In the proof of Proposition 2 (`outage24.tex`, Section IV.A), Eq. (15) (`\label{eq:jointpdf}`,
  line 407) writes $\lambda_U^2$ in place of $\rho_1^2$ under the square root inside $I_0$, Eq. (23)
  (`\label{eq:pdf11}`, line 454) combines $-\frac{\rho_1^2 y}{(1-\rho_1^2)\lambda_U} -
  \frac{(s+1)y}{\lambda_U}$ as $-\frac{(s+s\rho_1^2+1)y}{(1-\rho_1^2)\lambda_U}$ rather than
  $-\frac{(s-s\rho_1^2+1)y}{(1-\rho_1^2)\lambda_U}$, and Eq. (24) (`\label{eq:pdf3}`, line 460)
  flips the sign of the $\beta^2/\alpha$ contribution in the exponent of $x$ from $-\lambda_U^2$ to
  $+\lambda_U^2$. Consequently, the displayed function $f_{|g_{UR_{k,j}}|^2}$ in Eq. (24) does not
  integrate to $1$ on $(0, \infty)$: Theorem `counterexample_displayedInstantPDF_not_normalized`
  proves that for $N = 1, J = 1, \lambda_U = 1, \rho_1 = 0$, its integral over $(0, \infty)$ is
  $\frac{1}{2} \neq 1$. Both the exact integral reduction of the paper's displayed formulas
  (`prop_two_displayed_outage_eq_integral`) and the repaired normalized derivation
  (`integral_repairedCondPDF_mul_outdatedMaxPDF`, `integral_repairedInstantPDF_Ioi_eq_one`, and
  `prop_two_repaired_outage_eq_integral`) are formalized here.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Real Topology unitInterval

namespace Papers.arxiv_2404_15074

/-! ### Section IV preamble & Eq. (11)–(12): Target threshold, $\Upsilon_{U,k,j}$, and integral -/

/-- Target SNR threshold $\gamma_T = 2^{2r} - 1$ corresponding to target data rate $r$
(`outage24.tex`, Section IV, line 374). -/
def snrThreshold (r : ℝ) : ℝ := (2 : ℝ) ^ (2 * r) - 1

theorem snrThreshold_def (r : ℝ) : snrThreshold r = (2 : ℝ) ^ (2 * r) - 1 := rfl

@[simp]
theorem snrThreshold_zero : snrThreshold 0 = 0 := by simp [snrThreshold]

/-- Strict positivity of $\gamma_T = 2^{2r} - 1$ for positive target rate $r > 0$. -/
theorem snrThreshold_pos {r : ℝ} (hr : 0 < r) : 0 < snrThreshold r := by
  unfold snrThreshold
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (2 * r) := Real.one_lt_rpow (by norm_num) (by linarith)
  linarith

/-- Strict monotonicity of the target SNR threshold $\gamma_T = 2^{2r} - 1$ with respect to the
target data rate $r$. -/
theorem snrThreshold_strictMono : StrictMono snrThreshold := by
  intro r₁ r₂ hr
  unfold snrThreshold
  have hlt : (2 : ℝ) ^ (2 * r₁) < (2 : ℝ) ^ (2 * r₂) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  linarith

/-- Deterministic path gain factor
$\Upsilon_{U,k,j} = \Omega \left[ \sum_{l=1}^{M'}\sum_{s=1}^{M'}\sum_{m=1}^{M'}
|\zeta_{l,s,m,U}^{k,j}|^2 + 2 \sum_{(l,s,m) <_{\mathrm{lex}} (l',s',m')}
\eta_{l,s,m,l',s',m',U}^{k,j} \right]$
(`outage24.tex`, Eq. (12), lines 390–393, with the repaired lexicographic index set
$\Xi_{\mathrm{lex}}$). -/
def upsilonParam {M' : ℕ} (P ν N0 : ℝ) (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) : ℝ :=
  snrScale P ν N0 *
    ((∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M',
        ‖zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2) +
      2 * ∑ p ∈ xiLexFinset M',
        etaTerm a dUR dRB δ Ψ θ Φ p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)

theorem upsilonParam_def {M' : ℕ} (P ν N0 : ℝ) (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) :
    upsilonParam P ν N0 a dUR dRB δ Ψ θ Φ =
      snrScale P ν N0 *
        ((∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M',
            ‖zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2) +
          2 * ∑ p ∈ xiLexFinset M',
            etaTerm a dUR dRB δ Ψ θ Φ p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := rfl

/-- $\Upsilon_{U,k,j}$ equals $\Omega \left|\sum_{l,s,m} \zeta_{l,s,m,U}^{k,j}\right|^2$
whenever $a_{l,s} \ge 0$, $d_{UR} > 0$, and $d_{RB} > 0$. -/
theorem upsilonParam_eq_normSq {M' : ℕ} (P ν N0 : ℝ) {a : Fin M' → Fin M' → ℝ}
    (ha : ∀ l s : Fin M', 0 ≤ a l s) {dUR dRB : ℝ} (hdUR : 0 < dUR) (hdRB : 0 < dRB) (δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) :
    upsilonParam P ν N0 a dUR dRB δ Ψ θ Φ =
      snrScale P ν N0 *
        ‖∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M', zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2 := by
  have h1 := pathSNR_eq_finalsnr P ν N0 1 1 a dUR dRB δ Ψ θ Φ
  have h2 := pathSNR_eq_finalsnr2_lex P ν N0 1 1 ha hdUR hdRB δ Ψ θ Φ
  simp only [norm_one, one_pow, mul_one] at h1 h2
  rw [upsilonParam_def, ← h2, h1]

/-- **Factorization of end-to-end SNR via $\Upsilon_{U,k,j}$ (`outage24.tex`, lines 385–393)**:
$\overline{\iota}_{U(R_{k,j})} = |g_{UR_{k,j}}|^2 |g_{R_{k,j}B}|^2 \Upsilon_{U,k,j}$. -/
theorem pathSNR_eq_gains_mul_upsilonParam {M' : ℕ} (P ν N0 : ℝ) (gUR gRB : ℂ)
    {a : Fin M' → Fin M' → ℝ} (ha : ∀ l s : Fin M', 0 ≤ a l s) {dUR dRB : ℝ} (hdUR : 0 < dUR)
    (hdRB : 0 < dRB) (δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) :
    pathSNR P ν N0 gUR gRB a dUR dRB δ Ψ θ Φ =
      ‖gUR‖ ^ 2 * ‖gRB‖ ^ 2 * upsilonParam P ν N0 a dUR dRB δ Ψ θ Φ := by
  rw [pathSNR_eq_finalsnr2_lex P ν N0 gUR gRB ha hdUR hdRB δ Ψ θ Φ, upsilonParam_def]
  ring

/-- Algebraic equivalence of the outage event in Eq. (11) (`\label{eq:outage1}`, lines 386–387):
for $\Upsilon_{U,k,j} > 0$ and $y = |g_{R_{k,j}B}|^2 > 0$,
$|g_{UR_{k,j}}|^2 y \Upsilon_{U,k,j} < \gamma_T \iff
|g_{UR_{k,j}}|^2 y < \frac{\gamma_T}{\Upsilon_{U,k,j}} \iff
|g_{UR_{k,j}}|^2 < \frac{\gamma_T}{y \Upsilon_{U,k,j}}$. -/
theorem outage_event_iff {x y Υ γT : ℝ} (hΥ : 0 < Υ) (hy : 0 < y) :
    (x * y * Υ < γT ↔ x * y < γT / Υ) ∧
      (x * y < γT / Υ ↔ x < γT / (y * Υ)) := by
  refine ⟨(lt_div_iff₀ hΥ).symm, ?_⟩
  rw [mul_comm y Υ, ← div_div]
  exact (lt_div_iff₀ hy).symm

/-- Outage probability integral functional (`outage24.tex`, Eq. (11),
line 388):
$\int_0^\infty F_{|g_{UR_{k,j}}|^2}\left(\frac{\gamma_T}{y \Upsilon_{U,k,j}}\right)
f_{|g_{R_{k,j}B}|^2}(y)\,dy$. -/
def outageIntegral (cdfUR pdfRB : ℝ → ℝ) (Υ γT : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), cdfUR (γT / (y * Υ)) * pdfRB y

theorem outageIntegral_def (cdfUR pdfRB : ℝ → ℝ) (Υ γT : ℝ) :
    outageIntegral cdfUR pdfRB Υ γT =
      ∫ y in Ioi (0 : ℝ), cdfUR (γT / (y * Υ)) * pdfRB y := rfl

/-! ### Single-link exponential distribution -/

/-- Outdated single-link exponential PDF $f_{|\tilde{g}_{UR_{k,j}}|^2}(x) =
\frac{1}{\lambda_U} e^{-x/\lambda_U}$ (`outage24.tex`, Eq. (13), line 400). -/
def expLinkPDF (lamU x : ℝ) : ℝ := (1 / lamU) * Real.exp (-x / lamU)

theorem expLinkPDF_def (lamU x : ℝ) : expLinkPDF lamU x = (1 / lamU) * Real.exp (-x / lamU) := rfl

/-- Outdated single-link exponential CDF $F_{|\tilde{g}_{UR_{k,j}}|^2}(x) =
1 - e^{-x/\lambda_U}$ (`outage24.tex`, Eq. (14), line 403). -/
def expLinkCDF (lamU x : ℝ) : ℝ := 1 - Real.exp (-x / lamU)

theorem expLinkCDF_def (lamU x : ℝ) : expLinkCDF lamU x = 1 - Real.exp (-x / lamU) := rfl

@[simp]
theorem expLinkCDF_zero (lamU : ℝ) : expLinkCDF lamU 0 = 0 := by simp [expLinkCDF]

/-- Differentiating `expLinkCDF` yields `expLinkPDF` for $\lambda_U \neq 0$
(`outage24.tex`, Eqs. (13)–(14), lines 399–404). -/
theorem hasDerivAt_expLinkCDF {lamU : ℝ} (hlam : lamU ≠ 0) (x : ℝ) :
    HasDerivAt (expLinkCDF lamU) (expLinkPDF lamU x) x := by
  unfold expLinkCDF expLinkPDF
  have hlin : HasDerivAt (fun u : ℝ ↦ -u / lamU) (-1 / lamU) x := by
    simpa [neg_div] using (hasDerivAt_id x).neg.div_const lamU
  convert (hlin.exp).const_sub 1 using 1
  field_simp

/-- Integrating `expLinkPDF` over $[0, x]$ yields `expLinkCDF` for $\lambda_U \neq 0$
(`outage24.tex`, Eqs. (13)–(14), lines 399–404). -/
theorem intervalIntegral_expLinkPDF {lamU : ℝ} (hlam : lamU ≠ 0) (x : ℝ) :
    ∫ u in (0 : ℝ)..x, expLinkPDF lamU u = expLinkCDF lamU x := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) x, HasDerivAt (expLinkCDF lamU) (expLinkPDF lamU u) u :=
    fun u _ ↦ hasDerivAt_expLinkCDF hlam u
  have hint : IntervalIntegrable (expLinkPDF lamU) volume 0 x :=
    (Continuous.mul continuous_const (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable
      0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, expLinkCDF_zero, sub_zero]

private lemma integral_exp_neg_div_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(c * x)) = 1 / c := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  simp only [mul_zero, Real.exp_zero, neg_mul] at h
  rw [h]; ring

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(c * x))) (Ioi 0) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0

/-- Total probability mass $\int_0^\infty f_{|\tilde{g}_{UR_{k,j}}|^2}(x)\,dx = 1$ for
$\lambda_U > 0$. -/
theorem integral_expLinkPDF_Ioi {lamU : ℝ} (hlam : 0 < lamU) :
    ∫ x in Ioi (0 : ℝ), expLinkPDF lamU x = 1 := by
  unfold expLinkPDF
  have hcongr : (fun x : ℝ ↦ 1 / lamU * Real.exp (-x / lamU)) =
      fun x : ℝ ↦ (1 / lamU) * Real.exp (-((1 / lamU) * x)) := by
    ext x; congr 2; ring
  rw [hcongr, integral_const_mul, integral_exp_neg_div_Ioi (one_div_pos.mpr hlam),
    one_div_one_div, one_div_mul_cancel hlam.ne']

/-! ### Correlated exponential joint and conditional densities -/

/-- Displayed joint PDF of instantaneous and outdated CSI (`outage24.tex`, Eq. (15), line 407):
$f_{|g_{UR_{k,j}}|^2, |\tilde{g}_{UR_{k,j}}|^2}(x, y) =
\frac{e^{-\frac{x+y}{(1-\rho_1^2)\lambda_U}}}{(1-\rho_1^2)\lambda_U^2}
I_0\left(\frac{2\sqrt{\lambda_U^2 x y}}{(1-\rho_1^2)\lambda_U}\right)$. -/
def displayedJointPDF (lamU ρ1 x y : ℝ) : ℝ :=
  Real.exp (-(x + y) / ((1 - ρ1 ^ 2) * lamU)) / ((1 - ρ1 ^ 2) * lamU ^ 2) *
    Real.besselI 0 (2 * Real.sqrt (lamU ^ 2 * x * y) / ((1 - ρ1 ^ 2) * lamU))

/-- Displayed conditional PDF of instantaneous CSI given outdated CSI (`outage24.tex`, Eq. (19),
line 431):
$f_{|g_{UR_{k,j}}|^2 \mid |\tilde{g}_{UR_{k,j}}|^2}(x \mid y) =
\frac{e^{-\frac{x+\rho_1^2 y}{(1-\rho_1^2)\lambda_U}}}{(1-\rho_1^2)\lambda_U}
I_0\left(\frac{2\sqrt{\lambda_U^2 x y}}{(1-\rho_1^2)\lambda_U}\right)$. -/
def displayedCondPDF (lamU ρ1 x y : ℝ) : ℝ :=
  Real.exp (-(x + ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) / ((1 - ρ1 ^ 2) * lamU) *
    Real.besselI 0 (2 * Real.sqrt (lamU ^ 2 * x * y) / ((1 - ρ1 ^ 2) * lamU))

/-- **Derivation of Eq. (19) from Eqs. (13), (15), and (18)**:
substituting `expLinkPDF` and `displayedJointPDF` into the conditional density ratio
$f(x \mid y) = f(x, y) / f(y)$ yields `displayedCondPDF` whenever $\lambda_U \neq 0$ and
$1 - \rho_1^2 \neq 0$ (`outage24.tex`, lines 426–432). -/
theorem displayedCondPDF_eq_div {lamU ρ1 : ℝ} (hlam : lamU ≠ 0) (hρ : 1 - ρ1 ^ 2 ≠ 0) (x y : ℝ) :
    displayedJointPDF lamU ρ1 x y / expLinkPDF lamU y = displayedCondPDF lamU ρ1 x y := by
  unfold displayedJointPDF displayedCondPDF expLinkPDF
  have hexp :
      Real.exp (-(x + y) / ((1 - ρ1 ^ 2) * lamU)) =
        Real.exp (-(x + ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) * Real.exp (-y / lamU) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hpos : Real.exp (-y / lamU) ≠ 0 := Real.exp_ne_zero _
  rw [hexp]; field_simp

/-- Normalized bivariate correlated-exponential joint PDF (Vicario et al. [11], Mensi et al. [8])
with correlation parameter $\rho_1$ in the argument of $I_0$:
$f_{|g|^2, |\tilde{g}|^2}^{\mathrm{rep}}(x, y) =
\frac{e^{-\frac{x+y}{(1-\rho_1^2)\lambda_U}}}{(1-\rho_1^2)\lambda_U^2}
I_0\left(\frac{2\rho_1\sqrt{x y}}{(1-\rho_1^2)\lambda_U}\right)$. -/
def repairedJointPDF (lamU ρ1 x y : ℝ) : ℝ :=
  Real.exp (-(x + y) / ((1 - ρ1 ^ 2) * lamU)) / ((1 - ρ1 ^ 2) * lamU ^ 2) *
    Real.besselI 0 (2 * ρ1 * Real.sqrt (x * y) / ((1 - ρ1 ^ 2) * lamU))

/-- Normalized conditional PDF of instantaneous CSI given outdated CSI:
$f_{|g|^2 \mid |\tilde{g}|^2}^{\mathrm{rep}}(x \mid y) =
\frac{e^{-\frac{x+\rho_1^2 y}{(1-\rho_1^2)\lambda_U}}}{(1-\rho_1^2)\lambda_U}
I_0\left(\frac{2\rho_1\sqrt{x y}}{(1-\rho_1^2)\lambda_U}\right)$. -/
def repairedCondPDF (lamU ρ1 x y : ℝ) : ℝ :=
  Real.exp (-(x + ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) / ((1 - ρ1 ^ 2) * lamU) *
    Real.besselI 0 (2 * ρ1 * Real.sqrt (x * y) / ((1 - ρ1 ^ 2) * lamU))

/-- Ratio identity $f^{\mathrm{rep}}(x \mid y) = f^{\mathrm{rep}}(x, y) / f_{|\tilde{g}|^2}(y)$
for the normalized correlated-exponential densities (`outage24.tex`, Eqs. (18)–(19)). -/
theorem repairedCondPDF_eq_div {lamU ρ1 : ℝ} (hlam : lamU ≠ 0) (hρ : 1 - ρ1 ^ 2 ≠ 0) (x y : ℝ) :
    repairedJointPDF lamU ρ1 x y / expLinkPDF lamU y = repairedCondPDF lamU ρ1 x y := by
  unfold repairedJointPDF repairedCondPDF expLinkPDF
  have hexp :
      Real.exp (-(x + y) / ((1 - ρ1 ^ 2) * lamU)) =
        Real.exp (-(x + ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) * Real.exp (-y / lamU) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hpos : Real.exp (-y / lamU) ≠ 0 := Real.exp_ne_zero _
  rw [hexp]; field_simp

/-! ### Order-statistic CDF and PDF of outdated CSI -/

/-- Outdated CSI maximum order-statistic CDF across $K = NJ$ RIS blocks (`outage24.tex`, Eq.
(21), line 442):
$F_{|\tilde{g}_{UR_{k,j}}|^2}(x) = K \sum_{s=0}^{K-1} \frac{(-1)^s \binom{K-1}{s}}{s+1}
\left(1 - e^{-\frac{(s+1)x}{\lambda_U}}\right)$. -/
def outdatedMaxCDF (K : ℕ) (lamU x : ℝ) : ℝ :=
  (K : ℝ) * ∑ s ∈ Finset.range K,
    (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1) *
      (1 - Real.exp (-(((s : ℝ) + 1) * x) / lamU))

/-- Outdated CSI maximum order-statistic PDF across $K = NJ$ RIS blocks (`outage24.tex`, Eq.
(22), line 447):
$f_{|\tilde{g}_{UR_{k,j}}|^2}(x) = \frac{K}{\lambda_U} \sum_{s=0}^{K-1} (-1)^s \binom{K-1}{s}
e^{-\frac{(s+1)x}{\lambda_U}}$. -/
def outdatedMaxPDF (K : ℕ) (lamU x : ℝ) : ℝ :=
  ((K : ℝ) / lamU) * ∑ s ∈ Finset.range K,
    (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) * Real.exp (-(((s : ℝ) + 1) * x) / lamU)

@[simp]
theorem outdatedMaxCDF_zero (K : ℕ) (lamU : ℝ) : outdatedMaxCDF K lamU 0 = 0 := by
  simp [outdatedMaxCDF]

/-- Binomial-expansion identity relating the order-statistic density `outdatedMaxPDF K lamU y` to
$K f_{|\tilde{g}|^2}(y) \big(F_{|\tilde{g}|^2}(y)\big)^{K-1}$ for $K \ge 1$
(`outage24.tex`, lines 440–441). -/
theorem outdatedMaxPDF_eq_mul_pow {K : ℕ} (hK : 1 ≤ K) (lamU y : ℝ) :
    outdatedMaxPDF K lamU y =
      (K : ℝ) * expLinkPDF lamU y * (expLinkCDF lamU y) ^ (K - 1) := by
  unfold outdatedMaxPDF expLinkPDF expLinkCDF
  have hrange : K - 1 + 1 = K := Nat.sub_add_cancel hK
  have hbinom := add_pow (-Real.exp (-y / lamU)) (1 : ℝ) (K - 1)
  rw [show -Real.exp (-y / lamU) + 1 = 1 - Real.exp (-y / lamU) by ring, hrange] at hbinom
  rw [hbinom, Finset.mul_sum,
    show (K : ℝ) * (1 / lamU * Real.exp (-y / lamU)) =
      ((K : ℝ) / lamU) * Real.exp (-y / lamU) by ring,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul (Real.exp (-y / lamU)), mul_pow,
    ← Real.exp_nat_mul,
    show (-(((s : ℝ) + 1) * y)) / lamU = (s : ℝ) * (-y / lamU) + (-y / lamU) by ring,
    Real.exp_add]
  ring

/-- **Eq. (22) (`\label{eq:pdf2}`, lines 445–448)**: differentiating `outdatedMaxCDF` with respect
to $x$ yields `outdatedMaxPDF` for $\lambda_U \neq 0$. -/
theorem hasDerivAt_outdatedMaxCDF (K : ℕ) {lamU : ℝ} (hlam : lamU ≠ 0) (x : ℝ) :
    HasDerivAt (outdatedMaxCDF K lamU) (outdatedMaxPDF K lamU x) x := by
  unfold outdatedMaxCDF outdatedMaxPDF
  rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum]
  refine HasDerivAt.const_mul (K : ℝ) ?_
  refine HasDerivAt.fun_sum fun s _ ↦ ?_
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  have hlin :
      HasDerivAt (fun u : ℝ ↦ -(((s : ℝ) + 1) * u) / lamU) (-(((s : ℝ) + 1) * 1) / lamU) x :=
    (((hasDerivAt_id x).const_mul ((s : ℝ) + 1)).fun_neg).div_const lamU
  convert ((hlin.exp).const_sub 1).const_mul
    ((-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1)) using 1
  field_simp

/-- **Eq. (21) (`\label{eq:cdf2}`, lines 439–443)**: for $K \ge 1$ and $\lambda_U \neq 0$,
integrating $K f_{|\tilde{g}|^2}(y) \big(F_{|\tilde{g}|^2}(y)\big)^{K-1}$ from $0$ to $x$ yields
`outdatedMaxCDF K lamU x`, which also equals $\big(1 - e^{-x/\lambda_U}\big)^K$. -/
theorem integral_outdatedMaxPDF_eq_outdatedMaxCDF {K : ℕ} (hK : 1 ≤ K) {lamU : ℝ}
    (hlam : lamU ≠ 0) (x : ℝ) :
    (∫ y in (0 : ℝ)..x, (K : ℝ) * expLinkPDF lamU y * (expLinkCDF lamU y) ^ (K - 1) =
        outdatedMaxCDF K lamU x) ∧
      (∫ y in (0 : ℝ)..x, outdatedMaxPDF K lamU y = outdatedMaxCDF K lamU x) ∧
      outdatedMaxCDF K lamU x = (expLinkCDF lamU x) ^ K := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) x,
      HasDerivAt (outdatedMaxCDF K lamU) (outdatedMaxPDF K lamU y) y :=
    fun y _ ↦ hasDerivAt_outdatedMaxCDF K hlam y
  have hcont : Continuous (outdatedMaxPDF K lamU) := by unfold outdatedMaxPDF; fun_prop
  have hint : IntervalIntegrable (outdatedMaxPDF K lamU) volume 0 x :=
    hcont.intervalIntegrable 0 x
  have hFTC : ∫ y in (0 : ℝ)..x, outdatedMaxPDF K lamU y = outdatedMaxCDF K lamU x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, outdatedMaxCDF_zero, sub_zero]
  have hcongr :
      (∫ y in (0 : ℝ)..x, (K : ℝ) * expLinkPDF lamU y * (expLinkCDF lamU y) ^ (K - 1)) =
        ∫ y in (0 : ℝ)..x, outdatedMaxPDF K lamU y :=
    intervalIntegral.integral_congr fun y _ ↦ (outdatedMaxPDF_eq_mul_pow hK lamU y).symm
  have hpow_deriv : ∀ y ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun u ↦ (expLinkCDF lamU u) ^ K) (outdatedMaxPDF K lamU y) y := by
    intro y _
    rw [outdatedMaxPDF_eq_mul_pow hK lamU y]
    convert (hasDerivAt_expLinkCDF hlam y).pow K using 1; ring
  have hpow_FTC : ∫ y in (0 : ℝ)..x, outdatedMaxPDF K lamU y = (expLinkCDF lamU x) ^ K := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hpow_deriv hint, expLinkCDF_zero,
      zero_pow (Nat.ne_of_gt hK), sub_zero]
  exact ⟨hcongr.trans hFTC, hFTC, hFTC.symm.trans hpow_FTC⟩

/-- Algebraic identity for the alternating binomial harmonic sum: for $K \ge 1$,
$K \sum_{s=0}^{K-1} \frac{(-1)^s \binom{K-1}{s}}{s + 1} = 1$. -/
theorem sum_alternating_choose_div_succ {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) * ∑ s ∈ Finset.range K,
      (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1) = 1 := by
  have h := fun x : ℝ ↦ (integral_outdatedMaxPDF_eq_outdatedMaxCDF hK one_ne_zero x).2.2
  have hlim : Tendsto (fun x : ℝ ↦ (expLinkCDF 1 x) ^ K) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ expLinkCDF 1 x) atTop (𝓝 (1 - 0)) := by
      unfold expLinkCDF
      refine tendsto_const_nhds.sub ?_
      simpa only [div_one, Function.comp_def] using
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    rw [sub_zero] at h1
    simpa only [one_pow] using h1.pow K
  have hlim2 :
      Tendsto (outdatedMaxCDF K 1) atTop
        (𝓝 ((K : ℝ) * ∑ s ∈ Finset.range K,
          (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1))) := by
    unfold outdatedMaxCDF
    refine Tendsto.const_mul (K : ℝ) ?_
    refine tendsto_finsetSum _ fun s _ ↦ ?_
    have hs1 : 0 < (s : ℝ) + 1 := by positivity
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(((s : ℝ) + 1) * x) / 1)) atTop (𝓝 0) := by
      simpa only [div_one, Function.comp_def, id_eq] using
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hs1 tendsto_id))
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul
        ((-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1))
  have heq : outdatedMaxCDF K 1 = fun x ↦ (expLinkCDF 1 x) ^ K := funext h
  rw [heq] at hlim2
  exact tendsto_nhds_unique hlim2 hlim

/-! ### Gradshteyn & Ryzhik Eqs. (6.643.4) and (3.324.1) -/

private lemma besselI_zero_neg (z : ℝ) : Real.besselI 0 (-z) = Real.besselI 0 z := by
  simpa using Real.besselI_int_neg 0 z

private lemma besselI_zero_mul_abs (β u : ℝ) :
    Real.besselI 0 (2 * |β| * u) = Real.besselI 0 (2 * β * u) := by
  rcases le_or_gt 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]
  · rw [abs_of_neg hβ, show 2 * -β * u = -(2 * β * u) by ring, besselI_zero_neg]

/-- Integrability of $y \mapsto e^{-\alpha y} I_0(2 \beta \sqrt{y})$ on $(0, \infty)$ for
$\alpha > 0$ (`outage24.tex`, line 457). -/
theorem integrableOn_exp_mul_besselI_zero_Ioi {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(α * y)) * Real.besselI 0 (2 * β * Real.sqrt y))
      (Ioi 0) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · refine (integrableOn_exp_neg_mul_Ioi hα).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [Real.besselI_zero]
  · let l : ℝ≥0 := ⟨2 * β ^ 2 / α, by positivity⟩
    have hl : 0 < l := by change (0 : ℝ) < 2 * β ^ 2 / α; positivity
    have hint_chi : IntegrableOn (TauCeti.Probability.noncentralChiSquaredPDFReal 2 l) (Ioi 0) :=
      (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l).integrableOn
    have h2α : 0 < 2 * α := by positivity
    have himg : (fun y : ℝ ↦ (2 * α) * y) '' Ioi 0 = Ioi 0 := by
      ext x; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ mul_pos h2α hy,
        fun hx ↦ ⟨x / (2 * α), div_pos hx h2α, mul_div_cancel₀ x h2α.ne'⟩⟩
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun y _ ↦ ((hasDerivAt_id' y).const_mul (2 * α)).hasDerivWithinAt)
      ((mul_right_injective₀ h2α.ne').injOn)] at hint_chi
    have hscaled : IntegrableOn _ (Ioi (0 : ℝ)) :=
      hint_chi.const_mul (α * Real.exp (-(β ^ 2 / α)))⁻¹
    refine hscaled.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, mul_one, abs_of_pos h2α]
    rw [TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI (by norm_num) hl
      (mul_pos h2α hy)]
    have hpow : (2 * α * y / (l : ℝ)) ^ ((2 : ℝ) / 4 - 1 / 2) = 1 := by
      rw [show (2 : ℝ) / 4 - 1 / 2 = 0 by ring, Real.rpow_zero]
    have hord : (2 : ℝ) / 2 - 1 = 0 := by ring
    have hsqrt : Real.sqrt ((l : ℝ) * (2 * α * y)) = 2 * |β| * Real.sqrt y := by
      change Real.sqrt ((2 * β ^ 2 / α) * (2 * α * y)) = 2 * |β| * Real.sqrt y
      have halg : (2 * β ^ 2 / α) * (2 * α * y) = (2 * β) ^ 2 * y := by field_simp
      rw [halg, Real.sqrt_mul (sq_nonneg (2 * β)), Real.sqrt_sq_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp :
        Real.exp (-(2 * α * y + (l : ℝ)) / 2) =
          Real.exp (-(β ^ 2 / α)) * Real.exp (-(α * y)) := by
      change Real.exp (-(2 * α * y + 2 * β ^ 2 / α) / 2) = _
      rw [← Real.exp_add]; congr 1; ring
    have hexp_ne : Real.exp (-(β ^ 2 / α)) ≠ 0 := Real.exp_ne_zero _
    rw [hpow, mul_one, hord, hsqrt, besselI_zero_mul_abs, hexp]; field_simp

/-- **Gradshteyn & Ryzhik Eq. (6.643.4) (`outage24.tex`, line 457)**:
for $\alpha > 0$ and $\beta \in \mathbb{R}$,
$\int_0^\infty e^{-\alpha y} I_0(2 \beta \sqrt{y})\,dy = \frac{1}{\alpha} e^{\beta^2 / \alpha}$. -/
theorem integral_exp_mul_besselI_zero {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-(α * y)) * Real.besselI 0 (2 * β * Real.sqrt y) =
      (1 / α) * Real.exp (β ^ 2 / α) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · have hcongr :
        ∀ y ∈ Ioi (0 : ℝ),
          Real.exp (-(α * y)) * Real.besselI 0 (2 * 0 * Real.sqrt y) = Real.exp (-(α * y)) := by
      intro y _; simp [Real.besselI_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_exp_neg_div_Ioi hα]; simp
  · let l : ℝ≥0 := ⟨2 * β ^ 2 / α, by positivity⟩
    have hl : 0 < l := by change (0 : ℝ) < 2 * β ^ 2 / α; positivity
    have hone := TauCeti.Probability.integral_noncentralChiSquaredPDFReal_eq_one
      (k := 2) (by norm_num) l
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2
    have hsplit :
        ∫ x, TauCeti.Probability.noncentralChiSquaredPDFReal 2 l x =
          ∫ x in Ioi (0 : ℝ), TauCeti.Probability.noncentralChiSquaredPDFReal 2 l x := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union hdisj measurableSet_Ioi
          (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l).integrableOn
          (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l).integrableOn]
      have hzero :
          ∫ x in Iic (0 : ℝ), TauCeti.Probability.noncentralChiSquaredPDFReal 2 l x = 0 := by
        rw [setIntegral_congr_fun measurableSet_Iic
          (fun x hx ↦ TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos hx),
          integral_zero]
      rw [hzero, zero_add]
    rw [hsplit] at hone
    have h2α : 0 < 2 * α := by positivity
    have hsub := integral_comp_mul_left_Ioi'
      (TauCeti.Probability.noncentralChiSquaredPDFReal 2 l) 0 h2α
    rw [mul_zero, smul_eq_mul, hone] at hsub
    have hcongr :
        ∀ y ∈ Ioi (0 : ℝ),
          TauCeti.Probability.noncentralChiSquaredPDFReal 2 l ((2 * α) * y) =
            (1 / 2 : ℝ) * Real.exp (-(β ^ 2 / α)) *
              (Real.exp (-(α * y)) * Real.besselI 0 (2 * β * Real.sqrt y)) := by
      intro y (hy : 0 < y)
      rw [TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI (by norm_num) hl
        (mul_pos h2α hy)]
      have hpow : (2 * α * y / (l : ℝ)) ^ ((2 : ℝ) / 4 - 1 / 2) = 1 := by
        rw [show (2 : ℝ) / 4 - 1 / 2 = 0 by ring, Real.rpow_zero]
      have hord : (2 : ℝ) / 2 - 1 = 0 := by ring
      have hsqrt : Real.sqrt ((l : ℝ) * (2 * α * y)) = 2 * |β| * Real.sqrt y := by
        change Real.sqrt ((2 * β ^ 2 / α) * (2 * α * y)) = 2 * |β| * Real.sqrt y
        have halg : (2 * β ^ 2 / α) * (2 * α * y) = (2 * β) ^ 2 * y := by field_simp
        rw [halg, Real.sqrt_mul (sq_nonneg (2 * β)), Real.sqrt_sq_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hexp :
          Real.exp (-(2 * α * y + (l : ℝ)) / 2) =
            Real.exp (-(β ^ 2 / α)) * Real.exp (-(α * y)) := by
        change Real.exp (-(2 * α * y + 2 * β ^ 2 / α) / 2) = _
        rw [← Real.exp_add]; congr 1; ring
      rw [hpow, mul_one, hord, hsqrt, besselI_zero_mul_abs, hexp]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hsub
    have hmul :
        (∫ y in Ioi (0 : ℝ), Real.exp (-(α * y)) * Real.besselI 0 (2 * β * Real.sqrt y)) *
          (α * Real.exp (-(β ^ 2 / α))) = 1 := by linarith
    calc
      ∫ y in Ioi (0 : ℝ), Real.exp (-(α * y)) * Real.besselI 0 (2 * β * Real.sqrt y) =
          ((∫ y in Ioi (0 : ℝ), Real.exp (-(α * y)) * Real.besselI 0 (2 * β * Real.sqrt y)) *
            (α * Real.exp (-(β ^ 2 / α)))) * ((1 / α) * Real.exp (β ^ 2 / α)) := by
        rw [mul_assoc,
          show α * Real.exp (-(β ^ 2 / α)) * (1 / α * Real.exp (β ^ 2 / α)) =
            (α * (1 / α)) * (Real.exp (-(β ^ 2 / α)) * Real.exp (β ^ 2 / α)) by ring,
          mul_one_div_cancel hα.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
          mul_one]
      _ = (1 / α) * Real.exp (β ^ 2 / α) := by rw [hmul, one_mul]

/-- Integrability of $y \mapsto \exp\left(-\frac{\beta}{4y} - \gamma y\right)$ on $(0, \infty)$ for
$\beta > 0$ and $\gamma > 0$ (`outage24.tex`, line 468). -/
theorem integrableOn_exp_inv_add_linear_Ioi {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-β / (4 * y) - γ * y)) (Ioi 0) := by
  have ha : 0 < 2 * γ := by positivity
  have hb : 0 < β / 2 := by positivity
  refine (ProbabilityTheory.integrableOn_gigKernel_Ioi 1 ha hb).congr_fun
    (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  rw [ProbabilityTheory.gigKernel_of_pos 1 (2 * γ) (β / 2) hy, sub_self, Real.rpow_zero, one_mul]
  congr 1; field_simp; ring

/-- **Gradshteyn & Ryzhik Eq. (3.324.1) (`outage24.tex`, line 468)**:
for $\beta > 0$ and $\gamma > 0$,
$\int_0^\infty \exp\left(-\frac{\beta}{4y} - \gamma y\right)\,dy =
\sqrt{\frac{\beta}{\gamma}} K_1\left(\sqrt{\beta \gamma}\right)$. -/
theorem integral_exp_inv_add_linear_eq_besselK_one {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-β / (4 * y) - γ * y) =
      Real.sqrt (β / γ) * Real.besselK 1 (Real.sqrt (β * γ)) := by
  have ha : 0 < 2 * γ := by positivity
  have hb : 0 < β / 2 := by positivity
  have hgig := ProbabilityTheory.integral_gigKernel_Ioi 1 ha hb
  have hcongr :
      ∀ y ∈ Ioi (0 : ℝ),
        Real.exp (-β / (4 * y) - γ * y) = ProbabilityTheory.gigKernel 1 (2 * γ) (β / 2) y := by
    intro y (hy : 0 < y)
    rw [ProbabilityTheory.gigKernel_of_pos 1 (2 * γ) (β / 2) hy, sub_self, Real.rpow_zero, one_mul]
    congr 1; field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hgig, ProbabilityTheory.gigNormConst_def,
    show (β / 2) / (2 * γ) = (1 / 4 : ℝ) * (β / γ) by ring,
    show (2 * γ) * (β / 2) = β * γ by ring,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  ring

/-! ### Proposition 2: Displayed and Repaired Instantaneous CSI Distributions & Outage Forms -/

private lemma prod_sum_factor {α β : Type*} (S : Finset α) (T : Finset β)
    (c1 c2 : ℝ) (f : α → ℝ) (g : β → ℝ) :
    (c1 * ∑ s ∈ S, f s) * (c2 * ∑ s' ∈ T, g s') =
      (c1 * c2) * ∑ s ∈ S, ∑ s' ∈ T, f s * g s' := by
  rw [mul_mul_mul_comm, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum T g (f s)

/-- Rate parameter $c^{\mathrm{disp}}(s, \lambda, \rho) =
\frac{\lambda^2 + s + s\rho^2 + 1}{(s + s\rho^2 + 1)(1 - \rho^2)\lambda}$ appearing in the exponent
of the paper's displayed instantaneous CSI PDF Eq. (24) and CDF Eq. (25). -/
def displayedExpRate (s : ℕ) (lamU ρ1 : ℝ) : ℝ :=
  (lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) /
    (((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * (1 - ρ1 ^ 2) * lamU)

theorem displayedExpRate_pos (s : ℕ) {lamU ρ1 : ℝ} (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1) :
    0 < displayedExpRate s lamU ρ1 := by
  unfold displayedExpRate
  have h1 : 0 < 1 - ρ1 ^ 2 := sub_pos.mpr hρ
  have h2 : 0 < (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1 := by positivity
  have h3 : 0 < lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1 := by positivity
  positivity

/-- Paper's displayed instantaneous CSI PDF (`outage24.tex`, Eq. (24),
line 460):
$f_{|g_{UR_{k,j}}|^2}(x) = \frac{NJ}{\lambda_U} \sum_{s=0}^{NJ-1}
\frac{(-1)^s \binom{NJ-1}{s}}{s + s\rho_1^2 + 1}
e^{-\frac{(\lambda_U^2 + s + s\rho_1^2 + 1)x}{(s + s\rho_1^2 + 1)(1 - \rho_1^2)\lambda_U}}$. -/
def displayedInstantPDF (K : ℕ) (lamU ρ1 x : ℝ) : ℝ :=
  ((K : ℝ) / lamU) * ∑ s ∈ Finset.range K,
    (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) *
      Real.exp (-(displayedExpRate s lamU ρ1 * x))

/-- Paper's displayed instantaneous CSI CDF (`outage24.tex`, Eq. (25),
lines 464–465):
$F_{|g_{UR_{k,j}}|^2}(x) = NJ (1 - \rho_1^2) \sum_{s=0}^{NJ-1}
\frac{(-1)^s \binom{NJ-1}{s}}{\lambda_U^2 + s + s\rho_1^2 + 1}
\left(1 - e^{-\frac{(\lambda_U^2 + s + s\rho_1^2 + 1)x}{(s + s\rho_1^2 + 1)(1 - \rho_1^2)\lambda_U}}
\right)$. -/
def displayedInstantCDF (K : ℕ) (lamU ρ1 x : ℝ) : ℝ :=
  (K : ℝ) * (1 - ρ1 ^ 2) * ∑ s ∈ Finset.range K,
    (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / (lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) *
      (1 - Real.exp (-(displayedExpRate s lamU ρ1 * x)))

@[simp]
theorem displayedInstantCDF_zero (K : ℕ) (lamU ρ1 : ℝ) : displayedInstantCDF K lamU ρ1 0 = 0 := by
  simp [displayedInstantCDF]

/-- Differentiating `displayedInstantCDF` with respect to $x$ yields `displayedInstantPDF` for
$\lambda_U > 0$ and $\rho_1^2 < 1$ (`outage24.tex`, Eqs. (24)–(25), lines 459–466). -/
theorem hasDerivAt_displayedInstantCDF (K : ℕ) {lamU ρ1 : ℝ} (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1)
    (x : ℝ) :
    HasDerivAt (displayedInstantCDF K lamU ρ1) (displayedInstantPDF K lamU ρ1 x) x := by
  have hcdf :
      displayedInstantCDF K lamU ρ1 = fun u ↦ (K : ℝ) * ∑ s ∈ Finset.range K,
        (1 - ρ1 ^ 2) * ((-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) /
          (lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) *
          (1 - Real.exp (-(displayedExpRate s lamU ρ1 * u)))) := by
    ext u; unfold displayedInstantCDF; rw [mul_assoc, Finset.mul_sum]
  rw [hcdf, displayedInstantPDF, div_eq_mul_inv, mul_assoc, Finset.mul_sum]
  refine HasDerivAt.const_mul (K : ℝ) ?_
  refine HasDerivAt.fun_sum fun s _ ↦ ?_
  have h1 : 1 - ρ1 ^ 2 ≠ 0 := (sub_pos.mpr hρ).ne'
  have h2 : (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1 ≠ 0 := by positivity
  have h3 : lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1 ≠ 0 := by positivity
  have hlin : HasDerivAt (fun u : ℝ ↦ -(displayedExpRate s lamU ρ1 * u))
      (-(displayedExpRate s lamU ρ1 * 1)) x :=
    ((hasDerivAt_id x).const_mul (displayedExpRate s lamU ρ1)).fun_neg
  have hexp := ((hlin.exp).const_sub 1).const_mul
    ((-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / (lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1))
  convert hexp.const_mul (1 - ρ1 ^ 2) using 1
  unfold displayedExpRate; field_simp

/-- **Eq. (24) $\to$ Eq. (25) (`\label{eq:pdf3}` to `\label{eq:cdf3}`, lines 459–466)**:
integrating the displayed PDF `displayedInstantPDF K lamU ρ1` over $[0, x]$ yields the displayed
CDF `displayedInstantCDF K lamU ρ1 x`. -/
theorem integral_displayedInstantPDF_eq_displayedInstantCDF (K : ℕ) {lamU ρ1 : ℝ}
    (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1) (x : ℝ) :
    ∫ u in (0 : ℝ)..x, displayedInstantPDF K lamU ρ1 u = displayedInstantCDF K lamU ρ1 x := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) x,
      HasDerivAt (displayedInstantCDF K lamU ρ1) (displayedInstantPDF K lamU ρ1 u) u :=
    fun u _ ↦ hasDerivAt_displayedInstantCDF K hlam hρ u
  have hcont : Continuous (displayedInstantPDF K lamU ρ1) := by unfold displayedInstantPDF; fun_prop
  have hint : IntervalIntegrable (displayedInstantPDF K lamU ρ1) volume 0 x :=
    hcont.intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, displayedInstantCDF_zero,
    sub_zero]

/-- **Exact evaluation of the integral in Eq. (23) (`\label{eq:pdf11}`, lines 454–460)**:
evaluating the Laplace–Bessel integral in Eq. (23) via Gradshteyn & Ryzhik Eq. (6.643.4) with
$\alpha = \frac{s + s\rho_1^2 + 1}{(1-\rho_1^2)\lambda_U}$ and $\beta = \frac{\sqrt{x}}{1-\rho_1^2}$
yields the exponent $-\frac{(s + s\rho_1^2 + 1 - \lambda_U^2)x}{(s + s\rho_1^2 + 1)(1-\rho_1^2)
\lambda_U}$ (with $-\lambda_U^2$ rather than $+\lambda_U^2$ in the numerator). -/
theorem integral_displayed_pdf11_eq (K : ℕ) {lamU ρ1 x : ℝ} (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1)
    (hx : 0 ≤ x) :
    ((K : ℝ) / ((1 - ρ1 ^ 2) * lamU ^ 2)) * ∑ s ∈ Finset.range K,
        (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) *
          ∫ y in Ioi (0 : ℝ),
            Real.exp (-(x + ((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * y) / ((1 - ρ1 ^ 2) * lamU)) *
              Real.besselI 0 (2 * Real.sqrt (lamU ^ 2 * x * y) / ((1 - ρ1 ^ 2) * lamU)) =
      ((K : ℝ) / lamU) * ∑ s ∈ Finset.range K,
        (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) *
          Real.exp (-((((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1 - lamU ^ 2) * x) /
            (((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * (1 - ρ1 ^ 2) * lamU))) := by
  have h1 : 0 < 1 - ρ1 ^ 2 := sub_pos.mpr hρ
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : 0 < (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1 := by positivity
  let α := ((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) / ((1 - ρ1 ^ 2) * lamU)
  let β := Real.sqrt x / (1 - ρ1 ^ 2)
  have hα : 0 < α := by positivity
  have hcongr :
      ∀ y ∈ Ioi (0 : ℝ),
        Real.exp (-(x + ((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * y) / ((1 - ρ1 ^ 2) * lamU)) *
            Real.besselI 0 (2 * Real.sqrt (lamU ^ 2 * x * y) / ((1 - ρ1 ^ 2) * lamU)) =
          Real.exp (-x / ((1 - ρ1 ^ 2) * lamU)) *
            (Real.exp (-(α * y)) * Real.besselI 0 (2 * β * Real.sqrt y)) := by
    intro y _
    have harg : 2 * Real.sqrt (lamU ^ 2 * x * y) / ((1 - ρ1 ^ 2) * lamU) = 2 * β * Real.sqrt y := by
      dsimp only [β]
      rw [Real.sqrt_mul (mul_nonneg (sq_nonneg lamU) hx), Real.sqrt_mul (sq_nonneg lamU),
        Real.sqrt_sq hlam.le]
      field_simp
    have hexp_split :
        Real.exp (-(x + ((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * y) / ((1 - ρ1 ^ 2) * lamU)) =
          Real.exp (-x / ((1 - ρ1 ^ 2) * lamU)) * Real.exp (-(α * y)) := by
      dsimp only [α]; rw [← Real.exp_add]; congr 1; ring
    rw [harg, hexp_split, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_besselI_zero hα β]
  have hβ2 : β ^ 2 = x / (1 - ρ1 ^ 2) ^ 2 := by dsimp only [β]; rw [div_pow, Real.sq_sqrt hx]
  have hexp_comb :
      Real.exp (-x / ((1 - ρ1 ^ 2) * lamU)) * ((1 / α) * Real.exp (β ^ 2 / α)) =
        (1 / α) * Real.exp (-((((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1 - lamU ^ 2) * x) /
          (((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * (1 - ρ1 ^ 2) * lamU))) := by
    rw [mul_left_comm, ← Real.exp_add, hβ2]; congr 2; dsimp only [α]; field_simp; ring
  have hrewrite :
      (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) *
          (Real.exp (-x / ((1 - ρ1 ^ 2) * lamU)) * (1 / α * Real.exp (β ^ 2 / α))) =
        (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) *
          (1 / α * Real.exp (-((((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1 - lamU ^ 2) * x) /
            (((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * (1 - ρ1 ^ 2) * lamU)))) := by
    rw [hexp_comb]
  rw [hrewrite]; dsimp only [α]; field_simp

/-- **Counterexample to normalization of the displayed density Eq. (24)**:
for $N = 1, J = 1$ ($K = 1$), $\lambda_U = 1$, and $\rho_1 = 0$, the displayed instantaneous CSI
density `displayedInstantPDF 1 1 0 x = exp (-2 * x)` integrates to $\frac{1}{2} \neq 1$ on
$(0, \infty)$. -/
theorem counterexample_displayedInstantPDF_not_normalized :
    (∫ x in Ioi (0 : ℝ), displayedInstantPDF 1 1 0 x) = 1 / 2 ∧
      (∫ x in Ioi (0 : ℝ), displayedInstantPDF 1 1 0 x) ≠ 1 := by
  have heval : ∫ x in Ioi (0 : ℝ), displayedInstantPDF 1 1 0 x = 1 / 2 := by
    have hcongr : ∀ x ∈ Ioi (0 : ℝ), displayedInstantPDF 1 1 0 x = Real.exp (-(2 * x)) := by
      intro x _; unfold displayedInstantPDF displayedExpRate; simp; norm_num
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_neg_div_Ioi (by norm_num : (0 : ℝ) < 2)]
  exact ⟨heval, by rw [heval]; norm_num⟩

/-- Paper's displayed closed-form outage probability (`outage24.tex`, Proposition 2, Eq. (16),
lines 413–417):
$F_{\overline{\iota}_{U(R_{k,j})}}(\gamma_T)$ expressed in terms of the first-order modified Bessel
function of the second kind $K_1$ (`Real.besselK 1`). -/
def displayedOutageProb (N J : ℕ) (lamU lamB ρ1 ρ2 Υ γT : ℝ) : ℝ :=
  (((N : ℝ) ^ 2 * (J : ℝ) ^ 2 * (1 - ρ1 ^ 2)) / lamB) *
    ∑ s ∈ Finset.range (N * J), ∑ s' ∈ Finset.range (N * J),
      ((-1 : ℝ) ^ (s + s') * ((N * J - 1).choose s : ℝ) * ((N * J - 1).choose s' : ℝ) /
        ((lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * ((s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1))) *
      ((((s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) * (1 - ρ2 ^ 2) * lamB) /
          (lamB ^ 2 + (s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) -
        Real.sqrt
          ((4 * (lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) *
              ((s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) * (1 - ρ2 ^ 2) * lamB * γT) /
            ((lamB ^ 2 + (s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) *
              ((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * (1 - ρ1 ^ 2) * lamU * Υ)) *
        Real.besselK 1
          (Real.sqrt
            ((4 * (lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) *
                (lamB ^ 2 + (s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) * γT) /
              (((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * (1 - ρ1 ^ 2) *
                ((s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) * (1 - ρ2 ^ 2) * lamB * lamU * Υ))))

/-- **Proposition 2 (displayed integral derivation, `outage24.tex`, lines 377–379, 412–417,
467–468)**:
substituting the displayed CDF `displayedInstantCDF (N * J) lamU ρ1` (Eq. (25) `\label{eq:cdf3}`)
and displayed PDF `displayedInstantPDF (N * J) lamB ρ2` (Eq. (24) `\label{eq:pdf3}`) into the
outage integral Eq. (11) and applying Gradshteyn & Ryzhik Eq. (3.324.1)
yields the displayed closed-form outage expression `displayedOutageProb N J lamU lamB ρ1 ρ2 Υ γT`
(Eq. (16) `\label{eq:outage2}`). -/
theorem prop_two_displayed_outage_eq_integral (N J : ℕ) {lamU lamB ρ1 ρ2 Υ γT : ℝ}
    (hlamU : 0 < lamU) (hlamB : 0 < lamB) (hρ1 : ρ1 ^ 2 < 1) (hρ2 : ρ2 ^ 2 < 1) (hΥ : 0 < Υ)
    (hγT : 0 < γT) :
    outageIntegral (displayedInstantCDF (N * J) lamU ρ1) (displayedInstantPDF (N * J) lamB ρ2) Υ
      γT = displayedOutageProb N J lamU lamB ρ1 ρ2 Υ γT := by
  unfold outageIntegral displayedInstantCDF displayedInstantPDF displayedOutageProb
  have hcongr_outer :
      (fun y : ℝ ↦
        (((N * J : ℕ) : ℝ) * (1 - ρ1 ^ 2) *
          ∑ s ∈ Finset.range (N * J),
            (-1 : ℝ) ^ s * ((N * J - 1).choose s : ℝ) /
              (lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) *
              (1 - Real.exp (-(displayedExpRate s lamU ρ1 * (γT / (y * Υ)))))) *
          ((((N * J : ℕ) : ℝ) / lamB) *
            ∑ s' ∈ Finset.range (N * J),
              (-1 : ℝ) ^ s' * ((N * J - 1).choose s' : ℝ) /
                ((s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) *
                Real.exp (-(displayedExpRate s' lamB ρ2 * y)))) =
      fun y : ℝ ↦
        (((N : ℝ) ^ 2 * (J : ℝ) ^ 2 * (1 - ρ1 ^ 2)) / lamB) *
          ∑ s ∈ Finset.range (N * J), ∑ s' ∈ Finset.range (N * J),
            ((-1 : ℝ) ^ (s + s') * ((N * J - 1).choose s : ℝ) *
              ((N * J - 1).choose s' : ℝ) /
              ((lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) *
                ((s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1))) *
            (Real.exp (-(displayedExpRate s' lamB ρ2 * y)) -
              Real.exp (-(4 * displayedExpRate s lamU ρ1 * γT / Υ) / (4 * y) -
                displayedExpRate s' lamB ρ2 * y)) := by
    ext y; rw [prod_sum_factor]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
      have hexp_prod :
          (1 - Real.exp (-(displayedExpRate s lamU ρ1 * (γT / (y * Υ))))) *
              Real.exp (-(displayedExpRate s' lamB ρ2 * y)) =
            Real.exp (-(displayedExpRate s' lamB ρ2 * y)) -
              Real.exp (-(4 * displayedExpRate s lamU ρ1 * γT / Υ) / (4 * y) -
                displayedExpRate s' lamB ρ2 * y) := by
        rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; field_simp; ring
      rw [← hexp_prod, pow_add]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hcongr_outer, integral_const_mul]; congr 1
  have hint_inner : ∀ s s' : ℕ, IntegrableOn (fun y : ℝ ↦
      ((-1 : ℝ) ^ (s + s') * ((N * J - 1).choose s : ℝ) * ((N * J - 1).choose s' : ℝ) /
        ((lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * ((s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1))) *
      (Real.exp (-(displayedExpRate s' lamB ρ2 * y)) -
        Real.exp (-(4 * displayedExpRate s lamU ρ1 * γT / Υ) / (4 * y) -
          displayedExpRate s' lamB ρ2 * y))) (Ioi 0) := fun s s' ↦ by
    have hγ := displayedExpRate_pos s' hlamB hρ2
    have hβ : 0 < 4 * displayedExpRate s lamU ρ1 * γT / Υ := by
      have := displayedExpRate_pos s hlamU hρ1; positivity
    exact ((integrableOn_exp_neg_mul_Ioi hγ).sub
      (integrableOn_exp_inv_add_linear_Ioi hβ hγ)).const_mul _
  rw [integral_finsetSum _ (fun s _ ↦ integrable_finsetSum _ (fun s' _ ↦ hint_inner s s'))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum _ (fun s' _ ↦ hint_inner s s')]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hγ := displayedExpRate_pos s' hlamB hρ2
  have hβ : 0 < 4 * displayedExpRate s lamU ρ1 * γT / Υ := by
    have := displayedExpRate_pos s hlamU hρ1; positivity
  rw [integral_const_mul,
    integral_sub (integrableOn_exp_neg_mul_Ioi hγ) (integrableOn_exp_inv_add_linear_Ioi hβ hγ),
    integral_exp_neg_div_Ioi hγ, integral_exp_inv_add_linear_eq_besselK_one hβ hγ]; congr 1
  have h1 : 1 - ρ1 ^ 2 ≠ 0 := (sub_pos.mpr hρ1).ne'
  have h2 : 1 - ρ2 ^ 2 ≠ 0 := (sub_pos.mpr hρ2).ne'
  have hs : (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1 ≠ 0 := by positivity
  have hs' : (s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1 ≠ 0 := by positivity
  have hUs : lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1 ≠ 0 := by positivity
  have hBs' : lamB ^ 2 + (s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1 ≠ 0 := by positivity
  have hrec :
      1 / displayedExpRate s' lamB ρ2 =
        (((s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) * (1 - ρ2 ^ 2) * lamB) /
          (lamB ^ 2 + (s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) := by
    unfold displayedExpRate; field_simp
  have hquot :
      (4 * displayedExpRate s lamU ρ1 * γT / Υ) / displayedExpRate s' lamB ρ2 =
        (4 * (lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) *
            ((s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) * (1 - ρ2 ^ 2) * lamB * γT) /
          ((lamB ^ 2 + (s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) *
            ((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * (1 - ρ1 ^ 2) * lamU * Υ) := by
    unfold displayedExpRate; field_simp
  have hprod :
      (4 * displayedExpRate s lamU ρ1 * γT / Υ) * displayedExpRate s' lamB ρ2 =
        (4 * (lamU ^ 2 + (s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) *
            (lamB ^ 2 + (s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) * γT) /
          (((s : ℝ) + (s : ℝ) * ρ1 ^ 2 + 1) * (1 - ρ1 ^ 2) *
            ((s' : ℝ) + (s' : ℝ) * ρ2 ^ 2 + 1) * (1 - ρ2 ^ 2) * lamB * lamU * Υ) := by
    unfold displayedExpRate; field_simp
  rw [hrec, hquot, hprod]

/-! #### Repaired Normalized Instantaneous CSI Distribution and Repaired Proposition 2 -/

/-- Rate parameter $c^{\mathrm{rep}}(s, \lambda, \rho) =
\frac{s + 1}{(s - s\rho^2 + 1)\lambda}$ of the properly normalized instantaneous CSI
distribution. -/
def repairedExpRate (s : ℕ) (lamU ρ1 : ℝ) : ℝ :=
  ((s : ℝ) + 1) / (((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) * lamU)

theorem repairedExpRate_pos (s : ℕ) {lamU ρ1 : ℝ} (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1) :
    0 < repairedExpRate s lamU ρ1 := by
  unfold repairedExpRate
  have h1 : 0 < 1 - ρ1 ^ 2 := sub_pos.mpr hρ
  have h2 : 0 < (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 := by
    rw [show (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 = (s : ℝ) * (1 - ρ1 ^ 2) + 1 by ring]; positivity
  positivity

/-- Repaired normalized instantaneous CSI PDF (`outage24.tex`, repaired Eq. (24) `\label{eq:pdf3}`):
$f_{|g_{UR_{k,j}}|^2}^{\mathrm{rep}}(x) = \frac{NJ}{\lambda_U} \sum_{s=0}^{NJ-1}
\frac{(-1)^s \binom{NJ-1}{s}}{s - s\rho_1^2 + 1} e^{-\frac{(s+1)x}{(s - s\rho_1^2 + 1)\lambda_U}}$.
-/
def repairedInstantPDF (K : ℕ) (lamU ρ1 x : ℝ) : ℝ :=
  ((K : ℝ) / lamU) * ∑ s ∈ Finset.range K,
    (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) *
      Real.exp (-(repairedExpRate s lamU ρ1 * x))

/-- Repaired normalized instantaneous CSI CDF (`outage24.tex`, repaired Eq. (25) `\label{eq:cdf3}`):
$F_{|g_{UR_{k,j}}|^2}^{\mathrm{rep}}(x) = NJ \sum_{s=0}^{NJ-1}
\frac{(-1)^s \binom{NJ-1}{s}}{s + 1}
\left(1 - e^{-\frac{(s+1)x}{(s - s\rho_1^2 + 1)\lambda_U}}\right)$. -/
def repairedInstantCDF (K : ℕ) (lamU ρ1 x : ℝ) : ℝ :=
  (K : ℝ) * ∑ s ∈ Finset.range K,
    (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1) *
      (1 - Real.exp (-(repairedExpRate s lamU ρ1 * x)))

@[simp]
theorem repairedInstantCDF_zero (K : ℕ) (lamU ρ1 : ℝ) : repairedInstantCDF K lamU ρ1 0 = 0 := by
  simp [repairedInstantCDF]

/-- **Repaired Eq. (17) & (23) $\to$ Eq. (24) (`\label{eq:pdf11}` to `\label{eq:pdf3}`)**:
marginalizing the normalized conditional density `repairedCondPDF lamU ρ1 x y` against the outdated
order-statistic density `outdatedMaxPDF K lamU y` over $y \in (0, \infty)$ via Gradshteyn & Ryzhik
Eq. (6.643.4) yields `repairedInstantPDF K lamU ρ1 x`. -/
theorem integral_repairedCondPDF_mul_outdatedMaxPDF (K : ℕ) {lamU ρ1 x : ℝ} (hlam : 0 < lamU)
    (hρ : ρ1 ^ 2 < 1) (hx : 0 ≤ x) :
    ∫ y in Ioi (0 : ℝ), repairedCondPDF lamU ρ1 x y * outdatedMaxPDF K lamU y =
      repairedInstantPDF K lamU ρ1 x := by
  unfold repairedCondPDF outdatedMaxPDF repairedInstantPDF
  have h1 : 0 < 1 - ρ1 ^ 2 := sub_pos.mpr hρ
  have hcongr_sum :
      (fun y : ℝ ↦
        (Real.exp (-(x + ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) / ((1 - ρ1 ^ 2) * lamU) *
          Real.besselI 0 (2 * ρ1 * Real.sqrt (x * y) / ((1 - ρ1 ^ 2) * lamU))) *
        ((K : ℝ) / lamU *
          ∑ s ∈ Finset.range K,
            (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) *
              Real.exp (-(((s : ℝ) + 1) * y) / lamU))) =
      fun y : ℝ ↦
        ((K : ℝ) / ((1 - ρ1 ^ 2) * lamU ^ 2)) *
          ∑ s ∈ Finset.range K,
            (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) *
              Real.exp (-x / ((1 - ρ1 ^ 2) * lamU)) *
              (Real.exp (-((((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) / ((1 - ρ1 ^ 2) * lamU)) * y)) *
                Real.besselI 0
                  ((2 * (ρ1 * Real.sqrt x / ((1 - ρ1 ^ 2) * lamU))) * Real.sqrt y)) := by
    ext y; rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hexp_y :
        Real.exp (-(x + ρ1 ^ 2 * y) / ((1 - ρ1 ^ 2) * lamU)) *
            Real.exp (-(((s : ℝ) + 1) * y) / lamU) =
          Real.exp (-x / ((1 - ρ1 ^ 2) * lamU)) *
            Real.exp (-((((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) / ((1 - ρ1 ^ 2) * lamU)) * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    have hsqrt_xy :
        2 * ρ1 * Real.sqrt (x * y) / ((1 - ρ1 ^ 2) * lamU) =
          (2 * (ρ1 * Real.sqrt x / ((1 - ρ1 ^ 2) * lamU))) * Real.sqrt y := by
      rw [Real.sqrt_mul hx]; ring
    rw [hsqrt_xy]
    simp only [sq, div_eq_mul_inv, mul_inv] at hexp_y ⊢
    linear_combination
      ((-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) * (K : ℝ) * (1 - ρ1 * ρ1)⁻¹ * lamU⁻¹ * lamU⁻¹ *
        Real.besselI 0 ((2 * (ρ1 * Real.sqrt x * ((1 - ρ1 * ρ1)⁻¹ * lamU⁻¹))) * Real.sqrt y)) *
        hexp_y
  rw [hcongr_sum, integral_const_mul]
  have hint_s :
      ∀ s : ℕ,
        IntegrableOn
          (fun y : ℝ ↦
            (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) *
              Real.exp (-x / ((1 - ρ1 ^ 2) * lamU)) *
              (Real.exp (-((((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) / ((1 - ρ1 ^ 2) * lamU)) * y)) *
                Real.besselI 0 ((2 * (ρ1 * Real.sqrt x / ((1 - ρ1 ^ 2) * lamU))) * Real.sqrt y)))
          (Ioi 0) := by
    intro s
    have hs : 0 < (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 := by
      rw [show (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 = (s : ℝ) * (1 - ρ1 ^ 2) + 1 by ring]; positivity
    have hα : 0 < ((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) / ((1 - ρ1 ^ 2) * lamU) := by positivity
    exact (integrableOn_exp_mul_besselI_zero_Ioi hα
      (ρ1 * Real.sqrt x / ((1 - ρ1 ^ 2) * lamU))).const_mul _
  rw [integral_finsetSum _ (fun s _ ↦ hint_s s), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : 0 < (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 := by
    rw [show (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 = (s : ℝ) * (1 - ρ1 ^ 2) + 1 by ring]; positivity
  let α := ((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) / ((1 - ρ1 ^ 2) * lamU)
  let β := ρ1 * Real.sqrt x / ((1 - ρ1 ^ 2) * lamU)
  have hα : 0 < α := by positivity
  rw [integral_const_mul, integral_exp_mul_besselI_zero hα β]
  have hβ2 : β ^ 2 = ρ1 ^ 2 * x / ((1 - ρ1 ^ 2) ^ 2 * lamU ^ 2) := by
    dsimp only [β]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hx]
  have hexp_comb :
      Real.exp (-x / ((1 - ρ1 ^ 2) * lamU)) * ((1 / α) * Real.exp (β ^ 2 / α)) =
        (1 / α) * Real.exp (-(repairedExpRate s lamU ρ1 * x)) := by
    rw [mul_left_comm, ← Real.exp_add, hβ2]; congr 2; dsimp only [α, repairedExpRate]
    field_simp; ring
  have hrewrite :
      (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) * Real.exp (-x / ((1 - ρ1 ^ 2) * lamU)) *
          (1 / α * Real.exp (β ^ 2 / α)) =
        (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) *
          (Real.exp (-x / ((1 - ρ1 ^ 2) * lamU)) * (1 / α * Real.exp (β ^ 2 / α))) := by ring
  rw [hrewrite, hexp_comb]; dsimp only [α]; field_simp

/-- Differentiating `repairedInstantCDF` with respect to $x$ yields `repairedInstantPDF` for
$\lambda_U > 0$ and $\rho_1^2 < 1$. -/
theorem hasDerivAt_repairedInstantCDF (K : ℕ) {lamU ρ1 : ℝ} (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1)
    (x : ℝ) :
    HasDerivAt (repairedInstantCDF K lamU ρ1) (repairedInstantPDF K lamU ρ1 x) x := by
  unfold repairedInstantCDF repairedInstantPDF
  rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum]
  refine HasDerivAt.const_mul (K : ℝ) ?_
  refine HasDerivAt.fun_sum fun s _ ↦ ?_
  have h1 : 0 < 1 - ρ1 ^ 2 := sub_pos.mpr hρ
  have hs : (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 ≠ 0 := by
    rw [show (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 = (s : ℝ) * (1 - ρ1 ^ 2) + 1 by ring]; positivity
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  have hlin : HasDerivAt (fun u : ℝ ↦ -(repairedExpRate s lamU ρ1 * u))
      (-(repairedExpRate s lamU ρ1 * 1)) x :=
    ((hasDerivAt_id x).const_mul (repairedExpRate s lamU ρ1)).fun_neg
  convert (((hlin.exp).const_sub 1).const_mul
    ((-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1))) using 1
  unfold repairedExpRate; field_simp

/-- **Repaired Eq. (24) $\to$ Eq. (25)**: integrating `repairedInstantPDF K lamU ρ1` over $[0, x]$
yields `repairedInstantCDF K lamU ρ1 x`. -/
theorem integral_repairedInstantPDF_eq_repairedInstantCDF (K : ℕ) {lamU ρ1 : ℝ} (hlam : 0 < lamU)
    (hρ : ρ1 ^ 2 < 1) (x : ℝ) :
    ∫ u in (0 : ℝ)..x, repairedInstantPDF K lamU ρ1 u = repairedInstantCDF K lamU ρ1 x := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) x,
      HasDerivAt (repairedInstantCDF K lamU ρ1) (repairedInstantPDF K lamU ρ1 u) u :=
    fun u _ ↦ hasDerivAt_repairedInstantCDF K hlam hρ u
  have hcont : Continuous (repairedInstantPDF K lamU ρ1) := by unfold repairedInstantPDF; fun_prop
  have hint : IntervalIntegrable (repairedInstantPDF K lamU ρ1) volume 0 x :=
    hcont.intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, repairedInstantCDF_zero,
    sub_zero]

/-- **Normalization of `repairedInstantPDF`**: for $K \ge 1$, $\lambda_U > 0$, and $\rho_1^2 < 1$,
$\int_0^\infty f_{|g_{UR_{k,j}}|^2}^{\mathrm{rep}}(x)\,dx = 1$. -/
theorem integral_repairedInstantPDF_Ioi_eq_one {K : ℕ} (hK : 1 ≤ K) {lamU ρ1 : ℝ}
    (hlam : 0 < lamU) (hρ : ρ1 ^ 2 < 1) :
    ∫ x in Ioi (0 : ℝ), repairedInstantPDF K lamU ρ1 x = 1 := by
  unfold repairedInstantPDF
  rw [integral_const_mul]
  have hint_s :
      ∀ s : ℕ,
        IntegrableOn
          (fun x : ℝ ↦
            (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) *
              Real.exp (-(repairedExpRate s lamU ρ1 * x))) (Ioi 0) :=
    fun s ↦ (integrableOn_exp_neg_mul_Ioi (repairedExpRate_pos s hlam hρ)).const_mul _
  rw [integral_finsetSum _ (fun s _ ↦ hint_s s)]
  have hsum :
      (∑ s ∈ Finset.range K,
        ∫ x in Ioi (0 : ℝ),
          (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) *
            Real.exp (-(repairedExpRate s lamU ρ1 * x))) =
      lamU * ∑ s ∈ Finset.range K,
        (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : 0 < 1 - ρ1 ^ 2 := sub_pos.mpr hρ
    have hs : (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 ≠ 0 := by
      rw [show (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 = (s : ℝ) * (1 - ρ1 ^ 2) + 1 by ring]; positivity
    have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
    rw [integral_const_mul, integral_exp_neg_div_Ioi (repairedExpRate_pos s hlam hρ)]
    unfold repairedExpRate; field_simp
  rw [hsum, show (K : ℝ) / lamU * (lamU * ∑ s ∈ Finset.range K,
      (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1)) =
    ((K : ℝ) / lamU * lamU) * ∑ s ∈ Finset.range K,
      (-1 : ℝ) ^ s * ((K - 1).choose s : ℝ) / ((s : ℝ) + 1) by ring,
    div_mul_cancel₀ _ hlam.ne', sum_alternating_choose_div_succ hK]

/-- Repaired normalized closed-form outage probability (`outage24.tex`, repaired Proposition 2):
obtained by integrating `repairedInstantCDF (N * J) lamU ρ1` against
`repairedInstantPDF (N * J) lamB ρ2` via Gradshteyn & Ryzhik Eq. (3.324.1). -/
def repairedOutageProb (N J : ℕ) (lamU lamB ρ1 ρ2 Υ γT : ℝ) : ℝ :=
  (((N : ℝ) ^ 2 * (J : ℝ) ^ 2) / lamB) *
    ∑ s ∈ Finset.range (N * J), ∑ s' ∈ Finset.range (N * J),
      ((-1 : ℝ) ^ (s + s') * ((N * J - 1).choose s : ℝ) * ((N * J - 1).choose s' : ℝ) /
        (((s : ℝ) + 1) * ((s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1))) *
      ((((s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1) * lamB) / ((s' : ℝ) + 1) -
        Real.sqrt
          ((4 * ((s : ℝ) + 1) * ((s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1) * lamB * γT) /
            (((s' : ℝ) + 1) * ((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) * lamU * Υ)) *
        Real.besselK 1
          (Real.sqrt
            ((4 * ((s : ℝ) + 1) * ((s' : ℝ) + 1) * γT) /
              (((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) *
                ((s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1) * lamB * lamU * Υ))))

/-- **Proposition 2 (repaired normalized outage probability, `outage24.tex`, lines 377–379,
412–417, 467–468)**:
substituting the normalized CDF `repairedInstantCDF (N * J) lamU ρ1` and normalized PDF
`repairedInstantPDF (N * J) lamB ρ2` into the outage integral Eq. (11) and
applying Gradshteyn & Ryzhik Eq. (3.324.1) yields `repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT`. -/
theorem prop_two_repaired_outage_eq_integral (N J : ℕ) {lamU lamB ρ1 ρ2 Υ γT : ℝ}
    (hlamU : 0 < lamU) (hlamB : 0 < lamB) (hρ1 : ρ1 ^ 2 < 1) (hρ2 : ρ2 ^ 2 < 1) (hΥ : 0 < Υ)
    (hγT : 0 < γT) :
    outageIntegral (repairedInstantCDF (N * J) lamU ρ1) (repairedInstantPDF (N * J) lamB ρ2) Υ
      γT = repairedOutageProb N J lamU lamB ρ1 ρ2 Υ γT := by
  unfold outageIntegral repairedInstantCDF repairedInstantPDF repairedOutageProb
  have hcongr_outer :
      (fun y : ℝ ↦
        (((N * J : ℕ) : ℝ) *
          ∑ s ∈ Finset.range (N * J),
            (-1 : ℝ) ^ s * ((N * J - 1).choose s : ℝ) / ((s : ℝ) + 1) *
              (1 - Real.exp (-(repairedExpRate s lamU ρ1 * (γT / (y * Υ)))))) *
          ((((N * J : ℕ) : ℝ) / lamB) *
            ∑ s' ∈ Finset.range (N * J),
              (-1 : ℝ) ^ s' * ((N * J - 1).choose s' : ℝ) /
                ((s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1) *
                Real.exp (-(repairedExpRate s' lamB ρ2 * y)))) =
      fun y : ℝ ↦
        (((N : ℝ) ^ 2 * (J : ℝ) ^ 2) / lamB) *
          ∑ s ∈ Finset.range (N * J), ∑ s' ∈ Finset.range (N * J),
            ((-1 : ℝ) ^ (s + s') * ((N * J - 1).choose s : ℝ) *
              ((N * J - 1).choose s' : ℝ) /
              (((s : ℝ) + 1) * ((s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1))) *
            (Real.exp (-(repairedExpRate s' lamB ρ2 * y)) -
              Real.exp (-(4 * repairedExpRate s lamU ρ1 * γT / Υ) / (4 * y) -
                repairedExpRate s' lamB ρ2 * y)) := by
    ext y; rw [prod_sum_factor]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
      have hexp_prod :
          (1 - Real.exp (-(repairedExpRate s lamU ρ1 * (γT / (y * Υ))))) *
              Real.exp (-(repairedExpRate s' lamB ρ2 * y)) =
            Real.exp (-(repairedExpRate s' lamB ρ2 * y)) -
              Real.exp (-(4 * repairedExpRate s lamU ρ1 * γT / Υ) / (4 * y) -
                repairedExpRate s' lamB ρ2 * y) := by
        rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; field_simp; ring
      rw [← hexp_prod, pow_add]
      simp only [div_eq_mul_inv, mul_inv]
      ring
  rw [hcongr_outer, integral_const_mul]
  congr 1
  have hint_inner :
      ∀ s s' : ℕ,
        IntegrableOn
          (fun y : ℝ ↦
            ((-1 : ℝ) ^ (s + s') * ((N * J - 1).choose s : ℝ) *
              ((N * J - 1).choose s' : ℝ) /
              (((s : ℝ) + 1) * ((s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1))) *
            (Real.exp (-(repairedExpRate s' lamB ρ2 * y)) -
              Real.exp (-(4 * repairedExpRate s lamU ρ1 * γT / Υ) / (4 * y) -
                repairedExpRate s' lamB ρ2 * y))) (Ioi 0) := by
    intro s s'
    have hγ := repairedExpRate_pos s' hlamB hρ2
    have hβ : 0 < 4 * repairedExpRate s lamU ρ1 * γT / Υ := by
      have := repairedExpRate_pos s hlamU hρ1; positivity
    exact ((integrableOn_exp_neg_mul_Ioi hγ).sub
      (integrableOn_exp_inv_add_linear_Ioi hβ hγ)).const_mul _
  rw [integral_finsetSum _ (fun s _ ↦ integrable_finsetSum _ (fun s' _ ↦ hint_inner s s'))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum _ (fun s' _ ↦ hint_inner s s')]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hγ := repairedExpRate_pos s' hlamB hρ2
  have hβ : 0 < 4 * repairedExpRate s lamU ρ1 * γT / Υ := by
    have := repairedExpRate_pos s hlamU hρ1; positivity
  rw [integral_const_mul,
    integral_sub (integrableOn_exp_neg_mul_Ioi hγ) (integrableOn_exp_inv_add_linear_Ioi hβ hγ),
    integral_exp_neg_div_Ioi hγ, integral_exp_inv_add_linear_eq_besselK_one hβ hγ]
  congr 1
  have h1 : 0 < 1 - ρ1 ^ 2 := sub_pos.mpr hρ1
  have h2 : 0 < 1 - ρ2 ^ 2 := sub_pos.mpr hρ2
  have hs : (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 ≠ 0 := by
    rw [show (s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1 = (s : ℝ) * (1 - ρ1 ^ 2) + 1 by ring]; positivity
  have hs' : (s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1 ≠ 0 := by
    rw [show (s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1 = (s' : ℝ) * (1 - ρ2 ^ 2) + 1 by ring]; positivity
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  have hs'1 : (s' : ℝ) + 1 ≠ 0 := by positivity
  have hrec :
      1 / repairedExpRate s' lamB ρ2 =
        (((s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1) * lamB) / ((s' : ℝ) + 1) := by
    unfold repairedExpRate; field_simp
  have hquot :
      (4 * repairedExpRate s lamU ρ1 * γT / Υ) / repairedExpRate s' lamB ρ2 =
        (4 * ((s : ℝ) + 1) * ((s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1) * lamB * γT) /
          (((s' : ℝ) + 1) * ((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) * lamU * Υ) := by
    unfold repairedExpRate; field_simp
  have hprod :
      (4 * repairedExpRate s lamU ρ1 * γT / Υ) * repairedExpRate s' lamB ρ2 =
        (4 * ((s : ℝ) + 1) * ((s' : ℝ) + 1) * γT) /
          (((s : ℝ) - (s : ℝ) * ρ1 ^ 2 + 1) *
            ((s' : ℝ) - (s' : ℝ) * ρ2 ^ 2 + 1) * lamB * lamU * Υ) := by
    unfold repairedExpRate; field_simp
  rw [hrec, hquot, hprod]

/-! ### Section IV.B: Outage Considering Element Failure (Eq. (26)) and Section V Properties -/

/-- Set of active (non-failed) element indices $\{e \in \mathrm{Fin}\ M' \mid q \le e\}$ when the
first $q$ elements of RIS block $R_{k,j}$ fail (`outage24.tex`, Section IV.B, line 478:
"$M' - q$ operating elements in RIS block $R_{k,j}$ starting from element index $q + 1$"). -/
def activeElements (M' q : ℕ) : Finset (Fin M') :=
  Finset.univ.filter fun e : Fin M' ↦ q ≤ (e : ℕ)

/-- Cardinality of `activeElements M' q` is $M' - q$ (`outage24.tex`, line 478). -/
@[simp]
theorem card_activeElements (M' q : ℕ) : (activeElements M' q).card = M' - q := by
  unfold activeElements
  have hbij :
      (Finset.univ.filter fun e : Fin M' ↦ q ≤ (e : ℕ)).card =
        (Finset.Ico q M').card := by
    refine Finset.card_bij (fun e _ ↦ (e : ℕ)) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at he ⊢
      exact ⟨he, e.isLt⟩
    · intro e₁ _ e₂ _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Deterministic path gain parameter $\Upsilon_{U,k,j}^{(q)}$ when the first $q$ elements out of
$M'$ fail, summing over the remaining $M' - q$ active elements (`outage24.tex`, Section IV.B,
lines 478–484). -/
def upsilonParamActive {M' : ℕ} (q : ℕ) (P ν N0 : ℝ) (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) : ℝ :=
  snrScale P ν N0 *
    ‖∑ l ∈ activeElements M' q, ∑ s ∈ activeElements M' q, ∑ m ∈ activeElements M' q,
      zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2

/-- When $q = 0$ (no failed elements), `upsilonParamActive 0` coincides with the full-block gain
parameter `upsilonParam` (`outage24.tex`, lines 478–484). -/
theorem upsilonParamActive_zero_eq_upsilonParam {M' : ℕ} (P ν N0 : ℝ)
    {a : Fin M' → Fin M' → ℝ} (ha : ∀ l s : Fin M', 0 ≤ a l s) {dUR dRB : ℝ} (hdUR : 0 < dUR)
    (hdRB : 0 < dRB) (δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) :
    upsilonParamActive 0 P ν N0 a dUR dRB δ Ψ θ Φ = upsilonParam P ν N0 a dUR dRB δ Ψ θ Φ := by
  have hact : activeElements M' 0 = Finset.univ := by ext e; simp [activeElements]
  rw [upsilonParamActive, hact, upsilonParam_eq_normSq P ν N0 ha hdUR hdRB δ Ψ θ Φ]

/-- When $q = M'$ (all elements failed), `upsilonParamActive M'` vanishes. -/
@[simp]
theorem upsilonParamActive_self_eq_zero {M' : ℕ} (P ν N0 : ℝ) (a : Fin M' → Fin M' → ℝ)
    (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) :
    upsilonParamActive M' P ν N0 a dUR dRB δ Ψ θ Φ = 0 := by
  have hact : activeElements M' M' = ∅ := by
    ext e; simp [activeElements, not_le_of_gt e.isLt]
  simp [upsilonParamActive, hact]

/-- **Law of total probability for RIS outage with element failures (`outage24.tex`, Eq. (26),
line 482)**:
$F_{\overline{\iota}_{U(R_{k,j})}}(\gamma_T) =
\sum_{q=0}^{M'} P(Q = q) F_{\overline{\iota}_{U(R_{k,j})}}^q(\gamma_T)$. -/
def totalOutageProb (M' : ℕ) (p : ℝ) (outageGivenFailures : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.range (M' + 1), elementFailurePMF M' p q * outageGivenFailures q

theorem totalOutageProb_def (M' : ℕ) (p : ℝ) (outageGivenFailures : ℕ → ℝ) :
    totalOutageProb M' p outageGivenFailures =
      ∑ q ∈ Finset.range (M' + 1), elementFailurePMF M' p q * outageGivenFailures q := rfl

/-- Total outage probability specialized to the paper's displayed outage formula
`displayedOutageProb` (`outage24.tex`, Eqs. (16) and (26)). -/
def totalDisplayedOutageProb {M' : ℕ} (N J : ℕ) (p lamU lamB ρ1 ρ2 P ν N0 : ℝ)
    (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) (γT : ℝ) : ℝ :=
  totalOutageProb M' p fun q ↦
    displayedOutageProb N J lamU lamB ρ1 ρ2 (upsilonParamActive q P ν N0 a dUR dRB δ Ψ θ Φ) γT

/-- Total outage probability specialized to the repaired normalized outage formula
`repairedOutageProb` (`outage24.tex`, repaired Eqs. (16) and (26)). -/
def totalRepairedOutageProb {M' : ℕ} (N J : ℕ) (p lamU lamB ρ1 ρ2 P ν N0 : ℝ)
    (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) (γT : ℝ) : ℝ :=
  totalOutageProb M' p fun q ↦
    repairedOutageProb N J lamU lamB ρ1 ρ2 (upsilonParamActive q P ν N0 a dUR dRB δ Ψ θ Φ) γT

/-- **Theorem of total probability on the binomial probability space $\mathrm{Bin}(M', p)$
(`outage24.tex`, lines 479–484)**:
`totalOutageProb M' p Fq` equals the expectation $\int q, F^q(\gamma_T)\,d\mathrm{Bin}(M', p)$ of
the conditional outage probability $F^Q(\gamma_T)$ with respect to the binomial distribution
$\mathrm{Bin}(M', p)$ of Proposition 1. -/
theorem totalOutageProb_eq_integral_binomial (M' : ℕ) (p : unitInterval)
    (outageGivenFailures : ℕ → ℝ) :
    totalOutageProb M' (p : ℝ) outageGivenFailures =
      ∫ q : ℕ, outageGivenFailures q ∂(Bin(M', p)) := by
  rw [integral_binomial, ← M'.range_succ_eq_Iic, totalOutageProb_def]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_range, Nat.lt_add_one_iff] at hq
  simp [elementFailurePMF_def, smul_eq_mul]

/-- At $p = 0$ (no element failures), the total outage probability reduces to the fault-free outage
probability $F^0(\gamma_T)$. -/
@[simp]
theorem totalOutageProb_zero_prob (M' : ℕ) (outageGivenFailures : ℕ → ℝ) :
    totalOutageProb M' 0 outageGivenFailures = outageGivenFailures 0 := by
  unfold totalOutageProb; simp [elementFailurePMF_zero_prob]

/-- At $p = 1$ (all elements fail with certainty), the total outage probability reduces to the
all-failed outage probability $F^{M'}(\gamma_T)$. -/
@[simp]
theorem totalOutageProb_one_prob (M' : ℕ) (outageGivenFailures : ℕ → ℝ) :
    totalOutageProb M' 1 outageGivenFailures = outageGivenFailures M' := by
  unfold totalOutageProb
  have hcongr :
      ∀ q ∈ Finset.range (M' + 1),
        elementFailurePMF M' 1 q * outageGivenFailures q =
          if q = M' then outageGivenFailures M' else 0 := by
    intro q hq
    rw [Finset.mem_range, Nat.lt_add_one_iff] at hq
    rw [elementFailurePMF_one_prob hq]
    split_ifs with h
    · rw [h, one_mul]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self M'))]

/-- If every conditional outage probability $F^q(\gamma_T)$ lies in $[0, 1]$, then the total outage
probability `totalOutageProb M' p Fq` lies in $[0, 1]$ for all $p \in [0, 1]$. -/
theorem totalOutageProb_mem_Icc (M' : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {outageGivenFailures : ℕ → ℝ}
    (h0 : ∀ q ≤ M', 0 ≤ outageGivenFailures q)
    (h1 : ∀ q ≤ M', outageGivenFailures q ≤ 1) :
    0 ≤ totalOutageProb M' p outageGivenFailures ∧
      totalOutageProb M' p outageGivenFailures ≤ 1 := by
  unfold totalOutageProb
  constructor
  · refine Finset.sum_nonneg fun q hq ↦ ?_
    rw [Finset.mem_range, Nat.lt_add_one_iff] at hq
    exact mul_nonneg (elementFailurePMF_nonneg M' hp0 hp1 q) (h0 q hq)
  · calc
      ∑ q ∈ Finset.range (M' + 1), elementFailurePMF M' p q * outageGivenFailures q ≤
          ∑ q ∈ Finset.range (M' + 1), elementFailurePMF M' p q * 1 := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mem_range, Nat.lt_add_one_iff] at hq
        exact mul_le_mul_of_nonneg_left (h1 q hq) (elementFailurePMF_nonneg M' hp0 hp1 q)
      _ = 1 := by simp [sum_elementFailurePMF_eq_one]

/-- **Monotonicity of outage integral in SNR threshold $\gamma_T$ (`outage24.tex`, Section IV)**:
for any monotone CDF $F_X$ and nonnegative PDF $f_Y$, the outage probability integral
`outageIntegral F_X f_Y Υ γT` is monotone increasing in $\gamma_T$ when $\Upsilon > 0$. -/
theorem outageIntegral_mono_threshold {cdfUR pdfRB : ℝ → ℝ} (hcdf : Monotone cdfUR)
    (hpdf : ∀ y > 0, 0 ≤ pdfRB y) {Υ γT₁ γT₂ : ℝ} (hΥ : 0 < Υ) (hγ : γT₁ ≤ γT₂)
    (hint₁ : IntegrableOn (fun y ↦ cdfUR (γT₁ / (y * Υ)) * pdfRB y) (Ioi 0))
    (hint₂ : IntegrableOn (fun y ↦ cdfUR (γT₂ / (y * Υ)) * pdfRB y) (Ioi 0)) :
    outageIntegral cdfUR pdfRB Υ γT₁ ≤ outageIntegral cdfUR pdfRB Υ γT₂ := by
  unfold outageIntegral
  refine setIntegral_mono_on hint₁ hint₂ measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  refine mul_le_mul_of_nonneg_right (hcdf ?_) (hpdf y hy)
  exact div_le_div_of_nonneg_right hγ (mul_pos hy hΥ).le

/-- **Antitonicity of outage integral in effective path gain $\Upsilon_{U,k,j}$
(`outage24.tex`, Section V, lines 491–543)**:
for any monotone CDF $F_X$, nonnegative PDF $f_Y$, and threshold $\gamma_T \ge 0$, increasing the
effective path gain parameter from $\Upsilon_1 > 0$ to $\Upsilon_2 \ge \Upsilon_1$ (e.g. by
increasing transmit power $P$, removing obstacle attenuation $\nu$, decreasing link distance
$d_{UR_{k,j}}$, or increasing the number of active aligned RIS elements $M' - q$) decreases the
outage probability. -/
theorem outageIntegral_anti_upsilon {cdfUR pdfRB : ℝ → ℝ} (hcdf : Monotone cdfUR)
    (hpdf : ∀ y > 0, 0 ≤ pdfRB y) {Υ₁ Υ₂ γT : ℝ} (hΥ₁ : 0 < Υ₁) (hΥ : Υ₁ ≤ Υ₂) (hγT : 0 ≤ γT)
    (hint₁ : IntegrableOn (fun y ↦ cdfUR (γT / (y * Υ₁)) * pdfRB y) (Ioi 0))
    (hint₂ : IntegrableOn (fun y ↦ cdfUR (γT / (y * Υ₂)) * pdfRB y) (Ioi 0)) :
    outageIntegral cdfUR pdfRB Υ₂ γT ≤ outageIntegral cdfUR pdfRB Υ₁ γT := by
  unfold outageIntegral
  refine setIntegral_mono_on hint₂ hint₁ measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  refine mul_le_mul_of_nonneg_right (hcdf ?_) (hpdf y hy)
  exact div_le_div_of_nonneg_left hγT (mul_pos hy hΥ₁) (mul_le_mul_of_nonneg_left hΥ hy.le)

/-! ### Section V Numerical Evaluation Benchmark and Intended-Domain Non-Vacuity -/

/-- **Intended-domain non-vacuity on the Section V RIS wireless benchmark (`outage24.tex`,
Section V, line 489)**:
on the paper's benchmark configuration with $N = 4$ RISs, $J = 4$ partitions, $M' = 30$ elements
per block, transmit power $P = 1000$, noise power $N_0 = 10$, correlation coefficients
$\rho_1 = \rho_2 = 1/10$, distances $d_{UR} = d_{RB} = 4$ m, path-loss exponent $\delta = 2$,
obstacle factor $\nu = 1$, average link SNRs $\lambda_U = \lambda_B = 1/20$, and threshold
$\gamma_T = 3$, all hypotheses of Propositions 1 and 2 hold jointly and the effective path gain
parameter $\Upsilon_{U,k,j}$ is strictly positive. -/
theorem sectionFiveBenchmark_nonvacuous :
    let a : Fin 30 → Fin 30 → ℝ := fun _ _ ↦ 1
    let zeroPhase : Fin 30 → ℝ := fun _ ↦ 0
    let Υ := upsilonParam 1000 1 10 a 4 4 2 zeroPhase zeroPhase zeroPhase
    IsCorrelationMatrix a ∧
      0 < Υ ∧
      outageIntegral (displayedInstantCDF (4 * 4) (1 / 20) (1 / 10))
        (displayedInstantPDF (4 * 4) (1 / 20) (1 / 10)) Υ 3 =
        displayedOutageProb 4 4 (1 / 20) (1 / 20) (1 / 10) (1 / 10) Υ 3 ∧
      outageIntegral (repairedInstantCDF (4 * 4) (1 / 20) (1 / 10))
        (repairedInstantPDF (4 * 4) (1 / 20) (1 / 10)) Υ 3 =
        repairedOutageProb 4 4 (1 / 20) (1 / 20) (1 / 10) (1 / 10) Υ 3 := by
  intro a zeroPhase Υ
  have hcorr : IsCorrelationMatrix a := isCorrelationMatrix_const_one 30
  have hΥ_pos : 0 < Υ := by
    change 0 < upsilonParam 1000 1 10 a 4 4 2 zeroPhase zeroPhase zeroPhase
    rw [upsilonParam_eq_normSq 1000 1 10 hcorr.nonneg (by norm_num) (by norm_num) 2
      zeroPhase zeroPhase zeroPhase]
    have hzeta : ∀ l s m : Fin 30,
        zetaTerm a 4 4 2 zeroPhase zeroPhase zeroPhase l s m = ((1 / 16 : ℝ) : ℂ) := by
      intro l s m
      rw [zetaTerm_def]
      unfold a zeroPhase
      simp only [mul_one, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      congr 1
      rw [show (1 : ℝ) * (4 * 4) ^ (-2 : ℝ) = (1 / 16 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    simp only [snrScale_def, hzeta, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (30 : ℂ) * ((30 : ℂ) * ((30 : ℂ) * ((1 / 16 : ℝ) : ℂ))) =
        ((27000 / 16 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    positivity
  refine ⟨hcorr, hΥ_pos, ?_, ?_⟩
  · exact prop_two_displayed_outage_eq_integral 4 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hΥ_pos (by norm_num)
  · exact prop_two_repaired_outage_eq_integral 4 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hΥ_pos (by norm_num)

end Papers.arxiv_2404_15074
