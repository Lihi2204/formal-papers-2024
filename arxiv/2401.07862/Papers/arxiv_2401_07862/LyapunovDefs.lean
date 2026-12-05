module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.L2Bounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Closed-Loop Lyapunov Functional, Gain/Accuracy Thresholds, and Transport Characteristics

Formalizes the closed-loop parameter update rate `lyapunovTau`, Lyapunov functional
`lyapunovFunctional`, state-parameter norm `lyapunovStateNormSq`, explicit gain and accuracy
thresholds `lyapunovGamma0` and `lyapunovEps0` (with positivity, monotonicity in $B$, and
asymptotic decay as $c \to \infty$), and the unit-speed transport method-of-characteristics
formula `transport_characteristics_unit` from Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`).

## Main declarations

- `Papers.arxiv_2401_07862.lyapunovTau`,
  `Papers.arxiv_2401_07862.lyapunovFunctional`,
  `Papers.arxiv_2401_07862.lyapunovStateNormSq`
- `Papers.arxiv_2401_07862.kbar1`, `Papers.arxiv_2401_07862.lbar1`,
  `Papers.arxiv_2401_07862.kernelDerivFactor`, `Papers.arxiv_2401_07862.omegaBar`,
  `Papers.arxiv_2401_07862.deltaBar`, `Papers.arxiv_2401_07862.lyapunovGamma0`,
  `Papers.arxiv_2401_07862.lyapunovEps0`
- `Papers.arxiv_2401_07862.lyapunovGamma0_pos`,
  `Papers.arxiv_2401_07862.lyapunovEps0_pos`,
  `Papers.arxiv_2401_07862.antitoneOn_lyapunovGamma0_B`,
  `Papers.arxiv_2401_07862.antitoneOn_lyapunovEps0_B`,
  `Papers.arxiv_2401_07862.isBigO_lyapunovGamma0_atTop`,
  `Papers.arxiv_2401_07862.isBigO_lyapunovEps0_atTop`,
  `Papers.arxiv_2401_07862.eps_poly_lt_div_eight`
- `Papers.arxiv_2401_07862.transport_characteristics_unit`

## Source correspondence

- `\label{eq-tau-exact}` (line 221), `\label{eq-tau-approx}` (line 436): `lyapunovTau`.
- `\label{eq:gamma_def}` (lines 244, 471), `\label{eq:V_def}` (line 625):
  `lyapunovStateNormSq`, `lyapunovFunctional`.
- `\label{eq:gamma_0_def}`, `\label{eq:eps_0_def}` (lines 669–718): `lyapunovGamma0`,
  `lyapunovEps0`, and positivity/monotonicity/asymptotic decay lemmas.
- Section 5 (lines 742–758, 1040–1056): `transport_characteristics_unit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral Asymptotics

/-! ### 1. Lyapunov Update Law, Functional, and Explicit Gain/Accuracy Thresholds -/

section DefinitionsAndThresholds

/-- Unprojected parameter update rate $\tau(x, t)$. -/
noncomputable def lyapunovTau (γ c : ℝ) (khat w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (γ / (1 + weightedL2Sq01 c w)) *
    (Real.exp (c * x) * w x - adjConv01 khat (fun y ↦ Real.exp (c * y) * w y) x) * w 0

/-- Function-level definitional equation for `lyapunovTau`. -/
theorem lyapunovTau_def (γ c : ℝ) (khat w : ℝ → ℝ) : lyapunovTau γ c khat w = fun x ↦
    (γ / (1 + weightedL2Sq01 c w)) *
      (Real.exp (c * x) * w x - adjConv01 khat (fun y ↦ Real.exp (c * y) * w y) x) * w 0 := by
  rfl

/-- Pointwise evaluation equation for `lyapunovTau`. -/
@[simp] theorem lyapunovTau_apply (γ c : ℝ) (khat w : ℝ → ℝ) (x : ℝ) :
    lyapunovTau γ c khat w x = (γ / (1 + weightedL2Sq01 c w)) *
      (Real.exp (c * x) * w x - adjConv01 khat (fun y ↦ Real.exp (c * y) * w y) x) * w 0 := by
  rfl

/-- Closed-loop logarithmic-quadratic Lyapunov functional $V(t)$ (`\label{eq:V_def}`, line 625). -/
noncomputable def lyapunovFunctional (γ c : ℝ) (w β βhat : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + weightedL2Sq01 c w) + (1 / (2 * γ)) * l2Sq01 (fun x ↦ β x - βhat x)

/-- Definitional equation for `lyapunovFunctional`. -/
theorem lyapunovFunctional_def (γ c : ℝ) (w β βhat : ℝ → ℝ) : lyapunovFunctional γ c w β βhat =
    (1 / 2 : ℝ) * Real.log (1 + weightedL2Sq01 c w) +
      (1 / (2 * γ)) * l2Sq01 (fun x ↦ β x - βhat x) := by rfl

/-- Pointwise evaluation equation for `lyapunovFunctional`. -/
@[simp] theorem lyapunovFunctional_apply (γ c : ℝ) (w β βhat : ℝ → ℝ) :
    lyapunovFunctional γ c w β βhat = (1 / 2 : ℝ) * Real.log (1 + weightedL2Sq01 c w) +
      (1 / (2 * γ)) * l2Sq01 (fun x ↦ β x - βhat x) := by rfl

/-- Squared closed-loop state-parameter norm $\Gamma(t) = \|u(t)\|^2 + \|\beta - \hat\beta(t)\|^2$
(`\label{eq:gamma_def}`, lines 244 and 471). -/
noncomputable def lyapunovStateNormSq (u β βhat : ℝ → ℝ) : ℝ :=
  l2Sq01 u + l2Sq01 (fun x ↦ β x - βhat x)

/-- Definitional equation for `lyapunovStateNormSq`. -/
theorem lyapunovStateNormSq_def (u β βhat : ℝ → ℝ) :
    lyapunovStateNormSq u β βhat = l2Sq01 u + l2Sq01 (fun x ↦ β x - βhat x) := by rfl

/-- Pointwise evaluation equation for `lyapunovStateNormSq`. -/
@[simp] theorem lyapunovStateNormSq_apply (u β βhat : ℝ → ℝ) :
    lyapunovStateNormSq u β βhat = l2Sq01 u + l2Sq01 (fun x ↦ β x - βhat x) := by rfl

/-- Uniform upper bound $\bar{k}(\varepsilon = 1) = B e^B + 1$ on $\hat{k}$ (lines 662, 707). -/
noncomputable def kbar1 (B : ℝ) : ℝ := B * Real.exp B + 1

/-- Definitional equation for `kbar1`. -/
theorem kbar1_def (B : ℝ) : kbar1 B = B * Real.exp B + 1 := by rfl

/-- Evaluation equation for `kbar1`. -/
@[simp] theorem kbar1_apply (B : ℝ) : kbar1 B = B * Real.exp B + 1 := by rfl

/-- Uniform upper bound $\bar{l}(\varepsilon = 1) = \bar{k}_1 e^{\bar{k}_1}$ on $\hat{l}$
(lines 663, 707). -/
noncomputable def lbar1 (B : ℝ) : ℝ := kbar1 B * Real.exp (kbar1 B)

/-- Definitional equation for `lbar1`. -/
theorem lbar1_def (B : ℝ) : lbar1 B = kbar1 B * Real.exp (kbar1 B) := by rfl

/-- Evaluation equation for `lbar1`. -/
@[simp] theorem lbar1_apply (B : ℝ) :
    lbar1 B = (B * Real.exp B + 1) * Real.exp (B * Real.exp B + 1) := by rw [lbar1_def, kbar1_def]

/-- Kernel time-derivative $L^2$ amplification factor $M = 1 + B e^B (2 + B e^B)$ (line 670). -/
noncomputable def kernelDerivFactor (B : ℝ) : ℝ := 1 + B * Real.exp B * (2 + B * Real.exp B)

/-- Definitional equation for `kernelDerivFactor`. -/
theorem kernelDerivFactor_def (B : ℝ) :
    kernelDerivFactor B = 1 + B * Real.exp B * (2 + B * Real.exp B) := by rfl

/-- Evaluation equation for `kernelDerivFactor`. -/
@[simp] theorem kernelDerivFactor_apply (B : ℝ) :
    kernelDerivFactor B = 1 + B * Real.exp B * (2 + B * Real.exp B) := by rfl

/-- Perturbation factor $\bar{\Omega}(\varepsilon = 1) = M (1 + \bar{k}_1)(1 + \bar{l}_1)$
(lines 687, 694, 707). -/
noncomputable def omegaBar (B : ℝ) : ℝ := kernelDerivFactor B * (1 + kbar1 B) * (1 + lbar1 B)

/-- Definitional equation for `omegaBar`. -/
theorem omegaBar_def (B : ℝ) :
    omegaBar B = kernelDerivFactor B * (1 + kbar1 B) * (1 + lbar1 B) := by rfl

/-- Evaluation equation for `omegaBar`. -/
@[simp] theorem omegaBar_apply (B : ℝ) : omegaBar B =
    (1 + B * Real.exp B * (2 + B * Real.exp B)) * (1 + (B * Real.exp B + 1)) *
      (1 + (B * Real.exp B + 1) * Real.exp (B * Real.exp B + 1)) := by
  rw [omegaBar_def, kernelDerivFactor_def, lbar1_apply, kbar1_def]

/-- Kernel-mismatch factor $\bar{\delta} = 1 + B$ (line 669). -/
def deltaBar (B : ℝ) : ℝ := 1 + B

/-- Definitional equation for `deltaBar`. -/
theorem deltaBar_def (B : ℝ) : deltaBar B = 1 + B := by rfl

/-- Evaluation equation for `deltaBar`. -/
@[simp] theorem deltaBar_apply (B : ℝ) : deltaBar B = 1 + B := by rfl

/-- Explicit adaptation-gain threshold $\gamma_0(B, c) = \frac{\min(c, 1) e^{-c}}{4 \bar{\Omega}}$
(`\label{eq:gamma_0_def}`, line 717). -/
noncomputable def lyapunovGamma0 (B c : ℝ) : ℝ := min c 1 * Real.exp (-c) / (4 * omegaBar B)

/-- Definitional equation for `lyapunovGamma0`. -/
theorem lyapunovGamma0_def (B c : ℝ) :
    lyapunovGamma0 B c = min c 1 * Real.exp (-c) / (4 * omegaBar B) := by rfl

/-- Evaluation equation for `lyapunovGamma0`. -/
@[simp] theorem lyapunovGamma0_apply (B c : ℝ) :
    lyapunovGamma0 B c = min c 1 * Real.exp (-c) / (4 * omegaBar B) := by rfl

/-- Explicit kernel-accuracy threshold $\varepsilon_0(B, c) = \min(1, \alpha^{-1}(c / 8))$
(`\label{eq:eps_0_def}`, line 711). -/
noncomputable def lyapunovEps0 (B c : ℝ) : ℝ := min 1 ((c * Real.exp (-c / 2)) /
  (4 * ((1 + lbar1 B) + Real.sqrt ((1 + lbar1 B) ^ 2 + (1 / 2 : ℝ) * c * (deltaBar B) ^ 2))))

/-- Definitional equation for `lyapunovEps0`. -/
theorem lyapunovEps0_def (B c : ℝ) : lyapunovEps0 B c = min 1 ((c * Real.exp (-c / 2)) /
    (4 * ((1 + lbar1 B) + Real.sqrt ((1 + lbar1 B) ^ 2 + (1 / 2 : ℝ) * c * (deltaBar B) ^ 2)))) :=
  by rfl

/-- Evaluation equation for `lyapunovEps0`. -/
@[simp] theorem lyapunovEps0_apply (B c : ℝ) : lyapunovEps0 B c = min 1 ((c * Real.exp (-c / 2)) /
    (4 * ((1 + lbar1 B) + Real.sqrt ((1 + lbar1 B) ^ 2 + (1 / 2 : ℝ) * c * (deltaBar B) ^ 2)))) :=
  by rfl

/-- Strict positivity of `kbar1 B` for `0 ≤ B`. -/
theorem kbar1_pos {B : ℝ} (hB : 0 ≤ B) : 0 < kbar1 B := by rw [kbar1_def]; positivity

/-- Strict positivity of `lbar1 B` for `0 ≤ B`. -/
theorem lbar1_pos {B : ℝ} (hB : 0 ≤ B) : 0 < lbar1 B := by
  rw [lbar1_def]; exact mul_pos (kbar1_pos hB) (Real.exp_pos _)

/-- Strict positivity of `kernelDerivFactor B` for `0 ≤ B`. -/
theorem kernelDerivFactor_pos {B : ℝ} (hB : 0 ≤ B) : 0 < kernelDerivFactor B := by
  rw [kernelDerivFactor_def]; positivity

/-- Strict positivity of `omegaBar B` for `0 ≤ B`. -/
theorem omegaBar_pos {B : ℝ} (hB : 0 ≤ B) : 0 < omegaBar B := by
  rw [omegaBar_def]
  have := kbar1_pos hB; have := lbar1_pos hB; have := kernelDerivFactor_pos hB; positivity

private lemma kbar1_mono {B₁ B₂ : ℝ} (h0 : 0 ≤ B₁) (h12 : B₁ ≤ B₂) : kbar1 B₁ ≤ kbar1 B₂ := by
  rw [kbar1_def, kbar1_def]; have := h0.trans h12; gcongr

private lemma lbar1_mono {B₁ B₂ : ℝ} (h0 : 0 ≤ B₁) (h12 : B₁ ≤ B₂) : lbar1 B₁ ≤ lbar1 B₂ := by
  rw [lbar1_def, lbar1_def]
  have := (kbar1_pos (h0.trans h12)).le; have := kbar1_mono h0 h12; gcongr

private lemma omegaBar_mono {B₁ B₂ : ℝ} (h0 : 0 ≤ B₁) (h12 : B₁ ≤ B₂) :
    omegaBar B₁ ≤ omegaBar B₂ := by
  rw [omegaBar_def, omegaBar_def]; have h02 := h0.trans h12
  have hkdf : kernelDerivFactor B₁ ≤ kernelDerivFactor B₂ := by
    rw [kernelDerivFactor_def, kernelDerivFactor_def]
    have : 0 ≤ B₂ * Real.exp B₂ := by positivity
    gcongr
  have := (kbar1_pos h0).le; have := (kbar1_pos h02).le; have := (lbar1_pos h0).le
  have := (kernelDerivFactor_pos h02).le
  have : 0 ≤ kernelDerivFactor B₂ * (1 + kbar1 B₂) := by positivity
  have := kbar1_mono h0 h12; have := lbar1_mono h0 h12; gcongr

/-- Strict positivity of `lyapunovGamma0 B c` for `B > 0` and `c > 0` (line 717). -/
theorem lyapunovGamma0_pos {B c : ℝ} (hB : 0 < B) (hc : 0 < c) : 0 < lyapunovGamma0 B c := by
  rw [lyapunovGamma0_def]; have := lt_min hc one_pos; have := omegaBar_pos hB.le; positivity

/-- Strict positivity of `lyapunovEps0 B c` for `B > 0` and `c > 0` (line 711). -/
theorem lyapunovEps0_pos {B c : ℝ} (hB : 0 < B) (hc : 0 < c) : 0 < lyapunovEps0 B c := by
  rw [lyapunovEps0_def]; have := lbar1_pos hB.le; exact lt_min one_pos (by positivity)

/-- Decreasing dependence of `lyapunovGamma0 B c` on `B ≥ 0` for `c > 0` (lines 417, 611). -/
theorem antitoneOn_lyapunovGamma0_B {B₁ B₂ c : ℝ} (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) (hc : 0 < c) :
    lyapunovGamma0 B₂ c ≤ lyapunovGamma0 B₁ c := by
  rw [lyapunovGamma0_def, lyapunovGamma0_def]
  exact div_le_div_of_nonneg_left (mul_nonneg (le_min hc.le zero_le_one) (Real.exp_pos _).le)
    (mul_pos (by norm_num) (omegaBar_pos hB₁))
    (mul_le_mul_of_nonneg_left (omegaBar_mono hB₁ hB) (by norm_num))

/-- Decreasing dependence of `lyapunovEps0 B c` on `B ≥ 0` for `c > 0` (lines 417, 611). -/
theorem antitoneOn_lyapunovEps0_B {B₁ B₂ c : ℝ} (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) (hc : 0 < c) :
    lyapunovEps0 B₂ c ≤ lyapunovEps0 B₁ c := by
  rw [lyapunovEps0_def, lyapunovEps0_def]; refine min_le_min_left 1 ?_
  have hl₁ := lbar1_pos hB₁; have hl := lbar1_mono hB₁ hB
  have hd₁ : 0 ≤ deltaBar B₁ := by rw [deltaBar_def]; linarith
  have hd : deltaBar B₁ ≤ deltaBar B₂ := by rw [deltaBar_def, deltaBar_def]; linarith
  have hc0 := hc.le
  have hsq : (1 + lbar1 B₁) ^ 2 + (1 / 2 : ℝ) * c * (deltaBar B₁) ^ 2 ≤
      (1 + lbar1 B₂) ^ 2 + (1 / 2 : ℝ) * c * (deltaBar B₂) ^ 2 := by gcongr
  exact div_le_div_of_nonneg_left (mul_nonneg hc.le (Real.exp_pos _).le) (by positivity)
    (by linarith [Real.sqrt_le_sqrt hsq])

/-- Asymptotic decay `lyapunovGamma0 B c = O_{c → ∞}(e^{-c})` (lines 213, 417, 611). -/
theorem isBigO_lyapunovGamma0_atTop {B : ℝ} (hB : 0 ≤ B) :
    (fun c ↦ lyapunovGamma0 B c) =O[atTop] (fun c ↦ Real.exp (-c)) := by
  refine Asymptotics.IsBigO.of_bound (1 / (4 * omegaBar B)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with c hc
  have hom : 0 < 4 * omegaBar B := mul_pos (by norm_num) (omegaBar_pos hB)
  rw [lyapunovGamma0_def, min_eq_right hc, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.exp_pos (-c)) hom), abs_of_pos (Real.exp_pos (-c))]
  linarith [show Real.exp (-c) / (4 * omegaBar B) = (1 / (4 * omegaBar B)) * Real.exp (-c) by ring]

/-- Asymptotic decay `lyapunovEps0 B c = O_{c → ∞}(c e^{-c / 2})` (lines 417, 611). -/
theorem isBigO_lyapunovEps0_atTop {B : ℝ} (hB : 0 ≤ B) :
    (fun c ↦ lyapunovEps0 B c) =O[atTop] (fun c ↦ c * Real.exp (-c / 2)) := by
  refine Asymptotics.IsBigO.of_bound (1 / (4 * (1 + lbar1 B))) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
  have hl := lbar1_pos hB; have hnum_pos : 0 < c * Real.exp (-c / 2) := mul_pos hc (Real.exp_pos _)
  set den : ℝ :=
    4 * ((1 + lbar1 B) + Real.sqrt ((1 + lbar1 B) ^ 2 + (1 / 2 : ℝ) * c * (deltaBar B) ^ 2))
  have hden_ge : 4 * (1 + lbar1 B) ≤ den := by
    dsimp [den]; linarith [Real.sqrt_nonneg ((1 + lbar1 B) ^ 2 + (1 / 2 : ℝ) * c * deltaBar B ^ 2)]
  have hpos : 0 < lyapunovEps0 B c := by
    rw [lyapunovEps0_def]
    exact lt_min one_pos (div_pos hnum_pos (lt_of_lt_of_le (by positivity) hden_ge))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos hnum_pos]
  exact ((min_le_right 1 _).trans
    (div_le_div_of_nonneg_left hnum_pos.le (by positivity) hden_ge)).trans_eq (by ring)

/-- Quadratic kernel-accuracy bound implied by `0 ≤ ε < lyapunovEps0 B c` (`\label{eq:eps_0_def}`,
line 711). -/
theorem eps_poly_lt_div_eight {B c ε : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hε0 : 0 ≤ ε) (hε : ε < lyapunovEps0 B c) :
    ε ^ 2 * (deltaBar B) ^ 2 * Real.exp c + ε * Real.exp (c / 2) * (1 + lbar1 B) < c / 8 := by
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · simp [hc]
  · set L : ℝ := 1 + lbar1 B; set D : ℝ := deltaBar B
    have hL : 0 < L := by dsimp [L]; linarith [lbar1_pos hB.le]
    have hD : 0 < D := by dsimp [D]; rw [deltaBar_def]; linarith
    set R : ℝ := Real.sqrt (L ^ 2 + (1 / 2 : ℝ) * c * D ^ 2)
    have hR_sq : R ^ 2 = L ^ 2 + (1 / 2 : ℝ) * c * D ^ 2 := Real.sq_sqrt (by positivity)
    set epsStar : ℝ := (c * Real.exp (-c / 2)) / (4 * (L + R))
    have hε_lt : ε < epsStar := hε.trans_le (min_le_right 1 epsStar)
    have hexp_half : Real.exp (-c / 2) * Real.exp (c / 2) = 1 := by
      rw [← Real.exp_add, show -c / 2 + c / 2 = 0 by ring, Real.exp_zero]
    have hexp_sq : (Real.exp (c / 2)) ^ 2 = Real.exp c := by rw [← Real.exp_nat_mul]; ring_nf
    have hroot : epsStar ^ 2 * D ^ 2 * Real.exp c + epsStar * Real.exp (c / 2) * L = c / 8 := by
      have h4LR : 4 * (L + R) ≠ 0 := by positivity
      have h1 : epsStar * Real.exp (c / 2) * (4 * (L + R)) = c := by
        dsimp [epsStar]
        calc c * Real.exp (-c / 2) / (4 * (L + R)) * Real.exp (c / 2) * (4 * (L + R))
            = c * (Real.exp (-c / 2) * Real.exp (c / 2)) * ((4 * (L + R)) / (4 * (L + R))) := by
              ring
          _ = c := by rw [hexp_half, div_self h4LR]; ring
      have hdiff : (R - L) * (R + L) = (1 / 2 : ℝ) * c * D ^ 2 := by linarith [hR_sq]
      have h3 : 2 * D ^ 2 * (epsStar * Real.exp (c / 2)) = R - L :=
        mul_right_cancel₀ h4LR (by linear_combination 2 * D ^ 2 * h1 - 4 * hdiff)
      have h5 : 4 * D ^ 2 * (epsStar ^ 2 * D ^ 2 * Real.exp c + epsStar * Real.exp (c / 2) * L) =
          (1 / 2 : ℝ) * c * D ^ 2 := by
        rw [← hexp_sq]; nlinarith [congrArg (· ^ 2) h3, hdiff]
      exact mul_left_cancel₀ (sq_pos_of_pos hD).ne' (by linarith [h5])
    have hsq_lt : ε ^ 2 < epsStar ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hε_pos, abs_of_pos (hε_pos.trans hε_lt)]; exact hε_lt)
    linarith [mul_lt_mul_of_pos_right hsq_lt (by positivity : 0 < D ^ 2 * Real.exp c),
      mul_lt_mul_of_pos_right hε_lt (by positivity : 0 < Real.exp (c / 2) * L)]

end DefinitionsAndThresholds

/-! ### 2. Unit-Speed Transport PDE Method of Characteristics -/

section TransportCharacteristics

private lemma exists_uIcc_deriv_eq_slope {f f' : ℝ → ℝ} {a b : ℝ} (hne : a ≠ b)
    (hf : ContinuousOn f (uIcc a b)) (hdf : ∀ z ∈ Ioo (min a b) (max a b), HasDerivAt f (f' z) z) :
    ∃ ξ ∈ uIcc a b, (f b - f a) / (b - a) = f' ξ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [uIcc_of_le hlt.le] at hf ⊢
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f' hlt hf fun z hz ↦
      hdf z ⟨(min_eq_left hlt.le).symm ▸ hz.1, (max_eq_right hlt.le).symm ▸ hz.2⟩
    exact ⟨ξ, Ioo_subset_Icc_self hξ, heq.symm⟩
  · rw [uIcc_of_ge hgt.le] at hf ⊢
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f' hgt hf fun z hz ↦
      hdf z ⟨(min_eq_right hgt.le).symm ▸ hz.1, (max_eq_left hgt.le).symm ▸ hz.2⟩
    refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
    rw [← neg_sub a b, ← neg_sub (f a) (f b), neg_div_neg_eq, heq]

/-- **Method of characteristics for $\alpha_t = \alpha_x$ on $[0, 1] \times [0, \infty)$**
(lines 742–758 and 1040–1056): if $\alpha, \alpha_x, \alpha_t$ are jointly continuous on
$[0, 1] \times [0, \infty)$ and satisfy $\alpha_t = \alpha_x$ on $[0, 1) \times [0, \infty)$, then
$\alpha(x, t) = \alpha(1, t + x - 1)$ when $1 \le x + t$ and $\alpha(x, t) = \alpha(x + t, 0)$
when $x + t \le 1$. -/
theorem transport_characteristics_unit {α αx αt : ℝ → ℝ → ℝ}
    (hα : ContinuousOn (Function.uncurry α) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hαx : ContinuousOn (Function.uncurry αx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hαt : ContinuousOn (Function.uncurry αt) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)))
    (hdx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ α y t) (αx x t) (Icc (0 : ℝ) 1) x)
    (hdt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ α x s) (αt x t) (Ici (0 : ℝ)) t)
    (hpde : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, αt x t = αx x t) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, 1 ≤ x + t → α x t = α 1 (t + x - 1)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, x + t ≤ 1 → α x t = α (x + t) 0) := by
  have hpde_all : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, αt x t = αx x t := fun x hx t ht ↦ by
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · exact hpde x ⟨hx.1, hlt⟩ t ht
    · exact EqOn.of_subset_closure (fun y hy ↦ hpde y hy t ht)
        (intervalIntegral.continuousOn_slice_left hαt ht)
        (intervalIntegral.continuousOn_slice_left hαx ht)
        Ico_subset_Icc_self (by rw [closure_Ico zero_ne_one]) ⟨zero_le_one, le_rfl⟩
  have hconst : ∀ s ≥ (0 : ℝ), ∀ r₁ ∈ Icc (0 : ℝ) (min 1 s), ∀ r₂ ∈ Icc (0 : ℝ) (min 1 s),
      α r₁ (s - r₁) = α r₂ (s - r₂) := by
    intro s hs r₁ hr₁ r₂ hr₂; let b : ℝ := min 1 s; let g : ℝ → ℝ := fun r ↦ α r (s - r)
    have hmem : ∀ r ∈ Icc (0 : ℝ) b, r ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ s - r := fun r hr ↦
      ⟨⟨hr.1, hr.2.trans (min_le_left 1 s)⟩, sub_nonneg.mpr (hr.2.trans (min_le_right 1 s))⟩
    have hg_c : ContinuousOn g (Icc (0 : ℝ) b) :=
      hα.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id)) hmem
    have hg_d : ∀ r ∈ Ioo (0 : ℝ) b, HasDerivAt g 0 r := fun r hr ↦ by
      have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left 1 s)⟩
      have hsr : 0 < s - r := sub_pos.mpr (lt_of_lt_of_le hr.2 (min_le_right 1 s))
      rw [hasDerivAt_iff_tendsto_slope]
      have hlim : Tendsto (fun y ↦ slope g r y) (𝓝[Ioo (0 : ℝ) b \ {r}] r)
          (𝓝 (αx r (s - r) - αt r (s - r))) := by
        rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp
          (hαx (r, s - r) ⟨Ioo_subset_Icc_self hr01, hsr.le⟩) (ε / 2) (half_pos hε)
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp
          (hαt (r, s - r) ⟨Ioo_subset_Icc_self hr01, hsr.le⟩) (ε / 2) (half_pos hε)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyd ↦ ?_⟩
        have hy_m := hmem y (Ioo_subset_Icc_self hy.1)
        have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1.1, lt_of_lt_of_le hy.1.2 (min_le_left 1 s)⟩
        have hsy : 0 < s - y := sub_pos.mpr (lt_of_lt_of_le hy.1.2 (min_le_right 1 s))
        have hyr : y ≠ r := by simpa [mem_compl_iff, mem_singleton_iff] using hy.2
        obtain ⟨ξ, hξ_m, hξ_eq⟩ := exists_uIcc_deriv_eq_slope hyr.symm
          ((intervalIntegral.continuousOn_slice_left hα hy_m.2).mono
            (uIcc_subset_Icc (Ioo_subset_Icc_self hr01) hy_m.1)) fun z hz ↦
          (hdx z (Ioo_subset_Icc_self ⟨(lt_min hr01.1 hy01.1).trans hz.1,
            hz.2.trans (max_lt hr01.2 hy01.2)⟩) (s - y) hy_m.2).hasDerivAt
            (Icc_mem_nhds ((lt_min hr01.1 hy01.1).trans hz.1) (hz.2.trans (max_lt hr01.2 hy01.2)))
        obtain ⟨τ, hτ_m, hτ_eq⟩ := exists_uIcc_deriv_eq_slope (fun h ↦ hyr (by linarith))
          ((hα.comp (continuousOn_const.prodMk continuousOn_id)
            fun τ hτ ↦ ⟨Ioo_subset_Icc_self hr01, hτ⟩).mono
            ((uIcc_subset_Icc (mem_Icc.mpr ⟨hsr.le, le_max_left _ _⟩)
              (mem_Icc.mpr ⟨hsy.le, le_max_right _ _⟩)).trans Icc_subset_Ici_self))
          fun z hz ↦ (hdt r (Ioo_subset_Icc_self hr01) z
            ((lt_min hsr hsy).trans hz.1).le).hasDerivAt
            (Ici_mem_nhds ((lt_min hsr hsy).trans hz.1))
        dsimp only [Function.comp_def, id, Function.uncurry] at hτ_eq
        have hsl : slope g r y = αx ξ (s - y) - αt r τ := by
          simp only [slope, vsub_eq_sub, smul_eq_mul, g, inv_mul_eq_div]
          have hne : y - r ≠ 0 := sub_ne_zero.mpr hyr
          rw [show (α y (s - y) - α r (s - r)) / (y - r) = (α y (s - y) - α r (s - y)) / (y - r) -
            (α r (s - y) - α r (s - r)) / ((s - y) - (s - r)) by
              rw [show (s - y) - (s - r) = -(y - r) by ring]; field_simp [hne]; ring,
            hξ_eq, hτ_eq]
        have hd_yr : |y - r| < min δ₁ δ₂ := by rwa [Real.dist_eq] at hyd
        have hsub : |s - y - (s - r)| = |y - r| := by
          rw [show s - y - (s - r) = -(y - r) by ring, abs_neg]
        have hd_ξ : dist (ξ, s - y) (r, s - r) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, hsub]
          exact ⟨(abs_sub_left_of_mem_uIcc hξ_m).trans_lt (hd_yr.trans_le (min_le_left _ _)),
            hd_yr.trans_le (min_le_left _ _)⟩
        have hd_τ : dist (r, τ) (r, s - r) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact (abs_sub_left_of_mem_uIcc hτ_m).trans_lt (hsub ▸ hd_yr.trans_le (min_le_right _ _))
        have h1 := @hb₁ (ξ, s - y)
          ⟨uIcc_subset_Icc (Ioo_subset_Icc_self hr01) hy_m.1 hξ_m, mem_Ici.mpr hy_m.2⟩ hd_ξ
        have h2 := @hb₂ (r, τ)
          ⟨Ioo_subset_Icc_self hr01, mem_Ici.mpr ((le_min hsr.le hy_m.2).trans hτ_m.1)⟩ hd_τ
        dsimp only [Function.uncurry] at h1 h2; rw [Real.dist_eq] at h1 h2 ⊢
        rw [hsl, show (αx ξ (s - y) - αt r τ) - (αx r (s - r) - αt r (s - r)) =
          (αx ξ (s - y) - αx r (s - r)) - (αt r τ - αt r (s - r)) by ring]
        exact (abs_sub _ _).trans_lt (by linarith)
      rw [hpde_all r (Ioo_subset_Icc_self hr01) (s - r) hsr.le, sub_self] at hlim
      have hnh : 𝓝[{r}ᶜ] r = 𝓝[Ioo (0 : ℝ) b \ {r}] r :=
        nhdsWithin_eq_nhdsWithin' (Ioo_mem_nhds hr.1 hr.2) (by
          ext z; simp only [mem_inter_iff, Set.mem_sdiff, mem_compl_iff, mem_singleton_iff]
          tauto)
      rwa [hnh]
    by_cases hne : r₁ = r₂
    · rw [hne]
    · obtain ⟨_, _, hslope⟩ := exists_uIcc_deriv_eq_slope hne (hg_c.mono (uIcc_subset_Icc hr₁ hr₂))
        fun z hz ↦ hg_d z
        ⟨lt_of_le_of_lt (le_min hr₁.1 hr₂.1) hz.1, lt_of_lt_of_le hz.2 (max_le hr₁.2 hr₂.2)⟩
      linarith [(div_eq_zero_iff.mp hslope).resolve_right (sub_ne_zero.mpr (Ne.symm hne))]
  refine ⟨fun x hx t ht h1 ↦ ?_, fun x hx t ht h1 ↦ ?_⟩
  · simpa [show x + t - x = t by ring, show x + t - 1 = t + x - 1 by ring] using
      hconst (x + t) (add_nonneg hx.1 ht) x ⟨hx.1, (min_eq_left h1).symm ▸ hx.2⟩ 1
        ⟨zero_le_one, (min_eq_left h1).symm ▸ le_rfl⟩
  · simpa [show x + t - x = t by ring, sub_self] using
      hconst (x + t) (add_nonneg hx.1 ht) x ⟨hx.1, (min_eq_right h1).symm ▸ by linarith⟩
        (x + t) ⟨add_nonneg hx.1 ht, (min_eq_right h1).symm ▸ le_rfl⟩

end TransportCharacteristics

end Papers.arxiv_2401_07862
