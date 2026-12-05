module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Ilyoskhuja Sulaymonov,
   "Determining the order of time and spatial fractional derivatives", arXiv:2404.10403v1,
   https://arxiv.org/abs/2404.10403v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10403.Defs
public import Papers.arxiv_2404_10403.ForwardProblem
public import Papers.arxiv_2404_10403.MittagLefflerMonotonicity
public import Papers.arxiv_2404_10403.InverseProblemRho
public import Papers.arxiv_2404_10403.Errata
import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Parameter Inverse Problem for Time and Spatial Fractional Orders

Section 5 (second part) of Ravshan Ashurov and Ilyoskhuja Sulaymonov,
*Determining the order of time and spatial fractional derivatives* (`arXiv:2404.10403v1`):
Jacobian determinant decomposition (Eq. (5.2)), strict sign bounds for $\lambda_1 > 1$ and
$0 < \lambda_1 < 1$ (Eqs. (5.3)–(5.4)), and necessary and sufficient conditions
for unique simultaneous recovery of $(\rho, \sigma) \in [\rho_0, \rho_1] \times (0, \infty)$
from $|\langle v_1, u(t_0)\rangle| = d_0$ and $|\langle v_1, u(t_1)\rangle| = d_1$
(Theorem 2.7, `main.tex:293-298`, `535-721`).

## Main declarations

- `Papers.arxiv_2404_10403.inverseJacobianDet_eq_decomposition`: exact expansion of the
  $2 \times 2$ Jacobian determinant $\mathbb{D}(\rho, \sigma)$ (Eq. (5.2), `main.tex:591-598`).
- `Papers.arxiv_2404_10403.inverseJacobianDet_pos_of_gt_one`,
  `Papers.arxiv_2404_10403.inverseJacobianDet_neg_of_lt_one`: strict positivity of
  $\mathbb{D}(\rho, \sigma)$ for $\lambda_1 > 1$ (Eq. (5.3)) and strict negativity for
  $0 < \lambda_1 < 1$ (Eq. (5.4)) when $t_0 \ge c_0 t_1$.

## Source correspondence

- Eq. (5.2) (`main.tex:551-598`): `inverseJacobianDet_eq_decomposition`.
- Eqs. (5.3)–(5.4) (`main.tex:602-715`):
  `inverseJacobianDet_pos_of_gt_one`, `inverseJacobianDet_neg_of_lt_one`.
-/

public section

open scoped InnerProductSpace Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2404_10403

section JacobianDecomposition

/-- Exact $\sigma$-derivative of the principal asymptotic term
$p(\rho, \sigma, t) = (\Gamma(1 - \rho) \lambda^\sigma t^\rho)^{-1}$ (`main.tex:568`). -/
lemma hasDerivAt_sigma_mlPrincipalPart {lam t ρ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hρ1 : ρ < 1) (σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ mlPrincipalPart lam s t ρ)
      (-Real.log lam / (Real.Gamma (1 - ρ) * lam ^ σ * t ^ ρ)) σ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hΓ_ne : Real.Gamma (1 - ρ) ≠ 0 := (Real.Gamma_pos_of_pos h1ρ).ne'
  have hlams_ne : lam ^ σ ≠ 0 := (Real.rpow_pos_of_pos hlam σ).ne'
  have htr_ne : t ^ ρ ≠ 0 := (Real.rpow_pos_of_pos ht ρ).ne'
  have hlams : HasDerivAt (fun s : ℝ ↦ lam ^ s) (lam ^ σ * Real.log lam) σ := by
    simpa [id_eq, mul_one, mul_comm] using (hasDerivAt_id σ).const_rpow hlam
  have hden_ne : Real.Gamma (1 - ρ) * lam ^ σ * t ^ ρ ≠ 0 := by positivity
  refine (((hlams.const_mul (Real.Gamma (1 - ρ))).mul_const (t ^ ρ)).inv hden_ne
    |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [mlPrincipalPart_def, one_div]; rfl
  · field_simp [hΓ_ne, hlams_ne, htr_ne]

/-- Exact $\rho$-derivative of $E_\rho(-\lambda^\sigma t^\rho)$ (`main.tex:564`). -/
lemma hasDerivAt_mittagLefflerOne_rho {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (fun r : ℝ ↦ Real.mittagLefflerOne r (-lam ^ σ * t ^ r))
      (-((Real.log t - Real.digamma (1 - ρ)) / (Real.Gamma (1 - ρ) * lam ^ σ * t ^ ρ)) +
        (deriv (mlRemainderPart lam σ t) ρ).re) ρ := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have h1ρ : 0 < 1 - ρ := by linarith
  have hnonpole : ∀ m : ℕ, 1 - ρ ≠ -(m : ℝ) := fun m _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hp := hasDerivAt_mlPrincipalPart (σ := σ) hlam ht_pos hρ1
  have hq : HasDerivAt (fun r : ℝ ↦ (mlRemainderPart lam σ t r).re)
      (deriv (mlRemainderPart lam σ t) ρ).re ρ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ρ
      (differentiableAt_mlRemainderPart (σ := σ) hlam ht hρ0 hρ1).hasDerivAt
  have hev : (fun r : ℝ ↦ Real.mittagLefflerOne r (-lam ^ σ * t ^ r)) =ᶠ[𝓝 ρ]
      (fun r : ℝ ↦ mlPrincipalPart lam σ t r + (mlRemainderPart lam σ t r).re) := by
    filter_upwards [Ioo_mem_nhds hρ0 hρ1] with r hr
    exact (mittagLefflerOne_neg_eq_principal_add_remainder hlam ht_pos hr.1 hr.2).1
  refine ((hp.add hq).congr_of_eventuallyEq hev).congr_deriv ?_
  have hΓ_rec : Real.Gamma (2 - ρ) = (1 - ρ) * Real.Gamma (1 - ρ) := by
    rw [show (2 - ρ : ℝ) = (1 - ρ) + 1 by ring, Real.Gamma_add_one h1ρ.ne']
  have hψ_rec : Real.digamma (2 - ρ) = Real.digamma (1 - ρ) + 1 / (1 - ρ) := by
    rw [show (2 - ρ : ℝ) = (1 - ρ) + 1 by ring, Real.digamma_apply_add_one hnonpole]
  rw [hΓ_rec, hψ_rec]
  field_simp [h1ρ.ne', (Real.Gamma_pos_of_pos h1ρ).ne',
    (Real.rpow_pos_of_pos hlam σ).ne', (Real.rpow_pos_of_pos ht_pos ρ).ne']
  ring

/-- Exact $\sigma$-derivative of $E_\rho(-\lambda^\sigma t^\rho)$ (`main.tex:568`). -/
lemma hasDerivAt_mittagLefflerOne_sigma {lam t ρ : ℝ}
    (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t ^ ρ))
      (-Real.log lam / (Real.Gamma (1 - ρ) * lam ^ σ * t ^ ρ) +
        (deriv (fun s : ℝ ↦ mlRemainderPart lam s t ρ) σ).re) σ := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hp := hasDerivAt_sigma_mlPrincipalPart hlam ht_pos hρ1 σ
  have hq : HasDerivAt (fun s : ℝ ↦ (mlRemainderPart lam s t ρ).re)
      (deriv (fun s : ℝ ↦ mlRemainderPart lam s t ρ) σ).re σ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ
      (differentiableAt_sigma_mlRemainderPart hlam ht hρ0 hρ1).hasDerivAt
  refine (hp.add hq).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  exact (mittagLefflerOne_neg_eq_principal_add_remainder hlam ht_pos hρ0 hρ1).1

/-- Exact decomposition of the $2 \times 2$ Jacobian determinant $\mathbb{D}(\rho, \sigma)$
into the leading logarithmic term and six remainder terms (Eq. (5.2), `main.tex:591-598`). -/
theorem inverseJacobianDet_eq_decomposition {lam t₀ t₁ ρ σ : ℝ}
    (hlam : 0 < lam) (ht₀ : 1 < t₀) (ht₁ : 1 < t₁) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let qρ₀ : ℝ := (deriv (mlRemainderPart lam σ t₀) ρ).re
    let qρ₁ : ℝ := (deriv (mlRemainderPart lam σ t₁) ρ).re
    let qσ₀ : ℝ := (deriv (fun s : ℝ ↦ mlRemainderPart lam s t₀ ρ) σ).re
    let qσ₁ : ℝ := (deriv (fun s : ℝ ↦ mlRemainderPart lam s t₁ ρ) σ).re
    inverseJacobianDet lam t₀ t₁ ρ σ =
      Real.log lam * (Real.log t₀ - Real.log t₁) /
        (Real.Gamma (1 - ρ) ^ 2 * lam ^ (2 * σ) * t₀ ^ ρ * t₁ ^ ρ) -
      Real.log lam / (Real.Gamma (1 - ρ) * lam ^ σ * t₁ ^ ρ) * qρ₀ -
      (Real.log t₀ - Real.digamma (1 - ρ)) / (Real.Gamma (1 - ρ) * lam ^ σ * t₀ ^ ρ) * qσ₁ +
      Real.log lam / (Real.Gamma (1 - ρ) * lam ^ σ * t₀ ^ ρ) * qρ₁ +
      (Real.log t₁ - Real.digamma (1 - ρ)) / (Real.Gamma (1 - ρ) * lam ^ σ * t₁ ^ ρ) * qσ₀ +
      qρ₀ * qσ₁ - qσ₀ * qρ₁ := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀
  have ht₁_pos : 0 < t₁ := zero_lt_one.trans ht₁
  have h1ρ : 0 < 1 - ρ := by linarith
  have hΓ_ne : Real.Gamma (1 - ρ) ≠ 0 := (Real.Gamma_pos_of_pos h1ρ).ne'
  have hlams_ne : lam ^ σ ≠ 0 := (Real.rpow_pos_of_pos hlam σ).ne'
  have ht₀_ne : t₀ ^ ρ ≠ 0 := (Real.rpow_pos_of_pos ht₀_pos ρ).ne'
  have ht₁_ne : t₁ ^ ρ ≠ 0 := (Real.rpow_pos_of_pos ht₁_pos ρ).ne'
  rw [inverseJacobianDet_def,
    (hasDerivAt_mittagLefflerOne_rho hlam ht₀ hρ0 hρ1).deriv,
    (hasDerivAt_mittagLefflerOne_sigma hlam ht₁ hρ0 hρ1 σ).deriv,
    (hasDerivAt_mittagLefflerOne_sigma hlam ht₀ hρ0 hρ1 σ).deriv,
    (hasDerivAt_mittagLefflerOne_rho hlam ht₁ hρ0 hρ1).deriv]
  have hlam2 : lam ^ (2 * σ) = lam ^ σ * lam ^ σ := by
    rw [show 2 * σ = σ + σ by ring, Real.rpow_add hlam]
  rw [hlam2]
  field_simp [hΓ_ne, hlams_ne, ht₀_ne, ht₁_ne]
  ring

end JacobianDecomposition

section ChainRuleAndJacobianSign

/-- Exact negative-argument derivative $\frac{\mathrm{d}}{\mathrm{d}X} E_r(-X) =
-\frac{1}{r} E_{r, r}(-X)$ for $r > 0$ and $X > 0$. -/
lemma hasDerivAt_mittagLefflerOne_neg {r X : ℝ} (hr : 0 < r) (hX : 0 < X) :
    HasDerivAt (fun x : ℝ ↦ Real.mittagLefflerOne r (-x))
      (-(1 / r) * Real.mittagLeffler r r (-X)) X := by
  have hXr_pos : 0 < X ^ (1 / r) := Real.rpow_pos_of_pos hX (1 / r)
  have hml := Real.hasDerivAt_mittagLefflerOne_mul_rpow hr (-1 : ℝ) hXr_pos
  have hpow := Real.hasDerivAt_rpow_const (p := 1 / r) (Or.inl hX.ne')
  have hcomp := hml.comp X hpow
  have hev : ((fun t : ℝ ↦ Real.mittagLefflerOne r (-1 * t ^ r)) ∘
      fun x : ℝ ↦ x ^ (1 / r)) =ᶠ[𝓝 X] fun x : ℝ ↦ Real.mittagLefflerOne r (-x) := by
    filter_upwards [Ioi_mem_nhds hX] with x (hx : 0 < x)
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul hx.le, one_div_mul_cancel hr.ne', Real.rpow_one, neg_one_mul]
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have h1 : (X ^ (1 / r)) ^ r = X := by
    rw [← Real.rpow_mul hX.le, one_div_mul_cancel hr.ne', Real.rpow_one]
  have h2 : (X ^ (1 / r)) ^ (r - 1) * X ^ (1 / r - 1) = 1 := by
    rw [← Real.rpow_mul hX.le, ← Real.rpow_add hX,
      show (1 / r) * (r - 1) + (1 / r - 1) = 0 by field_simp [hr.ne']; ring,
      Real.rpow_zero]
  rw [h1, neg_one_mul X]
  calc (-1 * (X ^ (1 / r)) ^ (r - 1) * Real.mittagLeffler r r (-X)) *
        ((1 / r) * X ^ (1 / r - 1))
      = -(1 / r) * ((X ^ (1 / r)) ^ (r - 1) * X ^ (1 / r - 1)) *
          Real.mittagLeffler r r (-X) := by ring
    _ = -(1 / r) * Real.mittagLeffler r r (-X) := by rw [h2, mul_one]

/-- Chain-rule formula for the $\sigma$-derivative of $E_\rho(-\lambda^\sigma t^\rho)$. -/
lemma hasDerivAt_mittagLefflerOne_sigma_chain {lam t ρ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hρ : 0 < ρ) (σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t ^ ρ))
      (-(1 / ρ) * Real.mittagLeffler ρ ρ (-lam ^ σ * t ^ ρ) *
        (lam ^ σ * Real.log lam * t ^ ρ)) σ := by
  have hX : 0 < lam ^ σ * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht ρ)
  have hlams : HasDerivAt (fun s : ℝ ↦ lam ^ s) (lam ^ σ * Real.log lam) σ := by
    simpa [id_eq, mul_one, mul_comm] using (hasDerivAt_id σ).const_rpow hlam
  have harg : HasDerivAt (fun s : ℝ ↦ lam ^ s * t ^ ρ) (lam ^ σ * Real.log lam * t ^ ρ) σ :=
    hlams.mul_const (t ^ ρ)
  convert (hasDerivAt_mittagLefflerOne_neg hρ hX).comp σ harg using 2 with s
  · simp only [Function.comp_def, neg_mul]
  · simp only [neg_mul]

/-- Strict antitonicity of $s \mapsto E_\rho(-\lambda^s t^\rho)$ on $\mathbb{R}$
when $\lambda > 1$. -/
theorem strictAnti_mittagLefflerOne_sigma_of_gt_one {lam t ρ : ℝ}
    (hlam : 1 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    StrictAnti fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t ^ ρ) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  refine strictAnti_of_deriv_neg (fun s ↦ ?_)
  rw [(hasDerivAt_mittagLefflerOne_sigma_chain hlam0 ht hρ0 s).deriv]
  have hX : 0 < lam ^ s * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam0 s) (Real.rpow_pos_of_pos ht ρ)
  have hml : 0 < Real.mittagLeffler ρ ρ (-lam ^ s * t ^ ρ) := by
    rw [neg_mul]
    exact Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl hX.le
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have : 0 < (1 / ρ) * Real.mittagLeffler ρ ρ (-lam ^ s * t ^ ρ) *
      (lam ^ s * Real.log lam * t ^ ρ) := by positivity
  linarith

/-- Strict monotonicity of $s \mapsto E_\rho(-\lambda^s t^\rho)$ on $\mathbb{R}$
when $0 < \lambda < 1$. -/
theorem strictMono_mittagLefflerOne_sigma_of_lt_one {lam t ρ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    StrictMono fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t ^ ρ) := by
  refine strictMono_of_deriv_pos (fun s ↦ ?_)
  rw [(hasDerivAt_mittagLefflerOne_sigma_chain hlam0 ht hρ0 s).deriv]
  have hX : 0 < lam ^ s * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam0 s) (Real.rpow_pos_of_pos ht ρ)
  have hml : 0 < Real.mittagLeffler ρ ρ (-lam ^ s * t ^ ρ) := by
    rw [neg_mul]
    exact Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl hX.le
  have hlog : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  have hpos : 0 < (1 / ρ) * Real.mittagLeffler ρ ρ (-lam ^ s * t ^ ρ) *
      (lam ^ s * (-Real.log lam) * t ^ ρ) := by
    have : 0 < -Real.log lam := neg_pos.mpr hlog
    positivity
  linarith [show -(1 / ρ) * Real.mittagLeffler ρ ρ (-lam ^ s * t ^ ρ) *
      (lam ^ s * Real.log lam * t ^ ρ) =
    (1 / ρ) * Real.mittagLeffler ρ ρ (-lam ^ s * t ^ ρ) *
      (lam ^ s * (-Real.log lam) * t ^ ρ) by ring]

/-- Limit $\lim_{s \to +\infty} E_\rho(-\lambda^s t^\rho) = 0$ for $\lambda > 1$. -/
theorem tendsto_mittagLefflerOne_sigma_atTop_of_gt_one {lam t ρ : ℝ}
    (hlam : 1 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t ^ ρ)) atTop (𝓝 0) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have htr : 0 < t ^ ρ := Real.rpow_pos_of_pos ht ρ
  obtain ⟨C, _, hdec⟩ := mittagLefflerOne_neg_decay_bound hρ0 hρ1
  have hlim_X : Tendsto (fun s : ℝ ↦ lam ^ s * t ^ ρ) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one lam hlam).atTop_mul_const htr
  have hlim_rhs : Tendsto (fun s : ℝ ↦ C / (1 + lam ^ s * t ^ ρ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 hlim_X)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun s ↦ ?_) (fun s ↦ ?_)
  · have hX : 0 < lam ^ s * t ^ ρ := mul_pos (Real.rpow_pos_of_pos hlam0 s) htr
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact (Real.mittagLeffler_neg_pos hρ0 hρ1.le hρ1.le hX.le).le
  · have hX : 0 < lam ^ s * t ^ ρ := mul_pos (Real.rpow_pos_of_pos hlam0 s) htr
    rw [neg_mul]
    exact (le_abs_self _).trans (hdec (lam ^ s * t ^ ρ) hX)

/-- Limit $\lim_{s \to +\infty} E_\rho(-\lambda^s t^\rho) = 1$ for $0 < \lambda < 1$. -/
theorem tendsto_mittagLefflerOne_sigma_atTop_of_lt_one {lam t ρ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hρ0 : 0 < ρ) :
    Tendsto (fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t ^ ρ)) atTop (𝓝 1) := by
  have hlim_arg : Tendsto (fun s : ℝ ↦ -lam ^ s * t ^ ρ) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_atTop_of_base_lt_one lam (by linarith) hlam1).neg).mul_const (t ^ ρ)
    simpa only [neg_zero, zero_mul] using h1
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.mittagLefflerOne ρ x) 0 :=
    (Real.contDiff_mittagLefflerOne hρ0).continuous.continuousAt
  simpa only [Function.comp_def, Real.mittagLefflerOne_zero] using hcont.tendsto.comp hlim_arg

private lemma real_Gamma_lower_bound_ge_one :
    ∃ m > 0, ∀ {y x : ℝ}, 1 ≤ y → y ≤ x → m * Real.Gamma y ≤ Real.Gamma x := by
  have hdiff : ∀ z ∈ Set.Icc (1 : ℝ) 2, ContinuousAt Real.Gamma z := fun z hz ↦
    (Real.differentiableAt_Gamma fun m _ ↦
      by linarith [hz.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) fun z hz ↦ (hdiff z hz).continuousWithinAt
  let m : ℝ := min (Real.Gamma y₀) 1
  have hm_pos : 0 < m := lt_min (Real.Gamma_pos_of_pos (by linarith [hy₀.1])) zero_lt_one
  have hm_le_one : m ≤ 1 := min_le_right _ _
  have hGamma_le_one : ∀ z ∈ Set.Icc (1 : ℝ) 2, Real.Gamma z ≤ 1 := fun z hz ↦ by
    have hconv := Real.convexOn_Gamma.2
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by linarith [hz.2] : 0 ≤ 2 - z) (by linarith [hz.1] : 0 ≤ z - 1)
      (by ring : (2 - z) + (z - 1) = 1)
    rw [show (2 - z) • (1 : ℝ) + (z - 1) • (2 : ℝ) = z by simp; ring,
      smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
    linarith
  have hmono_two : MonotoneOn Real.Gamma (Set.Ici 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (fun z (_ : 2 ≤ z) ↦ (Real.differentiableAt_Gamma fun k _ ↦
        by linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt.continuousWithinAt)
      (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rw [interior_Ici] at hz
      have hz2 : 2 < z := Set.mem_Ioi.mp hz
      exact (Real.differentiableAt_Gamma fun k _ ↦
        by linarith [Nat.cast_nonneg (α := ℝ) k]).differentiableWithinAt
    · rw [interior_Ici] at hz
      have hz2 : 2 < z := Set.mem_Ioi.mp hz
      have hreg : ∀ k : ℕ, z ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hne : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hdig : Real.digamma z = deriv Real.Gamma z / Real.Gamma z := by
        have h1 := Real.digamma_eq_deriv_log_Gamma hreg
        change Real.digamma z = deriv (fun w ↦ Real.log (Real.Gamma w)) z at h1
        rw [h1, deriv.log (Real.differentiableAt_Gamma hreg) hne]
      have hderiv : deriv Real.Gamma z = Real.Gamma z * Real.digamma z := by
        rw [hdig, mul_div_cancel₀ _ hne]
      rw [hderiv]
      have hψ := (Real.digamma_le_log_le (by linarith : 0 < z - 1)).2
      rw [sub_add_cancel] at hψ
      exact mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        ((Real.log_nonneg (by linarith)).trans hψ)
  refine ⟨m, hm_pos, fun {y x} hy1 hyx ↦ ?_⟩
  rcases le_or_gt 2 y with hy2 | hy2
  · exact (mul_le_mul_of_nonneg_right hm_le_one
      (Real.Gamma_pos_of_pos (by linarith)).le).trans ((one_mul _).trans_le
        (hmono_two hy2 (hy2.trans hyx) hyx))
  · rcases le_or_gt x 2 with hx2 | hx2
    · exact ((mul_le_mul_of_nonneg_left (hGamma_le_one y ⟨hy1, hy2.le⟩)
        hm_pos.le).trans_eq (mul_one _)).trans ((min_le_left _ _).trans (hmin ⟨hy1.trans hyx, hx2⟩))
    · calc m * Real.Gamma y ≤ 1 * Real.Gamma y :=
            mul_le_mul_of_nonneg_right hm_le_one (Real.Gamma_pos_of_pos (by linarith)).le
        _ ≤ 1 := by rw [one_mul]; exact hGamma_le_one y ⟨hy1, hy2.le⟩
        _ = Real.Gamma 2 := Real.Gamma_two.symm
        _ ≤ Real.Gamma x := hmono_two (le_refl 2) hx2.le hx2.le

private lemma continuousOn_mittagLeffler_self :
    ContinuousOn (fun p : ℝ × ℝ ↦ Real.mittagLeffler p.1 p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro p₀ hp₀
  have hr₀ : 0 < p₀.1 := hp₀.1
  let a : ℝ := p₀.1 / 2
  let b : ℝ := p₀.1 + 1
  let R : ℝ := |p₀.2| + 1
  have ha : 0 < a := by dsimp only [a]; linarith
  have hR : 0 < R := by dsimp only [R]; positivity
  let U : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo (-R) R
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hp₀U : p₀ ∈ U := ⟨⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩,
    ⟨by dsimp only [R]; linarith [neg_abs_le p₀.2],
     by dsimp only [R]; linarith [le_abs_self p₀.2]⟩⟩
  obtain ⟨m, hm_pos, hm_bound⟩ := real_Gamma_lower_bound_ge_one
  let u : ℕ → ℝ := fun n ↦ (b / m) * ((2 * R) ^ n / Real.Gamma (a * (n : ℝ) + a + 1))
  have hu_sum : Summable u := by
    have hsum_c := Complex.summable_pow_div_norm_Gamma
      (by simp [ha] : 0 < (a : ℂ).re) ((a + 1 : ℝ) : ℂ) (by positivity : 0 ≤ 2 * R)
    refine (hsum_c.mul_left (b / m)).congr fun n ↦ ?_
    dsimp only [u]
    congr 1
    rw [show (a : ℂ) * (n : ℂ) + ((a + 1 : ℝ) : ℂ) =
      ((a * (n : ℝ) + a + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  have hcont_tsum : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ, p.2 ^ n / Real.Gamma (p.1 * (n : ℝ) + p.1)) U := by
    refine continuousOn_tsum (fun n p hp ↦ ?_) hu_sum (fun n p hp ↦ ?_)
    · have hp1 : 0 < p.1 * (n : ℝ) + p.1 := by
        have := ha.trans hp.1.1; positivity
      have hΓ_cont : ContinuousAt Real.Gamma (p.1 * (n : ℝ) + p.1) :=
        (Real.differentiableAt_Gamma fun k _ ↦
          by linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt
      refine ContinuousAt.continuousWithinAt ?_
      exact (continuous_snd.pow n).continuousAt.div
        (hΓ_cont.comp (f := fun p : ℝ × ℝ ↦ p.1 * (n : ℝ) + p.1) (by fun_prop))
        (Real.Gamma_pos_of_pos hp1).ne'
    · have hp1 : 0 < p.1 := ha.trans hp.1.1
      have harg_pos : 0 < p.1 * (n : ℝ) + p.1 := by positivity
      have hy_ge1 : 1 ≤ a * (n : ℝ) + a + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hyx : a * (n : ℝ) + a + 1 ≤ p.1 * (n : ℝ) + p.1 + 1 := by
        nlinarith [hp.1.1.le, Nat.cast_nonneg (α := ℝ) n]
      have hΓ_rec : Real.Gamma (p.1 * (n : ℝ) + p.1 + 1) =
          (p.1 * (n : ℝ) + p.1) * Real.Gamma (p.1 * (n : ℝ) + p.1) :=
        Real.Gamma_add_one harg_pos.ne'
      have hΓ_low : m * Real.Gamma (a * (n : ℝ) + a + 1) ≤
          (b * 2 ^ n) * Real.Gamma (p.1 * (n : ℝ) + p.1) := by
        have h1 : p.1 * (n : ℝ) + p.1 ≤ b * 2 ^ n := by
          have hn2 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
          calc p.1 * (n : ℝ) + p.1 = p.1 * ((n : ℝ) + 1) := by ring
            _ ≤ b * 2 ^ n := by gcongr; exact hp.1.2.le
        calc m * Real.Gamma (a * (n : ℝ) + a + 1)
            ≤ Real.Gamma (p.1 * (n : ℝ) + p.1 + 1) := hm_bound hy_ge1 hyx
          _ = (p.1 * (n : ℝ) + p.1) * Real.Gamma (p.1 * (n : ℝ) + p.1) := hΓ_rec
          _ ≤ (b * 2 ^ n) * Real.Gamma (p.1 * (n : ℝ) + p.1) := by gcongr
      have hy_abs : |p.2| ≤ R := abs_le.mpr ⟨hp.2.1.le, hp.2.2.le⟩
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (Real.Gamma_pos_of_pos harg_pos)]
      have hden_pos : 0 < m * Real.Gamma (a * (n : ℝ) + a + 1) :=
        mul_pos hm_pos (Real.Gamma_pos_of_pos (by positivity))
      calc |p.2| ^ n / Real.Gamma (p.1 * (n : ℝ) + p.1)
          ≤ R ^ n / Real.Gamma (p.1 * (n : ℝ) + p.1) := by gcongr
        _ = ((b * 2 ^ n) * R ^ n) / ((b * 2 ^ n) * Real.Gamma (p.1 * (n : ℝ) + p.1)) :=
            (mul_div_mul_left (R ^ n) (Real.Gamma (p.1 * (n : ℝ) + p.1))
              (by positivity : b * 2 ^ n ≠ 0)).symm
        _ ≤ (b * (2 * R) ^ n) / (m * Real.Gamma (a * (n : ℝ) + a + 1)) := by
            rw [mul_pow, ← mul_assoc]
            exact div_le_div_of_nonneg_left (by positivity) hden_pos hΓ_low
        _ = u n := by dsimp only [u]; ring
  have hcont_U : ContinuousOn (fun p : ℝ × ℝ ↦ Real.mittagLeffler p.1 p.1 p.2) U :=
    hcont_tsum.congr fun p hp ↦
      (Real.hasSum_mittagLeffler (ha.trans hp.1.1) p.1 p.2).tsum_eq.symm
  exact (hcont_U.continuousAt (hU_open.mem_nhds hp₀U)).continuousWithinAt

private lemma hasDerivAt_mittagLefflerOne_rpow_chain {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) :
    let X : ℝ := lam ^ σ * t ^ ρ
    HasDerivAt (fun r : ℝ ↦ Real.mittagLefflerOne r (-lam ^ σ * t ^ r))
      (deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ +
        (-(1 / ρ) * Real.mittagLeffler ρ ρ (-X)) * (X * Real.log t)) ρ := by
  intro X
  have hX : 0 < X := mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht ρ)
  have hdiff_r : DifferentiableAt ℝ (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ := by
    have h1 := differentiableAt_mittagLefflerOne_neg_rpow (σ := 1) hX zero_lt_one hρ0
    convert h1 using 2 with r
    rw [Real.rpow_one, Real.one_rpow, mul_one]
  have harg_deriv : HasDerivAt (fun r : ℝ ↦ lam ^ σ * t ^ r) (X * Real.log t) ρ := by
    have htr : HasDerivAt (fun r : ℝ ↦ t ^ r) (t ^ ρ * Real.log t) ρ := by
      simpa [id_eq, mul_one, mul_comm] using (hasDerivAt_id ρ).const_rpow ht
    simpa [X, mul_assoc] using htr.const_mul (lam ^ σ)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope2 : Tendsto (fun h : ℝ ↦ h⁻¹ •
      (Real.mittagLefflerOne (ρ + h) (-X) - Real.mittagLefflerOne ρ (-X))) (𝓝[≠] 0)
      (𝓝 (deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ)) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hdiff_r.hasDerivAt
  have harg_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * (lam ^ σ * t ^ (ρ + h) - X)) (𝓝[≠] 0)
      (𝓝 (X * Real.log t)) := by
    simpa [smul_eq_mul, X] using hasDerivAt_iff_tendsto_slope_zero.mp harg_deriv
  have hev_diff : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ∃ ξ ∈ Set.uIcc X (lam ^ σ * t ^ (ρ + h)),
        Real.mittagLefflerOne (ρ + h) (-lam ^ σ * t ^ (ρ + h)) -
          Real.mittagLefflerOne (ρ + h) (-X) =
        (-(1 / (ρ + h)) * Real.mittagLeffler (ρ + h) (ρ + h) (-ξ)) *
          (lam ^ σ * t ^ (ρ + h) - X) := by
    have hnhds : Set.Ioo (-(ρ / 2)) (ρ / 2) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [nhdsWithin_le_nhds hnhds] with h hh
    have hρh : 0 < ρ + h := by linarith [hh.1]
    let Xh : ℝ := lam ^ σ * t ^ (ρ + h)
    have hXh : 0 < Xh := mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht (ρ + h))
    rcases lt_trichotomy X Xh with hlt | hEq | hgt
    · have hcont : ContinuousOn (fun x : ℝ ↦ Real.mittagLefflerOne (ρ + h) (-x))
          (Set.Icc X Xh) := fun x _ ↦
        ((Real.contDiff_mittagLefflerOne hρh).continuous.comp
          continuous_neg).continuousAt.continuousWithinAt
      have hderiv_on : ∀ x ∈ Set.Ioo X Xh,
          HasDerivAt (fun y : ℝ ↦ Real.mittagLefflerOne (ρ + h) (-y))
            (-(1 / (ρ + h)) * Real.mittagLeffler (ρ + h) (ρ + h) (-x)) x := fun x hx ↦
        hasDerivAt_mittagLefflerOne_neg hρh (hX.trans hx.1)
      obtain ⟨ξ, hξ_int, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun x : ℝ ↦ Real.mittagLefflerOne (ρ + h) (-x)) _ hlt hcont hderiv_on
      refine ⟨ξ, ?_, ?_⟩
      · rw [Set.uIcc_of_le hlt.le]; exact ⟨hξ_int.1.le, hξ_int.2.le⟩
      · rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
        rw [show -lam ^ σ * t ^ (ρ + h) = -Xh by dsimp only [Xh]; ring]
        exact hslope.symm
    · refine ⟨X, Set.left_mem_uIcc, ?_⟩
      dsimp only [Xh] at hEq
      simp only [neg_mul, ← hEq, sub_self, mul_zero]
    · have hcont : ContinuousOn (fun x : ℝ ↦ Real.mittagLefflerOne (ρ + h) (-x))
          (Set.Icc Xh X) := fun x _ ↦
        ((Real.contDiff_mittagLefflerOne hρh).continuous.comp
          continuous_neg).continuousAt.continuousWithinAt
      have hderiv_on : ∀ x ∈ Set.Ioo Xh X,
          HasDerivAt (fun y : ℝ ↦ Real.mittagLefflerOne (ρ + h) (-y))
            (-(1 / (ρ + h)) * Real.mittagLeffler (ρ + h) (ρ + h) (-x)) x := fun x hx ↦
        hasDerivAt_mittagLefflerOne_neg hρh (hXh.trans hx.1)
      obtain ⟨ξ, hξ_int, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun x : ℝ ↦ Real.mittagLefflerOne (ρ + h) (-x)) _ hgt hcont hderiv_on
      refine ⟨ξ, ?_, ?_⟩
      · rw [Set.uIcc_of_ge hgt.le]; exact ⟨hξ_int.1.le, hξ_int.2.le⟩
      · rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope
        rw [show -lam ^ σ * t ^ (ρ + h) = -Xh by dsimp only [Xh]; ring]
        calc Real.mittagLefflerOne (ρ + h) (-Xh) - Real.mittagLefflerOne (ρ + h) (-X)
            = -(Real.mittagLefflerOne (ρ + h) (-X) - Real.mittagLefflerOne (ρ + h) (-Xh)) := by
                ring
          _ = -(-(1 / (ρ + h)) * Real.mittagLeffler (ρ + h) (ρ + h) (-ξ) * (X - Xh)) := by
                rw [hslope.symm]
          _ = -(1 / (ρ + h)) * Real.mittagLeffler (ρ + h) (ρ + h) (-ξ) * (Xh - X) := by ring
  have hslope1 : Tendsto (fun h : ℝ ↦ h⁻¹ •
      (Real.mittagLefflerOne (ρ + h) (-lam ^ σ * t ^ (ρ + h)) -
        Real.mittagLefflerOne (ρ + h) (-X))) (𝓝[≠] 0)
      (𝓝 ((-(1 / ρ) * Real.mittagLeffler ρ ρ (-X)) * (X * Real.log t))) := by
    rw [Metric.tendsto_nhds] at harg_slope ⊢
    intro ε hε
    let L1 : ℝ := -(1 / ρ) * Real.mittagLeffler ρ ρ (-X)
    let L2 : ℝ := X * Real.log t
    have hcont_pair : ContinuousAt
        (fun q : ℝ × ℝ ↦ -(1 / q.1) * Real.mittagLeffler q.1 q.1 (-q.2)) (ρ, X) := by
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ -(1 / q.1)) (ρ, X) :=
        ((continuousAt_const.div continuous_fst.continuousAt hρ0.ne').neg)
      have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.mittagLeffler q.1 q.1 (-q.2)) (ρ, X) :=
        (continuousOn_mittagLeffler_self.continuousAt
          (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) ⟨Set.mem_Ioi.mpr hρ0, trivial⟩)).comp
          (continuous_fst.prodMk continuous_snd.neg).continuousAt
      exact h1.mul h2
    rw [Metric.continuousAt_iff] at hcont_pair
    let δ₀ : ℝ := min 1 (ε / (2 * (|L2| + 1)))
    have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (by positivity)
    obtain ⟨η, hη, hη_ball⟩ := hcont_pair δ₀ hδ₀
    have hXh_lim : Tendsto (fun h : ℝ ↦ lam ^ σ * t ^ (ρ + h)) (𝓝 0) (𝓝 X) := by
      have hc : Continuous fun h : ℝ ↦ lam ^ σ * t ^ (ρ + h) := by fun_prop
      simpa [X] using (hc.continuousAt (x := 0)).tendsto
    have hXh_near : ∀ᶠ h : ℝ in 𝓝[≠] 0, |lam ^ σ * t ^ (ρ + h) - X| < η / 2 := by
      have h0 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |lam ^ σ * t ^ (ρ + h) - X| < η / 2 := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hXh_lim (η / 2) (by linarith)
      exact h0.filter_mono nhdsWithin_le_nhds
    have hh_near : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| < η / 2 := by
      have h0 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |h| < η / 2 := by
        simpa [Real.dist_eq] using
          Metric.tendsto_nhds.mp (tendsto_id (x := 𝓝 (0 : ℝ))) (η / 2) (by linarith)
      exact h0.filter_mono nhdsWithin_le_nhds
    let δ₂ : ℝ := ε / (2 * (|L1| + 1))
    have hL2_near := harg_slope δ₂ (by positivity)
    filter_upwards [hev_diff, hXh_near, hh_near, hL2_near] with h ⟨ξ, hξ, hEq⟩ hXh hhh hL2
    have hξ_sub : |ξ - X| ≤ |lam ^ σ * t ^ (ρ + h) - X| := by
      rcases le_total X (lam ^ σ * t ^ (ρ + h)) with hle | hle
      · rw [Set.uIcc_of_le hle] at hξ
        rw [abs_of_nonneg (by linarith [hξ.1]), abs_of_nonneg (by linarith)]
        linarith [hξ.2]
      · rw [Set.uIcc_of_ge hle] at hξ
        rw [abs_of_nonpos (by linarith [hξ.2]), abs_of_nonpos (by linarith)]
        linarith [hξ.1]
    have hdist_pair : dist (ρ + h, ξ) (ρ, X) < η := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨by simpa [add_sub_cancel_left] using (by linarith : |h| < η),
        lt_of_le_of_lt hξ_sub (by linarith)⟩
    have hc_close : |-(1 / (ρ + h)) * Real.mittagLeffler (ρ + h) (ρ + h) (-ξ) - L1| < δ₀ := by
      have h1 := hη_ball hdist_pair
      rw [Real.dist_eq] at h1
      simpa only [L1] using h1
    rw [Real.dist_eq] at hL2 ⊢
    let c := -(1 / (ρ + h)) * Real.mittagLeffler (ρ + h) (ρ + h) (-ξ)
    let s := h⁻¹ * (lam ^ σ * t ^ (ρ + h) - X)
    have hrew : h⁻¹ • (Real.mittagLefflerOne (ρ + h) (-lam ^ σ * t ^ (ρ + h)) -
        Real.mittagLefflerOne (ρ + h) (-X)) = c * s := by
      rw [smul_eq_mul, hEq]; dsimp only [c, s]; ring
    rw [hrew]
    have hc_abs : |c| ≤ |L1| + 1 := by
      have := abs_sub_abs_le_abs_sub c L1
      linarith [(lt_of_lt_of_le hc_close (min_le_left _ _))]
    have htri : |c * s - L1 * L2| ≤ |c| * |s - L2| + |c - L1| * |L2| := by
      calc |c * s - L1 * L2| = |c * (s - L2) + (c - L1) * L2| := by ring_nf
        _ ≤ |c * (s - L2)| + |(c - L1) * L2| := abs_add_le _ _
        _ = |c| * |s - L2| + |c - L1| * |L2| := by rw [abs_mul c (s - L2), abs_mul (c - L1) L2]
    have ht1 : |c| * |s - L2| < ε / 2 := by
      calc |c| * |s - L2| ≤ (|L1| + 1) * |s - L2| :=
            mul_le_mul_of_nonneg_right hc_abs (abs_nonneg _)
        _ < (|L1| + 1) * δ₂ := mul_lt_mul_of_pos_left hL2 (by positivity)
        _ = ε / 2 := by dsimp only [δ₂]; field_simp [(by positivity : |L1| + 1 ≠ 0)]
    have ht2 : |c - L1| * |L2| < ε / 2 := by
      calc |c - L1| * |L2| ≤ |c - L1| * (|L2| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < δ₀ * (|L2| + 1) := mul_lt_mul_of_pos_right hc_close (by positivity)
        _ ≤ (ε / (2 * (|L2| + 1))) * (|L2| + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : |L2| + 1 ≠ 0)]
    linarith
  have hsum := hslope2.add hslope1
  refine hsum.congr fun h ↦ ?_
  dsimp only [X]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring_nf

/-- Chain-rule factorization of `inverseJacobianDet` separating $\ln \lambda$ from the positive
amplitude factor $u v \Phi_X(u) \Phi_X(v)$ and logarithmic time separation $\ln t_0 - \ln t_1$. -/
lemma inverseJacobianDet_eq_chain_factor {lam t₀ t₁ ρ σ : ℝ}
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let u : ℝ := lam ^ σ * t₀ ^ ρ
    let v : ℝ := lam ^ σ * t₁ ^ ρ
    let Φρ : ℝ → ℝ := fun X ↦ deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ
    let ΦX : ℝ → ℝ := fun X ↦ -(1 / ρ) * Real.mittagLeffler ρ ρ (-X)
    inverseJacobianDet lam t₀ t₁ ρ σ =
      Real.log lam * u * v * ΦX u * ΦX v *
        ((Real.log t₀ - Real.log t₁) + Φρ u / (u * ΦX u) - Φρ v / (v * ΦX v)) := by
  intro u v Φρ ΦX
  have hu : 0 < u := mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht₀ ρ)
  have hv : 0 < v := mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht₁ ρ)
  have hΦXu_ne : ΦX u ≠ 0 := by
    dsimp only [ΦX]
    have hpos : 0 < Real.mittagLeffler ρ ρ (-u) := Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl hu.le
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) hpos.ne'
  have hΦXv_ne : ΦX v ≠ 0 := by
    dsimp only [ΦX]
    have hpos : 0 < Real.mittagLeffler ρ ρ (-v) := Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl hv.le
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) hpos.ne'
  rw [inverseJacobianDet_def,
    (hasDerivAt_mittagLefflerOne_rpow_chain hlam ht₀ hρ0).deriv,
    (hasDerivAt_mittagLefflerOne_sigma_chain hlam ht₁ hρ0 σ).deriv,
    (hasDerivAt_mittagLefflerOne_sigma_chain hlam ht₀ hρ0 σ).deriv,
    (hasDerivAt_mittagLefflerOne_rpow_chain hlam ht₁ hρ0).deriv]
  have h1 : Real.log lam * u * v * ΦX u * ΦX v *
      ((Real.log t₀ - Real.log t₁) + Φρ u / (u * ΦX u) - Φρ v / (v * ΦX v)) =
      Real.log lam * u * v * ΦX u * ΦX v * (Real.log t₀ - Real.log t₁) +
        Real.log lam * v * ΦX v * ((u * ΦX u) * (Φρ u / (u * ΦX u))) -
        Real.log lam * u * ΦX u * ((v * ΦX v) * (Φρ v / (v * ΦX v))) := by ring
  rw [h1, mul_div_cancel₀ _ (mul_ne_zero hu.ne' hΦXu_ne),
    mul_div_cancel₀ _ (mul_ne_zero hv.ne' hΦXv_ne)]
  simp only [Φρ, ΦX, u, v, neg_mul]
  ring

private lemma exists_lower_bound_den_small {ρ₀ ρ₁ : ℝ}
    (hρ₀0 : 0 < ρ₀) (hρ₀₁ : ρ₀ ≤ ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ c₁ > 0, ∀ ρ ∈ Set.Icc ρ₀ ρ₁, ∀ X ∈ Set.Ioc (0 : ℝ) 1,
      c₁ * X ≤ X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-X)) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ Real.mittagLeffler r r (-1)) (Set.Icc ρ₀ ρ₁) :=
    continuousOn_mittagLeffler_self.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨Set.mem_Ioi.mpr (hρ₀0.trans_le hr.1), trivial⟩
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hρ₀₁) hcont
  let m₀ : ℝ := Real.mittagLeffler r₀ r₀ (-1)
  have hm₀ : 0 < m₀ := Real.mittagLeffler_neg_pos (hρ₀0.trans_le hr₀.1)
    ((hr₀.2.trans_lt hρ₁1).le) le_rfl zero_le_one
  refine ⟨m₀ / ρ₁, div_pos hm₀ (hρ₀0.trans_le hρ₀₁), fun ρ hρ X hX ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ₀0.trans_le hρ.1
  have hρ1 : ρ ≤ 1 := (hρ.2.trans_lt hρ₁1).le
  have hml_ge : m₀ ≤ Real.mittagLeffler ρ ρ (-X) :=
    (hmin hρ).trans (Real.antitoneOn_mittagLeffler_neg hρ0 hρ1 le_rfl hX.1.le zero_le_one hX.2)
  have hinv_ge : 1 / ρ₁ ≤ 1 / ρ := one_div_le_one_div_of_le hρ0 hρ.2
  calc (m₀ / ρ₁) * X = X * ((1 / ρ₁) * m₀) := by ring
    _ ≤ X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-X)) := by gcongr; exact hX.1.le

private lemma exists_lower_bound_den_large {ρ₀ ρ₁ : ℝ}
    (hρ₀0 : 0 < ρ₀) (hρ₀₁ : ρ₀ ≤ ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ c₂ > 0, ∀ ρ ∈ Set.Icc ρ₀ ρ₁, ∀ X : ℝ, 1 ≤ X →
      c₂ * (1 / X) ≤ X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-X)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ :=
    Real.exists_two_sided_mittagLefflerOne_neg_bound hρ₀0 hρ₀₁ hρ₁1
  have hG_cont : ContinuousOn (fun r : ℝ ↦ Real.Gamma (1 - r)) (Set.Icc ρ₀ ρ₁) := fun r hr ↦
    ((Real.differentiableAt_Gamma fun k _ ↦ by
      simp only [Pi.sub_apply, id_eq] at *
      linarith [hr.2, hρ₁1, Nat.cast_nonneg (α := ℝ) k]).comp r
      ((differentiableAt_const 1).sub (differentiableAt_id))).continuousAt.continuousWithinAt
  obtain ⟨rG, hrG, hG_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hρ₀₁) hG_cont
  let G : ℝ := Real.Gamma (1 - rG)
  have hG_pos : 0 < G := Real.Gamma_pos_of_pos (by linarith [hrG.2, hρ₁1])
  let K : ℝ := 4 * C₂ / C₁ + 1
  have hK_gt1 : 1 < K := by
    dsimp only [K]
    linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hC₂) hC₁]
  have hK1_pos : 0 < K - 1 := by linarith
  refine ⟨C₁ / (4 * G * (K - 1)), by positivity, fun ρ hρ X hX1 ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ₀0.trans_le hρ.1
  have hρ1 : ρ < 1 := hρ.2.trans_lt hρ₁1
  have hX0 : 0 < X := by linarith
  have hlt : X < K * X := lt_mul_of_one_lt_left hX0 hK_gt1
  have hcont_ml : ContinuousOn (fun x : ℝ ↦ Real.mittagLefflerOne ρ (-x)) (Set.Icc X (K * X)) :=
    fun x _ ↦ ((Real.contDiff_mittagLefflerOne hρ0).continuous.comp
      continuous_neg).continuousAt.continuousWithinAt
  have hderiv_ml : ∀ x ∈ Set.Ioo X (K * X),
      HasDerivAt (fun y : ℝ ↦ Real.mittagLefflerOne ρ (-y))
        (-(1 / ρ) * Real.mittagLeffler ρ ρ (-x)) x := fun x hx ↦
    hasDerivAt_mittagLefflerOne_neg hρ0 (hX0.trans hx.1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ ↦ Real.mittagLefflerOne ρ (-x)) _ hlt hcont_ml hderiv_ml
  have hξ_pos : 0 < ξ := hX0.trans hξ.1
  have hml_mono : Real.mittagLeffler ρ ρ (-ξ) ≤ Real.mittagLeffler ρ ρ (-X) :=
    Real.antitoneOn_mittagLeffler_neg hρ0 hρ1.le le_rfl hX0.le hξ_pos.le hξ.1.le
  have hΓ_pos : 0 < Real.Gamma (1 - ρ) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_le : Real.Gamma (1 - ρ) ≤ G := hG_max hρ
  have hlow1 := (hbound ρ hρ X hX0.le).1
  have hup2 : Real.mittagLefflerOne ρ (-K * X) ≤
      C₂ / (Real.Gamma (1 - ρ) * (1 + K * X)) := by
    rw [neg_mul]
    exact (hbound ρ hρ (K * X) (by positivity)).2
  have hK_alg : C₂ / (Real.Gamma (1 - ρ) * (1 + K * X)) ≤
      C₁ / (2 * Real.Gamma (1 - ρ) * (1 + X)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hC1K : C₁ * K = 4 * C₂ + C₁ := by
      dsimp only [K]; field_simp [hC₁.ne']
    have hlin : C₂ * (2 * (1 + X)) ≤ C₁ * (1 + K * X) := by
      nlinarith [hC1K, hX1, hC₁, hC₂]
    calc C₂ * (2 * Real.Gamma (1 - ρ) * (1 + X))
        = Real.Gamma (1 - ρ) * (C₂ * (2 * (1 + X))) := by ring
      _ ≤ Real.Gamma (1 - ρ) * (C₁ * (1 + K * X)) :=
          mul_le_mul_of_nonneg_left hlin hΓ_pos.le
      _ = C₁ * (Real.Gamma (1 - ρ) * (1 + K * X)) := by ring
  have hdiff_ge : C₁ / (2 * Real.Gamma (1 - ρ) * (1 + X)) ≤
      Real.mittagLefflerOne ρ (-X) - Real.mittagLefflerOne ρ (-K * X) := by
    have hhalf : C₁ / (Real.Gamma (1 - ρ) * (1 + X)) -
        C₁ / (2 * Real.Gamma (1 - ρ) * (1 + X)) =
        C₁ / (2 * Real.Gamma (1 - ρ) * (1 + X)) := by
      field_simp [hΓ_pos.ne', (by linarith : 1 + X ≠ 0)]; ring
    linarith
  have hslope_pos : (Real.mittagLefflerOne ρ (-X) - Real.mittagLefflerOne ρ (-K * X)) / (K - 1) =
      X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-ξ)) := by
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    have h1 : -(1 / ρ) * Real.mittagLeffler ρ ρ (-ξ) * (K * X - X) =
        -(X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-ξ)) * (K - 1)) := by ring
    rw [h1] at hslope
    rw [neg_mul, div_eq_iff hK1_pos.ne']
    linarith
  calc (C₁ / (4 * G * (K - 1))) * (1 / X)
      = (C₁ / (2 * G * (2 * X))) / (K - 1) := by field_simp [hG_pos.ne', hK1_pos.ne', hX0.ne']; ring
    _ ≤ (C₁ / (2 * Real.Gamma (1 - ρ) * (1 + X))) / (K - 1) := by
        gcongr; linarith
    _ ≤ (Real.mittagLefflerOne ρ (-X) - Real.mittagLefflerOne ρ (-K * X)) / (K - 1) :=
        div_le_div_of_nonneg_right hdiff_ge hK1_pos.le
    _ = X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-ξ)) := hslope_pos
    _ ≤ X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-X)) := by gcongr

private lemma exists_upper_bound_num_small {ρ₀ ρ₁ : ℝ}
    (hρ₀0 : 0 < ρ₀) (hρ₀₁ : ρ₀ ≤ ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ C_s > 0, ∀ ρ ∈ Set.Icc ρ₀ ρ₁, ∀ X ∈ Set.Ioc (0 : ℝ) 1,
      |deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ| ≤ C_s * X := by
  let a : ℝ := ρ₀ / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  obtain ⟨m, hm_pos, hm_bound⟩ := real_Gamma_lower_bound_ge_one
  let v : ℕ → ℝ := fun n ↦
    (((n : ℝ) + 1) * ((n : ℝ) + 4)) / (m * Real.Gamma (a * ((n : ℝ) + 1) + 1))
  have hv_nonneg : ∀ n : ℕ, 0 ≤ v n := fun n ↦ by
    dsimp only [v]; positivity
  have hv_sum : Summable v := by
    have hsum_c := Complex.summable_pow_div_norm_Gamma
      (by simp [ha] : 0 < (a : ℂ).re) ((a + 1 : ℝ) : ℂ) (by norm_num : (0 : ℝ) ≤ 4)
    have hnorm_eq : ∀ n : ℕ,
        (4 : ℝ) ^ n / ‖Complex.Gamma ((a : ℂ) * (n : ℂ) + ((a + 1 : ℝ) : ℂ))‖ =
        (4 : ℝ) ^ n / Real.Gamma (a * ((n : ℝ) + 1) + 1) := by
      intro n
      rw [show (a : ℂ) * (n : ℂ) + ((a + 1 : ℝ) : ℂ) =
          ((a * ((n : ℝ) + 1) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
    have hsum_r : Summable (fun n : ℕ ↦
        (4 / m) * ((4 : ℝ) ^ n / Real.Gamma (a * ((n : ℝ) + 1) + 1))) :=
      (hsum_c.mul_left (4 / m)).congr fun n ↦ by rw [← hnorm_eq n]
    refine Summable.of_nonneg_of_le hv_nonneg (fun n ↦ ?_) hsum_r
    dsimp only [v]
    have hpoly : ((n : ℝ) + 1) * ((n : ℝ) + 4) ≤ 4 * (4 : ℝ) ^ n := by
      have h1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h2 : (n : ℝ) + 4 ≤ 4 * (2 : ℝ) ^ n := by
        have h2' : (n : ℝ) + 4 ≤ (n + 2 : ℕ) + 2 := by push_cast; linarith
        have hpow : ((n + 2 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 2) := by
          exact_mod_cast Nat.lt_two_pow_self (n := n + 2)
        have h2pow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; ring
        push_cast at hpow
        linarith
      calc ((n : ℝ) + 1) * ((n : ℝ) + 4) ≤ (2 : ℝ) ^ n * (4 * (2 : ℝ) ^ n) := by gcongr
        _ = 4 * ((2 : ℝ) ^ 2) ^ n := by rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
        _ = 4 * (4 : ℝ) ^ n := by norm_num
    calc (((n : ℝ) + 1) * ((n : ℝ) + 4)) / (m * Real.Gamma (a * ((n : ℝ) + 1) + 1))
        ≤ (4 * (4 : ℝ) ^ n) / (m * Real.Gamma (a * ((n : ℝ) + 1) + 1)) := by gcongr
      _ = (4 / m) * ((4 : ℝ) ^ n / Real.Gamma (a * ((n : ℝ) + 1) + 1)) := by ring
  let C_s : ℝ := (∑' n : ℕ, v n) + 1
  have hCs_pos : 0 < C_s := by
    have hts : 0 ≤ ∑' n : ℕ, v n := hv_sum.hasSum.nonneg hv_nonneg
    dsimp only [C_s]
    linarith
  refine ⟨C_s, hCs_pos, fun ρ hρ X hX ↦ ?_⟩
  have hX0 : 0 ≤ X := hX.1.le
  have hρ_mem : ρ ∈ Set.Ioo a 1 := ⟨by dsimp only [a]; linarith [hρ.1], hρ.2.trans_lt hρ₁1⟩
  let g : ℕ → ℝ → ℝ := fun n r ↦ (-X) ^ (n + 1) * (Real.Gamma (r * ((n : ℝ) + 1) + 1))⁻¹
  let g' : ℕ → ℝ → ℝ := fun n r ↦
    -((-X) ^ (n + 1) * ((n : ℝ) + 1) * Real.digamma (r * ((n : ℝ) + 1) + 1) /
      Real.Gamma (r * ((n : ℝ) + 1) + 1))
  have hg_deriv : ∀ n : ℕ, ∀ r ∈ Set.Ioo a 1, HasDerivAt (g n) (g' n r) r := by
    intro n r hr
    let z : ℝ := r * ((n : ℝ) + 1) + 1
    have hz1 : 1 < z := by
      dsimp only [z]; have := ha.trans hr.1; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hreg : ∀ k : ℕ, z ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hΓ_ne : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hdig : Real.digamma z = deriv Real.Gamma z / Real.Gamma z := by
      have h1 := Real.digamma_eq_deriv_log_Gamma hreg
      change Real.digamma z = deriv (fun w ↦ Real.log (Real.Gamma w)) z at h1
      rw [h1, deriv.log (Real.differentiableAt_Gamma hreg) hΓ_ne]
    have hΓ_deriv : HasDerivAt Real.Gamma (Real.Gamma z * Real.digamma z) z := by
      rw [hdig, mul_div_cancel₀ _ hΓ_ne]
      exact (Real.differentiableAt_Gamma hreg).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ((n : ℝ) + 1) + 1) ((n : ℝ) + 1) r := by
      simpa using ((hasDerivAt_id r).mul_const ((n : ℝ) + 1)).add_const 1
    dsimp only [z] at hΓ_deriv hΓ_ne
    have hcomp0 : HasDerivAt (Real.Gamma ∘ fun s : ℝ ↦ s * ((n : ℝ) + 1) + 1)
        (Real.Gamma z * Real.digamma z * ((n : ℝ) + 1)) r :=
      hΓ_deriv.comp r hlin
    have hcomp : HasDerivAt (fun s : ℝ ↦ (Real.Gamma (s * ((n : ℝ) + 1) + 1))⁻¹)
        (-(Real.Gamma z * Real.digamma z * ((n : ℝ) + 1)) / Real.Gamma z ^ 2) r :=
      hcomp0.inv hΓ_ne
    refine (hcomp.const_mul ((-X) ^ (n + 1))).congr_deriv ?_
    dsimp only [g', z]
    field_simp [hΓ_ne]
  have hg_bound : ∀ n : ℕ, ∀ r ∈ Set.Ioo a 1, ‖g' n r‖ ≤ X * v n := by
    intro n r hr
    let z : ℝ := r * ((n : ℝ) + 1) + 1
    have hz1 : 1 ≤ z := by
      dsimp only [z]; have := (ha.trans hr.1).le; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hz_pos : 0 < z := by linarith
    have hdig_abs : |Real.digamma z| ≤ (n : ℝ) + 4 := by
      have hup : Real.digamma z ≤ (n : ℝ) + 4 := by
        have h1 := (Real.digamma_le_log_le hz_pos).1
        have h2 := Real.log_le_sub_one_of_pos hz_pos
        have hz_le : z ≤ (n : ℝ) + 2 := by
          dsimp only [z]; nlinarith [hr.2.le, Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hlow : -((n : ℝ) + 4) ≤ Real.digamma z := by
        have h1 : Real.digamma 1 ≤ Real.digamma z :=
          Real.strictMonoOn_digamma_Ioi.monotoneOn (Set.mem_Ioi.mpr zero_lt_one)
            (Set.mem_Ioi.mpr hz_pos) hz1
        have h2 : -(1 : ℝ) < Real.digamma 1 := by
          rw [Real.digamma_one]; linarith [Real.eulerMascheroniConstant_lt_two_thirds]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact abs_le.mpr ⟨hlow, hup⟩
    have hX_pow : |(-X) ^ (n + 1)| ≤ X := by
      rw [abs_pow, abs_neg, abs_of_pos hX.1, pow_succ']
      calc X * X ^ n ≤ X * 1 ^ n := by gcongr; exact hX.2
        _ = X := by rw [one_pow, mul_one]
    have hy_ge1 : 1 ≤ a * ((n : ℝ) + 1) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hyz : a * ((n : ℝ) + 1) + 1 ≤ z := by
      dsimp only [z]; nlinarith [hr.1.le, Nat.cast_nonneg (α := ℝ) n]
    have hΓ_low : m * Real.Gamma (a * ((n : ℝ) + 1) + 1) ≤ Real.Gamma z := hm_bound hy_ge1 hyz
    have hden_pos : 0 < m * Real.Gamma (a * ((n : ℝ) + 1) + 1) :=
      mul_pos hm_pos (Real.Gamma_pos_of_pos (by positivity))
    dsimp only [g', v]
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      abs_of_pos (Real.Gamma_pos_of_pos hz_pos)]
    calc |(-X) ^ (n + 1)| * ((n : ℝ) + 1) * |Real.digamma z| / Real.Gamma z
        ≤ (X * ((n : ℝ) + 1) * ((n : ℝ) + 4)) / Real.Gamma z := by gcongr
      _ ≤ (X * ((n : ℝ) + 1) * ((n : ℝ) + 4)) / (m * Real.Gamma (a * ((n : ℝ) + 1) + 1)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hΓ_low
      _ = X * (((n : ℝ) + 1) * ((n : ℝ) + 4) / (m * Real.Gamma (a * ((n : ℝ) + 1) + 1))) := by ring
  have hg0 : Summable (fun n ↦ g n ρ) := by
    refine Summable.of_norm_bounded (hv_sum.mul_left X) fun n ↦ ?_
    have h1 := hg_bound n ρ hρ_mem
    dsimp only [g, g'] at h1 ⊢
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos
      (Real.Gamma_pos_of_pos (by have := ha.trans hρ_mem.1; positivity))]
    have hX_pow : |(-X) ^ (n + 1)| ≤ X := by
      rw [abs_pow, abs_neg, abs_of_pos hX.1, pow_succ']
      calc X * X ^ n ≤ X * 1 ^ n := by gcongr; exact hX.2
        _ = X := by rw [one_pow, mul_one]
    have hΓ_low : m * Real.Gamma (a * ((n : ℝ) + 1) + 1) ≤ Real.Gamma (ρ * ((n : ℝ) + 1) + 1) :=
      hm_bound (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        (by nlinarith [hρ_mem.1.le, Nat.cast_nonneg (α := ℝ) n])
    have hden_pos : 0 < m * Real.Gamma (a * ((n : ℝ) + 1) + 1) :=
      mul_pos hm_pos (Real.Gamma_pos_of_pos (by positivity))
    calc |(-X) ^ (n + 1)| * (Real.Gamma (ρ * ((n : ℝ) + 1) + 1))⁻¹
        = |(-X) ^ (n + 1)| / Real.Gamma (ρ * ((n : ℝ) + 1) + 1) := (div_eq_mul_inv _ _).symm
      _ ≤ X / (m * Real.Gamma (a * ((n : ℝ) + 1) + 1)) :=
          div_le_div₀ hX.1.le hX_pow hden_pos hΓ_low
      _ ≤ X * v n := by
          dsimp only [v]
          have hpoly1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 4) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          rw [div_eq_mul_inv, div_eq_mul_inv]
          calc X * (m * Real.Gamma (a * ((n : ℝ) + 1) + 1))⁻¹
              = X * (1 * (m * Real.Gamma (a * ((n : ℝ) + 1) + 1))⁻¹) := by ring
            _ ≤ X * (((n : ℝ) + 1) * ((n : ℝ) + 4) *
                (m * Real.Gamma (a * ((n : ℝ) + 1) + 1))⁻¹) := by gcongr
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected (hv_sum.mul_left X) isOpen_Ioo
    (convex_Ioo a 1).isPreconnected hg_deriv hg_bound hρ_mem hg0 (y := ρ) hρ_mem
  have hev_ml : (fun r : ℝ ↦ 1 + ∑' n : ℕ, g n r) =ᶠ[𝓝 ρ]
      (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) := by
    filter_upwards [Ioo_mem_nhds hρ_mem.1 hρ_mem.2] with r hr
    have hr0 : 0 < r := ha.trans hr.1
    have hsum_all := Real.hasSum_mittagLeffler hr0 1 (-X)
    rw [Real.mittagLefflerOne_def, ← hsum_all.tsum_eq,
      hsum_all.summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, Real.Gamma_one, inv_one, mul_one, g,
      Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  have hml_deriv : HasDerivAt (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) (∑' n : ℕ, g' n ρ) ρ :=
    (htsum_deriv.const_add 1).congr_of_eventuallyEq hev_ml.symm
  rw [hml_deriv.deriv]
  calc |∑' n : ℕ, g' n ρ| ≤ ∑' n : ℕ, ‖g' n ρ‖ := norm_tsum_le_tsum_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ hg_bound n ρ hρ_mem) (hv_sum.mul_left X))
    _ ≤ ∑' n : ℕ, X * v n := Summable.tsum_le_tsum (fun n ↦ hg_bound n ρ hρ_mem)
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ hg_bound n ρ hρ_mem) (hv_sum.mul_left X)) (hv_sum.mul_left X)
    _ = (∑' n : ℕ, v n) * X := by rw [tsum_mul_left, mul_comm]
    _ ≤ C_s * X := by dsimp only [C_s]; nlinarith [hX.1]

private lemma integrableOn_exp_neg_mul_rpow_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) (Set.Ioi 0) :=
  Real.GammaIntegral_convergent hs

private lemma exists_upper_bound_num_large {ρ₀ ρ₁ : ℝ}
    (hρ₀0 : 0 < ρ₀) (hρ₀₁ : ρ₀ ≤ ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ C_l > 0, ∀ ρ ∈ Set.Icc ρ₀ ρ₁, ∀ X : ℝ, 1 ≤ X →
      |deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ| ≤ C_l * (1 / X) := by
  let a : ℝ := ρ₀ / 2
  let b : ℝ := (ρ₁ + 1) / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith
  have hb0 : 0 < b := ha.trans hab
  have hb1 : b < 1 := by dsimp only [b]; linarith
  let c_cos : ℝ := max |Real.cos (Real.pi * a)| |Real.cos (Real.pi * b)|
  have hc_lt1 : c_cos < 1 := by
    have ha_mem : Real.pi * a ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le (by linarith)⟩
    have hb_mem : Real.pi * b ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le hb1.le⟩
    have hcos_a1 : Real.cos (Real.pi * a) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ha_mem (by positivity)
    have hcos_a2 : -1 < Real.cos (Real.pi * a) := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ha_mem ⟨Real.pi_pos.le, le_rfl⟩
        (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
    have hcos_b1 : Real.cos (Real.pi * b) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hb_mem (by positivity)
    have hcos_b2 : -1 < Real.cos (Real.pi * b) := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos hb_mem ⟨Real.pi_pos.le, le_rfl⟩
        (mul_lt_of_lt_one_right Real.pi_pos hb1)
    exact max_lt (abs_lt.mpr ⟨hcos_a2, hcos_a1⟩) (abs_lt.mpr ⟨hcos_b2, hcos_b1⟩)
  let δ : ℝ := 1 - c_cos
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let g_dom : ℝ → ℝ := fun u ↦
    ((2 / a) * (Real.exp (-u) * u ^ ((a / 2) - 1)) + Real.exp (-u) * u ^ (a - 1)) +
      (Real.exp (-u) * u ^ ((b + 1) - 1) + Real.exp (-u) * u ^ (b - 1))
  have hg_int : IntegrableOn g_dom (Set.Ioi 0) :=
    (((integrableOn_exp_neg_mul_rpow_Ioi (by positivity : 0 < a / 2)).const_mul (2 / a)).add
      (integrableOn_exp_neg_mul_rpow_Ioi ha)).add
      ((integrableOn_exp_neg_mul_rpow_Ioi (by positivity : 0 < b + 1)).add
        (integrableOn_exp_neg_mul_rpow_Ioi hb0))
  let K_dom : ℝ := δ⁻¹ * (1 + 3 * δ⁻¹ + Real.pi * δ⁻¹)
  let C_int : ℝ := ∫ u in Set.Ioi (0 : ℝ), K_dom * g_dom u
  have hC_int_nonneg : 0 ≤ C_int := by
    refine integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu0 : 0 < u := hu
    have hg0 : 0 ≤ g_dom u := by dsimp only [g_dom]; positivity
    exact mul_nonneg (by positivity) hg0
  let C_l : ℝ := (1 / Real.pi) * C_int + C_int + 1
  refine ⟨C_l, by dsimp only [C_l]; positivity, fun ρ hρ X hX1 ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hρ_mem : ρ ∈ Set.Ioo a b :=
    ⟨by dsimp only [a]; linarith [hρ.1], by dsimp only [b]; linarith [hρ.2]⟩
  let D : ℝ → ℝ → ℝ := fun α u ↦ u ^ (2 * α) + 2 * u ^ α * X * Real.cos (Real.pi * α) + X ^ 2
  let D' : ℝ → ℝ → ℝ := fun α u ↦
    2 * u ^ (2 * α) * Real.log u +
      2 * (u ^ α * Real.log u * X * Real.cos (Real.pi * α) +
        u ^ α * X * (-Real.pi * Real.sin (Real.pi * α)))
  let F : ℝ → ℝ → ℝ := fun α u ↦ X * u ^ (α - 1) * Real.exp (-u) / D α u
  let F' : ℝ → ℝ → ℝ := fun α u ↦
    (X * (u ^ (α - 1) * Real.log u) * Real.exp (-u) * D α u -
      X * u ^ (α - 1) * Real.exp (-u) * D' α u) / D α u ^ 2
  have hcos_bound : ∀ α ∈ Set.Ioo a b, |Real.cos (Real.pi * α)| ≤ c_cos := by
    intro α hα
    have hα0 : 0 < α := ha.trans hα.1
    have hα1 : α ≤ 1 := (hα.2.trans hb1).le
    have h1 : Real.cos (Real.pi * b) ≤ Real.cos (Real.pi * α) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le hα1⟩
        ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le hb1.le⟩
        (mul_le_mul_of_nonneg_left hα.2.le Real.pi_pos.le)
    have h2 : Real.cos (Real.pi * α) ≤ Real.cos (Real.pi * a) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le (by linarith)⟩
        ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le hα1⟩
        (mul_le_mul_of_nonneg_left hα.1.le Real.pi_pos.le)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · calc -c_cos ≤ -|Real.cos (Real.pi * b)| := neg_le_neg (le_max_right _ _)
        _ ≤ Real.cos (Real.pi * b) := neg_abs_le _
        _ ≤ Real.cos (Real.pi * α) := h1
    · calc Real.cos (Real.pi * α) ≤ Real.cos (Real.pi * a) := h2
        _ ≤ |Real.cos (Real.pi * a)| := le_abs_self _
        _ ≤ c_cos := le_max_left _ _
  have hD_lower : ∀ α ∈ Set.Ioo a b, ∀ u > 0, δ * (u ^ (2 * α) + X ^ 2) ≤ D α u := by
    intro α hα u hu
    have hc := hcos_bound α hα
    have hamgm : 2 * u ^ α * X ≤ u ^ (2 * α) + X ^ 2 := by
      have hsq : 0 ≤ (u ^ α - X) ^ 2 := sq_nonneg _
      have h2a : u ^ (2 * α) = (u ^ α) ^ 2 := by
        rw [← Real.rpow_natCast (u ^ α) 2, ← Real.rpow_mul hu.le, Nat.cast_ofNat, mul_comm α 2]
      nlinarith
    have hcross : -(c_cos * (u ^ (2 * α) + X ^ 2)) ≤ 2 * u ^ α * X * Real.cos (Real.pi * α) := by
      have h1 : -(c_cos * (2 * u ^ α * X)) ≤ 2 * u ^ α * X * Real.cos (Real.pi * α) := by
        nlinarith [(abs_le.mp hc).1, show 0 ≤ 2 * u ^ α * X by positivity]
      nlinarith [show 0 ≤ c_cos by exact (abs_nonneg _).trans (le_max_left _ _)]
    dsimp only [D, δ]
    linarith
  have hD_pos : ∀ α ∈ Set.Ioo a b, ∀ u > 0, 0 < D α u := fun α hα u hu ↦
    lt_of_lt_of_le (by positivity) (hD_lower α hα u hu)
  have hD_ge_X2 : ∀ α ∈ Set.Ioo a b, ∀ u > 0, δ * X ^ 2 ≤ D α u := fun α hα u hu ↦
    (le_add_of_nonneg_left (by positivity : 0 ≤ δ * u ^ (2 * α))).trans
      (by linarith [hD_lower α hα u hu])
  have hdom_u : ∀ α ∈ Set.Ioo a b, ∀ u > 0,
      u ^ (α - 1) * (|Real.log u| + 1) * Real.exp (-u) ≤ g_dom u := by
    intro α hα u hu
    rcases le_or_gt u 1 with hu1 | hu1
    · have hpow : u ^ (α - 1) ≤ u ^ (a - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith [hα.1])
      have hlog : |Real.log u| ≤ (2 / a) * u ^ (-(a / 2)) := by
        rw [abs_of_nonpos (Real.log_nonpos hu.le hu1)]
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-(a / 2)))
        rw [Real.log_rpow hu] at h1
        have h2 : -(a / 2) * Real.log u ≤ u ^ (-(a / 2)) := by linarith
        calc -Real.log u = (2 / a) * (-(a / 2) * Real.log u) := by field_simp [ha.ne']
          _ ≤ (2 / a) * u ^ (-(a / 2)) := by gcongr
      have hmul_pow : u ^ (a - 1) * u ^ (-(a / 2)) = u ^ ((a / 2) - 1) := by
        rw [← Real.rpow_add hu]; congr 1; ring
      dsimp only [g_dom]
      calc u ^ (α - 1) * (|Real.log u| + 1) * Real.exp (-u)
          ≤ u ^ (a - 1) * ((2 / a) * u ^ (-(a / 2)) + 1) * Real.exp (-u) := by gcongr
        _ = (2 / a) * (Real.exp (-u) * (u ^ (a - 1) * u ^ (-(a / 2)))) +
              Real.exp (-u) * u ^ (a - 1) := by ring
        _ = (2 / a) * (Real.exp (-u) * u ^ ((a / 2) - 1)) + Real.exp (-u) * u ^ (a - 1) := by
              rw [hmul_pow]
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hpow : u ^ (α - 1) ≤ u ^ (b - 1) :=
        Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith [hα.2])
      have hlog : |Real.log u| ≤ u := by
        rw [abs_of_pos (Real.log_pos hu1)]
        linarith [Real.log_le_sub_one_of_pos hu]
      have hmul_pow : u ^ (b - 1) * u = u ^ ((b + 1) - 1) := by
        calc u ^ (b - 1) * u = u ^ (b - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = u ^ ((b - 1) + 1) := (Real.rpow_add hu (b - 1) 1).symm
          _ = u ^ ((b + 1) - 1) := by congr 1; ring
      dsimp only [g_dom]
      calc u ^ (α - 1) * (|Real.log u| + 1) * Real.exp (-u)
          ≤ u ^ (b - 1) * (u + 1) * Real.exp (-u) := by gcongr
        _ = Real.exp (-u) * (u ^ (b - 1) * u) + Real.exp (-u) * u ^ (b - 1) := by ring
        _ = Real.exp (-u) * u ^ ((b + 1) - 1) + Real.exp (-u) * u ^ (b - 1) := by rw [hmul_pow]
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hD_contOn : ∀ α ∈ Set.Ioo a b, ContinuousOn (D α) (Set.Ioi 0) := fun α _ u hu ↦ by
    have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have hp1 : ContinuousAt (fun x : ℝ ↦ x ^ (2 * α)) u := continuousAt_id.rpow_const (Or.inl hu0)
    have hp2 : ContinuousAt (fun x : ℝ ↦ x ^ α) u := continuousAt_id.rpow_const (Or.inl hu0)
    have hD_eq : D α =
        fun x : ℝ ↦ x ^ (2 * α) + x ^ α * (2 * X * Real.cos (Real.pi * α)) + X ^ 2 := by
      ext x; dsimp only [D]; ring
    rw [hD_eq]
    exact ((hp1.add (hp2.mul continuousAt_const)).add continuousAt_const).continuousWithinAt
  have hF_contOn : ∀ α ∈ Set.Ioo a b, ContinuousOn (F α) (Set.Ioi 0) := fun α hα u hu ↦ by
    have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have hp : ContinuousAt (fun x : ℝ ↦ x ^ (α - 1)) u := continuousAt_id.rpow_const (Or.inl hu0)
    have hnum : ContinuousAt (fun x : ℝ ↦ X * x ^ (α - 1) * Real.exp (-x)) u :=
      ((continuousAt_const.mul hp).mul (Real.continuous_exp.comp continuous_neg).continuousAt)
    exact (hnum.div ((hD_contOn α hα u hu).continuousAt (Ioi_mem_nhds hu))
      (hD_pos α hα u hu).ne').continuousWithinAt
  have hF_int : ∀ α ∈ Set.Ioo a b, IntegrableOn (F α) (Set.Ioi 0) := by
    intro α hα
    refine (hg_int.const_mul (X / (δ * X ^ 2))).mono'
      ((hF_contOn α hα).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu0 : 0 < u := hu
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hD_pos α hα u hu0),
      abs_of_pos (by positivity : 0 < X * u ^ (α - 1) * Real.exp (-u))]
    calc X * u ^ (α - 1) * Real.exp (-u) / D α u
        ≤ X * (u ^ (α - 1) * (|Real.log u| + 1) * Real.exp (-u)) / (δ * X ^ 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (hD_ge_X2 α hα u hu0)
          nlinarith [abs_nonneg (Real.log u),
            show 0 ≤ X * u ^ (α - 1) * Real.exp (-u) by positivity]
      _ ≤ X * g_dom u / (δ * X ^ 2) := by gcongr; exact hdom_u α hα u hu0
      _ = (X / (δ * X ^ 2)) * g_dom u := by ring
  have hF'_bound : ∀ u > 0, ∀ α ∈ Set.Ioo a b, ‖F' α u‖ ≤ (1 / X) * (K_dom * g_dom u) := by
    intro u hu α hα
    have hD_l := hD_lower α hα u hu
    have hDp := hD_pos α hα u hu
    have hDX2 := hD_ge_X2 α hα u hu
    have hu2a_le : u ^ (2 * α) ≤ δ⁻¹ * D α u := by
      rw [inv_mul_eq_div, le_div_iff₀' hδ]; linarith [show 0 ≤ δ * X ^ 2 by positivity]
    have huaX_le : 2 * u ^ α * X ≤ δ⁻¹ * D α u := by
      have hamgm : 2 * u ^ α * X ≤ u ^ (2 * α) + X ^ 2 := by
        have hsq : 0 ≤ (u ^ α - X) ^ 2 := sq_nonneg _
        have h2a : u ^ (2 * α) = (u ^ α) ^ 2 := by
          rw [← Real.rpow_natCast (u ^ α) 2, ← Real.rpow_mul hu.le, Nat.cast_ofNat, mul_comm α 2]
        nlinarith
      rw [inv_mul_eq_div, le_div_iff₀' hδ]
      nlinarith
    have hD'_abs : |D' α u| ≤ (3 * |Real.log u| + Real.pi) * δ⁻¹ * D α u := by
      dsimp only [D']
      have h1 : |2 * u ^ (2 * α) * Real.log u| ≤ 2 * |Real.log u| * (δ⁻¹ * D α u) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (by positivity)]
        calc 2 * u ^ (2 * α) * |Real.log u| = 2 * |Real.log u| * u ^ (2 * α) := by ring
          _ ≤ 2 * |Real.log u| * (δ⁻¹ * D α u) := by gcongr
      have h2 : |2 * (u ^ α * Real.log u * X * Real.cos (Real.pi * α) +
          u ^ α * X * (-Real.pi * Real.sin (Real.pi * α)))| ≤
          (|Real.log u| + Real.pi) * (δ⁻¹ * D α u) := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        have ht1 : |u ^ α * Real.log u * X * Real.cos (Real.pi * α)| ≤
            u ^ α * X * |Real.log u| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hX0]
          calc u ^ α * |Real.log u| * X * |Real.cos (Real.pi * α)|
              ≤ u ^ α * |Real.log u| * X * 1 := by gcongr; exact Real.abs_cos_le_one _
            _ = u ^ α * X * |Real.log u| := by ring
        have ht2 : |u ^ α * X * (-Real.pi * Real.sin (Real.pi * α))| ≤
            u ^ α * X * Real.pi := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos hX0,
            abs_of_pos Real.pi_pos]
          calc u ^ α * X * (Real.pi * |Real.sin (Real.pi * α)|)
              ≤ u ^ α * X * (Real.pi * 1) := by gcongr; exact Real.abs_sin_le_one _
            _ = u ^ α * X * Real.pi := by ring
        calc 2 * |u ^ α * Real.log u * X * Real.cos (Real.pi * α) +
              u ^ α * X * (-Real.pi * Real.sin (Real.pi * α))|
            ≤ 2 * (u ^ α * X * |Real.log u| + u ^ α * X * Real.pi) := by
              gcongr; exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
          _ = (|Real.log u| + Real.pi) * (2 * u ^ α * X) := by ring
          _ ≤ (|Real.log u| + Real.pi) * (δ⁻¹ * D α u) := by gcongr
      calc |D' α u| ≤ |2 * u ^ (2 * α) * Real.log u| +
            |2 * (u ^ α * Real.log u * X * Real.cos (Real.pi * α) +
              u ^ α * X * (-Real.pi * Real.sin (Real.pi * α)))| := abs_add_le _ _
        _ ≤ 2 * |Real.log u| * (δ⁻¹ * D α u) + (|Real.log u| + Real.pi) * (δ⁻¹ * D α u) :=
            add_le_add h1 h2
        _ = (3 * |Real.log u| + Real.pi) * δ⁻¹ * D α u := by ring
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hDp]
    have hnum_abs : |X * (u ^ (α - 1) * Real.log u) * Real.exp (-u) * D α u -
        X * u ^ (α - 1) * Real.exp (-u) * D' α u| ≤
        X * u ^ (α - 1) * Real.exp (-u) * D α u *
          (|Real.log u| + (3 * |Real.log u| + Real.pi) * δ⁻¹) := by
      have ha1 : |X * (u ^ (α - 1) * Real.log u) * Real.exp (-u) * D α u| =
          X * u ^ (α - 1) * Real.exp (-u) * D α u * |Real.log u| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hX0,
          abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _), abs_of_pos hDp]
        ring
      have ha2 : |X * u ^ (α - 1) * Real.exp (-u) * D' α u| ≤
          X * u ^ (α - 1) * Real.exp (-u) * ((3 * |Real.log u| + Real.pi) * δ⁻¹ * D α u) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hX0,
          abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
        gcongr
      calc |X * (u ^ (α - 1) * Real.log u) * Real.exp (-u) * D α u -
            X * u ^ (α - 1) * Real.exp (-u) * D' α u|
          ≤ |X * (u ^ (α - 1) * Real.log u) * Real.exp (-u) * D α u| +
            |X * u ^ (α - 1) * Real.exp (-u) * D' α u| := abs_sub _ _
        _ ≤ X * u ^ (α - 1) * Real.exp (-u) * D α u * |Real.log u| +
            X * u ^ (α - 1) * Real.exp (-u) * ((3 * |Real.log u| + Real.pi) * δ⁻¹ * D α u) :=
            add_le_add ha1.le ha2
        _ = X * u ^ (α - 1) * Real.exp (-u) * D α u *
            (|Real.log u| + (3 * |Real.log u| + Real.pi) * δ⁻¹) := by ring
    have hcoeff : |Real.log u| + (3 * |Real.log u| + Real.pi) * δ⁻¹ ≤
        (1 + 3 * δ⁻¹ + Real.pi * δ⁻¹) * (|Real.log u| + 1) := by
      have hexp : (1 + 3 * δ⁻¹ + Real.pi * δ⁻¹) * (|Real.log u| + 1) =
          |Real.log u| + (3 * |Real.log u| + Real.pi) * δ⁻¹ +
            (1 + 3 * δ⁻¹ + Real.pi * δ⁻¹ * |Real.log u|) := by ring
      have hpos_rem : 0 ≤ 1 + 3 * δ⁻¹ + Real.pi * δ⁻¹ * |Real.log u| := by positivity
      linarith
    calc |X * (u ^ (α - 1) * Real.log u) * Real.exp (-u) * D α u -
          X * u ^ (α - 1) * Real.exp (-u) * D' α u| / D α u ^ 2
        ≤ (X * u ^ (α - 1) * Real.exp (-u) * D α u *
            (|Real.log u| + (3 * |Real.log u| + Real.pi) * δ⁻¹)) / D α u ^ 2 :=
          div_le_div_of_nonneg_right hnum_abs (sq_nonneg _)
      _ = (X * (u ^ (α - 1) * Real.exp (-u) *
            (|Real.log u| + (3 * |Real.log u| + Real.pi) * δ⁻¹))) / D α u := by
          rw [sq]; field_simp [hDp.ne']
      _ ≤ (X * (u ^ (α - 1) * Real.exp (-u) *
            ((1 + 3 * δ⁻¹ + Real.pi * δ⁻¹) * (|Real.log u| + 1)))) / (δ * X ^ 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hDX2
          gcongr
      _ = (1 / X) * (K_dom * (u ^ (α - 1) * (|Real.log u| + 1) * Real.exp (-u))) := by
          dsimp only [K_dom]; field_simp [hX0.ne', hδ.ne']
      _ ≤ (1 / X) * (K_dom * g_dom u) := by gcongr; exact hdom_u α hα u hu
  have hF_diff : ∀ u > 0, ∀ α ∈ Set.Ioo a b, HasDerivAt (fun r ↦ F r u) (F' α u) α := by
    intro u hu α hα
    have hDp := hD_pos α hα u hu
    have h1 : HasDerivAt (fun r ↦ u ^ (r - 1)) (u ^ (α - 1) * Real.log u) α := by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - 1) 1 α := (hasDerivAt_id α).sub_const 1
      convert (hsub.const_rpow hu) using 1
      simp [mul_comm]
    have h2 : HasDerivAt (fun r ↦ u ^ (2 * r)) (2 * u ^ (2 * α) * Real.log u) α := by
      have hmul2 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 α := by
        simpa using (hasDerivAt_id α).const_mul 2
      convert (hmul2.const_rpow hu) using 1
      ring
    have h3 : HasDerivAt (fun r ↦ u ^ r) (u ^ α * Real.log u) α := by
      simpa [id_eq, mul_one, mul_comm] using (hasDerivAt_id α).const_mul 1 |>.const_rpow hu
    have h4 : HasDerivAt (fun r ↦ Real.cos (Real.pi * r))
        (-Real.pi * Real.sin (Real.pi * α)) α := by
      have hmulpi : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi α := by
        simpa using (hasDerivAt_id α).const_mul Real.pi
      exact ((Real.hasDerivAt_cos (Real.pi * α)).comp α hmulpi).congr_deriv (by ring)
    have hD_deriv : HasDerivAt (fun r ↦ D r u) (D' α u) α := by
      have hc := ((h3.mul_const X).mul h4).const_mul 2
      convert (h2.add hc).add_const (X ^ 2) using 1
      ext r; simp only [Pi.add_apply, Pi.mul_apply]; dsimp only [D]; ring
    have hnum_deriv : HasDerivAt (fun r ↦ X * u ^ (r - 1) * Real.exp (-u))
        (X * (u ^ (α - 1) * Real.log u) * Real.exp (-u)) α :=
      (h1.const_mul X).mul_const (Real.exp (-u))
    exact hnum_deriv.div hD_deriv hDp.ne'
  have hF'_contOn : ContinuousOn (F' ρ) (Set.Ioi 0) := fun u hu ↦ by
    have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have hlog : ContinuousAt Real.log u := Real.continuousAt_log hu0
    have hexp : ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) u :=
      (Real.continuous_exp.comp continuous_neg).continuousAt
    have hD_at : ContinuousAt (D ρ) u :=
      ((hD_contOn ρ hρ_mem u hu).continuousAt (Ioi_mem_nhds hu))
    have hD'_at : ContinuousAt (D' ρ) u :=
      (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hu0))).mul hlog).add
        (continuousAt_const.mul
          (((((continuousAt_id.rpow_const (Or.inl hu0)).mul hlog).mul continuousAt_const).mul
            continuousAt_const).add
            (((continuousAt_id.rpow_const (Or.inl hu0)).mul continuousAt_const).mul
              continuousAt_const))))
    have hnum_at : ContinuousAt (fun x : ℝ ↦
        X * (x ^ (ρ - 1) * Real.log x) * Real.exp (-x) * D ρ x -
          X * x ^ (ρ - 1) * Real.exp (-x) * D' ρ x) u :=
      ((((continuousAt_const.mul ((continuousAt_id.rpow_const (Or.inl hu0)).mul hlog)).mul
        hexp).mul hD_at).sub
        (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hu0))).mul hexp).mul hD'_at))
    exact (hnum_at.div (hD_at.pow 2) (pow_ne_zero 2 (hD_pos ρ hρ_mem u hu).ne')).continuousWithinAt
  obtain ⟨_, hI_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hρ_mem.1 hρ_mem.2)
    (Filter.Eventually.mono (Ioo_mem_nhds hρ_mem.1 hρ_mem.2) fun α hα ↦
      (hF_contOn α hα).aestronglyMeasurable measurableSet_Ioi)
    (hF_int ρ hρ_mem)
    (hF'_contOn.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu α hα ↦ hF'_bound u hu α hα)
    ((hg_int.const_mul K_dom).const_mul (1 / X))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu α hα ↦ hF_diff u hu α hα)
  have hsin_deriv : HasDerivAt (fun α : ℝ ↦ Real.sin (Real.pi * α) / Real.pi)
      (Real.cos (Real.pi * ρ)) ρ := by
    have hmulpi : HasDerivAt (fun α : ℝ ↦ Real.pi * α) Real.pi ρ := by
      simpa using (hasDerivAt_id ρ).const_mul Real.pi
    exact (((Real.hasDerivAt_sin (Real.pi * ρ)).comp ρ hmulpi).div_const Real.pi).congr_deriv
      (by field_simp [Real.pi_pos.ne'])
  have hprod_deriv := hsin_deriv.mul hI_deriv
  have hev_ml : (fun α : ℝ ↦ (Real.sin (Real.pi * α) / Real.pi) *
      ∫ u in Set.Ioi (0 : ℝ), F α u) =ᶠ[𝓝 ρ]
      (fun α : ℝ ↦ Real.mittagLefflerOne α (-X)) := by
    filter_upwards [Ioo_mem_nhds hρ_mem.1 hρ_mem.2] with α hα
    exact (Real.mittagLefflerOne_neg_eq_branchCutIntegral (ha.trans hα.1)
      (hα.2.trans hb1) hX0).symm
  have hml_deriv := hprod_deriv.congr_of_eventuallyEq hev_ml.symm
  rw [hml_deriv.deriv]
  have hI_abs : |∫ u in Set.Ioi (0 : ℝ), F ρ u| ≤ (1 / X) * C_int := by
    have hδ_le_K : δ⁻¹ ≤ K_dom := by
      dsimp only [K_dom]
      have hpos_terms : 0 < 3 * δ⁻¹ + Real.pi * δ⁻¹ := by positivity
      have h1 : 1 ≤ 1 + 3 * δ⁻¹ + Real.pi * δ⁻¹ := by linarith
      nlinarith [inv_pos.mpr hδ]
    calc |∫ u in Set.Ioi (0 : ℝ), F ρ u|
        = ‖∫ u in Set.Ioi (0 : ℝ), F ρ u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), ‖F ρ u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), (1 / X) * (K_dom * g_dom u) := by
          refine integral_mono_of_nonneg
            (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
            ((hg_int.const_mul K_dom).const_mul (1 / X))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
          have hu0 : 0 < u := hu
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (hD_pos ρ hρ_mem u hu0),
            abs_of_pos (by positivity : 0 < X * u ^ (ρ - 1) * Real.exp (-u))]
          have hg0 : 0 ≤ g_dom u := by dsimp only [g_dom]; positivity
          calc X * u ^ (ρ - 1) * Real.exp (-u) / D ρ u
              ≤ X * (u ^ (ρ - 1) * (|Real.log u| + 1) * Real.exp (-u)) / (δ * X ^ 2) := by
                refine div_le_div₀ (by positivity) ?_ (by positivity) (hD_ge_X2 ρ hρ_mem u hu0)
                nlinarith [abs_nonneg (Real.log u),
                  show 0 ≤ X * u ^ (ρ - 1) * Real.exp (-u) by positivity]
            _ ≤ X * g_dom u / (δ * X ^ 2) := by gcongr; exact hdom_u ρ hρ_mem u hu0
            _ = (1 / X) * (δ⁻¹ * g_dom u) := by field_simp [hX0.ne', hδ.ne']
            _ ≤ (1 / X) * (K_dom * g_dom u) := by gcongr
      _ = (1 / X) * C_int := integral_const_mul _ _
  have hI'_abs : |∫ u in Set.Ioi (0 : ℝ), F' ρ u| ≤ (1 / X) * C_int := by
    calc |∫ u in Set.Ioi (0 : ℝ), F' ρ u|
        = ‖∫ u in Set.Ioi (0 : ℝ), F' ρ u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), ‖F' ρ u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), (1 / X) * (K_dom * g_dom u) :=
          integral_mono_of_nonneg
            (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
            ((hg_int.const_mul K_dom).const_mul (1 / X))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hF'_bound u hu ρ hρ_mem)
      _ = (1 / X) * C_int := integral_const_mul _ _
  have h1 : |Real.cos (Real.pi * ρ) * ∫ u in Set.Ioi (0 : ℝ), F ρ u| ≤ (1 / X) * C_int := by
    rw [abs_mul]
    calc |Real.cos (Real.pi * ρ)| * |∫ u in Set.Ioi (0 : ℝ), F ρ u|
        ≤ 1 * ((1 / X) * C_int) :=
          mul_le_mul (Real.abs_cos_le_one _) hI_abs (abs_nonneg _) zero_le_one
      _ = (1 / X) * C_int := one_mul _
  have h2 : |(Real.sin (Real.pi * ρ) / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), F' ρ u| ≤
      (1 / Real.pi) * ((1 / X) * C_int) := by
    rw [abs_mul, abs_div, abs_of_pos Real.pi_pos]
    exact mul_le_mul (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) Real.pi_pos.le)
      hI'_abs (abs_nonneg _) (by positivity)
  have h1inv : 0 < 1 / X := by positivity
  refine (abs_add_le _ _).trans ?_
  calc |Real.cos (Real.pi * ρ) * ∫ u in Set.Ioi (0 : ℝ), F ρ u| +
          |(Real.sin (Real.pi * ρ) / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), F' ρ u|
      ≤ (1 / X) * C_int + (1 / Real.pi) * ((1 / X) * C_int) := add_le_add h1 h2
    _ = ((1 / Real.pi) * C_int + C_int) * (1 / X) := by ring
    _ ≤ C_l * (1 / X) := mul_le_mul_of_nonneg_right (by dsimp only [C_l]; linarith) h1inv.le

/-- Uniform bound on the normalized logarithmic $\rho$-derivative
$\left|\frac{\partial_\rho E_\rho(-X)}{X \partial_X E_\rho(-X)}\right| \le M$ across all
$\rho \in [\rho_0, \rho_1]$ and all $X > 0$. -/
lemma exists_bound_rho_div_mul_arg_deriv {ρ₀ ρ₁ : ℝ}
    (hρ₀0 : 0 < ρ₀) (hρ₀₁ : ρ₀ ≤ ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ M > 0, ∀ ρ ∈ Set.Icc ρ₀ ρ₁, ∀ X > 0,
      |deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ /
        (X * (-(1 / ρ) * Real.mittagLeffler ρ ρ (-X)))| ≤ M := by
  obtain ⟨c₁, hc₁, hden_s⟩ := exists_lower_bound_den_small hρ₀0 hρ₀₁ hρ₁1
  obtain ⟨c₂, hc₂, hden_l⟩ := exists_lower_bound_den_large hρ₀0 hρ₀₁ hρ₁1
  obtain ⟨C_s, hCs, hnum_s⟩ := exists_upper_bound_num_small hρ₀0 hρ₀₁ hρ₁1
  obtain ⟨C_l, hCl, hnum_l⟩ := exists_upper_bound_num_large hρ₀0 hρ₀₁ hρ₁1
  let M : ℝ := max (C_s / c₁) (C_l / c₂)
  refine ⟨M, lt_of_lt_of_le (div_pos hCs hc₁) (le_max_left _ _), fun ρ hρ X hX ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ₀0.trans_le hρ.1
  have hρ1 : ρ ≤ 1 := (hρ.2.trans_lt hρ₁1).le
  have hml : 0 < Real.mittagLeffler ρ ρ (-X) := Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl hX.le
  have habs_den : |X * (-(1 / ρ) * Real.mittagLeffler ρ ρ (-X))| =
      X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-X)) := by
    have heq : X * (-(1 / ρ) * Real.mittagLeffler ρ ρ (-X)) =
        -(X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-X))) := by ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
  rw [abs_div, habs_den]
  rcases le_or_gt X 1 with hX1 | hX1
  · have hn := hnum_s ρ hρ X ⟨hX, hX1⟩
    have hd := hden_s ρ hρ X ⟨hX, hX1⟩
    calc |deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ| /
          (X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-X)))
        ≤ (C_s * X) / (c₁ * X) := div_le_div₀ (by positivity) hn (by positivity) hd
      _ = C_s / c₁ := mul_div_mul_right C_s c₁ hX.ne'
      _ ≤ M := le_max_left _ _
  · have hn := hnum_l ρ hρ X hX1.le
    have hd := hden_l ρ hρ X hX1.le
    calc |deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ| /
          (X * ((1 / ρ) * Real.mittagLeffler ρ ρ (-X)))
        ≤ (C_l * (1 / X)) / (c₂ * (1 / X)) := div_le_div₀ (by positivity) hn (by positivity) hd
      _ = C_l / c₂ := mul_div_mul_right C_l c₂ (one_div_ne_zero hX.ne')
      _ ≤ M := le_max_right _ _

/-- **Strict Jacobian positivity for $\lambda_1 > 1$ (Eq. (5.3), `main.tex:651-653`)**:
there exists $c_0 > 1$ depending only on $(\rho_0, \rho_1)$ such that for all $t_1 > 0$,
$t_0 \ge c_0 t_1$, $\rho \in [\rho_0, \rho_1]$, and $\sigma \in \mathbb{R}$,
$\mathbb{D}(\rho, \sigma) > 0$. -/
theorem inverseJacobianDet_pos_of_gt_one {ρ₀ ρ₁ : ℝ}
    (hρ₀0 : 0 < ρ₀) (hρ₀₁ : ρ₀ ≤ ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ c₀ > 1, ∀ {lam t₀ t₁ ρ σ : ℝ},
      1 < lam → 0 < t₁ → c₀ * t₁ ≤ t₀ → ρ ∈ Set.Icc ρ₀ ρ₁ →
      0 < inverseJacobianDet lam t₀ t₁ ρ σ := by
  obtain ⟨M, hM, hbound⟩ := exists_bound_rho_div_mul_arg_deriv hρ₀0 hρ₀₁ hρ₁1
  refine ⟨Real.exp (2 * M + 1), Real.one_lt_exp_iff.mpr (by linarith), ?_⟩
  intro lam t₀ t₁ ρ σ hlam ht₁ ht₀_ge hρ
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hc₀_pos : 0 < Real.exp (2 * M + 1) := Real.exp_pos _
  have ht₀ : 0 < t₀ := lt_of_lt_of_le (mul_pos hc₀_pos ht₁) ht₀_ge
  have hρ0 : 0 < ρ := hρ₀0.trans_le hρ.1
  have hρ1 : ρ ≤ 1 := (hρ.2.trans_lt hρ₁1).le
  rw [inverseJacobianDet_eq_chain_factor hlam0 ht₀ ht₁ hρ0 hρ1]
  dsimp only
  set u : ℝ := lam ^ σ * t₀ ^ ρ
  set v : ℝ := lam ^ σ * t₁ ^ ρ
  set Φρ : ℝ → ℝ := fun X ↦ deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ
  set ΦX : ℝ → ℝ := fun X ↦ -(1 / ρ) * Real.mittagLeffler ρ ρ (-X)
  have hu : 0 < u := mul_pos (Real.rpow_pos_of_pos hlam0 σ) (Real.rpow_pos_of_pos ht₀ ρ)
  have hv : 0 < v := mul_pos (Real.rpow_pos_of_pos hlam0 σ) (Real.rpow_pos_of_pos ht₁ ρ)
  have hΦXu_neg : ΦX u < 0 := by
    dsimp only [ΦX]
    have hpos : 0 < Real.mittagLeffler ρ ρ (-u) := Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl hu.le
    have : 0 < (1 / ρ) * Real.mittagLeffler ρ ρ (-u) := by positivity
    linarith
  have hΦXv_neg : ΦX v < 0 := by
    dsimp only [ΦX]
    have hpos : 0 < Real.mittagLeffler ρ ρ (-v) := Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl hv.le
    have : 0 < (1 / ρ) * Real.mittagLeffler ρ ρ (-v) := by positivity
    linarith
  have hbu : |Φρ u / (u * ΦX u)| ≤ M := hbound ρ hρ u hu
  have hbv : |Φρ v / (v * ΦX v)| ≤ M := hbound ρ hρ v hv
  have hlog_sep : 2 * M + 1 ≤ Real.log t₀ - Real.log t₁ := by
    have h1 : Real.log (Real.exp (2 * M + 1) * t₁) ≤ Real.log t₀ :=
      Real.log_le_log (by positivity) ht₀_ge
    rw [Real.log_mul hc₀_pos.ne' ht₁.ne', Real.log_exp] at h1
    linarith
  have hinner : 0 < (Real.log t₀ - Real.log t₁) + Φρ u / (u * ΦX u) - Φρ v / (v * ΦX v) := by
    linarith [(abs_le.mp hbu).1, (abs_le.mp hbv).2]
  have hlog_lam : 0 < Real.log lam := Real.log_pos hlam
  have hprod_pos : 0 < Real.log lam * u * v * ΦX u * ΦX v := by
    have h1 : 0 < Real.log lam * u * v := by positivity
    have h2 : 0 < (-ΦX u) * (-ΦX v) := mul_pos (neg_pos.mpr hΦXu_neg) (neg_pos.mpr hΦXv_neg)
    nlinarith
  exact mul_pos hprod_pos hinner

/-- **Strict Jacobian negativity for $0 < \lambda_1 < 1$ (Eq. (5.4), `main.tex:711-713`)**:
there exists $c_0 > 1$ depending only on $(\rho_0, \rho_1)$ such that for all $t_1 > 0$,
$t_0 \ge c_0 t_1$, $\rho \in [\rho_0, \rho_1]$, and $\sigma \in \mathbb{R}$,
$\mathbb{D}(\rho, \sigma) < 0$. -/
theorem inverseJacobianDet_neg_of_lt_one {ρ₀ ρ₁ : ℝ}
    (hρ₀0 : 0 < ρ₀) (hρ₀₁ : ρ₀ ≤ ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ c₀ > 1, ∀ {lam t₀ t₁ ρ σ : ℝ},
      0 < lam → lam < 1 → 0 < t₁ → c₀ * t₁ ≤ t₀ → ρ ∈ Set.Icc ρ₀ ρ₁ →
      inverseJacobianDet lam t₀ t₁ ρ σ < 0 := by
  obtain ⟨M, hM, hbound⟩ := exists_bound_rho_div_mul_arg_deriv hρ₀0 hρ₀₁ hρ₁1
  refine ⟨Real.exp (2 * M + 1), Real.one_lt_exp_iff.mpr (by linarith), ?_⟩
  intro lam t₀ t₁ ρ σ hlam0 hlam1 ht₁ ht₀_ge hρ
  have hc₀_pos : 0 < Real.exp (2 * M + 1) := Real.exp_pos _
  have ht₀ : 0 < t₀ := lt_of_lt_of_le (mul_pos hc₀_pos ht₁) ht₀_ge
  have hρ0 : 0 < ρ := hρ₀0.trans_le hρ.1
  have hρ1 : ρ ≤ 1 := (hρ.2.trans_lt hρ₁1).le
  rw [inverseJacobianDet_eq_chain_factor hlam0 ht₀ ht₁ hρ0 hρ1]
  dsimp only
  set u : ℝ := lam ^ σ * t₀ ^ ρ
  set v : ℝ := lam ^ σ * t₁ ^ ρ
  set Φρ : ℝ → ℝ := fun X ↦ deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-X)) ρ
  set ΦX : ℝ → ℝ := fun X ↦ -(1 / ρ) * Real.mittagLeffler ρ ρ (-X)
  have hu : 0 < u := mul_pos (Real.rpow_pos_of_pos hlam0 σ) (Real.rpow_pos_of_pos ht₀ ρ)
  have hv : 0 < v := mul_pos (Real.rpow_pos_of_pos hlam0 σ) (Real.rpow_pos_of_pos ht₁ ρ)
  have hΦXu_neg : ΦX u < 0 := by
    dsimp only [ΦX]
    have hpos : 0 < Real.mittagLeffler ρ ρ (-u) := Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl hu.le
    have : 0 < (1 / ρ) * Real.mittagLeffler ρ ρ (-u) := by positivity
    linarith
  have hΦXv_neg : ΦX v < 0 := by
    dsimp only [ΦX]
    have hpos : 0 < Real.mittagLeffler ρ ρ (-v) := Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl hv.le
    have : 0 < (1 / ρ) * Real.mittagLeffler ρ ρ (-v) := by positivity
    linarith
  have hbu : |Φρ u / (u * ΦX u)| ≤ M := hbound ρ hρ u hu
  have hbv : |Φρ v / (v * ΦX v)| ≤ M := hbound ρ hρ v hv
  have hlog_sep : 2 * M + 1 ≤ Real.log t₀ - Real.log t₁ := by
    have h1 : Real.log (Real.exp (2 * M + 1) * t₁) ≤ Real.log t₀ :=
      Real.log_le_log (by positivity) ht₀_ge
    rw [Real.log_mul hc₀_pos.ne' ht₁.ne', Real.log_exp] at h1
    linarith
  have hinner : 0 < (Real.log t₀ - Real.log t₁) + Φρ u / (u * ΦX u) - Φρ v / (v * ΦX v) := by
    linarith [(abs_le.mp hbu).1, (abs_le.mp hbv).2]
  have hlog_lam : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  have hprod_neg : Real.log lam * u * v * ΦX u * ΦX v < 0 := by
    have h1 : 0 < (-Real.log lam) * u * v := by
      have : 0 < -Real.log lam := neg_pos.mpr hlog_lam
      positivity
    have h2 : 0 < (-ΦX u) * (-ΦX v) := mul_pos (neg_pos.mpr hΦXu_neg) (neg_pos.mpr hΦXv_neg)
    nlinarith
  exact mul_neg_of_neg_of_pos hprod_neg hinner

end ChainRuleAndJacobianSign

end Papers.arxiv_2404_10403
