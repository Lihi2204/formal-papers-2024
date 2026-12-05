module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Lin Chen, Vahab Mirrokni,
   Ashwinkumar Badanidiyuru, Gang Fu, "Learning from Aggregate responses: Instance Level versus
   Bag Level Loss Functions", arXiv:2401.11081 (v1), https://arxiv.org/abs/2401.11081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2401_11081.Defs
public import Papers.arxiv_2401_11081.FixedPoints
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Auxiliary Minimax KKT Reductions and SNR Risk Comparison

This module establishes the deterministic Gaussian minimax KKT reductions, boundary regime
specializations, and signal-to-noise ratio risk comparison for aggregate response learning from
`arXiv:2401.11081v1` under standard Lean axioms:

1. **Deterministic auxiliary minimax objectives and KKT reductions**: the scalar auxiliary
   objectives `cgmtVarObjective` and `cgmtBiasObjective`, their coordinatewise scalar derivatives
   `hasDerivAt_cgmtVarObjective_eta`, `hasDerivAt_cgmtVarObjective_beta₁`, and
   `hasDerivAt_cgmtVarObjective_beta₂`, and reduction of their stationary KKT systems to
   `IsVarFixedPoint`, `IsBiasFixedPoint`, and `asymptoticBiasFormula` via
   `isVarFixedPoint_of_cgmtVarKKT`, `cgmtVarObjective_stationary_isVarFixedPoint`, and
   `cgmtBiasObjective_stationary_fixedPoints`.
2. **Boundary specializations and signal-to-noise ratio comparison**: closed-form fixed points at
   $\rho = 0$ (bag-level), $\rho = 1$ (instance-level), and $k = 1$ (singleton bags), the limiting
   instance-level squared-bias formula `asymptoticBiasFormula_rho_one`, the threshold
   `snrThreshold`, and the risk dominance criteria
   `asymptoticInstanceRisk_le_bagRisk_iff_modelSNR_le` and
   `asymptoticInstanceRisk_le_bagRisk_iff_modelSNR_le'`.

## Main declarations

* `Papers.«arxiv-2401.11081».cgmtVarObjective`,
  `Papers.«arxiv-2401.11081».hasDerivAt_cgmtVarObjective_eta`,
  `Papers.«arxiv-2401.11081».hasDerivAt_cgmtVarObjective_beta₁`,
  `Papers.«arxiv-2401.11081».hasDerivAt_cgmtVarObjective_beta₂`,
  `Papers.«arxiv-2401.11081».isVarFixedPoint_of_cgmtVarKKT`,
  `Papers.«arxiv-2401.11081».cgmtVarObjective_stationary_isVarFixedPoint`,
  `Papers.«arxiv-2401.11081».cgmtBiasObjective`,
  `Papers.«arxiv-2401.11081».cgmtBiasObjective_stationary_fixedPoints`
* `Papers.«arxiv-2401.11081».isVarFixedPoint_rho_zero`,
  `Papers.«arxiv-2401.11081».varFixedPointV_rho_zero`,
  `Papers.«arxiv-2401.11081».varFixedPointU_rho_zero`,
  `Papers.«arxiv-2401.11081».isVarFixedPoint_rho_one`,
  `Papers.«arxiv-2401.11081».varFixedPointV_rho_one`,
  `Papers.«arxiv-2401.11081».varFixedPointU_rho_one`,
  `Papers.«arxiv-2401.11081».isVarFixedPoint_bagSize_one`,
  `Papers.«arxiv-2401.11081».isBiasFixedPoint_rho_one`,
  `Papers.«arxiv-2401.11081».biasFixedPoint_rho_one`,
  `Papers.«arxiv-2401.11081».asymptoticBiasFormula_rho_one`,
  `Papers.«arxiv-2401.11081».snrThreshold`,
  `Papers.«arxiv-2401.11081».snrThreshold_pos`,
  `Papers.«arxiv-2401.11081».asymptoticInstanceRisk_le_bagRisk_iff_modelSNR_le`,
  `Papers.«arxiv-2401.11081».asymptoticInstanceRisk_le_bagRisk_iff_modelSNR_le'`

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  Section 3.1 (Corollary 3.1 and Lemma 3.2), `\label{eq:po7}`, `\label{eq:vo6}`,
  `\label{eq:eta_KKT}`, `\label{eq:beta_KKT}`, `\label{eq:KKT-var1}`, `\label{eq:KKT-var2}`.
-/

public section

namespace Papers.arxiv_2401_11081

/-! ### Deterministic scalar minimax objectives and KKT reductions -/

section MinimaxKKT

/-- Deterministic scalar minimax auxiliary objective governing the estimator variance:
$\beta_1 \sqrt{a_{\mathrm{NormSq}} + \eta^2 \frac{\psi}{k}} +
\beta_2 \sqrt{\rho} \eta \sqrt{\psi (1 - \frac{1}{k})} -
\eta \sqrt{\beta_1^2 + \rho \beta_2^2} - \frac{\beta_1^2 + \beta_2^2}{2}$. -/
noncomputable def cgmtVarObjective (ψ : ℝ) (k : ℕ) (ρ aNormSq η β₁ β₂ : ℝ) : ℝ :=
  β₁ * Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))) +
    β₂ * Real.sqrt ρ * η * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) -
    η * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) -
    (β₁ ^ 2 + β₂ ^ 2) / 2

lemma cgmtVarObjective_def (ψ : ℝ) (k : ℕ) (ρ aNormSq η β₁ β₂ : ℝ) :
    cgmtVarObjective ψ k ρ aNormSq η β₁ β₂ =
      β₁ * Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))) +
        β₂ * Real.sqrt ρ * η * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) -
        η * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) -
        (β₁ ^ 2 + β₂ ^ 2) / 2 := by rfl

/-- Scalar derivative of `cgmtVarObjective` with respect to $\eta$. -/
theorem hasDerivAt_cgmtVarObjective_eta {ψ : ℝ} {k : ℕ} {ρ aNormSq η β₁ β₂ : ℝ}
    (hk : 0 < k) (hψ : 0 < ψ) (ha : 0 < aNormSq) :
    HasDerivAt (fun η' ↦ cgmtVarObjective ψ k ρ aNormSq η' β₁ β₂)
      (β₁ * η * (ψ / (k : ℝ)) / Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))) +
        β₂ * Real.sqrt ρ * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) -
        Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2)) η := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrad_pos : 0 < aNormSq + η ^ 2 * (ψ / (k : ℝ)) := by
    have hnonneg : 0 ≤ η ^ 2 * (ψ / (k : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hsq : HasDerivAt (fun η' : ℝ ↦ η' ^ 2) (2 * η) η := by
    simpa using (hasDerivAt_pow 2 η)
  have hinside :
      HasDerivAt (fun η' : ℝ ↦ aNormSq + η' ^ 2 * (ψ / (k : ℝ)))
        (2 * η * (ψ / (k : ℝ))) η := by
    have h0 :
        HasDerivAt (fun η' : ℝ ↦ aNormSq + η' ^ 2 * (ψ / (k : ℝ)))
          (0 + 2 * η * (ψ / (k : ℝ))) η :=
      (hasDerivAt_const η aNormSq).add (hsq.mul_const (ψ / (k : ℝ)))
    simpa [zero_add] using h0
  have hsqrt := hinside.sqrt hrad_pos.ne'
  have hterm1 :
      HasDerivAt (fun η' : ℝ ↦ β₁ * Real.sqrt (aNormSq + η' ^ 2 * (ψ / (k : ℝ))))
        (β₁ * (2 * η * (ψ / (k : ℝ)) / (2 * Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ)))))) η :=
    hsqrt.const_mul β₁
  have hterm2 :
      HasDerivAt (fun η' : ℝ ↦ β₂ * Real.sqrt ρ * η' * Real.sqrt (ψ * (1 - 1 / (k : ℝ))))
        (β₂ * Real.sqrt ρ * 1 * Real.sqrt (ψ * (1 - 1 / (k : ℝ)))) η :=
    ((hasDerivAt_id' η).const_mul (β₂ * Real.sqrt ρ)).mul_const
      (Real.sqrt (ψ * (1 - 1 / (k : ℝ))))
  have hterm3 :
      HasDerivAt (fun η' : ℝ ↦ η' * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2))
        (1 * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2)) η :=
    (hasDerivAt_id' η).mul_const (Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2))
  have hcomb :
      HasDerivAt (fun η' ↦ cgmtVarObjective ψ k ρ aNormSq η' β₁ β₂)
        (β₁ * (2 * η * (ψ / (k : ℝ)) / (2 * Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))))) +
          β₂ * Real.sqrt ρ * 1 * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) -
          1 * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2)) η :=
    (((hterm1.add hterm2).sub hterm3).sub_const ((β₁ ^ 2 + β₂ ^ 2) / 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hcomb.congr_deriv ?_
  have hsqrt_pos : 0 < Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))) := Real.sqrt_pos.mpr hrad_pos
  field_simp

/-- Scalar derivative of `cgmtVarObjective` with respect to $\beta_1$. -/
theorem hasDerivAt_cgmtVarObjective_beta₁ {ψ : ℝ} {k : ℕ} {ρ aNormSq η β₁ β₂ : ℝ}
    (hc : β₁ ^ 2 + ρ * β₂ ^ 2 ≠ 0) :
    HasDerivAt (fun β₁' ↦ cgmtVarObjective ψ k ρ aNormSq η β₁' β₂)
      (Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))) -
        η * β₁ / Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) - β₁) β₁ := by
  have hterm1 :
      HasDerivAt (fun β₁' : ℝ ↦ β₁' * Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))))
        (1 * Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ)))) β₁ :=
    (hasDerivAt_id' β₁).mul_const _
  have hsq : HasDerivAt (fun β₁' : ℝ ↦ β₁' ^ 2) (2 * β₁) β₁ := by
    simpa using (hasDerivAt_pow 2 β₁)
  have hrad : HasDerivAt (fun β₁' : ℝ ↦ β₁' ^ 2 + ρ * β₂ ^ 2) (2 * β₁) β₁ := by
    have h0 : HasDerivAt (fun β₁' : ℝ ↦ β₁' ^ 2 + ρ * β₂ ^ 2) (2 * β₁ + 0) β₁ :=
      hsq.add (hasDerivAt_const β₁ (ρ * β₂ ^ 2))
    simpa [add_zero] using h0
  have hterm3 :
      HasDerivAt (fun β₁' : ℝ ↦ η * Real.sqrt (β₁' ^ 2 + ρ * β₂ ^ 2))
        (η * (2 * β₁ / (2 * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2)))) β₁ :=
    (hrad.sqrt hc).const_mul η
  have hterm4 :
      HasDerivAt (fun β₁' : ℝ ↦ (β₁' ^ 2 + β₂ ^ 2) / 2) ((2 * β₁) / 2) β₁ := by
    have hadd : HasDerivAt (fun β₁' : ℝ ↦ β₁' ^ 2 + β₂ ^ 2) (2 * β₁ + 0) β₁ :=
      hsq.add (hasDerivAt_const β₁ (β₂ ^ 2))
    simpa [add_zero] using hadd.div_const 2
  have hconst2 :=
    hasDerivAt_const β₁ (β₂ * Real.sqrt ρ * η * Real.sqrt (ψ * (1 - 1 / (k : ℝ))))
  have hcomb :
      HasDerivAt (fun β₁' ↦ cgmtVarObjective ψ k ρ aNormSq η β₁' β₂)
        (1 * Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))) + 0 -
          η * (2 * β₁ / (2 * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2))) - (2 * β₁) / 2) β₁ :=
    (((hterm1.add hconst2).sub hterm3).sub hterm4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hcomb.congr_deriv ?_
  ring

/-- Scalar derivative of `cgmtVarObjective` with respect to $\beta_2$. -/
theorem hasDerivAt_cgmtVarObjective_beta₂ {ψ : ℝ} {k : ℕ} {ρ aNormSq η β₁ β₂ : ℝ}
    (hc : β₁ ^ 2 + ρ * β₂ ^ 2 ≠ 0) :
    HasDerivAt (fun β₂' ↦ cgmtVarObjective ψ k ρ aNormSq η β₁ β₂')
      (Real.sqrt ρ * η * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) -
        η * ρ * β₂ / Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) - β₂) β₂ := by
  have hconst1 := hasDerivAt_const β₂ (β₁ * Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))))
  have hterm2 :
      HasDerivAt (fun β₂' : ℝ ↦ β₂' * Real.sqrt ρ * η * Real.sqrt (ψ * (1 - 1 / (k : ℝ))))
        (1 * Real.sqrt ρ * η * Real.sqrt (ψ * (1 - 1 / (k : ℝ)))) β₂ :=
    (((hasDerivAt_id' β₂).mul_const (Real.sqrt ρ)).mul_const η).mul_const _
  have hsq : HasDerivAt (fun β₂' : ℝ ↦ β₂' ^ 2) (2 * β₂) β₂ := by
    simpa using (hasDerivAt_pow 2 β₂)
  have hrad : HasDerivAt (fun β₂' : ℝ ↦ β₁ ^ 2 + ρ * β₂' ^ 2) (ρ * (2 * β₂)) β₂ := by
    have h0 : HasDerivAt (fun β₂' : ℝ ↦ β₁ ^ 2 + ρ * β₂' ^ 2) (0 + ρ * (2 * β₂)) β₂ :=
      (hasDerivAt_const β₂ (β₁ ^ 2)).add (hsq.const_mul ρ)
    simpa [zero_add] using h0
  have hterm3 :
      HasDerivAt (fun β₂' : ℝ ↦ η * Real.sqrt (β₁ ^ 2 + ρ * β₂' ^ 2))
        (η * (ρ * (2 * β₂) / (2 * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2)))) β₂ :=
    (hrad.sqrt hc).const_mul η
  have hterm4 :
      HasDerivAt (fun β₂' : ℝ ↦ (β₁ ^ 2 + β₂' ^ 2) / 2) ((2 * β₂) / 2) β₂ := by
    have hadd : HasDerivAt (fun β₂' : ℝ ↦ β₁ ^ 2 + β₂' ^ 2) (0 + 2 * β₂) β₂ :=
      (hasDerivAt_const β₂ (β₁ ^ 2)).add hsq
    simpa [zero_add] using hadd.div_const 2
  have hcomb :
      HasDerivAt (fun β₂' ↦ cgmtVarObjective ψ k ρ aNormSq η β₁ β₂')
        (0 + 1 * Real.sqrt ρ * η * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) -
          η * (ρ * (2 * β₂) / (2 * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2))) - (2 * β₂) / 2) β₂ :=
    (((hconst1.add hterm2).sub hterm3).sub hterm4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hcomb.congr_deriv ?_
  ring

/-- Algebraic KKT reduction for `cgmtVarObjective`: any stationary tuple
$(\eta, \beta_1, \beta_2)$ with $\eta > 0$ and $c = \sqrt{\beta_1^2 + \rho \beta_2^2} > 0$
yields a variance fixed point $(v, u)$ with $u = c / \eta$ and
$v = \frac{k \, a_{\mathrm{NormSq}}}{\psi \eta^2}$. -/
theorem isVarFixedPoint_of_cgmtVarKKT {ψ : ℝ} {k : ℕ} {ρ aNormSq η β₁ β₂ : ℝ}
    (hk : 0 < k) (hρ : 0 < ρ) (hψ : 0 < ψ) (ha : 0 < aNormSq) (hη : 0 < η)
    (hc_pos : 0 < Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2))
    (hη_kkt :
      β₁ * η * (ψ / (k : ℝ)) / Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))) +
        β₂ * Real.sqrt ρ * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) -
        Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) = 0)
    (hβ₁_kkt :
      Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))) =
        (η / Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) + 1) * β₁)
    (hβ₂_kkt :
      η * Real.sqrt ρ * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) =
        (ρ * η / Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) + 1) * β₂) :
    IsVarFixedPoint ψ k ρ ((k : ℝ) * aNormSq / (ψ * η ^ 2))
      (Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) / η) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set c := Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2)
  set S₁ := Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ)))
  set s₂ := Real.sqrt ρ * Real.sqrt (ψ * (1 - 1 / (k : ℝ)))
  have hrad1_pos : 0 < aNormSq + η ^ 2 * (ψ / (k : ℝ)) := by
    have hnonneg : 0 ≤ η ^ 2 * (ψ / (k : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hS₁_pos : 0 < S₁ := Real.sqrt_pos.mpr hrad1_pos
  have hS₁_sq : S₁ ^ 2 = aNormSq + η ^ 2 * (ψ / (k : ℝ)) := Real.sq_sqrt hrad1_pos.le
  have hs₂_sq : s₂ ^ 2 = ρ * ψ * ((k : ℝ) - 1) / (k : ℝ) := by
    have hnonneg2 : 0 ≤ ψ * (1 - 1 / (k : ℝ)) := by
      have h1k : 0 ≤ 1 - 1 / (k : ℝ) := by
        rw [sub_nonneg, div_le_one hk_pos]
        exact hk1
      exact mul_nonneg hψ.le h1k
    dsimp [s₂]
    rw [mul_pow, Real.sq_sqrt hρ.le, Real.sq_sqrt hnonneg2]
    field_simp
  have hc_sq : c ^ 2 = β₁ ^ 2 + ρ * β₂ ^ 2 := by
    dsimp [c]
    exact Real.sq_sqrt (by positivity)
  have hηc_pos : 0 < η + c := by linarith
  have hρηc_pos : 0 < ρ * η + c := by nlinarith
  have hβ₁_eq : β₁ = c * S₁ / (η + c) := by
    have hrew : (η / c + 1) * β₁ = (η + c) / c * β₁ := by field_simp
    rw [hrew] at hβ₁_kkt
    field_simp at hβ₁_kkt ⊢
    linarith
  have hβ₂_eq : β₂ = c * η * s₂ / (ρ * η + c) := by
    have hrew : (ρ * η / c + 1) * β₂ = (ρ * η + c) / c * β₂ := by field_simp
    have hlhs : η * Real.sqrt ρ * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) = η * s₂ := by
      dsimp [s₂]
      ring
    rw [hrew, hlhs] at hβ₂_kkt
    field_simp at hβ₂_kkt ⊢
    linarith
  set u := c / η
  have hu_pos : 0 < u := div_pos hc_pos hη
  have hc_eq : c = η * u := by
    dsimp [u]
    field_simp
  have hu1_pos : 0 < 1 + u := by linarith
  have hρu_pos : 0 < ρ + u := by linarith
  have heq1 : ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u) = (k : ℝ) := by
    have hkkt1 : β₁ * η * (ψ / (k : ℝ)) / S₁ + β₂ * s₂ - c = 0 := by
      simpa [S₁, s₂, c, mul_assoc] using hη_kkt
    rw [hβ₁_eq, hβ₂_eq] at hkkt1
    have hsimp1 :
        c * S₁ / (η + c) * η * (ψ / (k : ℝ)) / S₁ = c * η * (ψ / (k : ℝ)) / (η + c) := by
      field_simp
    have hsimp2 : c * η * s₂ / (ρ * η + c) * s₂ = c * η * s₂ ^ 2 / (ρ * η + c) := by ring
    rw [hsimp1, hsimp2, hs₂_sq, hc_eq] at hkkt1
    have hfactor :
        η * u * η * (ψ / (k : ℝ)) / (η + η * u) +
            η * u * η * (ρ * ψ * ((k : ℝ) - 1) / (k : ℝ)) / (ρ * η + η * u) - η * u =
          η * u / (k : ℝ) *
            (ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u) - (k : ℝ)) := by
      field_simp
    rw [hfactor] at hkkt1
    have hcoef_ne : η * u / (k : ℝ) ≠ 0 := by positivity
    rcases mul_eq_zero.mp hkkt1 with hbad | hok
    · exact absurd hbad hcoef_ne
    · exact sub_eq_zero.mp hok
  have heq2 :
      ψ * (1 + (k : ℝ) * aNormSq / (ψ * η ^ 2)) / (1 + u) ^ 2 +
        ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2 = (k : ℝ) := by
    have hnorm : c ^ 2 = (c * S₁ / (η + c)) ^ 2 + ρ * (c * η * s₂ / (ρ * η + c)) ^ 2 := by
      rw [← hβ₁_eq, ← hβ₂_eq, hc_sq]
    have hnorm' :
        c ^ 2 *
          (1 - S₁ ^ 2 / (η + c) ^ 2 - ρ * η ^ 2 * s₂ ^ 2 / (ρ * η + c) ^ 2) = 0 := by
      have hdiv :
          (c * S₁ / (η + c)) ^ 2 + ρ * (c * η * s₂ / (ρ * η + c)) ^ 2 =
            c ^ 2 * (S₁ ^ 2 / (η + c) ^ 2 + ρ * η ^ 2 * s₂ ^ 2 / (ρ * η + c) ^ 2) := by
        field_simp
      rw [hdiv] at hnorm
      have hexp :
          c ^ 2 * (1 - S₁ ^ 2 / (η + c) ^ 2 - ρ * η ^ 2 * s₂ ^ 2 / (ρ * η + c) ^ 2) =
            c ^ 2 - c ^ 2 * (S₁ ^ 2 / (η + c) ^ 2 + ρ * η ^ 2 * s₂ ^ 2 / (ρ * η + c) ^ 2) := by
        ring
      rw [hexp, ← hnorm, sub_self]
    have hc2_ne : c ^ 2 ≠ 0 := by positivity
    have hunit : 1 - S₁ ^ 2 / (η + c) ^ 2 - ρ * η ^ 2 * s₂ ^ 2 / (ρ * η + c) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hnorm' with hbad | hok
      · exact absurd hbad hc2_ne
      · exact hok
    rw [hS₁_sq, hs₂_sq, hc_eq] at hunit
    have hrew :
        (k : ℝ) *
            (1 - (aNormSq + η ^ 2 * (ψ / (k : ℝ))) / (η + η * u) ^ 2 -
              ρ * η ^ 2 * (ρ * ψ * ((k : ℝ) - 1) / (k : ℝ)) / (ρ * η + η * u) ^ 2) =
          (k : ℝ) -
            (ψ * (1 + (k : ℝ) * aNormSq / (ψ * η ^ 2)) / (1 + u) ^ 2 +
              ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2) := by
      field_simp
      ring
    have hzero : (k : ℝ) -
        (ψ * (1 + (k : ℝ) * aNormSq / (ψ * η ^ 2)) / (1 + u) ^ 2 +
          ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2) = 0 := by
      rw [← hrew, hunit, mul_zero]
    linarith
  rw [isVarFixedPoint_iff]
  exact ⟨hu_pos, heq1, heq2⟩

/-- Any stationary point $(\eta, \beta_1, \beta_2)$ where all three partial derivatives of
`cgmtVarObjective` vanish yields `IsVarFixedPoint` and, when $\psi > 1$, pins
$a_{\mathrm{NormSq}} / \eta^2 = \psi v_* / k$. -/
theorem cgmtVarObjective_stationary_isVarFixedPoint
    {ψ : ℝ} {k : ℕ} {ρ aNormSq η β₁ β₂ : ℝ}
    (hk : 0 < k) (hρ : 0 < ρ) (hψ : 1 < ψ) (ha : 0 < aNormSq) (hη : 0 < η)
    (hc : β₁ ^ 2 + ρ * β₂ ^ 2 ≠ 0)
    (hdη : deriv (fun η' ↦ cgmtVarObjective ψ k ρ aNormSq η' β₁ β₂) η = 0)
    (hdβ₁ : deriv (fun β₁' ↦ cgmtVarObjective ψ k ρ aNormSq η β₁' β₂) β₁ = 0)
    (hdβ₂ : deriv (fun β₂' ↦ cgmtVarObjective ψ k ρ aNormSq η β₁ β₂') β₂ = 0) :
    IsVarFixedPoint ψ k ρ ((k : ℝ) * aNormSq / (ψ * η ^ 2))
        (Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) / η) ∧
      aNormSq / η ^ 2 = ψ * varFixedPointV ψ k ρ / (k : ℝ) := by
  have hψ_pos : 0 < ψ := by linarith
  have hc_pos : 0 < Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) := by
    have hnonneg : 0 ≤ β₁ ^ 2 + ρ * β₂ ^ 2 := by positivity
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne hnonneg hc.symm)
  rw [(hasDerivAt_cgmtVarObjective_eta hk hψ_pos ha).deriv] at hdη
  rw [(hasDerivAt_cgmtVarObjective_beta₁ hc).deriv] at hdβ₁
  rw [(hasDerivAt_cgmtVarObjective_beta₂ hc).deriv] at hdβ₂
  have hβ₁_kkt :
      Real.sqrt (aNormSq + η ^ 2 * (ψ / (k : ℝ))) =
        (η / Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) + 1) * β₁ := by
    linear_combination hdβ₁ + (by ring :
      η * β₁ / Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) + β₁ =
        (η / Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) + 1) * β₁)
  have hβ₂_kkt :
      η * Real.sqrt ρ * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) =
        (ρ * η / Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) + 1) * β₂ := by
    linear_combination hdβ₂ + (by ring :
      η * ρ * β₂ / Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) + β₂ -
          Real.sqrt ρ * η * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) +
          η * Real.sqrt ρ * Real.sqrt (ψ * (1 - 1 / (k : ℝ))) =
        (ρ * η / Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) + 1) * β₂)
  have hfp := isVarFixedPoint_of_cgmtVarKKT hk hρ hψ_pos ha hη hc_pos hdη hβ₁_kkt hβ₂_kkt
  refine ⟨hfp, ?_⟩
  have hv_eq := (varFixedPoint_unique hk (Or.inl ⟨hρ, hψ⟩) hfp).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← hv_eq]
  field_simp

/-- Deterministic scalar minimax auxiliary objective governing the estimator bias:
$\beta_1 \sqrt{(\alpha^2 + \eta^2) \frac{\psi}{k}} +
\beta_2 \sqrt{(\rho (\alpha - 1)^2 + \rho \eta^2) \psi (1 - \frac{1}{k})} -
\eta \sqrt{\beta_1^2 + \rho \beta_2^2} - \frac{\beta_1^2 + \beta_2^2}{2}$. -/
noncomputable def cgmtBiasObjective (ψ : ℝ) (k : ℕ) (ρ α η β₁ β₂ : ℝ) : ℝ :=
  β₁ * Real.sqrt ((α ^ 2 + η ^ 2) * (ψ / (k : ℝ))) +
    β₂ * Real.sqrt ((ρ * (α - 1) ^ 2 + ρ * η ^ 2) * ψ * (1 - 1 / (k : ℝ))) -
    η * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) -
    (β₁ ^ 2 + β₂ ^ 2) / 2

lemma cgmtBiasObjective_def (ψ : ℝ) (k : ℕ) (ρ α η β₁ β₂ : ℝ) :
    cgmtBiasObjective ψ k ρ α η β₁ β₂ =
      β₁ * Real.sqrt ((α ^ 2 + η ^ 2) * (ψ / (k : ℝ))) +
        β₂ * Real.sqrt ((ρ * (α - 1) ^ 2 + ρ * η ^ 2) * ψ * (1 - 1 / (k : ℝ))) -
        η * Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2) -
        (β₁ ^ 2 + β₂ ^ 2) / 2 := by rfl

/-- Stationary points $(\alpha, \eta, \beta_1, \beta_2)$ of `cgmtBiasObjective` with $\eta > 0$
and $\beta_1^2 + \rho \beta_2^2 \neq 0$ satisfy `IsBiasFixedPoint ψ k ρ α` and
$\alpha^2 + \eta^2 = \mathrm{asymptoticBiasFormula}(\psi, k, \alpha)$. -/
theorem cgmtBiasObjective_stationary_fixedPoints
    {ψ : ℝ} {k : ℕ} {ρ α η β₁ β₂ : ℝ}
    (hk : 1 < k) (hρ : 0 < ρ) (hψ : 1 < ψ) (hη : 0 < η)
    (hc : β₁ ^ 2 + ρ * β₂ ^ 2 ≠ 0)
    (hdα : deriv (fun α' ↦ cgmtBiasObjective ψ k ρ α' η β₁ β₂) α = 0)
    (hdη : deriv (fun η' ↦ cgmtBiasObjective ψ k ρ α η' β₁ β₂) η = 0)
    (hdβ₁ : deriv (fun β₁' ↦ cgmtBiasObjective ψ k ρ α η β₁' β₂) β₁ = 0)
    (hdβ₂ : deriv (fun β₂' ↦ cgmtBiasObjective ψ k ρ α η β₁ β₂') β₂ = 0) :
    IsBiasFixedPoint ψ k ρ α ∧ α ^ 2 + η ^ 2 = asymptoticBiasFormula ψ k α := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_sub : 0 < (k : ℝ) - 1 := by linarith
  have hψ_pos : 0 < ψ := by linarith
  have h1k_pos : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]
    exact hk1
  have hrad1_pos : 0 < (α ^ 2 + η ^ 2) * (ψ / (k : ℝ)) := by
    have hsum_pos : 0 < α ^ 2 + η ^ 2 := by positivity
    positivity
  have hrad2_pos : 0 < (ρ * (α - 1) ^ 2 + ρ * η ^ 2) * ψ * (1 - 1 / (k : ℝ)) := by
    have hsum_pos : 0 < ρ * (α - 1) ^ 2 + ρ * η ^ 2 := by
      have hnonneg : 0 ≤ ρ * (α - 1) ^ 2 := mul_nonneg hρ.le (sq_nonneg _)
      have hpos2 : 0 < ρ * η ^ 2 := by positivity
      linarith
    positivity
  set c := Real.sqrt (β₁ ^ 2 + ρ * β₂ ^ 2)
  set S₁ := Real.sqrt ((α ^ 2 + η ^ 2) * (ψ / (k : ℝ)))
  set S₂ := Real.sqrt ((ρ * (α - 1) ^ 2 + ρ * η ^ 2) * ψ * (1 - 1 / (k : ℝ)))
  have hc_pos : 0 < c :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hc.symm)
  have hS₁_pos : 0 < S₁ := Real.sqrt_pos.mpr hrad1_pos
  have hS₂_pos : 0 < S₂ := Real.sqrt_pos.mpr hrad2_pos
  have hder_β₁ :
      HasDerivAt (fun β₁' ↦ cgmtBiasObjective ψ k ρ α η β₁' β₂)
        (S₁ - η * β₁ / c - β₁) β₁ := by
    have hsq : HasDerivAt (fun β₁' : ℝ ↦ β₁' ^ 2) (2 * β₁) β₁ := by
      simpa using (hasDerivAt_pow 2 β₁)
    have hrad : HasDerivAt (fun β₁' : ℝ ↦ β₁' ^ 2 + ρ * β₂ ^ 2) (2 * β₁) β₁ := by
      have h0 : HasDerivAt (fun β₁' : ℝ ↦ β₁' ^ 2 + ρ * β₂ ^ 2) (2 * β₁ + 0) β₁ :=
        hsq.add (hasDerivAt_const β₁ (ρ * β₂ ^ 2))
      simpa [add_zero] using h0
    have h1 : HasDerivAt (fun β₁' : ℝ ↦ β₁' * S₁) (1 * S₁) β₁ :=
      (hasDerivAt_id' β₁).mul_const S₁
    have h3 : HasDerivAt (fun β₁' : ℝ ↦ η * Real.sqrt (β₁' ^ 2 + ρ * β₂ ^ 2))
        (η * (2 * β₁ / (2 * c))) β₁ := (hrad.sqrt hc).const_mul η
    have h4 : HasDerivAt (fun β₁' : ℝ ↦ (β₁' ^ 2 + β₂ ^ 2) / 2) ((2 * β₁) / 2) β₁ := by
      have hadd : HasDerivAt (fun β₁' : ℝ ↦ β₁' ^ 2 + β₂ ^ 2) (2 * β₁ + 0) β₁ :=
        hsq.add (hasDerivAt_const β₁ (β₂ ^ 2))
      simpa [add_zero] using hadd.div_const 2
    have hcomb :
        HasDerivAt (fun β₁' ↦ cgmtBiasObjective ψ k ρ α η β₁' β₂)
          (1 * S₁ + 0 - η * (2 * β₁ / (2 * c)) - (2 * β₁) / 2) β₁ :=
      (((h1.add (hasDerivAt_const β₁ (β₂ * S₂))).sub h3).sub h4).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hcomb.congr_deriv ?_
    ring
  have hder_β₂ :
      HasDerivAt (fun β₂' ↦ cgmtBiasObjective ψ k ρ α η β₁ β₂')
        (S₂ - η * ρ * β₂ / c - β₂) β₂ := by
    have hsq : HasDerivAt (fun β₂' : ℝ ↦ β₂' ^ 2) (2 * β₂) β₂ := by
      simpa using (hasDerivAt_pow 2 β₂)
    have hrad : HasDerivAt (fun β₂' : ℝ ↦ β₁ ^ 2 + ρ * β₂' ^ 2) (ρ * (2 * β₂)) β₂ := by
      have h0 : HasDerivAt (fun β₂' : ℝ ↦ β₁ ^ 2 + ρ * β₂' ^ 2) (0 + ρ * (2 * β₂)) β₂ :=
        (hasDerivAt_const β₂ (β₁ ^ 2)).add (hsq.const_mul ρ)
      simpa [zero_add] using h0
    have h2 : HasDerivAt (fun β₂' : ℝ ↦ β₂' * S₂) (1 * S₂) β₂ :=
      (hasDerivAt_id' β₂).mul_const S₂
    have h3 : HasDerivAt (fun β₂' : ℝ ↦ η * Real.sqrt (β₁ ^ 2 + ρ * β₂' ^ 2))
        (η * (ρ * (2 * β₂) / (2 * c))) β₂ := (hrad.sqrt hc).const_mul η
    have h4 : HasDerivAt (fun β₂' : ℝ ↦ (β₁ ^ 2 + β₂' ^ 2) / 2) ((2 * β₂) / 2) β₂ := by
      have hadd : HasDerivAt (fun β₂' : ℝ ↦ β₁ ^ 2 + β₂' ^ 2) (0 + 2 * β₂) β₂ :=
        (hasDerivAt_const β₂ (β₁ ^ 2)).add hsq
      simpa [zero_add] using hadd.div_const 2
    have hcomb :
        HasDerivAt (fun β₂' ↦ cgmtBiasObjective ψ k ρ α η β₁ β₂')
          (0 + 1 * S₂ - η * (ρ * (2 * β₂) / (2 * c)) - (2 * β₂) / 2) β₂ :=
      ((((hasDerivAt_const β₂ (β₁ * S₁)).add h2).sub h3).sub h4).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hcomb.congr_deriv ?_
    ring
  have hder_α :
      HasDerivAt (fun α' ↦ cgmtBiasObjective ψ k ρ α' η β₁ β₂)
        (β₁ * α * (ψ / (k : ℝ)) / S₁ +
          β₂ * ρ * (α - 1) * ψ * (1 - 1 / (k : ℝ)) / S₂) α := by
    have hsq1 : HasDerivAt (fun α' : ℝ ↦ α' ^ 2 + η ^ 2) (2 * α) α := by
      have hpow : HasDerivAt (fun α' : ℝ ↦ α' ^ 2) (2 * α) α := by
        simpa using hasDerivAt_pow 2 α
      have h0 : HasDerivAt (fun α' : ℝ ↦ α' ^ 2 + η ^ 2) (2 * α + 0) α :=
        hpow.add (hasDerivAt_const α (η ^ 2))
      simpa [add_zero] using h0
    have hin1 : HasDerivAt (fun α' : ℝ ↦ (α' ^ 2 + η ^ 2) * (ψ / (k : ℝ)))
        (2 * α * (ψ / (k : ℝ))) α := hsq1.mul_const _
    have hsq2 : HasDerivAt (fun α' : ℝ ↦ (α' - 1) ^ 2) (2 * (α - 1)) α := by
      have hsub : HasDerivAt (fun α' : ℝ ↦ α' - 1) 1 α := by
        simpa using (hasDerivAt_id' α).sub_const 1
      have hpow : HasDerivAt (fun α' : ℝ ↦ (α' - 1) ^ 2) (↑(2 : ℕ) * (α - 1) ^ (2 - 1) * 1) α :=
        hsub.pow 2
      simpa using hpow
    have hin2 :
        HasDerivAt (fun α' : ℝ ↦ (ρ * (α' - 1) ^ 2 + ρ * η ^ 2) * ψ * (1 - 1 / (k : ℝ)))
          (ρ * (2 * (α - 1)) * ψ * (1 - 1 / (k : ℝ))) α := by
      have hlin2 : HasDerivAt (fun α' : ℝ ↦ ρ * (α' - 1) ^ 2 + ρ * η ^ 2)
          (ρ * (2 * (α - 1))) α := by
        have h0 :
            HasDerivAt (fun α' : ℝ ↦ ρ * (α' - 1) ^ 2 + ρ * η ^ 2)
              (ρ * (2 * (α - 1)) + 0) α :=
          (hsq2.const_mul ρ).add (hasDerivAt_const α (ρ * η ^ 2))
        simpa [add_zero] using h0
      exact (hlin2.mul_const ψ).mul_const (1 - 1 / (k : ℝ))
    have hcomb :
        HasDerivAt (fun α' ↦ cgmtBiasObjective ψ k ρ α' η β₁ β₂)
          (β₁ * (2 * α * (ψ / (k : ℝ)) / (2 * S₁)) +
            β₂ * (ρ * (2 * (α - 1)) * ψ * (1 - 1 / (k : ℝ)) / (2 * S₂))) α :=
      (((((hin1.sqrt hrad1_pos.ne').const_mul β₁).add
        ((hin2.sqrt hrad2_pos.ne').const_mul β₂)).sub_const (η * c)).sub_const
          ((β₁ ^ 2 + β₂ ^ 2) / 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hcomb.congr_deriv ?_
    field_simp
  have hder_η :
      HasDerivAt (fun η' ↦ cgmtBiasObjective ψ k ρ α η' β₁ β₂)
        (β₁ * η * (ψ / (k : ℝ)) / S₁ +
          β₂ * ρ * η * ψ * (1 - 1 / (k : ℝ)) / S₂ - c) η := by
    have hpow : HasDerivAt (fun η' : ℝ ↦ η' ^ 2) (2 * η) η := by
      simpa using hasDerivAt_pow 2 η
    have hsq1 : HasDerivAt (fun η' : ℝ ↦ α ^ 2 + η' ^ 2) (2 * η) η := by
      have h0 : HasDerivAt (fun η' : ℝ ↦ α ^ 2 + η' ^ 2) (0 + 2 * η) η :=
        (hasDerivAt_const η (α ^ 2)).add hpow
      simpa [zero_add] using h0
    have hin1 : HasDerivAt (fun η' : ℝ ↦ (α ^ 2 + η' ^ 2) * (ψ / (k : ℝ)))
        (2 * η * (ψ / (k : ℝ))) η := hsq1.mul_const _
    have hsq2 : HasDerivAt (fun η' : ℝ ↦ ρ * (α - 1) ^ 2 + ρ * η' ^ 2) (ρ * (2 * η)) η := by
      have h0 :
          HasDerivAt (fun η' : ℝ ↦ ρ * (α - 1) ^ 2 + ρ * η' ^ 2) (0 + ρ * (2 * η)) η :=
        (hasDerivAt_const η (ρ * (α - 1) ^ 2)).add (hpow.const_mul ρ)
      simpa [zero_add] using h0
    have hin2 :
        HasDerivAt (fun η' : ℝ ↦ (ρ * (α - 1) ^ 2 + ρ * η' ^ 2) * ψ * (1 - 1 / (k : ℝ)))
          (ρ * (2 * η) * ψ * (1 - 1 / (k : ℝ))) η :=
      (hsq2.mul_const ψ).mul_const (1 - 1 / (k : ℝ))
    have hcomb :
        HasDerivAt (fun η' ↦ cgmtBiasObjective ψ k ρ α η' β₁ β₂)
          (β₁ * (2 * η * (ψ / (k : ℝ)) / (2 * S₁)) +
            β₂ * (ρ * (2 * η) * ψ * (1 - 1 / (k : ℝ)) / (2 * S₂)) - 1 * c) η :=
      (((((hin1.sqrt hrad1_pos.ne').const_mul β₁).add
        ((hin2.sqrt hrad2_pos.ne').const_mul β₂)).sub
          ((hasDerivAt_id' η).mul_const c)).sub_const
          ((β₁ ^ 2 + β₂ ^ 2) / 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine hcomb.congr_deriv ?_
    field_simp
  rw [hder_β₁.deriv] at hdβ₁
  rw [hder_β₂.deriv] at hdβ₂
  rw [hder_α.deriv] at hdα
  rw [hder_η.deriv] at hdη
  have hηc_pos : 0 < η + c := by linarith
  have hρηc_pos : 0 < ρ * η + c := by nlinarith
  have hβ₁_eq : β₁ = c * S₁ / (η + c) := by
    have h1 : S₁ = (η + c) / c * β₁ := by
      field_simp at hdβ₁ ⊢
      linarith
    field_simp at h1 ⊢
    linarith
  have hβ₂_eq : β₂ = c * S₂ / (ρ * η + c) := by
    have h2 : S₂ = (ρ * η + c) / c * β₂ := by
      field_simp at hdβ₂ ⊢
      linarith
    field_simp at h2 ⊢
    linarith
  set u := c / η
  have hu_pos : 0 < u := div_pos hc_pos hη
  have hc_eq : c = η * u := by
    dsimp [u]
    field_simp
  have hu1_pos : 0 < 1 + u := by linarith
  have hρu_pos : 0 < ρ + u := by linarith
  have heq1 : ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u) = (k : ℝ) := by
    rw [hβ₁_eq, hβ₂_eq, hc_eq] at hdη
    have hfac :
        η * u * S₁ / (η + η * u) * η * (ψ / (k : ℝ)) / S₁ +
            η * u * S₂ / (ρ * η + η * u) * ρ * η * ψ * (1 - 1 / (k : ℝ)) / S₂ - η * u =
          η * u / (k : ℝ) * (ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u) - (k : ℝ)) := by
      field_simp
    rw [hfac] at hdη
    have hne : η * u / (k : ℝ) ≠ 0 := by positivity
    rcases mul_eq_zero.mp hdη with hbad | hok
    · exact absurd hbad hne
    · exact sub_eq_zero.mp hok
  have hα_rel : α / (1 + u) = ρ * (1 - α) * ((k : ℝ) - 1) / (ρ + u) := by
    rw [hβ₁_eq, hβ₂_eq, hc_eq] at hdα
    have hfac :
        η * u * S₁ / (η + η * u) * α * (ψ / (k : ℝ)) / S₁ +
            η * u * S₂ / (ρ * η + η * u) * ρ * (α - 1) * ψ * (1 - 1 / (k : ℝ)) / S₂ =
          u * ψ / (k : ℝ) * (α / (1 + u) - ρ * (1 - α) * ((k : ℝ) - 1) / (ρ + u)) := by
      field_simp
      ring
    rw [hfac] at hdα
    have hne : u * ψ / (k : ℝ) ≠ 0 := by positivity
    rcases mul_eq_zero.mp hdα with hbad | hok
    · exact absurd hbad hne
    · exact sub_eq_zero.mp hok
  set v := u * (1 + ρ * ((k : ℝ) - 1) * (1 + u) ^ 2 / (ρ + u) ^ 2)
  have hvu : IsVarFixedPoint ψ k ρ v u := by
    rw [isVarFixedPoint_iff]
    exact ⟨hu_pos, heq1, (varFixedPoint_eq2_iff_v_eq (by omega) hρ.le hu_pos heq1).mpr rfl⟩
  have hα_eq : α = 1 - ψ / ((k : ℝ) * (1 + u)) := by
    have hprod_rel : α * (ρ + u) = ρ * (1 - α) * ((k : ℝ) - 1) * (1 + u) := by
      field_simp at hα_rel
      linarith
    have hdiv : ψ * (ρ + u) + ρ * ψ * ((k : ℝ) - 1) * (1 + u) = (k : ℝ) * (1 + u) * (ρ + u) := by
      field_simp at heq1
      linarith
    have hlin :
        ((k : ℝ) * (1 + u) * α - ((k : ℝ) * (1 + u) - ψ)) *
          ((ρ + u) + ρ * ((k : ℝ) - 1) * (1 + u)) = 0 := by
      have hexp :
          ((k : ℝ) * (1 + u) * α - ((k : ℝ) * (1 + u) - ψ)) *
              ((ρ + u) + ρ * ((k : ℝ) - 1) * (1 + u)) =
            (k : ℝ) * (1 + u) * (α * (ρ + u) - ρ * (1 - α) * ((k : ℝ) - 1) * (1 + u)) +
              (ψ * (ρ + u) + ρ * ψ * ((k : ℝ) - 1) * (1 + u) -
                (k : ℝ) * (1 + u) * (ρ + u)) := by
        ring
      rw [hexp, hprod_rel, hdiv, sub_self, sub_self, mul_zero, add_zero]
    have hpos_fac : 0 < (ρ + u) + ρ * ((k : ℝ) - 1) * (1 + u) := by positivity
    have hmul0 : (k : ℝ) * (1 + u) * α - ((k : ℝ) * (1 + u) - ψ) = 0 := by
      rcases mul_eq_zero.mp hlin with hok | hbad
      · exact hok
      · exact absurd hbad hpos_fac.ne'
    have hmul : (k : ℝ) * (1 + u) * α = (k : ℝ) * (1 + u) - ψ := sub_eq_zero.mp hmul0
    have hku_ne : (k : ℝ) * (1 + u) ≠ 0 := by positivity
    calc
      α = ((k : ℝ) * (1 + u) - ψ) / ((k : ℝ) * (1 + u)) := (eq_div_iff hku_ne).mpr (by linarith)
      _ = 1 - ψ / ((k : ℝ) * (1 + u)) := by field_simp
  have hα_fp : IsBiasFixedPoint ψ k ρ α :=
    (isBiasFixedPoint_iff_of_isVarFixedPoint hk hρ hψ hvu).mpr hα_eq
  refine ⟨hα_fp, ?_⟩
  obtain ⟨hu1_eq, hρu_eq⟩ := fixedPoints_u_relations hk hρ hψ hvu hα_fp
  have hc_sq : c ^ 2 = β₁ ^ 2 + ρ * β₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hS₁_sq : S₁ ^ 2 = (α ^ 2 + η ^ 2) * (ψ / (k : ℝ)) := Real.sq_sqrt hrad1_pos.le
  have hS₂_sq : S₂ ^ 2 = (ρ * (α - 1) ^ 2 + ρ * η ^ 2) * ψ * (1 - 1 / (k : ℝ)) :=
    Real.sq_sqrt hrad2_pos.le
  have hunit : S₁ ^ 2 / (η + c) ^ 2 + ρ * S₂ ^ 2 / (ρ * η + c) ^ 2 = 1 := by
    have hnorm : c ^ 2 = (c * S₁ / (η + c)) ^ 2 + ρ * (c * S₂ / (ρ * η + c)) ^ 2 := by
      rw [← hβ₁_eq, ← hβ₂_eq, hc_sq]
    have hdiff : c ^ 2 * (S₁ ^ 2 / (η + c) ^ 2 + ρ * S₂ ^ 2 / (ρ * η + c) ^ 2 - 1) = 0 := by
      have hrew :
          (c * S₁ / (η + c)) ^ 2 + ρ * (c * S₂ / (ρ * η + c)) ^ 2 =
            c ^ 2 * (S₁ ^ 2 / (η + c) ^ 2 + ρ * S₂ ^ 2 / (ρ * η + c) ^ 2) := by
        field_simp
      rw [hrew] at hnorm
      linear_combination -hnorm
    have hc2_ne : c ^ 2 ≠ 0 := by positivity
    rcases mul_eq_zero.mp hdiff with hbad | hok
    · exact absurd hbad hc2_ne
    · exact sub_eq_zero.mp hok
  have hpo7 :
      η ^ 2 + (k : ℝ) * α ^ 2 / ((k : ℝ) - 1) +
          η ^ 2 * α ^ 2 / ((1 - α) ^ 2 * ((k : ℝ) - 1)) =
        (ψ / (k : ℝ)) * (η ^ 2 / (1 - α) ^ 2) := by
    have h1_sub_pos : 0 < 1 - α := by
      rw [isBiasFixedPoint_iff] at hα_fp
      linarith [hα_fp.2.1]
    have hα_pos : 0 < α := by
      rw [isBiasFixedPoint_iff] at hα_fp
      exact hα_fp.1
    rw [hS₁_sq, hS₂_sq, hc_eq] at hunit
    have h1 : η + η * u = η * (ψ / ((k : ℝ) * (1 - α))) := by
      calc
        η + η * u = η * (1 + u) := by ring
        _ = η * (ψ / ((k : ℝ) * (1 - α))) := by rw [hu1_eq]
    have h2 : ρ * η + η * u = η * (ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * α)) := by
      calc
        ρ * η + η * u = η * (ρ + u) := by ring
        _ = η * (ρ * ψ * ((k : ℝ) - 1) / ((k : ℝ) * α)) := by rw [hρu_eq]
    rw [h1, h2] at hunit
    field_simp at hunit ⊢
    linear_combination hunit
  have hηSq := (biasKKT_etaSq_iff hk hρ hψ hvu hα_fp).mp hpo7
  rw [hηSq, ← asymptoticBiasFormula_eq_add_div_v hk hρ hψ hvu hα_fp]

end MinimaxKKT

/-! ### Boundary specializations and SNR threshold risk comparison -/

section SpecializationsAndSNR

/-- Bag-level specialization ($\rho = 0$, $\psi > k > 0$):
$(v_*, u_*) = (\frac{\psi}{k} - 1, \frac{\psi}{k} - 1)$ satisfies `IsVarFixedPoint ψ k 0`. -/
theorem isVarFixedPoint_rho_zero {ψ : ℝ} {k : ℕ} (hk : 0 < k) (hψ : (k : ℝ) < ψ) :
    IsVarFixedPoint ψ k 0 (ψ / (k : ℝ) - 1) (ψ / (k : ℝ) - 1) := by
  rw [isVarFixedPoint_iff]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hu_pos : 0 < ψ / (k : ℝ) - 1 := by
    rw [sub_pos, one_lt_div hk_pos]
    exact hψ
  refine ⟨hu_pos, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- Evaluation of `varFixedPointV ψ k 0 = ψ / k - 1` in the bag-level regime ($\psi > k > 0$). -/
@[simp]
theorem varFixedPointV_rho_zero {ψ : ℝ} {k : ℕ} (hk : 0 < k) (hψ : (k : ℝ) < ψ) :
    varFixedPointV ψ k 0 = ψ / (k : ℝ) - 1 :=
  ((varFixedPoint_unique hk (Or.inr ⟨rfl, hψ⟩) (isVarFixedPoint_rho_zero hk hψ)).1).symm

/-- Evaluation of `varFixedPointU ψ k 0 = ψ / k - 1` in the bag-level regime ($\psi > k > 0$). -/
@[simp]
theorem varFixedPointU_rho_zero {ψ : ℝ} {k : ℕ} (hk : 0 < k) (hψ : (k : ℝ) < ψ) :
    varFixedPointU ψ k 0 = ψ / (k : ℝ) - 1 :=
  ((varFixedPoint_unique hk (Or.inr ⟨rfl, hψ⟩) (isVarFixedPoint_rho_zero hk hψ)).2).symm

/-- Instance-level specialization ($\rho = 1$, $k > 0$, $\psi > 1$):
$(v_*, u_*) = (k (\psi - 1), \psi - 1)$ satisfies `IsVarFixedPoint ψ k 1`. -/
theorem isVarFixedPoint_rho_one {ψ : ℝ} {k : ℕ} (hk : 0 < k) (hψ : 1 < ψ) :
    IsVarFixedPoint ψ k 1 ((k : ℝ) * (ψ - 1)) (ψ - 1) := by
  rw [isVarFixedPoint_iff]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨by linarith, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- Evaluation of `varFixedPointV ψ k 1 = k * (ψ - 1)` in the instance-level regime. -/
@[simp]
theorem varFixedPointV_rho_one {ψ : ℝ} {k : ℕ} (hk : 0 < k) (hψ : 1 < ψ) :
    varFixedPointV ψ k 1 = (k : ℝ) * (ψ - 1) :=
  ((varFixedPoint_unique hk (Or.inl ⟨zero_lt_one, hψ⟩) (isVarFixedPoint_rho_one hk hψ)).1).symm

/-- Evaluation of `varFixedPointU ψ k 1 = ψ - 1` in the instance-level regime. -/
@[simp]
theorem varFixedPointU_rho_one {ψ : ℝ} {k : ℕ} (hk : 0 < k) (hψ : 1 < ψ) :
    varFixedPointU ψ k 1 = ψ - 1 :=
  ((varFixedPoint_unique hk (Or.inl ⟨zero_lt_one, hψ⟩) (isVarFixedPoint_rho_one hk hψ)).2).symm

/-- Singleton-bag specialization ($k = 1$, $\psi > 1$): $(v_*, u_*) = (\psi - 1, \psi - 1)$
satisfies `IsVarFixedPoint ψ 1 ρ` for every regularization parameter $\rho$. -/
theorem isVarFixedPoint_bagSize_one {ψ ρ : ℝ} (hψ : 1 < ψ) :
    IsVarFixedPoint ψ 1 ρ (ψ - 1) (ψ - 1) := by
  rw [isVarFixedPoint_iff]
  have hψ_pos : 0 < ψ := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hψ1 : 1 + (ψ - 1) = ψ := by ring
    simp only [Nat.cast_one, sub_self, mul_zero, zero_div, add_zero]
    rw [hψ1, div_self hψ_pos.ne']
  · have hψ1 : 1 + (ψ - 1) = ψ := by ring
    simp only [Nat.cast_one, sub_self, mul_zero, zero_div, add_zero]
    rw [hψ1]
    have hnum : ψ * ψ = ψ ^ 2 := by ring
    rw [hnum, div_self (sq_pos_of_pos hψ_pos).ne']

/-- Evaluation of `varFixedPointV ψ 1 ρ = ψ - 1` for singleton bags ($k = 1$, $\rho \ge 0$,
$\psi > 1$). -/
theorem varFixedPointV_bagSize_one {ψ ρ : ℝ} (hρ : 0 ≤ ρ) (hψ : 1 < ψ) :
    varFixedPointV ψ 1 ρ = ψ - 1 := by
  have hreg : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ ((1 : ℕ) : ℝ) < ψ) := by
    rcases eq_or_lt_of_le hρ with rfl | hpos
    · exact Or.inr ⟨rfl, by simpa using hψ⟩
    · exact Or.inl ⟨hpos, hψ⟩
  exact ((varFixedPoint_unique Nat.one_pos hreg (isVarFixedPoint_bagSize_one hψ)).1).symm

/-- Evaluation of `varFixedPointU ψ 1 ρ = ψ - 1` for singleton bags ($k = 1$, $\rho \ge 0$,
$\psi > 1$). -/
theorem varFixedPointU_bagSize_one {ψ ρ : ℝ} (hρ : 0 ≤ ρ) (hψ : 1 < ψ) :
    varFixedPointU ψ 1 ρ = ψ - 1 := by
  have hreg : (0 < ρ ∧ 1 < ψ) ∨ (ρ = 0 ∧ ((1 : ℕ) : ℝ) < ψ) := by
    rcases eq_or_lt_of_le hρ with rfl | hpos
    · exact Or.inr ⟨rfl, by simpa using hψ⟩
    · exact Or.inl ⟨hpos, hψ⟩
  exact ((varFixedPoint_unique Nat.one_pos hreg (isVarFixedPoint_bagSize_one hψ)).2).symm

/-- Instance-level bias fixed point ($\rho = 1$, $k > 1$): $\alpha_* = 1 - \frac{1}{k}$ satisfies
`IsBiasFixedPoint ψ k 1`. -/
theorem isBiasFixedPoint_rho_one {ψ : ℝ} {k : ℕ} (hk : 1 < k) :
    IsBiasFixedPoint ψ k 1 (1 - 1 / (k : ℝ)) := by
  rw [isBiasFixedPoint_iff]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pos, div_lt_one hk_pos]
    exact hk1
  · linarith [one_div_pos.mpr hk_pos]
  · field_simp
    ring

/-- Evaluation of `biasFixedPoint ψ k 1 = 1 - 1 / k` in the instance-level regime. -/
@[simp]
theorem biasFixedPoint_rho_one {ψ : ℝ} {k : ℕ} (hk : 1 < k) (hψ : 1 < ψ) :
    biasFixedPoint ψ k 1 = 1 - 1 / (k : ℝ) :=
  (biasFixedPoint_unique hk zero_lt_one hψ (isBiasFixedPoint_rho_one hk)).symm

/-- Instance-level limiting squared bias ($\rho = 1$, $k > 1$, $\psi > 1$):
$\mathrm{asymptoticBiasFormula}(\psi, k, 1 - \frac{1}{k}) =
(1 - \frac{1}{k}) \bigl(1 + \frac{2 - \psi}{k (\psi - 1)}\bigr)$. -/
theorem asymptoticBiasFormula_rho_one {ψ : ℝ} {k : ℕ} (hk : 1 < k) (hψ : 1 < ψ) :
    asymptoticBiasFormula ψ k (1 - 1 / (k : ℝ)) =
      (1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1))) := by
  have hvu := isVarFixedPoint_rho_one (by omega : 0 < k) hψ
  have hα := isBiasFixedPoint_rho_one (ψ := ψ) hk
  rw [asymptoticBiasFormula_eq_add_div_v hk zero_lt_one hψ hvu hα]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_sub : 0 < (k : ℝ) - 1 := by linarith
  have hψ_sub : 0 < ψ - 1 := by linarith
  field_simp
  ring

/-- Signal-to-noise ratio threshold
$\frac{(k + 1) \psi - k}{(\psi - k) \bigl(\psi (1 - \frac{1}{k}) - 1 + \frac{2}{k}\bigr)}$
separating the regimes where the instance-level estimator has smaller or larger limiting risk than
the bag-level estimator. -/
noncomputable def snrThreshold (ψ : ℝ) (k : ℕ) : ℝ :=
  (((k : ℝ) + 1) * ψ - (k : ℝ)) /
    ((ψ - (k : ℝ)) * (ψ * (1 - 1 / (k : ℝ)) - 1 + 2 / (k : ℝ)))

lemma snrThreshold_def (ψ : ℝ) (k : ℕ) :
    snrThreshold ψ k =
      (((k : ℝ) + 1) * ψ - (k : ℝ)) /
        ((ψ - (k : ℝ)) * (ψ * (1 - 1 / (k : ℝ)) - 1 + 2 / (k : ℝ))) := by rfl

/-- Strict positivity of `snrThreshold ψ k` for $k > 1$ and $\psi > k$. -/
theorem snrThreshold_pos {ψ : ℝ} {k : ℕ} (hk : 1 < k) (hψ : (k : ℝ) < ψ) :
    0 < snrThreshold ψ k := by
  rw [snrThreshold_def]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hnum_pos : 0 < ((k : ℝ) + 1) * ψ - (k : ℝ) := by nlinarith
  have hψk_pos : 0 < ψ - (k : ℝ) := by linarith
  have hfac_pos : 0 < ψ * (1 - 1 / (k : ℝ)) - 1 + 2 / (k : ℝ) := by
    have heq :
        ψ * (1 - 1 / (k : ℝ)) - 1 + 2 / (k : ℝ) =
          (((k : ℝ) - 1) * (ψ - 1) + 1) / (k : ℝ) := by
      field_simp
      ring
    rw [heq]
    have hψ1 : 0 < ψ - 1 := by linarith
    have hk_sub : 0 < (k : ℝ) - 1 := by linarith
    positivity
  positivity

/-- Exact signal-to-noise ratio criterion comparing the limiting prediction risk of the
instance-level estimator against the bag-level estimator for $k > 1$, $\psi > k$, and
$\sigma \neq 0$. -/
theorem asymptoticInstanceRisk_le_bagRisk_iff_modelSNR_le
    {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) {σ ψ : ℝ} {k : ℕ}
    (hk : 1 < k) (hψ : (k : ℝ) < ψ) (hσ : σ ≠ 0) :
    ‖θ₀‖ ^ 2 * ((1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) +
        σ ^ 2 / ((k : ℝ) * (ψ - 1)) ≤
      σ ^ 2 / (ψ / (k : ℝ) - 1) ↔
      modelSNR θ₀ σ ≤ snrThreshold ψ k := by
  rw [modelSNR_apply, snrThreshold_def]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_sub : 0 < (k : ℝ) - 1 := by linarith
  have hψ1 : 0 < ψ - 1 := by linarith
  have hψk : 0 < ψ - (k : ℝ) := by linarith
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  set N₂ := ψ * (1 - 1 / (k : ℝ)) - 1 + 2 / (k : ℝ)
  have hN₂_pos : 0 < N₂ := by
    have heq : N₂ = (((k : ℝ) - 1) * (ψ - 1) + 1) / (k : ℝ) := by
      dsimp [N₂]
      field_simp
      ring
    rw [heq]
    positivity
  have hbias_eq :
      (1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1))) =
        ((k : ℝ) - 1) * N₂ / ((k : ℝ) * (ψ - 1)) := by
    dsimp [N₂]
    field_simp
    ring
  have hvar_diff :
      σ ^ 2 / (ψ / (k : ℝ) - 1) - σ ^ 2 / ((k : ℝ) * (ψ - 1)) =
        σ ^ 2 * (((k : ℝ) - 1) * (((k : ℝ) + 1) * ψ - (k : ℝ))) /
          ((k : ℝ) * (ψ - 1) * (ψ - (k : ℝ))) := by
    field_simp
    ring
  have hscale_pos : 0 < σ ^ 2 * ((k : ℝ) - 1) * N₂ / ((k : ℝ) * (ψ - 1)) := by positivity
  have hdiff_eq :
      σ ^ 2 / (ψ / (k : ℝ) - 1) -
          (‖θ₀‖ ^ 2 * ((1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) +
            σ ^ 2 / ((k : ℝ) * (ψ - 1))) =
        σ ^ 2 * ((k : ℝ) - 1) * N₂ / ((k : ℝ) * (ψ - 1)) *
          ((((k : ℝ) + 1) * ψ - (k : ℝ)) / ((ψ - (k : ℝ)) * N₂) - ‖θ₀‖ ^ 2 / σ ^ 2) := by
    calc
      σ ^ 2 / (ψ / (k : ℝ) - 1) -
          (‖θ₀‖ ^ 2 * ((1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) +
            σ ^ 2 / ((k : ℝ) * (ψ - 1))) =
        (σ ^ 2 / (ψ / (k : ℝ) - 1) - σ ^ 2 / ((k : ℝ) * (ψ - 1))) -
          ‖θ₀‖ ^ 2 * ((1 - 1 / (k : ℝ)) * (1 + (2 - ψ) / ((k : ℝ) * (ψ - 1)))) := by ring
      _ = σ ^ 2 * (((k : ℝ) - 1) * (((k : ℝ) + 1) * ψ - (k : ℝ))) /
            ((k : ℝ) * (ψ - 1) * (ψ - (k : ℝ))) -
          ‖θ₀‖ ^ 2 * (((k : ℝ) - 1) * N₂ / ((k : ℝ) * (ψ - 1))) := by
        rw [hvar_diff, hbias_eq]
      _ = σ ^ 2 * ((k : ℝ) - 1) * N₂ / ((k : ℝ) * (ψ - 1)) *
            ((((k : ℝ) + 1) * ψ - (k : ℝ)) / ((ψ - (k : ℝ)) * N₂) - ‖θ₀‖ ^ 2 / σ ^ 2) := by
        field_simp
  constructor
  · intro hle
    have hnonneg :
        0 ≤ σ ^ 2 * ((k : ℝ) - 1) * N₂ / ((k : ℝ) * (ψ - 1)) *
          ((((k : ℝ) + 1) * ψ - (k : ℝ)) / ((ψ - (k : ℝ)) * N₂) - ‖θ₀‖ ^ 2 / σ ^ 2) := by
      rw [← hdiff_eq]
      linarith
    have hsub_nonneg :
        0 ≤ (((k : ℝ) + 1) * ψ - (k : ℝ)) / ((ψ - (k : ℝ)) * N₂) - ‖θ₀‖ ^ 2 / σ ^ 2 :=
      nonneg_of_mul_nonneg_right hnonneg hscale_pos
    linarith
  · intro hsnr
    have hsub_nonneg :
        0 ≤ (((k : ℝ) + 1) * ψ - (k : ℝ)) / ((ψ - (k : ℝ)) * N₂) - ‖θ₀‖ ^ 2 / σ ^ 2 := by
      linarith
    have hnonneg := mul_nonneg hscale_pos.le hsub_nonneg
    rw [← hdiff_eq] at hnonneg
    linarith

/-- Formulation of the SNR risk comparison directly in terms of `asymptoticBiasFormula`,
`asymptoticVarFormula`, `biasFixedPoint`, and `varFixedPointV`. -/
theorem asymptoticInstanceRisk_le_bagRisk_iff_modelSNR_le'
    {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) {σ ψ : ℝ} {k : ℕ}
    (hk : 1 < k) (hψ : (k : ℝ) < ψ) (hσ : σ ≠ 0) :
    ‖θ₀‖ ^ 2 * asymptoticBiasFormula ψ k (biasFixedPoint ψ k 1) +
        asymptoticVarFormula σ (varFixedPointV ψ k 1) ≤
      asymptoticVarFormula σ (varFixedPointV ψ k 0) ↔
      modelSNR θ₀ σ ≤ snrThreshold ψ k := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hψ1 : 1 < ψ := lt_trans hk1 hψ
  rw [biasFixedPoint_rho_one hk hψ1, asymptoticBiasFormula_rho_one hk hψ1,
    asymptoticVarFormula_apply, asymptoticVarFormula_apply,
    varFixedPointV_rho_one (by omega) hψ1, varFixedPointV_rho_zero (by omega) hψ]
  exact asymptoticInstanceRisk_le_bagRisk_iff_modelSNR_le θ₀ hk hψ hσ

end SpecializationsAndSNR

end Papers.arxiv_2401_11081
