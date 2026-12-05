module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jipei Chen, Victor M. Calo, Quanling Deng,
   "Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems", arXiv:2402.16080,
   https://arxiv.org/abs/2402.16080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2402_16080.AnalyticalEigenpairs1D
public import Papers.arxiv_2402_16080.SobolevAssembly1D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Condition Numbers, Stiffness Reduction Ratios, and Monotonicity Threshold

Formalization of the stiffness reduction ratios, asymptotic limits, 1-parameter family
(`Subsection 4.3`), and analytical eigenvalue monotonicity threshold `η_{M,max} = 5 / 144` of
Jipei Chen, Victor M. Calo, and Quanling Deng,
*Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems* (`arXiv:2402.16080v1`).

## Main declarations

* `Papers.arxiv_2402_16080.condNumber1D`,
  `Papers.arxiv_2402_16080.stiffnessReductionRatio1D`,
  `Papers.arxiv_2402_16080.stiffnessReductionPct1D`: discrete condition number
  `σ_* = λ_{*,max}^h / λ_{*,min}^h`, stiffness reduction ratio `ρ_* = σ / σ_*`, and percentage
  `ϱ_* = 100 (1 - ρ_*⁻¹)` (`\eqref{eq:sr}`).
* `Papers.arxiv_2402_16080.gsfemStiffnessReductionRatio1D`,
  `Papers.arxiv_2402_16080.softfembqStiffnessReductionRatio1D`,
  `Papers.arxiv_2402_16080.gsfembqStiffnessReductionRatio1D`: exact trigonometric stiffness
  reduction ratios `\rho_{gs}(h)`, `\rho_{sq}(h)`, and `\rho_{gsq}(h)`, proved equal to
  `σ / σ_*` for every `2 ≤ N`, with asymptotic limits `17 / 10`, `7 / 4`, and `257 / 160` as
  `N → ∞` (`Filter.Tendsto`), exact asymptotic percentages `700 / 17`, `300 / 7`, `9700 / 257`,
  and the strict hierarchy `ρ_{s,∞} < ρ_{gs,∞} < ρ_{sq,∞}`.
* `Papers.arxiv_2402_16080.remark411EtaK`, `Papers.arxiv_2402_16080.remark411EtaM`,
  `Papers.arxiv_2402_16080.remark411AsympRatio`,
  `Papers.arxiv_2402_16080.tendsto_remark411_stiffnessReductionRatio1D`,
  `Papers.arxiv_2402_16080.remark411AsympRatio_strictAntiOn`: the 1-parameter `O(h⁶)` family
  `η_K(α) = (2α - 1)/12`, `η_M(α) = (5α - 4)/360` (`Subsection 4.3`), its specializations to GSFEM
  (`α = 1`) and SoftFEMBQ (`α = 4/5`), asymptotic limit `(37 - 20α) / (20 - 10α)`, strict
  anti-monotonicity on `(-∞, 2)`, and maximal reduction `37 / 20` at `α = 0`.
* `Papers.arxiv_2402_16080.gsfemDispersionSymbol`,
  `Papers.arxiv_2402_16080.gsfemDispersionSymbol_strictMonoOn`,
  `Papers.arxiv_2402_16080.gsfemEigval1D_strictMono_of_le_threshold`,
  `Papers.arxiv_2402_16080.not_monotone_gsfemDispersionSymbol_of_gt_threshold`,
  `Papers.arxiv_2402_16080.not_monotone_gsfemEigval1D_of_gt_threshold`: proof that for
  `η_K = 1 / 12`, `η_{M,max} = 5 / 144` is the sharp analytical threshold for strict
  monotonicity of the discrete GSFEM eigenvalues.

## Source correspondence

* `gsFEM.tex` (`arXiv:2402.16080v1`):
  * `\label{sec:ana}` (`\eqref{eq:sr}`): `condNumber1D`, `stiffnessReductionRatio1D`,
    `stiffnessReductionPct1D`.
  * `\label{sec:an1}`: `gsfemStiffnessReductionRatio1D`,
    `gsfemStiffnessReductionRatio1D_eq_ratio`, `tendsto_gsfemStiffnessReductionRatio1D`,
    `asymp_stiffness_reduction_summary`.
  * `\label{sec:an2}`: `softfembqStiffnessReductionRatio1D`,
    `softfembqStiffnessReductionRatio1D_eq_ratio`, `tendsto_softfembqStiffnessReductionRatio1D`,
    `asymp_stiffness_reduction_summary`.
  * `Subsection 4.3`: `gsfembqStiffnessReductionRatio1D`,
    `gsfembqStiffnessReductionRatio1D_eq_ratio`, `tendsto_gsfembqStiffnessReductionRatio1D`,
    `remark411EtaK`, `remark411EtaM`, `remark411AsympRatio`, `remark411_identities`,
    `tendsto_remark411_stiffnessReductionRatio1D`, `remark411AsympRatio_strictAntiOn`.
  * `\label{sec:MainResultsGSFEM}`: `gsfemDispersionSymbol`,
    `gsfemDispersionSymbol_strictMonoOn`, `gsfemEigval1D_strictMono_of_le_threshold`,
    `not_monotone_gsfemDispersionSymbol_of_gt_threshold`,
    `not_monotone_gsfemEigval1D_of_gt_threshold`.

## Formalization Notes

None.
-/

public section

open Filter Topology Set

namespace Papers.arxiv_2402_16080

/-! ### 1. Condition Numbers, Stiffness Reduction Ratios, and Asymptotics -/

section StiffnessRatios

/-- Discrete spectral condition number `σ_* := λ_{*,max}^h / λ_{*,min}^h` (`\eqref{eq:sr}`). -/
noncomputable def condNumber1D (lam_min lam_max : ℝ) : ℝ :=
  lam_max / lam_min

/-- Definitional unfolding of `condNumber1D`. -/
theorem condNumber1D_def (lam_min lam_max : ℝ) :
    condNumber1D lam_min lam_max = lam_max / lam_min := by
  rfl

/-- Stiffness reduction ratio `ρ_* := σ / σ_*` (`\eqref{eq:sr}`). -/
noncomputable def stiffnessReductionRatio1D (sigma sigma_star : ℝ) : ℝ :=
  sigma / sigma_star

/-- Definitional unfolding of `stiffnessReductionRatio1D`. -/
theorem stiffnessReductionRatio1D_def (sigma sigma_star : ℝ) :
    stiffnessReductionRatio1D sigma sigma_star = sigma / sigma_star := by
  rfl

/-- Stiffness reduction percentage `ϱ_* := 100 (1 - ρ_*⁻¹)` (`\eqref{eq:sr}`). -/
noncomputable def stiffnessReductionPct1D (rho : ℝ) : ℝ :=
  100 * (1 - rho⁻¹)

/-- Definitional unfolding of `stiffnessReductionPct1D`. -/
theorem stiffnessReductionPct1D_def (rho : ℝ) :
    stiffnessReductionPct1D rho = 100 * (1 - rho⁻¹) := by
  rfl

/-- Closed-form GSFEM stiffness reduction ratio `ρ_{gs}(h)` for `η_K = 1 / 12`, `η_M = 1 / 360`,
with `h = 1 / N`. -/
noncomputable def gsfemStiffnessReductionRatio1D (N : ℕ) : ℝ :=
  let θ := Real.pi / (N : ℝ)
  ((5 + Real.cos θ) / (5 - Real.cos θ)) *
    ((2 + Real.cos θ) / (2 - Real.cos θ)) *
    ((123 - 56 * Real.cos θ + Real.cos (2 * θ)) /
      (123 + 56 * Real.cos θ + Real.cos (2 * θ)))

/-- Definitional unfolding of `gsfemStiffnessReductionRatio1D`. -/
theorem gsfemStiffnessReductionRatio1D_def (N : ℕ) :
    gsfemStiffnessReductionRatio1D N =
      ((5 + Real.cos (Real.pi / (N : ℝ))) / (5 - Real.cos (Real.pi / (N : ℝ)))) *
        ((2 + Real.cos (Real.pi / (N : ℝ))) / (2 - Real.cos (Real.pi / (N : ℝ)))) *
        ((123 - 56 * Real.cos (Real.pi / (N : ℝ)) + Real.cos (2 * (Real.pi / (N : ℝ)))) /
          (123 + 56 * Real.cos (Real.pi / (N : ℝ)) + Real.cos (2 * (Real.pi / (N : ℝ))))) := by
  rfl

/-- Closed-form SoftFEMBQ stiffness reduction ratio `ρ_{sq}(h)` for `η_K = 1 / 20`, `α = 4 / 5`,
with `h = 1 / N`. -/
noncomputable def softfembqStiffnessReductionRatio1D (N : ℕ) : ℝ :=
  let θ := Real.pi / (N : ℝ)
  ((9 + Real.cos θ) / (9 - Real.cos θ)) *
    ((2 + Real.cos θ) / (2 - Real.cos θ)) *
    ((11 - 4 * Real.cos θ) / (11 + 4 * Real.cos θ))

/-- Definitional unfolding of `softfembqStiffnessReductionRatio1D`. -/
theorem softfembqStiffnessReductionRatio1D_def (N : ℕ) :
    softfembqStiffnessReductionRatio1D N =
      ((9 + Real.cos (Real.pi / (N : ℝ))) / (9 - Real.cos (Real.pi / (N : ℝ)))) *
        ((2 + Real.cos (Real.pi / (N : ℝ))) / (2 - Real.cos (Real.pi / (N : ℝ)))) *
        ((11 - 4 * Real.cos (Real.pi / (N : ℝ))) / (11 + 4 * Real.cos (Real.pi / (N : ℝ)))) := by
  rfl

/-- Closed-form GSFEMBQ stiffness reduction ratio `ρ_{gsq}(h)` for `η_K = 31 / 252`,
`η_M = 23 / 3780`, `α = 26 / 21`, with `h = 1 / N` (`Subsection 4.3`). -/
noncomputable def gsfembqStiffnessReductionRatio1D (N : ℕ) : ℝ :=
  let θ := Real.pi / (N : ℝ)
  ((2 + Real.cos θ) / (2 - Real.cos θ)) *
    ((95 + 31 * Real.cos θ) / (95 - 31 * Real.cos θ)) *
    ((1179 - 688 * Real.cos θ + 23 * Real.cos (2 * θ)) /
      (1179 + 688 * Real.cos θ + 23 * Real.cos (2 * θ)))

/-- Definitional unfolding of `gsfembqStiffnessReductionRatio1D`. -/
theorem gsfembqStiffnessReductionRatio1D_def (N : ℕ) :
    gsfembqStiffnessReductionRatio1D N =
      ((2 + Real.cos (Real.pi / (N : ℝ))) / (2 - Real.cos (Real.pi / (N : ℝ)))) *
        ((95 + 31 * Real.cos (Real.pi / (N : ℝ))) / (95 - 31 * Real.cos (Real.pi / (N : ℝ)))) *
        ((1179 - 688 * Real.cos (Real.pi / (N : ℝ)) + 23 * Real.cos (2 * (Real.pi / (N : ℝ)))) /
          (1179 + 688 * Real.cos (Real.pi / (N : ℝ)) +
            23 * Real.cos (2 * (Real.pi / (N : ℝ))))) := by
  rfl

private lemma discreteAngle1D_zero {N : ℕ} (_hN : 2 ≤ N) :
    discreteAngle1D N ⟨0, by omega⟩ = Real.pi / (N : ℝ) := by
  simp [discreteAngle1D_def]

private lemma discreteAngle1D_last {N : ℕ} (hN : 2 ≤ N) :
    discreteAngle1D N ⟨N - 2, by omega⟩ = Real.pi - Real.pi / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [discreteAngle1D_def]
  have hcast : ((N - 2 : ℕ) : ℝ) + 1 = (N : ℝ) - 1 := by
    have : N - 2 + 1 = N - 1 := by omega
    have h1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      have : N - 1 + 1 = N := by omega
      exact_mod_cast this
    have h2 : ((N - 2 + 1 : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  rw [hcast]
  field_simp [hN_pos.ne']

private lemma trig_supplementary_identities (θ : ℝ) :
    Real.cos (Real.pi - θ) = -Real.cos θ ∧
      Real.cos (2 * (Real.pi - θ)) = Real.cos (2 * θ) ∧
      Real.sin ((Real.pi - θ) / 2) ^ 2 = Real.cos (θ / 2) ^ 2 ∧
      Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := by
  refine ⟨Real.cos_pi_sub θ, ?_, ?_, Real.sin_sq_add_cos_sq (θ / 2)⟩
  · have h : 2 * (Real.pi - θ) = 2 * Real.pi - 2 * θ := by ring
    rw [h, Real.cos_two_pi_sub]
  · have h : (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 := by ring
    rw [h, Real.sin_pi_div_two_sub]

private lemma cos_bounds_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    -1 < Real.cos θ ∧ Real.cos θ < 1 := by
  refine ⟨?_, ?_⟩
  · have hlt : Real.cos Real.pi < Real.cos θ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hθ.1) le_rfl hθ.2
    simpa using hlt
  · have hlt : Real.cos θ < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (le_of_lt hθ.2) hθ.1
    simpa using hlt

private lemma ratio_angle_nonvanishing {N : ℕ} (hN : 2 ≤ N) :
    (0 : ℝ) < (N : ℝ) ∧
      Real.sin ((Real.pi / (N : ℝ)) / 2) ≠ 0 ∧
      Real.cos ((Real.pi / (N : ℝ)) / 2) ≠ 0 ∧
      -1 < Real.cos (Real.pi / (N : ℝ)) ∧
      Real.cos (Real.pi / (N : ℝ)) < 1 := by
  have hpi := Real.pi_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_mem : Real.pi / (N : ℝ) ∈ Ioo 0 Real.pi := by
    simpa [discreteAngle1D_zero hN] using discreteAngle1D_mem_Ioo hN ⟨0, by omega⟩
  have hsin_ne : Real.sin ((Real.pi / (N : ℝ)) / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_mem.1]) (by linarith [hθ_mem.2, hpi])).ne'
  have hcos_half_ne : Real.cos ((Real.pi / (N : ℝ)) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1, hpi], by linarith [hθ_mem.2, hpi]⟩).ne'
  obtain ⟨hc_gt, hc_lt⟩ := cos_bounds_of_mem_Ioo hθ_mem
  exact ⟨hN_pos, hsin_ne, hcos_half_ne, hc_gt, hc_lt⟩

private lemma ratio_of_scaled_quotients (K a1 b1 a2 b2 c1 d1 c2 d2 : ℝ)
    (hK : K ≠ 0) (hb1 : b1 ≠ 0) (ha2 : a2 ≠ 0) (hb2 : b2 ≠ 0)
    (hc1 : c1 ≠ 0) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    stiffnessReductionRatio1D
      (condNumber1D (K * (a1 / b1)) (K * (a2 / b2)))
      (condNumber1D (K * (c1 / d1)) (K * (c2 / d2))) =
    (b1 * a2 * c1 * d2) / (a1 * b2 * d1 * c2) := by
  rw [stiffnessReductionRatio1D_def, condNumber1D_def, condNumber1D_def]
  field_simp [hK, hb1, ha2, hb2, hc1, hd1, hd2]

private lemma ratio_of_eigval_quotients_eq_div {N : ℕ} (hN : 2 ≤ N)
    (η_K d1 d2 num den : ℝ) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hden : den ≠ 0)
    (h1 : 1 - 2 * η_K + 2 * η_K * Real.cos (Real.pi / (N : ℝ)) ≠ 0)
    (h2 : 1 - 2 * η_K + 2 * η_K * -Real.cos (Real.pi / (N : ℝ)) ≠ 0)
    (hpoly :
      ((3 + 18 * (0 : ℝ) - 1 + (1 - 24 * 0) * Real.cos (Real.pi / (N : ℝ)) +
          6 * 0 * Real.cos (2 * (Real.pi / (N : ℝ)))) *
        ((1 - 2 * (0 : ℝ) + 2 * 0 * -Real.cos (Real.pi / (N : ℝ))) *
          Real.cos (Real.pi / (N : ℝ) / 2) ^ 2) *
        ((1 - 2 * η_K + 2 * η_K * Real.cos (Real.pi / (N : ℝ))) *
          Real.sin (Real.pi / (N : ℝ) / 2) ^ 2) * d2) * den =
      num *
        (((1 - 2 * (0 : ℝ) + 2 * 0 * Real.cos (Real.pi / (N : ℝ))) *
          Real.sin (Real.pi / (N : ℝ) / 2) ^ 2) *
        (3 + 18 * (0 : ℝ) - 1 + (1 - 24 * 0) * -Real.cos (Real.pi / (N : ℝ)) +
          6 * 0 * Real.cos (2 * (Real.pi / (N : ℝ)))) *
        d1 *
        ((1 - 2 * η_K + 2 * η_K * -Real.cos (Real.pi / (N : ℝ))) *
          Real.cos (Real.pi / (N : ℝ) / 2) ^ 2))) :
    stiffnessReductionRatio1D
      (condNumber1D (gsfembqEigval1D N 0 0 1 ⟨0, by omega⟩)
        (gsfembqEigval1D N 0 0 1 ⟨N - 2, by omega⟩))
      (condNumber1D
        ((12 / uniformMeshSize N ^ 2) *
          (((1 - 2 * η_K + 2 * η_K * Real.cos (discreteAngle1D N ⟨0, by omega⟩)) *
            Real.sin (discreteAngle1D N ⟨0, by omega⟩ / 2) ^ 2) / d1))
        ((12 / uniformMeshSize N ^ 2) *
          (((1 - 2 * η_K + 2 * η_K * Real.cos (discreteAngle1D N ⟨N - 2, by omega⟩)) *
            Real.sin (discreteAngle1D N ⟨N - 2, by omega⟩ / 2) ^ 2) / d2))) =
    num / den := by
  obtain ⟨hN_pos, hsin_ne, hcos_half_ne, hcos_gt, hcos_lt⟩ := ratio_angle_nonvanishing hN
  obtain ⟨hc1, hc2, hs1, _⟩ := trig_supplementary_identities (Real.pi / (N : ℝ))
  rw [gsfembqEigval1D_def, gsfembqEigval1D_def, discreteAngle1D_zero hN, discreteAngle1D_last hN,
    uniformMeshSize_def, hc1, hc2, hs1]
  rw [ratio_of_scaled_quotients _ _ _ _ _ _ _ _ _
    (by positivity) (by linarith) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hcos_half_ne))
    (by linarith) (mul_ne_zero h1 (pow_ne_zero 2 hsin_ne)) hd1 hd2,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by linarith) (pow_ne_zero 2 hsin_ne)) (by linarith)) hd1)
      (mul_ne_zero h2 (pow_ne_zero 2 hcos_half_ne))) hden]
  exact hpoly

/-- **Exact finite-mesh stiffness reduction ratio for GSFEM**:
for every `2 ≤ N`, `σ_{fem} / σ_{gs} = gsfemStiffnessReductionRatio1D N`. -/
theorem gsfemStiffnessReductionRatio1D_eq_ratio {N : ℕ} (hN : 2 ≤ N) :
    stiffnessReductionRatio1D
        (condNumber1D (gsfembqEigval1D N 0 0 1 ⟨0, by omega⟩)
          (gsfembqEigval1D N 0 0 1 ⟨N - 2, by omega⟩))
        (condNumber1D (gsfemEigval1D N (1 / 12) (1 / 360) ⟨0, by omega⟩)
          (gsfemEigval1D N (1 / 12) (1 / 360) ⟨N - 2, by omega⟩)) =
      gsfemStiffnessReductionRatio1D N := by
  obtain ⟨_, _, _, hcos_gt, hcos_lt⟩ := ratio_angle_nonvanishing hN
  let θ := Real.pi / (N : ℝ)
  have h2m : 2 - Real.cos θ ≠ 0 := by linarith
  have h5m : 5 - Real.cos θ ≠ 0 := by linarith
  have hd_p : 0 < 123 + 56 * Real.cos θ + Real.cos (2 * θ) := by
    rw [Real.cos_two_mul]; nlinarith
  obtain ⟨hc1, hc2, _, _⟩ := trig_supplementary_identities θ
  rw [gsfemStiffnessReductionRatio1D_def, gsfemEigval1D_def, gsfemEigval1D_def]
  simp only [discreteAngle1D_zero hN, discreteAngle1D_last hN]
  rw [hc1, hc2]
  conv_rhs => rw [div_mul_div_comm, div_mul_div_comm]
  dsimp [θ] at *
  have hcos2 := Real.neg_one_le_cos (2 * (Real.pi / (N : ℝ)))
  simpa only [discreteAngle1D_zero hN, discreteAngle1D_last hN, hc1] using
    ratio_of_eigval_quotients_eq_div hN
    (η_K := 1 / 12)
    (d1 := 2 + 18 * (1 / 360) + (1 - 24 * (1 / 360)) * Real.cos (Real.pi / (N : ℝ)) +
      6 * (1 / 360) * Real.cos (2 * (Real.pi / (N : ℝ))))
    (d2 := 2 + 18 * (1 / 360) + (1 - 24 * (1 / 360)) * -Real.cos (Real.pi / (N : ℝ)) +
      6 * (1 / 360) * Real.cos (2 * (Real.pi / (N : ℝ))))
    (num := (5 + Real.cos (Real.pi / (N : ℝ))) * (2 + Real.cos (Real.pi / (N : ℝ))) *
      (123 - 56 * Real.cos (Real.pi / (N : ℝ)) + Real.cos (2 * (Real.pi / (N : ℝ)))))
    (den := (5 - Real.cos (Real.pi / (N : ℝ))) * (2 - Real.cos (Real.pi / (N : ℝ))) *
      (123 + 56 * Real.cos (Real.pi / (N : ℝ)) + Real.cos (2 * (Real.pi / (N : ℝ)))))
    (by linarith) (by linarith)
    (mul_ne_zero (mul_ne_zero h5m h2m) hd_p.ne') (by linarith) (by linarith) (by ring)

/-- **Exact finite-mesh stiffness reduction ratio for SoftFEMBQ**:
for every `2 ≤ N`, `σ_{fem} / σ_{sq} = softfembqStiffnessReductionRatio1D N`. -/
theorem softfembqStiffnessReductionRatio1D_eq_ratio {N : ℕ} (hN : 2 ≤ N) :
    stiffnessReductionRatio1D
        (condNumber1D (gsfembqEigval1D N 0 0 1 ⟨0, by omega⟩)
          (gsfembqEigval1D N 0 0 1 ⟨N - 2, by omega⟩))
        (condNumber1D (softfembqEigval1D N (1 / 20) (4 / 5) ⟨0, by omega⟩)
          (softfembqEigval1D N (1 / 20) (4 / 5) ⟨N - 2, by omega⟩)) =
      softfembqStiffnessReductionRatio1D N := by
  obtain ⟨_, _, _, hcos_gt, hcos_lt⟩ := ratio_angle_nonvanishing hN
  let θ := Real.pi / (N : ℝ)
  have h2m : 2 - Real.cos θ ≠ 0 := by linarith
  have h9m : 9 - Real.cos θ ≠ 0 := by linarith
  have h11p : 11 + 4 * Real.cos θ ≠ 0 := by linarith
  obtain ⟨hc1, _, _, _⟩ := trig_supplementary_identities θ
  rw [softfembqStiffnessReductionRatio1D_def, softfembqEigval1D_def, softfembqEigval1D_def]
  simp only [discreteAngle1D_zero hN, discreteAngle1D_last hN]
  rw [hc1]
  conv_rhs => rw [div_mul_div_comm, div_mul_div_comm]
  dsimp [θ] at *
  simpa only [discreteAngle1D_zero hN, discreteAngle1D_last hN, hc1] using
    ratio_of_eigval_quotients_eq_div hN
    (η_K := 1 / 20)
    (d1 := 3 - 4 / 5 + 4 / 5 * Real.cos (Real.pi / (N : ℝ)))
    (d2 := 3 - 4 / 5 + 4 / 5 * -Real.cos (Real.pi / (N : ℝ)))
    (num := (9 + Real.cos (Real.pi / (N : ℝ))) * (2 + Real.cos (Real.pi / (N : ℝ))) *
      (11 - 4 * Real.cos (Real.pi / (N : ℝ))))
    (den := (9 - Real.cos (Real.pi / (N : ℝ))) * (2 - Real.cos (Real.pi / (N : ℝ))) *
      (11 + 4 * Real.cos (Real.pi / (N : ℝ))))
    (by linarith) (by linarith)
    (mul_ne_zero (mul_ne_zero h9m h2m) h11p) (by linarith) (by linarith) (by ring)

/-- **Exact finite-mesh stiffness reduction ratio for GSFEMBQ (`Subsection 4.3`)**:
for every `2 ≤ N`, `σ_{fem} / σ_{gsq} = gsfembqStiffnessReductionRatio1D N`. -/
theorem gsfembqStiffnessReductionRatio1D_eq_ratio {N : ℕ} (hN : 2 ≤ N) :
    stiffnessReductionRatio1D
        (condNumber1D (gsfembqEigval1D N 0 0 1 ⟨0, by omega⟩)
          (gsfembqEigval1D N 0 0 1 ⟨N - 2, by omega⟩))
        (condNumber1D (gsfembqEigval1D N (31 / 252) (23 / 3780) (26 / 21) ⟨0, by omega⟩)
          (gsfembqEigval1D N (31 / 252) (23 / 3780) (26 / 21) ⟨N - 2, by omega⟩)) =
      gsfembqStiffnessReductionRatio1D N := by
  obtain ⟨_, _, _, hcos_gt, hcos_lt⟩ := ratio_angle_nonvanishing hN
  let θ := Real.pi / (N : ℝ)
  have h2m : 2 - Real.cos θ ≠ 0 := by linarith
  have h95m : 95 - 31 * Real.cos θ ≠ 0 := by linarith
  have hd_p : 0 < 1179 + 688 * Real.cos θ + 23 * Real.cos (2 * θ) := by
    rw [Real.cos_two_mul]; nlinarith
  obtain ⟨hc1, hc2, _, _⟩ := trig_supplementary_identities θ
  rw [gsfembqStiffnessReductionRatio1D_def]
  conv_lhs => arg 2; rw [gsfembqEigval1D_def, gsfembqEigval1D_def]
  simp only [discreteAngle1D_zero hN, discreteAngle1D_last hN]
  rw [hc1, hc2]
  conv_rhs => rw [div_mul_div_comm, div_mul_div_comm]
  dsimp [θ] at *
  have hcos2 := Real.neg_one_le_cos (2 * (Real.pi / (N : ℝ)))
  simpa only [discreteAngle1D_zero hN, discreteAngle1D_last hN, hc1] using
    ratio_of_eigval_quotients_eq_div hN
    (η_K := 31 / 252)
    (d1 := 3 + 18 * (23 / 3780) - 26 / 21 +
      (26 / 21 - 24 * (23 / 3780)) * Real.cos (Real.pi / (N : ℝ)) +
      6 * (23 / 3780) * Real.cos (2 * (Real.pi / (N : ℝ))))
    (d2 := 3 + 18 * (23 / 3780) - 26 / 21 +
      (26 / 21 - 24 * (23 / 3780)) * -Real.cos (Real.pi / (N : ℝ)) +
      6 * (23 / 3780) * Real.cos (2 * (Real.pi / (N : ℝ))))
    (num := (2 + Real.cos (Real.pi / (N : ℝ))) * (95 + 31 * Real.cos (Real.pi / (N : ℝ))) *
      (1179 - 688 * Real.cos (Real.pi / (N : ℝ)) + 23 * Real.cos (2 * (Real.pi / (N : ℝ)))))
    (den := (2 - Real.cos (Real.pi / (N : ℝ))) * (95 - 31 * Real.cos (Real.pi / (N : ℝ))) *
      (1179 + 688 * Real.cos (Real.pi / (N : ℝ)) + 23 * Real.cos (2 * (Real.pi / (N : ℝ)))))
    (by linarith) (by linarith)
    (mul_ne_zero (mul_ne_zero h2m h95m) hd_p.ne') (by linarith) (by linarith) (by ring)

private lemma tendsto_pi_div_nat :
    Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- **Asymptotic stiffness reduction ratio of GSFEM**:
`lim_{N → ∞} ρ_{gs}(1 / N) = 17 / 10` (`ϱ_{gs,∞} = 700 / 17 ≈ 41.2%`). -/
theorem tendsto_gsfemStiffnessReductionRatio1D :
    Tendsto gsfemStiffnessReductionRatio1D atTop (nhds (17 / 10)) := by
  let G : ℝ → ℝ := fun θ ↦
    ((5 + Real.cos θ) / (5 - Real.cos θ)) *
      ((2 + Real.cos θ) / (2 - Real.cos θ)) *
      ((123 - 56 * Real.cos θ + Real.cos (2 * θ)) /
        (123 + 56 * Real.cos θ + Real.cos (2 * θ)))
  have hcont : ContinuousAt G 0 := by
    dsimp [G]; fun_prop (disch := norm_num)
  have hG0 : G 0 = 17 / 10 := by dsimp [G]; norm_num
  have heq : gsfemStiffnessReductionRatio1D = G ∘ (fun N : ℕ ↦ Real.pi / (N : ℝ)) := by
    ext N; rfl
  rw [heq, ← hG0]
  exact hcont.tendsto.comp tendsto_pi_div_nat

/-- **Asymptotic stiffness reduction ratio of SoftFEMBQ**:
`lim_{N → ∞} ρ_{sq}(1 / N) = 7 / 4` (`ϱ_{sq,∞} = 300 / 7 ≈ 42.9%`). -/
theorem tendsto_softfembqStiffnessReductionRatio1D :
    Tendsto softfembqStiffnessReductionRatio1D atTop (nhds (7 / 4)) := by
  let G : ℝ → ℝ := fun θ ↦
    ((9 + Real.cos θ) / (9 - Real.cos θ)) *
      ((2 + Real.cos θ) / (2 - Real.cos θ)) *
      ((11 - 4 * Real.cos θ) / (11 + 4 * Real.cos θ))
  have hcont : ContinuousAt G 0 := by
    dsimp [G]; fun_prop (disch := norm_num)
  have hG0 : G 0 = 7 / 4 := by dsimp [G]; norm_num
  have heq : softfembqStiffnessReductionRatio1D = G ∘ (fun N : ℕ ↦ Real.pi / (N : ℝ)) := by
    ext N; rfl
  rw [heq, ← hG0]
  exact hcont.tendsto.comp tendsto_pi_div_nat

/-- **Asymptotic stiffness reduction ratio of GSFEMBQ (`Subsection 4.3`)**:
`lim_{N → ∞} ρ_{gsq}(1 / N) = 257 / 160` (`ϱ_{gsq,∞} = 9700 / 257 ≈ 37.7%`). -/
theorem tendsto_gsfembqStiffnessReductionRatio1D :
    Tendsto gsfembqStiffnessReductionRatio1D atTop (nhds (257 / 160)) := by
  let G : ℝ → ℝ := fun θ ↦
    ((2 + Real.cos θ) / (2 - Real.cos θ)) *
      ((95 + 31 * Real.cos θ) / (95 - 31 * Real.cos θ)) *
      ((1179 - 688 * Real.cos θ + 23 * Real.cos (2 * θ)) /
        (1179 + 688 * Real.cos θ + 23 * Real.cos (2 * θ)))
  have hcont : ContinuousAt G 0 := by
    dsimp [G]; fun_prop (disch := norm_num)
  have hG0 : G 0 = 257 / 160 := by dsimp [G]; norm_num
  have heq : gsfembqStiffnessReductionRatio1D = G ∘ (fun N : ℕ ↦ Real.pi / (N : ℝ)) := by
    ext N; rfl
  rw [heq, ← hG0]
  exact hcont.tendsto.comp tendsto_pi_div_nat

/-- Exact asymptotic stiffness reduction percentages and strict hierarchy
`ρ_{s,∞} = 3/2 < ρ_{gs,∞} = 17/10 < ρ_{sq,∞} = 7/4`. -/
theorem asymp_stiffness_reduction_summary :
    stiffnessReductionPct1D (17 / 10) = 700 / 17 ∧
      stiffnessReductionPct1D (7 / 4) = 300 / 7 ∧
      stiffnessReductionPct1D (257 / 160) = 9700 / 257 ∧
      (3 / 2 : ℝ) < 17 / 10 ∧
      (17 / 10 : ℝ) < 7 / 4 := by
  rw [stiffnessReductionPct1D_def, stiffnessReductionPct1D_def, stiffnessReductionPct1D_def]
  norm_num

end StiffnessRatios

/-! ### 2. One-Parameter Family (`Subsection 4.3`) and Monotonicity Threshold (`5 / 144`) -/

section ParameterFamilyAndMonotonicity

/-- One-parameter `O(h⁶)` softness parameter `η_K(α) = (2α - 1) / 12` (`Subsection 4.3`). -/
noncomputable def remark411EtaK (α : ℝ) : ℝ :=
  (2 * α - 1) / 12

/-- Definitional unfolding of `remark411EtaK`. -/
theorem remark411EtaK_def (α : ℝ) :
    remark411EtaK α = (2 * α - 1) / 12 := by
  rfl

/-- One-parameter `O(h⁶)` mass-softness parameter `η_M(α) = (5α - 4) / 360` (`Subsection 4.3`). -/
noncomputable def remark411EtaM (α : ℝ) : ℝ :=
  (5 * α - 4) / 360

/-- Definitional unfolding of `remark411EtaM`. -/
theorem remark411EtaM_def (α : ℝ) :
    remark411EtaM α = (5 * α - 4) / 360 := by
  rfl

/-- Asymptotic stiffness reduction ratio `ρ_{gsq,∞}(α) = (37 - 20α) / (20 - 10α)` along the
one-parameter family (`Subsection 4.3`). -/
noncomputable def remark411AsympRatio (α : ℝ) : ℝ :=
  (37 - 20 * α) / (20 - 10 * α)

/-- Definitional unfolding of `remark411AsympRatio`. -/
theorem remark411AsympRatio_def (α : ℝ) :
    remark411AsympRatio α = (37 - 20 * α) / (20 - 10 * α) := by
  rfl

/-- Annihilation of the `t²` and `t⁴` relative-error Taylor coefficients along
`(remark411EtaK α, remark411EtaM α, α)` and specializations at `α = 1` (GSFEM),
`α = 4 / 5` (SoftFEMBQ), and `α = 0` (`Subsection 4.3`). -/
theorem remark411_identities (α : ℝ) :
    (-1 / 12 - remark411EtaK α + α / 6 = 0) ∧
      ((1 + 60 * remark411EtaK α - 360 * remark411EtaM α - 10 * α -
        60 * α * remark411EtaK α + 10 * α ^ 2) / 360 = 0) ∧
      (remark411EtaK 1 = 1 / 12 ∧ remark411EtaM 1 = 1 / 360) ∧
      (remark411EtaK (4 / 5) = 1 / 20 ∧ remark411EtaM (4 / 5) = 0) ∧
      (remark411EtaK 0 = -1 / 12 ∧ remark411EtaM 0 = -1 / 90 ∧
        remark411AsympRatio 0 = 37 / 20) := by
  simp only [remark411EtaK_def, remark411EtaM_def, remark411AsympRatio_def]
  refine ⟨by ring, by ring, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- `remark411AsympRatio` is strictly decreasing on `(-∞, 2)` (`Subsection 4.3`). -/
theorem remark411AsympRatio_strictAntiOn : StrictAntiOn remark411AsympRatio (Iio 2) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  rw [remark411AsympRatio_def, remark411AsympRatio_def]
  have hd₁ : 0 < 20 - 10 * α₁ := by linarith [show α₁ < 2 from hα₁]
  have hd₂ : 0 < 20 - 10 * α₂ := by linarith [show α₂ < 2 from hα₂]
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith

/-- **Asymptotic stiffness reduction ratio along the 1-parameter family (`Subsection 4.3`)**:
for every `α < 37 / 20`, `lim_{N → ∞} ρ_{gsq}(1 / N; α) = (37 - 20α) / (20 - 10α)`. -/
theorem tendsto_remark411_stiffnessReductionRatio1D {α : ℝ} (hα : α < 37 / 20) :
    Tendsto
      (fun N : ℕ ↦
        if hN : 2 ≤ N then
          stiffnessReductionRatio1D
            (condNumber1D (gsfembqEigval1D N 0 0 1 ⟨0, by omega⟩)
              (gsfembqEigval1D N 0 0 1 ⟨N - 2, by omega⟩))
            (condNumber1D
              (gsfembqEigval1D N (remark411EtaK α) (remark411EtaM α) α ⟨0, by omega⟩)
              (gsfembqEigval1D N (remark411EtaK α) (remark411EtaM α) α ⟨N - 2, by omega⟩))
        else 0)
      atTop (nhds (remark411AsympRatio α)) := by
  let F : ℝ → ℝ := fun θ ↦
    ((2 + Real.cos θ) / (2 - Real.cos θ)) *
      ((1 - 2 * remark411EtaK α + 2 * remark411EtaK α * Real.cos θ) /
        (1 - 2 * remark411EtaK α - 2 * remark411EtaK α * Real.cos θ)) *
      ((3 + 18 * remark411EtaM α - α - (α - 24 * remark411EtaM α) * Real.cos θ +
          6 * remark411EtaM α * Real.cos (2 * θ)) /
        (3 + 18 * remark411EtaM α - α + (α - 24 * remark411EtaM α) * Real.cos θ +
          6 * remark411EtaM α * Real.cos (2 * θ)))
  have hd1_0 : 2 - Real.cos 0 ≠ 0 := by norm_num
  have hd2_0 : 1 - 2 * remark411EtaK α - 2 * remark411EtaK α * Real.cos 0 ≠ 0 := by
    rw [remark411EtaK_def, Real.cos_zero]; linarith
  have hd2p_0 : 1 - 2 * remark411EtaK α + 2 * remark411EtaK α * Real.cos 0 ≠ 0 := by
    rw [remark411EtaK_def, Real.cos_zero]; linarith
  have hd3_0 :
      3 + 18 * remark411EtaM α - α + (α - 24 * remark411EtaM α) * Real.cos 0 +
        6 * remark411EtaM α * Real.cos (2 * 0) ≠ 0 := by
    rw [remark411EtaM_def, mul_zero, Real.cos_zero]; linarith
  have hd3p_0 :
      3 + 18 * remark411EtaM α - α - (α - 24 * remark411EtaM α) * Real.cos 0 +
        6 * remark411EtaM α * Real.cos (2 * 0) ≠ 0 := by
    rw [remark411EtaM_def, mul_zero, Real.cos_zero]; linarith
  have hcont : ContinuousAt F 0 := by
    dsimp [F]
    fun_prop (disch := assumption)
  have hlim : Tendsto (fun N : ℕ ↦ F (Real.pi / (N : ℝ))) atTop
      (nhds (remark411AsympRatio α)) := by
    have hcomp := hcont.tendsto.comp tendsto_pi_div_nat
    have hF0 : F 0 = remark411AsympRatio α := by
      dsimp [F]
      rw [remark411EtaK_def, remark411EtaM_def, remark411AsympRatio_def, mul_zero, Real.cos_zero]
      rw [div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith))
          (by linarith)]
      ring
    simpa [Function.comp_def, hF0] using hcomp
  have hne1 : ∀ᶠ N : ℕ in atTop, 2 - Real.cos (Real.pi / (N : ℝ)) ≠ 0 :=
    ((continuous_const.sub Real.continuous_cos).continuousAt.tendsto.comp
      tendsto_pi_div_nat).eventually_ne hd1_0
  have hne2 : ∀ᶠ N : ℕ in atTop,
      1 - 2 * remark411EtaK α - 2 * remark411EtaK α * Real.cos (Real.pi / (N : ℝ)) ≠ 0 :=
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).continuousAt.tendsto.comp
      tendsto_pi_div_nat).eventually_ne hd2_0
  have hne2p : ∀ᶠ N : ℕ in atTop,
      1 - 2 * remark411EtaK α + 2 * remark411EtaK α * Real.cos (Real.pi / (N : ℝ)) ≠ 0 :=
    ((continuous_const.add (continuous_const.mul Real.continuous_cos)).continuousAt.tendsto.comp
      tendsto_pi_div_nat).eventually_ne hd2p_0
  have hne3 : ∀ᶠ N : ℕ in atTop,
      3 + 18 * remark411EtaM α - α +
        (α - 24 * remark411EtaM α) * Real.cos (Real.pi / (N : ℝ)) +
        6 * remark411EtaM α * Real.cos (2 * (Real.pi / (N : ℝ))) ≠ 0 := by
    have hc3 : Continuous (fun θ : ℝ ↦
        3 + 18 * remark411EtaM α - α + (α - 24 * remark411EtaM α) * Real.cos θ +
          6 * remark411EtaM α * Real.cos (2 * θ)) := by fun_prop
    exact (hc3.continuousAt.tendsto.comp tendsto_pi_div_nat).eventually_ne hd3_0
  have hne3p : ∀ᶠ N : ℕ in atTop,
      3 + 18 * remark411EtaM α - α -
        (α - 24 * remark411EtaM α) * Real.cos (Real.pi / (N : ℝ)) +
        6 * remark411EtaM α * Real.cos (2 * (Real.pi / (N : ℝ))) ≠ 0 := by
    have hc3p : Continuous (fun θ : ℝ ↦
        3 + 18 * remark411EtaM α - α - (α - 24 * remark411EtaM α) * Real.cos θ +
          6 * remark411EtaM α * Real.cos (2 * θ)) := by fun_prop
    exact (hc3p.continuousAt.tendsto.comp tendsto_pi_div_nat).eventually_ne hd3p_0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hne1, hne2, hne2p, hne3, hne3p] with
    N hN h2m hkm hkp hdm hdp
  simp only [hN, ↓reduceDIte]
  obtain ⟨hN_pos, hsin_ne, hcos_half_ne, hcos_gt, hcos_lt⟩ := ratio_angle_nonvanishing hN
  let θ := Real.pi / (N : ℝ)
  have h2p : 2 + Real.cos θ ≠ 0 := by linarith
  obtain ⟨hc1, hc2, hs1, _⟩ := trig_supplementary_identities θ
  symm
  dsimp [F]
  rw [stiffnessReductionRatio1D_def, condNumber1D_def, condNumber1D_def,
    gsfembqEigval1D_def, gsfembqEigval1D_def, gsfembqEigval1D_def, gsfembqEigval1D_def,
    discreteAngle1D_zero hN, discreteAngle1D_last hN, uniformMeshSize_def, hc1, hc2, hs1]
  dsimp [θ] at *
  have hK : 12 / (1 / (N : ℝ)) ^ 2 ≠ 0 := by positivity
  have hkm' :
      1 - 2 * remark411EtaK α + 2 * remark411EtaK α * -Real.cos (Real.pi / (N : ℝ)) ≠ 0 := by
    convert hkm using 1; ring
  simp only [mul_div_mul_left _ _ hK, div_div_div_eq]
  rw [div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff
      (mul_ne_zero
        (mul_ne_zero (by linarith) (mul_ne_zero (by linarith) (pow_ne_zero 2 hsin_ne)))
        (mul_ne_zero (mul_ne_zero hkm' (pow_ne_zero 2 hcos_half_ne)) hdm))
      (mul_ne_zero (mul_ne_zero h2m hkm) hdm)]
  ring

/-- Normalized GSFEM dispersion symbol at `η_K = 1 / 12`:
`Λ_{gs}(η_M, t) = 12 ((5/6 + (1/6) cos t) sin²(t/2)) /`
`(2 + 18η_M + (1 - 24η_M) cos t + 6η_M cos(2t))` (`Section 5.2.1`). -/
noncomputable def gsfemDispersionSymbol (η_M t : ℝ) : ℝ :=
  12 * (((1 - 2 * (1 / 12) + 2 * (1 / 12) * Real.cos t) * Real.sin (t / 2) ^ 2) /
    (2 + 18 * η_M + (1 - 24 * η_M) * Real.cos t + 6 * η_M * Real.cos (2 * t)))

/-- Definitional unfolding of `gsfemDispersionSymbol`. -/
theorem gsfemDispersionSymbol_def (η_M t : ℝ) :
    gsfemDispersionSymbol η_M t =
      12 * (((1 - 2 * (1 / 12) + 2 * (1 / 12) * Real.cos t) * Real.sin (t / 2) ^ 2) /
        (2 + 18 * η_M + (1 - 24 * η_M) * Real.cos t + 6 * η_M * Real.cos (2 * t))) := by
  rfl

private lemma gsfemDispersionSymbol_eq_cos (η_M t : ℝ) :
    gsfemDispersionSymbol η_M t =
      (5 - 4 * Real.cos t - Real.cos t ^ 2) /
        (2 + 12 * η_M + (1 - 24 * η_M) * Real.cos t + 12 * η_M * Real.cos t ^ 2) := by
  have hsin2 : 2 * Real.sin (t / 2) ^ 2 = 1 - Real.cos t := by
    have hcos : Real.cos t = Real.cos (2 * (t / 2)) := by ring_nf
    rw [hcos, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [gsfemDispersionSymbol_def, Real.cos_two_mul]
  calc 12 * (((1 - 2 * (1 / 12) + 2 * (1 / 12) * Real.cos t) * Real.sin (t / 2) ^ 2) /
        (2 + 18 * η_M + (1 - 24 * η_M) * Real.cos t + 6 * η_M * (2 * Real.cos t ^ 2 - 1)))
      = ((5 + Real.cos t) * (2 * Real.sin (t / 2) ^ 2)) /
          (2 + 12 * η_M + (1 - 24 * η_M) * Real.cos t + 12 * η_M * Real.cos t ^ 2) := by
        ring
    _ = (5 - 4 * Real.cos t - Real.cos t ^ 2) /
          (2 + 12 * η_M + (1 - 24 * η_M) * Real.cos t + 12 * η_M * Real.cos t ^ 2) := by
        rw [hsin2]; ring

/-- **Analytical monotonicity threshold `η_{M,max} = 5 / 144`**:
for `η_K = 1 / 12` and every `0 ≤ η_M ≤ 5 / 144`, `gsfemDispersionSymbol η_M` is strictly
increasing on `(0, π)`. -/
theorem gsfemDispersionSymbol_strictMonoOn {η_M : ℝ} (hη0 : 0 ≤ η_M) (hηmax : η_M ≤ 5 / 144) :
    StrictMonoOn (gsfemDispersionSymbol η_M) (Ioo 0 Real.pi) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [gsfemDispersionSymbol_eq_cos, gsfemDispersionSymbol_eq_cos]
  set x₁ := Real.cos t₁
  set x₂ := Real.cos t₂
  have hx_lt : x₂ < x₁ := Real.cos_lt_cos_of_nonneg_of_le_pi
    (le_of_lt ht₁.1) (le_of_lt ht₂.2) hlt
  obtain ⟨hx₁_gt, hx₁_lt⟩ := cos_bounds_of_mem_Ioo ht₁
  obtain ⟨hx₂_gt, hx₂_lt⟩ := cos_bounds_of_mem_Ioo ht₂
  have hden : ∀ x : ℝ, -1 < x → x < 1 →
      0 < 2 + 12 * η_M + (1 - 24 * η_M) * x + 12 * η_M * x ^ 2 := by
    intro x hxm hxp
    have hrew : 2 + 12 * η_M + (1 - 24 * η_M) * x + 12 * η_M * x ^ 2 =
        (2 + x) + 12 * η_M * (1 - x) ^ 2 := by ring
    rw [hrew]
    have hsq : 0 ≤ 12 * η_M * (1 - x) ^ 2 := by positivity
    linarith
  have hd₁ := hden x₁ hx₁_gt hx₁_lt
  have hd₂ := hden x₂ hx₂_gt hx₂_lt
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hdiff :
      (5 - 4 * x₂ - x₂ ^ 2) * (2 + 12 * η_M + (1 - 24 * η_M) * x₁ + 12 * η_M * x₁ ^ 2) -
        (5 - 4 * x₁ - x₁ ^ 2) * (2 + 12 * η_M + (1 - 24 * η_M) * x₂ + 12 * η_M * x₂ ^ 2) =
      (x₁ - x₂) * ((x₁ + 2) * (x₂ + 2) + 9 -
        72 * η_M * (1 - x₁) * (1 - x₂)) := by ring
  have hfac : 0 < (x₁ + 2) * (x₂ + 2) + 9 - 72 * η_M * (1 - x₁) * (1 - x₂) := by
    have h1 : 1 < x₁ + 2 := by linarith
    have h2 : 1 < x₂ + 2 := by linarith
    have hprod1 : 1 < (x₁ + 2) * (x₂ + 2) := by nlinarith
    have h1x₁ : 0 < 1 - x₁ := by linarith
    have h1x₂ : 0 < 1 - x₂ := by linarith
    have h1x₁_lt : 1 - x₁ < 2 := by linarith
    have h1x₂_lt : 1 - x₂ < 2 := by linarith
    have hprod2 : (1 - x₁) * (1 - x₂) < 4 := by nlinarith
    have h72 : 72 * η_M ≤ 5 / 2 := by linarith
    nlinarith
  have hpos := mul_pos (sub_pos.mpr hx_lt) hfac
  linarith

/-- For every `2 ≤ N` and `0 ≤ η_M ≤ 5 / 144`, the discrete GSFEM eigenvalues
`j ↦ gsfemEigval1D N (1 / 12) η_M j` are strictly increasing. -/
theorem gsfemEigval1D_strictMono_of_le_threshold {N : ℕ} (hN : 2 ≤ N) {η_M : ℝ}
    (hη0 : 0 ≤ η_M) (hηmax : η_M ≤ 5 / 144) :
    StrictMono (gsfemEigval1D N (1 / 12) η_M) := by
  intro j k hjk
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : gsfemEigval1D N (1 / 12) η_M j =
      (1 / uniformMeshSize N ^ 2) * gsfemDispersionSymbol η_M (discreteAngle1D N j) := by
    rw [gsfemEigval1D_def, gsfemDispersionSymbol_def]; ring
  have h2 : gsfemEigval1D N (1 / 12) η_M k =
      (1 / uniformMeshSize N ^ 2) * gsfemDispersionSymbol η_M (discreteAngle1D N k) := by
    rw [gsfemEigval1D_def, gsfemDispersionSymbol_def]; ring
  rw [h1, h2]
  have hang_lt : discreteAngle1D N j < discreteAngle1D N k := by
    rw [discreteAngle1D_def, discreteAngle1D_def]
    have hjk_real : (j.1 : ℝ) + 1 < (k.1 : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hjk
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hjk_real Real.pi_pos) hN_pos
  have hscale : 0 < 1 / uniformMeshSize N ^ 2 := by
    rw [uniformMeshSize_def]; positivity
  exact mul_lt_mul_of_pos_left
    (gsfemDispersionSymbol_strictMonoOn hη0 hηmax
      (discreteAngle1D_mem_Ioo hN j) (discreteAngle1D_mem_Ioo hN k) hang_lt) hscale

/-- **Sharpness of `η_{M,max} = 5 / 144`**:
for every `η_M > 5 / 144`, `gsfemDispersionSymbol η_M` exceeds its `t → π` limit
`8 / (1 + 48 η_M)` on `(0, π)`, violating monotonicity near the upper end of the spectrum. -/
theorem not_monotone_gsfemDispersionSymbol_of_gt_threshold {η_M : ℝ} (hη : 5 / 144 < η_M) :
    ∃ t ∈ Ioo 0 Real.pi, 8 / (1 + 48 * η_M) < gsfemDispersionSymbol η_M t := by
  have hη_pos : 0 < η_M := by linarith
  have hden_pi : 0 < 1 + 48 * η_M := by linarith
  let ε₀ := min (1 / 2 : ℝ) ((288 * η_M - 10) / (2 + 288 * η_M))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε₀_le : ε₀ ≤ 1 / 2 := min_le_left _ _
  let t := Real.pi - Real.arccos (1 - ε₀)
  have h1ε_mem : 1 - ε₀ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have harccos_pos : 0 < Real.arccos (1 - ε₀) :=
    Real.arccos_pos.mpr (by linarith)
  have harccos_lt_pi : Real.arccos (1 - ε₀) < Real.pi :=
    Real.arccos_lt_pi.mpr (by linarith)
  refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
  rw [gsfemDispersionSymbol_eq_cos]
  have hcos_t : Real.cos t = -(1 - ε₀) := by
    dsimp [t]
    rw [Real.cos_pi_sub, Real.cos_arccos h1ε_mem.1 h1ε_mem.2]
  rw [hcos_t]
  have hden_t : 0 < 2 + 12 * η_M + (1 - 24 * η_M) * -(1 - ε₀) + 12 * η_M * (-(1 - ε₀)) ^ 2 := by
    have hrew : 2 + 12 * η_M + (1 - 24 * η_M) * -(1 - ε₀) + 12 * η_M * (-(1 - ε₀)) ^ 2 =
        1 + 48 * η_M + ε₀ * (1 - 48 * η_M + 12 * η_M * ε₀) := by ring
    rw [hrew]
    have hb : ε₀ ≤ (288 * η_M - 10) / (2 + 288 * η_M) := min_le_right _ _
    have hmul : ε₀ * (2 + 288 * η_M) ≤ 288 * η_M - 10 :=
      (le_div_iff₀ (by linarith)).mp hb
    nlinarith
  rw [div_lt_div_iff₀ hden_pi hden_t]
  have hdiff :
      (5 - 4 * -(1 - ε₀) - (-(1 - ε₀)) ^ 2) * (1 + 48 * η_M) -
        8 * (2 + 12 * η_M + (1 - 24 * η_M) * -(1 - ε₀) + 12 * η_M * (-(1 - ε₀)) ^ 2) =
      ε₀ * ((288 * η_M - 10) - ε₀ * (1 + 144 * η_M)) := by ring
  have hb : ε₀ ≤ (288 * η_M - 10) / (2 + 288 * η_M) := min_le_right _ _
  have hmul : ε₀ * (2 + 288 * η_M) ≤ 288 * η_M - 10 :=
    (le_div_iff₀ (by linarith)).mp hb
  have hinner : 0 < (288 * η_M - 10) - ε₀ * (1 + 144 * η_M) := by nlinarith
  have hprod := mul_pos hε₀_pos hinner
  linarith

/-- **Discrete sharpness of `η_{M,max} = 5 / 144`**:
for every `η_M > 5 / 144`, there exists a mesh size `N ≥ 2` for which the discrete GSFEM
eigenvalues `j ↦ gsfemEigval1D N (1 / 12) η_M j` fail to be monotone. -/
theorem not_monotone_gsfemEigval1D_of_gt_threshold {η_M : ℝ} (hη : 5 / 144 < η_M) :
    ∃ N : ℕ, 2 ≤ N ∧ ¬ Monotone (gsfemEigval1D N (1 / 12) η_M) := by
  obtain ⟨t₀, ht₀, hgt⟩ := not_monotone_gsfemDispersionSymbol_of_gt_threshold hη
  have hη_pos : 0 < η_M := by linarith
  have hden_pi : 0 < 1 + 48 * η_M := by linarith
  let L := 8 / (1 + 48 * η_M)
  let M := gsfemDispersionSymbol η_M t₀
  let mid := (L + M) / 2
  have hL_lt : L < mid := by dsimp [mid]; linarith
  have hM_gt : mid < M := by dsimp [mid]; linarith
  have hden_t₀ : 0 < 2 + 12 * η_M + (1 - 24 * η_M) * Real.cos t₀ +
      12 * η_M * Real.cos t₀ ^ 2 := by
    obtain ⟨hx_gt, hx_lt⟩ := cos_bounds_of_mem_Ioo ht₀
    have hrew : 2 + 12 * η_M + (1 - 24 * η_M) * Real.cos t₀ + 12 * η_M * Real.cos t₀ ^ 2 =
        (2 + Real.cos t₀) + 12 * η_M * (1 - Real.cos t₀) ^ 2 := by ring
    rw [hrew]
    have hsq : 0 ≤ 12 * η_M * (1 - Real.cos t₀) ^ 2 := by positivity
    linarith
  have hcont_t₀ : ContinuousAt (gsfemDispersionSymbol η_M) t₀ := by
    have heq : gsfemDispersionSymbol η_M = fun t ↦
        (5 - 4 * Real.cos t - Real.cos t ^ 2) /
          (2 + 12 * η_M + (1 - 24 * η_M) * Real.cos t + 12 * η_M * Real.cos t ^ 2) :=
      funext (gsfemDispersionSymbol_eq_cos η_M)
    rw [heq]
    fun_prop (disch := exact hden_t₀.ne')
  have hcont_pi : ContinuousAt (gsfemDispersionSymbol η_M) Real.pi := by
    have heq : gsfemDispersionSymbol η_M = fun t ↦
        (5 - 4 * Real.cos t - Real.cos t ^ 2) /
          (2 + 12 * η_M + (1 - 24 * η_M) * Real.cos t + 12 * η_M * Real.cos t ^ 2) :=
      funext (gsfemDispersionSymbol_eq_cos η_M)
    rw [heq]
    fun_prop (disch := rw [Real.cos_pi]; linarith)
  have hpi_val : gsfemDispersionSymbol η_M Real.pi = L := by
    rw [gsfemDispersionSymbol_eq_cos, Real.cos_pi]
    dsimp [L]
    rw [div_eq_div_iff (by linarith) hden_pi.ne']
    ring
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp hcont_t₀ (M - mid) (sub_pos.mpr hM_gt)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousAt_iff.mp hcont_pi (mid - L) (sub_pos.mpr hL_lt)
  have hpi_pos := Real.pi_pos
  have hgap_pos : 0 < Real.pi - t₀ := sub_pos.mpr ht₀.2
  have ht₀_pos : 0 < t₀ := ht₀.1
  have hev : ∀ᶠ N : ℕ in atTop,
      Real.pi / (N : ℝ) < δ₁ ∧
        Real.pi / (N : ℝ) < δ₂ ∧
        2 * (Real.pi / (N : ℝ)) < Real.pi - t₀ ∧
        Real.pi / (N : ℝ) ≤ t₀ := by
    have hle0 : ∀ᶠ y : ℝ in nhds 0, y ≤ t₀ := ge_mem_nhds ht₀_pos
    refine ((tendsto_pi_div_nat.eventually (gt_mem_nhds hδ₁_pos)).and
      ((tendsto_pi_div_nat.eventually (gt_mem_nhds hδ₂_pos)).and
      ((((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_pi_div_nat).eventually
        (by simpa using gt_mem_nhds hgap_pos)).and
      (tendsto_pi_div_nat.eventually hle0))))
  obtain ⟨N, hN3, hNδ₁, hNδ₂, hNgap, hNt₀⟩ :=
    ((eventually_ge_atTop 3).and hev).exists
  have hN : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ℝ := t₀ * (N : ℝ) / Real.pi
  have hq_ge1 : 1 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ hpi_pos, one_mul]
    exact (div_le_iff₀ hN_pos).mp hNt₀
  have hq_lt : q < (N : ℝ) - 2 := by
    dsimp [q]
    rw [div_lt_iff₀ hpi_pos]
    have hNgap' : (2 * Real.pi) / (N : ℝ) < Real.pi - t₀ := by
      rw [mul_div_assoc]; exact hNgap
    have hmul : 2 * Real.pi < (Real.pi - t₀) * (N : ℝ) := (div_lt_iff₀ hN_pos).mp hNgap'
    nlinarith
  let k₀ : ℕ := Nat.floor q
  have hk₀_ge1 : 1 ≤ k₀ := Nat.le_floor (by exact_mod_cast hq_ge1)
  have hk₀_le_real : (k₀ : ℝ) ≤ q := Nat.floor_le (by positivity)
  have hk₀_lt_sub2 : k₀ < N - 2 := by
    have hk_lt_real : (k₀ : ℝ) < ((N - 2 : ℕ) : ℝ) := by
      have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        have : N - 2 + 2 = N := by omega
        have h1 : ((N - 2 + 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast this
        push_cast at h1; linarith
      linarith
    exact_mod_cast hk_lt_real
  refine ⟨N, hN, fun hmono ↦ ?_⟩
  let j₁ : Fin (N - 1) := ⟨k₀ - 1, by omega⟩
  let j₂ : Fin (N - 1) := ⟨N - 2, by omega⟩
  have hj_lt : j₁ ≤ j₂ := Fin.le_def.mpr (by dsimp [j₁, j₂]; omega)
  have hdist₁ : dist (discreteAngle1D N j₁) t₀ < δ₁ := by
    rw [Real.dist_eq, abs_lt]
    have h1 : (k₀ - 1 : ℕ) + 1 = k₀ := by omega
    have hang₁ : discreteAngle1D N j₁ = (k₀ : ℝ) * Real.pi / (N : ℝ) := by
      rw [discreteAngle1D_def]
      dsimp [j₁]
      have : (((k₀ - 1 : ℕ) : ℝ) + 1) = (k₀ : ℝ) := by exact_mod_cast h1
      rw [this]
    rw [hang₁]
    have hq_lt_succ : q < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one q
    have hupper : (k₀ : ℝ) * Real.pi / (N : ℝ) ≤ t₀ := by
      rw [div_le_iff₀ hN_pos]
      have := (le_div_iff₀ hpi_pos).mp hk₀_le_real
      linarith
    have hlower : t₀ - Real.pi / (N : ℝ) < (k₀ : ℝ) * Real.pi / (N : ℝ) := by
      have h1' : t₀ < (((k₀ : ℝ) + 1) * Real.pi) / (N : ℝ) := by
        rw [lt_div_iff₀ hN_pos]
        have := (div_lt_iff₀ hpi_pos).mp hq_lt_succ
        linarith
      have h2' : (((k₀ : ℝ) + 1) * Real.pi) / (N : ℝ) =
          (k₀ : ℝ) * Real.pi / (N : ℝ) + Real.pi / (N : ℝ) := by ring
      linarith
    exact ⟨by linarith, by linarith⟩
  have hdist₂ : dist (discreteAngle1D N j₂) Real.pi < δ₂ := by
    rw [discreteAngle1D_last hN, Real.dist_eq]
    have habs : |Real.pi - Real.pi / (N : ℝ) - Real.pi| = Real.pi / (N : ℝ) := by
      have : Real.pi - Real.pi / (N : ℝ) - Real.pi = -(Real.pi / (N : ℝ)) := by ring
      rw [this, abs_neg, abs_of_pos (div_pos hpi_pos hN_pos)]
    rw [habs]
    exact hNδ₂
  have hsym₁ : mid < gsfemDispersionSymbol η_M (discreteAngle1D N j₁) := by
    have := (abs_lt.mp (by simpa [Real.dist_eq, M] using hδ₁ hdist₁)).1
    linarith
  have hsym₂ : gsfemDispersionSymbol η_M (discreteAngle1D N j₂) < mid := by
    have := (abs_lt.mp (by simpa [Real.dist_eq, hpi_val] using hδ₂ hdist₂)).2
    linarith
  have heig_le := hmono hj_lt
  have hscale : 0 < 1 / uniformMeshSize N ^ 2 := by
    rw [uniformMeshSize_def]; positivity
  have h1 : gsfemEigval1D N (1 / 12) η_M j₁ =
      (1 / uniformMeshSize N ^ 2) * gsfemDispersionSymbol η_M (discreteAngle1D N j₁) := by
    rw [gsfemEigval1D_def, gsfemDispersionSymbol_def]; ring
  have h2 : gsfemEigval1D N (1 / 12) η_M j₂ =
      (1 / uniformMeshSize N ^ 2) * gsfemDispersionSymbol η_M (discreteAngle1D N j₂) := by
    rw [gsfemEigval1D_def, gsfemDispersionSymbol_def]; ring
  rw [h1, h2] at heig_le
  have hlt_eig :
      (1 / uniformMeshSize N ^ 2) * gsfemDispersionSymbol η_M (discreteAngle1D N j₂) <
        (1 / uniformMeshSize N ^ 2) * gsfemDispersionSymbol η_M (discreteAngle1D N j₁) :=
    mul_lt_mul_of_pos_left (hsym₂.trans hsym₁) hscale
  linarith

end ParameterFamilyAndMonotonicity

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete end-to-end non-vacuity witness on a 4-element uniform mesh (`N = 4`, Table 1):
simultaneously exhibits the continuous variational eigenpair `(π², √2 sin(πx))` in `H¹₀(0, 1)`,
Sobolev Galerkin stiffness assembly `galerkinStiffness a (hatBasis1DW1p0 hN) = stiffnessMatrix1D 4`,
and genuine positive generalized matrix eigenpairs on `Fin 3 → ℝ` for GSFEM, SoftFEMBQ, and
GSFEMBQ. -/
theorem concrete_four_element_witness :
    ∃ (lam_gs lam_sq lam_gsq : ℝ) (U : Fin 3 → ℝ),
      IsVariationalEigenpair MeasureTheory.volume unitIntervalOpens (fun _ ↦ 1)
        (exactEigenvalue1D 1) (exactEigenfunction1DW1p0 1) ∧
      Matrix.galerkinStiffness (ellipticStiffnessBilinOne MeasureTheory.volume unitIntervalOpens)
        (hatBasis1DW1p0 (by decide : 2 ≤ 4)) = stiffnessMatrix1D 4 ∧
      0 < lam_gs ∧ 0 < lam_sq ∧ 0 < lam_gsq ∧
      IsGenEigenpair
        (softStiffnessMatrix (stiffnessMatrix1D 4) (jumpPenaltyMatrix1D 4) (1 / 12))
        (gsfemMassMatrix (massMatrix1D 4) (scaledJumpPenaltyMatrix1D 4) (1 / 360))
        lam_gs U ∧
      IsGenEigenpair
        (softStiffnessMatrix (stiffnessMatrix1D 4) (jumpPenaltyMatrix1D 4) (1 / 20))
        (softfembqMassMatrix (gaussLegendreMassMatrix1D 4) (gaussLobattoMassMatrix1D 4) (4 / 5))
        lam_sq U ∧
      IsGenEigenpair
        (softStiffnessMatrix (stiffnessMatrix1D 4) (jumpPenaltyMatrix1D 4) (31 / 252))
        (gsfembqMassMatrix (gaussLegendreMassMatrix1D 4) (gaussLobattoMassMatrix1D 4)
          (scaledJumpPenaltyMatrix1D 4) (26 / 21) (23 / 3780))
        lam_gsq U := by
  let j0 : Fin (4 - 1) := ⟨0, by decide⟩
  let U : Fin (4 - 1) → ℝ := scaledSineMode1D 4 1 j0
  refine ⟨gsfemEigval1D 4 (1 / 12) (1 / 360) j0,
    softfembqEigval1D 4 (1 / 20) (4 / 5) j0,
    gsfembqEigval1D 4 (31 / 252) (23 / 3780) (26 / 21) j0,
    U, exactEigenfunction1DW1p0_isVariationalEigenpair (by decide : 1 ≤ 1),
    galerkinStiffness_hatBasis1DW1p0_eq_stiffnessMatrix1D (by decide : 2 ≤ 4),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← gsfembqEigval1D_one]
    exact gsfembqEigval1D_pos (by decide : 2 ≤ 4) (η_K := 1 / 12) (η_M := 1 / 360) (α := 1)
      (by norm_num) (by norm_num) (by norm_num) j0
  · rw [← gsfembqEigval1D_zero]
    exact gsfembqEigval1D_pos (by decide : 2 ≤ 4) (η_K := 1 / 20) (η_M := 0) (α := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num) j0
  · exact gsfembqEigval1D_pos (by decide : 2 ≤ 4) (η_K := 31 / 252) (η_M := 23 / 3780)
      (α := 26 / 21) (by norm_num) (by norm_num) (by norm_num) j0
  · exact gsfem_isGenEigenpair_1d (by decide : 2 ≤ 4) (1 / 12) (1 / 360) one_ne_zero j0
      (gsfem_denom_pos (by decide : 2 ≤ 4) (by norm_num) j0).ne'
  · exact softfembq_isGenEigenpair_1d (by decide : 2 ≤ 4) (1 / 20) (4 / 5) one_ne_zero j0
      (by
        have h := gsfembq_denom_pos (by decide : 2 ≤ 4) (α := 4 / 5) (η_M := 0)
          (by norm_num) (by norm_num) j0
        convert h.ne' using 1; ring)
  · exact gsfembq_isGenEigenpair_1d (by decide : 2 ≤ 4) (31 / 252) (23 / 3780) (26 / 21)
      one_ne_zero j0
      (gsfembq_denom_pos (by decide : 2 ≤ 4) (by norm_num) (by norm_num) j0).ne'

end ConcreteWitnesses

end Papers.arxiv_2402_16080
