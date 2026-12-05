module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Hoekstra, Daan Crommelin, Wouter
   Edeling, "Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics",
   arXiv:2407.14132, https://arxiv.org/abs/2407.14132, DOI:
   https://doi.org/10.1016/j.compfluid.2024.106469. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14132.BarotropicVorticity
public import Papers.arxiv_2407_14132.SpectralDiscretization
public import Papers.arxiv_2407_14132.TauOrthogonalSurrogate

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Disjoint-Band 4-QoI Analytic Tau-Orthogonal Surrogate and Spectral Instantiation

Formalization of the two-disjoint-band 4-QoI block-diagonal linear systems (`main.tex`,
Section 3.1 `lines 382–399` and Appendix C `\label{app:analytic}`,
`lines 834–895`), the closed-form 4-QoI analytic surrogate formula (`lines 883–892`), the
degrees-of-freedom reduction ratio $N_{LF}^2 / d > 1000$ (`line 324`), and a concrete
non-degenerate instantiation on the $65 \times 65$ discrete Fourier grid `GridField2D 65` with
disjoint spectral band filters $\hat{R}_{[0,15]}$ and $\hat{R}_{[16,21]}$, verified under
standard Lean axioms.

## Main declarations

- **Two-disjoint-band 4-QoI block-diagonal linear systems**:
  - `Papers.arxiv_2407_14132.twoBandFilter`,
    `Papers.arxiv_2407_14132.twoBandLinearFilter`,
    `Papers.arxiv_2407_14132.twoBandGrad`,
    `Papers.arxiv_2407_14132.twoBandPatterns`,
    `Papers.arxiv_2407_14132.twoBandCoeff`.
  - `Papers.arxiv_2407_14132.inner_twoBandGrad_eq_zero_of_cross_band`,
    `Papers.arxiv_2407_14132.isTauOrthogonalPatterns_twoBandPatterns`,
    `Papers.arxiv_2407_14132.twoBand_linear_system_iff_eq_twoBandCoeff`,
    `Papers.arxiv_2407_14132.twoBand_linear_system_exists_unique`,
    `Papers.arxiv_2407_14132.twoBand_linear_system_unique_pattern`.
- **Full 4-QoI analytic surrogate formula**:
  - `Papers.arxiv_2407_14132.fourQoIAnalyticForcing`,
    `Papers.arxiv_2407_14132.fourQoIAnalyticForcing_eq_tauForcing`,
    `Papers.arxiv_2407_14132.inner_twoBandGrad_fourQoIAnalyticForcing`,
    `Papers.arxiv_2407_14132.tauSurrogate_tauCoeff_twoBand_eq_neg_fourQoIAnalyticForcing`.
- **Concrete $65 \times 65$ spectral grid instantiation**:
  - `Papers.arxiv_2407_14132.dof_reduction_ratio_gt_thousand`,
    `Papers.arxiv_2407_14132.roundFilterCLM`,
    `Papers.arxiv_2407_14132.lowBandFilter65`,
    `Papers.arxiv_2407_14132.highBandFilter65`,
    `Papers.arxiv_2407_14132.twoBandFilter65`,
    `Papers.arxiv_2407_14132.fourQoIAnalyticForcing65`,
    `Papers.arxiv_2407_14132.fromSpectrum`,
    `Papers.arxiv_2407_14132.witnessPsi65`,
    `Papers.arxiv_2407_14132.witnessOmega65`,
    `Papers.arxiv_2407_14132.bandDiscrim_lowBand_witness65_pos`,
    `Papers.arxiv_2407_14132.bandDiscrim_highBand_witness65_pos`,
    `Papers.arxiv_2407_14132.inner_twoBandGrad_fourQoIAnalyticForcing65_witness`.

## Source correspondence

Coverage of `main.tex`:
- Section 3.1 (`\label{section: TO method}`, `lines 324, 382–399`):
  - Degrees-of-freedom reduction $N_{LF}^2 / d > 1000$ (`line 324`):
    `Papers.arxiv_2407_14132.dof_reduction_ratio_gt_thousand`.
  - $4$-QoI closed linear systems and disjoint-band decoupling (`lines 382–399`):
    `Papers.arxiv_2407_14132.inner_twoBandGrad_eq_zero_of_cross_band`,
    `Papers.arxiv_2407_14132.isTauOrthogonalPatterns_twoBandPatterns`.
- Appendix C (`\label{app:analytic}`, `lines 834–895`):
  - Block-diagonal $3 \times 3$ linear system (`\label{eq:c_1j_2}`, `lines 839–868`):
    `Papers.arxiv_2407_14132.twoBandCoeff`,
    `Papers.arxiv_2407_14132.twoBand_linear_system_iff_eq_twoBandCoeff`,
    `Papers.arxiv_2407_14132.twoBand_linear_system_exists_unique`.
  - Four-QoI basis and gradient vectors (`\label{eq: T and V}`, `lines 872–880`):
    `Papers.arxiv_2407_14132.twoBandFilter`,
    `Papers.arxiv_2407_14132.twoBandGrad`,
    `Papers.arxiv_2407_14132.twoBandPatterns`.
  - Closed-form 4-QoI analytic surrogate (`lines 883–892`):
    `Papers.arxiv_2407_14132.fourQoIAnalyticForcing`,
    `Papers.arxiv_2407_14132.fourQoIAnalyticForcing_eq_tauForcing`,
    `Papers.arxiv_2407_14132.inner_twoBandGrad_fourQoIAnalyticForcing`.

## Formalization Notes

Consistent with `Papers.arxiv_2407_14132.TauOrthogonalSurrogate`, the 4-QoI analytic
surrogate formula in Appendix C (`lines 884–891`) uses the additive forcing sign convention
$+\tilde{r}$ (`\tau_i = +(\mathrm{d}Q_i^u/\mathrm{d}t)/(V_i, R_i P_i)`) and therefore equals
the exact negation of `tauSurrogate (tauCoeff ...)` derived from `\label{eq: tau in terms of dq}`
(`line 371`), as recorded in
`Papers.arxiv_2407_14132.tauSurrogate_tauCoeff_twoBand_eq_neg_fourQoIAnalyticForcing`.
-/

public section

namespace Papers.arxiv_2407_14132

open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### Private Algebraic Helpers -/

private lemma eq_zero_of_two_by_two_hom {S E Z D x y : ℝ}
    (hD_eq : D = 2 * S * Z - 2 * E ^ 2) (hD : D ≠ 0)
    (h1 : S * x + E * y = 0) (h2 : E * x + Z * y = 0) :
    x = 0 ∧ y = 0 := by
  have hdet : S * Z - E ^ 2 ≠ 0 := by
    intro hz
    apply hD
    linarith
  have hx : (S * Z - E ^ 2) * x = 0 := by
    calc
      (S * Z - E ^ 2) * x = Z * (S * x + E * y) - E * (E * x + Z * y) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hy : (S * Z - E ^ 2) * y = 0 := by
    calc
      (S * Z - E ^ 2) * y = -E * (S * x + E * y) + S * (E * x + Z * y) := by ring
      _ = 0 := by rw [h1, h2]; ring
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

private lemma lagrange_sum_sq_diff {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    2 * ((∑ k ∈ s, a k ^ 2) * (∑ j ∈ s, b j ^ 2) - (∑ k ∈ s, a k * b k) ^ 2) =
      ∑ k ∈ s, ∑ j ∈ s, (a k * b j - a j * b k) ^ 2 := by
  have hexp :
      ∑ k ∈ s, ∑ j ∈ s, (a k * b j - a j * b k) ^ 2 =
        ∑ k ∈ s, ∑ j ∈ s, (a k ^ 2 * b j ^ 2 + a j ^ 2 * b k ^ 2 -
          2 * (a k * b k) * (a j * b j)) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
  have hswap :
      (∑ k ∈ s, ∑ j ∈ s, a j ^ 2 * b k ^ 2) = (∑ k ∈ s, a k ^ 2) * (∑ j ∈ s, b j ^ 2) := by
    rw [Finset.sum_comm, ← Finset.sum_mul_sum]
  rw [hswap, sq, ← Finset.mul_sum]
  ring

/-! ### Two-Disjoint-Band 4-QoI Block-Diagonal Linear Systems -/

section TwoBandLinearSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous filter tuple `(R_low, R_low, R_high, R_high)` for the four scale-selective QoIs
$(E_{\mathrm{low}}, Z_{\mathrm{low}}, E_{\mathrm{high}}, Z_{\mathrm{high}})$. -/
def twoBandFilter (R_low R_high : H →L[ℝ] H) : Fin 4 → (H →L[ℝ] H) :=
  ![R_low, R_low, R_high, R_high]

lemma twoBandFilter_def (R_low R_high : H →L[ℝ] H) :
    twoBandFilter R_low R_high = ![R_low, R_low, R_high, R_high] := by
  rfl

@[simp, grind =]
lemma twoBandFilter_zero (R_low R_high : H →L[ℝ] H) :
    twoBandFilter R_low R_high 0 = R_low := by
  rfl

@[simp, grind =]
lemma twoBandFilter_one (R_low R_high : H →L[ℝ] H) :
    twoBandFilter R_low R_high 1 = R_low := by
  rfl

@[simp, grind =]
lemma twoBandFilter_two (R_low R_high : H →L[ℝ] H) :
    twoBandFilter R_low R_high 2 = R_high := by
  rfl

@[simp, grind =]
lemma twoBandFilter_three (R_low R_high : H →L[ℝ] H) :
    twoBandFilter R_low R_high 3 = R_high := by
  rfl

/-- Underlying `ℝ`-linear filter tuple associated with `twoBandFilter R_low R_high`. -/
def twoBandLinearFilter (R_low R_high : H →L[ℝ] H) : Fin 4 → (H →ₗ[ℝ] H) :=
  ![(R_low : H →ₗ[ℝ] H), (R_low : H →ₗ[ℝ] H), (R_high : H →ₗ[ℝ] H), (R_high : H →ₗ[ℝ] H)]

lemma twoBandLinearFilter_def (R_low R_high : H →L[ℝ] H) :
    twoBandLinearFilter R_low R_high =
      ![(R_low : H →ₗ[ℝ] H), (R_low : H →ₗ[ℝ] H),
        (R_high : H →ₗ[ℝ] H), (R_high : H →ₗ[ℝ] H)] := by
  rfl

@[simp, grind =]
lemma twoBandLinearFilter_apply (R_low R_high : H →L[ℝ] H) (i : Fin 4) :
    twoBandLinearFilter R_low R_high i = (twoBandFilter R_low R_high i : H →ₗ[ℝ] H) := by
  fin_cases i <;> rfl

/-- Four QoI gradient vectors
$(V_1, V_2, V_3, V_4) = (-R_{\mathrm{low}}\psi, R_{\mathrm{low}}\omega,
-R_{\mathrm{high}}\psi, R_{\mathrm{high}}\omega)$. -/
def twoBandGrad (R_low R_high : H →L[ℝ] H) (ψ ω : H) : Fin 4 → H :=
  ![-R_low ψ, R_low ω, -R_high ψ, R_high ω]

lemma twoBandGrad_def (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandGrad R_low R_high ψ ω = ![-R_low ψ, R_low ω, -R_high ψ, R_high ω] := by
  rfl

@[simp, grind =]
lemma twoBandGrad_zero (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandGrad R_low R_high ψ ω 0 = -R_low ψ := by
  rfl

@[simp, grind =]
lemma twoBandGrad_one (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandGrad R_low R_high ψ ω 1 = R_low ω := by
  rfl

@[simp, grind =]
lemma twoBandGrad_two (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandGrad R_low R_high ψ ω 2 = -R_high ψ := by
  rfl

@[simp, grind =]
lemma twoBandGrad_three (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandGrad R_low R_high ψ ω 3 = R_high ω := by
  rfl

/-- Compatibility between `twoBandGrad` and `scaleSelectiveGrad` applied to `twoBandFilter`. -/
theorem twoBandGrad_eq_scaleSelectiveGrad (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandGrad R_low R_high ψ ω =
      scaleSelectiveGrad (twoBandFilter R_low R_high) ψ ω := by
  ext i
  fin_cases i <;> simp

/-- Cross-band inner products $\langle V_i, R_i V_j\rangle$ vanish whenever $i \in \{0, 1\}$ and
$j \in \{2, 3\}$ for disjoint filters $R_{\mathrm{low}} \circ R_{\mathrm{high}} = 0$. -/
theorem inner_twoBandGrad_eq_zero_of_low_high
    {R_low R_high : H →L[ℝ] H} (h_disj_lh : R_low.comp R_high = 0)
    (ψ ω : H) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    ⟪twoBandGrad R_low R_high ψ ω i,
      twoBandFilter R_low R_high i (twoBandGrad R_low R_high ψ ω j)⟫_ℝ = 0 := by
  have h0 : ∀ x : H, R_low (R_high x) = 0 := fun x ↦ DFunLike.congr_fun h_disj_lh x
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [map_neg, h0]

/-- Cross-band inner products $\langle V_i, R_i V_j\rangle$ vanish whenever $i \in \{2, 3\}$ and
$j \in \{0, 1\}$ for disjoint filters $R_{\mathrm{high}} \circ R_{\mathrm{low}} = 0$. -/
theorem inner_twoBandGrad_eq_zero_of_high_low
    {R_low R_high : H →L[ℝ] H} (h_disj_hl : R_high.comp R_low = 0)
    (ψ ω : H) {i j : Fin 4} (hi : i = 2 ∨ i = 3) (hj : j = 0 ∨ j = 1) :
    ⟪twoBandGrad R_low R_high ψ ω i,
      twoBandFilter R_low R_high i (twoBandGrad R_low R_high ψ ω j)⟫_ℝ = 0 := by
  have h0 : ∀ x : H, R_high (R_low x) = 0 := fun x ↦ DFunLike.congr_fun h_disj_hl x
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [map_neg, h0]

/-- All cross-band inner products $\langle V_i, R_i V_j\rangle$ between $\{0, 1\}$ and $\{2, 3\}$
vanish when $R_{\mathrm{low}}$ and $R_{\mathrm{high}}$ have zero compositions. -/
theorem inner_twoBandGrad_eq_zero_of_cross_band
    {R_low R_high : H →L[ℝ] H}
    (h_disj_lh : R_low.comp R_high = 0) (h_disj_hl : R_high.comp R_low = 0)
    (ψ ω : H) {i j : Fin 4}
    (hcross : ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
      ((i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1))) :
    ⟪twoBandGrad R_low R_high ψ ω i,
      twoBandFilter R_low R_high i (twoBandGrad R_low R_high ψ ω j)⟫_ℝ = 0 := by
  rcases hcross with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact inner_twoBandGrad_eq_zero_of_low_high h_disj_lh ψ ω hi hj
  · exact inner_twoBandGrad_eq_zero_of_high_low h_disj_hl ψ ω hi hj

/-- Four tau-orthogonal full-field patterns $(P_1, P_2, P_3, P_4)$ formed from the low-band and
high-band single-band orthogonal patterns. -/
noncomputable def twoBandPatterns (R_low R_high : H →L[ℝ] H) (ψ ω : H) : Fin 4 → H :=
  ![bandPattern1 (R_low ψ) (R_low ω), bandPattern2 (R_low ψ) (R_low ω),
    bandPattern1 (R_high ψ) (R_high ω), bandPattern2 (R_high ψ) (R_high ω)]

lemma twoBandPatterns_def (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandPatterns R_low R_high ψ ω =
      ![bandPattern1 (R_low ψ) (R_low ω), bandPattern2 (R_low ψ) (R_low ω),
        bandPattern1 (R_high ψ) (R_high ω), bandPattern2 (R_high ψ) (R_high ω)] := by
  rfl

@[simp, grind =]
lemma twoBandPatterns_zero (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandPatterns R_low R_high ψ ω 0 = bandPattern1 (R_low ψ) (R_low ω) := by
  rfl

@[simp, grind =]
lemma twoBandPatterns_one (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandPatterns R_low R_high ψ ω 1 = bandPattern2 (R_low ψ) (R_low ω) := by
  rfl

@[simp, grind =]
lemma twoBandPatterns_two (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandPatterns R_low R_high ψ ω 2 = bandPattern1 (R_high ψ) (R_high ω) := by
  rfl

@[simp, grind =]
lemma twoBandPatterns_three (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandPatterns R_low R_high ψ ω 3 = bandPattern2 (R_high ψ) (R_high ω) := by
  rfl

private lemma filter_bandPattern1_self {R : H →L[ℝ] H} (hid : R.comp R = R) (ψ ω : H) :
    R (bandPattern1 (R ψ) (R ω)) = bandPattern1 (R ψ) (R ω) := by
  have hR : ∀ x : H, R (R x) = R x := fun x ↦ DFunLike.congr_fun hid x
  rw [bandPattern1_def, map_sub, map_neg, map_smul, hR, hR]

private lemma filter_bandPattern2_self {R : H →L[ℝ] H} (hid : R.comp R = R) (ψ ω : H) :
    R (bandPattern2 (R ψ) (R ω)) = bandPattern2 (R ψ) (R ω) := by
  have hR : ∀ x : H, R (R x) = R x := fun x ↦ DFunLike.congr_fun hid x
  rw [bandPattern2_def, map_add, map_smul, hR, hR]

private lemma filter_bandPattern1_disj {R₁ R₂ : H →L[ℝ] H} (hdisj : R₁.comp R₂ = 0)
    (ψ ω : H) :
    R₁ (bandPattern1 (R₂ ψ) (R₂ ω)) = 0 := by
  have h0 : ∀ x : H, R₁ (R₂ x) = 0 := fun x ↦ DFunLike.congr_fun hdisj x
  rw [bandPattern1_def, map_sub, map_neg, map_smul, h0, h0, neg_zero, smul_zero, sub_self]

private lemma filter_bandPattern2_disj {R₁ R₂ : H →L[ℝ] H} (hdisj : R₁.comp R₂ = 0)
    (ψ ω : H) :
    R₁ (bandPattern2 (R₂ ψ) (R₂ ω)) = 0 := by
  have h0 : ∀ x : H, R₁ (R₂ x) = 0 := fun x ↦ DFunLike.congr_fun hdisj x
  rw [bandPattern2_def, map_add, map_smul, h0, h0, smul_zero, add_zero]

/-- For disjoint idempotent filters $R_{\mathrm{low}}, R_{\mathrm{high}}$ with nonvanishing
band squared stream functions and band enstrophies, `twoBandPatterns` satisfies the full 4-QoI
tau-orthogonality condition `IsTauOrthogonalPatterns`. -/
theorem isTauOrthogonalPatterns_twoBandPatterns
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low) (h_idem_high : R_high.comp R_high = R_high)
    (h_disj_lh : R_low.comp R_high = 0) (h_disj_hl : R_high.comp R_low = 0)
    {ψ ω : H}
    (hZ_low : bandEnstrophy (R_low ω) ≠ 0) (hS_low : bandStreamSq (R_low ψ) ≠ 0)
    (hZ_high : bandEnstrophy (R_high ω) ≠ 0) (hS_high : bandStreamSq (R_high ψ) ≠ 0) :
    IsTauOrthogonalPatterns (twoBandGrad R_low R_high ψ ω)
      (twoBandLinearFilter R_low R_high) (twoBandPatterns R_low R_high ψ ω) := by
  rw [isTauOrthogonalPatterns_iff]
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  · simp [filter_bandPattern2_self h_idem_low, inner_neg_psi_bandPattern2 hS_low]
  · simp [filter_bandPattern1_disj h_disj_lh]
  · simp [filter_bandPattern2_disj h_disj_lh]
  · simp [filter_bandPattern1_self h_idem_low, inner_omega_bandPattern1 hZ_low]
  · simp [filter_bandPattern1_disj h_disj_lh]
  · simp [filter_bandPattern2_disj h_disj_lh]
  · simp [filter_bandPattern1_disj h_disj_hl]
  · simp [filter_bandPattern2_disj h_disj_hl]
  · simp [filter_bandPattern2_self h_idem_high, inner_neg_psi_bandPattern2 hS_high]
  · simp [filter_bandPattern1_disj h_disj_hl]
  · simp [filter_bandPattern2_disj h_disj_hl]
  · simp [filter_bandPattern1_self h_idem_high, inner_omega_bandPattern1 hZ_high]

/-- Block-diagonal $4 \times 4$ orthogonal projection coefficient matrix (`\label{eq:c_1j_2}`,
`lines 840–868`) with unit diagonal entries, same-band projection coefficients `bandProjCoeff12`
and `bandProjCoeff21`, and zero cross-band entries. -/
noncomputable def twoBandCoeff (R_low R_high : H →L[ℝ] H) (ψ ω : H) : Fin 4 → Fin 4 → ℝ :=
  ![![1, bandProjCoeff12 (R_low ψ) (R_low ω), 0, 0],
    ![bandProjCoeff21 (R_low ψ) (R_low ω), 1, 0, 0],
    ![0, 0, 1, bandProjCoeff12 (R_high ψ) (R_high ω)],
    ![0, 0, bandProjCoeff21 (R_high ψ) (R_high ω), 1]]

lemma twoBandCoeff_def (R_low R_high : H →L[ℝ] H) (ψ ω : H) :
    twoBandCoeff R_low R_high ψ ω =
      ![![1, bandProjCoeff12 (R_low ψ) (R_low ω), 0, 0],
        ![bandProjCoeff21 (R_low ψ) (R_low ω), 1, 0, 0],
        ![0, 0, 1, bandProjCoeff12 (R_high ψ) (R_high ω)],
        ![0, 0, bandProjCoeff21 (R_high ψ) (R_high ω), 1]] := by
  rfl

@[simp, grind =]
lemma twoBandCoeff_diag (R_low R_high : H →L[ℝ] H) (ψ ω : H) (i : Fin 4) :
    twoBandCoeff R_low R_high ψ ω i i = 1 := by
  fin_cases i <;> rfl

/-- Each pattern `twoBandPatterns R_low R_high ψ ω i` is the linear combination of the gradient
basis vectors `twoBandGrad` with coefficients `twoBandCoeff R_low R_high ψ ω i`. -/
theorem twoBandPatterns_eq_sum_twoBandCoeff (R_low R_high : H →L[ℝ] H) (ψ ω : H) (i : Fin 4) :
    twoBandPatterns R_low R_high ψ ω i =
      ∑ k, twoBandCoeff R_low R_high ψ ω i k • twoBandGrad R_low R_high ψ ω k := by
  rw [Fin.sum_univ_four]
  fin_cases i
  · simp [twoBandCoeff_def, bandPattern1_eq_linear_comb]
  · simp [twoBandCoeff_def, bandPattern2_eq_linear_comb, add_comm]
  · simp [twoBandCoeff_def, bandPattern1_eq_linear_comb]
  · simp [twoBandCoeff_def, bandPattern2_eq_linear_comb, add_comm]

private lemma inner_same_band_entries {R : H →L[ℝ] H} (hid : R.comp R = R) (ψ ω : H) :
    ⟪-R ψ, -R (R ψ)⟫_ℝ = 2 * bandStreamSq (R ψ) ∧
      ⟪-R ψ, R (R ω)⟫_ℝ = 2 * bandEnergy (R ψ) (R ω) ∧
      ⟪R ω, -R (R ψ)⟫_ℝ = 2 * bandEnergy (R ψ) (R ω) ∧
      ⟪R ω, R (R ω)⟫_ℝ = 2 * bandEnstrophy (R ω) := by
  have hR : ∀ x : H, R (R x) = R x := fun x ↦ DFunLike.congr_fun hid x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR, inner_neg_left, inner_neg_right, neg_neg, bandStreamSq_def]
    ring
  · rw [hR, inner_neg_left, bandEnergy_def]
    ring
  · rw [hR, inner_neg_right, real_inner_comm, bandEnergy_def]
    ring
  · rw [hR, bandEnstrophy_def]
    ring

/-- Exact characterization of the $3 \times 3$ block-diagonal linear system (`\label{eq:c_1j_2}`,
`lines 840–868`): when both band discriminants are nonzero, a normalized coefficient vector
`c : Fin 4 → ℝ` (`c i = 1`) solves `∀ j ≠ i, ⟪V j, R j (∑ k, c k • V k)⟫_ℝ = 0` if and only if
`c = twoBandCoeff R_low R_high ψ ω i` (same-band off-diagonal entry equal to `bandProjCoeff12`
or `bandProjCoeff21` and both cross-band entries equal to `0`). -/
theorem twoBand_linear_system_iff_eq_twoBandCoeff
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low) (h_idem_high : R_high.comp R_high = R_high)
    (h_disj_lh : R_low.comp R_high = 0) (h_disj_hl : R_high.comp R_low = 0)
    {ψ ω : H}
    (hD_low : bandDiscrim (R_low ψ) (R_low ω) ≠ 0)
    (hD_high : bandDiscrim (R_high ψ) (R_high ω) ≠ 0)
    (i : Fin 4) {c : Fin 4 → ℝ} (hci : c i = 1) :
    (∀ j, j ≠ i →
      ⟪twoBandGrad R_low R_high ψ ω j,
        twoBandLinearFilter R_low R_high j
          (∑ k, c k • twoBandGrad R_low R_high ψ ω k)⟫_ℝ = 0) ↔
      c = twoBandCoeff R_low R_high ψ ω i := by
  have hZ_low : bandEnstrophy (R_low ω) ≠ 0 :=
    bandEnstrophy_ne_zero_of_bandDiscrim_ne_zero hD_low
  have hS_low : bandStreamSq (R_low ψ) ≠ 0 :=
    bandStreamSq_ne_zero_of_bandDiscrim_ne_zero hD_low
  have hZ_high : bandEnstrophy (R_high ω) ≠ 0 :=
    bandEnstrophy_ne_zero_of_bandDiscrim_ne_zero hD_high
  have hS_high : bandStreamSq (R_high ψ) ≠ 0 :=
    bandStreamSq_ne_zero_of_bandDiscrim_ne_zero hD_high
  have h0lh : ∀ x : H, R_low (R_high x) = 0 := fun x ↦ DFunLike.congr_fun h_disj_lh x
  have h0hl : ∀ x : H, R_high (R_low x) = 0 := fun x ↦ DFunLike.congr_fun h_disj_hl x
  obtain ⟨hSS_l, hSE_l, hES_l, hZZ_l⟩ := inner_same_band_entries h_idem_low ψ ω
  obtain ⟨hSS_h, hSE_h, hES_h, hZZ_h⟩ := inner_same_band_entries h_idem_high ψ ω
  have hrow : ∀ j : Fin 4,
      ⟪twoBandGrad R_low R_high ψ ω j,
        twoBandLinearFilter R_low R_high j
          (∑ k, c k • twoBandGrad R_low R_high ψ ω k)⟫_ℝ =
        ∑ k, c k * ⟪twoBandGrad R_low R_high ψ ω j,
          twoBandFilter R_low R_high j (twoBandGrad R_low R_high ψ ω k)⟫_ℝ := by
    intro j
    rw [twoBandLinearFilter_apply, ContinuousLinearMap.coe_coe, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, real_inner_smul_right]
  have hr0 :
      ⟪twoBandGrad R_low R_high ψ ω 0,
        twoBandLinearFilter R_low R_high 0
          (∑ k, c k • twoBandGrad R_low R_high ψ ω k)⟫_ℝ =
        2 * bandStreamSq (R_low ψ) * c 0 + 2 * bandEnergy (R_low ψ) (R_low ω) * c 1 := by
    rw [hrow 0, Fin.sum_univ_four]
    simp only [twoBandGrad_zero, twoBandGrad_one, twoBandGrad_two, twoBandGrad_three,
      twoBandFilter_zero, map_neg, h0lh, neg_zero, inner_zero_right, mul_zero, add_zero,
      hSS_l, hSE_l]
    ring
  have hr1 :
      ⟪twoBandGrad R_low R_high ψ ω 1,
        twoBandLinearFilter R_low R_high 1
          (∑ k, c k • twoBandGrad R_low R_high ψ ω k)⟫_ℝ =
        2 * bandEnergy (R_low ψ) (R_low ω) * c 0 + 2 * bandEnstrophy (R_low ω) * c 1 := by
    rw [hrow 1, Fin.sum_univ_four]
    simp only [twoBandGrad_zero, twoBandGrad_one, twoBandGrad_two, twoBandGrad_three,
      twoBandFilter_one, map_neg, h0lh, neg_zero, inner_zero_right, mul_zero, add_zero,
      hES_l, hZZ_l]
    ring
  have hr2 :
      ⟪twoBandGrad R_low R_high ψ ω 2,
        twoBandLinearFilter R_low R_high 2
          (∑ k, c k • twoBandGrad R_low R_high ψ ω k)⟫_ℝ =
        2 * bandStreamSq (R_high ψ) * c 2 + 2 * bandEnergy (R_high ψ) (R_high ω) * c 3 := by
    rw [hrow 2, Fin.sum_univ_four]
    simp only [twoBandGrad_zero, twoBandGrad_one, twoBandGrad_two, twoBandGrad_three,
      twoBandFilter_two, map_neg, h0hl, neg_zero, inner_zero_right, mul_zero, zero_add,
      hSS_h, hSE_h]
    ring
  have hr3 :
      ⟪twoBandGrad R_low R_high ψ ω 3,
        twoBandLinearFilter R_low R_high 3
          (∑ k, c k • twoBandGrad R_low R_high ψ ω k)⟫_ℝ =
        2 * bandEnergy (R_high ψ) (R_high ω) * c 2 + 2 * bandEnstrophy (R_high ω) * c 3 := by
    rw [hrow 3, Fin.sum_univ_four]
    simp only [twoBandGrad_zero, twoBandGrad_one, twoBandGrad_two, twoBandGrad_three,
      twoBandFilter_three, map_neg, h0hl, neg_zero, inner_zero_right, mul_zero, zero_add,
      hES_h, hZZ_h]
    ring
  have hiff0 (P : Fin 4 → Prop) : (∀ j : Fin 4, j ≠ 0 → P j) ↔ P 1 ∧ P 2 ∧ P 3 :=
    ⟨fun h ↦ ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩,
      fun ⟨h1, h2, h3⟩ j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩
  have hiff1 (P : Fin 4 → Prop) : (∀ j : Fin 4, j ≠ 1 → P j) ↔ P 0 ∧ P 2 ∧ P 3 :=
    ⟨fun h ↦ ⟨h 0 (by decide), h 2 (by decide), h 3 (by decide)⟩,
      fun ⟨h0, h2, h3⟩ j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩
  have hiff2 (P : Fin 4 → Prop) : (∀ j : Fin 4, j ≠ 2 → P j) ↔ P 0 ∧ P 1 ∧ P 3 :=
    ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide)⟩,
      fun ⟨h0, h1, h3⟩ j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩
  have hiff3 (P : Fin 4 → Prop) : (∀ j : Fin 4, j ≠ 3 → P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩,
      fun ⟨h0, h1, h2⟩ j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with
    rfl | rfl | rfl | rfl
  · rw [hiff0, hr1, hr2, hr3, hci]
    constructor
    · rintro ⟨heq1, heq2, heq3⟩
      have hc1 : c 1 = bandProjCoeff12 (R_low ψ) (R_low ω) := by
        rw [bandProjCoeff12_def, eq_div_iff hZ_low]
        linarith
      obtain ⟨hc2, hc3⟩ := eq_zero_of_two_by_two_hom (x := c 2) (y := c 3)
        (bandDiscrim_def _ _) hD_high (by linarith) (by linarith)
      ext k
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with
        rfl | rfl | rfl | rfl
      · exact hci
      · exact hc1
      · exact hc2
      · exact hc3
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · change 2 * bandEnergy (R_low ψ) (R_low ω) * 1 +
            2 * bandEnstrophy (R_low ω) * bandProjCoeff12 (R_low ψ) (R_low ω) = 0
        rw [bandProjCoeff12_def]
        field_simp [hZ_low]
        ring
      · change 2 * bandStreamSq (R_high ψ) * 0 + 2 * bandEnergy (R_high ψ) (R_high ω) * 0 = 0
        ring
      · change 2 * bandEnergy (R_high ψ) (R_high ω) * 0 + 2 * bandEnstrophy (R_high ω) * 0 = 0
        ring
  · rw [hiff1, hr0, hr2, hr3, hci]
    constructor
    · rintro ⟨heq0, heq2, heq3⟩
      have hc0 : c 0 = bandProjCoeff21 (R_low ψ) (R_low ω) := by
        rw [bandProjCoeff21_def, eq_div_iff hS_low]
        linarith
      obtain ⟨hc2, hc3⟩ := eq_zero_of_two_by_two_hom (x := c 2) (y := c 3)
        (bandDiscrim_def _ _) hD_high (by linarith) (by linarith)
      ext k
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with
        rfl | rfl | rfl | rfl
      · exact hc0
      · exact hci
      · exact hc2
      · exact hc3
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · change 2 * bandStreamSq (R_low ψ) * bandProjCoeff21 (R_low ψ) (R_low ω) +
            2 * bandEnergy (R_low ψ) (R_low ω) * 1 = 0
        rw [bandProjCoeff21_def]
        field_simp [hS_low]
        ring
      · change 2 * bandStreamSq (R_high ψ) * 0 + 2 * bandEnergy (R_high ψ) (R_high ω) * 0 = 0
        ring
      · change 2 * bandEnergy (R_high ψ) (R_high ω) * 0 + 2 * bandEnstrophy (R_high ω) * 0 = 0
        ring
  · rw [hiff2, hr0, hr1, hr3, hci]
    constructor
    · rintro ⟨heq0, heq1, heq3⟩
      obtain ⟨hc0, hc1⟩ := eq_zero_of_two_by_two_hom (x := c 0) (y := c 1)
        (bandDiscrim_def _ _) hD_low (by linarith) (by linarith)
      have hc3 : c 3 = bandProjCoeff12 (R_high ψ) (R_high ω) := by
        rw [bandProjCoeff12_def, eq_div_iff hZ_high]
        linarith
      ext k
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with
        rfl | rfl | rfl | rfl
      · exact hc0
      · exact hc1
      · exact hci
      · exact hc3
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · change 2 * bandStreamSq (R_low ψ) * 0 + 2 * bandEnergy (R_low ψ) (R_low ω) * 0 = 0
        ring
      · change 2 * bandEnergy (R_low ψ) (R_low ω) * 0 + 2 * bandEnstrophy (R_low ω) * 0 = 0
        ring
      · change 2 * bandEnergy (R_high ψ) (R_high ω) * 1 +
            2 * bandEnstrophy (R_high ω) * bandProjCoeff12 (R_high ψ) (R_high ω) = 0
        rw [bandProjCoeff12_def]
        field_simp [hZ_high]
        ring
  · rw [hiff3, hr0, hr1, hr2, hci]
    constructor
    · rintro ⟨heq0, heq1, heq2⟩
      obtain ⟨hc0, hc1⟩ := eq_zero_of_two_by_two_hom (x := c 0) (y := c 1)
        (bandDiscrim_def _ _) hD_low (by linarith) (by linarith)
      have hc2 : c 2 = bandProjCoeff21 (R_high ψ) (R_high ω) := by
        rw [bandProjCoeff21_def, eq_div_iff hS_high]
        linarith
      ext k
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with
        rfl | rfl | rfl | rfl
      · exact hc0
      · exact hc1
      · exact hc2
      · exact hci
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · change 2 * bandStreamSq (R_low ψ) * 0 + 2 * bandEnergy (R_low ψ) (R_low ω) * 0 = 0
        ring
      · change 2 * bandEnergy (R_low ψ) (R_low ω) * 0 + 2 * bandEnstrophy (R_low ω) * 0 = 0
        ring
      · change 2 * bandStreamSq (R_high ψ) * bandProjCoeff21 (R_high ψ) (R_high ω) +
            2 * bandEnergy (R_high ψ) (R_high ω) * 1 = 0
        rw [bandProjCoeff21_def]
        field_simp [hS_high]
        ring

/-- Existence and uniqueness (`\label{eq:c_1j_2}`, `lines 840–868`) of the normalized solution
vector `c : Fin 4 → ℝ` (`c i = 1`) to the $3 \times 3$ block-diagonal linear system for each
$i \in \mathrm{Fin}\,4$ when both band discriminants are nonzero. -/
theorem twoBand_linear_system_exists_unique
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low) (h_idem_high : R_high.comp R_high = R_high)
    (h_disj_lh : R_low.comp R_high = 0) (h_disj_hl : R_high.comp R_low = 0)
    {ψ ω : H}
    (hD_low : bandDiscrim (R_low ψ) (R_low ω) ≠ 0)
    (hD_high : bandDiscrim (R_high ψ) (R_high ω) ≠ 0)
    (i : Fin 4) :
    ∃! c : Fin 4 → ℝ, c i = 1 ∧
      ∀ j, j ≠ i →
        ⟪twoBandGrad R_low R_high ψ ω j,
          twoBandLinearFilter R_low R_high j
            (∑ k, c k • twoBandGrad R_low R_high ψ ω k)⟫_ℝ = 0 := by
  refine ⟨twoBandCoeff R_low R_high ψ ω i, ⟨twoBandCoeff_diag R_low R_high ψ ω i, ?_⟩, ?_⟩
  · exact (twoBand_linear_system_iff_eq_twoBandCoeff h_idem_low h_idem_high h_disj_lh h_disj_hl
      hD_low hD_high i (twoBandCoeff_diag R_low R_high ψ ω i)).mpr rfl
  · rintro c ⟨hci, hsys⟩
    exact (twoBand_linear_system_iff_eq_twoBandCoeff h_idem_low h_idem_high h_disj_lh h_disj_hl
      hD_low hD_high i hci).mp hsys

/-- Uniqueness of the `i`-th tau-orthogonal pattern: any normalized linear combination
$P_i = \sum_k c_k V_k$ ($c_i = 1$) satisfying $\langle V_j, R_j P_i\rangle = 0$ for all $j \neq i$
must equal `twoBandPatterns R_low R_high ψ ω i`. -/
theorem twoBand_linear_system_unique_pattern
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low) (h_idem_high : R_high.comp R_high = R_high)
    (h_disj_lh : R_low.comp R_high = 0) (h_disj_hl : R_high.comp R_low = 0)
    {ψ ω : H}
    (hD_low : bandDiscrim (R_low ψ) (R_low ω) ≠ 0)
    (hD_high : bandDiscrim (R_high ψ) (R_high ω) ≠ 0)
    (i : Fin 4) {c : Fin 4 → ℝ} (hci : c i = 1)
    (hsys : ∀ j, j ≠ i →
      ⟪twoBandGrad R_low R_high ψ ω j,
        twoBandLinearFilter R_low R_high j
          (∑ k, c k • twoBandGrad R_low R_high ψ ω k)⟫_ℝ = 0) :
    (∑ k, c k • twoBandGrad R_low R_high ψ ω k) =
      twoBandPatterns R_low R_high ψ ω i := by
  have hc := (twoBand_linear_system_iff_eq_twoBandCoeff h_idem_low h_idem_high h_disj_lh h_disj_hl
    hD_low hD_high i hci).mp hsys
  rw [hc, ← twoBandPatterns_eq_sum_twoBandCoeff]

end TwoBandLinearSystem

/-! ### Full 4-QoI Analytic Surrogate Formula -/

section FourQoIAnalytic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-form 4-QoI analytic tau-orthogonal surrogate forcing (`lines 883–892`) decomposing
into the sum of the low-band and high-band analytic forcing terms. -/
noncomputable def fourQoIAnalyticForcing (R_low R_high : H →L[ℝ] H)
    (dQ : Fin 4 → ℝ) (ψ ω : H) : H :=
  bandAnalyticForcing (dQ 0) (dQ 1) (R_low ψ) (R_low ω) +
    bandAnalyticForcing (dQ 2) (dQ 3) (R_high ψ) (R_high ω)

lemma fourQoIAnalyticForcing_def (R_low R_high : H →L[ℝ] H)
    (dQ : Fin 4 → ℝ) (ψ ω : H) :
    fourQoIAnalyticForcing R_low R_high dQ ψ ω =
      bandAnalyticForcing (dQ 0) (dQ 1) (R_low ψ) (R_low ω) +
        bandAnalyticForcing (dQ 2) (dQ 3) (R_high ψ) (R_high ω) := by
  rfl

/-- Equivalence between `fourQoIAnalyticForcing` and the general 4-QoI additive-forcing surrogate
`tauSurrogate (tauForcingCoeff dQ V P R) P` whenever both band discriminants are nonzero. -/
theorem fourQoIAnalyticForcing_eq_tauForcing
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low) (h_idem_high : R_high.comp R_high = R_high)
    {ψ ω : H}
    (hD_low : bandDiscrim (R_low ψ) (R_low ω) ≠ 0)
    (hD_high : bandDiscrim (R_high ψ) (R_high ω) ≠ 0)
    (dQ : Fin 4 → ℝ) :
    fourQoIAnalyticForcing R_low R_high dQ ψ ω =
      tauSurrogate
        (tauForcingCoeff dQ (twoBandGrad R_low R_high ψ ω)
          (twoBandPatterns R_low R_high ψ ω) (twoBandLinearFilter R_low R_high))
        (twoBandPatterns R_low R_high ψ ω) := by
  rw [fourQoIAnalyticForcing_def, bandAnalyticForcing_eq_tauForcing hD_low,
    bandAnalyticForcing_eq_tauForcing hD_high, tauSurrogate_def, Fin.sum_univ_four]
  simp only [tauForcingCoeff_apply, twoBandGrad_zero, twoBandGrad_one, twoBandGrad_two,
    twoBandGrad_three, twoBandPatterns_zero, twoBandPatterns_one, twoBandPatterns_two,
    twoBandPatterns_three, twoBandLinearFilter_apply, twoBandFilter_zero, twoBandFilter_one,
    twoBandFilter_two, twoBandFilter_three, ContinuousLinearMap.coe_coe,
    filter_bandPattern1_self h_idem_low, filter_bandPattern2_self h_idem_low,
    filter_bandPattern1_self h_idem_high, filter_bandPattern2_self h_idem_high, add_assoc]

/-- Exact reproduction of all 4 QoI tendencies
$\langle V_i, R_i \tilde{r}_{\mathrm{analytic}}\rangle = \mathrm{d}Q_i$ (`i : Fin 4`) when
$R_{\mathrm{low}}$ and $R_{\mathrm{high}}$ are disjoint idempotent filters and both band
discriminants are nonzero. -/
theorem inner_twoBandGrad_fourQoIAnalyticForcing
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low) (h_idem_high : R_high.comp R_high = R_high)
    (h_disj_lh : R_low.comp R_high = 0) (h_disj_hl : R_high.comp R_low = 0)
    {ψ ω : H}
    (hD_low : bandDiscrim (R_low ψ) (R_low ω) ≠ 0)
    (hD_high : bandDiscrim (R_high ψ) (R_high ω) ≠ 0)
    (dQ : Fin 4 → ℝ) (i : Fin 4) :
    ⟪twoBandGrad R_low R_high ψ ω i,
      twoBandFilter R_low R_high i (fourQoIAnalyticForcing R_low R_high dQ ψ ω)⟫_ℝ = dQ i := by
  have h_low_self :
      R_low (bandAnalyticForcing (dQ 0) (dQ 1) (R_low ψ) (R_low ω)) =
        bandAnalyticForcing (dQ 0) (dQ 1) (R_low ψ) (R_low ω) := by
    rw [bandAnalyticForcing_eq_tauForcing hD_low, map_add, map_smul, map_smul,
      filter_bandPattern1_self h_idem_low, filter_bandPattern2_self h_idem_low]
  have h_high_self :
      R_high (bandAnalyticForcing (dQ 2) (dQ 3) (R_high ψ) (R_high ω)) =
        bandAnalyticForcing (dQ 2) (dQ 3) (R_high ψ) (R_high ω) := by
    rw [bandAnalyticForcing_eq_tauForcing hD_high, map_add, map_smul, map_smul,
      filter_bandPattern1_self h_idem_high, filter_bandPattern2_self h_idem_high]
  have h_lh_zero :
      R_low (bandAnalyticForcing (dQ 2) (dQ 3) (R_high ψ) (R_high ω)) = 0 := by
    rw [bandAnalyticForcing_eq_tauForcing hD_high, map_add, map_smul, map_smul,
      filter_bandPattern1_disj h_disj_lh, filter_bandPattern2_disj h_disj_lh,
      smul_zero, smul_zero, add_zero]
  have h_hl_zero :
      R_high (bandAnalyticForcing (dQ 0) (dQ 1) (R_low ψ) (R_low ω)) = 0 := by
    rw [bandAnalyticForcing_eq_tauForcing hD_low, map_add, map_smul, map_smul,
      filter_bandPattern1_disj h_disj_hl, filter_bandPattern2_disj h_disj_hl,
      smul_zero, smul_zero, add_zero]
  fin_cases i
  · simp [fourQoIAnalyticForcing_def, map_add, h_low_self, h_lh_zero,
      inner_neg_psi_bandAnalyticForcing hD_low]
  · simp [fourQoIAnalyticForcing_def, map_add, h_low_self, h_lh_zero,
      inner_omega_bandAnalyticForcing hD_low]
  · simp [fourQoIAnalyticForcing_def, map_add, h_high_self, h_hl_zero,
      inner_neg_psi_bandAnalyticForcing hD_high]
  · simp [fourQoIAnalyticForcing_def, map_add, h_high_self, h_hl_zero,
      inner_omega_bandAnalyticForcing hD_high]

/-- Sign relation on the full 4-QoI system: the subtractive-SGS surrogate built with `tauCoeff`
is the exact negation of `fourQoIAnalyticForcing`. -/
theorem tauSurrogate_tauCoeff_twoBand_eq_neg_fourQoIAnalyticForcing
    {R_low R_high : H →L[ℝ] H}
    (h_idem_low : R_low.comp R_low = R_low) (h_idem_high : R_high.comp R_high = R_high)
    {ψ ω : H}
    (hD_low : bandDiscrim (R_low ψ) (R_low ω) ≠ 0)
    (hD_high : bandDiscrim (R_high ψ) (R_high ω) ≠ 0)
    (dQ : Fin 4 → ℝ) :
    tauSurrogate
        (tauCoeff dQ (twoBandGrad R_low R_high ψ ω)
          (twoBandPatterns R_low R_high ψ ω) (twoBandLinearFilter R_low R_high))
        (twoBandPatterns R_low R_high ψ ω) =
      -fourQoIAnalyticForcing R_low R_high dQ ψ ω := by
  rw [fourQoIAnalyticForcing_eq_tauForcing h_idem_low h_idem_high hD_low hD_high,
    tauSurrogate_tauForcingCoeff_eq_neg_tauCoeff, neg_neg]

end FourQoIAnalytic

/-! ### Concrete $65 \times 65$ Spectral Grid Instantiation -/

section ConcreteSpectral65

private lemma odd65 : 65 % 2 = 1 := by decide

/-- Dimensionality-reduction inequality (`main.tex`, `line 324`): on the low-fidelity $65 \times 65$
grid with $d = 4$ QoIs, the degrees-of-freedom reduction ratio satisfies $N_{LF}^2 / d > 1000$. -/
theorem dof_reduction_ratio_gt_thousand : (1000 : ℝ) < (nLF : ℝ) ^ 2 / 4 := by
  rw [nLF_def]
  norm_num

/-- Continuous linear operator realization of the round scale-selective spectral filter
$\hat{R}_{[l,m]}$ on `GridField2D N`. -/
noncomputable def roundFilterCLM (N l m : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    GridField2D N →L[ℝ] GridField2D N :=
  (roundFilter N l m hodd).mkContinuous 1 fun f ↦ by
    rw [one_mul, roundFilter_def]
    refine norm_spectralFilter_le (roundMask_neg hodd) (fun k ↦ ?_) f
    simp only [roundMask_apply]
    split_ifs <;> norm_num

@[simp, grind =]
lemma roundFilterCLM_apply (N l m : ℕ) [NeZero N] (hodd : N % 2 = 1) (f : GridField2D N) :
    roundFilterCLM N l m hodd f = roundFilter N l m hodd f := by
  rfl

lemma roundFilterCLM_toLinearMap (N l m : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    (roundFilterCLM N l m hodd : GridField2D N →ₗ[ℝ] GridField2D N) =
      roundFilter N l m hodd := by
  ext f
  rfl

theorem roundFilterCLM_isSymmetric (N l m : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    (roundFilterCLM N l m hodd : GridField2D N →ₗ[ℝ] GridField2D N).IsSymmetric := by
  rw [roundFilterCLM_toLinearMap]
  exact roundFilter_isSymmetric N l m hodd

theorem roundFilterCLM_idempotent (N l m : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    (roundFilterCLM N l m hodd).comp (roundFilterCLM N l m hodd) =
      roundFilterCLM N l m hodd :=
  ContinuousLinearMap.ext fun f ↦ LinearMap.congr_fun (roundFilter_idempotent N l m hodd) f

theorem roundFilterCLM_0_15_comp_16_21 (N : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    (roundFilterCLM N 0 15 hodd).comp (roundFilterCLM N 16 21 hodd) = 0 :=
  ContinuousLinearMap.ext fun f ↦ LinearMap.congr_fun (roundFilter_0_15_comp_16_21 hodd) f

theorem roundFilterCLM_16_21_comp_0_15 (N : ℕ) [NeZero N] (hodd : N % 2 = 1) :
    (roundFilterCLM N 16 21 hodd).comp (roundFilterCLM N 0 15 hodd) = 0 :=
  ContinuousLinearMap.ext fun f ↦ LinearMap.congr_fun (roundFilter_16_21_comp_0_15 hodd) f

/-- Low-wavenumber round filter $\hat{R}_{[0,15]}$ on `GridField2D 65`. -/
noncomputable def lowBandFilter65 : GridField2D 65 →L[ℝ] GridField2D 65 :=
  roundFilterCLM 65 0 15 (by decide)

lemma lowBandFilter65_def : lowBandFilter65 = roundFilterCLM 65 0 15 (by decide) := by
  rfl

/-- High-wavenumber round filter $\hat{R}_{[16,21]}$ on `GridField2D 65`. -/
noncomputable def highBandFilter65 : GridField2D 65 →L[ℝ] GridField2D 65 :=
  roundFilterCLM 65 16 21 (by decide)

lemma highBandFilter65_def : highBandFilter65 = roundFilterCLM 65 16 21 (by decide) := by
  rfl

/-- Two-band 4-QoI filter tuple $(\hat{R}_{[0,15]}, \hat{R}_{[0,15]}, \hat{R}_{[16,21]},
\hat{R}_{[16,21]})$ on `GridField2D 65`. -/
noncomputable def twoBandFilter65 : Fin 4 → (GridField2D 65 →L[ℝ] GridField2D 65) :=
  twoBandFilter lowBandFilter65 highBandFilter65

/-- Closed-form 4-QoI analytic surrogate forcing instantiated on `GridField2D 65` with bands
$[0, 15]$ and $[16, 21]$. -/
noncomputable def fourQoIAnalyticForcing65 (dQ : Fin 4 → ℝ) (ψ ω : GridField2D 65) :
    GridField2D 65 :=
  fourQoIAnalyticForcing lowBandFilter65 highBandFilter65 dQ ψ ω

lemma fourQoIAnalyticForcing65_def (dQ : Fin 4 → ℝ) (ψ ω : GridField2D 65) :
    fourQoIAnalyticForcing65 dQ ψ ω =
      fourQoIAnalyticForcing lowBandFilter65 highBandFilter65 dQ ψ ω := by
  rfl

/-- Real-valued grid field synthesized from a real even spectral amplitude `A : ZMod N × ZMod N → ℝ`
via inverse 2D discrete Fourier transform. -/
noncomputable def fromSpectrum {N : ℕ} [NeZero N] (A : ZMod N × ZMod N → ℝ)
    (_hA : ∀ k, A (-k) = A k) : GridField2D N where
  val x := (invDft2D (fun k ↦ (A k : ℂ)) x).re

@[simp]
theorem dft2D_fromSpectrum {N : ℕ} [NeZero N] (A : ZMod N × ZMod N → ℝ)
    (hA : ∀ k, A (-k) = A k) (k : ZMod N × ZMod N) :
    dft2D (fromSpectrum A hA) k = (A k : ℂ) := by
  let F : ZMod N × ZMod N → ℂ := fun j ↦ (A j : ℂ)
  have hF : ∀ j, F (-j) = star (F j) := fun j ↦ by
    have hr : star (A j : ℂ) = (A j : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    simp only [F, hA j, hr]
  calc
    dft2D (fromSpectrum A hA) k =
        ∑ x : ZMod N × ZMod N, char2D N k (-x) * ((fromSpectrum A hA).val x : ℂ) :=
      dft2D_apply _ _
    _ = AddChar.dft (invDft2D F) (char2DEquiv N k) := by
      rw [AddChar.dft_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hval : (((fromSpectrum A hA).val x : ℝ) : ℂ) = invDft2D F x :=
        Complex.ext rfl (invDft2D_im_eq_zero hF x).symm
      rw [char2DEquiv_apply, smul_eq_mul, hval]
    _ = (A k : ℂ) := dft_invDft2D F k

/-- General spectral non-degeneracy criterion: if a real even filter `R = spectralFilter m hm`
retains at least two Fourier modes `k₁, k₂` of `ψ` having distinct squared wave numbers, then
`bandDiscrim (R ψ) (R (discreteLaplacian N hodd ψ)) > 0`. -/
theorem bandDiscrim_spectralFilter_pos_of_two_modes {N : ℕ} [NeZero N] (hodd : N % 2 = 1)
    (m : ZMod N × ZMod N → ℝ) (hm : ∀ k, m (-k) = m k) (ψ : GridField2D N)
    {k₁ k₂ : ZMod N × ZMod N}
    (hm₁ : m k₁ ≠ 0) (hm₂ : m k₂ ≠ 0)
    (hψ₁ : dft2D ψ k₁ ≠ 0) (hψ₂ : dft2D ψ k₂ ≠ 0)
    (hw : waveNumberNormSq N k₁ ≠ waveNumberNormSq N k₂) :
    0 < bandDiscrim (spectralFilter m hm ψ)
      (spectralFilter m hm (discreteLaplacian N hodd ψ)) := by
  let R := spectralFilter m hm
  let ω := discreteLaplacian N hodd ψ
  let u : ZMod N × ZMod N → ℝ := fun k ↦ ‖dft2D (R ψ) k‖
  let w : ZMod N × ZMod N → ℝ := waveNumberNormSq N
  let c : ℝ := ((N : ℝ) ^ 4)⁻¹
  have hc : 0 < c := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    positivity
  have hRω : R ω = discreteLaplacian N hodd (R ψ) :=
    LinearMap.congr_fun (discreteLaplacian_comm_spectralFilter hodd m hm).symm ψ
  have hSS : ⟪R ψ, R ψ⟫_ℝ = c * ∑ k, u k ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sq_eq_dft2D]
  have hZZ : ⟪R ω, R ω⟫_ℝ = c * ∑ k, (w k * u k) ^ 2 := by
    rw [hRω, real_inner_self_eq_norm_sq, norm_sq_eq_dft2D]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [discreteLaplacian_def, dft2D_spectralFilter, discreteLaplacianMask_apply, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (waveNumberNormSq_nonneg N k),
      mul_pow]
  have hSE : ⟪R ψ, R ω⟫_ℝ = -(c * ∑ k, u k * (w k * u k)) := by
    rw [hRω, discreteLaplacian_def, inner_spectralFilter_right]
    have hsum :
        (∑ k : ZMod N × ZMod N,
          discreteLaplacianMask N k * (dft2D (R ψ) k * star (dft2D (R ψ) k)).re) =
          -(∑ k : ZMod N × ZMod N, u k * (w k * u k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [discreteLaplacianMask_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      dsimp [u, w]
      ring
    rw [hsum]
    ring
  rw [bandDiscrim_pos_iff, hSS, hZZ, hSE]
  have hdiff_eq :
      (c * ∑ k, u k ^ 2) * (c * ∑ k, (w k * u k) ^ 2) -
        (-(c * ∑ k, u k * (w k * u k))) ^ 2 =
        c ^ 2 * ((∑ k, u k ^ 2) * (∑ k, (w k * u k) ^ 2) -
          (∑ k, u k * (w k * u k)) ^ 2) := by
    ring
  have hu₁ : 0 < u k₁ := by
    dsimp [u, R]
    rw [dft2D_spectralFilter, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_pos (abs_pos.mpr hm₁) (norm_pos_iff.mpr hψ₁)
  have hu₂ : 0 < u k₂ := by
    dsimp [u, R]
    rw [dft2D_spectralFilter, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_pos (abs_pos.mpr hm₂) (norm_pos_iff.mpr hψ₂)
  have hterm_ne : u k₁ * (w k₂ * u k₂) - u k₂ * (w k₁ * u k₁) ≠ 0 := by
    have hfac :
        u k₁ * (w k₂ * u k₂) - u k₂ * (w k₁ * u k₁) = u k₁ * u k₂ * (w k₂ - w k₁) := by
      ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hu₁) (ne_of_gt hu₂)) (sub_ne_zero.mpr hw.symm)
  have hdouble_pos :
      0 < ∑ k : ZMod N × ZMod N, ∑ j : ZMod N × ZMod N,
        (u k * (w j * u j) - u j * (w k * u k)) ^ 2 := by
    refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨k₁, Finset.mem_univ k₁, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨k₂, Finset.mem_univ k₂, sq_pos_of_ne_zero hterm_ne⟩⟩
  have hlag := lagrange_sum_sq_diff (Finset.univ : Finset (ZMod N × ZMod N)) u (fun k ↦ w k * u k)
  have hinner_pos :
      0 < (∑ k, u k ^ 2) * (∑ k, (w k * u k) ^ 2) - (∑ k, u k * (w k * u k)) ^ 2 := by
    linarith
  have hfull_pos :
      0 < (c * ∑ k, u k ^ 2) * (c * ∑ k, (w k * u k) ^ 2) -
        (-(c * ∑ k, u k * (w k * u k))) ^ 2 := by
    rw [hdiff_eq]
    exact mul_pos (sq_pos_of_pos hc) hinner_pos
  linarith

/-- Symmetric spectral amplitude on `ZMod 65 × ZMod 65` exciting wave numbers `(±1, 0)` and
`(±2, 0)` in the low band `[0, 15]` and `(±16, 0)` and `(±17, 0)` in the high band `[16, 21]`. -/
def witnessSpectrum65 (k : ZMod 65 × ZMod 65) : ℝ :=
  if k = ((1 : ZMod 65), (0 : ZMod 65)) ∨ k = ((-1 : ZMod 65), (0 : ZMod 65)) ∨
      k = ((2 : ZMod 65), (0 : ZMod 65)) ∨ k = ((-2 : ZMod 65), (0 : ZMod 65)) ∨
      k = ((16 : ZMod 65), (0 : ZMod 65)) ∨ k = ((-16 : ZMod 65), (0 : ZMod 65)) ∨
      k = ((17 : ZMod 65), (0 : ZMod 65)) ∨ k = ((-17 : ZMod 65), (0 : ZMod 65)) then
    1
  else
    0

theorem witnessSpectrum65_neg (k : ZMod 65 × ZMod 65) :
    witnessSpectrum65 (-k) = witnessSpectrum65 k := by
  have hcond :
      ((-k = ((1 : ZMod 65), (0 : ZMod 65)) ∨ -k = ((-1 : ZMod 65), (0 : ZMod 65)) ∨
        -k = ((2 : ZMod 65), (0 : ZMod 65)) ∨ -k = ((-2 : ZMod 65), (0 : ZMod 65)) ∨
        -k = ((16 : ZMod 65), (0 : ZMod 65)) ∨ -k = ((-16 : ZMod 65), (0 : ZMod 65)) ∨
        -k = ((17 : ZMod 65), (0 : ZMod 65)) ∨ -k = ((-17 : ZMod 65), (0 : ZMod 65))) ↔
       (k = ((1 : ZMod 65), (0 : ZMod 65)) ∨ k = ((-1 : ZMod 65), (0 : ZMod 65)) ∨
        k = ((2 : ZMod 65), (0 : ZMod 65)) ∨ k = ((-2 : ZMod 65), (0 : ZMod 65)) ∨
        k = ((16 : ZMod 65), (0 : ZMod 65)) ∨ k = ((-16 : ZMod 65), (0 : ZMod 65)) ∨
        k = ((17 : ZMod 65), (0 : ZMod 65)) ∨ k = ((-17 : ZMod 65), (0 : ZMod 65)))) := by
    simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, neg_eq_iff_eq_neg, neg_zero]
    tauto
  simp only [witnessSpectrum65, hcond]

/-- Explicit zero-mean non-degenerate streamfunction witness `witnessPsi65` on `GridField2D 65`. -/
noncomputable def witnessPsi65 : GridField2D 65 :=
  fromSpectrum witnessSpectrum65 witnessSpectrum65_neg

lemma witnessPsi65_def :
    witnessPsi65 = fromSpectrum witnessSpectrum65 witnessSpectrum65_neg := by
  rfl

/-- Explicit discrete vorticity witness
`witnessOmega65 = discreteLaplacian 65 (by decide) witnessPsi65` on `GridField2D 65`. -/
noncomputable def witnessOmega65 : GridField2D 65 :=
  discreteLaplacian 65 (by decide) witnessPsi65

lemma witnessOmega65_def :
    witnessOmega65 = discreteLaplacian 65 (by decide) witnessPsi65 := by
  rfl

theorem dft2D_witnessPsi65_zero : dft2D witnessPsi65 0 = 0 := by
  rw [witnessPsi65_def, dft2D_fromSpectrum]
  simp only [witnessSpectrum65, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  split_ifs with h
  · exfalso
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      revert h <;> decide
  · rfl

private lemma waveNumberNormSq_65_1 :
    waveNumberNormSq 65 ((1 : ZMod 65), (0 : ZMod 65)) = 1 := by
  have h1 : centeredMode 65 (1 : ZMod 65) = 1 := by
    simpa using centeredMode_natCast (N := 65) (n := 1) (by decide)
  rw [waveNumberNormSq_apply, h1, centeredMode_zero]
  norm_num

private lemma waveNumberNormSq_65_2 :
    waveNumberNormSq 65 ((2 : ZMod 65), (0 : ZMod 65)) = 4 := by
  have h2 : centeredMode 65 (2 : ZMod 65) = 2 := by
    simpa using centeredMode_natCast (N := 65) (n := 2) (by decide)
  rw [waveNumberNormSq_apply, h2, centeredMode_zero]
  norm_num

private lemma waveNumberNormSq_65_16 :
    waveNumberNormSq 65 ((16 : ZMod 65), (0 : ZMod 65)) = 256 := by
  have h16 : centeredMode 65 (16 : ZMod 65) = 16 := by
    simpa using centeredMode_natCast (N := 65) (n := 16) (by decide)
  rw [waveNumberNormSq_apply, h16, centeredMode_zero]
  norm_num

private lemma waveNumberNormSq_65_17 :
    waveNumberNormSq 65 ((17 : ZMod 65), (0 : ZMod 65)) = 289 := by
  have h17 : centeredMode 65 (17 : ZMod 65) = 17 := by
    simpa using centeredMode_natCast (N := 65) (n := 17) (by decide)
  rw [waveNumberNormSq_apply, h17, centeredMode_zero]
  norm_num

private lemma roundMask_65_0_15_one_zero :
    roundMask 65 0 15 ((1 : ZMod 65), (0 : ZMod 65)) = 1 := by
  rw [roundMask_apply, waveNumberNormSq_65_1, Real.sqrt_one]
  split_ifs with h
  · rfl
  · exfalso; apply h; norm_num

private lemma roundMask_65_0_15_two_zero :
    roundMask 65 0 15 ((2 : ZMod 65), (0 : ZMod 65)) = 1 := by
  have hsq : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [roundMask_apply, waveNumberNormSq_65_2, hsq]
  split_ifs with h
  · rfl
  · exfalso; apply h; norm_num

private lemma roundMask_65_16_21_sixteen_zero :
    roundMask 65 16 21 ((16 : ZMod 65), (0 : ZMod 65)) = 1 := by
  have hsq : Real.sqrt 256 = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [roundMask_apply, waveNumberNormSq_65_16, hsq]
  split_ifs with h
  · rfl
  · exfalso; apply h; norm_num

private lemma roundMask_65_16_21_seventeen_zero :
    roundMask 65 16 21 ((17 : ZMod 65), (0 : ZMod 65)) = 1 := by
  have hsq : Real.sqrt 289 = 17 := by
    rw [show (289 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [roundMask_apply, waveNumberNormSq_65_17, hsq]
  split_ifs with h
  · rfl
  · exfalso; apply h; norm_num

/-- Strict positivity of the low-band discriminant `bandDiscrim` on `witnessPsi65` and
`witnessOmega65` under $\hat{R}_{[0,15]}$. -/
theorem bandDiscrim_lowBand_witness65_pos :
    0 < bandDiscrim (lowBandFilter65 witnessPsi65) (lowBandFilter65 witnessOmega65) := by
  rw [lowBandFilter65_def, roundFilterCLM_apply, roundFilterCLM_apply, roundFilter_def,
    witnessOmega65_def]
  refine bandDiscrim_spectralFilter_pos_of_two_modes odd65 (roundMask 65 0 15)
    (roundMask_neg odd65) witnessPsi65
    (k₁ := ((1 : ZMod 65), (0 : ZMod 65))) (k₂ := ((2 : ZMod 65), (0 : ZMod 65)))
    (by rw [roundMask_65_0_15_one_zero]; norm_num)
    (by rw [roundMask_65_0_15_two_zero]; norm_num)
    (by rw [witnessPsi65_def, dft2D_fromSpectrum]; simp [witnessSpectrum65])
    (by rw [witnessPsi65_def, dft2D_fromSpectrum]; simp [witnessSpectrum65]) ?_
  rw [waveNumberNormSq_65_1, waveNumberNormSq_65_2]
  norm_num

/-- Strict positivity of the high-band discriminant `bandDiscrim` on `witnessPsi65` and
`witnessOmega65` under $\hat{R}_{[16,21]}$. -/
theorem bandDiscrim_highBand_witness65_pos :
    0 < bandDiscrim (highBandFilter65 witnessPsi65) (highBandFilter65 witnessOmega65) := by
  rw [highBandFilter65_def, roundFilterCLM_apply, roundFilterCLM_apply, roundFilter_def,
    witnessOmega65_def]
  refine bandDiscrim_spectralFilter_pos_of_two_modes odd65 (roundMask 65 16 21)
    (roundMask_neg odd65) witnessPsi65
    (k₁ := ((16 : ZMod 65), (0 : ZMod 65))) (k₂ := ((17 : ZMod 65), (0 : ZMod 65)))
    (by rw [roundMask_65_16_21_sixteen_zero]; norm_num)
    (by rw [roundMask_65_16_21_seventeen_zero]; norm_num)
    (by rw [witnessPsi65_def, dft2D_fromSpectrum]; simp [witnessSpectrum65])
    (by rw [witnessPsi65_def, dft2D_fromSpectrum]; simp [witnessSpectrum65]) ?_
  rw [waveNumberNormSq_65_16, waveNumberNormSq_65_17]
  norm_num

/-- Concrete 4-QoI tendency reproduction on `GridField2D 65`: for every target tendency vector
`dQ : Fin 4 → ℝ`, `fourQoIAnalyticForcing65 dQ witnessPsi65 witnessOmega65` reproduces all four
scale-selective QoI tendencies simultaneously. -/
theorem inner_twoBandGrad_fourQoIAnalyticForcing65_witness (dQ : Fin 4 → ℝ) (i : Fin 4) :
    ⟪twoBandGrad lowBandFilter65 highBandFilter65 witnessPsi65 witnessOmega65 i,
      twoBandFilter65 i (fourQoIAnalyticForcing65 dQ witnessPsi65 witnessOmega65)⟫_ℝ = dQ i :=
  inner_twoBandGrad_fourQoIAnalyticForcing
    (roundFilterCLM_idempotent 65 0 15 odd65)
    (roundFilterCLM_idempotent 65 16 21 odd65)
    (roundFilterCLM_0_15_comp_16_21 65 odd65)
    (roundFilterCLM_16_21_comp_0_15 65 odd65)
    (ne_of_gt bandDiscrim_lowBand_witness65_pos)
    (ne_of_gt bandDiscrim_highBand_witness65_pos)
    dQ i

end ConcreteSpectral65

end Papers.arxiv_2407_14132
