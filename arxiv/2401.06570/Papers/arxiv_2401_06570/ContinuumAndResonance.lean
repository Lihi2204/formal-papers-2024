module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Discrete constant mean curvature cylinders and isothermic tori", arXiv:2401.06570 (v1),
   https://arxiv.org/abs/2401.06570v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Nat

/-!
# Resonance Parameter Analysis, CMC Bubbleton Initial Conditions, and Continuum Limits

Trigonometric resonance-point analysis, explicit initial conditions for discrete constant mean
curvature (CMC) bubbletons, discrete homogeneous torus resonance parameters, and continuum
limits as the subdivision counts tend to infinity, from Joseph Cho, Katrin Leschke, and Yuta
Ogata, *Discrete constant mean curvature cylinders and isothermic tori* (`arXiv:2401.06570v1`,
`CLO_discTori.tex`, Section 4.1 & Sections 4.4–4.6).

## Main declarations

- `nuRes`, `nuRes_def`, `nuRes_eq_cos_sin`, `nuRes_eq_sin_sq_sub_div`: resonance spectral
  parameter `\nu = \frac{1}{4\alpha}(1 - \cot^2\frac{\pi}{M}\tan^2\frac{k\pi}{\rho M})`.
- `nuRes_one_eq_zero_of_eq`, `nuRes_one_mem_Ioo_of_lt`, `nuRes_one_lt_zero_of_gt`,
  `nuRes_remark_5_2_3`: sign and interval analysis of `\nu` for discrete CMC bubbletons,
  including the counterexample `(M, \rho, k) = (3, 2, 5)` showing that `k > \rho` alone does not
  suffice in the discrete setting.
- `cmcBubbletonC2`, `cos_sub_cos_pos_of_nuRes_neg`, `sin_sub_ne_zero_of_nuRes_neg`,
  `cmcBubbletonC2_denom_ne_zero`, `cmcBubbletonC2_satisfies_dist_eq`, `cmcBubbletonC2_dist_eq_iff`:
  explicit real initial condition `c_2` solving the discrete CMC distance constraint
  `|\hat{f}_{0,0} - f^*_{0,0}|^2 = 4 - 1/\nu`.
- `torusP2`, `torusQ2`, `torusNu`, `torusP2_add_torusQ2`, `torusNu_eq_nuRes_m`,
  `torusNu_eq_neg_nuRes_n`, `torusP2_pos_and_torusQ2_pos_iff`,
  `torusP2_pos_and_torusQ2_pos_of_lt_gt`: resonance-matching squared radii `p^2, q^2` and common
  spectral parameter `\nu` for discrete homogeneous tori in `S^3`.
- `tendsto_cot_sq_mul_tan_sq`, `tendsto_nuRes_one`, `tendsto_torusNu`, `tendsto_torusP2`,
  `tendsto_torusQ2`, `tendsto_one_sub_four_nu_p2`, `tendsto_one_add_four_nu_q2`,
  `eventually_torusP2_pos_and_torusQ2_pos`: continuum limits as `M \to \infty` and
  `(M, N) \to (\infty, \infty)`.

## Source correspondence

- `CLO_discTori.tex` (`arXiv:2401.06570v1`):
  - Section 4.1 (, lines 888–892): resonance parameter formula.
  - Section 4.4 (, lines 1205–1283): sign analysis of `\nu`, remark on
    `(k, \rho, M) = (5, 2, 3)`, and closed-form CMC bubbleton initial condition `c_2`.
  - Section 4.5 (, , lines 1339–1357): matching
    resonance parameters `p^2`, `q^2`, and `\nu` for discrete homogeneous tori in `S^3`.
  - Section 4.6 (, lines 1474–1500): continuum limits of resonance points
    and homogeneous torus radii.

## Formalization Notes

In `CLO_discTori.tex` (`arXiv:2401.06570v1`, line 1348,
), the argument of the first tangent has a typographical `\rho_2 M` in place
of `\rho_2 N`; lines 1335, 1342–1343, 1356, and 1489 all use `\rho_2 N`, which is used here.
-/

public section

open Filter Topology

namespace Papers.arxiv_2401_06570

/-! ### 1. Resonance parameter function -/

section ResonanceDef

/-- Resonance spectral parameter
`\nu = \frac{1}{4\alpha}\bigl(1 - \cot^2\frac{\pi}{M}\tan^2\frac{k\pi}{\rho M}\bigr)`
of a discrete `\rho`-fold circle with `M` subdivisions and constant polarisation `\alpha`. -/
noncomputable def nuRes (α : ℝ) (M ρ : ℕ) (k : ℤ) : ℝ :=
  (1 / (4 * α)) *
    (1 - (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k * Real.pi / (ρ * M)) ^ 2)

/-- Unfolding identity for `nuRes`. -/
theorem nuRes_def (α : ℝ) (M ρ : ℕ) (k : ℤ) :
    nuRes α M ρ k =
      (1 / (4 * α)) *
        (1 - (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k * Real.pi / (ρ * M)) ^ 2) := by
  rfl

@[simp]
theorem nuRes_zero_k (α : ℝ) (M ρ : ℕ) : nuRes α M ρ 0 = 1 / (4 * α) := by
  simp [nuRes]

@[simp]
theorem nuRes_neg_k (α : ℝ) (M ρ : ℕ) (k : ℤ) : nuRes α M ρ (-k) = nuRes α M ρ k := by
  simp only [nuRes, Int.cast_neg, neg_mul, neg_div, Real.tan_neg, neg_sq]

/-- Scaling relation expressing `nuRes α M ρ k` in terms of the unit-polarisation value. -/
theorem nuRes_eq_inv_mul_nuRes_one (α : ℝ) (M ρ : ℕ) (k : ℤ) :
    nuRes α M ρ k = α⁻¹ * nuRes 1 M ρ k := by
  simp only [nuRes, mul_one, one_div, mul_inv]
  ring

/-- Expression for `nuRes` directly in terms of `Real.cos` and `Real.sin`. -/
theorem nuRes_eq_cos_sin (α : ℝ) (M ρ : ℕ) (k : ℤ) :
    nuRes α M ρ k =
      (1 / (4 * α)) *
        (1 - (Real.cos (Real.pi / M) / Real.sin (Real.pi / M)) ^ 2 *
          (Real.sin (k * Real.pi / (ρ * M)) / Real.cos (k * Real.pi / (ρ * M))) ^ 2) := by
  simp only [nuRes, Real.tan_eq_sin_div_cos, inv_div]

/-- Combined sine-difference representation of `nuRes` away from poles of `cot (π / M)` and
`tan (kπ / (ρM))`. -/
theorem nuRes_eq_sin_sq_sub_div (α : ℝ) (M ρ : ℕ) (k : ℤ)
    (hsin : Real.sin (Real.pi / M) ≠ 0) (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) :
    nuRes α M ρ k =
      (Real.sin (Real.pi / M) ^ 2 - Real.sin (k * Real.pi / (ρ * M)) ^ 2) /
        (4 * α * Real.sin (Real.pi / M) ^ 2 * Real.cos (k * Real.pi / (ρ * M)) ^ 2) := by
  rw [nuRes_eq_cos_sin]
  set A := Real.pi / M
  set B := (k : ℝ) * Real.pi / (ρ * M)
  by_cases hα : α = 0
  · simp [hα]
  · have hcA := Real.sin_sq_add_cos_sq A
    have hcB := Real.sin_sq_add_cos_sq B
    field_simp [hα, hsin, hcos]
    nlinarith

/-- When `k = ρ`, the resonance parameter vanishes for any `M > 2` and `ρ > 0`. -/
theorem nuRes_eq_zero_of_eq (α : ℝ) {M ρ : ℕ} (hM : 2 < M) (hρ : 0 < ρ) :
    nuRes α M ρ ρ = 0 := by
  have hM' : (2 : ℝ) < M := by exact_mod_cast hM
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hpiM_pos : 0 < Real.pi / M := div_pos Real.pi_pos (by linarith)
  have hpiM_lt : Real.pi / M < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) hM'
  have htan : Real.tan (Real.pi / M) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two hpiM_pos hpiM_lt).ne'
  have harg : ((ρ : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M) = Real.pi / M := by
    push_cast
    field_simp [hρ'.ne']
  rw [nuRes_def, harg, ← mul_pow, inv_mul_cancel₀ htan, one_pow, sub_self, mul_zero]

end ResonanceDef

/-! ### 2. Sign analysis for discrete CMC bubbletons -/

section SignAnalysis

private lemma pi_div_nat_pos {M : ℕ} (hM : 2 < M) : 0 < Real.pi / M :=
  div_pos Real.pi_pos (by exact_mod_cast (show 0 < M by omega))

private lemma pi_div_nat_lt_pi_div_two {M : ℕ} (hM : 2 < M) : Real.pi / M < Real.pi / 2 :=
  div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast hM)

private lemma sin_pi_div_nat_ne_zero {M : ℕ} (hM : 2 < M) : Real.sin (Real.pi / M) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (pi_div_nat_pos hM)
    (by linarith [pi_div_nat_lt_pi_div_two hM, Real.pi_pos])).ne'

private lemma cos_pi_div_nat_ne_zero {M : ℕ} (hM : 2 < M) : Real.cos (Real.pi / M) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_div_nat_pos hM, Real.pi_pos],
    pi_div_nat_lt_pi_div_two hM⟩).ne'

/-- At `k = ρ` with unit polarisation `α = 1`, the resonance parameter is `0`. -/
theorem nuRes_one_eq_zero_of_eq {M ρ : ℕ} (hM : 2 < M) (hρ : 0 < ρ) :
    nuRes 1 M ρ ρ = 0 :=
  nuRes_eq_zero_of_eq 1 hM hρ

/-- For `M > 2` and `0 < k < ρ`, the trigonometric ratio `\cot^2(\pi/M)\tan^2(k\pi/(\rho M))`
lies strictly in `(0, 1)`. -/
theorem cot_sq_mul_tan_sq_mem_Ioo_of_lt {M ρ k : ℕ} (hM : 2 < M) (hk0 : 0 < k) (hkρ : k < ρ) :
    0 < (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan ((k : ℤ) * Real.pi / (ρ * M)) ^ 2 ∧
      (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan ((k : ℤ) * Real.pi / (ρ * M)) ^ 2 < 1 := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (hk0.trans hkρ)
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkρ' : (k : ℝ) < ρ := by exact_mod_cast hkρ
  have hA_pos : 0 < Real.pi / M := pi_div_nat_pos hM
  have hA_lt : Real.pi / M < Real.pi / 2 := pi_div_nat_lt_pi_div_two hM
  have hB_eq : ((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M) = (k : ℝ) / ρ * (Real.pi / M) := by
    push_cast; ring
  have hB_pos : 0 < ((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M) := by
    rw [hB_eq]; exact mul_pos (div_pos hk0' hρ0) hA_pos
  have hB_lt_A : ((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M) < Real.pi / M := by
    rw [hB_eq]; have hkr : (k : ℝ) / ρ < 1 := (div_lt_one hρ0).2 hkρ'; nlinarith
  have hB_lt : ((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M) < Real.pi / 2 := hB_lt_A.trans hA_lt
  have hsinB_pos : 0 < Real.sin (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) :=
    Real.sin_pos_of_pos_of_lt_pi hB_pos (by linarith [Real.pi_pos])
  have hsin_lt :
      Real.sin (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) < Real.sin (Real.pi / M) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], hB_lt.le⟩ ⟨by linarith [Real.pi_pos], hA_lt.le⟩ hB_lt_A
  have hcosA_pos : 0 < Real.cos (Real.pi / M) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hA_lt⟩
  have hcos_lt :
      Real.cos (Real.pi / M) < Real.cos (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) :=
    Real.strictAntiOn_cos
      ⟨hB_pos.le, by linarith [Real.pi_pos]⟩ ⟨hA_pos.le, by linarith [Real.pi_pos]⟩ hB_lt_A
  have hcosB_pos : 0 < Real.cos (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) :=
    hcosA_pos.trans hcos_lt
  have htanB_pos : 0 < Real.tan (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsinB_pos hcosB_pos
  have htan_lt :
      Real.tan (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) < Real.tan (Real.pi / M) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcosB_pos hcosA_pos]
    nlinarith
  have htanA_pos : 0 < Real.tan (Real.pi / M) := htanB_pos.trans htan_lt
  have hratio_pos :
      0 < (Real.tan (Real.pi / M))⁻¹ * Real.tan (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) :=
    mul_pos (inv_pos.2 htanA_pos) htanB_pos
  have hratio_lt :
      (Real.tan (Real.pi / M))⁻¹ * Real.tan (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) < 1 := by
    rw [inv_mul_lt_iff₀ htanA_pos, mul_one]; exact htan_lt
  rw [← mul_pow]
  exact ⟨sq_pos_of_pos hratio_pos, by nlinarith⟩

/-- When `0 < k < ρ` and `M > 2`, the unit-polarisation resonance parameter satisfies
`0 < ν < 1/4`, so no discrete CMC bubbleton arises for `k < ρ`. -/
theorem nuRes_one_mem_Ioo_of_lt {M ρ k : ℕ} (hM : 2 < M) (hk0 : 0 < k) (hkρ : k < ρ) :
    0 < nuRes 1 M ρ k ∧ nuRes 1 M ρ k < 1 / 4 := by
  obtain ⟨hpos, hlt⟩ := cot_sq_mul_tan_sq_mem_Ioo_of_lt hM hk0 hkρ
  rw [nuRes_def]
  constructor <;> linarith

/-- For `M > 2`, `0 < ρ < k`, and `k / (ρ M) < 1 / 2`, the trigonometric ratio
`\cot^2(\pi/M)\tan^2(k\pi/(\rho M))` is strictly greater than `1`. -/
theorem one_lt_cot_sq_mul_tan_sq_of_gt {M ρ k : ℕ} (hM : 2 < M) (hρ : 0 < ρ) (hρk : ρ < k)
    (hsmall : (k : ℝ) / (ρ * M) < 1 / 2) :
    1 < (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan ((k : ℤ) * Real.pi / (ρ * M)) ^ 2 := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hρk' : (ρ : ℝ) < k := by exact_mod_cast hρk
  have hA_pos : 0 < Real.pi / M := pi_div_nat_pos hM
  have hA_lt : Real.pi / M < Real.pi / 2 := pi_div_nat_lt_pi_div_two hM
  have hB_eq : ((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M) = (k : ℝ) / ρ * (Real.pi / M) := by
    push_cast; ring
  have hA_lt_B : Real.pi / M < ((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M) := by
    rw [hB_eq]; have hkr : 1 < (k : ℝ) / ρ := (one_lt_div hρ0).2 hρk'; nlinarith
  have hB_lt : ((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M) < Real.pi / 2 := by
    have hrewrite :
        ((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M) = ((k : ℝ) / (ρ * M)) * Real.pi := by
      push_cast; ring
    rw [hrewrite]; nlinarith [Real.pi_pos]
  have hsinA_pos : 0 < Real.sin (Real.pi / M) :=
    Real.sin_pos_of_pos_of_lt_pi hA_pos (by linarith [Real.pi_pos])
  have hsin_lt :
      Real.sin (Real.pi / M) < Real.sin (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], hA_lt.le⟩ ⟨by linarith [Real.pi_pos], hB_lt.le⟩ hA_lt_B
  have hcosB_pos : 0 < Real.cos (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hA_pos, hA_lt_B], hB_lt⟩
  have hcos_lt :
      Real.cos (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) < Real.cos (Real.pi / M) :=
    Real.strictAntiOn_cos
      ⟨hA_pos.le, by linarith [Real.pi_pos]⟩
      ⟨(hA_pos.trans hA_lt_B).le, by linarith [Real.pi_pos]⟩ hA_lt_B
  have hcosA_pos : 0 < Real.cos (Real.pi / M) := hcosB_pos.trans hcos_lt
  have htanA_pos : 0 < Real.tan (Real.pi / M) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsinA_pos hcosA_pos
  have htan_lt :
      Real.tan (Real.pi / M) < Real.tan (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcosA_pos hcosB_pos]
    nlinarith
  have hratio_gt :
      1 < (Real.tan (Real.pi / M))⁻¹ * Real.tan (((k : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) := by
    rw [lt_inv_mul_iff₀ htanA_pos, mul_one]; exact htan_lt
  rw [← mul_pow]
  nlinarith

/-- When `0 < ρ < k`, `M > 2`, and `k / (ρ M) < 1 / 2`, the unit-polarisation resonance parameter
satisfies `ν < 0`, yielding discrete CMC bubbletons. -/
theorem nuRes_one_lt_zero_of_gt {M ρ k : ℕ} (hM : 2 < M) (hρ : 0 < ρ) (hρk : ρ < k)
    (hsmall : (k : ℝ) / (ρ * M) < 1 / 2) :
    nuRes 1 M ρ k < 0 := by
  have hgt := one_lt_cot_sq_mul_tan_sq_of_gt hM hρ hρk hsmall
  rw [nuRes_def]
  linarith

/-- Explicit example `(M, ρ, k) = (3, 2, 5)` showing that `k > ρ` alone does not guarantee
`ν < 0` in the discrete setting: here `ν = 2 / 9`. -/
theorem nuRes_remark_5_2_3 : nuRes 1 3 2 5 = 2 / 9 := by
  rw [nuRes_def]
  push_cast
  have harg : (5 : ℝ) * Real.pi / (2 * 3) = Real.pi - Real.pi / 6 := by ring
  rw [harg, Real.tan_pi_sub, Real.tan_pi_div_three, Real.tan_pi_div_six, neg_sq]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_pow, one_pow, inv_pow, h3]
  norm_num

/-- In the example `(M, ρ, k) = (3, 2, 5)`, the resonance parameter lies in `(0, 1/4)`. -/
theorem nuRes_remark_5_2_3_mem_Ioo : 0 < nuRes 1 3 2 5 ∧ nuRes 1 3 2 5 < 1 / 4 := by
  rw [nuRes_remark_5_2_3]
  constructor <;> norm_num

end SignAnalysis

/-! ### 3. Explicit CMC bubbleton initial condition `c₂` -/

section CMCInitialCondition

/-- Explicit real initial condition
`c_2 = s \frac{\sqrt{\cos(2\pi/M) - \cos(2k\pi/(\rho M))}}{\sqrt{2}\sin((\rho - k)\pi/(\rho M))}`
(with sign `s = ±1`) producing discrete CMC bubbletons from a discrete circular cylinder. -/
noncomputable def cmcBubbletonC2 (M ρ : ℕ) (k : ℤ) (s : ℝ) : ℝ :=
  s * Real.sqrt (Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M))) /
    (Real.sqrt 2 * Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)))

/-- Unfolding identity for `cmcBubbletonC2`. -/
theorem cmcBubbletonC2_def (M ρ : ℕ) (k : ℤ) (s : ℝ) :
    cmcBubbletonC2 M ρ k s =
      s * Real.sqrt (Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M))) /
        (Real.sqrt 2 * Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M))) := by
  rfl

@[simp]
theorem cmcBubbletonC2_neg_sign (M ρ : ℕ) (k : ℤ) (s : ℝ) :
    cmcBubbletonC2 M ρ k (-s) = -cmcBubbletonC2 M ρ k s := by
  simp only [cmcBubbletonC2, neg_mul, neg_div]

private lemma sub_angle_eq {M ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    ((ρ : ℝ) - k) * Real.pi / (ρ * M) = Real.pi / M - k * Real.pi / (ρ * M) := by
  have hρ' : (ρ : ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
  field_simp [hρ']

private lemma add_angle_eq {M ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    ((ρ : ℝ) + k) * Real.pi / (ρ * M) = Real.pi / M + k * Real.pi / (ρ * M) := by
  have hρ' : (ρ : ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
  field_simp [hρ']

private lemma sin_sub_mul_sin_add (A B : ℝ) :
    Real.sin (A - B) * Real.sin (A + B) = Real.sin A ^ 2 - Real.sin B ^ 2 := by
  rw [Real.sin_sub, Real.sin_add]
  have hcA := Real.sin_sq_add_cos_sq A
  have hcB := Real.sin_sq_add_cos_sq B
  nlinarith

private lemma cos_two_sub_cos_two (A B : ℝ) :
    Real.cos (2 * A) - Real.cos (2 * B) = 2 * (Real.sin B ^ 2 - Real.sin A ^ 2) := by
  rw [Real.cos_two_mul', Real.cos_two_mul']
  have hcA := Real.sin_sq_add_cos_sq A
  have hcB := Real.sin_sq_add_cos_sq B
  linarith

private lemma sin_sq_sub_pos_of_nuRes_neg {M ρ : ℕ} {k : ℤ} (hM : 2 < M)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hnu : nuRes 1 M ρ k < 0) :
    0 < Real.sin (k * Real.pi / (ρ * M)) ^ 2 - Real.sin (Real.pi / M) ^ 2 := by
  have hsinA := sin_pi_div_nat_ne_zero hM
  rw [nuRes_eq_sin_sq_sub_div 1 M ρ k hsinA hcos] at hnu
  have hden : 0 < 4 * 1 * Real.sin (Real.pi / M) ^ 2 * Real.cos (k * Real.pi / (ρ * M)) ^ 2 := by
    positivity
  rcases div_neg_iff.mp hnu with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith

/-- Whenever `nuRes 1 M ρ k < 0` (with `M > 2` and `cos (kπ / (ρM)) ≠ 0`), the radicand
`\cos(2\pi/M) - \cos(2k\pi/(\rho M))` in the CMC bubbleton initial condition is strictly
positive. -/
theorem cos_sub_cos_pos_of_nuRes_neg {M ρ : ℕ} {k : ℤ} (hM : 2 < M)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hnu : nuRes 1 M ρ k < 0) :
    0 < Real.cos (2 * Real.pi / M) - Real.cos (2 * k * Real.pi / (ρ * M)) := by
  have h1 : 2 * Real.pi / (M : ℝ) = 2 * (Real.pi / M) := by ring
  have h2 : 2 * (k : ℝ) * Real.pi / ((ρ : ℝ) * M) = 2 * (k * Real.pi / (ρ * M)) := by ring
  rw [h1, h2, cos_two_sub_cos_two]
  linarith [sin_sq_sub_pos_of_nuRes_neg hM hcos hnu]

/-- Whenever `nuRes 1 M ρ k < 0` (with `M > 2`, `ρ > 0`, and `cos (kπ / (ρM)) ≠ 0`), the
denominator factor `\sin((\rho - k)\pi/(\rho M))` in `cmcBubbletonC2` is automatically nonzero. -/
theorem sin_sub_ne_zero_of_nuRes_neg {M ρ : ℕ} {k : ℤ} (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hnu : nuRes 1 M ρ k < 0) :
    Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) ≠ 0 := by
  rw [sub_angle_eq hρ]
  have hprod :
      Real.sin (Real.pi / M - k * Real.pi / (ρ * M)) *
        Real.sin (Real.pi / M + k * Real.pi / (ρ * M)) ≠ 0 := by
    rw [sin_sub_mul_sin_add]
    linarith [sin_sq_sub_pos_of_nuRes_neg hM hcos hnu]
  exact left_ne_zero_of_mul hprod

private lemma cmcBubbletonC2_eq_sqrt_div (M ρ : ℕ) (k : ℤ) (s : ℝ) :
    cmcBubbletonC2 M ρ k s =
      s * Real.sqrt (Real.sin (k * Real.pi / (ρ * M)) ^ 2 - Real.sin (Real.pi / M) ^ 2) /
        Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) := by
  rw [cmcBubbletonC2_def]
  have h1 : 2 * Real.pi / (M : ℝ) = 2 * (Real.pi / M) := by ring
  have h2 : 2 * (k : ℝ) * Real.pi / ((ρ : ℝ) * M) = 2 * (k * Real.pi / (ρ * M)) := by ring
  rw [h1, h2, cos_two_sub_cos_two, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsq2]

/-- The explicit initial condition `cmcBubbletonC2` never equals `1` when `ν < 0`. -/
theorem cmcBubbletonC2_ne_one {M ρ : ℕ} {k : ℤ} {s : ℝ} (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hnu : nuRes 1 M ρ k < 0)
    (hs : s = 1 ∨ s = -1) :
    cmcBubbletonC2 M ρ k s ≠ 1 := by
  set A := Real.pi / M
  set B := (k : ℝ) * Real.pi / (ρ * M)
  have hsin_sub : Real.sin (A - B) ≠ 0 := by
    rw [← sub_angle_eq hρ]; exact sin_sub_ne_zero_of_nuRes_neg hM hρ hcos hnu
  have hpos := sin_sq_sub_pos_of_nuRes_neg hM hcos hnu
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  intro h1
  rw [cmcBubbletonC2_eq_sqrt_div, sub_angle_eq hρ, div_eq_one_iff_eq hsin_sub] at h1
  have hsq :
      (s * Real.sqrt (Real.sin B ^ 2 - Real.sin A ^ 2)) ^ 2 = Real.sin (A - B) ^ 2 :=
    congrArg (· ^ 2) h1
  rw [mul_pow, hs2, one_mul, Real.sq_sqrt hpos.le] at hsq
  have hprod := sin_sub_mul_sin_add A B
  have hsum_zero : Real.sin (A - B) * (Real.sin (A - B) + Real.sin (A + B)) = 0 := by nlinarith
  have hadd_zero : Real.sin (A - B) + Real.sin (A + B) = 0 :=
    (mul_eq_zero.mp hsum_zero).resolve_left hsin_sub
  have h2sc : Real.sin (A - B) + Real.sin (A + B) = 2 * Real.sin A * Real.cos B := by
    rw [Real.sin_sub, Real.sin_add]; ring
  rw [h2sc] at hadd_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero (sin_pi_div_nat_ne_zero hM)) hcos hadd_zero

/-- The denominator `\sin((\rho - k)\pi/(\rho M)) c_2 + \sin((\rho + k)\pi/(\rho M))` is
nonzero for both sign choices `s = ±1` of `cmcBubbletonC2`. -/
theorem cmcBubbletonC2_denom_ne_zero {M ρ : ℕ} {k : ℤ} {s : ℝ} (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hnu : nuRes 1 M ρ k < 0)
    (hs : s = 1 ∨ s = -1) :
    Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * cmcBubbletonC2 M ρ k s +
      Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) ≠ 0 := by
  set A := Real.pi / M
  set B := (k : ℝ) * Real.pi / (ρ * M)
  have hsin_sub : Real.sin (A - B) ≠ 0 := by
    rw [← sub_angle_eq hρ]; exact sin_sub_ne_zero_of_nuRes_neg hM hρ hcos hnu
  have hpos : 0 < Real.sin B ^ 2 - Real.sin A ^ 2 := sin_sq_sub_pos_of_nuRes_neg hM hcos hnu
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  set d := s * Real.sqrt (Real.sin B ^ 2 - Real.sin A ^ 2)
  have hd2 : d ^ 2 = Real.sin B ^ 2 - Real.sin A ^ 2 := by
    simp only [d, mul_pow, hs2, one_mul, Real.sq_sqrt hpos.le]
  have hd0 : d ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hd2; linarith
  have hc2 : cmcBubbletonC2 M ρ k s = d / Real.sin (A - B) := by
    rw [cmcBubbletonC2_eq_sqrt_div, sub_angle_eq hρ]
  have hsin_add : Real.sin (A + B) = -d * cmcBubbletonC2 M ρ k s := by
    rw [hc2]
    have hprod := sin_sub_mul_sin_add A B
    field_simp [hsin_sub]
    nlinarith
  have hfactor :
      Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * cmcBubbletonC2 M ρ k s +
        Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) =
        -d * (cmcBubbletonC2 M ρ k s - 1) := by
    rw [sub_angle_eq hρ, add_angle_eq hρ]
    change Real.sin (A - B) * cmcBubbletonC2 M ρ k s + Real.sin (A + B) = _
    rw [hsin_add, hc2, mul_div_cancel₀ _ hsin_sub]
    ring
  rw [hfactor]
  exact mul_ne_zero (neg_ne_zero.mpr hd0)
    (sub_ne_zero.mpr (cmcBubbletonC2_ne_one hM hρ hcos hnu hs))

/-- Algebraic identity equating the squared initial distance `|\hat{f}_{0,0} - f^*_{0,0}|^2`
(along the `\mathbf{j}`-axis for real `c_2`) to the rational trigonometric expression in `c_2`. -/
theorem bubbleton_initial_dist_sq {M ρ : ℕ} {k : ℤ} (hρ : 0 < ρ) (c₂ : ℝ)
    (hden : Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * c₂ +
      Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) ≠ 0) :
    (-(Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) * c₂ +
        Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M))) /
        (Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * c₂ +
          Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M))) - (-1)) ^ 2 =
      4 * (c₂ - 1) ^ 2 * Real.cos (Real.pi / M) ^ 2 * Real.sin (k * Real.pi / (ρ * M)) ^ 2 /
        (Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * c₂ +
          Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M))) ^ 2 := by
  rw [sub_angle_eq hρ, add_angle_eq hρ] at hden ⊢
  set A := Real.pi / M
  set B := (k : ℝ) * Real.pi / (ρ * M)
  have hdiff : Real.sin (A - B) - Real.sin (A + B) = -2 * Real.cos A * Real.sin B := by
    rw [Real.sin_sub, Real.sin_add]; ring
  have hfrac :
      -(Real.sin (A + B) * c₂ + Real.sin (A - B)) / (Real.sin (A - B) * c₂ + Real.sin (A + B)) -
          (-1) =
        (c₂ - 1) * (Real.sin (A - B) - Real.sin (A + B)) /
          (Real.sin (A - B) * c₂ + Real.sin (A + B)) := by
    rw [sub_neg_eq_add, eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
    ring
  rw [hfrac, hdiff, div_pow]
  ring

private lemma four_sub_inv_nuRes_one {M ρ : ℕ} {k : ℤ} (hM : 2 < M)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hnu : nuRes 1 M ρ k < 0) :
    4 - (nuRes 1 M ρ k)⁻¹ =
      4 * Real.cos (Real.pi / M) ^ 2 * Real.sin (k * Real.pi / (ρ * M)) ^ 2 /
        (Real.sin (k * Real.pi / (ρ * M)) ^ 2 - Real.sin (Real.pi / M) ^ 2) := by
  have hsinA := sin_pi_div_nat_ne_zero hM
  have hpos := sin_sq_sub_pos_of_nuRes_neg hM hcos hnu
  rw [nuRes_eq_sin_sq_sub_div 1 M ρ k hsinA hcos, inv_div]
  set A := Real.pi / M
  set B := (k : ℝ) * Real.pi / (ρ * M)
  have hne : Real.sin A ^ 2 - Real.sin B ^ 2 ≠ 0 := by linarith
  have hcA : Real.cos A ^ 2 = 1 - Real.sin A ^ 2 := by linarith [Real.sin_sq_add_cos_sq A]
  have hcB : Real.cos B ^ 2 = 1 - Real.sin B ^ 2 := by linarith [Real.sin_sq_add_cos_sq B]
  field_simp [hne, hpos.ne']
  rw [hcA, hcB]
  ring

/-- Characterization of all real solutions `c_2` to the discrete CMC bubbleton distance equation
`4(c_2 - 1)^2 \cos^2(\pi/M) \sin^2(k\pi/(\rho M)) / (\sin((\rho-k)\pi/(\rho M)) c_2 +
\sin((\rho+k)\pi/(\rho M)))^2 = 4 - 1/\nu`: they are precisely the two sign choices
`cmcBubbletonC2 M ρ k (±1)`. -/
theorem cmcBubbletonC2_dist_eq_iff {M ρ : ℕ} {k : ℤ} (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hnu : nuRes 1 M ρ k < 0) (c₂ : ℝ)
    (hden : Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * c₂ +
      Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) ≠ 0) :
    4 * (c₂ - 1) ^ 2 * Real.cos (Real.pi / M) ^ 2 * Real.sin (k * Real.pi / (ρ * M)) ^ 2 /
        (Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * c₂ +
          Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M))) ^ 2 =
        4 - (nuRes 1 M ρ k)⁻¹ ↔
      c₂ = cmcBubbletonC2 M ρ k 1 ∨ c₂ = cmcBubbletonC2 M ρ k (-1) := by
  have hu0 : Real.sin (Real.pi / M - k * Real.pi / (ρ * M)) ≠ 0 := by
    rw [← sub_angle_eq hρ]; exact sin_sub_ne_zero_of_nuRes_neg hM hρ hcos hnu
  have hpos := sin_sq_sub_pos_of_nuRes_neg hM hcos hnu
  have hsinA := sin_pi_div_nat_ne_zero hM
  have hcosA := cos_pi_div_nat_ne_zero hM
  rw [sub_angle_eq hρ, add_angle_eq hρ] at hden ⊢
  rw [four_sub_inv_nuRes_one hM hcos hnu]
  set A := Real.pi / M
  set B := (k : ℝ) * Real.pi / (ρ * M)
  set u := Real.sin (A - B)
  set v := Real.sin (A + B)
  have huv : u * v = Real.sin A ^ 2 - Real.sin B ^ 2 := sin_sub_mul_sin_add A B
  have hsinB : Real.sin B ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hpos; nlinarith [sq_nonneg (Real.sin A)]
  have huv_add : u + v ≠ 0 := by
    have h2 : u + v = 2 * Real.sin A * Real.cos B := by
      simp only [u, v, Real.sin_sub, Real.sin_add]; ring
    rw [h2]; exact mul_ne_zero (mul_ne_zero two_ne_zero hsinA) hcos
  have h4cs : 4 * Real.cos A ^ 2 * Real.sin B ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (pow_ne_zero 2 hden) hpos.ne']
  have hfactor :
      4 * (c₂ - 1) ^ 2 * Real.cos A ^ 2 * Real.sin B ^ 2 * (Real.sin B ^ 2 - Real.sin A ^ 2) -
        4 * Real.cos A ^ 2 * Real.sin B ^ 2 * (u * c₂ + v) ^ 2 =
        -(4 * Real.cos A ^ 2 * Real.sin B ^ 2) * (u + v) * (u * c₂ ^ 2 + v) := by
    have hneg : Real.sin B ^ 2 - Real.sin A ^ 2 = -(u * v) := by linarith
    rw [hneg]; ring
  have hval1 : cmcBubbletonC2 M ρ k 1 = Real.sqrt (Real.sin B ^ 2 - Real.sin A ^ 2) / u := by
    rw [cmcBubbletonC2_eq_sqrt_div, one_mul, sub_angle_eq hρ]
  have hvalm1 : cmcBubbletonC2 M ρ k (-1) = -(Real.sqrt (Real.sin B ^ 2 - Real.sin A ^ 2) / u) := by
    rw [cmcBubbletonC2_neg_sign, hval1]
  rw [hval1, hvalm1, ← sub_eq_zero, hfactor, mul_eq_zero, mul_eq_zero]
  simp only [neg_eq_zero, h4cs, huv_add, false_or]
  have hsq_iff :
      u * c₂ ^ 2 + v = 0 ↔
        c₂ ^ 2 = (Real.sqrt (Real.sin B ^ 2 - Real.sin A ^ 2) / u) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hpos.le, eq_div_iff (pow_ne_zero 2 hu0)]
    constructor
    · intro h
      have : u * (u * c₂ ^ 2 + v) = 0 := by rw [h, mul_zero]
      nlinarith
    · intro h
      have : u * (u * c₂ ^ 2 + v) = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_left hu0
  rw [hsq_iff, sq_eq_sq_iff_eq_or_eq_neg]

/-- For both sign choices `s = ±1`, `cmcBubbletonC2 M ρ k s` satisfies the discrete CMC bubbleton
distance equation `4(c_2 - 1)^2 \cos^2(\pi/M) \sin^2(k\pi/(\rho M)) / (\sin((\rho-k)\pi/(\rho M))
c_2 + \sin((\rho+k)\pi/(\rho M)))^2 = 4 - 1/\nu`. -/
theorem cmcBubbletonC2_satisfies_dist_eq {M ρ : ℕ} {k : ℤ} {s : ℝ} (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hnu : nuRes 1 M ρ k < 0)
    (hs : s = 1 ∨ s = -1) :
    4 * (cmcBubbletonC2 M ρ k s - 1) ^ 2 * Real.cos (Real.pi / M) ^ 2 *
        Real.sin (k * Real.pi / (ρ * M)) ^ 2 /
        (Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * cmcBubbletonC2 M ρ k s +
          Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M))) ^ 2 =
      4 - (nuRes 1 M ρ k)⁻¹ := by
  have hden := cmcBubbletonC2_denom_ne_zero hM hρ hcos hnu hs
  refine (cmcBubbletonC2_dist_eq_iff hM hρ hcos hnu (cmcBubbletonC2 M ρ k s) hden).2 ?_
  rcases hs with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Intended-domain verification on the discrete CMC bubbleton parameters `(M, ρ, k) = (40, 1, 2)`:
`ν < 0` and both sign choices of `cmcBubbletonC2` satisfy the exact CMC distance constraint. -/
theorem cmcBubbletonC2_example_40_1_2 {s : ℝ} (hs : s = 1 ∨ s = -1) :
    nuRes 1 40 1 2 < 0 ∧
      4 * (cmcBubbletonC2 40 1 2 s - 1) ^ 2 * Real.cos (Real.pi / 40) ^ 2 *
          Real.sin ((2 : ℤ) * Real.pi / ((1 : ℕ) * (40 : ℕ))) ^ 2 /
          (Real.sin (((1 : ℕ) - (2 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) * (40 : ℕ))) *
              cmcBubbletonC2 40 1 2 s +
            Real.sin (((1 : ℕ) + (2 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) * (40 : ℕ)))) ^ 2 =
        4 - (nuRes 1 40 1 2)⁻¹ := by
  have hnu : nuRes 1 40 1 (2 : ℕ) < 0 :=
    nuRes_one_lt_zero_of_gt (by decide) (by decide) (by decide) (by norm_num)
  have hcos : Real.cos (((2 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) * (40 : ℕ))) ≠ 0 := by
    have hpos : 0 < ((2 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) * (40 : ℕ)) := by
      push_cast; positivity
    have hlt : ((2 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) * (40 : ℕ)) < Real.pi / 2 := by
      push_cast; linarith [Real.pi_pos]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'
  exact ⟨hnu, cmcBubbletonC2_satisfies_dist_eq (by decide) (by decide) hcos hnu hs⟩

end CMCInitialCondition

/-! ### 4. Homogeneous torus resonance parameters -/

section HomogeneousTorus

/-- Squared radius parameter `p^2` of a discrete homogeneous torus in `S^3` matching the
`m`- and `n`-curvature-line resonance parameters for subdivisions `(M, N)`, cover counts
`(\rho_1, \rho_2)`, and winding integers `(k_1, k_2)`. -/
noncomputable def torusP2 (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) : ℝ :=
  (1 - (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2) /
    ((Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2 -
      (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2)

/-- Squared radius parameter `q^2` of a discrete homogeneous torus in `S^3` matching the
`m`- and `n`-curvature-line resonance parameters. -/
noncomputable def torusQ2 (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) : ℝ :=
  (1 - (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2) /
    ((Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2 -
      (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2)

/-- Common resonance spectral parameter
`\nu = \frac{1}{4}\bigl(\cot^2\frac{\pi}{N}\tan^2\frac{k_2\pi}{\rho_2 N} -
\cot^2\frac{\pi}{M}\tan^2\frac{k_1\pi}{\rho_1 M}\bigr)`
for discrete homogeneous tori in `S^3`. -/
noncomputable def torusNu (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) : ℝ :=
  (1 / 4) *
    ((Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2 -
      (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2)

/-- Unfolding identity for `torusP2`. -/
theorem torusP2_def (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    torusP2 M N ρ₁ ρ₂ k₁ k₂ =
      (1 - (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2) /
        ((Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2 -
          (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2) := by
  rfl

/-- Unfolding identity for `torusQ2`. -/
theorem torusQ2_def (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    torusQ2 M N ρ₁ ρ₂ k₁ k₂ =
      (1 - (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2) /
        ((Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2 -
          (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2) := by
  rfl

/-- Unfolding identity for `torusNu`. -/
theorem torusNu_def (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    torusNu M N ρ₁ ρ₂ k₁ k₂ =
      (1 / 4) *
        ((Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2 -
          (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2) := by
  rfl

@[simp]
theorem torusP2_neg_k1 (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    torusP2 M N ρ₁ ρ₂ (-k₁) k₂ = torusP2 M N ρ₁ ρ₂ k₁ k₂ := by
  simp only [torusP2, Int.cast_neg, neg_mul, neg_div, Real.tan_neg, neg_sq]

@[simp]
theorem torusP2_neg_k2 (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    torusP2 M N ρ₁ ρ₂ k₁ (-k₂) = torusP2 M N ρ₁ ρ₂ k₁ k₂ := by
  simp only [torusP2, Int.cast_neg, neg_mul, neg_div, Real.tan_neg, neg_sq]

@[simp]
theorem torusQ2_neg_k1 (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    torusQ2 M N ρ₁ ρ₂ (-k₁) k₂ = torusQ2 M N ρ₁ ρ₂ k₁ k₂ := by
  simp only [torusQ2, Int.cast_neg, neg_mul, neg_div, Real.tan_neg, neg_sq]

@[simp]
theorem torusQ2_neg_k2 (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    torusQ2 M N ρ₁ ρ₂ k₁ (-k₂) = torusQ2 M N ρ₁ ρ₂ k₁ k₂ := by
  simp only [torusQ2, Int.cast_neg, neg_mul, neg_div, Real.tan_neg, neg_sq]

@[simp]
theorem torusNu_neg_k1 (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    torusNu M N ρ₁ ρ₂ (-k₁) k₂ = torusNu M N ρ₁ ρ₂ k₁ k₂ := by
  simp only [torusNu, Int.cast_neg, neg_mul, neg_div, Real.tan_neg, neg_sq]

@[simp]
theorem torusNu_neg_k2 (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    torusNu M N ρ₁ ρ₂ k₁ (-k₂) = torusNu M N ρ₁ ρ₂ k₁ k₂ := by
  simp only [torusNu, Int.cast_neg, neg_mul, neg_div, Real.tan_neg, neg_sq]

/-- Nonvanishing of `torusNu` is equivalent to distinctness of the two curvature-line
trigonometric ratios. -/
theorem torusNu_ne_zero_iff (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0 ↔
      (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2 ≠
        (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2 := by
  rw [torusNu_def]
  simp only [ne_eq, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
  exact ne_comm

/-- The homogeneous torus squared radii satisfy `p^2 + q^2 = 1` whenever the two trigonometric
ratios are distinct (`torusNu ≠ 0`). -/
theorem torusP2_add_torusQ2 {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hν : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) :
    torusP2 M N ρ₁ ρ₂ k₁ k₂ + torusQ2 M N ρ₁ ρ₂ k₁ k₂ = 1 := by
  have hne := (torusNu_ne_zero_iff M N ρ₁ ρ₂ k₁ k₂).mp hν
  rw [torusP2_def, torusQ2_def]
  set c₁ := (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2
  set c₂ := (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2
  have h21 : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have h12 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h21, h12]
  ring

/-- Algebraic relation `1 - 4\nu p^2 = \cot^2(\pi/M)\tan^2(k_1\pi/(\rho_1 M))`. -/
theorem one_sub_four_mul_torusNu_mul_torusP2 {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hν : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) :
    1 - 4 * torusNu M N ρ₁ ρ₂ k₁ k₂ * torusP2 M N ρ₁ ρ₂ k₁ k₂ =
      (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2 := by
  have hne := (torusNu_ne_zero_iff M N ρ₁ ρ₂ k₁ k₂).mp hν
  rw [torusNu_def, torusP2_def]
  set c₁ := (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2
  set c₂ := (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2
  have h21 : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [h21]
  ring

/-- Algebraic relation `1 + 4\nu q^2 = \cot^2(\pi/N)\tan^2(k_2\pi/(\rho_2 N))`. -/
theorem one_add_four_mul_torusNu_mul_torusQ2 {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hν : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) :
    1 + 4 * torusNu M N ρ₁ ρ₂ k₁ k₂ * torusQ2 M N ρ₁ ρ₂ k₁ k₂ =
      (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2 := by
  have hne := (torusNu_ne_zero_iff M N ρ₁ ρ₂ k₁ k₂).mp hν
  rw [torusNu_def, torusQ2_def]
  set c₁ := (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2
  set c₂ := (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2
  have h12 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h12]
  ring

/-- The `m`-curvature-line resonance parameter with polarisation `p^2 = torusP2` equals
`torusNu`. -/
theorem torusNu_eq_nuRes_m {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hν : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) (hp : torusP2 M N ρ₁ ρ₂ k₁ k₂ ≠ 0) :
    nuRes (torusP2 M N ρ₁ ρ₂ k₁ k₂) M ρ₁ k₁ = torusNu M N ρ₁ ρ₂ k₁ k₂ := by
  have hne := (torusNu_ne_zero_iff M N ρ₁ ρ₂ k₁ k₂).mp hν
  rw [nuRes_def, torusP2_def, torusNu_def]
  rw [torusP2_def] at hp
  set c₁ := (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2
  set c₂ := (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2
  have h21 : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnum : 1 - c₁ ≠ 0 := fun h0 ↦ hp (by rw [h0, zero_div])
  field_simp [h21, hnum]

/-- The `n`-curvature-line resonance parameter with polarisation `-q^2 = -torusQ2` equals
`torusNu`. -/
theorem torusNu_eq_neg_nuRes_n {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hν : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) (hq : torusQ2 M N ρ₁ ρ₂ k₁ k₂ ≠ 0) :
    nuRes (-torusQ2 M N ρ₁ ρ₂ k₁ k₂) N ρ₂ k₂ = torusNu M N ρ₁ ρ₂ k₁ k₂ := by
  have hne := (torusNu_ne_zero_iff M N ρ₁ ρ₂ k₁ k₂).mp hν
  rw [nuRes_def, torusQ2_def, torusNu_def]
  rw [torusQ2_def] at hq
  set c₁ := (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2
  set c₂ := (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2
  have h12 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hnum : 1 - c₂ ≠ 0 := fun h0 ↦ hq (by rw [h0, zero_div])
  field_simp [h12, hnum]
  ring

/-- Both squared radii `p^2` and `q^2` are strictly positive (giving real homogeneous torus radii
`p, q` with `p^2 + q^2 = 1`) if and only if the two curvature-line trigonometric ratios lie on
opposite sides of `1`. -/
theorem torusP2_pos_and_torusQ2_pos_iff (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    (0 < torusP2 M N ρ₁ ρ₂ k₁ k₂ ∧ 0 < torusQ2 M N ρ₁ ρ₂ k₁ k₂) ↔
      (((Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2 < 1 ∧
          1 < (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2) ∨
        ((Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2 < 1 ∧
          1 < (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2)) := by
  rw [torusP2_def, torusQ2_def]
  set c₁ := (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * M)) ^ 2
  set c₂ := (Real.tan (Real.pi / N))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * N)) ^ 2
  constructor
  · rintro ⟨hp, hq⟩
    rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
    · left
      have h1 : 0 < 1 - c₁ := by rcases div_pos_iff.mp hp with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      have h2 : 1 - c₂ < 0 := by rcases div_pos_iff.mp hq with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      exact ⟨by linarith, by linarith⟩
    · simp [heq] at hp
    · right
      have h1 : 1 - c₁ < 0 := by rcases div_pos_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      have h2 : 0 < 1 - c₂ := by rcases div_pos_iff.mp hq with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · exact ⟨div_pos (by linarith) (by linarith), div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩

/-- Sufficient discrete condition for strictly positive homogeneous torus radii `p^2, q^2` and
positive common resonance parameter `ν`: `0 < k_1 < \rho_1` in the `m`-direction and
`0 < \rho_2 < k_2` with `k_2 / (\rho_2 N) < 1/2` in the `n`-direction. -/
theorem torusP2_pos_and_torusQ2_pos_of_lt_gt {M N ρ₁ ρ₂ k₁ k₂ : ℕ}
    (hM : 2 < M) (hN : 2 < N) (hk₁0 : 0 < k₁) (hk₁ρ : k₁ < ρ₁)
    (hρ₂ : 0 < ρ₂) (hρ₂k : ρ₂ < k₂) (hsmall : (k₂ : ℝ) / (ρ₂ * N) < 1 / 2) :
    0 < torusP2 M N ρ₁ ρ₂ k₁ k₂ ∧ 0 < torusQ2 M N ρ₁ ρ₂ k₁ k₂ ∧
      0 < torusNu M N ρ₁ ρ₂ k₁ k₂ := by
  have hc₁ := (cot_sq_mul_tan_sq_mem_Ioo_of_lt hM hk₁0 hk₁ρ).2
  have hc₂ := one_lt_cot_sq_mul_tan_sq_of_gt hN hρ₂ hρ₂k hsmall
  obtain ⟨hp, hq⟩ := (torusP2_pos_and_torusQ2_pos_iff M N ρ₁ ρ₂ k₁ k₂).2 (Or.inl ⟨hc₁, hc₂⟩)
  refine ⟨hp, hq, ?_⟩
  rw [torusNu_def]
  linarith

/-- Intended-domain verification on the discrete homogeneous torus parameters
`(M, N, ρ₁, ρ₂, k₁, k₂) = (12, 12, 3, 2, 2, 3)`: `p^2 > 0`, `q^2 > 0`, `p^2 + q^2 = 1`,
and both curvature-line resonance parameters coincide with `torusNu`. -/
theorem torus_example_12_12_3_2_2_3 :
    0 < torusP2 12 12 3 2 2 3 ∧
      0 < torusQ2 12 12 3 2 2 3 ∧
      torusP2 12 12 3 2 2 3 + torusQ2 12 12 3 2 2 3 = 1 ∧
      nuRes (torusP2 12 12 3 2 2 3) 12 3 2 = torusNu 12 12 3 2 2 3 ∧
      nuRes (-torusQ2 12 12 3 2 2 3) 12 2 3 = torusNu 12 12 3 2 2 3 := by
  obtain ⟨hp, hq, hν⟩ :=
    torusP2_pos_and_torusQ2_pos_of_lt_gt (M := 12) (N := 12) (ρ₁ := 3) (ρ₂ := 2) (k₁ := 2)
      (k₂ := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
  exact ⟨hp, hq, torusP2_add_torusQ2 hν.ne',
    torusNu_eq_nuRes_m hν.ne' hp.ne', torusNu_eq_neg_nuRes_n hν.ne' hq.ne'⟩

end HomogeneousTorus

/-! ### 5. Continuum limits of resonance points and torus radii -/

section ContinuumLimits

private lemma tendsto_tan_div_mul (c : ℝ) :
    Tendsto (fun M : ℕ ↦ Real.tan (c / M) * M) atTop (𝓝 c) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_div, Real.tan_zero, zero_mul]
    exact tendsto_const_nhds
  · have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have harg_nhds : Tendsto (fun M : ℕ ↦ c / (M : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul c
    have harg_ne : ∀ᶠ M : ℕ in atTop, c / (M : ℝ) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      exact div_ne_zero hc (by exact_mod_cast (show M ≠ 0 by omega))
    have harg : Tendsto (fun M : ℕ ↦ c / (M : ℝ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_nhds harg_ne
    have htan :
        Tendsto (fun M : ℕ ↦ c * (Real.tan (c / (M : ℝ)) / (c / (M : ℝ)))) atTop (𝓝 c) := by
      simpa only [Function.comp_apply, mul_one] using
        (Real.tendsto_tan_div_nhdsNE_zero.comp harg).const_mul c
    refine htan.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    field_simp [hc, hM0]

/-- Core trigonometric continuum limit: as `M → ∞`,
`\cot^2(\pi/M)\tan^2(k\pi/(\rho M)) \to k^2 / \rho^2` for any `ρ > 0` and `k ∈ ℤ`. -/
theorem tendsto_cot_sq_mul_tan_sq {ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    Tendsto
      (fun M : ℕ ↦ (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k * Real.pi / (ρ * M)) ^ 2)
      atTop (𝓝 ((k : ℝ) ^ 2 / (ρ : ℝ) ^ 2)) := by
  have hρ' : (ρ : ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h1 : Tendsto (fun M : ℕ ↦ (Real.tan (Real.pi / M) * M)⁻¹) atTop (𝓝 Real.pi⁻¹) :=
    (tendsto_tan_div_mul Real.pi).inv₀ Real.pi_ne_zero
  have h2 :
      Tendsto (fun M : ℕ ↦ Real.tan (((k : ℝ) * Real.pi / ρ) / M) * M)
        atTop (𝓝 ((k : ℝ) * Real.pi / ρ)) :=
    tendsto_tan_div_mul ((k : ℝ) * Real.pi / ρ)
  have hprod :
      Tendsto
        (fun M : ℕ ↦
          (Real.tan (Real.pi / M) * M)⁻¹ * (Real.tan (((k : ℝ) * Real.pi / ρ) / M) * M))
        atTop (𝓝 (Real.pi⁻¹ * ((k : ℝ) * Real.pi / ρ))) :=
    h1.mul h2
  have hlim : (Real.pi⁻¹ * ((k : ℝ) * Real.pi / ρ)) ^ 2 = (k : ℝ) ^ 2 / (ρ : ℝ) ^ 2 := by
    field_simp [Real.pi_ne_zero, hρ']
  have hsq := hprod.pow 2
  rw [hlim] at hsq
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hdiv : ((k : ℝ) * Real.pi / ρ) / M = (k : ℝ) * Real.pi / (ρ * M) := div_div _ _ _
  rw [hdiv, mul_inv, mul_pow, mul_pow]
  field_simp [hM0]

private lemma tendsto_cot_sq_mul_tan_sq_fst {ρ₁ : ℕ} (hρ₁ : 0 < ρ₁) (k₁ : ℤ) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        (Real.tan (Real.pi / p.1))⁻¹ ^ 2 * Real.tan (k₁ * Real.pi / (ρ₁ * p.1)) ^ 2)
      (atTop ×ˢ atTop) (𝓝 ((k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2)) :=
  (tendsto_cot_sq_mul_tan_sq hρ₁ k₁).comp tendsto_fst

private lemma tendsto_cot_sq_mul_tan_sq_snd {ρ₂ : ℕ} (hρ₂ : 0 < ρ₂) (k₂ : ℤ) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        (Real.tan (Real.pi / p.2))⁻¹ ^ 2 * Real.tan (k₂ * Real.pi / (ρ₂ * p.2)) ^ 2)
      (atTop ×ˢ atTop) (𝓝 ((k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2)) :=
  (tendsto_cot_sq_mul_tan_sq hρ₂ k₂).comp tendsto_snd

/-- Continuum limit of the general resonance parameter `nuRes α M ρ k` as `M → ∞`. -/
theorem tendsto_nuRes (α : ℝ) {ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    Tendsto (fun M : ℕ ↦ nuRes α M ρ k) atTop
      (𝓝 (((ρ : ℝ) ^ 2 - (k : ℝ) ^ 2) / (4 * α * (ρ : ℝ) ^ 2))) := by
  have hρ' : (ρ : ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hbase :
      Tendsto (fun M : ℕ ↦ nuRes α M ρ k) atTop
        (𝓝 ((1 / (4 * α)) * (1 - (k : ℝ) ^ 2 / (ρ : ℝ) ^ 2))) := by
    simpa only [nuRes_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cot_sq_mul_tan_sq hρ k)).const_mul
        (1 / (4 * α))
  have hlim :
      (1 / (4 * α)) * (1 - (k : ℝ) ^ 2 / (ρ : ℝ) ^ 2) =
        ((ρ : ℝ) ^ 2 - (k : ℝ) ^ 2) / (4 * α * (ρ : ℝ) ^ 2) := by
    by_cases hα : α = 0
    · simp [hα]
    · field_simp [hα, hρ']
  rwa [hlim] at hbase

/-- Surface of revolution continuum limit: as `M → ∞`, the discrete resonance parameter converges
to the smooth resonance point `(\rho^2 - k^2) / (4\rho^2)`. -/
theorem tendsto_nuRes_one {ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    Tendsto (fun M : ℕ ↦ nuRes 1 M ρ k) atTop
      (𝓝 (((ρ : ℝ) ^ 2 - (k : ℝ) ^ 2) / (4 * (ρ : ℝ) ^ 2))) := by
  simpa only [mul_one] using tendsto_nuRes 1 hρ k

/-- Homogeneous torus continuum limit: as `(M, N) → (∞, ∞)`, the common discrete resonance
parameter converges to `\frac{1}{4}(k_2^2/\rho_2^2 - k_1^2/\rho_1^2)`. -/
theorem tendsto_torusNu {ρ₁ ρ₂ : ℕ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (k₁ k₂ : ℤ) :
    Tendsto (fun p : ℕ × ℕ ↦ torusNu p.1 p.2 ρ₁ ρ₂ k₁ k₂) (atTop ×ˢ atTop)
      (𝓝 ((1 / 4 : ℝ) * ((k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2 - (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2))) := by
  simpa only [torusNu_def] using
    ((tendsto_cot_sq_mul_tan_sq_snd hρ₂ k₂).sub
      (tendsto_cot_sq_mul_tan_sq_fst hρ₁ k₁)).const_mul (1 / 4 : ℝ)

/-- Continuum limit of the discrete homogeneous torus squared radius `p^2` as
`(M, N) → (∞, ∞)`. -/
theorem tendsto_torusP2 {ρ₁ ρ₂ : ℕ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (k₁ k₂ : ℤ)
    (hne : (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2 ≠ (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2) :
    Tendsto (fun p : ℕ × ℕ ↦ torusP2 p.1 p.2 ρ₁ ρ₂ k₁ k₂) (atTop ×ˢ atTop)
      (𝓝 ((1 - (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2) /
        ((k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2 - (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2))) := by
  have h1 := tendsto_cot_sq_mul_tan_sq_fst hρ₁ k₁
  have h2 := tendsto_cot_sq_mul_tan_sq_snd hρ₂ k₂
  simp_rw [torusP2_def]
  exact ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).div (h2.sub h1) (sub_ne_zero.mpr hne.symm)

/-- Continuum limit of the discrete homogeneous torus squared radius `q^2` as
`(M, N) → (∞, ∞)`. -/
theorem tendsto_torusQ2 {ρ₁ ρ₂ : ℕ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (k₁ k₂ : ℤ)
    (hne : (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2 ≠ (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2) :
    Tendsto (fun p : ℕ × ℕ ↦ torusQ2 p.1 p.2 ρ₁ ρ₂ k₁ k₂) (atTop ×ˢ atTop)
      (𝓝 ((1 - (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2) /
        ((k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2))) := by
  have h1 := tendsto_cot_sq_mul_tan_sq_fst hρ₁ k₁
  have h2 := tendsto_cot_sq_mul_tan_sq_snd hρ₂ k₂
  simp_rw [torusQ2_def]
  exact ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).div (h1.sub h2) (sub_ne_zero.mpr hne)

/-- Continuum limit `\lim_{M, N \to \infty} (1 - 4\nu p^2) = k_1^2 / \rho_1^2`, recovering the
smooth homogeneous torus radius relation. -/
theorem tendsto_one_sub_four_nu_p2 {ρ₁ ρ₂ : ℕ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (k₁ k₂ : ℤ)
    (hne : (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2 ≠ (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        1 - 4 * torusNu p.1 p.2 ρ₁ ρ₂ k₁ k₂ * torusP2 p.1 p.2 ρ₁ ρ₂ k₁ k₂)
      (atTop ×ˢ atTop) (𝓝 ((k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2)) := by
  have hcomb :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_torusNu hρ₁ hρ₂ k₁ k₂).const_mul (4 : ℝ)).mul
        (tendsto_torusP2 hρ₁ hρ₂ k₁ k₂ hne))
  set L₁ := (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2
  set L₂ := (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2
  have hsub : L₂ - L₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hlim : 1 - 4 * ((1 / 4 : ℝ) * (L₂ - L₁)) * ((1 - L₁) / (L₂ - L₁)) = L₁ := by
    field_simp [hsub]
    ring
  rwa [hlim] at hcomb

/-- Continuum limit `\lim_{M, N \to \infty} (1 + 4\nu q^2) = k_2^2 / \rho_2^2`, recovering the
smooth homogeneous torus radius relation. -/
theorem tendsto_one_add_four_nu_q2 {ρ₁ ρ₂ : ℕ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (k₁ k₂ : ℤ)
    (hne : (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2 ≠ (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2) :
    Tendsto
      (fun p : ℕ × ℕ ↦
        1 + 4 * torusNu p.1 p.2 ρ₁ ρ₂ k₁ k₂ * torusQ2 p.1 p.2 ρ₁ ρ₂ k₁ k₂)
      (atTop ×ˢ atTop) (𝓝 ((k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2)) := by
  have hcomb :=
    (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_torusNu hρ₁ hρ₂ k₁ k₂).const_mul (4 : ℝ)).mul
        (tendsto_torusQ2 hρ₁ hρ₂ k₁ k₂ hne))
  set L₁ := (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2
  set L₂ := (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2
  have hsub : L₁ - L₂ ≠ 0 := sub_ne_zero.mpr hne
  have hlim : 1 + 4 * ((1 / 4 : ℝ) * (L₂ - L₁)) * ((1 - L₂) / (L₁ - L₂)) = L₂ := by
    field_simp [hsub]
    ring
  rwa [hlim] at hcomb

/-- Any smooth-torus winding pair `(k_1/\rho_1, k_2/\rho_2)` straddling `1` produces strictly
positive discrete squared radii `p^2, q^2` for all sufficiently large subdivisions `(M, N)`. -/
theorem eventually_torusP2_pos_and_torusQ2_pos {ρ₁ ρ₂ : ℕ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    {k₁ k₂ : ℤ}
    (h : ((k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2 < 1 ∧ 1 < (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2) ∨
      ((k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2 < 1 ∧ 1 < (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2)) :
    ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      0 < torusP2 p.1 p.2 ρ₁ ρ₂ k₁ k₂ ∧ 0 < torusQ2 p.1 p.2 ρ₁ ρ₂ k₁ k₂ := by
  have hne : (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2 ≠ (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2 := by
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> linarith
  have hp_pos :
      0 < (1 - (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2) /
        ((k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2 - (k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2) := by
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hq_pos :
      0 < (1 - (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2) /
        ((k₁ : ℝ) ^ 2 / (ρ₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2 / (ρ₂ : ℝ) ^ 2) := by
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hep := (tendsto_torusP2 hρ₁ hρ₂ k₁ k₂ hne).eventually (lt_mem_nhds hp_pos)
  have heq := (tendsto_torusQ2 hρ₁ hρ₂ k₁ k₂ hne).eventually (lt_mem_nhds hq_pos)
  exact hep.and heq

end ContinuumLimits

end Papers.arxiv_2401_06570
