module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Yong, "Weighted Orlicz-Poincaré
   inequalities in product spaces", arXiv:2409.19102v2, https://arxiv.org/abs/2409.19102v2, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129680. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.WeightedOrliczPoincare.Defs
public import Papers.arxiv_2409_19102.Defs

/-!
# Muckenhoupt–Hardy Constants and Two-Dimensional Prefactors

This module specializes the one-dimensional weighted Orlicz–Poincaré constants
`MeasureTheory.poincareConst` ($K_{p,\Phi}$), `MeasureTheory.poincareTildeConst`
($\widetilde{K}_{p,\Phi}$), and `MeasureTheory.poincareC0` ($C_0(\Phi)$) to the product-space
setting of Lucas Yong, *"Weighted Orlicz-Poincaré inequalities in product spaces"*
(`arXiv:2409.19102`, `main.tex`, Section 1):

* `Papers.«arxiv-2409.19102».poincareConst_one_eq_tilde`: equality
  $K_{1,\Phi}(\mu, \nu, w) = \widetilde{K}_{1,\Phi}(\mu, \nu, w)$ for $p = 1$.
* `Papers.«arxiv-2409.19102».poincareTildeConst_le_poincareConst_paper`: comparison
  $\widetilde{K}_{p,\Phi}(\mu, \nu, w) \le K_{p,\Phi}(\mu, \nu, w)$ for invertible
  submultiplicative Young functions $\Phi$ (Remark 1).
* `Papers.«arxiv-2409.19102».poincareConst_powerYoung_eq_tilde`: exact coincidence
  $K_{p,\Phi}(\mu, \nu, w) = \widetilde{K}_{p,\Phi}(\mu, \nu, w)$ when $\Phi(t) = |t|^q$
  (`powerYoung q`, $1 \le q$, Remark 1).
* `poincareC0_powerYoung`: explicit evaluation of
  $C_0(\Phi) = 2 [\Phi^{-1}(1/2)]^{-1}$ for $\Phi(t) = |t|^q$ (`powerYoung q`, $1 \le q$).
* `Papers.«arxiv-2409.19102».twoDimSufficiencyConst`: the admissible factor-wise constants
  $C_i = K_{1,\Phi}(\mu_i, \nu_i, w_i)$ for $p_i = 1$ and
  $C_i = C_0(\Phi) \cdot K_{p_i,\Phi}(\mu_i, \nu_i, w_i)$ for $p_i > 1$.
* `Papers.«arxiv-2409.19102».twoDimSecondTermFactor` and
  `Papers.«arxiv-2409.19102».twoDimSecondTermFactorPrinted`: the corrected prefactor
  $2 [\Phi^{-1}(1/\mu_1(I))]^{-1} / \nu_1(I)^{1/s_1}$ and the printed prefactor
  $2 [\Phi^{-1}(1/\mu_1(I))]^{-1} / \nu_1(I)^{s_1}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.19102`, Section 1):
* L30–78: `MeasureTheory.poincareConstOne`, `MeasureTheory.poincareConst`,
  `MeasureTheory.poincareTildeConst`, `Papers.«arxiv-2409.19102».poincareConst_one_eq_tilde`.
* Remark 1 (L80–88): `Papers.«arxiv-2409.19102».poincareTildeConst_le_poincareConst_paper`,
  `Papers.«arxiv-2409.19102».poincareConst_powerYoung_eq_tilde`.
* L100, L104–109, L123: `Papers.«arxiv-2409.19102».twoDimSufficiencyConst`,
  `Papers.«arxiv-2409.19102».twoDimSecondTermFactor`,
  `Papers.«arxiv-2409.19102».twoDimSecondTermFactorPrinted`.
-/

public noncomputable section

namespace Papers.arxiv_2409_19102

open MeasureTheory Set
open scoped ENNReal NNReal

section OneDimConstants

/-- At `p = 1`, the sufficiency constant `K_{1, Φ}` and necessity constant `\widetilde{K}_{1, Φ}`
coincide identically. -/
theorem poincareConst_one_eq_tilde (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ)
    (w : ℝ → ℝ≥0∞) (a b : ℝ) :
    poincareConst Φ μ ν w 1 a b = poincareTildeConst Φ μ ν w 1 a b := by
  rw [poincareConst_one, poincareTildeConst_one]

/-- **Remark 1 (general comparison)**: for every invertible submultiplicative Young function `Φ`,
`\widetilde{K}_{p, Φ}(μ, ν, w) ≤ K_{p, Φ}(μ, ν, w)`. -/
theorem poincareTildeConst_le_poincareConst_paper {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsInvertibleYoung Φ) (hsub : IsSubmultiplicativeYoung Φ)
    (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞) (p a b : ℝ) :
    poincareTildeConst Φ μ ν w p a b ≤ poincareConst Φ μ ν w p a b :=
  poincareTildeConst_le_poincareConst hΦ hsub μ ν w p a b

/-- **Remark 1 (power-function equality)**: when `Φ(t) = |t|^q` (`powerYoung q` with `1 ≤ q`),
`K_{p, Φ}(μ, ν, w) = \widetilde{K}_{p, Φ}(μ, ν, w)`. -/
theorem poincareConst_powerYoung_eq_tilde {q : ℝ} (hq : 1 ≤ q)
    (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞) (p a b : ℝ) :
    poincareConst (powerYoung q) μ ν w p a b = poincareTildeConst (powerYoung q) μ ν w p a b :=
  poincareConst_powerYoung_eq_poincareTildeConst hq μ ν w p a b

/-- Explicit evaluation of `C₀(Φ) = 2 [Φ⁻¹(1/2)]⁻¹` when `Φ(t) = |t|^q` (`1 ≤ q`). -/
theorem poincareC0_powerYoung {q : ℝ} (hq : 1 ≤ q) :
    poincareC0 (powerYoung q) = 2 * ((1 / 2 : ℝ≥0∞) ^ (1 / q))⁻¹ := by
  rw [poincareC0_def, youngInvENN_powerYoung hq]

end OneDimConstants

section TwoDimConstants

/-- Admissible factor-wise constant in the two-dimensional weighted Orlicz–Poincaré sufficiency
inequality: `K_{1, Φ}(μ, ν, w)` when `p = 1`, and `C₀(Φ) * K_{p, Φ}(μ, ν, w)` when `p > 1`. -/
def twoDimSufficiencyConst (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) : ℝ≥0∞ :=
  (if p = 1 then 1 else poincareC0 Φ) * poincareConst Φ μ ν w p a b

/-- Definitional unfolding of `Papers.«arxiv-2409.19102».twoDimSufficiencyConst`. -/
theorem twoDimSufficiencyConst_def (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) :
    twoDimSufficiencyConst Φ μ ν w p a b =
      (if p = 1 then 1 else poincareC0 Φ) * poincareConst Φ μ ν w p a b := (rfl)

/-- At `p = 1`, `twoDimSufficiencyConst Φ μ ν w 1 a b = K_{1, Φ}(μ, ν, w)`. -/
@[simp]
theorem twoDimSufficiencyConst_one (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (a b : ℝ) :
    twoDimSufficiencyConst Φ μ ν w 1 a b = poincareConstOne Φ μ ν w a b := by
  simp [twoDimSufficiencyConst_def, poincareConst_one]

/-- For `1 < p`, `twoDimSufficiencyConst Φ μ ν w p a b = C₀(Φ) * K_{p, Φ}(μ, ν, w)`. -/
theorem twoDimSufficiencyConst_of_one_lt {Φ : ℝ≥0 → ℝ≥0∞} {μ ν : Measure ℝ}
    {w : ℝ → ℝ≥0∞} {p a b : ℝ} (hp : 1 < p) :
    twoDimSufficiencyConst Φ μ ν w p a b = poincareC0 Φ * poincareConst Φ μ ν w p a b := by
  simp [twoDimSufficiencyConst_def, hp.ne']

/-- Corrected second-term prefactor `2 [Φ⁻¹(1 / μ₁(I))]⁻¹ / ν₁(I)^{1/s₁}` in the two-dimensional
weighted Orlicz–Poincaré inequality (as derived via Hölder's inequality at `main.tex:397`). -/
def twoDimSecondTermFactor (Φ : ℝ≥0 → ℝ≥0∞) (μ₁ ν₁ : Measure ℝ) (s₁ a b : ℝ) : ℝ≥0∞ :=
  2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ / (ν₁ (Icc a b)) ^ (1 / s₁)

/-- Definitional unfolding of `Papers.«arxiv-2409.19102».twoDimSecondTermFactor`. -/
theorem twoDimSecondTermFactor_def (Φ : ℝ≥0 → ℝ≥0∞) (μ₁ ν₁ : Measure ℝ) (s₁ a b : ℝ) :
    twoDimSecondTermFactor Φ μ₁ ν₁ s₁ a b =
      2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ / (ν₁ (Icc a b)) ^ (1 / s₁) := (rfl)

/-- Printed second-term prefactor `2 [Φ⁻¹(1 / μ₁(I))]⁻¹ / ν₁(I)^{s₁}` appearing in `main.tex:100`
and `main.tex:123`. -/
def twoDimSecondTermFactorPrinted (Φ : ℝ≥0 → ℝ≥0∞) (μ₁ ν₁ : Measure ℝ) (s₁ a b : ℝ) : ℝ≥0∞ :=
  2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ / (ν₁ (Icc a b)) ^ s₁

/-- Definitional unfolding of `Papers.«arxiv-2409.19102».twoDimSecondTermFactorPrinted`. -/
theorem twoDimSecondTermFactorPrinted_def (Φ : ℝ≥0 → ℝ≥0∞) (μ₁ ν₁ : Measure ℝ)
    (s₁ a b : ℝ) :
    twoDimSecondTermFactorPrinted Φ μ₁ ν₁ s₁ a b =
      2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ / (ν₁ (Icc a b)) ^ s₁ := (rfl)

/-- The corrected and printed second-term prefactors agree when `s₁ = 1`. -/
theorem twoDimSecondTermFactor_eq_printed_of_one (Φ : ℝ≥0 → ℝ≥0∞) (μ₁ ν₁ : Measure ℝ)
    (a b : ℝ) :
    twoDimSecondTermFactor Φ μ₁ ν₁ 1 a b = twoDimSecondTermFactorPrinted Φ μ₁ ν₁ 1 a b := by
  simp [twoDimSecondTermFactor_def, twoDimSecondTermFactorPrinted_def]

/-- The corrected and printed second-term prefactors agree when `ν₁(I) = 1`. -/
theorem twoDimSecondTermFactor_eq_printed_of_measure_one (Φ : ℝ≥0 → ℝ≥0∞) {μ₁ ν₁ : Measure ℝ}
    {s₁ a b : ℝ} (hν₁ : ν₁ (Icc a b) = 1) :
    twoDimSecondTermFactor Φ μ₁ ν₁ s₁ a b = twoDimSecondTermFactorPrinted Φ μ₁ ν₁ s₁ a b := by
  simp [twoDimSecondTermFactor_def, twoDimSecondTermFactorPrinted_def, hν₁]

end TwoDimConstants

end Papers.arxiv_2409_19102
