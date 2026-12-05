module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Christian Bick, Péter L.
   Simon, "Decoding how higher-order network interactions shape complex contagion dynamics",
   arXiv:2410.15330 (v1), https://arxiv.org/abs/2410.15330, DOI:
   https://doi.org/10.1007/s00285-025-02247-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15330.TwoPopAsymmetric

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Full Nine-Equilibrium and Isola-Fold Multistability Regimes (Figures 8 and 9)

Formalization in Lean under standard Lean axioms of the complete steady-state classifications for
the coupled two-population higher-order SIS system in Sections 4.1.4 and 4.2 of Kiss, Bick, and
Simon (`arXiv:2410.15330v1`):
1. `symm_figure7_nine_equilibria`: all 9 pairwise distinct equilibria in `[0, 1)²` for the symmetric
   Figures 7–8 parameters (`d₁ = 4, d₂ = 3, d₃ = 3, d₄ = 4, h₁ = 1, h₂ = 1, γ = 1, β = 77/20,
   τ = 3/100`): 4 locally asymptotically stable states (`yA = 0, yB, yC, yD`), 4 saddles, and 1
   source.
2. `nonsymm_figure8_nine_equilibria`: all 9 pairwise distinct equilibria in `[0, 1)²` for the
   nonsymmetric Figure 9 parameters (`d₁ = 4, d₂ = 3, d₃ = 4, d₄ = 5, h₁ = 1, h₂ = 101/100,
   γ = 1, β = 77/20`) at `τ = 7/250 = 0.028`: 4 locally asymptotically stable states, 4 saddles, and
   1 source.
3. `nonsymm_figure8_tau003_classification` and `nonsymm_figure8_tau003_counterexample`: exact
   Bernstein and Jacobian classification of all equilibria in `[0, 1)²` for Figure 9's
   nonsymmetric parameters at `τ = 3/100 = 0.03`, showing there are exactly 6 nontrivial
   equilibria (2 stable, 3 saddles, 1 source) and hence at most 3 locally asymptotically stable
   equilibria total (refuting the Figure 9 caption's `τ = 0.03` claim of 8 nontrivial / 4 stable
   equilibria).

## Main declarations

- `symm_figure7_nine_equilibria`
- `nonsymm_figure8_nine_equilibria`
- `nonsymm_figure8_tau003_classification`
- `nonsymm_figure8_tau003_counterexample`

## Source correspondence

- Section 4.1.4 & Figure 8:
  `symm_figure7_nine_equilibria`.
- Section 4.2 & Figure 9:
  `nonsymm_figure8_nine_equilibria`, `nonsymm_figure8_tau003_classification`,
  `nonsymm_figure8_tau003_counterexample`.

## Formalization Notes

In Section 4.2 (`\label{fig:non_symmetric_bif_phaseplane}` caption and lines 1263–1265,
`arXiv:2410.15330v1`), at `τ = 0.03` the upper isola fold near `τ ≈ 0.02929` has already
occurred; `nonsymm_figure8_tau003_classification` proves that `[0, 1)²` contains exactly 6
nontrivial equilibria (7 total) and 3 locally asymptotically stable equilibria (0, `yB`, `yC`),
while `nonsymm_figure8_nine_equilibria` certifies all 9 equilibria (4 stable, 4 saddles, 1 source)
at `τ = 7/250 = 0.028`.
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2410_15330

/-! ### 1. Box Certification Helpers for Saddles and Sources -/

section BoxUnstableHelpers

private lemma lower_le_asymmFirstElimY2' {d₁ d₂ h₁ γ β τ a₁ b₁ y₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hh₁ : 0 ≤ h₁) (hγ : 0 < γ) (hβ : 0 ≤ β) (hτ : 0 < τ)
    (ha₁ : 0 < a₁) (hb₁ : b₁ < 1) (hy₁ : y₁ ∈ Set.Icc a₁ b₁) :
    asymmFirstElimY2Lower d₁ d₂ h₁ γ β τ a₁ b₁ ≤ asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁ := by
  have h1a : 0 < 1 - a₁ := by linarith [hy₁.1, hy₁.2]
  have h1y : 0 < 1 - y₁ := by linarith [hy₁.2]
  have hya : 0 ≤ y₁ - a₁ := sub_nonneg.mpr hy₁.1
  have hby : 0 ≤ b₁ - y₁ := sub_nonneg.mpr hy₁.2
  have hby_sum : 0 ≤ b₁ + y₁ := by linarith [ha₁, hy₁.1, hy₁.2]
  have hfrac : γ * a₁ / (1 - a₁) ≤ γ * y₁ / (1 - y₁) := by
    rw [← sub_nonneg, show γ * y₁ / (1 - y₁) - γ * a₁ / (1 - a₁) =
        γ * (y₁ - a₁) / ((1 - a₁) * (1 - y₁)) from by field_simp; ring]
    positivity
  have hquad : β * h₁ * y₁ ^ 2 ≤ β * h₁ * b₁ ^ 2 := by
    rw [← sub_nonneg, show β * h₁ * b₁ ^ 2 - β * h₁ * y₁ ^ 2 =
        β * h₁ * (b₁ - y₁) * (b₁ + y₁) from by ring]
    positivity
  have hlin : τ * d₁ * y₁ ≤ τ * d₁ * b₁ :=
    mul_le_mul_of_nonneg_left hy₁.2 (mul_pos hτ hd₁).le
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos hτ hd₂).le

private lemma asymmFirstElimY2_le_upper' {d₁ d₂ h₁ γ β τ a₁ b₁ y₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hh₁ : 0 ≤ h₁) (hγ : 0 < γ) (hβ : 0 ≤ β) (hτ : 0 < τ)
    (ha₁ : 0 < a₁) (hb₁ : b₁ < 1) (hy₁ : y₁ ∈ Set.Icc a₁ b₁) :
    asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁ ≤ asymmFirstElimY2Upper d₁ d₂ h₁ γ β τ a₁ b₁ := by
  have h1b : 0 < 1 - b₁ := by linarith
  have h1y : 0 < 1 - y₁ := by linarith [hy₁.2]
  have hby : 0 ≤ b₁ - y₁ := sub_nonneg.mpr hy₁.2
  have hya : 0 ≤ y₁ - a₁ := sub_nonneg.mpr hy₁.1
  have hya_sum : 0 ≤ y₁ + a₁ := by linarith [ha₁, hy₁.1]
  have hfrac : γ * y₁ / (1 - y₁) ≤ γ * b₁ / (1 - b₁) := by
    rw [← sub_nonneg, show γ * b₁ / (1 - b₁) - γ * y₁ / (1 - y₁) =
        γ * (b₁ - y₁) / ((1 - y₁) * (1 - b₁)) from by field_simp; ring]
    positivity
  have hquad : β * h₁ * a₁ ^ 2 ≤ β * h₁ * y₁ ^ 2 := by
    rw [← sub_nonneg, show β * h₁ * y₁ ^ 2 - β * h₁ * a₁ ^ 2 =
        β * h₁ * (y₁ - a₁) * (y₁ + a₁) from by ring]
    positivity
  have hlin : τ * d₁ * a₁ ≤ τ * d₁ * y₁ :=
    mul_le_mul_of_nonneg_left hy₁.1 (mul_pos hτ hd₁).le
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos hτ hd₂).le

private lemma diag_entry_lower_bound {dA dB h τ aA bA bB yA yB : ℝ} (γ : ℝ)
    (hdA : 0 < dA) (hdB : 0 < dB) (hh : 0 ≤ h) (hτ : 0 < τ)
    (haA : 0 < aA) (hyA_low : aA ≤ yA) (hyA_high : yA ≤ bA) (hyB_high : yB ≤ bB) :
    τ * dA * (1 - bA) - τ * (dA * bA + dB * bB) + h * (2 * aA - 3 * bA ^ 2) - γ ≤
      τ * dA * (1 - yA) - τ * (dA * yA + dB * yB) + h * (2 * yA - 3 * yA ^ 2) - γ := by
  have h1 : τ * dA * (1 - bA) ≤ τ * dA * (1 - yA) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_pos hτ hdA).le
  have h2 : τ * (dA * yA + dB * yB) ≤ τ * (dA * bA + dB * bB) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hyA_high hdA.le)
        (mul_le_mul_of_nonneg_left hyB_high hdB.le))
      hτ.le
  have h3 : h * (2 * aA - 3 * bA ^ 2) ≤ h * (2 * yA - 3 * yA ^ 2) := by
    rw [← sub_nonneg, show h * (2 * yA - 3 * yA ^ 2) - h * (2 * aA - 3 * bA ^ 2) =
        h * (2 * (yA - aA) + 3 * (bA - yA) * (bA + yA)) from by ring]
    have hya : 0 ≤ yA - aA := sub_nonneg.mpr hyA_low
    have hby : 0 ≤ bA - yA := sub_nonneg.mpr hyA_high
    have hsum : 0 ≤ bA + yA := by linarith
    positivity
  linarith

private lemma diag_entry_upper_bound {dA dB h τ aA bA aB yA yB : ℝ} (γ : ℝ)
    (hdA : 0 < dA) (hdB : 0 < dB) (hh : 0 ≤ h) (hτ : 0 < τ)
    (haA : 0 < aA) (hyA_low : aA ≤ yA) (hyA_high : yA ≤ bA) (hyB_low : aB ≤ yB) :
    τ * dA * (1 - yA) - τ * (dA * yA + dB * yB) + h * (2 * yA - 3 * yA ^ 2) - γ ≤
      τ * dA * (1 - aA) - τ * (dA * aA + dB * aB) + h * (2 * bA - 3 * aA ^ 2) - γ := by
  have h1 : τ * dA * (1 - yA) ≤ τ * dA * (1 - aA) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_pos hτ hdA).le
  have h2 : τ * (dA * aA + dB * aB) ≤ τ * (dA * yA + dB * yB) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hyA_low hdA.le)
        (mul_le_mul_of_nonneg_left hyB_low hdB.le))
      hτ.le
  have h3 : h * (2 * yA - 3 * yA ^ 2) ≤ h * (2 * bA - 3 * aA ^ 2) := by
    rw [← sub_nonneg, show h * (2 * bA - 3 * aA ^ 2) - h * (2 * yA - 3 * yA ^ 2) =
        h * (2 * (bA - yA) + 3 * (yA - aA) * (yA + aA)) from by ring]
    have hba : 0 ≤ bA - yA := sub_nonneg.mpr hyA_high
    have hya : 0 ≤ yA - aA := sub_nonneg.mpr hyA_low
    have hsum : 0 ≤ yA + aA := by linarith
    positivity
  linarith

private lemma continuousOn_reducedSecondCoord' (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ b₁ : ℝ)
    (hb₁ : b₁ < 1) :
    ContinuousOn (reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) (Set.Icc a₁ b₁) := by
  have hy₂ : ContinuousOn (asymmFirstElimY2 d₁ d₂ h₁ γ β τ) (Set.Icc a₁ b₁) := by
    simp only [asymmFirstElimY2_def]
    refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · exact ContinuousOn.div (continuousOn_const.mul continuousOn_id)
        (continuousOn_const.sub continuousOn_id) fun y hy ↦ by linarith [hy.2]
    · exact continuousOn_const.mul (continuousOn_id.pow 2)
    · exact continuousOn_const.mul continuousOn_id
  have hred : reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ = fun y₁ ↦
      τ * (1 - asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) *
        (d₃ * y₁ + d₄ * asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) +
      β * h₂ * (1 - asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) *
        (asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁) ^ 2 -
      γ * asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁ := by
    ext y₁; simp only [reducedSecondCoord_apply, asymmTwoPopField_one]; rfl
  rw [hred]
  exact ((continuousOn_const.mul (continuousOn_const.sub hy₂)).mul
    ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hy₂))).add
    ((continuousOn_const.mul (continuousOn_const.sub hy₂)).mul (hy₂.pow 2)) |>.sub
    (continuousOn_const.mul hy₂)

private lemma exists_saddle_in_Ico_of_box
    (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ b₁ a₂ b₂ : ℝ)
    (hd₁ : 0 < d₁ := by norm_num) (hd₂ : 0 < d₂ := by norm_num)
    (hd₃ : 0 < d₃ := by norm_num) (hd₄ : 0 < d₄ := by norm_num)
    (hh₁ : 0 ≤ h₁ := by norm_num) (hh₂ : 0 ≤ h₂ := by norm_num)
    (hγ : 0 < γ := by norm_num) (hβ : 0 < β := by norm_num) (hτ : 0 < τ := by norm_num)
    (ha₁ : 0 < a₁ := by norm_num) (hab₁ : a₁ < b₁ := by norm_num) (hb₁ : b₁ < 1 := by norm_num)
    (ha₂ : 0 < a₂ := by norm_num) (hb₂ : b₂ < 1 := by norm_num)
    (hlow : a₂ ≤ asymmFirstElimY2Lower d₁ d₂ h₁ γ β τ a₁ b₁ := by
      norm_num [asymmFirstElimY2Lower_apply])
    (hhigh : asymmFirstElimY2Upper d₁ d₂ h₁ γ β τ a₁ b₁ ≤ b₂ := by
      norm_num [asymmFirstElimY2Upper_apply])
    (hsign : reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ *
      reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ b₁ ≤ 0 := by
      norm_num [reducedSecondCoord_apply, asymmFirstElimY2_apply])
    (hopp :
      ((τ * d₁ * (1 - a₁) - τ * (d₁ * a₁ + d₂ * a₂) +
          β * h₁ * (2 * b₁ - 3 * a₁ ^ 2) - γ < 0) ∧
        (0 < τ * d₄ * (1 - b₂) - τ * (d₃ * b₁ + d₄ * b₂) +
          β * h₂ * (2 * a₂ - 3 * b₂ ^ 2) - γ)) ∨
      ((0 < τ * d₁ * (1 - b₁) - τ * (d₁ * b₁ + d₂ * b₂) +
          β * h₁ * (2 * a₁ - 3 * b₁ ^ 2) - γ) ∧
        (τ * d₄ * (1 - a₂) - τ * (d₃ * a₁ + d₄ * a₂) +
          β * h₂ * (2 * b₂ - 3 * a₂ ^ 2) - γ < 0)) := by
      first
      | (left; constructor <;> (norm_num; done))
      | (right; constructor <;> (norm_num; done))) :
    ∃ yStar : Fin 2 → ℝ,
      (∀ i, yStar i ∈ Set.Ico 0 1) ∧
      yStar 0 ∈ Set.Icc a₁ b₁ ∧
      asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar = 0 ∧
      (asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar).det < 0 ∧
      ¬ ODE.IsLyapunovStable (asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) yStar ∧
      ¬ ODE.IsLocallyAsymptoticallyStable (asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) yStar := by
  have hcont := continuousOn_reducedSecondCoord' d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ b₁ hb₁
  have hex : ∃ y₁ ∈ Set.Icc a₁ b₁, reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y₁ = 0 := by
    rcases mul_nonpos_iff.mp hsign with ⟨ha_nn, hb_np⟩ | ⟨ha_np, hb_nn⟩
    · exact intermediate_value_Icc' hab₁.le hcont ⟨hb_np, ha_nn⟩
    · exact intermediate_value_Icc hab₁.le hcont ⟨ha_np, hb_nn⟩
  obtain ⟨y₁, hy₁_mem, hr_zero⟩ := hex
  let yStar : Fin 2 → ℝ := fun i ↦ if i = 0 then y₁ else asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁
  have hy0 : yStar 0 ∈ Set.Icc a₁ b₁ := hy₁_mem
  have hy1 : yStar 1 ∈ Set.Icc a₂ b₂ :=
    ⟨hlow.trans (lower_le_asymmFirstElimY2' hd₁ hd₂ hh₁ hγ hβ.le hτ ha₁ hb₁ hy₁_mem),
     (asymmFirstElimY2_le_upper' hd₁ hd₂ hh₁ hγ hβ.le hτ ha₁ hb₁ hy₁_mem).trans hhigh⟩
  have hy_ico : ∀ i, yStar i ∈ Set.Ico 0 1 := fun i ↦ by
    fin_cases i <;> dsimp
    · exact ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
    · exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
  have hss : asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar = 0 := by
    ext i; fin_cases i
    · change asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar 0 = 0
      rw [asymmTwoPopField_zero_eq_zero_iff d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar hτ.ne' hd₂.ne'
        (by linarith [hy0.2])]
      rfl
    · exact hr_zero
  set M := asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar
  have hm00_hi : M 0 0 ≤ τ * d₁ * (1 - a₁) - τ * (d₁ * a₁ + d₂ * a₂) +
      β * h₁ * (2 * b₁ - 3 * a₁ ^ 2) - γ := by
    simpa [M, asymmTwoPopJacobian_apply] using
      diag_entry_upper_bound γ hd₁ hd₂ (mul_nonneg hβ.le hh₁) hτ ha₁ hy0.1 hy0.2 hy1.1
  have hm00_lo : τ * d₁ * (1 - b₁) - τ * (d₁ * b₁ + d₂ * b₂) +
      β * h₁ * (2 * a₁ - 3 * b₁ ^ 2) - γ ≤ M 0 0 := by
    simpa [M, asymmTwoPopJacobian_apply] using
      diag_entry_lower_bound γ hd₁ hd₂ (mul_nonneg hβ.le hh₁) hτ ha₁ hy0.1 hy0.2 hy1.2
  have hm11_hi : M 1 1 ≤ τ * d₄ * (1 - a₂) - τ * (d₃ * a₁ + d₄ * a₂) +
      β * h₂ * (2 * b₂ - 3 * a₂ ^ 2) - γ := by
    rw [add_comm (d₃ * a₁)]
    simpa [M, asymmTwoPopJacobian_apply, add_comm (d₃ * yStar 0)] using
      diag_entry_upper_bound γ hd₄ hd₃ (mul_nonneg hβ.le hh₂) hτ ha₂ hy1.1 hy1.2 hy0.1
  have hm11_lo : τ * d₄ * (1 - b₂) - τ * (d₃ * b₁ + d₄ * b₂) +
      β * h₂ * (2 * a₂ - 3 * b₂ ^ 2) - γ ≤ M 1 1 := by
    rw [add_comm (d₃ * b₁)]
    simpa [M, asymmTwoPopJacobian_apply, add_comm (d₃ * yStar 0)] using
      diag_entry_lower_bound γ hd₄ hd₃ (mul_nonneg hβ.le hh₂) hτ ha₂ hy1.1 hy1.2 hy0.2
  have hm01_nn : 0 ≤ M 0 1 := by
    have : 0 ≤ 1 - yStar 0 := by linarith [hy0.2]
    simp only [M, asymmTwoPopJacobian_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    positivity
  have hm10_nn : 0 ≤ M 1 0 := by
    have : 0 ≤ 1 - yStar 1 := by linarith [hy1.2]
    simp only [M, asymmTwoPopJacobian_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    positivity
  have hdet_neg : M.det < 0 := by
    rw [Matrix.det_fin_two]
    have hdiag_neg : M 0 0 * M 1 1 < 0 := by
      rcases hopp with ⟨h00, h11⟩ | ⟨h00, h11⟩
      · exact mul_neg_of_neg_of_pos (lt_of_le_of_lt hm00_hi h00) (lt_of_lt_of_le h11 hm11_lo)
      · exact mul_neg_of_pos_of_neg (lt_of_lt_of_le h00 hm00_lo) (lt_of_le_of_lt hm11_hi h11)
    nlinarith [mul_nonneg hm01_nn hm10_nn]
  have hfc := (contDiff_asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ 1).contDiffAt (x := yStar)
  have hf' := hasFDerivAt_asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar
  exact ⟨yStar, hy_ico, hy0, hss, hdet_neg,
    planar_not_isLyapunovStable_of_trace_pos_or_det_neg hss hfc hf' (Or.inr hdet_neg),
    planar_not_isLocallyAsymptoticallyStable_of_trace_pos_or_det_neg hss hfc hf'
      (Or.inr hdet_neg)⟩

private lemma exists_source_in_Ico_of_box
    (d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ b₁ a₂ b₂ : ℝ)
    (hd₁ : 0 < d₁ := by norm_num) (hd₂ : 0 < d₂ := by norm_num)
    (hd₃ : 0 < d₃ := by norm_num) (hd₄ : 0 < d₄ := by norm_num)
    (hh₁ : 0 ≤ h₁ := by norm_num) (hh₂ : 0 ≤ h₂ := by norm_num)
    (hγ : 0 < γ := by norm_num) (hβ : 0 < β := by norm_num) (hτ : 0 < τ := by norm_num)
    (ha₁ : 0 < a₁ := by norm_num) (hab₁ : a₁ < b₁ := by norm_num) (hb₁ : b₁ < 1 := by norm_num)
    (ha₂ : 0 < a₂ := by norm_num) (hb₂ : b₂ < 1 := by norm_num)
    (hlow : a₂ ≤ asymmFirstElimY2Lower d₁ d₂ h₁ γ β τ a₁ b₁ := by
      norm_num [asymmFirstElimY2Lower_apply])
    (hhigh : asymmFirstElimY2Upper d₁ d₂ h₁ γ β τ a₁ b₁ ≤ b₂ := by
      norm_num [asymmFirstElimY2Upper_apply])
    (hsign : reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ *
      reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ b₁ ≤ 0 := by
      norm_num [reducedSecondCoord_apply, asymmFirstElimY2_apply])
    (hj11 : 0 < τ * d₁ * (1 - b₁) - τ * (d₁ * b₁ + d₂ * b₂) +
      β * h₁ * (2 * a₁ - 3 * b₁ ^ 2) - γ := by norm_num)
    (hj22 : 0 < τ * d₄ * (1 - b₂) - τ * (d₃ * b₁ + d₄ * b₂) +
      β * h₂ * (2 * a₂ - 3 * b₂ ^ 2) - γ := by norm_num)
    (hdet : τ * d₂ * (1 - a₁) * (τ * d₃ * (1 - a₂)) <
      (τ * d₁ * (1 - b₁) - τ * (d₁ * b₁ + d₂ * b₂) +
        β * h₁ * (2 * a₁ - 3 * b₁ ^ 2) - γ) *
      (τ * d₄ * (1 - b₂) - τ * (d₃ * b₁ + d₄ * b₂) +
        β * h₂ * (2 * a₂ - 3 * b₂ ^ 2) - γ) := by norm_num) :
    ∃ yStar : Fin 2 → ℝ,
      (∀ i, yStar i ∈ Set.Ico 0 1) ∧
      yStar 0 ∈ Set.Icc a₁ b₁ ∧
      asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar = 0 ∧
      0 < (asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar).trace ∧
      0 < (asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar).det ∧
      ¬ ODE.IsLyapunovStable (asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) yStar ∧
      ¬ ODE.IsLocallyAsymptoticallyStable (asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ) yStar := by
  have hcont := continuousOn_reducedSecondCoord' d₁ d₂ d₃ d₄ h₁ h₂ γ β τ a₁ b₁ hb₁
  have hex : ∃ y₁ ∈ Set.Icc a₁ b₁, reducedSecondCoord d₁ d₂ d₃ d₄ h₁ h₂ γ β τ y₁ = 0 := by
    rcases mul_nonpos_iff.mp hsign with ⟨ha_nn, hb_np⟩ | ⟨ha_np, hb_nn⟩
    · exact intermediate_value_Icc' hab₁.le hcont ⟨hb_np, ha_nn⟩
    · exact intermediate_value_Icc hab₁.le hcont ⟨ha_np, hb_nn⟩
  obtain ⟨y₁, hy₁_mem, hr_zero⟩ := hex
  let yStar : Fin 2 → ℝ := fun i ↦ if i = 0 then y₁ else asymmFirstElimY2 d₁ d₂ h₁ γ β τ y₁
  have hy0 : yStar 0 ∈ Set.Icc a₁ b₁ := hy₁_mem
  have hy1 : yStar 1 ∈ Set.Icc a₂ b₂ :=
    ⟨hlow.trans (lower_le_asymmFirstElimY2' hd₁ hd₂ hh₁ hγ hβ.le hτ ha₁ hb₁ hy₁_mem),
     (asymmFirstElimY2_le_upper' hd₁ hd₂ hh₁ hγ hβ.le hτ ha₁ hb₁ hy₁_mem).trans hhigh⟩
  have hy_ico : ∀ i, yStar i ∈ Set.Ico 0 1 := fun i ↦ by
    fin_cases i <;> dsimp
    · exact ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
    · exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
  have hss : asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar = 0 := by
    ext i; fin_cases i
    · change asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar 0 = 0
      rw [asymmTwoPopField_zero_eq_zero_iff d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar hτ.ne' hd₂.ne'
        (by linarith [hy0.2])]
      rfl
    · exact hr_zero
  set M := asymmTwoPopJacobian d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar
  have hm00_lo : τ * d₁ * (1 - b₁) - τ * (d₁ * b₁ + d₂ * b₂) +
      β * h₁ * (2 * a₁ - 3 * b₁ ^ 2) - γ ≤ M 0 0 := by
    simpa [M, asymmTwoPopJacobian_apply] using
      diag_entry_lower_bound γ hd₁ hd₂ (mul_nonneg hβ.le hh₁) hτ ha₁ hy0.1 hy0.2 hy1.2
  have hm11_lo : τ * d₄ * (1 - b₂) - τ * (d₃ * b₁ + d₄ * b₂) +
      β * h₂ * (2 * a₂ - 3 * b₂ ^ 2) - γ ≤ M 1 1 := by
    rw [add_comm (d₃ * b₁)]
    simpa [M, asymmTwoPopJacobian_apply, add_comm (d₃ * yStar 0)] using
      diag_entry_lower_bound γ hd₄ hd₃ (mul_nonneg hβ.le hh₂) hτ ha₂ hy1.1 hy1.2 hy0.2
  have hm00_pos : 0 < M 0 0 := lt_of_lt_of_le hj11 hm00_lo
  have hm11_pos : 0 < M 1 1 := lt_of_lt_of_le hj22 hm11_lo
  have htr_pos : 0 < M.trace := by rw [Matrix.trace_fin_two]; linarith
  have hm01_hi : M 0 1 ≤ τ * d₂ * (1 - a₁) := by
    simp only [M, asymmTwoPopJacobian_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [hy0.1]) (mul_pos hτ hd₂).le
  have hm10_hi : M 1 0 ≤ τ * d₃ * (1 - a₂) := by
    simp only [M, asymmTwoPopJacobian_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [hy1.1]) (mul_pos hτ hd₃).le
  have hm01_nn : 0 ≤ M 0 1 := by
    have : 0 ≤ 1 - yStar 0 := by linarith [hy0.2]
    simp only [M, asymmTwoPopJacobian_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    positivity
  have hm10_nn : 0 ≤ M 1 0 := by
    have : 0 ≤ 1 - yStar 1 := by linarith [hy1.2]
    simp only [M, asymmTwoPopJacobian_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    positivity
  have h1a1 : 0 ≤ 1 - a₁ := by linarith
  have hoff_le : M 0 1 * M 1 0 ≤ τ * d₂ * (1 - a₁) * (τ * d₃ * (1 - a₂)) :=
    mul_le_mul hm01_hi hm10_hi hm10_nn (by positivity)
  have hdiag_le :
      (τ * d₁ * (1 - b₁) - τ * (d₁ * b₁ + d₂ * b₂) + β * h₁ * (2 * a₁ - 3 * b₁ ^ 2) - γ) *
      (τ * d₄ * (1 - b₂) - τ * (d₃ * b₁ + d₄ * b₂) + β * h₂ * (2 * a₂ - 3 * b₂ ^ 2) - γ) ≤
      M 0 0 * M 1 1 := by nlinarith
  have hdet_pos : 0 < M.det := by rw [Matrix.det_fin_two]; linarith
  have hfc := (contDiff_asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ 1).contDiffAt (x := yStar)
  have hf' := hasFDerivAt_asymmTwoPopField d₁ d₂ d₃ d₄ h₁ h₂ γ β τ yStar
  exact ⟨yStar, hy_ico, hy0, hss, htr_pos, hdet_pos,
    planar_not_isLyapunovStable_of_trace_pos_or_det_neg hss hfc hf' (Or.inl htr_pos),
    planar_not_isLocallyAsymptoticallyStable_of_trace_pos_or_det_neg hss hfc hf'
      (Or.inl htr_pos)⟩

private lemma ne_of_first_coord_Icc' {y z : Fin 2 → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hy : y 0 ∈ Set.Icc a₁ b₁) (hz : z 0 ∈ Set.Icc a₂ b₂) (hlt : b₁ < a₂) : y ≠ z := fun h ↦ by
  have h0 : y 0 = z 0 := congrFun h 0
  linarith [hy.2, hz.1]

end BoxUnstableHelpers

/-! ### 2. Full Nine-Equilibrium Regimes (Figure 8 at `τ = 3/100` and Figure 9 at `τ = 7/250`) -/

section NineEquilibriumRegimes

/-- Full nine-equilibrium classification for the symmetric coupled two-population higher-order SIS
system at `(d₁, d₂, d₃, d₄, h₁, h₂, γ, β, τ) = (4, 3, 3, 4, 1, 1, 1, 77 / 20, 3 / 100)`: `[0, 1)²`
contains four locally asymptotically stable equilibria (`yA = 0, yB, yD, yC`), four saddles
(`s₁, s₂, s₃, s₄` with `det < 0`), and one source (`src` with `trace > 0` and `det > 0`), all nine
pairwise distinct. -/
theorem symm_figure7_nine_equilibria :
    let f := asymmTwoPopField 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
    let J := asymmTwoPopJacobian 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
    ∃ yA s₁ yB s₂ src s₃ yD s₄ yC : Fin 2 → ℝ,
      yA = 0 ∧
      ({yA, s₁, yB, s₂, src, s₃, yD, s₄, yC} : Finset (Fin 2 → ℝ)).card = 9 ∧
      (∀ y ∈ ({yA, s₁, yB, s₂, src, s₃, yD, s₄, yC} : Finset (Fin 2 → ℝ)),
        (∀ i, y i ∈ Set.Ico 0 1) ∧ f y = 0) ∧
      (∀ y ∈ ({yA, yB, yD, yC} : Finset (Fin 2 → ℝ)), ODE.IsLocallyAsymptoticallyStable f y) ∧
      (∀ y ∈ ({s₁, s₂, s₃, s₄} : Finset (Fin 2 → ℝ)),
        (J y).det < 0 ∧ ¬ ODE.IsLyapunovStable f y ∧ ¬ ODE.IsLocallyAsymptoticallyStable f y) ∧
      (0 < (J src).trace ∧ 0 < (J src).det ∧
        ¬ ODE.IsLyapunovStable f src ∧ ¬ ODE.IsLocallyAsymptoticallyStable f src) := by
  intro f J
  obtain ⟨yA, yB, yC, yD, hyA0, hyA_ico, hyB_ico, hyC_ico, hyD_ico,
    hyB_box, hyD_box, hyC_box, -, -, -, -, -, -, hyA_ss, hyB_ss, hyC_ss, hyD_ss,
    hyA_stab, hyB_stab, hyC_stab, hyD_stab⟩ := symm_figure7_four_stable_equilibria
  obtain ⟨s₁, hs₁_ico, hs₁_box, hs₁_ss, hs₁_det, hs₁_nl, hs₁_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
      (47 / 1000) (48 / 1000) (385 / 1000) (404 / 1000)
  obtain ⟨s₂, hs₂_ico, hs₂_box, hs₂_ss, hs₂_det, hs₂_nl, hs₂_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
      (281 / 1000) (282 / 1000) (564 / 1000) (612 / 1000)
  obtain ⟨src, hsrc_ico, hsrc_box, hsrc_ss, hsrc_tr, hsrc_det, hsrc_nl, hsrc_na⟩ :=
    exists_source_in_Ico_of_box 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
      (3375 / 10000) (3376 / 10000) (334 / 1000) (341 / 1000)
  obtain ⟨s₃, hs₃_ico, hs₃_box, hs₃_ss, hs₃_det, hs₃_nl, hs₃_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
      (396 / 1000) (397 / 1000) (13 / 1000) (80 / 1000)
  obtain ⟨s₄, hs₄_ico, hs₄_box, hs₄_ss, hs₄_det, hs₄_nl, hs₄_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 3 4 1 1 1 (77 / 20) (3 / 100)
      (5878 / 10000) (5880 / 10000) (270 / 1000) (294 / 1000)
  have hyA_box : yA 0 ∈ Set.Icc (0 : ℝ) 0 := by rw [hyA0]; exact ⟨le_rfl, le_rfl⟩
  have hcard : ({yA, s₁, yB, s₂, src, s₃, yD, s₄, yC} : Finset (Fin 2 → ℝ)).card = 9 := by
    have hp : (∀ p ∈ [yA, s₁, yB, s₂, src, s₃, yD, s₄, yC],
        p ∈ ({yA, s₁, yB, s₂, src, s₃, yD, s₄, yC} : Finset (Fin 2 → ℝ))) := by simp
    clear hp
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hyA_box hs₁_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hyB_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hs₂_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hsrc_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hs₃_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hs₁_box hyB_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hs₂_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hsrc_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hs₃_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hyB_box hs₂_box (by norm_num),
          ne_of_first_coord_Icc' hyB_box hsrc_box (by norm_num),
          ne_of_first_coord_Icc' hyB_box hs₃_box (by norm_num),
          ne_of_first_coord_Icc' hyB_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hyB_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hyB_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hs₂_box hsrc_box (by norm_num),
          ne_of_first_coord_Icc' hs₂_box hs₃_box (by norm_num),
          ne_of_first_coord_Icc' hs₂_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hs₂_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hs₂_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hsrc_box hs₃_box (by norm_num),
          ne_of_first_coord_Icc' hsrc_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hsrc_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hsrc_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hs₃_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hs₃_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hs₃_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_first_coord_Icc' hyD_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hyD_box hyC_box (by norm_num)⟩),
      Finset.card_pair (ne_of_first_coord_Icc' hs₄_box hyC_box (by norm_num))]
  refine ⟨yA, s₁, yB, s₂, src, s₃, yD, s₄, yC, hyA0, hcard, ?_, ?_, ?_,
    ⟨hsrc_tr, hsrc_det, hsrc_nl, hsrc_na⟩⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨hyA_ico, hyA_ss⟩ | exact ⟨hs₁_ico, hs₁_ss⟩ | exact ⟨hyB_ico, hyB_ss⟩ |
        exact ⟨hs₂_ico, hs₂_ss⟩ | exact ⟨hsrc_ico, hsrc_ss⟩ | exact ⟨hs₃_ico, hs₃_ss⟩ |
        exact ⟨hyD_ico, hyD_ss⟩ | exact ⟨hs₄_ico, hs₄_ss⟩ | exact ⟨hyC_ico, hyC_ss⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hs₁_det, hs₁_nl, hs₁_na⟩
    · exact ⟨hs₂_det, hs₂_nl, hs₂_na⟩
    · exact ⟨hs₃_det, hs₃_nl, hs₃_na⟩
    · exact ⟨hs₄_det, hs₄_nl, hs₄_na⟩

/-- Full nine-equilibrium classification for the nonsymmetric coupled two-population higher-order
SIS system at `(d₁, d₂, d₃, d₄, h₁, h₂, γ, β, τ) = (4, 3, 4, 5, 1, 101 / 100, 1, 77 / 20,
7 / 250)`: `[0, 1)²` contains four locally asymptotically stable equilibria (`yA = 0, yB, yD, yC`),
four saddles (`s₁, s₂, s₃, s₄` with `det < 0`), and one source (`src` with `trace > 0` and
`det > 0`), all nine pairwise distinct. -/
theorem nonsymm_figure8_nine_equilibria :
    let f := asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
    let J := asymmTwoPopJacobian 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
    ∃ yA s₁ yB s₂ src s₃ yD s₄ yC : Fin 2 → ℝ,
      yA = 0 ∧
      ({yA, s₁, yB, s₂, src, s₃, yD, s₄, yC} : Finset (Fin 2 → ℝ)).card = 9 ∧
      (∀ y ∈ ({yA, s₁, yB, s₂, src, s₃, yD, s₄, yC} : Finset (Fin 2 → ℝ)),
        (∀ i, y i ∈ Set.Ico 0 1) ∧ f y = 0) ∧
      (∀ y ∈ ({yA, yB, yD, yC} : Finset (Fin 2 → ℝ)), ODE.IsLocallyAsymptoticallyStable f y) ∧
      (∀ y ∈ ({s₁, s₂, s₃, s₄} : Finset (Fin 2 → ℝ)),
        (J y).det < 0 ∧ ¬ ODE.IsLyapunovStable f y ∧ ¬ ODE.IsLocallyAsymptoticallyStable f y) ∧
      (0 < (J src).trace ∧ 0 < (J src).det ∧
        ¬ ODE.IsLyapunovStable f src ∧ ¬ ODE.IsLocallyAsymptoticallyStable f src) := by
  intro f J
  obtain ⟨yA, yB, yC, yD, hyA0, hyA_ico, hyB_ico, hyC_ico, hyD_ico,
    hyB_box, hyD_box, hyC_box, -, -, -, -, -, -, hyA_ss, hyB_ss, hyC_ss, hyD_ss,
    hyA_stab, hyB_stab, hyC_stab, hyD_stab⟩ := nonsymm_figure8_four_stable_equilibria
  obtain ⟨s₁, hs₁_ico, hs₁_box, hs₁_ss, hs₁_det, hs₁_nl, hs₁_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
      (39 / 1000) (40 / 1000) (356 / 1000) (375 / 1000)
  obtain ⟨s₂, hs₂_ico, hs₂_box, hs₂_ss, hs₂_det, hs₂_nl, hs₂_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
      (292 / 1000) (293 / 1000) (584 / 1000) (637 / 1000)
  obtain ⟨src, hsrc_ico, hsrc_box, hsrc_ss, hsrc_tr, hsrc_det, hsrc_nl, hsrc_na⟩ :=
    exists_source_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
      (3570 / 10000) (3571 / 10000) (288 / 1000) (296 / 1000)
  obtain ⟨s₃, hs₃_ico, hs₃_box, hs₃_ss, hs₃_det, hs₃_nl, hs₃_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
      (400 / 1000) (401 / 1000) (31 / 1000) (103 / 1000)
  obtain ⟨s₄, hs₄_ico, hs₄_box, hs₄_ss, hs₄_det, hs₄_nl, hs₄_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (7 / 250)
      (5771 / 10000) (5772 / 10000) (206 / 1000) (219 / 1000)
  have hyA_box : yA 0 ∈ Set.Icc (0 : ℝ) 0 := by rw [hyA0]; exact ⟨le_rfl, le_rfl⟩
  have hcard : ({yA, s₁, yB, s₂, src, s₃, yD, s₄, yC} : Finset (Fin 2 → ℝ)).card = 9 := by
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hyA_box hs₁_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hyB_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hs₂_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hsrc_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hs₃_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hyA_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hs₁_box hyB_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hs₂_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hsrc_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hs₃_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hs₁_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hyB_box hs₂_box (by norm_num),
          ne_of_first_coord_Icc' hyB_box hsrc_box (by norm_num),
          ne_of_first_coord_Icc' hyB_box hs₃_box (by norm_num),
          ne_of_first_coord_Icc' hyB_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hyB_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hyB_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hs₂_box hsrc_box (by norm_num),
          ne_of_first_coord_Icc' hs₂_box hs₃_box (by norm_num),
          ne_of_first_coord_Icc' hs₂_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hs₂_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hs₂_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hsrc_box hs₃_box (by norm_num),
          ne_of_first_coord_Icc' hsrc_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hsrc_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hsrc_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hs₃_box hyD_box (by norm_num),
          ne_of_first_coord_Icc' hs₃_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hs₃_box hyC_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_first_coord_Icc' hyD_box hs₄_box (by norm_num),
          ne_of_first_coord_Icc' hyD_box hyC_box (by norm_num)⟩),
      Finset.card_pair (ne_of_first_coord_Icc' hs₄_box hyC_box (by norm_num))]
  refine ⟨yA, s₁, yB, s₂, src, s₃, yD, s₄, yC, hyA0, hcard, ?_, ?_, ?_,
    ⟨hsrc_tr, hsrc_det, hsrc_nl, hsrc_na⟩⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨hyA_ico, hyA_ss⟩ | exact ⟨hs₁_ico, hs₁_ss⟩ | exact ⟨hyB_ico, hyB_ss⟩ |
        exact ⟨hs₂_ico, hs₂_ss⟩ | exact ⟨hsrc_ico, hsrc_ss⟩ | exact ⟨hs₃_ico, hs₃_ss⟩ |
        exact ⟨hyD_ico, hyD_ss⟩ | exact ⟨hs₄_ico, hs₄_ss⟩ | exact ⟨hyC_ico, hyC_ss⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hs₁_det, hs₁_nl, hs₁_na⟩
    · exact ⟨hs₂_det, hs₂_nl, hs₂_na⟩
    · exact ⟨hs₃_det, hs₃_nl, hs₃_na⟩
    · exact ⟨hs₄_det, hs₄_nl, hs₄_na⟩

end NineEquilibriumRegimes

/-! ### 3. Pure-Integer Bernstein Certificate for Figure 9 at `τ = 3 / 100` -/

section IntegerBernstein

private def bernCoeffInt (d : ℕ) (c : Fin (d + 1) → ℤ) (p r m : ℤ) (k : Fin (d + 1)) : ℤ :=
  ∑ i : Fin (d + 1), c i * m ^ (d - i.1) *
    ∑ j ∈ Finset.range (i.1 + 1),
      if j ≤ k.1 ∧ k.1 - j ≤ d - i.1 then
        ((i.1.choose j : ℕ) : ℤ) * r ^ j * p ^ (i.1 - j) *
          (((d - i.1).choose (k.1 - j) : ℕ) : ℤ)
      else 0

private lemma intPoly_bernstein_eq (d : ℕ) (c : Fin (d + 1) → ℤ) (p r : ℤ) (m : ℕ) (hm : 0 < m)
    (t : ℝ) :
    ((m : ℝ) ^ d) *
        ∑ i : Fin (d + 1), (c i : ℝ) * (((p : ℝ) * (1 - t) + (r : ℝ) * t) / m) ^ i.1 =
      ∑ k : Fin (d + 1), (bernCoeffInt d c p r m k : ℝ) * (1 - t) ^ (d - k.1) * t ^ k.1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Finset.mul_sum]
  have hterm : ∀ i : Fin (d + 1),
      (m : ℝ) ^ d * ((c i : ℝ) * (((p : ℝ) * (1 - t) + (r : ℝ) * t) / m) ^ i.1) =
      ∑ k : Fin (d + 1), (c i : ℝ) * (m : ℝ) ^ (d - i.1) *
        (∑ j ∈ Finset.range (i.1 + 1),
          if j ≤ k.1 ∧ k.1 - j ≤ d - i.1 then
            (((i.1.choose j : ℕ) : ℝ) * (r : ℝ) ^ j * (p : ℝ) ^ (i.1 - j) *
              (((d - i.1).choose (k.1 - j) : ℕ) : ℝ))
          else 0) * (1 - t) ^ (d - k.1) * t ^ k.1 := by
    intro i
    have hid : i.1 ≤ d := Nat.le_of_lt_succ i.isLt
    have hpowm : (m : ℝ) ^ d * (((p : ℝ) * (1 - t) + (r : ℝ) * t) / m) ^ i.1 =
        (m : ℝ) ^ (d - i.1) * ((p : ℝ) * (1 - t) + (r : ℝ) * t) ^ i.1 := by
      rw [div_pow]
      nth_rw 1 [← Nat.sub_add_cancel hid]
      rw [pow_add]
      field_simp [pow_ne_zero i.1 hm_ne]
    have hexp1 : ((p : ℝ) * (1 - t) + (r : ℝ) * t) ^ i.1 =
        ∑ j ∈ Finset.range (i.1 + 1),
          ((i.1.choose j : ℕ) : ℝ) * (r : ℝ) ^ j * (p : ℝ) ^ (i.1 - j) *
            (1 - t) ^ (i.1 - j) * t ^ j := by
      rw [add_comm ((p : ℝ) * (1 - t)) ((r : ℝ) * t), add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, mul_pow]
      ring
    have hexp2 : (1 : ℝ) = ∑ l ∈ Finset.range (d - i.1 + 1),
        (((d - i.1).choose l : ℕ) : ℝ) * (1 - t) ^ (d - i.1 - l) * t ^ l := by
      calc
        (1 : ℝ) = (t + (1 - t)) ^ (d - i.1) := by rw [add_sub_cancel, one_pow]
        _ = ∑ l ∈ Finset.range (d - i.1 + 1),
            (((d - i.1).choose l : ℕ) : ℝ) * (1 - t) ^ (d - i.1 - l) * t ^ l := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hmul : ((m : ℝ) ^ d) * ((c i : ℝ) * (((p : ℝ) * (1 - t) + (r : ℝ) * t) / m) ^ i.1) =
        (c i : ℝ) * (m : ℝ) ^ (d - i.1) *
          ((∑ j ∈ Finset.range (i.1 + 1),
              ((i.1.choose j : ℕ) : ℝ) * (r : ℝ) ^ j * (p : ℝ) ^ (i.1 - j) *
                (1 - t) ^ (i.1 - j) * t ^ j) *
           (∑ l ∈ Finset.range (d - i.1 + 1),
              (((d - i.1).choose l : ℕ) : ℝ) * (1 - t) ^ (d - i.1 - l) * t ^ l)) := by
      rw [← hexp1, ← hexp2, mul_one]
      calc
        ((m : ℝ) ^ d) * ((c i : ℝ) * (((p : ℝ) * (1 - t) + (r : ℝ) * t) / m) ^ i.1)
            = (c i : ℝ) * ((m : ℝ) ^ d * (((p : ℝ) * (1 - t) + (r : ℝ) * t) / m) ^ i.1) := by
          ring
        _ = (c i : ℝ) * ((m : ℝ) ^ (d - i.1) * ((p : ℝ) * (1 - t) + (r : ℝ) * t) ^ i.1) := by
          rw [hpowm]
        _ = (c i : ℝ) * (m : ℝ) ^ (d - i.1) * ((p : ℝ) * (1 - t) + (r : ℝ) * t) ^ i.1 := by ring
    rw [hmul, Finset.sum_mul_sum, Finset.mul_sum]
    have hk_eq : ∀ j ∈ Finset.range (i.1 + 1), ∀ l ∈ Finset.range (d - i.1 + 1),
        (c i : ℝ) * (m : ℝ) ^ (d - i.1) *
          ((((i.1.choose j : ℕ) : ℝ) * (r : ℝ) ^ j * (p : ℝ) ^ (i.1 - j) *
            (1 - t) ^ (i.1 - j) * t ^ j) *
           ((((d - i.1).choose l : ℕ) : ℝ) * (1 - t) ^ (d - i.1 - l) * t ^ l)) =
        ∑ k : Fin (d + 1),
          if k.1 = j + l then
            (c i : ℝ) * (m : ℝ) ^ (d - i.1) *
              (((i.1.choose j : ℕ) : ℝ) * (r : ℝ) ^ j * (p : ℝ) ^ (i.1 - j) *
                (((d - i.1).choose (k.1 - j) : ℕ) : ℝ)) *
              (1 - t) ^ (d - k.1) * t ^ k.1
          else 0 := by
      intro j hj l hl
      rw [Finset.mem_range] at hj hl
      have hjl : j + l < d + 1 := by omega
      have hpowu : (1 - t) ^ (i.1 - j) * (1 - t) ^ (d - i.1 - l) = (1 - t) ^ (d - (j + l)) := by
        rw [← pow_add, show i.1 - j + (d - i.1 - l) = d - (j + l) from by omega]
      have hpowv : t ^ j * t ^ l = t ^ (j + l) := by rw [← pow_add]
      have hsub : j + l - j = l := by omega
      symm
      rw [Finset.sum_eq_single ⟨j + l, hjl⟩
        (fun k _ hk ↦ by
          simp only [show k.1 ≠ j + l from fun heq ↦ hk (Fin.ext heq), ↓reduceIte])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp only [↓reduceIte]
      rw [hsub, ← hpowu, ← hpowv]
      ring
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l hl ↦ hk_eq j hj l hl]
    simp_rw [Finset.sum_comm (s := Finset.range (d - i.1 + 1))
      (t := (Finset.univ : Finset (Fin (d + 1))))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hcond : j ≤ k.1 ∧ k.1 - j ≤ d - i.1
    · rw [Finset.sum_eq_single (k.1 - j)
        (fun l _ hl ↦ by
          simp only [show k.1 ≠ j + l from fun heq ↦ hl (by omega), ↓reduceIte])
        (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]
      simp only [eq_true hcond, eq_true (by omega : k.1 = j + (k.1 - j)), ↓reduceIte]
    · simp only [hcond, ↓reduceIte, mul_zero, zero_mul]
      exact Finset.sum_eq_zero fun l hl ↦ by
        have hne : k.1 ≠ j + l := fun heq ↦ hcond (by
          rw [Finset.mem_range] at hl; exact ⟨by omega, by omega⟩)
        simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [bernCoeffInt, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    apply_ite Int.cast, Int.cast_zero, ← Finset.sum_mul]

private lemma intPoly_pos_of_bernstein (d : ℕ) (c : Fin (d + 1) → ℤ) (p r : ℤ) (m : ℕ)
    (hm : 0 < m) (hpr : p < r) (hb : ∀ k : Fin (d + 1), 0 < bernCoeffInt d c p r m k)
    {y : ℝ} (hy : y ∈ Set.Icc ((p : ℝ) / m) ((r : ℝ) / m)) :
    0 < ∑ i : Fin (d + 1), (c i : ℝ) * y ^ i.1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrp_pos : (0 : ℝ) < (r : ℝ) - p := sub_pos.mpr (Int.cast_lt.mpr hpr)
  let t : ℝ := ((m : ℝ) * y - p) / ((r : ℝ) - p)
  have ht_ge : 0 ≤ t := div_nonneg (by nlinarith [hy.1, hm_pos, div_mul_cancel₀ (p : ℝ) hm_pos.ne'])
    hrp_pos.le
  have ht_le : t ≤ 1 := (div_le_one hrp_pos).mpr
    (by nlinarith [hy.2, hm_pos, div_mul_cancel₀ (r : ℝ) hm_pos.ne'])
  have h1t_ge : 0 ≤ 1 - t := sub_nonneg.mpr ht_le
  have hy_eq : ((p : ℝ) * (1 - t) + (r : ℝ) * t) / m = y := by
    simp only [t]; field_simp [hm_pos.ne', hrp_pos.ne']; ring
  have hbern := intPoly_bernstein_eq d c p r m hm t
  rw [hy_eq] at hbern
  have hsum_pos : 0 < ∑ k : Fin (d + 1),
      (bernCoeffInt d c p r m k : ℝ) * (1 - t) ^ (d - k.1) * t ^ k.1 := by
    refine Finset.sum_pos' (fun k _ ↦ ?_) ?_
    · have hk_pos : (0 : ℝ) < bernCoeffInt d c p r m k := Int.cast_pos.mpr (hb k)
      positivity
    · rcases lt_or_eq_of_le ht_le with ht_lt | ht1
      · refine ⟨⟨0, Nat.succ_pos d⟩, Finset.mem_univ _, ?_⟩
        have hk_pos : (0 : ℝ) < bernCoeffInt d c p r m ⟨0, Nat.succ_pos d⟩ :=
          Int.cast_pos.mpr (hb _)
        have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
        simp only [pow_zero, mul_one, Nat.sub_zero]
        positivity
      · refine ⟨⟨d, Nat.lt_succ_self d⟩, Finset.mem_univ _, ?_⟩
        have hk_pos : (0 : ℝ) < bernCoeffInt d c p r m ⟨d, Nat.lt_succ_self d⟩ :=
          Int.cast_pos.mpr (hb _)
        rw [ht1]
        simp only [Nat.sub_self, pow_zero, mul_one, one_pow, sub_self]
        positivity
  rw [← hbern] at hsum_pos
  exact pos_of_mul_pos_right hsum_pos (pow_nonneg hm_pos.le d)

private lemma intPoly_neg_of_bernstein (d : ℕ) (c : Fin (d + 1) → ℤ) (p r : ℤ) (m : ℕ)
    (hm : 0 < m) (hpr : p < r) (hb : ∀ k : Fin (d + 1), bernCoeffInt d c p r m k < 0)
    {y : ℝ} (hy : y ∈ Set.Icc ((p : ℝ) / m) ((r : ℝ) / m)) :
    ∑ i : Fin (d + 1), (c i : ℝ) * y ^ i.1 < 0 := by
  have hb' : ∀ k : Fin (d + 1), 0 < bernCoeffInt d (fun i ↦ -c i) p r m k := fun k ↦ by
    have heq : bernCoeffInt d (fun i ↦ -c i) p r m k = -bernCoeffInt d c p r m k := by
      simp only [bernCoeffInt, neg_mul, Finset.sum_neg_distrib]
    rw [heq]; exact neg_pos.mpr (hb k)
  have hpos := intPoly_pos_of_bernstein d (fun i ↦ -c i) p r m hm hpr hb' hy
  have hneg : (∑ i : Fin (d + 1), ((-c i : ℤ) : ℝ) * y ^ i.1) =
      -(∑ i : Fin (d + 1), (c i : ℝ) * y ^ i.1) := by
    simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  linarith

end IntegerBernstein

/-! ### 4. Complete Classification and Counterexample at `τ = 3 / 100` -/

section Figure8Tau003Classification

private def qZ : Fin 9 → ℤ :=
  ![-11942640, 594478692, -10395234460, 85865224593, -388489820739,
    1022561460844, -1564016601840, 1289922578175, -443807142625]

private def qpZ : Fin 8 → ℤ :=
  ![594478692, -20790468920, 257595673779, -1553959282956,
    5112807304220, -9384099611040, 9029458047225, -3550457141000]

private def qPoly (y : ℝ) : ℝ := ∑ i : Fin 9, (qZ i : ℝ) * y ^ i.1

private def qpPoly (y : ℝ) : ℝ := ∑ i : Fin 8, (qpZ i : ℝ) * y ^ i.1

private lemma hasDerivAt_qPoly (y : ℝ) : HasDerivAt qPoly (qpPoly y) y := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 9)),
      HasDerivAt (fun z : ℝ ↦ (qZ i : ℝ) * z ^ i.1)
        ((i.1 : ℝ) * (qZ i : ℝ) * y ^ (i.1 - 1)) y := fun i _ ↦ by
    refine ((hasDerivAt_pow i.1 y).const_mul (qZ i : ℝ)).congr_deriv ?_; ring
  have hsum : HasDerivAt qPoly (∑ i : Fin 9, (i.1 : ℝ) * (qZ i : ℝ) * y ^ (i.1 - 1)) y :=
    (HasDerivAt.sum hterm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [qPoly])
  refine hsum.congr_deriv ?_
  change (∑ i : Fin 9, (i.1 : ℝ) * (qZ i : ℝ) * y ^ (i.1 - 1)) =
    ∑ j : Fin 8, (qpZ j : ℝ) * y ^ j.1
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  fin_cases j <;> simp [qZ, qpZ] <;> norm_num

private lemma reducedSecondCoord_tau003_eq (y : ℝ) (hy : y ≠ 1) :
    reducedSecondCoord 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100) y * (1 - y) ^ 3 * 1458000 =
      y * qPoly y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hq : qPoly y =
      -11942640 + 594478692 * y - 10395234460 * y ^ 2 + 85865224593 * y ^ 3 -
      388489820739 * y ^ 4 + 1022561460844 * y ^ 5 - 1564016601840 * y ^ 6 +
      1289922578175 * y ^ 7 - 443807142625 * y ^ 8 := by
    norm_num [qPoly, Fin.sum_univ_succ, Fin.sum_univ_zero, qZ]
    ring
  have hy2 : asymmFirstElimY2 4 3 1 1 (77 / 20) (3 / 100) y =
      ((100 * y - 385 * y ^ 2 * (1 - y) - 12 * y * (1 - y)) / 9) / (1 - y) := by
    simp only [asymmFirstElimY2_apply]
    field_simp [h1y]
    ring
  rw [hq, reducedSecondCoord_apply, asymmTwoPopField_one]
  simp only [↓reduceIte, one_ne_zero, hy2]
  field_simp [h1y]
  ring

private lemma y2_neg_on_gap_41_56 {y : ℝ} (hy : y ∈ Set.Icc (41 / 100 : ℝ) (56 / 100)) :
    asymmFirstElimY2 4 3 1 1 (77 / 20) (3 / 100) y < 0 := by
  have h1y : 0 < 1 - y := by linarith [hy.2]
  have hy_pos : 0 < y := by linarith [hy.1]
  have hquad : (77 / 20 : ℝ) * y ^ 2 - (373 / 100) * y + 22 / 25 < 0 := by
    have hprod : (y - 41 / 100) * (y - 56 / 100) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hy.2)
    nlinarith
  have heq : asymmFirstElimY2 4 3 1 1 (77 / 20) (3 / 100) y =
      (y / ((9 / 100) * (1 - y))) * ((77 / 20) * y ^ 2 - (373 / 100) * y + 22 / 25) := by
    simp only [asymmFirstElimY2_apply]
    field_simp [h1y.ne']
    norm_num
    ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (by positivity) hquad

private lemma qPoly_ne_zero_of_gap {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hy_not : y ∉ Set.Ioo (42 / 1000 : ℝ) (43 / 1000) ∧
      y ∉ Set.Ioo (82 / 1000 : ℝ) (84 / 1000) ∧
      y ∉ Set.Ioo (274 / 1000 : ℝ) (275 / 1000) ∧
      y ∉ Set.Ioo (349 / 1000 : ℝ) (350 / 1000) ∧
      y ∉ Set.Ioo (390 / 1000 : ℝ) (391 / 1000) ∧
      y ∉ Set.Ioo (609 / 1000 : ℝ) (610 / 1000))
    (hy2_nn : 0 ≤ asymmFirstElimY2 4 3 1 1 (77 / 20) (3 / 100) y) :
    qPoly y ≠ 0 := by
  by_cases h1 : y ≤ 42 / 1000
  · exact (intPoly_neg_of_bernstein 8 qZ 0 42 1000 (by decide) (by decide) (by decide)
      ⟨by norm_num; linarith, by norm_num; linarith⟩).ne
  push Not at h1
  have h2_ge : (43 / 1000 : ℝ) ≤ y := by
    by_contra hlt; exact hy_not.1 ⟨h1, not_le.mp hlt⟩
  by_cases h2 : y ≤ 82 / 1000
  · exact (intPoly_pos_of_bernstein 8 qZ 43 82 1000 (by decide) (by decide) (by decide)
      ⟨by norm_num; linarith, by norm_num; linarith⟩).ne'
  push Not at h2
  have h3_ge : (84 / 1000 : ℝ) ≤ y := by
    by_contra hlt; exact hy_not.2.1 ⟨h2, not_le.mp hlt⟩
  by_cases h3 : y ≤ 274 / 1000
  · exact (intPoly_neg_of_bernstein 8 qZ 84 274 1000 (by decide) (by decide) (by decide)
      ⟨by norm_num; linarith, by norm_num; linarith⟩).ne
  push Not at h3
  have h4_ge : (275 / 1000 : ℝ) ≤ y := by
    by_contra hlt; exact hy_not.2.2.1 ⟨h3, not_le.mp hlt⟩
  by_cases h4 : y ≤ 349 / 1000
  · exact (intPoly_pos_of_bernstein 8 qZ 275 349 1000 (by decide) (by decide) (by decide)
      ⟨by norm_num; linarith, by norm_num; linarith⟩).ne'
  push Not at h4
  have h5_ge : (350 / 1000 : ℝ) ≤ y := by
    by_contra hlt; exact hy_not.2.2.2.1 ⟨h4, not_le.mp hlt⟩
  by_cases h5 : y ≤ 390 / 1000
  · exact (intPoly_neg_of_bernstein 8 qZ 350 390 1000 (by decide) (by decide) (by decide)
      ⟨by norm_num; linarith, by norm_num; linarith⟩).ne
  push Not at h5
  have h6_ge : (391 / 1000 : ℝ) ≤ y := by
    by_contra hlt; exact hy_not.2.2.2.2.1 ⟨h5, not_le.mp hlt⟩
  by_cases h6 : y ≤ 410 / 1000
  · exact (intPoly_pos_of_bernstein 8 qZ 391 410 1000 (by decide) (by decide) (by decide)
      ⟨by norm_num; linarith, by norm_num; linarith⟩).ne'
  push Not at h6
  by_cases h7 : y ≤ 560 / 1000
  · exact False.elim (not_lt_of_ge hy2_nn (y2_neg_on_gap_41_56 ⟨by linarith, by linarith⟩))
  push Not at h7
  by_cases h8 : y ≤ 580 / 1000
  · exact (intPoly_pos_of_bernstein 8 qZ 560 580 1000 (by decide) (by decide) (by decide)
      ⟨by norm_num; linarith, by norm_num; linarith⟩).ne'
  push Not at h8
  by_cases h9 : y ≤ 609 / 1000
  · exact (intPoly_pos_of_bernstein 8 qZ 580 609 1000 (by decide) (by decide) (by decide)
      ⟨by norm_num; linarith, by norm_num; linarith⟩).ne'
  push Not at h9
  have h10_ge : (610 / 1000 : ℝ) ≤ y := by
    by_contra hlt; exact hy_not.2.2.2.2.2 ⟨h9, not_le.mp hlt⟩
  exact (intPoly_neg_of_bernstein 8 qZ 61 100 100 (by decide) (by decide) (by decide)
    ⟨by norm_num; linarith, by norm_num; linarith⟩).ne

private lemma eq_of_qPoly_zero_in_box {f : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hf : f = asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100))
    {a b : ℝ} (hmono : StrictMonoOn qPoly (Set.Icc a b) ∨ StrictAntiOn qPoly (Set.Icc a b))
    {y z : Fin 2 → ℝ} (hy_ico : ∀ i, y i ∈ Set.Ico 0 1) (hz_ico : ∀ i, z i ∈ Set.Ico 0 1)
    (hy_ss : f y = 0) (hz_ss : f z = 0) (hy_box : y 0 ∈ Set.Icc a b) (hz_box : z 0 ∈ Set.Icc a b)
    (hy_pos : 0 < y 0) (hz_pos : 0 < z 0) : y = z := by
  subst hf
  have hy2 : y 1 = asymmFirstElimY2 4 3 1 1 (77 / 20) (3 / 100) (y 0) :=
    (asymmTwoPopField_zero_eq_zero_iff 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100) y
      (by norm_num) (by norm_num) (hy_ico 0).2.ne).mp (congrFun hy_ss 0)
  have hz2 : z 1 = asymmFirstElimY2 4 3 1 1 (77 / 20) (3 / 100) (z 0) :=
    (asymmTwoPopField_zero_eq_zero_iff 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100) z
      (by norm_num) (by norm_num) (hz_ico 0).2.ne).mp (congrFun hz_ss 0)
  have hredy : reducedSecondCoord 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100) (y 0) = 0 := by
    have h1 := congrFun hy_ss 1
    simpa [reducedSecondCoord_apply, asymmTwoPopField_one, hy2] using h1
  have hredz : reducedSecondCoord 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100) (z 0) = 0 := by
    have h1 := congrFun hz_ss 1
    simpa [reducedSecondCoord_apply, asymmTwoPopField_one, hz2] using h1
  have hqy : qPoly (y 0) = 0 := by
    have h := reducedSecondCoord_tau003_eq (y 0) (hy_ico 0).2.ne
    rw [hredy, zero_mul, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hy_pos.ne'
  have hqz : qPoly (z 0) = 0 := by
    have h := reducedSecondCoord_tau003_eq (z 0) (hz_ico 0).2.ne
    rw [hredz, zero_mul, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hz_pos.ne'
  have h0 : y 0 = z 0 := by
    rcases hmono with hm | ha
    · exact hm.injOn hy_box hz_box (hqy.trans hqz.symm)
    · exact ha.injOn hy_box hz_box (hqy.trans hqz.symm)
  ext i; fin_cases i
  · exact h0
  · change y 1 = z 1
    rw [hy2, hz2, h0]

private lemma strictMono_or_anti_qPoly_pos {p r : ℤ} {m : ℕ} (hm : 0 < m) (hpr : p < r)
    (hb : ∀ k : Fin 8, 0 < bernCoeffInt 7 qpZ p r m k) :
    StrictMonoOn qPoly (Set.Icc ((p : ℝ) / m) ((r : ℝ) / m)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_qPoly y).continuousAt).continuousOn
    (fun y _ ↦ (hasDerivAt_qPoly y).hasDerivWithinAt)
    (fun _ hy ↦ intPoly_pos_of_bernstein 7 qpZ p r m hm hpr hb (interior_subset hy))

private lemma strictMono_or_anti_qPoly_neg {p r : ℤ} {m : ℕ} (hm : 0 < m) (hpr : p < r)
    (hb : ∀ k : Fin 8, bernCoeffInt 7 qpZ p r m k < 0) :
    StrictAntiOn qPoly (Set.Icc ((p : ℝ) / m) ((r : ℝ) / m)) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_qPoly y).continuousAt).continuousOn
    (fun y _ ↦ (hasDerivAt_qPoly y).hasDerivWithinAt)
    (fun _ hy ↦ intPoly_neg_of_bernstein 7 qpZ p r m hm hpr hb (interior_subset hy))

/-- Exact steady-state and stability classification in `[0, 1)²` for the nonsymmetric coupled
two-population higher-order SIS system at `(d₁, d₂, d₃, d₄, h₁, h₂, γ, β, τ) =
(4, 3, 4, 5, 1, 101 / 100, 1, 77 / 20, 3 / 100)`:
there exist six pairwise distinct nonzero equilibria `y₁, y₂, y₃, y₄, y₅, y₆` in `[0, 1)²`
such that `{0, y₁, y₂, y₃, y₄, y₅, y₆}` is the exact set of all equilibria in `[0, 1)²`, where
`0, y₂, y₆` are locally asymptotically stable, `y₁, y₃, y₅` are saddles (`det < 0`), and `y₄` is
a source (`trace > 0`, `det > 0`). -/
theorem nonsymm_figure8_tau003_classification :
    let f := asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100)
    let J := asymmTwoPopJacobian 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100)
    ∃ y₁ y₂ y₃ y₄ y₅ y₆ : Fin 2 → ℝ,
      ({0, y₁, y₂, y₃, y₄, y₅, y₆} : Finset (Fin 2 → ℝ)).card = 7 ∧
      {y : Fin 2 → ℝ | (∀ i, y i ∈ Set.Ico 0 1) ∧ f y = 0} =
        ({0, y₁, y₂, y₃, y₄, y₅, y₆} : Set (Fin 2 → ℝ)) ∧
      ODE.IsLocallyAsymptoticallyStable f 0 ∧
      ODE.IsLocallyAsymptoticallyStable f y₂ ∧
      ODE.IsLocallyAsymptoticallyStable f y₆ ∧
      ((J y₁).det < 0 ∧ ¬ ODE.IsLyapunovStable f y₁ ∧ ¬ ODE.IsLocallyAsymptoticallyStable f y₁) ∧
      ((J y₃).det < 0 ∧ ¬ ODE.IsLyapunovStable f y₃ ∧ ¬ ODE.IsLocallyAsymptoticallyStable f y₃) ∧
      (0 < (J y₄).trace ∧ 0 < (J y₄).det ∧
        ¬ ODE.IsLyapunovStable f y₄ ∧ ¬ ODE.IsLocallyAsymptoticallyStable f y₄) ∧
      ((J y₅).det < 0 ∧ ¬ ODE.IsLyapunovStable f y₅ ∧
        ¬ ODE.IsLocallyAsymptoticallyStable f y₅) := by
  intro f J
  have hy0_stab : ODE.IsLocallyAsymptoticallyStable f 0 :=
    origin_isLocallyAsymptoticallyStable_asymmTwoPop 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨y₁, hy₁_ico, hy₁_box, hy₁_ss, hy₁_det, hy₁_nl, hy₁_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100)
      (42 / 1000) (43 / 1000) (350 / 1000) (368 / 1000)
  obtain ⟨y₂, hy₂_box0, hy₂_box1, hy₂_ss, hy₂_stab⟩ :=
    exists_locallyAsymptoticallyStable_asymmTwoPop_of_box
      4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100)
      (82 / 1000) (84 / 1000) (578 / 1000) (622 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num [asymmFirstElimY2Lower_apply]) (by norm_num [asymmFirstElimY2Upper_apply])
      (by norm_num [reducedSecondCoord_apply, asymmFirstElimY2_apply])
      (by norm_num) (by norm_num) (by norm_num)
  have hy₂_ico : ∀ i, y₂ i ∈ Set.Ico 0 1 := fun i ↦ by
    fin_cases i <;> dsimp
    · exact ⟨by linarith [hy₂_box0.1], by linarith [hy₂_box0.2]⟩
    · exact ⟨by linarith [hy₂_box1.1], by linarith [hy₂_box1.2]⟩
  obtain ⟨y₃, hy₃_ico, hy₃_box, hy₃_ss, hy₃_det, hy₃_nl, hy₃_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100)
      (274 / 1000) (275 / 1000) (591 / 1000) (638 / 1000)
  obtain ⟨y₄, hy₄_ico, hy₄_box_sub, hy₄_ss, hy₄_tr, hy₄_det, hy₄_nl, hy₄_na⟩ :=
    exists_source_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100)
      (3491 / 10000) (3492 / 10000) (2773 / 10000) (2831 / 10000)
  have hy₄_box : y₄ 0 ∈ Set.Icc (349 / 1000 : ℝ) (350 / 1000) :=
    ⟨by linarith [hy₄_box_sub.1], by linarith [hy₄_box_sub.2]⟩
  obtain ⟨y₅, hy₅_ico, hy₅_box, hy₅_ss, hy₅_det, hy₅_nl, hy₅_na⟩ :=
    exists_saddle_in_Ico_of_box 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100)
      (390 / 1000) (391 / 1000) (42 / 1000) (108 / 1000)
  obtain ⟨y₆, hy₆_box0, hy₆_box1, hy₆_ss, hy₆_stab⟩ :=
    exists_locallyAsymptoticallyStable_asymmTwoPop_of_box
      4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100)
      (6092 / 10000) (6093 / 10000) (627 / 1000) (640 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num [asymmFirstElimY2Lower_apply]) (by norm_num [asymmFirstElimY2Upper_apply])
      (by norm_num [reducedSecondCoord_apply, asymmFirstElimY2_apply])
      (by norm_num) (by norm_num) (by norm_num)
  have hy₆_ico : ∀ i, y₆ i ∈ Set.Ico 0 1 := fun i ↦ by
    fin_cases i <;> dsimp
    · exact ⟨by linarith [hy₆_box0.1], by linarith [hy₆_box0.2]⟩
    · exact ⟨by linarith [hy₆_box1.1], by linarith [hy₆_box1.2]⟩
  have hy₆_box : y₆ 0 ∈ Set.Icc (609 / 1000 : ℝ) (610 / 1000) :=
    ⟨by linarith [hy₆_box0.1], by linarith [hy₆_box0.2]⟩
  have hy0_box : (0 : Fin 2 → ℝ) 0 ∈ Set.Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
  have hcard : ({0, y₁, y₂, y₃, y₄, y₅, y₆} : Finset (Fin 2 → ℝ)).card = 7 := by
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hy0_box hy₁_box (by norm_num),
          ne_of_first_coord_Icc' hy0_box hy₂_box0 (by norm_num),
          ne_of_first_coord_Icc' hy0_box hy₃_box (by norm_num),
          ne_of_first_coord_Icc' hy0_box hy₄_box (by norm_num),
          ne_of_first_coord_Icc' hy0_box hy₅_box (by norm_num),
          ne_of_first_coord_Icc' hy0_box hy₆_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hy₁_box hy₂_box0 (by norm_num),
          ne_of_first_coord_Icc' hy₁_box hy₃_box (by norm_num),
          ne_of_first_coord_Icc' hy₁_box hy₄_box (by norm_num),
          ne_of_first_coord_Icc' hy₁_box hy₅_box (by norm_num),
          ne_of_first_coord_Icc' hy₁_box hy₆_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hy₂_box0 hy₃_box (by norm_num),
          ne_of_first_coord_Icc' hy₂_box0 hy₄_box (by norm_num),
          ne_of_first_coord_Icc' hy₂_box0 hy₅_box (by norm_num),
          ne_of_first_coord_Icc' hy₂_box0 hy₆_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨ne_of_first_coord_Icc' hy₃_box hy₄_box (by norm_num),
          ne_of_first_coord_Icc' hy₃_box hy₅_box (by norm_num),
          ne_of_first_coord_Icc' hy₃_box hy₆_box (by norm_num)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_first_coord_Icc' hy₄_box hy₅_box (by norm_num),
          ne_of_first_coord_Icc' hy₄_box hy₆_box (by norm_num)⟩),
      Finset.card_pair (ne_of_first_coord_Icc' hy₅_box hy₆_box (by norm_num))]
  have hm₁ := strictMono_or_anti_qPoly_pos (p := 42) (r := 43) (m := 1000)
    (by decide) (by decide) (by decide)
  have hm₂ := strictMono_or_anti_qPoly_neg (p := 82) (r := 84) (m := 1000)
    (by decide) (by decide) (by decide)
  have hm₃ := strictMono_or_anti_qPoly_pos (p := 274) (r := 275) (m := 1000)
    (by decide) (by decide) (by decide)
  have hm₄ := strictMono_or_anti_qPoly_neg (p := 349) (r := 350) (m := 1000)
    (by decide) (by decide) (by decide)
  have hm₅ := strictMono_or_anti_qPoly_pos (p := 390) (r := 391) (m := 1000)
    (by decide) (by decide) (by decide)
  have hm₆ := strictMono_or_anti_qPoly_neg (p := 609) (r := 610) (m := 1000)
    (by decide) (by decide) (by decide)
  have hset : {y : Fin 2 → ℝ | (∀ i, y i ∈ Set.Ico 0 1) ∧ f y = 0} =
      ({0, y₁, y₂, y₃, y₄, y₅, y₆} : Set (Fin 2 → ℝ)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hy_ico, hy_ss⟩
      rcases eq_or_lt_of_le (hy_ico 0).1 with hy0_eq | hy0_pos
      · left
        have hf0 := congrFun hy_ss 0
        have hy1_eq : y 1 = 0 := by
          have hy0' : y 0 = 0 := hy0_eq.symm
          simp only [f, asymmTwoPopField_zero, hy0', Pi.zero_apply] at hf0
          linarith
        ext i; fin_cases i <;> [exact hy0_eq.symm; exact hy1_eq]
      · have hy2_eq : y 1 = asymmFirstElimY2 4 3 1 1 (77 / 20) (3 / 100) (y 0) :=
          (asymmTwoPopField_zero_eq_zero_iff 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100) y
            (by norm_num) (by norm_num) (hy_ico 0).2.ne).mp (congrFun hy_ss 0)
        have hred : reducedSecondCoord 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100) (y 0) = 0 := by
          have hf1 := congrFun hy_ss 1
          simpa [f, reducedSecondCoord_apply, asymmTwoPopField_one, hy2_eq] using hf1
        have hq0 : qPoly (y 0) = 0 := by
          have heq := reducedSecondCoord_tau003_eq (y 0) (hy_ico 0).2.ne
          rw [hred, zero_mul, zero_mul] at heq
          exact (mul_eq_zero.mp heq.symm).resolve_left hy0_pos.ne'
        have hy2_nn : 0 ≤ asymmFirstElimY2 4 3 1 1 (77 / 20) (3 / 100) (y 0) := by
          rw [← hy2_eq]; exact (hy_ico 1).1
        by_contra hnone
        have hn1 : y 0 ∉ Set.Ioo (42 / 1000 : ℝ) (43 / 1000) := fun hb ↦
          hnone (Or.inr (Or.inl (eq_of_qPoly_zero_in_box rfl
            (Or.inl (by convert hm₁ using 2))
            hy_ico hy₁_ico hy_ss hy₁_ss ⟨hb.1.le, hb.2.le⟩ hy₁_box hy0_pos
            (by linarith [hy₁_box.1]))))
        have hn2 : y 0 ∉ Set.Ioo (82 / 1000 : ℝ) (84 / 1000) := fun hb ↦
          hnone (Or.inr (Or.inr (Or.inl (eq_of_qPoly_zero_in_box rfl
            (Or.inr (by convert hm₂ using 2)) hy_ico hy₂_ico hy_ss hy₂_ss
            ⟨hb.1.le, hb.2.le⟩ hy₂_box0 hy0_pos (by linarith [hy₂_box0.1])))))
        have hn3 : y 0 ∉ Set.Ioo (274 / 1000 : ℝ) (275 / 1000) := fun hb ↦
          hnone (Or.inr (Or.inr (Or.inr (Or.inl (eq_of_qPoly_zero_in_box rfl
            (Or.inl (by convert hm₃ using 2)) hy_ico hy₃_ico hy_ss hy₃_ss
            ⟨hb.1.le, hb.2.le⟩ hy₃_box hy0_pos (by linarith [hy₃_box.1]))))))
        have hn4 : y 0 ∉ Set.Ioo (349 / 1000 : ℝ) (350 / 1000) := fun hb ↦
          hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of_qPoly_zero_in_box rfl
            (Or.inr (by convert hm₄ using 2)) hy_ico hy₄_ico hy_ss hy₄_ss
            ⟨hb.1.le, hb.2.le⟩ hy₄_box hy0_pos (by linarith [hy₄_box.1])))))))
        have hn5 : y 0 ∉ Set.Ioo (390 / 1000 : ℝ) (391 / 1000) := fun hb ↦
          hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of_qPoly_zero_in_box rfl
            (Or.inl (by convert hm₅ using 2)) hy_ico hy₅_ico hy_ss hy₅_ss
            ⟨hb.1.le, hb.2.le⟩ hy₅_box hy0_pos (by linarith [hy₅_box.1]))))))))
        have hn6 : y 0 ∉ Set.Ioo (609 / 1000 : ℝ) (610 / 1000) := fun hb ↦
          hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_of_qPoly_zero_in_box rfl
            (Or.inr (by convert hm₆ using 2)) hy_ico hy₆_ico hy_ss hy₆_ss
            ⟨hb.1.le, hb.2.le⟩ hy₆_box hy0_pos (by linarith [hy₆_box.1]))))))))
        exact qPoly_ne_zero_of_gap (hy_ico 0).1 (hy_ico 0).2
          ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩ hy2_nn hq0
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨fun _ ↦ ⟨le_rfl, zero_lt_one⟩, asymmTwoPopField_origin ..⟩
      · exact ⟨hy₁_ico, hy₁_ss⟩
      · exact ⟨hy₂_ico, hy₂_ss⟩
      · exact ⟨hy₃_ico, hy₃_ss⟩
      · exact ⟨hy₄_ico, hy₄_ss⟩
      · exact ⟨hy₅_ico, hy₅_ss⟩
      · exact ⟨hy₆_ico, hy₆_ss⟩
  exact ⟨y₁, y₂, y₃, y₄, y₅, y₆, hcard, hset, hy0_stab, hy₂_stab, hy₆_stab,
    ⟨hy₁_det, hy₁_nl, hy₁_na⟩, ⟨hy₃_det, hy₃_nl, hy₃_na⟩,
    ⟨hy₄_tr, hy₄_det, hy₄_nl, hy₄_na⟩, ⟨hy₅_det, hy₅_nl, hy₅_na⟩⟩

/-- Equilibrium-count upper bounds for the nonsymmetric coupled two-population higher-order SIS
system at `(d₁, d₂, d₃, d₄, h₁, h₂, γ, β, τ) = (4, 3, 4, 5, 1, 101 / 100, 1, 77 / 20, 3 / 100)`:
any finite set of nontrivial equilibria in `[0, 1)²` has cardinality at most `6`, and any finite set
of locally asymptotically stable equilibria in `[0, 1)²` has cardinality at most `3` (at most `2`
nontrivial stable equilibria). -/
theorem nonsymm_figure8_tau003_counterexample :
    let f := asymmTwoPopField 4 3 4 5 1 (101 / 100) 1 (77 / 20) (3 / 100)
    (∀ S : Finset (Fin 2 → ℝ),
      (∀ y ∈ S, (∀ i, y i ∈ Set.Ico 0 1) ∧ f y = 0 ∧ y ≠ 0) → S.card ≤ 6) ∧
    (∀ S : Finset (Fin 2 → ℝ),
      (∀ y ∈ S, (∀ i, y i ∈ Set.Ico 0 1) ∧ f y = 0 ∧ ODE.IsLocallyAsymptoticallyStable f y) →
        S.card ≤ 3) ∧
    (∀ S : Finset (Fin 2 → ℝ),
      (∀ y ∈ S, (∀ i, y i ∈ Set.Ico 0 1) ∧ f y = 0 ∧ y ≠ 0 ∧
        ODE.IsLocallyAsymptoticallyStable f y) → S.card ≤ 2) := by
  intro f
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, -, hset, -, -, -, ⟨-, -, hy₁_na⟩, ⟨-, -, hy₃_na⟩,
    ⟨-, -, -, hy₄_na⟩, ⟨-, -, hy₅_na⟩⟩ := nonsymm_figure8_tau003_classification
  refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · have hsub : S ⊆ {y₁, y₂, y₃, y₄, y₅, y₆} := fun y hy ↦ by
      rcases hS y hy with ⟨hy_ico, hy_ss, hy_ne⟩
      have hmem : y ∈ ({0, y₁, y₂, y₃, y₄, y₅, y₆} : Set (Fin 2 → ℝ)) :=
        hset ▸ ⟨hy_ico, hy_ss⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | hmem
      · exact absurd rfl hy_ne
      · simp [hmem]
    exact (Finset.card_le_card hsub).trans Finset.card_le_six
  · have hsub : S ⊆ {0, y₂, y₆} := fun y hy ↦ by
      rcases hS y hy with ⟨hy_ico, hy_ss, hy_stab⟩
      have hmem : y ∈ ({0, y₁, y₂, y₃, y₄, y₅, y₆} : Set (Fin 2 → ℝ)) :=
        hset ▸ ⟨hy_ico, hy_ss⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd hy_stab hy₁_na
      · simp
      · exact absurd hy_stab hy₃_na
      · exact absurd hy_stab hy₄_na
      · exact absurd hy_stab hy₅_na
      · simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_three
  · have hsub : S ⊆ {y₂, y₆} := fun y hy ↦ by
      rcases hS y hy with ⟨hy_ico, hy_ss, hy_ne, hy_stab⟩
      have hmem : y ∈ ({0, y₁, y₂, y₃, y₄, y₅, y₆} : Set (Fin 2 → ℝ)) :=
        hset ▸ ⟨hy_ico, hy_ss⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hy_ne
      · exact absurd hy_stab hy₁_na
      · simp
      · exact absurd hy_stab hy₃_na
      · exact absurd hy_stab hy₄_na
      · exact absurd hy_stab hy₅_na
      · simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

end Figure8Tau003Classification

end Papers.arxiv_2410_15330

end
