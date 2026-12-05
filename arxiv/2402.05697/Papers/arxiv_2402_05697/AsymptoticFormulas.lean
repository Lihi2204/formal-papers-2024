module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.GlobalGrowthBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Off-Spectrum Weyl Bounds, Eq. (3.3) Cancellation, and Erratum 3 Counterexample

This module completes Section 2 and Section 3's key estimates in V. A. Yurko, *"Global Solution
of the Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
Weights"* (`arXiv:2402.05697v1`):

1. **Off-spectrum `G_δ` bounds (Eq. (2.7))**: pointwise and uniform `G_δ` bounds for the Weyl
   function `M(ρ²)`, the Weyl solution `Φ(x, ρ²)`, and its derivative `Φ'(x, ρ²)` on `[0, b]`
   and `[b, T]` (`weylM_upper_bound_on_offSpectrumGDelta`, `weylPhi_expGrowth_bound_left`,
   `weylPhiDeriv_expGrowth_bound_left`, `weylPhi_expGrowth_bound_right`,
   `weylPhiDeriv_expGrowth_bound_right`).
2. **Eq. (3.3) cancellation asymptotics**: uniform `O(1/‖ρ‖)` bounds on `G_δ ∩ G̃_δ` for the
   interpolation functions `P₀(x, ρ²) = Φ(x, ρ²) φ̃(x, ρ²) - φ(x, ρ²) Φ̃(x, ρ²)` and
   `P₁(x, ρ²) - 1 = φ(x, ρ²) Φ̃'(x, ρ²) - Φ(x, ρ²) φ̃'(x, ρ²) - 1`
   (`phi_psiDeriv_sub_psi_phiDeriv_left_asymptotics`,
   `phi_psiDeriv_sub_psi_phiDeriv_right_asymptotics`).
3. **Closed-form evaluation and Erratum 3 counterexample on `zeroPotentialJumpSL`**: explicit
   formulas for `ψ(x, ρ²)`, `ψ'(x, ρ²)`, and `Δ(ρ²)` on `zeroPotentialJumpSL`
   (`zeroPotentialJumpSL_psiRight_eq`, `zeroPotentialJumpSL_psiLeft_eq`,
   `zeroPotentialJumpSL_charDelta_eq`) and a complete refutation of the literal printed
   `ℰ₁(ρ x) ℰ₂(ρ(x - b))` denominator in the right-interval `Φ(x, ρ²)` bound
   (`counterexample_literal_weylPhi_right_bound_fails`,
   `not_forall_delta_literal_weylPhi_right_bound`).

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 229–237 (Eq. (2.7)):
  off-spectrum upper bounds on `|M(ρ²)|` and `|Φ^{(ν)}(x, ρ²)|`.
* `main.tex` (`arXiv:2402.05697v1`),
  lines 315–331 (Eqs. (3.1)–(3.3)): cancellation estimates
  `|P₁(x, λ) - 1| ≤ C / |ρ|` and `|P₀(x, λ)| ≤ C / |ρ|` on `G_δ ∩ G̃_δ`.

## Formalization notes

* `main.tex` (`arXiv:2402.05697v1`), line 232 (Eq. (2.7), statement
  discrepancy): on `x ∈ (b, T)`, the printed bound writes
  `|Φ(x, λ)| ≤ C |ρ ℰ₁(ρ x) ℰ₂(ρ(x - b))|^{-1}`. Since `Φ(x, ρ²) = ψ(x, ρ²) / Δ(ρ²)` has
  numerator controlled by `ℰ₂(ρ (T - x))` and denominator bounded below by
  `|ρ ℰ₁(ρ l₁) ℰ₂(ρ l₂)|`, the true bound has decay factor `|ρ ℰ₁(ρ l₁) ℰ₂(ρ(x - b))|^{-1}`
  (`weylPhi_expGrowth_bound_right`). Along the positive real axis `ρ = 2 k π` on
  `zeroPotentialJumpSL` (`a₁ = 2i, a₂ = 1, b = 1, T = 2`), `|ℰ₂(ρ(x - b))| = 1` while
  `|ℰ₁(ρ x)| = exp(4 k π x)` grows faster than `|Δ(ρ²)| ≈ 2 k π exp(4 k π)` for `x ∈ (1, 2)`,
  refuting the printed `|ρ ℰ₁(ρ x) ℰ₂(ρ(x - b))|^{-1}` bound
  (`counterexample_literal_weylPhi_right_bound_fails`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 3: Off-Spectrum Bounds on `M`, `Φ`, `Φ'` and Eq. (3.3) Cancellation -/

private lemma norm_expGrowthE_div_of_add (a ρ : ℂ) (u v : ℝ) :
    ‖expGrowthE a ρ u‖ / ‖expGrowthE a ρ (u + v)‖ = (‖expGrowthE a ρ v‖)⁻¹ := by
  rw [norm_expGrowthE, norm_expGrowthE, norm_expGrowthE, mul_add, Real.exp_add]
  field_simp [Real.exp_ne_zero]

private lemma norm_expGrowthE_pos (a ρ : ℂ) (u : ℝ) : 0 < ‖expGrowthE a ρ u‖ := by
  rw [norm_expGrowthE]; exact Real.exp_pos _

/-- Pointwise Weyl-function bound on `M(ρ²)` from a lower bound on `‖Δ(ρ²)‖` and a global bound
on `‖ψ(0, ρ²)‖`. -/
theorem weylM_bound_of_charDelta_lower (L : JumpSturmLiouville) {ρ : ℂ} {c_Δ C_ψ : ℝ}
    (hc_Δ : 0 < c_Δ) (hC_ψ : 0 ≤ C_ψ) (hρ : 0 < ‖ρ‖)
    (hpsi : ‖L.psiLeft (ρ ^ 2) 0‖ ≤ C_ψ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ L.l₁‖)
    (hΔ : c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
      ‖L.charDelta (ρ ^ 2)‖) :
    ‖L.weylM (ρ ^ 2)‖ ≤ (C_ψ / c_Δ) / ‖ρ‖ := by
  have hE1 : 0 < ‖expGrowthE L.a₁ ρ L.l₁‖ := norm_expGrowthE_pos _ _ _
  have hE2 : 0 < ‖expGrowthE L.a₂ ρ L.l₂‖ := norm_expGrowthE_pos _ _ _
  have hden_pos : 0 < c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
    positivity
  have hΔ_pos : 0 < ‖L.charDelta (ρ ^ 2)‖ := lt_of_lt_of_le hden_pos hΔ
  rw [L.weylM_def, L.charDeltaZero_def, norm_div]
  calc
    ‖L.psiLeft (ρ ^ 2) 0‖ / ‖L.charDelta (ρ ^ 2)‖
        ≤ (C_ψ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ L.l₁‖) /
            (c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) :=
          div_le_div₀ (by positivity) hpsi hden_pos hΔ
    _ = (C_ψ / c_Δ) / ‖ρ‖ := by
          field_simp [hc_Δ.ne', hρ.ne', hE1.ne', hE2.ne']

/-- Pointwise left-interval bound on `Φ(x, ρ²)` (`x ∈ [0, b]`) from a lower bound on `‖Δ(ρ²)‖`
and a global bound on `‖ψ(x, ρ²)‖`. -/
theorem weylPhi_bound_left_of_charDelta_lower (L : JumpSturmLiouville) {ρ : ℂ} {x : ℝ}
    {c_Δ C_ψ : ℝ} (hc_Δ : 0 < c_Δ) (hC_ψ : 0 ≤ C_ψ) (hρ : 0 < ‖ρ‖) (hx : x ∈ Icc 0 L.b)
    (hpsi : ‖L.psiLeft (ρ ^ 2) x‖ ≤
      C_ψ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖)
    (hΔ : c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
      ‖L.charDelta (ρ ^ 2)‖) :
    ‖L.weylPhiLeft (ρ ^ 2) x‖ ≤ (C_ψ / c_Δ) / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) := by
  have hE1 : 0 < ‖expGrowthE L.a₁ ρ L.l₁‖ := norm_expGrowthE_pos _ _ _
  have hE2 : 0 < ‖expGrowthE L.a₂ ρ L.l₂‖ := norm_expGrowthE_pos _ _ _
  have hEx : 0 < ‖expGrowthE L.a₁ ρ x‖ := norm_expGrowthE_pos _ _ _
  have hden_pos : 0 < c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
    positivity
  have hΔ_ne : L.charDelta (ρ ^ 2) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hden_pos hΔ)
  rw [(L.weylPhi_eq_psi_div hΔ_ne).1 x hx |>.1, norm_div]
  have hdivE : ‖expGrowthE L.a₁ ρ (L.b - x)‖ / ‖expGrowthE L.a₁ ρ L.l₁‖ =
      (‖expGrowthE L.a₁ ρ x‖)⁻¹ := by
    have hl₁ : L.l₁ = (L.b - x) + x := by rw [L.l₁_def]; ring
    rw [hl₁]
    exact norm_expGrowthE_div_of_add L.a₁ ρ (L.b - x) x
  calc
    ‖L.psiLeft (ρ ^ 2) x‖ / ‖L.charDelta (ρ ^ 2)‖
        ≤ (C_ψ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖) /
            (c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) :=
          div_le_div₀ (by positivity) hpsi hden_pos hΔ
    _ = ((C_ψ / c_Δ) / ‖ρ‖) * (‖expGrowthE L.a₁ ρ (L.b - x)‖ / ‖expGrowthE L.a₁ ρ L.l₁‖) := by
          field_simp [hc_Δ.ne', hρ.ne', hE1.ne', hE2.ne']
    _ = (C_ψ / c_Δ) / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) := by
          rw [hdivE]; field_simp [hρ.ne', hEx.ne']

/-- Pointwise left-interval bound on `Φ'(x, ρ²)` (`x ∈ [0, b]`) from a lower bound on `‖Δ(ρ²)‖`
and a global bound on `‖ψ'(x, ρ²)‖`. -/
theorem weylPhiDeriv_bound_left_of_charDelta_lower (L : JumpSturmLiouville) {ρ : ℂ} {x : ℝ}
    {c_Δ C_ψ' : ℝ} (hc_Δ : 0 < c_Δ) (hC_ψ' : 0 ≤ C_ψ') (hρ : 0 < ‖ρ‖) (hx : x ∈ Icc 0 L.b)
    (hpsi' : ‖L.psiDerivLeft (ρ ^ 2) x‖ ≤
      C_ψ' * ‖ρ‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖)
    (hΔ : c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
      ‖L.charDelta (ρ ^ 2)‖) :
    ‖L.weylPhiDerivLeft (ρ ^ 2) x‖ ≤ (C_ψ' / c_Δ) / ‖expGrowthE L.a₁ ρ x‖ := by
  have hE1 : 0 < ‖expGrowthE L.a₁ ρ L.l₁‖ := norm_expGrowthE_pos _ _ _
  have hE2 : 0 < ‖expGrowthE L.a₂ ρ L.l₂‖ := norm_expGrowthE_pos _ _ _
  have hEx : 0 < ‖expGrowthE L.a₁ ρ x‖ := norm_expGrowthE_pos _ _ _
  have hden_pos : 0 < c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
    positivity
  have hΔ_ne : L.charDelta (ρ ^ 2) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hden_pos hΔ)
  rw [(L.weylPhi_eq_psi_div hΔ_ne).1 x hx |>.2, norm_div]
  have hdivE : ‖expGrowthE L.a₁ ρ (L.b - x)‖ / ‖expGrowthE L.a₁ ρ L.l₁‖ =
      (‖expGrowthE L.a₁ ρ x‖)⁻¹ := by
    have hl₁ : L.l₁ = (L.b - x) + x := by rw [L.l₁_def]; ring
    rw [hl₁]
    exact norm_expGrowthE_div_of_add L.a₁ ρ (L.b - x) x
  calc
    ‖L.psiDerivLeft (ρ ^ 2) x‖ / ‖L.charDelta (ρ ^ 2)‖
        ≤ (C_ψ' * ‖ρ‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖) /
            (c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) :=
          div_le_div₀ (by positivity) hpsi' hden_pos hΔ
    _ = (C_ψ' / c_Δ) * (‖expGrowthE L.a₁ ρ (L.b - x)‖ / ‖expGrowthE L.a₁ ρ L.l₁‖) := by
          field_simp [hc_Δ.ne', hρ.ne', hE1.ne', hE2.ne']
    _ = (C_ψ' / c_Δ) / ‖expGrowthE L.a₁ ρ x‖ := by
          rw [hdivE]; ring

/-- Pointwise right-interval bound on `Φ(x, ρ²)` (`x ∈ [b, T]`) from a lower bound on `‖Δ(ρ²)‖`
and a global bound on `‖ψ(x, ρ²)‖`. -/
theorem weylPhi_bound_right_of_charDelta_lower (L : JumpSturmLiouville) {ρ : ℂ} {x : ℝ}
    {c_Δ C_ψ : ℝ} (hc_Δ : 0 < c_Δ) (hC_ψ : 0 ≤ C_ψ) (hρ : 0 < ‖ρ‖) (hx : x ∈ Icc L.b L.T)
    (hpsi : ‖L.psiRight (ρ ^ 2) x‖ ≤ C_ψ * ‖expGrowthE L.a₂ ρ (L.T - x)‖)
    (hΔ : c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
      ‖L.charDelta (ρ ^ 2)‖) :
    ‖L.weylPhiRight (ρ ^ 2) x‖ ≤
      (C_ψ / c_Δ) / (‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖) := by
  have hE1 : 0 < ‖expGrowthE L.a₁ ρ L.l₁‖ := norm_expGrowthE_pos _ _ _
  have hE2 : 0 < ‖expGrowthE L.a₂ ρ L.l₂‖ := norm_expGrowthE_pos _ _ _
  have hEx : 0 < ‖expGrowthE L.a₂ ρ (x - L.b)‖ := norm_expGrowthE_pos _ _ _
  have hden_pos : 0 < c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
    positivity
  have hΔ_ne : L.charDelta (ρ ^ 2) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hden_pos hΔ)
  rw [(L.weylPhi_eq_psi_div hΔ_ne).2 x hx |>.1, norm_div]
  have hdivE : ‖expGrowthE L.a₂ ρ (L.T - x)‖ / ‖expGrowthE L.a₂ ρ L.l₂‖ =
      (‖expGrowthE L.a₂ ρ (x - L.b)‖)⁻¹ := by
    have hl₂ : L.l₂ = (L.T - x) + (x - L.b) := by rw [L.l₂_def]; ring
    rw [hl₂]
    exact norm_expGrowthE_div_of_add L.a₂ ρ (L.T - x) (x - L.b)
  calc
    ‖L.psiRight (ρ ^ 2) x‖ / ‖L.charDelta (ρ ^ 2)‖
        ≤ (C_ψ * ‖expGrowthE L.a₂ ρ (L.T - x)‖) /
            (c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) :=
          div_le_div₀ (by positivity) hpsi hden_pos hΔ
    _ = ((C_ψ / c_Δ) / (‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖)) *
          (‖expGrowthE L.a₂ ρ (L.T - x)‖ / ‖expGrowthE L.a₂ ρ L.l₂‖) := by
          field_simp [hc_Δ.ne', hρ.ne', hE1.ne', hE2.ne']
    _ = (C_ψ / c_Δ) / (‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖) := by
          rw [hdivE]; field_simp [hρ.ne', hE1.ne', hEx.ne']

/-- Pointwise right-interval bound on `Φ'(x, ρ²)` (`x ∈ [b, T]`) from a lower bound on `‖Δ(ρ²)‖`
and a global bound on `‖ψ'(x, ρ²)‖`. -/
theorem weylPhiDeriv_bound_right_of_charDelta_lower (L : JumpSturmLiouville) {ρ : ℂ} {x : ℝ}
    {c_Δ C_ψ' : ℝ} (hc_Δ : 0 < c_Δ) (hC_ψ' : 0 ≤ C_ψ') (hρ : 0 < ‖ρ‖) (hx : x ∈ Icc L.b L.T)
    (hpsi' : ‖L.psiDerivRight (ρ ^ 2) x‖ ≤ C_ψ' * ‖ρ‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖)
    (hΔ : c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ ≤
      ‖L.charDelta (ρ ^ 2)‖) :
    ‖L.weylPhiDerivRight (ρ ^ 2) x‖ ≤
      (C_ψ' / c_Δ) / (‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖) := by
  have hE1 : 0 < ‖expGrowthE L.a₁ ρ L.l₁‖ := norm_expGrowthE_pos _ _ _
  have hE2 : 0 < ‖expGrowthE L.a₂ ρ L.l₂‖ := norm_expGrowthE_pos _ _ _
  have hEx : 0 < ‖expGrowthE L.a₂ ρ (x - L.b)‖ := norm_expGrowthE_pos _ _ _
  have hden_pos : 0 < c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
    positivity
  have hΔ_ne : L.charDelta (ρ ^ 2) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hden_pos hΔ)
  rw [(L.weylPhi_eq_psi_div hΔ_ne).2 x hx |>.2, norm_div]
  have hdivE : ‖expGrowthE L.a₂ ρ (L.T - x)‖ / ‖expGrowthE L.a₂ ρ L.l₂‖ =
      (‖expGrowthE L.a₂ ρ (x - L.b)‖)⁻¹ := by
    have hl₂ : L.l₂ = (L.T - x) + (x - L.b) := by rw [L.l₂_def]; ring
    rw [hl₂]
    exact norm_expGrowthE_div_of_add L.a₂ ρ (L.T - x) (x - L.b)
  calc
    ‖L.psiDerivRight (ρ ^ 2) x‖ / ‖L.charDelta (ρ ^ 2)‖
        ≤ (C_ψ' * ‖ρ‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖) /
            (c_Δ * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) :=
          div_le_div₀ (by positivity) hpsi' hden_pos hΔ
    _ = ((C_ψ' / c_Δ) / ‖expGrowthE L.a₁ ρ L.l₁‖) *
          (‖expGrowthE L.a₂ ρ (L.T - x)‖ / ‖expGrowthE L.a₂ ρ L.l₂‖) := by
          field_simp [hc_Δ.ne', hρ.ne', hE1.ne', hE2.ne']
    _ = (C_ψ' / c_Δ) / (‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖) := by
          rw [hdivE]; field_simp [hE1.ne', hEx.ne']

/-- Eq. (2.7) off-spectrum bound on the Weyl function: on `offSpectrumGDelta L δ`,
`‖L.weylM (ρ ^ 2)‖ ≤ C / ‖ρ‖` for `ρ₀ ≤ ‖ρ‖`. -/
theorem weylM_upper_bound_on_offSpectrumGDelta (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₀ ≤ ‖ρ‖ →
      ‖L.weylM (ρ ^ 2)‖ ≤ C / ‖ρ‖ := by
  obtain ⟨ρ₀, hρ₀, c_Δ, hc_Δ, hΔ⟩ := charDelta_lower_bound_on_offSpectrumGDelta L F hδ
  obtain ⟨C_ψ, hC_ψ, hpsi⟩ := psi_expGrowth_bound_left L F
  refine ⟨ρ₀, hρ₀, C_ψ / c_Δ, div_pos hC_ψ hc_Δ, fun ρ hρ_off hρ_norm ↦ ?_⟩
  have hpsi0 := hpsi ρ 0 (left_mem_Icc.mpr L.hb_pos.le)
  rw [sub_zero, ← L.l₁_def] at hpsi0
  exact weylM_bound_of_charDelta_lower L hc_Δ hC_ψ.le (by linarith) hpsi0
    (hΔ ρ hρ_off hρ_norm)

/-- Eq. (2.7) off-spectrum bound on `Φ(x, ρ²)` on `[0, b]`:
`‖L.weylPhiLeft (ρ ^ 2) x‖ ≤ C / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖)` for `ρ ∈ offSpectrumGDelta L δ`. -/
theorem weylPhi_expGrowth_bound_left (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc 0 L.b, ‖L.weylPhiLeft (ρ ^ 2) x‖ ≤ C / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) := by
  obtain ⟨ρ₀, hρ₀, c_Δ, hc_Δ, hΔ⟩ := charDelta_lower_bound_on_offSpectrumGDelta L F hδ
  obtain ⟨C_ψ, hC_ψ, hpsi⟩ := psi_expGrowth_bound_left L F
  refine ⟨ρ₀, hρ₀, C_ψ / c_Δ, div_pos hC_ψ hc_Δ, fun ρ hρ_off hρ_norm x hx ↦ ?_⟩
  exact weylPhi_bound_left_of_charDelta_lower L hc_Δ hC_ψ.le (by linarith) hx
    (hpsi ρ x hx) (hΔ ρ hρ_off hρ_norm)

/-- Eq. (2.7) off-spectrum bound on `Φ'(x, ρ²)` on `[0, b]`:
`‖L.weylPhiDerivLeft (ρ ^ 2) x‖ ≤ C / ‖expGrowthE L.a₁ ρ x‖` for `ρ ∈ offSpectrumGDelta L δ`. -/
theorem weylPhiDeriv_expGrowth_bound_left (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc 0 L.b, ‖L.weylPhiDerivLeft (ρ ^ 2) x‖ ≤ C / ‖expGrowthE L.a₁ ρ x‖ := by
  obtain ⟨ρ₀, hρ₀, c_Δ, hc_Δ, hΔ⟩ := charDelta_lower_bound_on_offSpectrumGDelta L F hδ
  obtain ⟨C_ψ', hC_ψ', hpsi'⟩ := psiDeriv_expGrowth_bound_left L F
  refine ⟨ρ₀, hρ₀, C_ψ' / c_Δ, div_pos hC_ψ' hc_Δ, fun ρ hρ_off hρ_norm x hx ↦ ?_⟩
  have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρ₀ hρ_norm
  exact weylPhiDeriv_bound_left_of_charDelta_lower L hc_Δ hC_ψ'.le (by linarith) hx
    (hpsi' ρ hρ_1 x hx) (hΔ ρ hρ_off hρ_norm)

/-- Eq. (2.7) off-spectrum bound on `Φ(x, ρ²)` on `[b, T]` with the sharp denominator
`‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖`. -/
theorem weylPhi_expGrowth_bound_right (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc L.b L.T,
        ‖L.weylPhiRight (ρ ^ 2) x‖ ≤
          C / (‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖) := by
  obtain ⟨ρ₀, hρ₀, c_Δ, hc_Δ, hΔ⟩ := charDelta_lower_bound_on_offSpectrumGDelta L F hδ
  obtain ⟨C_ψ, hC_ψ, hpsi⟩ := psi_expGrowth_bound_right L F
  refine ⟨ρ₀, hρ₀, C_ψ / c_Δ, div_pos hC_ψ hc_Δ, fun ρ hρ_off hρ_norm x hx ↦ ?_⟩
  exact weylPhi_bound_right_of_charDelta_lower L hc_Δ hC_ψ.le (by linarith) hx
    (hpsi ρ x hx) (hΔ ρ hρ_off hρ_norm)

/-- Eq. (2.7) off-spectrum bound on `Φ'(x, ρ²)` on `[b, T]` with the sharp denominator
`‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖`. -/
theorem weylPhiDeriv_expGrowth_bound_right (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∀ ρ ∈ offSpectrumGDelta L δ, ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc L.b L.T,
        ‖L.weylPhiDerivRight (ρ ^ 2) x‖ ≤
          C / (‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖) := by
  obtain ⟨ρ₀, hρ₀, c_Δ, hc_Δ, hΔ⟩ := charDelta_lower_bound_on_offSpectrumGDelta L F hδ
  obtain ⟨C_ψ', hC_ψ', hpsi'⟩ := psiDeriv_expGrowth_bound_right L F
  refine ⟨ρ₀, hρ₀, C_ψ' / c_Δ, div_pos hC_ψ' hc_Δ, fun ρ hρ_off hρ_norm x hx ↦ ?_⟩
  have hρ_1 : 1 ≤ ‖ρ‖ := le_trans hρ₀ hρ_norm
  exact weylPhiDeriv_bound_right_of_charDelta_lower L hc_Δ hC_ψ'.le (by linarith) hx
    (hpsi' ρ hρ_1 x hx) (hΔ ρ hρ_off hρ_norm)

private lemma jump_comb_diff_norm_le (a ω₁ ω₂ ω₃ ω₄ scale scale' z₁ z₂ w₁ w₂
    η₁₁ η₁₂ η₂₁ η₂₂ : ℂ) {M_ω C₁ s E_out E_in : ℝ}
    (hM_ω : 0 ≤ M_ω) (hC₁ : 0 ≤ C₁) (hs : 0 ≤ s) (hE_out : 0 ≤ E_out)
    (hω₁ : ‖ω₁‖ ≤ M_ω) (hω₂ : ‖ω₂‖ ≤ M_ω) (hω₃ : ‖ω₃‖ ≤ M_ω) (hω₄ : ‖ω₄‖ ≤ M_ω)
    (hη₁₁ : ‖η₁₁‖ ≤ C₁) (hη₁₂ : ‖η₁₂‖ ≤ C₁) (hη₂₁ : ‖η₂₁‖ ≤ C₁) (hη₂₂ : ‖η₂₂‖ ≤ C₁)
    (hsc : ‖scale‖ ≤ s) (hsc' : ‖scale'‖ ≤ s)
    (hz₁ : ‖z₁‖ ≤ E_out) (hz₂ : ‖z₂‖ ≤ E_out)
    (hw₁ : ‖w₁‖ ≤ E_in) (hw₂ : ‖w₂‖ ≤ E_in) :
    ‖(4 * a)⁻¹ *
      ((ω₁ * z₁ * η₁₁ + ω₂ * z₂ * η₁₂) * scale * w₁ +
       (ω₃ * z₁ * η₂₁ + ω₄ * z₂ * η₂₂) * scale' * w₂)‖ ≤
      ((M_ω * C₁) / ‖a‖) * s * E_out * E_in := by
  have hbnd1 : ‖ω₁ * z₁ * η₁₁ + ω₂ * z₂ * η₁₂‖ ≤ 2 * M_ω * C₁ * E_out := by
    calc
      ‖ω₁ * z₁ * η₁₁ + ω₂ * z₂ * η₁₂‖
          ≤ ‖ω₁ * z₁ * η₁₁‖ + ‖ω₂ * z₂ * η₁₂‖ := norm_add_le _ _
      _ = ‖ω₁‖ * ‖z₁‖ * ‖η₁₁‖ + ‖ω₂‖ * ‖z₂‖ * ‖η₁₂‖ := by simp only [norm_mul]
      _ ≤ M_ω * E_out * C₁ + M_ω * E_out * C₁ := by gcongr
      _ = 2 * M_ω * C₁ * E_out := by ring
  have hbnd2 : ‖ω₃ * z₁ * η₂₁ + ω₄ * z₂ * η₂₂‖ ≤ 2 * M_ω * C₁ * E_out := by
    calc
      ‖ω₃ * z₁ * η₂₁ + ω₄ * z₂ * η₂₂‖
          ≤ ‖ω₃ * z₁ * η₂₁‖ + ‖ω₄ * z₂ * η₂₂‖ := norm_add_le _ _
      _ = ‖ω₃‖ * ‖z₁‖ * ‖η₂₁‖ + ‖ω₄‖ * ‖z₂‖ * ‖η₂₂‖ := by simp only [norm_mul]
      _ ≤ M_ω * E_out * C₁ + M_ω * E_out * C₁ := by gcongr
      _ = 2 * M_ω * C₁ * E_out := by ring
  have h4a : ‖(4 * a)⁻¹‖ = (4 * ‖a‖)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat]
  rw [norm_mul, h4a]
  calc
    (4 * ‖a‖)⁻¹ * ‖_‖
        ≤ (4 * ‖a‖)⁻¹ *
            ((2 * M_ω * C₁ * E_out) * s * E_in + (2 * M_ω * C₁ * E_out) * s * E_in) := by
          gcongr
          calc
            ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
            _ = ‖ω₁ * z₁ * η₁₁ + ω₂ * z₂ * η₁₂‖ * ‖scale‖ * ‖w₁‖ +
                ‖ω₃ * z₁ * η₂₁ + ω₄ * z₂ * η₂₂‖ * ‖scale'‖ * ‖w₂‖ := by
              simp only [norm_mul]
            _ ≤ (2 * M_ω * C₁ * E_out) * s * E_in + (2 * M_ω * C₁ * E_out) * s * E_in := by
              gcongr
    _ = ((M_ω * C₁) / ‖a‖) * s * E_out * E_in := by ring

private lemma charDelta_sub_bound_of_eq_weights (L L' : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL L']
    (F : HasBirkhoffSectorFSS L) (F' : HasBirkhoffSectorFSS L')
    (hT : L.T = L'.T) (hb : L.b = L'.b)
    (ha₁ : L.a₁ = L'.a₁) (ha₂ : L.a₂ = L'.a₂) (hd₁ : L.d₁ = L'.d₁) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ →
      ‖L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)‖ ≤
        C * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, hΔ₁⟩ := charDelta_asymptotics L F
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, hΔ₂⟩ := charDelta_asymptotics L' F'
  have hlead_eq : ∀ ρ : ℂ, charDeltaLead L ρ = charDeltaLead L' ρ := by
    intro ρ
    simp only [charDeltaLead_def, L.omegaPlusL_apply, L'.omegaPlusL_apply,
      L.omegaMinusL_apply, L'.omegaMinusL_apply, L.l₁_def, L'.l₁_def, L.l₂_def, L'.l₂_def,
      hT, hb, ha₁, ha₂, hd₁]
  have hl₁_eq : L.l₁ = L'.l₁ := by rw [L.l₁_def, L'.l₁_def, hb]
  have hl₂_eq : L.l₂ = L'.l₂ := by rw [L.l₂_def, L'.l₂_def, hT, hb]
  refine ⟨max ρ₁ ρ₂, le_trans hρ₁ (le_max_left _ _), C₁ + C₂, add_nonneg hC₁ hC₂,
    fun ρ hρ ↦ ?_⟩
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by linarith [le_max_left ρ₁ ρ₂]) hρ
  have h1 := hΔ₁ ρ ((le_max_left _ _).trans hρ)
  have h2 := hΔ₂ ρ ((le_max_right _ _).trans hρ)
  rw [← hlead_eq ρ, ← ha₁, ← ha₂, ← hl₁_eq, ← hl₂_eq] at h2
  have h1' : ‖L.charDelta (ρ ^ 2) - charDeltaLead L ρ‖ ≤
      C₁ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
    calc
      ‖L.charDelta (ρ ^ 2) - charDeltaLead L ρ‖
          ≤ (C₁ / ‖ρ‖) * (‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) := h1
      _ = C₁ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
          field_simp [hρ_pos.ne']
  have h2' : ‖L'.charDelta (ρ ^ 2) - charDeltaLead L ρ‖ ≤
      C₂ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
    calc
      ‖L'.charDelta (ρ ^ 2) - charDeltaLead L ρ‖
          ≤ (C₂ / ‖ρ‖) * (‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) := h2
      _ = C₂ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
          field_simp [hρ_pos.ne']
  calc
    ‖L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)‖
        = ‖(L'.charDelta (ρ ^ 2) - charDeltaLead L ρ) -
            (L.charDelta (ρ ^ 2) - charDeltaLead L ρ)‖ := by congr 1; ring
    _ ≤ ‖L'.charDelta (ρ ^ 2) - charDeltaLead L ρ‖ +
          ‖L.charDelta (ρ ^ 2) - charDeltaLead L ρ‖ := norm_sub_le _ _
    _ ≤ C₂ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ +
          C₁ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := add_le_add h2' h1'
    _ = (C₁ + C₂) * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by ring

private lemma phiDeriv_sub_bound_left_of_eq_weights (L L' : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL L']
    (F : HasBirkhoffSectorFSS L) (F' : HasBirkhoffSectorFSS L')
    (hb : L.b = L'.b) (ha₁ : L.a₁ = L'.a₁) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ → ∀ x ∈ Icc 0 L.b,
      ‖L'.phiDerivLeft (ρ ^ 2) x - L.phiDerivLeft (ρ ^ 2) x‖ ≤
        C * ‖expGrowthE L.a₁ ρ x‖ := by
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, hasymp₁⟩ := phi_asymptotics_left L F
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, hasymp₂⟩ := phi_asymptotics_left L' F'
  refine ⟨max ρ₁ ρ₂, le_trans hρ₁ (le_max_left _ _), ‖L.a₁‖ * (C₁ + C₂), by positivity,
    fun ρ hρ x hx ↦ ?_⟩
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by linarith [le_max_left ρ₁ ρ₂]) hρ
  obtain ⟨_, _, δ₁, δ₂, _, _, hδ₁, hδ₂, _, hphi₁⟩ := hasymp₁ ρ ((le_max_left _ _).trans hρ) x hx
  obtain ⟨_, _, δ'₁, δ'₂, _, _, hδ'₁, hδ'₂, _, hphi₂⟩ :=
    hasymp₂ ρ ((le_max_right _ _).trans hρ) x (hb ▸ hx)
  rw [← ha₁] at hphi₂
  have hdiff : L'.phiDerivLeft (ρ ^ 2) x - L.phiDerivLeft (ρ ^ 2) x = (1 / 2 : ℂ) *
      ((Complex.I * ρ * L.a₁) * Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ)) * (δ'₁ - δ₁) +
       (-Complex.I * ρ * L.a₁) * Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ)) * (δ'₂ - δ₂)) := by
    rw [hphi₂, hphi₁]; ring
  obtain ⟨hp, hn⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₁ ρ hx.1
  have hIpa : ‖Complex.I * ρ * L.a₁‖ = ‖ρ‖ * ‖L.a₁‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hnIpa : ‖-Complex.I * ρ * L.a₁‖ = ‖ρ‖ * ‖L.a₁‖ := by
    rw [show -Complex.I * ρ * L.a₁ = -(Complex.I * ρ * L.a₁) by ring, norm_neg, hIpa]
  have hd1 : ‖δ'₁ - δ₁‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc
      ‖δ'₁ - δ₁‖ ≤ ‖δ'₁‖ + ‖δ₁‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₁ hδ₁
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  have hd2 : ‖δ'₂ - δ₂‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc
      ‖δ'₂ - δ₂‖ ≤ ‖δ'₂‖ + ‖δ₂‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₂ hδ₂
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  rw [hdiff, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  calc
    (1 / 2) * ‖_‖
        ≤ (1 / 2) * (‖ρ‖ * ‖L.a₁‖ * ‖expGrowthE L.a₁ ρ x‖ * ((C₁ + C₂) / ‖ρ‖) +
            ‖ρ‖ * ‖L.a₁‖ * ‖expGrowthE L.a₁ ρ x‖ * ((C₁ + C₂) / ‖ρ‖)) := by
          gcongr
          calc
            ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
            _ = ‖Complex.I * ρ * L.a₁‖ *
                  ‖Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ))‖ * ‖δ'₁ - δ₁‖ +
                ‖-Complex.I * ρ * L.a₁‖ *
                  ‖Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ))‖ * ‖δ'₂ - δ₂‖ := by
              simp only [norm_mul]
            _ ≤ ‖ρ‖ * ‖L.a₁‖ * ‖expGrowthE L.a₁ ρ x‖ * ((C₁ + C₂) / ‖ρ‖) +
                ‖ρ‖ * ‖L.a₁‖ * ‖expGrowthE L.a₁ ρ x‖ * ((C₁ + C₂) / ‖ρ‖) := by
              rw [hIpa, hnIpa]; gcongr
    _ = ‖L.a₁‖ * (C₁ + C₂) * ‖expGrowthE L.a₁ ρ x‖ := by
          field_simp [hρ_pos.ne']; ring

private lemma phiDeriv_sub_bound_right_of_eq_weights (L L' : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL L']
    (F : HasBirkhoffSectorFSS L) (F' : HasBirkhoffSectorFSS L')
    (hT : L.T = L'.T) (hb : L.b = L'.b)
    (ha₁ : L.a₁ = L'.a₁) (ha₂ : L.a₂ = L'.a₂) (hd₁ : L.d₁ = L'.d₁) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ → ∀ x ∈ Icc L.b L.T,
      ‖L'.phiDerivRight (ρ ^ 2) x - L.phiDerivRight (ρ ^ 2) x‖ ≤
        C * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖ := by
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, hasymp₁⟩ := phi_asymptotics_right L F
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, hasymp₂⟩ := phi_asymptotics_right L' F'
  set M_ω : ℝ := ‖L.omegaPlusL‖ + ‖L.omegaMinusL‖
  refine ⟨max ρ₁ ρ₂, le_trans hρ₁ (le_max_left _ _), M_ω * (C₁ + C₂), by positivity,
    fun ρ hρ x hx ↦ ?_⟩
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by linarith [le_max_left ρ₁ ρ₂]) hρ
  obtain ⟨_, _, _, _, δ₁₁, δ₁₂, δ₂₁, δ₂₂,
      _, _, _, _, hδ₁₁, hδ₁₂, hδ₂₁, hδ₂₂, _, hphi₁⟩ := hasymp₁ ρ ((le_max_left _ _).trans hρ) x hx
  have hx' : x ∈ Icc L'.b L'.T := by rwa [← hb, ← hT]
  obtain ⟨_, _, _, _, δ'₁₁, δ'₁₂, δ'₂₁, δ'₂₂,
      _, _, _, _, hδ'₁₁, hδ'₁₂, hδ'₂₁, hδ'₂₂, _, hphi₂⟩ :=
    hasymp₂ ρ ((le_max_right _ _).trans hρ) x hx'
  have hωp : L'.omegaPlusL = L.omegaPlusL := by
    simp only [L.omegaPlusL_apply, L'.omegaPlusL_apply, ha₁, ha₂, hd₁]
  have hωm : L'.omegaMinusL = L.omegaMinusL := by
    simp only [L.omegaMinusL_apply, L'.omegaMinusL_apply, ha₁, ha₂, hd₁]
  have hl₁ : L'.l₁ = L.l₁ := by rw [L.l₁_def, L'.l₁_def, hb]
  rw [hωp, hωm, hl₁, ← ha₁, ← ha₂, ← hb] at hphi₂
  have hdiff : L'.phiDerivRight (ρ ^ 2) x - L.phiDerivRight (ρ ^ 2) x = (4 * L.a₂)⁻¹ *
      ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (δ'₁₁ - δ₁₁) +
        L.omegaMinusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (δ'₁₂ - δ₁₂)) *
          (Complex.I * ρ * L.a₂) * Complex.exp (Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ)) +
       (L.omegaMinusL * Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (δ'₂₁ - δ₂₁) +
        L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)) * (δ'₂₂ - δ₂₂)) *
          (-Complex.I * ρ * L.a₂) *
          Complex.exp (-Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ))) := by
    rw [hphi₂, hphi₁]; ring
  obtain ⟨hp1, hn1⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₁ ρ L.hl₁_pos.le
  obtain ⟨hp2, hn2⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₂ ρ (sub_nonneg.mpr hx.1)
  have hIpa : ‖Complex.I * ρ * L.a₂‖ = ‖ρ‖ * ‖L.a₂‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hnIpa : ‖-Complex.I * ρ * L.a₂‖ = ‖ρ‖ * ‖L.a₂‖ := by
    rw [show -Complex.I * ρ * L.a₂ = -(Complex.I * ρ * L.a₂) by ring, norm_neg, hIpa]
  have hd11 : ‖δ'₁₁ - δ₁₁‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc ‖δ'₁₁ - δ₁₁‖ ≤ ‖δ'₁₁‖ + ‖δ₁₁‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₁₁ hδ₁₁
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  have hd12 : ‖δ'₁₂ - δ₁₂‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc ‖δ'₁₂ - δ₁₂‖ ≤ ‖δ'₁₂‖ + ‖δ₁₂‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₁₂ hδ₁₂
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  have hd21 : ‖δ'₂₁ - δ₂₁‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc ‖δ'₂₁ - δ₂₁‖ ≤ ‖δ'₂₁‖ + ‖δ₂₁‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₂₁ hδ₂₁
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  have hd22 : ‖δ'₂₂ - δ₂₂‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc ‖δ'₂₂ - δ₂₂‖ ≤ ‖δ'₂₂‖ + ‖δ₂₂‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₂₂ hδ₂₂
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  rw [hdiff]
  have hjb := jump_comb_diff_norm_le L.a₂ L.omegaPlusL L.omegaMinusL L.omegaMinusL L.omegaPlusL
    (Complex.I * ρ * L.a₂) (-Complex.I * ρ * L.a₂)
    (Complex.exp (Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)))
    (Complex.exp (-Complex.I * ρ * L.a₁ * (L.l₁ : ℂ)))
    (Complex.exp (Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ)))
    (Complex.exp (-Complex.I * ρ * L.a₂ * ((x - L.b : ℝ) : ℂ)))
    (δ'₁₁ - δ₁₁) (δ'₁₂ - δ₁₂) (δ'₂₁ - δ₂₁) (δ'₂₂ - δ₂₂)
    (by positivity) (by positivity) (by positivity) (norm_nonneg _)
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
    hd11 hd12 hd21 hd22 hIpa.le hnIpa.le hp1 hn1 hp2 hn2
  have hre : ((M_ω * ((C₁ + C₂) / ‖ρ‖)) / ‖L.a₂‖) * (‖ρ‖ * ‖L.a₂‖) *
      ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖ =
      M_ω * (C₁ + C₂) * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖ := by
    field_simp [hρ_pos.ne', L.ha₂_ne]
  rwa [hre] at hjb

private lemma psiDeriv_sub_bound_left_of_eq_weights (L L' : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL L']
    (F : HasBirkhoffSectorFSS L) (F' : HasBirkhoffSectorFSS L')
    (hT : L.T = L'.T) (hb : L.b = L'.b)
    (ha₁ : L.a₁ = L'.a₁) (ha₂ : L.a₂ = L'.a₂) (hd₁ : L.d₁ = L'.d₁) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ → ∀ x ∈ Icc 0 L.b,
      ‖L'.psiDerivLeft (ρ ^ 2) x - L.psiDerivLeft (ρ ^ 2) x‖ ≤
        C * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖ := by
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, hasymp₁⟩ := psi_asymptotics_left L F
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, hasymp₂⟩ := psi_asymptotics_left L' F'
  let M_ω : ℝ := ‖L.omegaPlusL‖ + ‖L.omegaMinusL‖
  refine ⟨max ρ₁ ρ₂, le_trans hρ₁ (le_max_left _ _), M_ω * (C₁ + C₂), by positivity,
    fun ρ hρ x hx ↦ ?_⟩
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by linarith [le_max_left ρ₁ ρ₂]) hρ
  obtain ⟨_, _, _, _, δ₁₁, δ₁₂, δ₂₁, δ₂₂,
      _, _, _, _, hδ₁₁, hδ₁₂, hδ₂₁, hδ₂₂, _, hpsi₁⟩ := hasymp₁ ρ ((le_max_left _ _).trans hρ) x hx
  have hx' : x ∈ Icc 0 L'.b := by rwa [← hb]
  obtain ⟨_, _, _, _, δ'₁₁, δ'₁₂, δ'₂₁, δ'₂₂,
      _, _, _, _, hδ'₁₁, hδ'₁₂, hδ'₂₁, hδ'₂₂, _, hpsi₂⟩ :=
    hasymp₂ ρ ((le_max_right _ _).trans hρ) x hx'
  have hωp : L'.omegaPlusL = L.omegaPlusL := by
    simp only [L.omegaPlusL_apply, L'.omegaPlusL_apply, ha₁, ha₂, hd₁]
  have hωm : L'.omegaMinusL = L.omegaMinusL := by
    simp only [L.omegaMinusL_apply, L'.omegaMinusL_apply, ha₁, ha₂, hd₁]
  have hl₂ : L'.l₂ = L.l₂ := by rw [L.l₂_def, L'.l₂_def, hT, hb]
  rw [hωp, hωm, hl₂, ← ha₁, ← ha₂, ← hb] at hpsi₂
  have hdiff : L'.psiDerivLeft (ρ ^ 2) x - L.psiDerivLeft (ρ ^ 2) x = (4 * L.a₁)⁻¹ *
      ((L.omegaPlusL * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (δ'₁₁ - δ₁₁) +
        (-L.omegaMinusL) * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (δ'₁₂ - δ₁₂)) *
          (-Complex.I * ρ * L.a₁) * Complex.exp (Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)) +
       ((-L.omegaMinusL) * Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (δ'₂₁ - δ₂₁) +
        L.omegaPlusL * Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)) * (δ'₂₂ - δ₂₂)) *
          (Complex.I * ρ * L.a₁) *
          Complex.exp (-Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ))) := by
    rw [hpsi₂, hpsi₁]; ring
  obtain ⟨hp2, hn2⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₂ ρ L.hl₂_pos.le
  obtain ⟨hp1, hn1⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₁ ρ (sub_nonneg.mpr hx.2)
  have hIpa : ‖Complex.I * ρ * L.a₁‖ = ‖ρ‖ * ‖L.a₁‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hnIpa : ‖-Complex.I * ρ * L.a₁‖ = ‖ρ‖ * ‖L.a₁‖ := by
    rw [show -Complex.I * ρ * L.a₁ = -(Complex.I * ρ * L.a₁) by ring, norm_neg, hIpa]
  have hd11 : ‖δ'₁₁ - δ₁₁‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc ‖δ'₁₁ - δ₁₁‖ ≤ ‖δ'₁₁‖ + ‖δ₁₁‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₁₁ hδ₁₁
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  have hd12 : ‖δ'₁₂ - δ₁₂‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc ‖δ'₁₂ - δ₁₂‖ ≤ ‖δ'₁₂‖ + ‖δ₁₂‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₁₂ hδ₁₂
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  have hd21 : ‖δ'₂₁ - δ₂₁‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc ‖δ'₂₁ - δ₂₁‖ ≤ ‖δ'₂₁‖ + ‖δ₂₁‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₂₁ hδ₂₁
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  have hd22 : ‖δ'₂₂ - δ₂₂‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc ‖δ'₂₂ - δ₂₂‖ ≤ ‖δ'₂₂‖ + ‖δ₂₂‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₂₂ hδ₂₂
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  rw [hdiff]
  have hjb := jump_comb_diff_norm_le (M_ω := M_ω) L.a₁ L.omegaPlusL (-L.omegaMinusL)
    (-L.omegaMinusL) L.omegaPlusL
    (-Complex.I * ρ * L.a₁) (Complex.I * ρ * L.a₁)
    (Complex.exp (Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)))
    (Complex.exp (-Complex.I * ρ * L.a₂ * (L.l₂ : ℂ)))
    (Complex.exp (Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)))
    (Complex.exp (-Complex.I * ρ * L.a₁ * ((L.b - x : ℝ) : ℂ)))
    (δ'₁₁ - δ₁₁) (δ'₁₂ - δ₁₂) (δ'₂₁ - δ₂₁) (δ'₂₂ - δ₂₂)
    (by positivity) (by positivity) (by positivity) (norm_nonneg _)
    (le_add_of_nonneg_right (norm_nonneg _))
    (by rw [norm_neg]; exact le_add_of_nonneg_left (norm_nonneg _))
    (by rw [norm_neg]; exact le_add_of_nonneg_left (norm_nonneg _))
    (le_add_of_nonneg_right (norm_nonneg _))
    hd11 hd12 hd21 hd22 hnIpa.le hIpa.le hp2 hn2 hp1 hn1
  have hre : ((M_ω * ((C₁ + C₂) / ‖ρ‖)) / ‖L.a₁‖) * (‖ρ‖ * ‖L.a₁‖) *
      ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖ =
      M_ω * (C₁ + C₂) * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖ := by
    field_simp [hρ_pos.ne', L.ha₁_ne]
  rwa [hre] at hjb

private lemma psiDeriv_sub_bound_right_of_eq_weights (L L' : JumpSturmLiouville)
    [IsRegularJumpSL L] [IsRegularJumpSL L']
    (F : HasBirkhoffSectorFSS L) (F' : HasBirkhoffSectorFSS L')
    (hT : L.T = L'.T) (hb : L.b = L'.b) (ha₂ : L.a₂ = L'.a₂) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ → ∀ x ∈ Icc L.b L.T,
      ‖L'.psiDerivRight (ρ ^ 2) x - L.psiDerivRight (ρ ^ 2) x‖ ≤
        C * ‖expGrowthE L.a₂ ρ (L.T - x)‖ := by
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, hasymp₁⟩ := psi_asymptotics_right L F
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, hasymp₂⟩ := psi_asymptotics_right L' F'
  refine ⟨max ρ₁ ρ₂, le_trans hρ₁ (le_max_left _ _), ‖L.a₂‖ * (C₁ + C₂), by positivity,
    fun ρ hρ x hx ↦ ?_⟩
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by linarith [le_max_left ρ₁ ρ₂]) hρ
  obtain ⟨_, _, δ₁, δ₂, _, _, hδ₁, hδ₂, _, hpsi₁⟩ := hasymp₁ ρ ((le_max_left _ _).trans hρ) x hx
  have hx' : x ∈ Icc L'.b L'.T := by rwa [← hb, ← hT]
  obtain ⟨_, _, δ'₁, δ'₂, _, _, hδ'₁, hδ'₂, _, hpsi₂⟩ :=
    hasymp₂ ρ ((le_max_right _ _).trans hρ) x hx'
  rw [← hT, ← ha₂] at hpsi₂
  have hdiff : L'.psiDerivRight (ρ ^ 2) x - L.psiDerivRight (ρ ^ 2) x = (1 / 2 : ℂ) *
      ((-Complex.I * ρ * L.a₂) *
          Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (δ'₁ - δ₁) +
       (Complex.I * ρ * L.a₂) *
          Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (δ'₂ - δ₂)) := by
    rw [hpsi₂, hpsi₁]; ring
  obtain ⟨hp, hn⟩ := norm_cexp_I_mul_le_norm_expGrowthE L.a₂ ρ (sub_nonneg.mpr hx.2)
  have hIpa : ‖Complex.I * ρ * L.a₂‖ = ‖ρ‖ * ‖L.a₂‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hnIpa : ‖-Complex.I * ρ * L.a₂‖ = ‖ρ‖ * ‖L.a₂‖ := by
    rw [show -Complex.I * ρ * L.a₂ = -(Complex.I * ρ * L.a₂) by ring, norm_neg, hIpa]
  have hd1 : ‖δ'₁ - δ₁‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc ‖δ'₁ - δ₁‖ ≤ ‖δ'₁‖ + ‖δ₁‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₁ hδ₁
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  have hd2 : ‖δ'₂ - δ₂‖ ≤ (C₁ + C₂) / ‖ρ‖ := by
    calc ‖δ'₂ - δ₂‖ ≤ ‖δ'₂‖ + ‖δ₂‖ := norm_sub_le _ _
      _ ≤ C₂ / ‖ρ‖ + C₁ / ‖ρ‖ := add_le_add hδ'₂ hδ₂
      _ = (C₁ + C₂) / ‖ρ‖ := by ring
  rw [hdiff, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  calc
    (1 / 2) * ‖_‖
        ≤ (1 / 2) * (‖ρ‖ * ‖L.a₂‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖ * ((C₁ + C₂) / ‖ρ‖) +
            ‖ρ‖ * ‖L.a₂‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖ * ((C₁ + C₂) / ‖ρ‖)) := by
          gcongr
          calc
            ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
            _ = ‖-Complex.I * ρ * L.a₂‖ *
                  ‖Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ))‖ * ‖δ'₁ - δ₁‖ +
                ‖Complex.I * ρ * L.a₂‖ *
                  ‖Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ))‖ * ‖δ'₂ - δ₂‖ := by
              simp only [norm_mul]
            _ ≤ ‖ρ‖ * ‖L.a₂‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖ * ((C₁ + C₂) / ‖ρ‖) +
                ‖ρ‖ * ‖L.a₂‖ * ‖expGrowthE L.a₂ ρ (L.T - x)‖ * ((C₁ + C₂) / ‖ρ‖) := by
              rw [hnIpa, hIpa]; gcongr
    _ = ‖L.a₂‖ * (C₁ + C₂) * ‖expGrowthE L.a₂ ρ (L.T - x)‖ := by
          field_simp [hρ_pos.ne']; ring

/-- Eq. (3.3) cancellation asymptotics on `[0, b]`: for two regular operators `L, L'` sharing
`(T, b, a₁, a₂, d₁)`, on `offSpectrumGDelta L δ ∩ offSpectrumGDelta L' δ` for `ρ₀ ≤ ‖ρ‖`,
both `P₀(x, ρ²) = Φ(x, ρ²) φ̃(x, ρ²) - φ(x, ρ²) Φ̃(x, ρ²)` and
`P₁(x, ρ²) - 1 = φ(x, ρ²) Φ̃'(x, ρ²) - Φ(x, ρ²) φ̃'(x, ρ²) - 1` satisfy `≤ C / ‖ρ‖`. -/
theorem phi_psiDeriv_sub_psi_phiDeriv_left_asymptotics
    (L L' : JumpSturmLiouville) [IsRegularJumpSL L] [IsRegularJumpSL L']
    (F : HasBirkhoffSectorFSS L) (F' : HasBirkhoffSectorFSS L')
    (hT : L.T = L'.T) (hb : L.b = L'.b)
    (ha₁ : L.a₁ = L'.a₁) (ha₂ : L.a₂ = L'.a₂) (hd₁ : L.d₁ = L'.d₁)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ),
      ∀ ρ ∈ offSpectrumGDelta L δ ∩ offSpectrumGDelta L' δ, ρ₀ ≤ ‖ρ‖ →
        ∀ x ∈ Icc 0 L.b,
          ‖L.weylPhiLeft (ρ ^ 2) x * L'.phiLeft (ρ ^ 2) x -
              L.phiLeft (ρ ^ 2) x * L'.weylPhiLeft (ρ ^ 2) x‖ ≤ C / ‖ρ‖ ∧
          ‖L.phiLeft (ρ ^ 2) x * L'.weylPhiDerivLeft (ρ ^ 2) x -
              L.weylPhiLeft (ρ ^ 2) x * L'.phiDerivLeft (ρ ^ 2) x - 1‖ ≤ C / ‖ρ‖ := by
  obtain ⟨C_φ, hC_φ, hφ⟩ := phi_expGrowth_bound_left L F
  obtain ⟨C_φ', hC_φ', hφ'⟩ := phi_expGrowth_bound_left L' F'
  obtain ⟨ρ₁, hρ₁, C_Φ, hC_Φ, hΦ⟩ := weylPhi_expGrowth_bound_left L F hδ
  obtain ⟨ρ₂, hρ₂, C_Φ', hC_Φ', hΦ'⟩ := weylPhi_expGrowth_bound_left L' F' hδ
  obtain ⟨ρ₃, hρ₃, C_dΦ, hC_dΦ, hdΦ⟩ := weylPhiDeriv_expGrowth_bound_left L F hδ
  obtain ⟨ρ₄, hρ₄, c_Δ', hc_Δ', hΔ'⟩ := charDelta_lower_bound_on_offSpectrumGDelta L' F' hδ
  obtain ⟨ρ₅, hρ₅, C_Δsub, hC_Δsub, hΔsub⟩ :=
    charDelta_sub_bound_of_eq_weights L L' F F' hT hb ha₁ ha₂ hd₁
  obtain ⟨ρ₆, hρ₆, C_dφ, hC_dφ, hdφ⟩ := phiDeriv_sub_bound_left_of_eq_weights L L' F F' hb ha₁
  obtain ⟨ρ₇, hρ₇, C_dψ, hC_dψ, hdψ⟩ :=
    psiDeriv_sub_bound_left_of_eq_weights L L' F F' hT hb ha₁ ha₂ hd₁
  set C₀ : ℝ := C_Φ * C_φ' + C_φ * C_Φ'
  set C_Φdiff : ℝ := C_dψ / c_Δ' + C_dΦ * (C_Δsub / c_Δ')
  set C₁ : ℝ := C_φ * C_Φdiff + C_Φ * C_dφ
  set C : ℝ := max (max C₀ C₁) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ρ₀ : ℝ := max (max (max ρ₁ ρ₂) (max ρ₃ ρ₄)) (max (max ρ₅ ρ₆) ρ₇)
  have hρ₀ : 1 ≤ ρ₀ := le_trans hρ₁ ((le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _)))
  refine ⟨ρ₀, hρ₀, C, hC, fun ρ ⟨hρ_off, hρ_off'⟩ hρ_norm x hx ↦ ?_⟩
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by linarith) hρ_norm
  have h1 : ρ₁ ≤ ‖ρ‖ := ((le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _))).trans hρ_norm
  have h2 : ρ₂ ≤ ‖ρ‖ := ((le_max_right _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _))).trans hρ_norm
  have h3 : ρ₃ ≤ ‖ρ‖ := ((le_max_left _ _).trans ((le_max_right _ _).trans
    (le_max_left _ _))).trans hρ_norm
  have h4 : ρ₄ ≤ ‖ρ‖ := ((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_left _ _))).trans hρ_norm
  have h5 : ρ₅ ≤ ‖ρ‖ := ((le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_right _ _))).trans hρ_norm
  have h6 : ρ₆ ≤ ‖ρ‖ := ((le_max_right _ _).trans ((le_max_left _ _).trans
    (le_max_right _ _))).trans hρ_norm
  have h7 : ρ₇ ≤ ‖ρ‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ_norm
  have hx' : x ∈ Icc 0 L'.b := by rwa [← hb]
  have hEx : 0 < ‖expGrowthE L.a₁ ρ x‖ := norm_expGrowthE_pos _ _ _
  have hE1 : 0 < ‖expGrowthE L.a₁ ρ L.l₁‖ := norm_expGrowthE_pos _ _ _
  have hE2 : 0 < ‖expGrowthE L.a₂ ρ L.l₂‖ := norm_expGrowthE_pos _ _ _
  have hP0 : ‖L.weylPhiLeft (ρ ^ 2) x * L'.phiLeft (ρ ^ 2) x -
      L.phiLeft (ρ ^ 2) x * L'.weylPhiLeft (ρ ^ 2) x‖ ≤ C / ‖ρ‖ := by
    have b1 := hΦ ρ hρ_off h1 x hx
    have b2 := hφ' ρ x hx'
    have b3 := hφ ρ x hx
    have b4 := hΦ' ρ hρ_off' h2 x hx'
    rw [← ha₁] at b2 b4
    calc
      ‖_‖ ≤ ‖L.weylPhiLeft (ρ ^ 2) x‖ * ‖L'.phiLeft (ρ ^ 2) x‖ +
            ‖L.phiLeft (ρ ^ 2) x‖ * ‖L'.weylPhiLeft (ρ ^ 2) x‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
      _ ≤ (C_Φ / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖)) * (C_φ' * ‖expGrowthE L.a₁ ρ x‖) +
            (C_φ * ‖expGrowthE L.a₁ ρ x‖) * (C_Φ' / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖)) := by gcongr
      _ = C₀ / ‖ρ‖ := by dsimp only [C₀]; field_simp [hρ_pos.ne', hEx.ne']
      _ ≤ C / ‖ρ‖ := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  have hΔ_ne : L.charDelta (ρ ^ 2) ≠ 0 :=
    charDelta_ne_zero_of_mem_offSpectrumGDelta hδ hρ_off
  have hΔ'_ne : L'.charDelta (ρ ^ 2) ≠ 0 :=
    charDelta_ne_zero_of_mem_offSpectrumGDelta hδ hρ_off'
  have hΔ'_low := hΔ' ρ hρ_off' h4
  have hl₁_eq : L.l₁ = L'.l₁ := by rw [L.l₁_def, L'.l₁_def, hb]
  have hl₂_eq : L.l₂ = L'.l₂ := by rw [L.l₂_def, L'.l₂_def, hT, hb]
  rw [← ha₁, ← ha₂, ← hl₁_eq, ← hl₂_eq] at hΔ'_low
  have hΦ'_diff : ‖L'.weylPhiDerivLeft (ρ ^ 2) x - L.weylPhiDerivLeft (ρ ^ 2) x‖ ≤
      C_Φdiff / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) := by
    have heq : L'.weylPhiDerivLeft (ρ ^ 2) x - L.weylPhiDerivLeft (ρ ^ 2) x =
        (L'.psiDerivLeft (ρ ^ 2) x - L.psiDerivLeft (ρ ^ 2) x) / L'.charDelta (ρ ^ 2) -
        L.weylPhiDerivLeft (ρ ^ 2) x *
          ((L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)) / L'.charDelta (ρ ^ 2)) := by
      rw [(L.weylPhi_eq_psi_div hΔ_ne).1 x hx |>.2,
        (L'.weylPhi_eq_psi_div hΔ'_ne).1 x hx' |>.2]
      field_simp [hΔ_ne, hΔ'_ne]
      ring
    have hden_pos : 0 < c_Δ' * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
      positivity
    have ht1 : ‖(L'.psiDerivLeft (ρ ^ 2) x - L.psiDerivLeft (ρ ^ 2) x) / L'.charDelta (ρ ^ 2)‖ ≤
        (C_dψ / c_Δ') / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) := by
      rw [norm_div]
      have hdivE : ‖expGrowthE L.a₁ ρ (L.b - x)‖ / ‖expGrowthE L.a₁ ρ L.l₁‖ =
          (‖expGrowthE L.a₁ ρ x‖)⁻¹ := by
        have hl₁ : L.l₁ = (L.b - x) + x := by rw [L.l₁_def]; ring
        rw [hl₁]
        exact norm_expGrowthE_div_of_add L.a₁ ρ (L.b - x) x
      calc
        ‖L'.psiDerivLeft (ρ ^ 2) x - L.psiDerivLeft (ρ ^ 2) x‖ / ‖L'.charDelta (ρ ^ 2)‖
            ≤ (C_dψ * ‖expGrowthE L.a₂ ρ L.l₂‖ * ‖expGrowthE L.a₁ ρ (L.b - x)‖) /
                (c_Δ' * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) :=
              div_le_div₀ (by positivity) (hdψ ρ h7 x hx) hden_pos hΔ'_low
        _ = ((C_dψ / c_Δ') / ‖ρ‖) *
              (‖expGrowthE L.a₁ ρ (L.b - x)‖ / ‖expGrowthE L.a₁ ρ L.l₁‖) := by
              field_simp [hc_Δ'.ne', hρ_pos.ne', hE1.ne', hE2.ne']
        _ = (C_dψ / c_Δ') / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) := by
              rw [hdivE]; field_simp [hρ_pos.ne', hEx.ne']
    have ht2 : ‖L.weylPhiDerivLeft (ρ ^ 2) x *
          ((L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)) / L'.charDelta (ρ ^ 2))‖ ≤
        (C_dΦ * (C_Δsub / c_Δ')) / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) := by
      rw [norm_mul, norm_div]
      have hq : ‖L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)‖ / ‖L'.charDelta (ρ ^ 2)‖ ≤
          (C_Δsub / c_Δ') / ‖ρ‖ := by
        calc
          ‖L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)‖ / ‖L'.charDelta (ρ ^ 2)‖
              ≤ (C_Δsub * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) /
                  (c_Δ' * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) :=
                div_le_div₀ (by positivity) (hΔsub ρ h5) hden_pos hΔ'_low
          _ = (C_Δsub / c_Δ') / ‖ρ‖ := by
                field_simp [hc_Δ'.ne', hρ_pos.ne', hE1.ne', hE2.ne']
      calc
        ‖L.weylPhiDerivLeft (ρ ^ 2) x‖ *
            (‖L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)‖ / ‖L'.charDelta (ρ ^ 2)‖)
            ≤ (C_dΦ / ‖expGrowthE L.a₁ ρ x‖) * ((C_Δsub / c_Δ') / ‖ρ‖) :=
              mul_le_mul (hdΦ ρ hρ_off h3 x hx) hq (by positivity) (by positivity)
        _ = (C_dΦ * (C_Δsub / c_Δ')) / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) := by ring
    calc
      ‖L'.weylPhiDerivLeft (ρ ^ 2) x - L.weylPhiDerivLeft (ρ ^ 2) x‖
          ≤ ‖(L'.psiDerivLeft (ρ ^ 2) x - L.psiDerivLeft (ρ ^ 2) x) / L'.charDelta (ρ ^ 2)‖ +
            ‖L.weylPhiDerivLeft (ρ ^ 2) x *
              ((L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)) / L'.charDelta (ρ ^ 2))‖ := by
          rw [heq]; exact norm_sub_le _ _
      _ ≤ (C_dψ / c_Δ') / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) +
            (C_dΦ * (C_Δsub / c_Δ')) / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) := add_le_add ht1 ht2
      _ = C_Φdiff / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖) := by dsimp only [C_Φdiff]; ring
  have hP1 : ‖L.phiLeft (ρ ^ 2) x * L'.weylPhiDerivLeft (ρ ^ 2) x -
      L.weylPhiLeft (ρ ^ 2) x * L'.phiDerivLeft (ρ ^ 2) x - 1‖ ≤ C / ‖ρ‖ := by
    have hwr : L.phiLeft (ρ ^ 2) x * L.weylPhiDerivLeft (ρ ^ 2) x -
        L.phiDerivLeft (ρ ^ 2) x * L.weylPhiLeft (ρ ^ 2) x = 1 := by
      simpa only [wronskian_apply] using L.wronskian_phi_weylPhi_left (ρ ^ 2) hx
    have hid : L.phiLeft (ρ ^ 2) x * L'.weylPhiDerivLeft (ρ ^ 2) x -
        L.weylPhiLeft (ρ ^ 2) x * L'.phiDerivLeft (ρ ^ 2) x - 1 =
        L.phiLeft (ρ ^ 2) x * (L'.weylPhiDerivLeft (ρ ^ 2) x - L.weylPhiDerivLeft (ρ ^ 2) x) -
        L.weylPhiLeft (ρ ^ 2) x * (L'.phiDerivLeft (ρ ^ 2) x - L.phiDerivLeft (ρ ^ 2) x) := by
      rw [← hwr]; ring
    rw [hid]
    calc
      ‖_‖ ≤ ‖L.phiLeft (ρ ^ 2) x‖ *
              ‖L'.weylPhiDerivLeft (ρ ^ 2) x - L.weylPhiDerivLeft (ρ ^ 2) x‖ +
            ‖L.weylPhiLeft (ρ ^ 2) x‖ *
              ‖L'.phiDerivLeft (ρ ^ 2) x - L.phiDerivLeft (ρ ^ 2) x‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
      _ ≤ (C_φ * ‖expGrowthE L.a₁ ρ x‖) * (C_Φdiff / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖)) +
            (C_Φ / (‖ρ‖ * ‖expGrowthE L.a₁ ρ x‖)) * (C_dφ * ‖expGrowthE L.a₁ ρ x‖) :=
          add_le_add
            (mul_le_mul (hφ ρ x hx) hΦ'_diff (norm_nonneg _) (by positivity))
            (mul_le_mul (hΦ ρ hρ_off h1 x hx) (hdφ ρ h6 x hx) (norm_nonneg _) (by positivity))
      _ = C₁ / ‖ρ‖ := by dsimp only [C₁]; field_simp [hρ_pos.ne', hEx.ne']
      _ ≤ C / ‖ρ‖ := by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨hP0, hP1⟩

/-- Eq. (3.3) cancellation asymptotics on `[b, T]`: for two regular operators `L, L'` sharing
`(T, b, a₁, a₂, d₁)`, on `offSpectrumGDelta L δ ∩ offSpectrumGDelta L' δ` for `ρ₀ ≤ ‖ρ‖`,
both `P₀(x, ρ²) = Φ(x, ρ²) φ̃(x, ρ²) - φ(x, ρ²) Φ̃(x, ρ²)` and
`P₁(x, ρ²) - 1 = φ(x, ρ²) Φ̃'(x, ρ²) - Φ(x, ρ²) φ̃'(x, ρ²) - 1` satisfy `≤ C / ‖ρ‖`. -/
theorem phi_psiDeriv_sub_psi_phiDeriv_right_asymptotics
    (L L' : JumpSturmLiouville) [IsRegularJumpSL L] [IsRegularJumpSL L']
    (F : HasBirkhoffSectorFSS L) (F' : HasBirkhoffSectorFSS L')
    (hT : L.T = L'.T) (hb : L.b = L'.b)
    (ha₁ : L.a₁ = L'.a₁) (ha₂ : L.a₂ = L'.a₂) (hd₁ : L.d₁ = L'.d₁)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ),
      ∀ ρ ∈ offSpectrumGDelta L δ ∩ offSpectrumGDelta L' δ, ρ₀ ≤ ‖ρ‖ →
        ∀ x ∈ Icc L.b L.T,
          ‖L.weylPhiRight (ρ ^ 2) x * L'.phiRight (ρ ^ 2) x -
              L.phiRight (ρ ^ 2) x * L'.weylPhiRight (ρ ^ 2) x‖ ≤ C / ‖ρ‖ ∧
          ‖L.phiRight (ρ ^ 2) x * L'.weylPhiDerivRight (ρ ^ 2) x -
              L.weylPhiRight (ρ ^ 2) x * L'.phiDerivRight (ρ ^ 2) x - 1‖ ≤ C / ‖ρ‖ := by
  obtain ⟨C_φ, hC_φ, hφ⟩ := phi_expGrowth_bound_right L F
  obtain ⟨C_φ', hC_φ', hφ'⟩ := phi_expGrowth_bound_right L' F'
  obtain ⟨ρ₁, hρ₁, C_Φ, hC_Φ, hΦ⟩ := weylPhi_expGrowth_bound_right L F hδ
  obtain ⟨ρ₂, hρ₂, C_Φ', hC_Φ', hΦ'⟩ := weylPhi_expGrowth_bound_right L' F' hδ
  obtain ⟨ρ₃, hρ₃, C_dΦ, hC_dΦ, hdΦ⟩ := weylPhiDeriv_expGrowth_bound_right L F hδ
  obtain ⟨ρ₄, hρ₄, c_Δ', hc_Δ', hΔ'⟩ := charDelta_lower_bound_on_offSpectrumGDelta L' F' hδ
  obtain ⟨ρ₅, hρ₅, C_Δsub, hC_Δsub, hΔsub⟩ :=
    charDelta_sub_bound_of_eq_weights L L' F F' hT hb ha₁ ha₂ hd₁
  obtain ⟨ρ₆, hρ₆, C_dφ, hC_dφ, hdφ⟩ :=
    phiDeriv_sub_bound_right_of_eq_weights L L' F F' hT hb ha₁ ha₂ hd₁
  obtain ⟨ρ₇, hρ₇, C_dψ, hC_dψ, hdψ⟩ :=
    psiDeriv_sub_bound_right_of_eq_weights L L' F F' hT hb ha₂
  set C₀ : ℝ := C_Φ * C_φ' + C_φ * C_Φ'
  set C_Φdiff : ℝ := C_dψ / c_Δ' + C_dΦ * (C_Δsub / c_Δ')
  set C₁ : ℝ := C_φ * C_Φdiff + C_Φ * C_dφ
  set C : ℝ := max (max C₀ C₁) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ρ₀ : ℝ := max (max (max ρ₁ ρ₂) (max ρ₃ ρ₄)) (max (max ρ₅ ρ₆) ρ₇)
  have hρ₀ : 1 ≤ ρ₀ := le_trans hρ₁ ((le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _)))
  refine ⟨ρ₀, hρ₀, C, hC, fun ρ ⟨hρ_off, hρ_off'⟩ hρ_norm x hx ↦ ?_⟩
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le (by linarith) hρ_norm
  have h1 : ρ₁ ≤ ‖ρ‖ := ((le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _))).trans hρ_norm
  have h2 : ρ₂ ≤ ‖ρ‖ := ((le_max_right _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _))).trans hρ_norm
  have h3 : ρ₃ ≤ ‖ρ‖ := ((le_max_left _ _).trans ((le_max_right _ _).trans
    (le_max_left _ _))).trans hρ_norm
  have h4 : ρ₄ ≤ ‖ρ‖ := ((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_left _ _))).trans hρ_norm
  have h5 : ρ₅ ≤ ‖ρ‖ := ((le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_right _ _))).trans hρ_norm
  have h6 : ρ₆ ≤ ‖ρ‖ := ((le_max_right _ _).trans ((le_max_left _ _).trans
    (le_max_right _ _))).trans hρ_norm
  have h7 : ρ₇ ≤ ‖ρ‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ_norm
  have hx' : x ∈ Icc L'.b L'.T := by rwa [← hb, ← hT]
  have hl₁_eq : L.l₁ = L'.l₁ := by rw [L.l₁_def, L'.l₁_def, hb]
  have hl₂_eq : L.l₂ = L'.l₂ := by rw [L.l₂_def, L'.l₂_def, hT, hb]
  have hE1 : 0 < ‖expGrowthE L.a₁ ρ L.l₁‖ := norm_expGrowthE_pos _ _ _
  have hE2 : 0 < ‖expGrowthE L.a₂ ρ L.l₂‖ := norm_expGrowthE_pos _ _ _
  have hEx : 0 < ‖expGrowthE L.a₂ ρ (x - L.b)‖ := norm_expGrowthE_pos _ _ _
  let E_prod := ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ (x - L.b)‖
  have hEp_pos : 0 < E_prod := mul_pos hE1 hEx
  have hP0 : ‖L.weylPhiRight (ρ ^ 2) x * L'.phiRight (ρ ^ 2) x -
      L.phiRight (ρ ^ 2) x * L'.weylPhiRight (ρ ^ 2) x‖ ≤ C / ‖ρ‖ := by
    have b1 := hΦ ρ hρ_off h1 x hx
    have b2 := hφ' ρ x hx'
    have b3 := hφ ρ x hx
    have b4 := hΦ' ρ hρ_off' h2 x hx'
    rw [← ha₁, ← ha₂, ← hl₁_eq, ← hb] at b2 b4
    rw [mul_assoc] at b1 b2 b3 b4
    calc
      ‖_‖ ≤ ‖L.weylPhiRight (ρ ^ 2) x‖ * ‖L'.phiRight (ρ ^ 2) x‖ +
            ‖L.phiRight (ρ ^ 2) x‖ * ‖L'.weylPhiRight (ρ ^ 2) x‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
      _ ≤ (C_Φ / (‖ρ‖ * E_prod)) * (C_φ' * E_prod) +
            (C_φ * E_prod) * (C_Φ' / (‖ρ‖ * E_prod)) := by gcongr
      _ = C₀ / ‖ρ‖ := by
          dsimp only [C₀, E_prod]; field_simp [hρ_pos.ne', hE1.ne', hEx.ne']
      _ ≤ C / ‖ρ‖ := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  have hΔ_ne : L.charDelta (ρ ^ 2) ≠ 0 :=
    charDelta_ne_zero_of_mem_offSpectrumGDelta hδ hρ_off
  have hΔ'_ne : L'.charDelta (ρ ^ 2) ≠ 0 :=
    charDelta_ne_zero_of_mem_offSpectrumGDelta hδ hρ_off'
  have hΔ'_low := hΔ' ρ hρ_off' h4
  rw [← ha₁, ← ha₂, ← hl₁_eq, ← hl₂_eq] at hΔ'_low
  have hΦ'_diff : ‖L'.weylPhiDerivRight (ρ ^ 2) x - L.weylPhiDerivRight (ρ ^ 2) x‖ ≤
      C_Φdiff / (‖ρ‖ * E_prod) := by
    have heq : L'.weylPhiDerivRight (ρ ^ 2) x - L.weylPhiDerivRight (ρ ^ 2) x =
        (L'.psiDerivRight (ρ ^ 2) x - L.psiDerivRight (ρ ^ 2) x) / L'.charDelta (ρ ^ 2) -
        L.weylPhiDerivRight (ρ ^ 2) x *
          ((L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)) / L'.charDelta (ρ ^ 2)) := by
      rw [(L.weylPhi_eq_psi_div hΔ_ne).2 x hx |>.2,
        (L'.weylPhi_eq_psi_div hΔ'_ne).2 x hx' |>.2]
      field_simp [hΔ_ne, hΔ'_ne]
      ring
    have hden_pos : 0 < c_Δ' * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖ := by
      positivity
    have ht1 : ‖(L'.psiDerivRight (ρ ^ 2) x - L.psiDerivRight (ρ ^ 2) x) /
          L'.charDelta (ρ ^ 2)‖ ≤ (C_dψ / c_Δ') / (‖ρ‖ * E_prod) := by
      rw [norm_div]
      have hdivE : ‖expGrowthE L.a₂ ρ (L.T - x)‖ / ‖expGrowthE L.a₂ ρ L.l₂‖ =
          (‖expGrowthE L.a₂ ρ (x - L.b)‖)⁻¹ := by
        have hl₂ : L.l₂ = (L.T - x) + (x - L.b) := by rw [L.l₂_def]; ring
        rw [hl₂]
        exact norm_expGrowthE_div_of_add L.a₂ ρ (L.T - x) (x - L.b)
      calc
        ‖L'.psiDerivRight (ρ ^ 2) x - L.psiDerivRight (ρ ^ 2) x‖ / ‖L'.charDelta (ρ ^ 2)‖
            ≤ (C_dψ * ‖expGrowthE L.a₂ ρ (L.T - x)‖) /
                (c_Δ' * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) :=
              div_le_div₀ (by positivity) (hdψ ρ h7 x hx) hden_pos hΔ'_low
        _ = ((C_dψ / c_Δ') / (‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖)) *
              (‖expGrowthE L.a₂ ρ (L.T - x)‖ / ‖expGrowthE L.a₂ ρ L.l₂‖) := by
              field_simp [hc_Δ'.ne', hρ_pos.ne', hE1.ne', hE2.ne']
        _ = (C_dψ / c_Δ') / (‖ρ‖ * E_prod) := by
              rw [hdivE]; dsimp only [E_prod]; field_simp [hρ_pos.ne', hE1.ne', hEx.ne']
    have ht2 : ‖L.weylPhiDerivRight (ρ ^ 2) x *
          ((L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)) / L'.charDelta (ρ ^ 2))‖ ≤
        (C_dΦ * (C_Δsub / c_Δ')) / (‖ρ‖ * E_prod) := by
      rw [norm_mul, norm_div]
      have hq : ‖L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)‖ / ‖L'.charDelta (ρ ^ 2)‖ ≤
          (C_Δsub / c_Δ') / ‖ρ‖ := by
        calc
          ‖L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)‖ / ‖L'.charDelta (ρ ^ 2)‖
              ≤ (C_Δsub * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) /
                  (c_Δ' * ‖ρ‖ * ‖expGrowthE L.a₁ ρ L.l₁‖ * ‖expGrowthE L.a₂ ρ L.l₂‖) :=
                div_le_div₀ (by positivity) (hΔsub ρ h5) hden_pos hΔ'_low
          _ = (C_Δsub / c_Δ') / ‖ρ‖ := by
                field_simp [hc_Δ'.ne', hρ_pos.ne', hE1.ne', hE2.ne']
      calc
        ‖L.weylPhiDerivRight (ρ ^ 2) x‖ *
            (‖L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)‖ / ‖L'.charDelta (ρ ^ 2)‖)
            ≤ (C_dΦ / E_prod) * ((C_Δsub / c_Δ') / ‖ρ‖) :=
              mul_le_mul (hdΦ ρ hρ_off h3 x hx) hq (by positivity) (by positivity)
        _ = (C_dΦ * (C_Δsub / c_Δ')) / (‖ρ‖ * E_prod) := by ring
    calc
      ‖L'.weylPhiDerivRight (ρ ^ 2) x - L.weylPhiDerivRight (ρ ^ 2) x‖
          ≤ ‖(L'.psiDerivRight (ρ ^ 2) x - L.psiDerivRight (ρ ^ 2) x) / L'.charDelta (ρ ^ 2)‖ +
            ‖L.weylPhiDerivRight (ρ ^ 2) x *
              ((L'.charDelta (ρ ^ 2) - L.charDelta (ρ ^ 2)) / L'.charDelta (ρ ^ 2))‖ := by
          rw [heq]; exact norm_sub_le _ _
      _ ≤ (C_dψ / c_Δ') / (‖ρ‖ * E_prod) +
            (C_dΦ * (C_Δsub / c_Δ')) / (‖ρ‖ * E_prod) := add_le_add ht1 ht2
      _ = C_Φdiff / (‖ρ‖ * E_prod) := by dsimp only [C_Φdiff]; ring
  have hP1 : ‖L.phiRight (ρ ^ 2) x * L'.weylPhiDerivRight (ρ ^ 2) x -
      L.weylPhiRight (ρ ^ 2) x * L'.phiDerivRight (ρ ^ 2) x - 1‖ ≤ C / ‖ρ‖ := by
    have hwr : L.phiRight (ρ ^ 2) x * L.weylPhiDerivRight (ρ ^ 2) x -
        L.phiDerivRight (ρ ^ 2) x * L.weylPhiRight (ρ ^ 2) x = 1 := by
      simpa only [wronskian_apply] using L.wronskian_phi_weylPhi_right (ρ ^ 2) hx
    have hid : L.phiRight (ρ ^ 2) x * L'.weylPhiDerivRight (ρ ^ 2) x -
        L.weylPhiRight (ρ ^ 2) x * L'.phiDerivRight (ρ ^ 2) x - 1 =
        L.phiRight (ρ ^ 2) x * (L'.weylPhiDerivRight (ρ ^ 2) x - L.weylPhiDerivRight (ρ ^ 2) x) -
        L.weylPhiRight (ρ ^ 2) x * (L'.phiDerivRight (ρ ^ 2) x - L.phiDerivRight (ρ ^ 2) x) := by
      rw [← hwr]; ring
    rw [hid]
    have b1' := hΦ ρ hρ_off h1 x hx
    have b3' := hφ ρ x hx
    have b5 := hdφ ρ h6 x hx
    rw [mul_assoc] at b1' b3' b5
    calc
      ‖_‖ ≤ ‖L.phiRight (ρ ^ 2) x‖ *
              ‖L'.weylPhiDerivRight (ρ ^ 2) x - L.weylPhiDerivRight (ρ ^ 2) x‖ +
            ‖L.weylPhiRight (ρ ^ 2) x‖ *
              ‖L'.phiDerivRight (ρ ^ 2) x - L.phiDerivRight (ρ ^ 2) x‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
      _ ≤ (C_φ * E_prod) * (C_Φdiff / (‖ρ‖ * E_prod)) +
            (C_Φ / (‖ρ‖ * E_prod)) * (C_dφ * E_prod) :=
          add_le_add
            (mul_le_mul b3' hΦ'_diff (norm_nonneg _) (by positivity))
            (mul_le_mul b1' b5 (norm_nonneg _) (by positivity))
      _ = C₁ / ‖ρ‖ := by
          dsimp only [C₁, E_prod]; field_simp [hρ_pos.ne', hE1.ne', hEx.ne']
      _ ≤ C / ‖ρ‖ := by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨hP0, hP1⟩

/-! ### Part 4: Closed-Form `zeroPotentialJumpSL` Formulas & Erratum 3 Counterexample -/

/-- Closed-form right-interval canonical solution `ψ(x, ρ²)` and `ψ'(x, ρ²)` on
`zeroPotentialJumpSL` (`T = 2, b = 1, q = 0, a₁ = 2i, a₂ = 1, h = 0, H = 0, d₁ = 1, d₂ = 0`). -/
theorem zeroPotentialJumpSL_psiRight_eq (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    zeroPotentialJumpSL.psiRight (ρ ^ 2) x = Complex.cos (ρ * ((2 - x : ℝ) : ℂ)) ∧
      zeroPotentialJumpSL.psiDerivRight (ρ ^ 2) x = ρ * Complex.sin (ρ * ((2 - x : ℝ) : ℂ)) := by
  let L := zeroPotentialJumpSL
  have h12 : (1 : ℝ) ≤ 2 := one_le_two
  let y : ℝ → ℂ := fun t ↦ Complex.cos (ρ * ((2 - t : ℝ) : ℂ))
  let y' : ℝ → ℂ := fun t ↦ ρ * Complex.sin (ρ * ((2 - t : ℝ) : ℂ))
  have harg_cont : Continuous (fun t : ℝ ↦ ρ * ((2 - t : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
  have hy_sol : IsIntervalODESol L.q L.a₂ (ρ ^ 2) 1 2 y y' := by
    refine ⟨(Complex.continuous_cos.comp harg_cont).continuousOn,
      (continuous_const.mul (Complex.continuous_sin.comp harg_cont)).continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ ρ * ((2 - s : ℝ) : ℂ)) (-ρ) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (2 - s : ℝ)) (-1 : ℝ) t := by
          simpa using (hasDerivAt_id t).const_sub (2 : ℝ)
        simpa using (hlin.ofReal_comp).const_mul ρ
      have h2 := (Complex.hasDerivAt_cos (ρ * ((2 - t : ℝ) : ℂ))).comp t h1
      exact (h2.congr_deriv (by dsimp only [y']; ring)).hasDerivWithinAt
    · have hderiv : ∀ s ∈ uIcc (1 : ℝ) t,
          HasDerivAt y' ((0 - ρ ^ 2 * L.a₂ ^ 2) * y s) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ ↦ ρ * ((2 - u : ℝ) : ℂ)) (-ρ) s := by
          have hlin : HasDerivAt (fun u : ℝ ↦ (2 - u : ℝ)) (-1 : ℝ) s := by
            simpa using (hasDerivAt_id s).const_sub (2 : ℝ)
          simpa using (hlin.ofReal_comp).const_mul ρ
        have h2 := ((Complex.hasDerivAt_sin (ρ * ((2 - s : ℝ) : ℂ))).comp s h1).const_mul ρ
        refine h2.congr_deriv ?_
        dsimp only [y, L]
        rw [zeroPotentialJumpSL_a₂]
        ring
      have hint : IntervalIntegrable (fun s ↦ (0 - ρ ^ 2 * L.a₂ ^ 2) * y s) volume 1 t :=
        ((Complex.continuous_cos.comp harg_cont).const_mul _).intervalIntegrable _ _
      simpa [y', L, zeroPotentialJumpSL_q, zeroPotentialJumpSL_a₂] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hpsiR_sol : IsIntervalODESol L.q L.a₂ (ρ ^ 2) 1 2
      (L.psiRight (ρ ^ 2)) (L.psiDerivRight (ρ ^ 2)) := by
    simpa [L, zeroPotentialJumpSL_b, zeroPotentialJumpSL_T] using
      (L.psi_isJumpODESol (ρ ^ 2)).2.1
  have hpsiR_int : IntervalIntegrable L.q volume 1 2 := by
    simpa [L, zeroPotentialJumpSL_b, zeroPotentialJumpSL_T] using L.hq_int_right
  have hy2 : L.psiRight (ρ ^ 2) 2 = y 2 := by
    have hT := L.psiRight_T (ρ ^ 2)
    simp only [L, zeroPotentialJumpSL_T] at hT
    rw [hT]
    simp [y]
  have hy'2 : L.psiDerivRight (ρ ^ 2) 2 = y' 2 := by
    have hT := L.psiDerivRight_T (ρ ^ 2)
    simp only [L, zeroPotentialJumpSL_T, zeroPotentialJumpSL_H, neg_zero] at hT
    rw [hT]
    simp [y']
  exact intervalODESol_unique_backward h12 hpsiR_int hpsiR_sol hy_sol hy2 hy'2 x hx

/-- Closed-form left-interval canonical solution `ψ(x, ρ²)` and `ψ'(x, ρ²)` on
`zeroPotentialJumpSL`. -/
theorem zeroPotentialJumpSL_psiLeft_eq (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    zeroPotentialJumpSL.psiLeft (ρ ^ 2) x =
      Complex.cos ρ * Complex.cosh (2 * ρ * ((1 - x : ℝ) : ℂ)) -
        (1 / 2 : ℂ) * Complex.sin ρ * Complex.sinh (2 * ρ * ((1 - x : ℝ) : ℂ)) ∧
      zeroPotentialJumpSL.psiDerivLeft (ρ ^ 2) x =
        -2 * ρ * Complex.cos ρ * Complex.sinh (2 * ρ * ((1 - x : ℝ) : ℂ)) +
          ρ * Complex.sin ρ * Complex.cosh (2 * ρ * ((1 - x : ℝ) : ℂ)) := by
  let L := zeroPotentialJumpSL
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let y : ℝ → ℂ := fun t ↦
    Complex.cos ρ * Complex.cosh (2 * ρ * ((1 - t : ℝ) : ℂ)) -
      (1 / 2 : ℂ) * Complex.sin ρ * Complex.sinh (2 * ρ * ((1 - t : ℝ) : ℂ))
  let y' : ℝ → ℂ := fun t ↦
    -2 * ρ * Complex.cos ρ * Complex.sinh (2 * ρ * ((1 - t : ℝ) : ℂ)) +
      ρ * Complex.sin ρ * Complex.cosh (2 * ρ * ((1 - t : ℝ) : ℂ))
  have harg_cont : Continuous (fun t : ℝ ↦ 2 * ρ * ((1 - t : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
  have hy_sol : IsIntervalODESol L.q L.a₁ (ρ ^ 2) 0 1 y y' := by
    refine ⟨((continuous_const.mul (Complex.continuous_cosh.comp harg_cont)).sub
        (continuous_const.mul (Complex.continuous_sinh.comp harg_cont))).continuousOn,
      ((continuous_const.mul (Complex.continuous_sinh.comp harg_cont)).add
        (continuous_const.mul (Complex.continuous_cosh.comp harg_cont))).continuousOn,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ 2 * ρ * ((1 - s : ℝ) : ℂ)) (-2 * ρ) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s : ℝ)) (-1 : ℝ) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        simpa using (hlin.ofReal_comp).const_mul (2 * ρ)
      have hc := ((Complex.hasDerivAt_cosh (2 * ρ * ((1 - t : ℝ) : ℂ))).comp t h1).const_mul
        (Complex.cos ρ)
      have hs := ((Complex.hasDerivAt_sinh (2 * ρ * ((1 - t : ℝ) : ℂ))).comp t h1).const_mul
        ((1 / 2 : ℂ) * Complex.sin ρ)
      exact ((hc.sub hs).congr_deriv (by dsimp only [y']; ring)).hasDerivWithinAt
    · have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt y' ((0 - ρ ^ 2 * L.a₁ ^ 2) * y s) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ ↦ 2 * ρ * ((1 - u : ℝ) : ℂ)) (-2 * ρ) s := by
          have hlin : HasDerivAt (fun u : ℝ ↦ (1 - u : ℝ)) (-1 : ℝ) s := by
            simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
          simpa using (hlin.ofReal_comp).const_mul (2 * ρ)
        have hs := ((Complex.hasDerivAt_sinh (2 * ρ * ((1 - s : ℝ) : ℂ))).comp s h1).const_mul
          (-2 * ρ * Complex.cos ρ)
        have hc := ((Complex.hasDerivAt_cosh (2 * ρ * ((1 - s : ℝ) : ℂ))).comp s h1).const_mul
          (ρ * Complex.sin ρ)
        refine (hs.add hc).congr_deriv ?_
        dsimp only [y, L]
        rw [zeroPotentialJumpSL_a₁]
        have hi : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination 4 * ρ ^ 2 * y s * hi
      have hint : IntervalIntegrable (fun s ↦ (0 - ρ ^ 2 * L.a₁ ^ 2) * y s) volume 0 t :=
        (((continuous_const.mul (Complex.continuous_cosh.comp harg_cont)).sub
          (continuous_const.mul (Complex.continuous_sinh.comp harg_cont))).const_mul
            _).intervalIntegrable _ _
      simpa [y', L, zeroPotentialJumpSL_q, zeroPotentialJumpSL_a₁] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hpsiL_sol : IsIntervalODESol L.q L.a₁ (ρ ^ 2) 0 1
      (L.psiLeft (ρ ^ 2)) (L.psiDerivLeft (ρ ^ 2)) := by
    simpa [L, zeroPotentialJumpSL_b] using (L.psi_isJumpODESol (ρ ^ 2)).1
  have hpsiL_int : IntervalIntegrable L.q volume 0 1 := by
    simpa [L, zeroPotentialJumpSL_b] using L.hq_int_left
  obtain ⟨hpsiR1, hpsiR'1⟩ := zeroPotentialJumpSL_psiRight_eq ρ (left_mem_Icc.mpr one_le_two)
  have hy1 : L.psiLeft (ρ ^ 2) 1 = y 1 := by
    have hb := L.psiLeft_b (ρ ^ 2)
    simp only [L, zeroPotentialJumpSL_b, zeroPotentialJumpSL_d₁, div_one] at hb
    rw [hb, hpsiR1]
    simp [y, show (2 - 1 : ℝ) = 1 by norm_num]
  have hy'1 : L.psiDerivLeft (ρ ^ 2) 1 = y' 1 := by
    have hb := L.psiDerivLeft_b (ρ ^ 2)
    simp only [L, zeroPotentialJumpSL_b, zeroPotentialJumpSL_d₁, zeroPotentialJumpSL_d₂,
      one_mul, zero_mul, sub_zero] at hb
    rw [hb, hpsiR'1]
    simp [y', show (2 - 1 : ℝ) = 1 by norm_num]
  exact intervalODESol_unique_backward h01 hpsiL_int hpsiL_sol hy_sol hy1 hy'1 x hx

/-- Closed-form characteristic function `Δ(ρ²)` on `zeroPotentialJumpSL`:
`zeroPotentialJumpSL.charDelta (ρ ^ 2) = ρ * (sin ρ * cosh (2 * ρ) - 2 * cos ρ * sinh (2 * ρ))`. -/
theorem zeroPotentialJumpSL_charDelta_eq (ρ : ℂ) :
    zeroPotentialJumpSL.charDelta (ρ ^ 2) =
      ρ * (Complex.sin ρ * Complex.cosh (2 * ρ) - 2 * Complex.cos ρ * Complex.sinh (2 * ρ)) := by
  have hU := zeroPotentialJumpSL.charDelta_eq_boundaryU (ρ ^ 2)
  rw [zeroPotentialJumpSL.boundaryU_apply, zeroPotentialJumpSL_h, zero_mul, sub_zero] at hU
  obtain ⟨_, hpsi'0⟩ := zeroPotentialJumpSL_psiLeft_eq ρ (left_mem_Icc.mpr zero_le_one)
  rw [hU, hpsi'0]
  simp only [sub_zero, Complex.ofReal_one, mul_one]
  ring

private lemma zeroPotentialJumpSL_mem_offSpectrumGDelta_two_pi_mul (k : ℕ) (hk : 1 ≤ k) :
    ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) ∈ offSpectrumGDelta zeroPotentialJumpSL (1 / 8) := by
  rw [mem_offSpectrumGDelta]
  intro z hz
  set ρ₀ : ℂ := ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ)
  set w : ℂ := z - ρ₀
  have hzw : z = ρ₀ + w := by ring
  by_contra! hw_lt
  rw [norm_sub_rev] at hw_lt
  have hw_le1 : ‖w * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one]; linarith
  have hnw_le1 : ‖-w * Complex.I‖ ≤ 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one]; linarith
  have hexp_p : Complex.exp (z * Complex.I) = Complex.exp (w * Complex.I) := by
    have hid : z * Complex.I = ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + w * Complex.I := by
      dsimp only [ρ₀, w]; push_cast; ring
    rw [hid, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hexp_n : Complex.exp (-z * Complex.I) = Complex.exp (-w * Complex.I) := by
    have hid : -z * Complex.I =
      (((-k : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) + (-w * Complex.I) := by
      dsimp only [ρ₀, w]; push_cast; ring
    rw [hid, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hdp : ‖Complex.exp (w * Complex.I) - 1‖ < 1 / 4 := by
    have h1 := Complex.norm_exp_sub_one_le hw_le1
    rw [norm_mul, Complex.norm_I, mul_one] at h1
    linarith
  have hdn : ‖Complex.exp (-w * Complex.I) - 1‖ < 1 / 4 := by
    have h1 := Complex.norm_exp_sub_one_le hnw_le1
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one] at h1
    linarith
  have hcos_ge : (3 / 4 : ℝ) ≤ ‖Complex.cos z‖ := by
    rw [Complex.cos, hexp_p, hexp_n, norm_div, Complex.norm_ofNat]
    have hsum_ge : (3 / 2 : ℝ) ≤ ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ := by
      have hid : Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I) =
          (2 : ℂ) - ((1 - Complex.exp (w * Complex.I)) + (1 - Complex.exp (-w * Complex.I))) := by
        ring
      rw [hid]
      have hrev := norm_sub_norm_le (2 : ℂ)
        ((1 - Complex.exp (w * Complex.I)) + (1 - Complex.exp (-w * Complex.I)))
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have herr : ‖(1 - Complex.exp (w * Complex.I)) + (1 - Complex.exp (-w * Complex.I))‖ ≤
          1 / 2 := by
        calc
          ‖_ + _‖ ≤ ‖1 - Complex.exp (w * Complex.I)‖ + ‖1 - Complex.exp (-w * Complex.I)‖ :=
            norm_add_le _ _
          _ = ‖Complex.exp (w * Complex.I) - 1‖ + ‖Complex.exp (-w * Complex.I) - 1‖ := by
            rw [norm_sub_rev (1 : ℂ) (Complex.exp (w * Complex.I)),
              norm_sub_rev (1 : ℂ) (Complex.exp (-w * Complex.I))]
          _ ≤ 1 / 2 := by linarith
      linarith
    linarith
  have hsin_le : ‖Complex.sin z‖ ≤ 1 / 4 := by
    rw [Complex.sin, hexp_n, hexp_p, norm_div, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat]
    have hdiff_le : ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ ≤ 1 / 2 := by
      have hid : Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I) =
          (Complex.exp (-w * Complex.I) - 1) - (Complex.exp (w * Complex.I) - 1) := by ring
      rw [hid]
      calc
        ‖_ - _‖ ≤ ‖Complex.exp (-w * Complex.I) - 1‖ + ‖Complex.exp (w * Complex.I) - 1‖ :=
          norm_sub_le _ _
        _ ≤ 1 / 2 := by linarith
    linarith
  have hre_ge : (11 : ℝ) ≤ (2 * z).re := by
    have h2z : (2 * z).re = 4 * (k : ℝ) * Real.pi + 2 * w.re := by
      rw [hzw]; simp [ρ₀]; ring
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h4kpi : (12 : ℝ) ≤ 4 * (k : ℝ) * Real.pi := by nlinarith
    have hwre : -(1 / 8 : ℝ) ≤ w.re := by
      have := neg_abs_le w.re
      have := Complex.abs_re_le_norm w
      linarith
    linarith
  set E : ℝ := Real.exp ((2 * z).re)
  have hE_ge : (12 : ℝ) ≤ E := by
    have h1 := Real.add_one_le_exp (2 * z).re
    linarith
  have hE_pos : 0 < E := by linarith
  have hexp2z : ‖Complex.exp (2 * z)‖ = E := Complex.norm_exp (2 * z)
  have hexpn2z : ‖Complex.exp (-(2 * z))‖ = E⁻¹ := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_neg]
  have hinv_le1 : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsinh_ge : (1 / 2 : ℝ) * (E - 1) ≤ ‖Complex.sinh (2 * z)‖ := by
    rw [Complex.sinh, norm_div, Complex.norm_ofNat]
    have hrev := norm_sub_norm_le (Complex.exp (2 * z)) (Complex.exp (-(2 * z)))
    rw [hexp2z, hexpn2z] at hrev
    linarith
  have hcosh_le : ‖Complex.cosh (2 * z)‖ ≤ (1 / 2 : ℝ) * (E + 1) := by
    rw [Complex.cosh, norm_div, Complex.norm_ofNat]
    have hadd := norm_add_le (Complex.exp (2 * z)) (Complex.exp (-(2 * z)))
    rw [hexp2z, hexpn2z] at hadd
    linarith
  have hterm1 : (3 / 4 : ℝ) * (E - 1) ≤ ‖2 * Complex.cos z * Complex.sinh (2 * z)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc
      (3 / 4 : ℝ) * (E - 1) = 2 * (3 / 4) * ((1 / 2) * (E - 1)) := by ring
      _ ≤ 2 * ‖Complex.cos z‖ * ‖Complex.sinh (2 * z)‖ := by
        gcongr
        linarith
  have hterm2 : ‖Complex.sin z * Complex.cosh (2 * z)‖ ≤ (1 / 8 : ℝ) * (E + 1) := by
    rw [norm_mul]
    calc
      ‖Complex.sin z‖ * ‖Complex.cosh (2 * z)‖
          ≤ (1 / 4) * ((1 / 2) * (E + 1)) := by gcongr
      _ = (1 / 8 : ℝ) * (E + 1) := by ring
  have hbrack_ne : Complex.sin z * Complex.cosh (2 * z) - 2 * Complex.cos z * Complex.sinh (2 * z) ≠
    0 := by
    intro h0
    have hnorm0 : ‖Complex.sin z * Complex.cosh (2 * z) -
        2 * Complex.cos z * Complex.sinh (2 * z)‖ = 0 := by rw [h0, norm_zero]
    have hrev := norm_sub_norm_le (2 * Complex.cos z * Complex.sinh (2 * z))
      (Complex.sin z * Complex.cosh (2 * z))
    rw [norm_sub_rev] at hrev
    linarith
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, mul_zero, Complex.zero_re] at hre_ge
    linarith
  rw [zeroPotentialJumpSL_charDelta_eq] at hz
  exact absurd hz (mul_ne_zero hz_ne hbrack_ne)

/-- Erratum 3 counterexample (`main.tex`, line 232): on `zeroPotentialJumpSL` (`a₁ = 2i, a₂ = 1,
b = 1, T = 2`), for every `0 < δ ≤ 1 / 8` and arbitrarily large `ρ₀` and `C`, there exist
`ρ ∈ offSpectrumGDelta zeroPotentialJumpSL δ` with `ρ₀ ≤ ‖ρ‖` and `x ∈ Ioo 1 2` violating the
literal printed `ℰ₁(ρ x) ℰ₂(ρ(x - b))` denominator
`C / (‖ρ‖ * ‖expGrowthE a₁ ρ x‖ * ‖expGrowthE a₂ ρ (x - b)‖)`. -/
theorem counterexample_literal_weylPhi_right_bound_fails :
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 8 →
    ∀ (ρ₀ C : ℝ), ∃ ρ ∈ offSpectrumGDelta zeroPotentialJumpSL δ, ρ₀ ≤ ‖ρ‖ ∧
      ∃ x ∈ Ioo zeroPotentialJumpSL.b zeroPotentialJumpSL.T,
        C / (‖ρ‖ * ‖expGrowthE zeroPotentialJumpSL.a₁ ρ x‖ *
            ‖expGrowthE zeroPotentialJumpSL.a₂ ρ (x - zeroPotentialJumpSL.b)‖) <
          ‖zeroPotentialJumpSL.weylPhiRight (ρ ^ 2) x‖ := by
  intro δ hδ hδ_le ρ₀ C
  set k : ℕ := Nat.ceil (max ρ₀ (max (2 * C) 0)) + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 _
  have hk_real : max ρ₀ (max (2 * C) 0) ≤ (k : ℝ) := by
    have h1 : max ρ₀ (max (2 * C) 0) ≤ (Nat.ceil (max ρ₀ (max (2 * C) 0)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max ρ₀ (max (2 * C) 0)) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.le_succ _
    linarith
  have hρ₀_le_k : ρ₀ ≤ (k : ℝ) := (le_max_left _ _).trans hk_real
  have hC_le_k : 2 * C ≤ (k : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hk_real
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  set t : ℝ := 2 * (k : ℝ) * Real.pi
  have ht_pos : 0 < t := by positivity
  set ρ : ℂ := (t : ℂ)
  have hρ_norm : ‖ρ‖ = t := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hρ_mem_18 : ρ ∈ offSpectrumGDelta zeroPotentialJumpSL (1 / 8) :=
    zeroPotentialJumpSL_mem_offSpectrumGDelta_two_pi_mul k hk1
  have hρ_mem : ρ ∈ offSpectrumGDelta zeroPotentialJumpSL δ := by
    rw [mem_offSpectrumGDelta] at hρ_mem_18 ⊢
    exact fun z hz ↦ hδ_le.trans (hρ_mem_18 z hz)
  have hρ_ge : ρ₀ ≤ ‖ρ‖ := by
    rw [hρ_norm]
    have : (k : ℝ) ≤ t := by dsimp only [t]; nlinarith
    linarith
  have hΔ_ne : zeroPotentialJumpSL.charDelta (ρ ^ 2) ≠ 0 :=
    charDelta_ne_zero_of_mem_offSpectrumGDelta hδ hρ_mem
  have hΔ_le : ‖zeroPotentialJumpSL.charDelta (ρ ^ 2)‖ ≤
      2 * t * Real.exp (4 * (k : ℝ) * Real.pi) := by
    rw [zeroPotentialJumpSL_charDelta_eq]
    have hsin : Complex.sin ρ = 0 := by
      have hid : ρ = (0 : ℂ) + ((k : ℕ) : ℂ) * (2 * Real.pi) := by
        dsimp only [ρ, t]; push_cast; ring
      rw [hid, Complex.sin_add_nat_mul_two_pi, Complex.sin_zero]
    have hcos : Complex.cos ρ = 1 := by
      have hid : ρ = (0 : ℂ) + ((k : ℕ) : ℂ) * (2 * Real.pi) := by
        dsimp only [ρ, t]; push_cast; ring
      rw [hid, Complex.cos_add_nat_mul_two_pi, Complex.cos_zero]
    rw [hsin, zero_mul, zero_sub, hcos, mul_one, norm_mul, norm_neg, norm_mul,
      Complex.norm_ofNat, hρ_norm, Complex.sinh, norm_div, Complex.norm_ofNat]
    have h2ρ_re : (2 * ρ).re = 4 * (k : ℝ) * Real.pi := by dsimp only [ρ, t]; simp; ring
    have hexp_p : ‖Complex.exp (2 * ρ)‖ = Real.exp (4 * (k : ℝ) * Real.pi) := by
      rw [Complex.norm_exp, h2ρ_re]
    have hexp_n : ‖Complex.exp (-(2 * ρ))‖ = Real.exp (-(4 * (k : ℝ) * Real.pi)) := by
      rw [Complex.norm_exp, Complex.neg_re, h2ρ_re]
    have hsub_le : ‖Complex.exp (2 * ρ) - Complex.exp (-(2 * ρ))‖ ≤
        2 * Real.exp (4 * (k : ℝ) * Real.pi) := by
      calc
        ‖Complex.exp (2 * ρ) - Complex.exp (-(2 * ρ))‖
            ≤ ‖Complex.exp (2 * ρ)‖ + ‖Complex.exp (-(2 * ρ))‖ := norm_sub_le _ _
        _ = Real.exp (4 * (k : ℝ) * Real.pi) + Real.exp (-(4 * (k : ℝ) * Real.pi)) := by
            rw [hexp_p, hexp_n]
        _ ≤ Real.exp (4 * (k : ℝ) * Real.pi) + Real.exp (4 * (k : ℝ) * Real.pi) := by
            gcongr; linarith
        _ = 2 * Real.exp (4 * (k : ℝ) * Real.pi) := by ring
    have hhalf_le : ‖Complex.exp (2 * ρ) - Complex.exp (-(2 * ρ))‖ / 2 ≤
        Real.exp (4 * (k : ℝ) * Real.pi) := by
      linarith
    calc
      t * (2 * (‖Complex.exp (2 * ρ) - Complex.exp (-(2 * ρ))‖ / 2))
          ≤ t * (2 * Real.exp (4 * (k : ℝ) * Real.pi)) := by gcongr
      _ = 2 * t * Real.exp (4 * (k : ℝ) * Real.pi) := by ring
  have hΔ_pos : 0 < ‖zeroPotentialJumpSL.charDelta (ρ ^ 2)‖ := norm_pos_iff.mpr hΔ_ne
  refine ⟨ρ, hρ_mem, hρ_ge, (3 / 2 : ℝ), ?_, ?_⟩
  · simp only [zeroPotentialJumpSL_b, zeroPotentialJumpSL_T, mem_Ioo]
    norm_num
  · have hx_mem : (3 / 2 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
    obtain ⟨hpsiR, _⟩ := zeroPotentialJumpSL_psiRight_eq ρ hx_mem
    have hpsi_norm : ‖zeroPotentialJumpSL.psiRight (ρ ^ 2) (3 / 2)‖ = 1 := by
      rw [hpsiR]
      have harg : ρ * (((2 - (3 / 2 : ℝ) : ℝ) : ℂ)) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by
        dsimp only [ρ, t]; push_cast; ring
      rw [harg, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
      simp
    have hΦ_eq : ‖zeroPotentialJumpSL.weylPhiRight (ρ ^ 2) (3 / 2)‖ =
        (‖zeroPotentialJumpSL.charDelta (ρ ^ 2)‖)⁻¹ := by
      have hx' : (3 / 2 : ℝ) ∈ Icc zeroPotentialJumpSL.b zeroPotentialJumpSL.T := by
        simpa [zeroPotentialJumpSL_b, zeroPotentialJumpSL_T] using hx_mem
      rw [(zeroPotentialJumpSL.weylPhi_eq_psi_div hΔ_ne).2 (3 / 2) hx' |>.1,
        norm_div, hpsi_norm, one_div]
    have hΦ_ge : (2 * t * Real.exp (4 * (k : ℝ) * Real.pi))⁻¹ ≤
        ‖zeroPotentialJumpSL.weylPhiRight (ρ ^ 2) (3 / 2)‖ := by
      rw [hΦ_eq]
      exact inv_anti₀ hΔ_pos hΔ_le
    have hE_eq : ‖expGrowthE zeroPotentialJumpSL.a₁ ρ (3 / 2)‖ =
        Real.exp (6 * (k : ℝ) * Real.pi) := by
      rw [norm_expGrowthE, zeroPotentialJumpSL_a₁]
      have him : (ρ * (2 * Complex.I)).im = 4 * (k : ℝ) * Real.pi := by
        dsimp only [ρ, t]; simp; ring
      rw [him, abs_of_pos (by positivity)]
      congr 1; ring
    have hE2_eq :
        ‖expGrowthE zeroPotentialJumpSL.a₂ ρ ((3 / 2 : ℝ) - zeroPotentialJumpSL.b)‖ = 1 := by
      rw [norm_expGrowthE, zeroPotentialJumpSL_a₂, mul_one]
      simp [ρ]
    have hexp_strict : 2 * C < Real.exp (2 * (k : ℝ) * Real.pi) := by
      have h1 := Real.add_one_le_exp (2 * (k : ℝ) * Real.pi)
      have h2 : (k : ℝ) < 2 * (k : ℝ) * Real.pi := by nlinarith
      linarith
    have hlt_lhs :
        C / (‖ρ‖ * ‖expGrowthE zeroPotentialJumpSL.a₁ ρ (3 / 2)‖ *
            ‖expGrowthE zeroPotentialJumpSL.a₂ ρ ((3 / 2 : ℝ) - zeroPotentialJumpSL.b)‖) <
          (2 * t * Real.exp (4 * (k : ℝ) * Real.pi))⁻¹ := by
      rw [hE2_eq, mul_one, hρ_norm, hE_eq, ← one_div,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have hexp6 : Real.exp (6 * (k : ℝ) * Real.pi) =
          Real.exp (4 * (k : ℝ) * Real.pi) * Real.exp (2 * (k : ℝ) * Real.pi) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp6]
      calc
        C * (2 * t * Real.exp (4 * (k : ℝ) * Real.pi))
            = (2 * C) * (t * Real.exp (4 * (k : ℝ) * Real.pi)) := by ring
        _ < Real.exp (2 * (k : ℝ) * Real.pi) * (t * Real.exp (4 * (k : ℝ) * Real.pi)) := by
              gcongr
        _ = 1 * (t * (Real.exp (4 * (k : ℝ) * Real.pi) * Real.exp (2 * (k : ℝ) * Real.pi))) := by
              ring
    exact lt_of_lt_of_le hlt_lhs hΦ_ge

/-- Direct negation of the unqualified universal `∀ δ > 0` literal `ℰ₁(ρ x) ℰ₂(ρ(x - b))`
bound (`main.tex`, line 232) on `zeroPotentialJumpSL`. -/
theorem not_forall_delta_literal_weylPhi_right_bound :
    ¬ (∀ (δ : ℝ), 0 < δ → ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ ρ ∈ offSpectrumGDelta zeroPotentialJumpSL δ, ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Ioo zeroPotentialJumpSL.b zeroPotentialJumpSL.T,
        ‖zeroPotentialJumpSL.weylPhiRight (ρ ^ 2) x‖ ≤
          C / (‖ρ‖ * ‖expGrowthE zeroPotentialJumpSL.a₁ ρ x‖ *
            ‖expGrowthE zeroPotentialJumpSL.a₂ ρ (x - zeroPotentialJumpSL.b)‖)) := by
  intro h
  obtain ⟨ρ₀, _, C, _, hbnd⟩ := h (1 / 8) (by norm_num)
  obtain ⟨ρ, hρ_mem, hρ_ge, x, hx_mem, hlt⟩ :=
    counterexample_literal_weylPhi_right_bound_fails (1 / 8) (by norm_num) le_rfl ρ₀ C
  exact not_lt_of_ge (hbnd ρ hρ_mem hρ_ge x hx_mem) hlt

end Papers.arxiv_2402_05697
