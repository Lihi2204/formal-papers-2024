/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Formal Counterexample and Repair for 2D Perturbation Normal

Formalizes a counterexample and repaired separation lemma for the 2D perturbation normal
discrepancy in `arXiv:2406.05033v3`:

* **2D perturbation normal `p = (w₂*, -w₁*)ᵀ` (`app-2d-proofs.tex:46, 414–416, 460, 517`)**:
  Lines `app-2d-proofs.tex:46` and `app-2d-proofs.tex:517` set `p = (w₂*, -w₁*)ᵀ` (whereas
  `app-2d-proofs.tex:460` writes `(w₁*, -w₂*)ᵀ`), yielding `pᵀ w* = 0` rather than the claimed
  `pᵀ w* = (w₁*)² - (w₂*)² > 0` at `app-2d-proofs.tex:414–416`. Consequently `(0, w*)` lies on
  the non-differentiable hyperplane `{(ε, w) : ε = 0 ∧ wᵀ p = 0}` where the zero-temperature ReLU
  kick `w ↦ max (-wᵀ p) 0` fails to be differentiable at `w*`. Tilting `p = (s, -1)ᵀ` with
  `w₂* / w₁* < s < w_{k-2,2} / w_{k-2,1}` keeps `pᵀ w* > 0` while preserving `pᵀ w_{k-2} < 0`.

## Main declarations

* `Papers.arxiv_2406_05033.erratum_2d_orthogonal_p_nondiff`: proof that `p = (w₂*, -w₁*)ᵀ`
  satisfies `⟪p, w*⟫_ℝ = 0` and makes `w ↦ max (-⟪p, w⟫_ℝ) 0` non-differentiable at `w*`.
* `Papers.arxiv_2406_05033.tilted_normal_separates_ray`: strict separation `⟪p, w*⟫_ℝ > 0` and
  `⟪p, w_cross⟫_ℝ < 0` for `p = (s, -1)ᵀ` with `w₂* / w₁* < s < w_{cross,2} / w_{cross,1}`.

## Source correspondence

Read against `sections/appendix/app-2d-proofs.tex`
(`arXiv:2406.05033v3`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2406_05033

/-! ### Non-Differentiability at `(0, w*)` for `p = (w₂*, -w₁*)ᵀ` -/

section TwoDimOrthogonalPErratum

/-- Helper constructor for vectors in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, b]

@[simp] lemma vec2_zero (a b : ℝ) : (vec2 a b).ofLp 0 = a := rfl
@[simp] lemma vec2_one (a b : ℝ) : (vec2 a b).ofLp 1 = b := rfl

lemma inner_vec2 (a b c d : ℝ) : ⟪vec2 a b, vec2 c d⟫_ℝ = a * c + b * d := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

/-- **Counterexample to `app-2d-proofs.tex:46, 414–416, 517` (`arXiv:2406.05033v3`)**:
With `p = (w₂*, -w₁*)ᵀ`, `⟪p, w*⟫_ℝ = 0` (contradicting `app-2d-proofs.tex:414–416`, which
requires `(w₁*, -w₂*)ᵀ` as at `app-2d-proofs.tex:460`), and the zero-temperature ReLU kick
`φ(w) = max (-⟪p, w⟫_ℝ) 0` is not differentiable at `w = w*` whenever `w₁* > 0` and
`w₂* > 0`. -/
theorem erratum_2d_orthogonal_p_nondiff {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    let wstar := vec2 w₁ w₂
    let p := vec2 w₂ (-w₁)
    ⟪p, wstar⟫_ℝ = 0 ∧
      ¬ DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ max (-⟪p, w⟫_ℝ) 0) wstar := by
  dsimp only
  have horth : ⟪vec2 w₂ (-w₁), vec2 w₁ w₂⟫_ℝ = 0 := by
    rw [inner_vec2]
    ring
  refine ⟨horth, fun hdiff ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ max (-⟪vec2 w₂ (-w₁), w⟫_ℝ) 0
  let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 w₁ w₂ + t • vec2 w₂ (-w₁)
  have hline_diff : DifferentiableAt ℝ line 0 :=
    (differentiableAt_id.smul_const (vec2 w₂ (-w₁))).const_add _
  have hcomp : DifferentiableAt ℝ (φ ∘ line) 0 := by
    have h0 : line 0 = vec2 w₁ w₂ := by simp [line]
    rw [← h0] at hdiff
    exact hdiff.comp 0 hline_diff
  have hnorm_sq : ⟪vec2 w₂ (-w₁), vec2 w₂ (-w₁)⟫_ℝ = w₁ ^ 2 + w₂ ^ 2 := by
    rw [inner_vec2]
    ring
  have hnorm_pos : 0 < w₁ ^ 2 + w₂ ^ 2 := by positivity
  have hval : ∀ t : ℝ, (φ ∘ line) t = max (-t * (w₁ ^ 2 + w₂ ^ 2)) 0 := by
    intro t
    simp only [Function.comp_apply, φ, line, inner_add_right, inner_smul_right, horth,
      hnorm_sq, zero_add]
    ring_nf
  have hval0 : (φ ∘ line) 0 = 0 := by
    rw [hval 0]
    simp
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hcomp.hasDerivAt
  have hpos0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))
  have hpos_seq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨hpos0, Filter.Eventually.of_forall fun k ↦ inv_ne_zero (by positivity)⟩
  have hneg_seq : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k ↦
      neg_ne_zero.2 (inv_ne_zero (by positivity))⟩
    simpa using hpos0.neg
  have hlim_pos : deriv (φ ∘ line) 0 = 0 := by
    have hcomp_pos := hslope.comp hpos_seq
    have hconst : (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹)⁻¹ •
        ((φ ∘ line) (0 + ((k : ℝ) + 1)⁻¹) - (φ ∘ line) 0)) = fun _ ↦ (0 : ℝ) := by
      ext k
      rw [zero_add, hval _, hval0]
      have hle : -((k : ℝ) + 1)⁻¹ * (w₁ ^ 2 + w₂ ^ 2) ≤ 0 := by
        have hinv : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
        nlinarith
      rw [max_eq_right hle, sub_self, smul_zero]
    change Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹)⁻¹ •
      ((φ ∘ line) (0 + ((k : ℝ) + 1)⁻¹) - (φ ∘ line) 0)) atTop (𝓝 (deriv (φ ∘ line) 0))
      at hcomp_pos
    rw [hconst] at hcomp_pos
    exact tendsto_nhds_unique hcomp_pos tendsto_const_nhds
  have hlim_neg : deriv (φ ∘ line) 0 = -(w₁ ^ 2 + w₂ ^ 2) := by
    have hcomp_neg := hslope.comp hneg_seq
    have hconst : (fun k : ℕ ↦ (-((k : ℝ) + 1)⁻¹)⁻¹ •
        ((φ ∘ line) (0 + -((k : ℝ) + 1)⁻¹) - (φ ∘ line) 0)) =
          fun _ ↦ -(w₁ ^ 2 + w₂ ^ 2) := by
      ext k
      rw [zero_add, hval _, hval0]
      have hinv : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
      have hge : 0 ≤ -(-((k : ℝ) + 1)⁻¹) * (w₁ ^ 2 + w₂ ^ 2) := by nlinarith
      rw [max_eq_left hge, sub_zero, smul_eq_mul]
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
    change Tendsto (fun k : ℕ ↦ (-((k : ℝ) + 1)⁻¹)⁻¹ •
      ((φ ∘ line) (0 + -((k : ℝ) + 1)⁻¹) - (φ ∘ line) 0)) atTop (𝓝 (deriv (φ ∘ line) 0))
      at hcomp_neg
    rw [hconst] at hcomp_neg
    exact tendsto_nhds_unique hcomp_neg tendsto_const_nhds
  linarith

/-- **Repaired tilted normal (`app-2d-proofs.tex:46, 414–416`, `arXiv:2406.05033v3`)**:
For `wstar = (w₁*, w₂*)` with `w₁* > w₂* > 0` and a crossed iterate `w_cross = (c₁, c₂)` with
`c₁ > 0` and `c₂ / c₁ > w₂* / w₁*`, choosing `p = (s, -1)ᵀ` with `w₂* / w₁* < s < c₂ / c₁`
simultaneously satisfies `⟪p, wstar⟫_ℝ > 0` (so `(0, w*)` lies strictly inside the `C^2` region
`{w : ⟪p, w⟫_ℝ > 0}`) and `⟪p, w_cross⟫_ℝ < 0` (so the first ReLU kick activates at `w_cross`). -/
theorem tilted_normal_separates_ray {w₁ w₂ c₁ c₂ s : ℝ} (hw₁ : 0 < w₁) (hc₁ : 0 < c₁)
    (hs_gt : w₂ / w₁ < s) (hs_lt : s < c₂ / c₁) :
    0 < ⟪vec2 s (-1), vec2 w₁ w₂⟫_ℝ ∧ ⟪vec2 s (-1), vec2 c₁ c₂⟫_ℝ < 0 := by
  rw [inner_vec2, inner_vec2]
  have h1 : w₂ < s * w₁ := (div_lt_iff₀ hw₁).1 hs_gt
  have h2 : s * c₁ < c₂ := (lt_div_iff₀ hc₁).1 hs_lt
  exact ⟨by linarith, by linarith⟩

end TwoDimOrthogonalPErratum

end Papers.arxiv_2406_05033
