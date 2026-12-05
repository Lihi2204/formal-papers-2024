module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbo Li and Christopher Phillips, "Detailed
   Error Analysis of the HHL Algorithm", arXiv:2401.17182 (v1),
   https://arxiv.org/abs/2401.17182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17182.Circuit
public import Mathlib.Analysis.Calculus.Deriv.Basic

import TauCeti.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# Filter Lipschitz Bounds and Phase-Error Tail Sums for HHL

Formalizes the analytic estimates underlying the HHL circuit error analysis in *Detailed Error
Analysis of the HHL Algorithm* (`arXiv:2401.17182v1` by Xinbo Li and Christopher Phillips):

- Piecewise-differentiable mean-value bounds on a closed interval `[a, b]` with two interior
  breakpoints `a < t₁ < t₂ < b`, both componentwise and in squared Euclidean norm;
- Global continuity of the filter amplitudes `filterF κTilde`, `filterG κTilde`, and
  `filterW κTilde` on `ℝ` for `0 < κTilde`, together with derivative bounds `(π/2) κ̃` for `f, g`
  and `κ̃ / (2√3)` for `w` away from the breakpoints `1/(2κ̃)` and `1/κ̃`;
- Global $O(\kappa)$-Lipschitz continuity of the controlled-rotation flag state
  `flagState κTilde` with constant `√((6π² + 1)/12)` and the corresponding quadratic lower bound on
  `Re ⟨h(λ₁), h(λ₂)⟩`;
- The relative squared filter-difference bound
  `(f(λ₁) - f(λ₂))² + (g(λ₁) - g(λ₂))² ≤ 16 π² κ̃² (λ₁ - λ₂)² (f(λ₂)² + g(λ₂)²)`
  used in the post-selected error analysis;
- Two-sided and wrapped inverse-square phase-error tail sum bounds (`< 1/12` and `< 1/24`) over
  poor eigenvalue approximations.

## Main declarations

- `Papers.arxiv_2401_17182.piecewiseDeriv_abs_sub_le`: piecewise mean-value Lipschitz bound on
  `Set.Icc a b` with two interior breakpoints.
- `Papers.arxiv_2401_17182.piecewiseDeriv_sq_sum_le`: squared Euclidean Lipschitz bound for
  three-component piecewise-differentiable maps on `Set.Icc a b`.
- `Papers.arxiv_2401_17182.continuous_filterF`,
  `Papers.arxiv_2401_17182.continuous_filterG`,
  `Papers.arxiv_2401_17182.continuous_filterW`: global continuity of the filter functions.
- `Papers.arxiv_2401_17182.abs_deriv_filterF_le`,
  `Papers.arxiv_2401_17182.abs_deriv_filterG_le`,
  `Papers.arxiv_2401_17182.abs_deriv_filterW_le`: derivative bounds away from `1/(2κ̃)` & `1/κ̃`.
- `Papers.arxiv_2401_17182.norm_flagState_sub_le`,
  `Papers.arxiv_2401_17182.norm_flagState_sub_le_of_le`,
  `Papers.arxiv_2401_17182.re_inner_flagState_ge`: $O(\kappa)$-Lipschitz continuity of `flagState`
  and inner-product lower bound.
- `Papers.arxiv_2401_17182.filterF_sub_sq_add_filterG_sub_sq_le`: relative squared filter
  difference bound.
- `Papers.arxiv_2401_17182.sum_inv_sq_phaseError_filter_lt`,
  `Papers.arxiv_2401_17182.sum_inv_sq_wrappedPhaseError_filter_lt`: inverse-square tail sums for
  poor eigenvalue approximations.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.17182v1`), and
  `\label{appd: sum over k for poor eigenvalue approximation}` (all proved under standard Lean
  axioms).

## Formalization Notes

- In `\label{appd: sum over k for poor eigenvalue approximation}`, the condition
  `|k - λ_j t₀ / (2π)| ≥ 1` has both an upper branch `k ≥ ⌈λ_j t₀ / (2π)⌉ + 1` and a lower branch
  `k ≤ ⌊λ_j t₀ / (2π)⌋ - 1`; including both branches yields `< 1 / 12` for the two-sided sum
  `sum_inv_sq_phaseError_filter_lt` (while the one-sided wrapped branch yields `< 1 / 24` in
  `sum_inv_sq_wrappedPhaseError_filter_lt`).
-/

public section

open scoped BigOperators ComplexInnerProductSpace

namespace Papers.arxiv_2401_17182

/-! ### Piecewise-Differentiable Mean Value Theorem Bounds -/

private lemma interval_abs_sub_le {f f' : ℝ → ℝ} {u v M : ℝ}
    (huv : u ≤ v) (hcont : ContinuousOn f (Set.Icc u v))
    (hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Ioo u v, |f' t| ≤ M) :
    |f v - f u| ≤ M * (v - u) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hvu : 0 < v - u := sub_pos.mpr hlt
    have hdiff : f v - f u = f' c * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ hvu.ne']
    rw [hdiff, abs_mul, abs_of_pos hvu]
    exact mul_le_mul_of_nonneg_right (hbound c hc) hvu.le

private lemma piecewiseDeriv_abs_sub_le_of_le {f f' : ℝ → ℝ} {a t₁ t₂ b M : ℝ}
    (hat₁ : a < t₁) (ht₁₂ : t₁ < t₂) (ht₂b : t₂ < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, |f' t| ≤ M)
    {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    |f y - f x| ≤ M * (y - x) := by
  have hadj : ∀ m u₀ v₀,
      (∀ u v, u₀ ≤ u → u ≤ v → v ≤ m → |f v - f u| ≤ M * (v - u)) →
      (∀ u v, m ≤ u → u ≤ v → v ≤ v₀ → |f v - f u| ≤ M * (v - u)) →
      ∀ u v, u₀ ≤ u → u ≤ v → v ≤ v₀ → |f v - f u| ≤ M * (v - u) := by
    intro m u₀ v₀ hL hR u v hu huv hv
    rcases le_or_gt v m with hvm | hmv
    · exact hL u v hu huv hvm
    · rcases le_or_gt u m with hum | hmu
      · calc |f v - f u|
            = |(f v - f m) + (f m - f u)| := by ring_nf
          _ ≤ |f v - f m| + |f m - f u| := abs_add_le _ _
          _ ≤ M * (v - m) + M * (m - u) :=
              add_le_add (hR m v le_rfl hmv.le hv) (hL u m hu hum le_rfl)
          _ = M * (v - u) := by ring
      · exact hR u v hmu.le huv hv
  have hp1 : ∀ u v, a ≤ u → u ≤ v → v ≤ t₁ → |f v - f u| ≤ M * (v - u) := fun u v hau huv hvt₁ ↦
    interval_abs_sub_le huv
      (hcont.mono (Set.Icc_subset_Icc hau (hvt₁.trans (ht₁₂.trans ht₂b).le)))
      (fun t ht ↦ hderiv t (Or.inl (Or.inl (Set.Ioo_subset_Ioo hau hvt₁ ht))))
      (fun t ht ↦ hbound t (Or.inl (Or.inl (Set.Ioo_subset_Ioo hau hvt₁ ht))))
  have hp2 : ∀ u v, t₁ ≤ u → u ≤ v → v ≤ t₂ → |f v - f u| ≤ M * (v - u) := fun u v ht₁u huv hvt₂ ↦
    interval_abs_sub_le huv
      (hcont.mono (Set.Icc_subset_Icc (hat₁.le.trans ht₁u) (hvt₂.trans ht₂b.le)))
      (fun t ht ↦ hderiv t (Or.inl (Or.inr (Set.Ioo_subset_Ioo ht₁u hvt₂ ht))))
      (fun t ht ↦ hbound t (Or.inl (Or.inr (Set.Ioo_subset_Ioo ht₁u hvt₂ ht))))
  have hp3 : ∀ u v, t₂ ≤ u → u ≤ v → v ≤ b → |f v - f u| ≤ M * (v - u) := fun u v ht₂u huv hvb ↦
    interval_abs_sub_le huv
      (hcont.mono (Set.Icc_subset_Icc ((hat₁.trans ht₁₂).le.trans ht₂u) hvb))
      (fun t ht ↦ hderiv t (Or.inr (Set.Ioo_subset_Ioo ht₂u hvb ht)))
      (fun t ht ↦ hbound t (Or.inr (Set.Ioo_subset_Ioo ht₂u hvb ht)))
  exact hadj t₂ a b (hadj t₁ a t₂ hp1 hp2) hp3 x y hax hxy hyb


/-- If `f : ℝ → ℝ` is continuous on `Set.Icc a b` with `a < t₁ < t₂ < b` and has derivative `f'`
on `Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b` with `|f' t| ≤ M` (`0 ≤ M`), then
`|f x - f y| ≤ M * |x - y|` for all `x, y ∈ Set.Icc a b`. -/
theorem piecewiseDeriv_abs_sub_le {f f' : ℝ → ℝ} {a t₁ t₂ b M : ℝ}
    (hat₁ : a < t₁) (ht₁₂ : t₁ < t₂) (ht₂b : t₂ < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, |f' t| ≤ M)
    (_hM : 0 ≤ M) {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |f x - f y| ≤ M * |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact piecewiseDeriv_abs_sub_le_of_le hat₁ ht₁₂ ht₂b hcont hderiv hbound hx.1 hxy hy.2
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact piecewiseDeriv_abs_sub_le_of_le hat₁ ht₁₂ ht₂b hcont hderiv hbound hy.1 hyx hx.2

/-- Squared Euclidean Lipschitz bound on `Set.Icc a b` for three real-valued functions
`f₁, f₂, f₃` continuous on `Set.Icc a b` and differentiable on
`Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b` with derivative bounds `M₁, M₂, M₃ ≥ 0`. -/
theorem piecewiseDeriv_sq_sum_le {f₁ f₁' f₂ f₂' f₃ f₃' : ℝ → ℝ} {a t₁ t₂ b M₁ M₂ M₃ : ℝ}
    (hat₁ : a < t₁) (ht₁₂ : t₁ < t₂) (ht₂b : t₂ < b)
    (hcont₁ : ContinuousOn f₁ (Set.Icc a b))
    (hderiv₁ : ∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, HasDerivAt f₁ (f₁' t) t)
    (hbound₁ : ∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, |f₁' t| ≤ M₁)
    (hM₁ : 0 ≤ M₁)
    (hcont₂ : ContinuousOn f₂ (Set.Icc a b))
    (hderiv₂ : ∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, HasDerivAt f₂ (f₂' t) t)
    (hbound₂ : ∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, |f₂' t| ≤ M₂)
    (hM₂ : 0 ≤ M₂)
    (hcont₃ : ContinuousOn f₃ (Set.Icc a b))
    (hderiv₃ : ∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, HasDerivAt f₃ (f₃' t) t)
    (hbound₃ : ∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, |f₃' t| ≤ M₃)
    (hM₃ : 0 ≤ M₃)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    (f₁ x - f₁ y) ^ 2 + (f₂ x - f₂ y) ^ 2 + (f₃ x - f₃ y) ^ 2 ≤
      (M₁ ^ 2 + M₂ ^ 2 + M₃ ^ 2) * (x - y) ^ 2 := by
  have hcomp : ∀ (g g' : ℝ → ℝ) (M : ℝ),
      ContinuousOn g (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, HasDerivAt g (g' t) t) →
      (∀ t ∈ Set.Ioo a t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, |g' t| ≤ M) →
      0 ≤ M → (g x - g y) ^ 2 ≤ M ^ 2 * (x - y) ^ 2 := by
    intro g g' M hc hd hb hM
    have h := piecewiseDeriv_abs_sub_le hat₁ ht₁₂ ht₂b hc hd hb hM hx hy
    have hsq : |g x - g y| ^ 2 ≤ (M * |x - y|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs, mul_pow] using hsq
  have hd₁ := hcomp f₁ f₁' M₁ hcont₁ hderiv₁ hbound₁ hM₁
  have hd₂ := hcomp f₂ f₂' M₂ hcont₂ hderiv₂ hbound₂ hM₂
  have hd₃ := hcomp f₃ f₃' M₃ hcont₃ hderiv₃ hbound₃ hM₃
  linarith

/-! ### Continuity and Derivative Bounds for Filter Functions -/

private lemma filterF_of_le_half {κTilde lam : ℝ} (h : lam ≤ 1 / (2 * κTilde)) :
    filterF κTilde lam = 0 := by
  rw [filterF_def]; split_ifs; rfl

private lemma filterF_of_half_le_of_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h1 : 1 / (2 * κTilde) ≤ lam) (h2 : lam ≤ 1 / κTilde) :
    filterF κTilde lam = -(1 / 2) * Real.cos (Real.pi * κTilde * lam) := by
  rw [filterF_def]
  split_ifs with ha
  · have hlam : lam = 1 / (2 * κTilde) := le_antisymm ha h1
    rw [hlam, show Real.pi * κTilde * (1 / (2 * κTilde)) = Real.pi / 2 by field_simp [hκ.ne'],
      Real.cos_pi_div_two]
    ring
  · rfl

private lemma filterF_of_one_div_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h2 : 1 / κTilde ≤ lam) :
    filterF κTilde lam = 1 / (2 * κTilde * lam) := by
  have h12 : 1 / (2 * κTilde) < 1 / κTilde := one_div_lt_one_div_of_lt hκ (by linarith)
  rw [filterF_def]
  split_ifs with ha hb
  · linarith
  · have hlam : lam = 1 / κTilde := le_antisymm hb h2
    rw [hlam, show Real.pi * κTilde * (1 / κTilde) = Real.pi by field_simp [hκ.ne'], Real.cos_pi]
    field_simp [hκ.ne']
  · rfl

private lemma filterG_of_le_half {κTilde lam : ℝ} (h : lam ≤ 1 / (2 * κTilde)) :
    filterG κTilde lam = 1 / 2 := by
  rw [filterG_def]; split_ifs; rfl

private lemma filterG_of_half_le_of_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h1 : 1 / (2 * κTilde) ≤ lam) (h2 : lam ≤ 1 / κTilde) :
    filterG κTilde lam = (1 / 2) * Real.sin (Real.pi * κTilde * lam) := by
  rw [filterG_def]
  split_ifs with ha
  · have hlam : lam = 1 / (2 * κTilde) := le_antisymm ha h1
    rw [hlam, show Real.pi * κTilde * (1 / (2 * κTilde)) = Real.pi / 2 by field_simp [hκ.ne'],
      Real.sin_pi_div_two]
    ring
  · rfl

private lemma filterG_of_one_div_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h2 : 1 / κTilde ≤ lam) :
    filterG κTilde lam = 0 := by
  have h12 : 1 / (2 * κTilde) < 1 / κTilde := one_div_lt_one_div_of_lt hκ (by linarith)
  rw [filterG_def]
  split_ifs with ha hb
  · linarith
  · have hlam : lam = 1 / κTilde := le_antisymm hb h2
    rw [hlam, show Real.pi * κTilde * (1 / κTilde) = Real.pi by field_simp [hκ.ne'],
      Real.sin_pi, mul_zero]
  · rfl

private lemma filterF_sq_add_filterG_sq_of_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h2 : lam ≤ 1 / κTilde) :
    filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2 = 1 / 4 := by
  rcases le_or_gt lam (1 / (2 * κTilde)) with h1 | h1
  · rw [filterF_of_le_half h1, filterG_of_le_half h1]; norm_num
  · rw [filterF_of_half_le_of_le hκ h1.le h2, filterG_of_half_le_of_le hκ h1.le h2]
    calc (-(1 / 2) * Real.cos (Real.pi * κTilde * lam)) ^ 2 +
          ((1 / 2) * Real.sin (Real.pi * κTilde * lam)) ^ 2
        = (1 / 4) * (Real.cos (Real.pi * κTilde * lam) ^ 2 +
            Real.sin (Real.pi * κTilde * lam) ^ 2) := by ring
      _ = 1 / 4 := by rw [Real.cos_sq_add_sin_sq]; ring

private lemma filterW_of_le_one_div {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h2 : lam ≤ 1 / κTilde) :
    filterW κTilde lam = Real.sqrt (3 / 4) := by
  rw [filterW_def]
  have hsq := filterF_sq_add_filterG_sq_of_le hκ h2
  have hsub : 1 - filterF κTilde lam ^ 2 - filterG κTilde lam ^ 2 = 3 / 4 := by linarith
  rw [hsub]

private lemma filterW_of_one_div_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h2 : 1 / κTilde ≤ lam) :
    filterW κTilde lam = Real.sqrt (1 - 1 / (4 * κTilde ^ 2 * lam ^ 2)) := by
  rw [filterW_def, filterF_of_one_div_le hκ h2, filterG_of_one_div_le hκ h2]
  congr 1; ring

private lemma continuous_of_three_pieces {f : ℝ → ℝ} {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (hc1 : ContinuousOn f (Set.Iic t₁)) (hc2 : ContinuousOn f (Set.Icc t₁ t₂))
    (hc3 : ContinuousOn f (Set.Ici t₂)) : Continuous f := by
  have hunion : Set.Iic t₁ ∪ Set.Icc t₁ t₂ = Set.Iic t₂ := by
    rw [Set.Iic_union_Icc (min_le_left _ _), max_eq_right h12]
  have hc12 : ContinuousOn f (Set.Iic t₂) :=
    hunion ▸ hc1.union_of_isClosed hc2 isClosed_Iic isClosed_Icc
  rw [← continuousOn_univ, ← Set.Iic_union_Ici]
  exact hc12.union_of_isClosed hc3 isClosed_Iic isClosed_Ici

/-- Global continuity of the well-conditioned filter amplitude `filterF κTilde` for `0 < κTilde`. -/
theorem continuous_filterF {κTilde : ℝ} (hκ : 0 < κTilde) : Continuous (filterF κTilde) := by
  have h12 : 1 / (2 * κTilde) ≤ 1 / κTilde := one_div_le_one_div_of_le hκ (by linarith)
  refine continuous_of_three_pieces h12
    (continuousOn_const.congr fun _ hx ↦ filterF_of_le_half hx) ?_ ?_
  · have hcont : Continuous (fun x : ℝ ↦ -(1 / 2) * Real.cos (Real.pi * κTilde * x)) := by fun_prop
    exact hcont.continuousOn.congr (fun _ hx ↦ filterF_of_half_le_of_le hκ hx.1 hx.2)
  · have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (2 * κTilde * x)) (Set.Ici (1 / κTilde)) := by
      refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) (fun x hx ↦ ?_)
      have hx_pos : 0 < x := lt_of_lt_of_le (one_div_pos.mpr hκ) hx
      exact (by positivity : 0 < 2 * κTilde * x).ne'
    exact hcont.congr (fun _ hx ↦ filterF_of_one_div_le hκ hx)

/-- Global continuity of the ill-conditioned filter amplitude `filterG κTilde` for `0 < κTilde`. -/
theorem continuous_filterG {κTilde : ℝ} (hκ : 0 < κTilde) : Continuous (filterG κTilde) := by
  have h12 : 1 / (2 * κTilde) ≤ 1 / κTilde := one_div_le_one_div_of_le hκ (by linarith)
  refine continuous_of_three_pieces h12
    (continuousOn_const.congr fun _ hx ↦ filterG_of_le_half hx) ?_
    (continuousOn_const.congr fun _ hx ↦ filterG_of_one_div_le hκ hx)
  have hcont : Continuous (fun x : ℝ ↦ (1 / 2) * Real.sin (Real.pi * κTilde * x)) := by fun_prop
  exact hcont.continuousOn.congr (fun _ hx ↦ filterG_of_half_le_of_le hκ hx.1 hx.2)

/-- Global continuity of the unrotated flag amplitude `filterW κTilde` for `0 < κTilde`. -/
theorem continuous_filterW {κTilde : ℝ} (hκ : 0 < κTilde) : Continuous (filterW κTilde) := by
  have heq : filterW κTilde =
      fun lam ↦ Real.sqrt (1 - filterF κTilde lam ^ 2 - filterG κTilde lam ^ 2) :=
    funext (filterW_def κTilde)
  rw [heq]
  exact ((continuous_const.sub ((continuous_filterF hκ).pow 2)).sub
    ((continuous_filterG hκ).pow 2)).sqrt

private lemma hasDerivAt_filterF_of_ne {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h1 : lam ≠ 1 / (2 * κTilde)) (h2 : lam ≠ 1 / κTilde) :
    ∃ f', HasDerivAt (filterF κTilde) f' lam ∧ |f'| ≤ (Real.pi / 2) * κTilde := by
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · refine ⟨0, ?_, by rw [abs_zero]; positivity⟩
    exact (hasDerivAt_const lam (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt1) fun _ hx ↦ filterF_of_le_half hx.le)
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · refine ⟨(Real.pi / 2) * κTilde * Real.sin (Real.pi * κTilde * lam), ?_, ?_⟩
      · have hev : filterF κTilde =ᶠ[nhds lam]
            fun x ↦ -(1 / 2) * Real.cos (Real.pi * κTilde * x) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩) fun _ hx ↦
            filterF_of_half_le_of_le hκ hx.1.le hx.2.le
        have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * κTilde * x) (Real.pi * κTilde) lam := by
          simpa using (hasDerivAt_id lam).const_mul (Real.pi * κTilde)
        have hcos : HasDerivAt (fun x : ℝ ↦ -(1 / 2) * Real.cos (Real.pi * κTilde * x))
            ((Real.pi / 2) * κTilde * Real.sin (Real.pi * κTilde * lam)) lam := by
          convert hlin.cos.const_mul (-(1 / 2 : ℝ)) using 1; ring
        exact hcos.congr_of_eventuallyEq hev
      · rw [abs_mul, abs_of_pos (by positivity : 0 < (Real.pi / 2) * κTilde)]
        calc (Real.pi / 2) * κTilde * |Real.sin (Real.pi * κTilde * lam)|
            ≤ (Real.pi / 2) * κTilde * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
          _ = (Real.pi / 2) * κTilde := mul_one _
    · have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr hκ) hgt2
      refine ⟨(2 * κTilde)⁻¹ * (-(lam ^ 2)⁻¹), ?_, ?_⟩
      · have hev : filterF κTilde =ᶠ[nhds lam] fun x ↦ (2 * κTilde)⁻¹ * x⁻¹ := by
          refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt2) fun x hx ↦ ?_
          rw [filterF_of_one_div_le hκ hx.le]; ring
        exact ((hasDerivAt_inv hlam_pos.ne').const_mul (2 * κTilde)⁻¹).congr_of_eventuallyEq hev
      · have hkl : 1 < κTilde * lam := by
          have := mul_lt_mul_of_pos_left hgt2 hκ
          rwa [mul_one_div_cancel hκ.ne'] at this
        have hkl_sq : 1 < κTilde ^ 2 * lam ^ 2 := by nlinarith
        have hk_lt : 1 / κTilde < κTilde * lam ^ 2 := by
          have := mul_lt_mul_of_pos_right hkl_sq (one_div_pos.mpr hκ)
          have h2' : κTilde ^ 2 * lam ^ 2 * (1 / κTilde) = κTilde * lam ^ 2 := by
            field_simp [hκ.ne']
          linarith
        have habs : |(2 * κTilde)⁻¹ * (-(lam ^ 2)⁻¹)| = 1 / (2 * κTilde * lam ^ 2) := by
          have hpos : 0 < 1 / (2 * κTilde * lam ^ 2) := by positivity
          rw [show (2 * κTilde)⁻¹ * (-(lam ^ 2)⁻¹) = -(1 / (2 * κTilde * lam ^ 2)) by ring,
            abs_neg, abs_of_pos hpos]
        rw [habs]
        have hle1 : 1 / (2 * κTilde * lam ^ 2) ≤ 1 / (2 * (1 / κTilde)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hle2 : 1 / (2 * (1 / κTilde)) = κTilde / 2 := by field_simp [hκ.ne']
        have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        linarith [mul_le_mul_of_nonneg_right hpi (by positivity : 0 ≤ κTilde / 2)]

private lemma hasDerivAt_filterG_of_ne {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h1 : lam ≠ 1 / (2 * κTilde)) (h2 : lam ≠ 1 / κTilde) :
    ∃ g', HasDerivAt (filterG κTilde) g' lam ∧ |g'| ≤ (Real.pi / 2) * κTilde := by
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · refine ⟨0, ?_, by rw [abs_zero]; positivity⟩
    exact (hasDerivAt_const lam (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt1) fun _ hx ↦ filterG_of_le_half hx.le)
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · refine ⟨(Real.pi / 2) * κTilde * Real.cos (Real.pi * κTilde * lam), ?_, ?_⟩
      · have hev : filterG κTilde =ᶠ[nhds lam]
            fun x ↦ (1 / 2) * Real.sin (Real.pi * κTilde * x) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩) fun _ hx ↦
            filterG_of_half_le_of_le hκ hx.1.le hx.2.le
        have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * κTilde * x) (Real.pi * κTilde) lam := by
          simpa using (hasDerivAt_id lam).const_mul (Real.pi * κTilde)
        have hsin : HasDerivAt (fun x : ℝ ↦ (1 / 2) * Real.sin (Real.pi * κTilde * x))
            ((Real.pi / 2) * κTilde * Real.cos (Real.pi * κTilde * lam)) lam := by
          convert hlin.sin.const_mul (1 / 2 : ℝ) using 1; ring
        exact hsin.congr_of_eventuallyEq hev
      · rw [abs_mul, abs_of_pos (by positivity : 0 < (Real.pi / 2) * κTilde)]
        calc (Real.pi / 2) * κTilde * |Real.cos (Real.pi * κTilde * lam)|
            ≤ (Real.pi / 2) * κTilde * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
          _ = (Real.pi / 2) * κTilde := mul_one _
    · refine ⟨0, ?_, by rw [abs_zero]; positivity⟩
      exact (hasDerivAt_const lam (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt2) fun _ hx ↦
          filterG_of_one_div_le hκ hx.le)

private lemma hasDerivAt_filterW_of_ne {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (_h1 : lam ≠ 1 / (2 * κTilde)) (h2 : lam ≠ 1 / κTilde) :
    ∃ w', HasDerivAt (filterW κTilde) w' lam ∧ |w'| ≤ κTilde / (2 * Real.sqrt 3) := by
  rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
  · refine ⟨0, ?_, by rw [abs_zero]; positivity⟩
    exact (hasDerivAt_const lam (Real.sqrt (3 / 4))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt2) fun _ hx ↦
        filterW_of_le_one_div hκ hx.le)
  · have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr hκ) hgt2
    have hkl : 1 < κTilde * lam := by
      have := mul_lt_mul_of_pos_left hgt2 hκ
      rwa [mul_one_div_cancel hκ.ne'] at this
    have hkl_sq : 1 < κTilde ^ 2 * lam ^ 2 := by nlinarith
    let u : ℝ → ℝ := fun x ↦ 1 - (4 * κTilde ^ 2)⁻¹ * (x ^ 2)⁻¹
    have hu_pos : 0 < u lam := by
      dsimp [u]
      have hdiv : 1 / (4 * κTilde ^ 2 * lam ^ 2) < 1 / 4 :=
        one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      have heq : (4 * κTilde ^ 2)⁻¹ * (lam ^ 2)⁻¹ = 1 / (4 * κTilde ^ 2 * lam ^ 2) := by ring
      linarith
    let w' : ℝ := (1 / (2 * κTilde ^ 2 * lam ^ 3)) / (2 * Real.sqrt (u lam))
    refine ⟨w', ?_, ?_⟩
    · have hev : filterW κTilde =ᶠ[nhds lam] fun x ↦ Real.sqrt (u x) := by
        refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt2) fun x hx ↦ ?_
        rw [filterW_of_one_div_le hκ hx.le]
        dsimp [u]; congr 1; ring
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * lam) lam := by
        simpa using hasDerivAt_pow 2 lam
      have hu_deriv : HasDerivAt u (1 / (2 * κTilde ^ 2 * lam ^ 3)) lam := by
        convert (hasDerivAt_const lam (1 : ℝ)).sub
          ((hsq.inv (pow_ne_zero 2 hlam_pos.ne')).const_mul (4 * κTilde ^ 2)⁻¹) using 1
        field_simp [hκ.ne', hlam_pos.ne']; ring
      exact (hu_deriv.sqrt hu_pos.ne').congr_of_eventuallyEq hev
    · have hw'_pos : 0 < w' := by positivity
      rw [abs_of_pos hw'_pos]
      have hu_eq : u lam = (4 * κTilde ^ 2 * lam ^ 2 - 1) / (2 * κTilde * lam) ^ 2 := by
        dsimp [u]; field_simp [hκ.ne', hlam_pos.ne']; ring
      have hsqrt_u : Real.sqrt (u lam) =
          Real.sqrt (4 * κTilde ^ 2 * lam ^ 2 - 1) / (2 * κTilde * lam) := by
        rw [hu_eq, Real.sqrt_div (by linarith), Real.sqrt_sq (by positivity)]
      have hw'_simp : w' =
          1 / (2 * κTilde * lam ^ 2 * Real.sqrt (4 * κTilde ^ 2 * lam ^ 2 - 1)) := by
        dsimp [w']; rw [hsqrt_u]
        have hsqrt_pos : 0 < Real.sqrt (4 * κTilde ^ 2 * lam ^ 2 - 1) :=
          Real.sqrt_pos.mpr (by linarith)
        field_simp [hκ.ne', hlam_pos.ne', hsqrt_pos.ne']
      rw [hw'_simp]
      have hk_lt : 1 / κTilde < κTilde * lam ^ 2 := by
        have := mul_lt_mul_of_pos_right hkl_sq (one_div_pos.mpr hκ)
        have h2' : κTilde ^ 2 * lam ^ 2 * (1 / κTilde) = κTilde * lam ^ 2 := by
          field_simp [hκ.ne']
        linarith
      have hsqrt_ge : Real.sqrt 3 ≤ Real.sqrt (4 * κTilde ^ 2 * lam ^ 2 - 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have hden_le : 2 * Real.sqrt 3 / κTilde ≤
          2 * κTilde * lam ^ 2 * Real.sqrt (4 * κTilde ^ 2 * lam ^ 2 - 1) := by
        rw [show 2 * Real.sqrt 3 / κTilde = 2 * (1 / κTilde) * Real.sqrt 3 by ring]
        exact mul_le_mul (by linarith) hsqrt_ge (by positivity) (by positivity)
      have hinv := one_div_le_one_div_of_le (by positivity) hden_le
      have htarget : 1 / (2 * Real.sqrt 3 / κTilde) = κTilde / (2 * Real.sqrt 3) := by
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hκ.ne', hs3]
      linarith

/-- Differentiability of `filterF κTilde` away from `1 / (2 * κTilde)` and `1 / κTilde`. -/
theorem differentiableAt_filterF {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h1 : lam ≠ 1 / (2 * κTilde)) (h2 : lam ≠ 1 / κTilde) :
    DifferentiableAt ℝ (filterF κTilde) lam :=
  let ⟨_, hd, _⟩ := hasDerivAt_filterF_of_ne hκ h1 h2
  hd.differentiableAt

/-- Derivative bound `|deriv (filterF κTilde) lam| ≤ (π / 2) * κTilde` away from
`1 / (2 * κTilde)` and `1 / κTilde`. -/
theorem abs_deriv_filterF_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h1 : lam ≠ 1 / (2 * κTilde)) (h2 : lam ≠ 1 / κTilde) :
    |deriv (filterF κTilde) lam| ≤ (Real.pi / 2) * κTilde := by
  obtain ⟨_, hd, hb⟩ := hasDerivAt_filterF_of_ne hκ h1 h2
  rwa [hd.deriv]

/-- Differentiability of `filterG κTilde` away from `1 / (2 * κTilde)` and `1 / κTilde`. -/
theorem differentiableAt_filterG {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h1 : lam ≠ 1 / (2 * κTilde)) (h2 : lam ≠ 1 / κTilde) :
    DifferentiableAt ℝ (filterG κTilde) lam :=
  let ⟨_, hd, _⟩ := hasDerivAt_filterG_of_ne hκ h1 h2
  hd.differentiableAt

/-- Derivative bound `|deriv (filterG κTilde) lam| ≤ (π / 2) * κTilde` away from
`1 / (2 * κTilde)` and `1 / κTilde`. -/
theorem abs_deriv_filterG_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h1 : lam ≠ 1 / (2 * κTilde)) (h2 : lam ≠ 1 / κTilde) :
    |deriv (filterG κTilde) lam| ≤ (Real.pi / 2) * κTilde := by
  obtain ⟨_, hd, hb⟩ := hasDerivAt_filterG_of_ne hκ h1 h2
  rwa [hd.deriv]

/-- Differentiability of `filterW κTilde` away from `1 / (2 * κTilde)` and `1 / κTilde`. -/
theorem differentiableAt_filterW {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h1 : lam ≠ 1 / (2 * κTilde)) (h2 : lam ≠ 1 / κTilde) :
    DifferentiableAt ℝ (filterW κTilde) lam :=
  let ⟨_, hd, _⟩ := hasDerivAt_filterW_of_ne hκ h1 h2
  hd.differentiableAt

/-- Derivative bound `|deriv (filterW κTilde) lam| ≤ κTilde / (2 * √3)` away from
`1 / (2 * κTilde)` and `1 / κTilde`. -/
theorem abs_deriv_filterW_le {κTilde lam : ℝ} (hκ : 0 < κTilde)
    (h1 : lam ≠ 1 / (2 * κTilde)) (h2 : lam ≠ 1 / κTilde) :
    |deriv (filterW κTilde) lam| ≤ κTilde / (2 * Real.sqrt 3) := by
  obtain ⟨_, hd, hb⟩ := hasDerivAt_filterW_of_ne hκ h1 h2
  rwa [hd.deriv]

/-! ### Global Lipschitz Continuity of `flagState` -/

private lemma filter_sum_sq_eq_one {κTilde : ℝ} (hκ : 0 < κTilde) (lam : ℝ) :
    filterF κTilde lam ^ 2 + filterG κTilde lam ^ 2 + filterW κTilde lam ^ 2 = 1 := by
  have h := norm_sub_sq_eq_of_norm_eq_one (norm_flagState hκ lam) (norm_flagState hκ lam)
  rw [sub_self, norm_zero, zero_pow two_ne_zero, re_inner_flagState] at h
  linarith

private lemma norm_flagState_sub_sq {κTilde : ℝ} (hκ : 0 < κTilde) (lam₁ lam₂ : ℝ) :
    ‖flagState κTilde lam₁ - flagState κTilde lam₂‖ ^ 2 =
      (filterF κTilde lam₁ - filterF κTilde lam₂) ^ 2 +
        (filterG κTilde lam₁ - filterG κTilde lam₂) ^ 2 +
        (filterW κTilde lam₁ - filterW κTilde lam₂) ^ 2 := by
  rw [norm_sub_sq_eq_of_norm_eq_one (norm_flagState hκ lam₁) (norm_flagState hκ lam₂),
    re_inner_flagState]
  have h1 := filter_sum_sq_eq_one hκ lam₁
  have h2 := filter_sum_sq_eq_one hκ lam₂
  linarith

private lemma filterF_max_half (κTilde lam : ℝ) :
    filterF κTilde (max (1 / (2 * κTilde)) lam) = filterF κTilde lam := by
  rcases le_total (1 / (2 * κTilde)) lam with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, filterF_of_le_half le_rfl, filterF_of_le_half h]

private lemma filterG_max_half (κTilde lam : ℝ) :
    filterG κTilde (max (1 / (2 * κTilde)) lam) = filterG κTilde lam := by
  rcases le_total (1 / (2 * κTilde)) lam with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, filterG_of_le_half le_rfl, filterG_of_le_half h]

private lemma filterW_max_half {κTilde : ℝ} (hκ : 0 < κTilde) (lam : ℝ) :
    filterW κTilde (max (1 / (2 * κTilde)) lam) = filterW κTilde lam := by
  have h12 : 1 / (2 * κTilde) ≤ 1 / κTilde := one_div_le_one_div_of_le hκ (by linarith)
  rcases le_total (1 / (2 * κTilde)) lam with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, filterW_of_le_one_div hκ h12, filterW_of_le_one_div hκ (h.trans h12)]

private lemma abs_max_sub_max_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, abs_sub_comm c y, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr (hx.trans hy))]
    linarith
  · simp [max_eq_left hx, max_eq_left hy]

private lemma filter_component_abs_sub_le {κTilde M : ℝ} (hκ : 0 < κTilde)
    {g : ℝ → ℝ} (hg_max : ∀ lam, g (max (1 / (2 * κTilde)) lam) = g lam)
    (hg_cont : Continuous g)
    (hg_deriv : ∀ lam, lam ≠ 1 / (2 * κTilde) → lam ≠ 1 / κTilde →
      DifferentiableAt ℝ g lam ∧ |deriv g lam| ≤ M)
    (hM : 0 ≤ M) (lam₁ lam₂ : ℝ) :
    |g lam₁ - g lam₂| ≤ M * |lam₁ - lam₂| := by
  let t₁ : ℝ := 1 / (2 * κTilde)
  let t₂ : ℝ := 1 / κTilde
  let b : ℝ := max (t₂ + 1) (max lam₁ lam₂ + 1)
  have hat₁ : (0 : ℝ) < t₁ := one_div_pos.mpr (by positivity)
  have ht₁₂ : t₁ < t₂ := one_div_lt_one_div_of_lt hκ (by linarith)
  have ht₂b : t₂ < b := lt_of_lt_of_le (lt_add_one t₂) (le_max_left _ _)
  have hmem : ∀ u, u ≤ max lam₁ lam₂ → max t₁ u ∈ Set.Icc 0 b := fun u hu ↦
    ⟨hat₁.le.trans (le_max_left _ _),
      max_le (ht₁₂.le.trans ht₂b.le) (hu.trans ((lt_add_one _).le.trans (le_max_right _ _)))⟩
  have hne : ∀ t ∈ Set.Ioo 0 t₁ ∪ Set.Ioo t₁ t₂ ∪ Set.Ioo t₂ b, t ≠ t₁ ∧ t ≠ t₂ := by
    rintro t ((⟨_, h⟩ | ⟨h1, h2⟩) | ⟨h, _⟩)
    · exact ⟨h.ne, (h.trans ht₁₂).ne⟩
    · exact ⟨h1.ne', h2.ne⟩
    · exact ⟨(ht₁₂.trans h).ne', h.ne'⟩
  rw [← hg_max lam₁, ← hg_max lam₂]
  have hmv := piecewiseDeriv_abs_sub_le hat₁ ht₁₂ ht₂b hg_cont.continuousOn
    (fun t ht ↦ (hg_deriv t (hne t ht).1 (hne t ht).2).1.hasDerivAt)
    (fun t ht ↦ (hg_deriv t (hne t ht).1 (hne t ht).2).2)
    hM (hmem lam₁ (le_max_left _ _)) (hmem lam₂ (le_max_right _ _))
  exact hmv.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le t₁ lam₁ lam₂) hM)

private lemma filterF_abs_sub_le {κTilde : ℝ} (hκ : 0 < κTilde) (lam₁ lam₂ : ℝ) :
    |filterF κTilde lam₁ - filterF κTilde lam₂| ≤ (Real.pi / 2) * κTilde * |lam₁ - lam₂| :=
  filter_component_abs_sub_le hκ (filterF_max_half κTilde) (continuous_filterF hκ)
    (fun _ h1 h2 ↦ ⟨differentiableAt_filterF hκ h1 h2, abs_deriv_filterF_le hκ h1 h2⟩)
    (by positivity) lam₁ lam₂

private lemma filterG_abs_sub_le {κTilde : ℝ} (hκ : 0 < κTilde) (lam₁ lam₂ : ℝ) :
    |filterG κTilde lam₁ - filterG κTilde lam₂| ≤ (Real.pi / 2) * κTilde * |lam₁ - lam₂| :=
  filter_component_abs_sub_le hκ (filterG_max_half κTilde) (continuous_filterG hκ)
    (fun _ h1 h2 ↦ ⟨differentiableAt_filterG hκ h1 h2, abs_deriv_filterG_le hκ h1 h2⟩)
    (by positivity) lam₁ lam₂

private lemma filterW_abs_sub_le {κTilde : ℝ} (hκ : 0 < κTilde) (lam₁ lam₂ : ℝ) :
    |filterW κTilde lam₁ - filterW κTilde lam₂| ≤
      (κTilde / (2 * Real.sqrt 3)) * |lam₁ - lam₂| :=
  filter_component_abs_sub_le hκ (filterW_max_half hκ) (continuous_filterW hκ)
    (fun _ h1 h2 ↦ ⟨differentiableAt_filterW hκ h1 h2, abs_deriv_filterW_le hκ h1 h2⟩)
    (by positivity) lam₁ lam₂

/-- Global Lipschitz continuity of the controlled-rotation flag state `flagState κTilde`:
`‖flagState κTilde lam₁ - flagState κTilde lam₂‖ ≤ √((6π² + 1) / 12) * κTilde * |lam₁ - lam₂|`
for all `0 < κTilde` and `lam₁, lam₂ : ℝ`. -/
theorem norm_flagState_sub_le {κTilde : ℝ} (hκ : 0 < κTilde) (lam₁ lam₂ : ℝ) :
    ‖flagState κTilde lam₁ - flagState κTilde lam₂‖ ≤
      Real.sqrt ((6 * Real.pi ^ 2 + 1) / 12) * κTilde * |lam₁ - lam₂| := by
  have hF : (filterF κTilde lam₁ - filterF κTilde lam₂) ^ 2 ≤
      ((Real.pi / 2) * κTilde) ^ 2 * (lam₁ - lam₂) ^ 2 := by
    simpa [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (filterF_abs_sub_le hκ lam₁ lam₂) 2
  have hG : (filterG κTilde lam₁ - filterG κTilde lam₂) ^ 2 ≤
      ((Real.pi / 2) * κTilde) ^ 2 * (lam₁ - lam₂) ^ 2 := by
    simpa [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (filterG_abs_sub_le hκ lam₁ lam₂) 2
  have hW : (filterW κTilde lam₁ - filterW κTilde lam₂) ^ 2 ≤
      (κTilde / (2 * Real.sqrt 3)) ^ 2 * (lam₁ - lam₂) ^ 2 := by
    simpa [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (filterW_abs_sub_le hκ lam₁ lam₂) 2
  have hconst : ((Real.pi / 2) * κTilde) ^ 2 + ((Real.pi / 2) * κTilde) ^ 2 +
      (κTilde / (2 * Real.sqrt 3)) ^ 2 = ((6 * Real.pi ^ 2 + 1) / 12) * κTilde ^ 2 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc ((Real.pi / 2) * κTilde) ^ 2 + ((Real.pi / 2) * κTilde) ^ 2 +
          (κTilde / (2 * Real.sqrt 3)) ^ 2
        = (Real.pi ^ 2 / 2 + 1 / (4 * Real.sqrt 3 ^ 2)) * κTilde ^ 2 := by ring
      _ = ((6 * Real.pi ^ 2 + 1) / 12) * κTilde ^ 2 := by rw [hs3]; ring
  have hsq : ‖flagState κTilde lam₁ - flagState κTilde lam₂‖ ^ 2 ≤
      ((6 * Real.pi ^ 2 + 1) / 12) * κTilde ^ 2 * (lam₁ - lam₂) ^ 2 := by
    rw [norm_flagState_sub_sq hκ]
    linarith [show ((Real.pi / 2) * κTilde) ^ 2 * (lam₁ - lam₂) ^ 2 +
      ((Real.pi / 2) * κTilde) ^ 2 * (lam₁ - lam₂) ^ 2 +
      (κTilde / (2 * Real.sqrt 3)) ^ 2 * (lam₁ - lam₂) ^ 2 =
      ((6 * Real.pi ^ 2 + 1) / 12) * κTilde ^ 2 * (lam₁ - lam₂) ^ 2 by
      rw [← add_mul, ← add_mul, hconst]]
  calc ‖flagState κTilde lam₁ - flagState κTilde lam₂‖
      = Real.sqrt (‖flagState κTilde lam₁ - flagState κTilde lam₂‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((6 * Real.pi ^ 2 + 1) / 12) * κTilde ^ 2 * (lam₁ - lam₂) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((6 * Real.pi ^ 2 + 1) / 12) * κTilde * |lam₁ - lam₂| := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq hκ.le, Real.sqrt_sq_eq_abs]

/-- Global Lipschitz bound for `flagState κTilde` parameterized by `κTilde ≤ Cκ * κ`. -/
theorem norm_flagState_sub_le_of_le {κ κTilde Cκ : ℝ} (hκTilde : 0 < κTilde)
    (hbound : κTilde ≤ Cκ * κ) (lam₁ lam₂ : ℝ) :
    ‖flagState κTilde lam₁ - flagState κTilde lam₂‖ ≤
      Real.sqrt ((6 * Real.pi ^ 2 + 1) / 12) * Cκ * κ * |lam₁ - lam₂| := by
  have h := norm_flagState_sub_le hκTilde lam₁ lam₂
  have hmul : Real.sqrt ((6 * Real.pi ^ 2 + 1) / 12) * κTilde * |lam₁ - lam₂| ≤
      Real.sqrt ((6 * Real.pi ^ 2 + 1) / 12) * (Cκ * κ) * |lam₁ - lam₂| :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)) (abs_nonneg _)
  linarith

/-- Quadratic lower bound on the real part of the inner product `⟪flagState κTilde lam₁,
flagState κTilde lam₂⟫` for `0 < κTilde`. -/
theorem re_inner_flagState_ge {κTilde : ℝ} (hκ : 0 < κTilde) (lam₁ lam₂ : ℝ) :
    1 - (6 * Real.pi ^ 2 + 1) / 24 * κTilde ^ 2 * (lam₁ - lam₂) ^ 2 ≤
      Complex.re ⟪flagState κTilde lam₁, flagState κTilde lam₂⟫ := by
  have hnorm := norm_sub_sq_eq_of_norm_eq_one (norm_flagState hκ lam₁) (norm_flagState hκ lam₂)
  have hlip := norm_flagState_sub_le hκ lam₁ lam₂
  have hsq : ‖flagState κTilde lam₁ - flagState κTilde lam₂‖ ^ 2 ≤
      ((6 * Real.pi ^ 2 + 1) / 12) * κTilde ^ 2 * (lam₁ - lam₂) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have h2 : (Real.sqrt ((6 * Real.pi ^ 2 + 1) / 12) * κTilde * |lam₁ - lam₂|) ^ 2 =
        ((6 * Real.pi ^ 2 + 1) / 12) * κTilde ^ 2 * (lam₁ - lam₂) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    linarith
  linarith

/-! ### Relative Squared Filter-Difference Bound -/

private lemma filterF_sub_sq_add_filterG_sub_sq_lipschitz {κTilde : ℝ} (hκ : 0 < κTilde)
    (lam₁ lam₂ : ℝ) :
    (filterF κTilde lam₁ - filterF κTilde lam₂) ^ 2 +
        (filterG κTilde lam₁ - filterG κTilde lam₂) ^ 2 ≤
      (Real.pi ^ 2 / 2) * κTilde ^ 2 * (lam₁ - lam₂) ^ 2 := by
  have hF : (filterF κTilde lam₁ - filterF κTilde lam₂) ^ 2 ≤
      ((Real.pi / 2) * κTilde) ^ 2 * (lam₁ - lam₂) ^ 2 := by
    simpa [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (filterF_abs_sub_le hκ lam₁ lam₂) 2
  have hG : (filterG κTilde lam₁ - filterG κTilde lam₂) ^ 2 ≤
      ((Real.pi / 2) * κTilde) ^ 2 * (lam₁ - lam₂) ^ 2 := by
    simpa [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (filterG_abs_sub_le hκ lam₁ lam₂) 2
  linarith

/-- Relative squared filter-difference bound: for all `0 < κTilde` and `lam₁, lam₂ : ℝ`,
`(filterF κTilde lam₁ - filterF κTilde lam₂)^2 + (filterG κTilde lam₁ - filterG κTilde lam₂)^2 ≤
16 * π^2 * κTilde^2 * (lam₁ - lam₂)^2 * (filterF κTilde lam₂^2 + filterG κTilde lam₂^2)`. -/
theorem filterF_sub_sq_add_filterG_sub_sq_le {κTilde : ℝ} (hκ : 0 < κTilde)
    (lam₁ lam₂ : ℝ) :
    (filterF κTilde lam₁ - filterF κTilde lam₂) ^ 2 +
        (filterG κTilde lam₁ - filterG κTilde lam₂) ^ 2 ≤
      16 * Real.pi ^ 2 * κTilde ^ 2 * (lam₁ - lam₂) ^ 2 *
        (filterF κTilde lam₂ ^ 2 + filterG κTilde lam₂ ^ 2) := by
  let m : ℝ := 1 / κTilde
  have hm_pos : 0 < m := one_div_pos.mpr hκ
  have hkm : κTilde * m = 1 := mul_one_div_cancel hκ.ne'
  rcases le_or_gt lam₂ m with hlam₂ | hlam₂
  · rw [filterF_sq_add_filterG_sq_of_le hκ hlam₂]
    have hlip := filterF_sub_sq_add_filterG_sub_sq_lipschitz hκ lam₁ lam₂
    have hmul : (Real.pi ^ 2 / 2) * (κTilde ^ 2 * (lam₁ - lam₂) ^ 2) ≤
        (4 * Real.pi ^ 2) * (κTilde ^ 2 * (lam₁ - lam₂) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Real.pi]) (by positivity)
    linarith
  · have hlam₂_pos : 0 < lam₂ := lt_trans hm_pos hlam₂
    rw [filterF_of_one_div_le hκ hlam₂.le, filterG_of_one_div_le hκ hlam₂.le]
    have hrhs : 16 * Real.pi ^ 2 * κTilde ^ 2 * (lam₁ - lam₂) ^ 2 *
        ((1 / (2 * κTilde * lam₂)) ^ 2 + 0 ^ 2) =
        4 * Real.pi ^ 2 * ((lam₁ - lam₂) / lam₂) ^ 2 := by
      field_simp [hκ.ne', hlam₂_pos.ne']; ring
    rw [hrhs]
    have htail : ∀ x, m ≤ x →
        (filterF κTilde x - 1 / (2 * κTilde * lam₂)) ^ 2 + (filterG κTilde x - 0) ^ 2 =
          (x - lam₂) ^ 2 / (4 * κTilde ^ 2 * x ^ 2 * lam₂ ^ 2) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx
      rw [filterF_of_one_div_le hκ hx, filterG_of_one_div_le hκ hx]
      field_simp [hκ.ne', hx_pos.ne', hlam₂_pos.ne']; ring
    have hpi_sq : 1 ≤ Real.pi ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.two_le_pi 2
      linarith only [h]
    rcases le_or_gt m lam₁ with hlam₁ | hlam₁
    · rw [htail lam₁ hlam₁]
      have hkl : 1 ≤ κTilde * lam₁ := by linarith [mul_le_mul_of_nonneg_left hlam₁ hκ.le]
      have hkl_sq : 1 ≤ (κTilde * lam₁) ^ 2 := one_le_pow₀ hkl
      have hden : lam₂ ^ 2 ≤ 4 * κTilde ^ 2 * lam₁ ^ 2 * lam₂ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (by linarith only [hkl_sq] :
          (1 : ℝ) ≤ 4 * (κTilde * lam₁) ^ 2) (sq_nonneg lam₂)
        linarith only [h1, show lam₂ ^ 2 * (4 * (κTilde * lam₁) ^ 2) =
          4 * κTilde ^ 2 * lam₁ ^ 2 * lam₂ ^ 2 by ring]
      have h1 : (lam₁ - lam₂) ^ 2 / (4 * κTilde ^ 2 * lam₁ ^ 2 * lam₂ ^ 2) ≤
          ((lam₁ - lam₂) / lam₂) ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hlam₂_pos) hden
      exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hpi_sq]))
    · have hf₁_nonneg : 0 ≤ filterF κTilde lam₁ := filterF_nonneg hκ
      have hf₁_le : filterF κTilde lam₁ ≤ 1 / 2 := by
        have hsq := filterF_sq_add_filterG_sq_le_one_fourth hκ (lam := lam₁)
        nlinarith [sq_nonneg (filterG κTilde lam₁)]
      have hf₂_le : 1 / (2 * κTilde * lam₂) ≤ 1 / 2 := by
        have hkl : 1 ≤ κTilde * lam₂ := by linarith [mul_le_mul_of_nonneg_left hlam₂.le hκ.le]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hfm : filterF κTilde m = 1 / 2 := by
        rw [filterF_of_one_div_le hκ le_rfl,
          show 2 * κTilde * m = 2 by linear_combination 2 * hkm]
      have hgm : filterG κTilde m = 0 := filterG_of_one_div_le hκ le_rfl
      have hf_split : (filterF κTilde lam₁ - 1 / (2 * κTilde * lam₂)) ^ 2 ≤
          (filterF κTilde lam₁ - filterF κTilde m) ^ 2 +
            (filterF κTilde m - 1 / (2 * κTilde * lam₂)) ^ 2 := by
        rw [hfm]
        linarith only [mul_nonneg (sub_nonneg.mpr hf₁_le) (sub_nonneg.mpr hf₂_le)]
      have hm_tail : (filterF κTilde m - 1 / (2 * κTilde * lam₂)) ^ 2 ≤
          ((lam₁ - lam₂) / lam₂) ^ 2 / 4 := by
        have h := htail m le_rfl
        rw [hgm, sub_zero, zero_pow two_ne_zero, add_zero] at h
        have hkm_sq : 4 * κTilde ^ 2 * m ^ 2 * lam₂ ^ 2 = 4 * lam₂ ^ 2 := by
          calc 4 * κTilde ^ 2 * m ^ 2 * lam₂ ^ 2 = 4 * (κTilde * m) ^ 2 * lam₂ ^ 2 := by ring
            _ = 4 * lam₂ ^ 2 := by rw [hkm]; ring
        have hnum : (m - lam₂) ^ 2 ≤ (lam₁ - lam₂) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ lam₂ - m)
            (by linarith : lam₂ - m ≤ lam₂ - lam₁) 2
          linarith only [h1, show (lam₂ - m) ^ 2 = (m - lam₂) ^ 2 by ring,
            show (lam₂ - lam₁) ^ 2 = (lam₁ - lam₂) ^ 2 by ring]
        rw [h, hkm_sq, show ((lam₁ - lam₂) / lam₂) ^ 2 / 4 =
          (lam₁ - lam₂) ^ 2 / (4 * lam₂ ^ 2) by ring]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      rcases le_or_gt lam₂ (2 * m) with h2m | h2m
      · have hlip_m := filterF_sub_sq_add_filterG_sub_sq_lipschitz hκ lam₁ m
        have hk_diff : κTilde * (m - lam₁) ≤ 2 * ((lam₂ - lam₁) / lam₂) := by
          have h1 : κTilde * (m - lam₁) = (m - lam₁) / m := by dsimp [m]; field_simp [hκ.ne']
          have h2 : (m - lam₁) / m ≤ (lam₂ - lam₁) / m :=
            div_le_div_of_nonneg_right (by linarith) hm_pos.le
          have h3 : (lam₂ - lam₁) / m ≤ (lam₂ - lam₁) / (lam₂ / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          linarith [show (lam₂ - lam₁) / (lam₂ / 2) = 2 * ((lam₂ - lam₁) / lam₂) by ring]
        have hsq_k : κTilde ^ 2 * (lam₁ - m) ^ 2 ≤ 4 * ((lam₁ - lam₂) / lam₂) ^ 2 := by
          have h1 := pow_le_pow_left₀ (mul_nonneg hκ.le (sub_nonneg.mpr hlam₁.le)) hk_diff 2
          linarith only [h1, show (κTilde * (m - lam₁)) ^ 2 = κTilde ^ 2 * (lam₁ - m) ^ 2 by ring,
            show (2 * ((lam₂ - lam₁) / lam₂)) ^ 2 = 4 * ((lam₁ - lam₂) / lam₂) ^ 2 by ring]
        have hlip_scaled : (filterF κTilde lam₁ - filterF κTilde m) ^ 2 +
            (filterG κTilde lam₁ - filterG κTilde m) ^ 2 ≤
            2 * Real.pi ^ 2 * ((lam₁ - lam₂) / lam₂) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hsq_k (by positivity : 0 ≤ Real.pi ^ 2 / 2)
          linarith only [hlip_m, hmul]
        have hg_eq : (filterG κTilde lam₁ - 0) ^ 2 =
            (filterG κTilde lam₁ - filterG κTilde m) ^ 2 := by rw [hgm]
        calc (filterF κTilde lam₁ - 1 / (2 * κTilde * lam₂)) ^ 2 + (filterG κTilde lam₁ - 0) ^ 2
            ≤ (2 * Real.pi ^ 2 + 1 / 4) * ((lam₁ - lam₂) / lam₂) ^ 2 := by
              linarith only [hf_split, hg_eq, hlip_scaled, hm_tail]
          _ ≤ 4 * Real.pi ^ 2 * ((lam₁ - lam₂) / lam₂) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith only [hpi_sq]) (sq_nonneg _)
      · have hfg_le := filterF_sq_add_filterG_sq_le_one_fourth hκ (lam := lam₁)
        have hleft : (filterF κTilde lam₁ - filterF κTilde m) ^ 2 +
            (filterG κTilde lam₁ - 0) ^ 2 ≤ 1 / 2 := by
          rw [hfm]; linarith only [hfg_le, hf₁_nonneg]
        have hratio_gt : 1 / 2 < (lam₂ - lam₁) / lam₂ := by rw [lt_div_iff₀ hlam₂_pos]; linarith
        have hratio_sq : 1 / 4 < ((lam₁ - lam₂) / lam₂) ^ 2 := by
          have h1 := pow_lt_pow_left₀ hratio_gt (by norm_num) two_ne_zero
          linarith only [h1, show ((lam₂ - lam₁) / lam₂) ^ 2 = ((lam₁ - lam₂) / lam₂) ^ 2 by ring]
        have hm_tail' : (filterF κTilde m - 1 / (2 * κTilde * lam₂)) ^ 2 ≤ 1 / 4 := by
          rw [hfm]
          have h1 := pow_le_pow_left₀ (sub_nonneg.mpr hf₂_le)
            (by linarith [show 0 < 1 / (2 * κTilde * lam₂) by positivity] :
              1 / 2 - 1 / (2 * κTilde * lam₂) ≤ 1 / 2) 2
          linarith only [h1]
        calc (filterF κTilde lam₁ - 1 / (2 * κTilde * lam₂)) ^ 2 + (filterG κTilde lam₁ - 0) ^ 2
            ≤ 4 * Real.pi ^ 2 * (1 / 4) := by
              linarith only [hf_split, hleft, hm_tail', hpi_sq]
          _ ≤ 4 * Real.pi ^ 2 * ((lam₁ - lam₂) / lam₂) ^ 2 :=
              mul_le_mul_of_nonneg_left hratio_sq.le (by positivity)


/-! ### Phase-Error Tail Sum Bounds -/

private noncomputable def shiftInt (x : ℝ) (k : ℤ) : ℤ :=
  if ⌈x⌉ + 1 ≤ k then k - ⌈x⌉ else if k ≤ ⌊x⌋ - 1 then k - ⌊x⌋ else 0

private lemma shiftInt_cases {x : ℝ} {k : ℤ} (hk : 1 < |x - (k : ℝ)|) :
    ⌈x⌉ + 1 ≤ k ∨ k ≤ ⌊x⌋ - 1 := by
  by_contra h
  push Not at h
  have h1 : x - 1 < (k : ℝ) := by
    have hfl : (⌊x⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : ⌊x⌋ ≤ k)
    linarith [Int.sub_one_lt_floor x]
  have h2 : (k : ℝ) < x + 1 := by
    have hcl : (k : ℝ) ≤ (⌈x⌉ : ℝ) := by exact_mod_cast (by omega : k ≤ ⌈x⌉)
    linarith [Int.ceil_lt_add_one x]
  have habs : |x - (k : ℝ)| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma shiftInt_ne_zero {x : ℝ} {k : ℤ} (hk : 1 < |x - (k : ℝ)|) : shiftInt x k ≠ 0 := by
  dsimp [shiftInt]
  split_ifs with h1 h2
  · omega
  · omega
  · rcases shiftInt_cases hk with hc | hc <;> [exact absurd hc h1; exact absurd hc h2]

private lemma shiftInt_sq_le {x : ℝ} {k : ℤ} (hk : 1 < |x - (k : ℝ)|) :
    (shiftInt x k : ℝ) ^ 2 ≤ (x - (k : ℝ)) ^ 2 := by
  dsimp [shiftInt]
  split_ifs with h1 h2
  · have hpos : (0 : ℝ) < ((k - ⌈x⌉ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < k - ⌈x⌉)
    have hle : ((k - ⌈x⌉ : ℤ) : ℝ) ≤ (k : ℝ) - x := by push_cast; linarith [Int.le_ceil x]
    linarith [pow_le_pow_left₀ hpos.le hle 2]
  · have hpos : (0 : ℝ) < ((⌊x⌋ - k : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < ⌊x⌋ - k)
    have hle : ((⌊x⌋ - k : ℤ) : ℝ) ≤ x - (k : ℝ) := by push_cast; linarith [Int.floor_le x]
    have heq : ((k - ⌊x⌋ : ℤ) : ℝ) ^ 2 = ((⌊x⌋ - k : ℤ) : ℝ) ^ 2 := by push_cast; ring
    linarith [pow_le_pow_left₀ hpos.le hle 2]
  · rcases shiftInt_cases hk with hc | hc <;> [exact absurd hc h1; exact absurd hc h2]

private lemma shiftInt_injOn (x : ℝ) : Set.InjOn (shiftInt x) {k : ℤ | 1 < |x - (k : ℝ)|} := by
  intro k₁ hk₁ k₂ hk₂ heq
  have hfc : ⌊x⌋ ≤ ⌈x⌉ := Int.floor_le_ceil x
  have hge : ∀ k, ⌈x⌉ + 1 ≤ k → shiftInt x k = k - ⌈x⌉ := fun k hk ↦ by
    dsimp [shiftInt]; split_ifs; rfl
  have hle : ∀ k, k ≤ ⌊x⌋ - 1 → shiftInt x k = k - ⌊x⌋ := fun k hk ↦ by
    dsimp [shiftInt]; split_ifs <;> [omega; rfl]
  rcases shiftInt_cases hk₁ with h1 | h1 <;> rcases shiftInt_cases hk₂ with h2 | h2
  · rw [hge k₁ h1, hge k₂ h2] at heq; omega
  · rw [hge k₁ h1, hle k₂ h2] at heq; omega
  · rw [hle k₁ h1, hge k₂ h2] at heq; omega
  · rw [hle k₁ h1, hle k₂ h2] at heq; omega

/-- Two-sided inverse-square tail sum bound over clock indices `k : Fin T` with
`|lam * t₀ - 2π k| > 2π`: the sum of `(lam * t₀ - 2π k)⁻²` is strictly less than `1 / 12`. -/
theorem sum_inv_sq_phaseError_filter_lt {T : ℕ} (lam t₀ : ℝ) :
    (∑ k ∈ Finset.univ.filter
      (fun k : Fin T ↦ 2 * Real.pi < |lam * t₀ - 2 * Real.pi * (k : ℝ)|),
      1 / (lam * t₀ - 2 * Real.pi * (k : ℝ)) ^ 2) < 1 / 12 := by
  let x : ℝ := lam * t₀ / (2 * Real.pi)
  let s : Finset (Fin T) := Finset.univ.filter
    (fun k : Fin T ↦ 2 * Real.pi < |lam * t₀ - 2 * Real.pi * (k : ℝ)|)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hmem_x : ∀ k ∈ s, 1 < |x - ((k : ℤ) : ℝ)| := by
    intro k hk
    have hlt : 2 * Real.pi < |lam * t₀ - 2 * Real.pi * (k : ℝ)| := (Finset.mem_filter.mp hk).2
    have heq : lam * t₀ - 2 * Real.pi * (k : ℝ) = 2 * Real.pi * (x - ((k : ℤ) : ℝ)) := by
      rw [Int.cast_natCast]; dsimp [x]; field_simp [h2pi_pos.ne']
    rw [heq, abs_mul, abs_of_pos h2pi_pos] at hlt
    exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hlt) h2pi_pos.le
  let φ : Fin T → ℤ := fun k ↦ shiftInt x (k : ℤ)
  have hinj : Set.InjOn φ s := fun k₁ hk₁ k₂ hk₂ heq ↦
    Fin.ext (by exact_mod_cast shiftInt_injOn x (hmem_x k₁ hk₁) (hmem_x k₂ hk₂) heq)
  have hterm : ∀ k ∈ s, 1 / (x - ((k : ℤ) : ℝ)) ^ 2 ≤ ((φ k : ℝ) ^ 2)⁻¹ := fun k hk ↦ by
    rw [one_div]
    exact inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr (shiftInt_ne_zero (hmem_x k hk))))
      (shiftInt_sq_le (hmem_x k hk))
  have hsum_le : (∑ k ∈ s, 1 / (x - ((k : ℤ) : ℝ)) ^ 2) ≤ ∑ n ∈ s.image φ, ((n : ℝ) ^ 2)⁻¹ :=
    (Finset.sum_le_sum hterm).trans
      (Finset.sum_image (f := fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹)
        fun k₁ hk₁ k₂ hk₂ h ↦ hinj hk₁ hk₂ h).symm.le
  let N₀ : ℤ := (∑ n ∈ s.image φ, |n|) + 1
  have hN₀_not_mem : N₀ ∉ s.image φ := fun hmem ↦ by
    have hle := (le_abs_self N₀).trans (Finset.single_le_sum (fun n _ ↦ abs_nonneg n) hmem)
    omega
  have hN₀_pos : (0 : ℝ) < ((N₀ : ℝ) ^ 2)⁻¹ := by
    have hnonneg : 0 ≤ ∑ n ∈ s.image φ, |n| := Finset.sum_nonneg (fun n _ ↦ abs_nonneg n)
    have h1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ N₀)
    positivity
  have hsum_lt : (∑ n ∈ s.image φ, ((n : ℝ) ^ 2)⁻¹) < Real.pi ^ 2 / 3 := by
    have htsum := TauCeti.hasSum_int_inv_sq
    have hle_tsum : (∑ n ∈ insert N₀ (s.image φ), ((n : ℝ) ^ 2)⁻¹) ≤ Real.pi ^ 2 / 3 := by
      rw [← htsum.tsum_eq]
      exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) htsum.summable
    rw [Finset.sum_insert hN₀_not_mem] at hle_tsum
    linarith
  have hrew : (∑ k ∈ s, 1 / (lam * t₀ - 2 * Real.pi * (k : ℝ)) ^ 2) =
      (1 / (4 * Real.pi ^ 2)) * ∑ k ∈ s, 1 / (x - ((k : ℤ) : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.cast_natCast]; dsimp [x]; field_simp [h2pi_pos.ne']; ring
  rw [hrew]
  have hlt_pi := mul_lt_mul_of_pos_left (hsum_le.trans_lt hsum_lt)
    (by positivity : 0 < 1 / (4 * Real.pi ^ 2))
  have h12 : (1 / (4 * Real.pi ^ 2)) * (Real.pi ^ 2 / 3) = 1 / 12 := by
    field_simp [Real.pi_ne_zero]; ring
  linarith

/-- Wrapped one-sided inverse-square tail sum bound over clock indices `k : Fin T` with
`lam * t₀ - 2π k < -π T`: wrapping by `2π T` yields a sum strictly less than `1 / 24` whenever
`0 < lam` and `0 < t₀`. -/
theorem sum_inv_sq_wrappedPhaseError_filter_lt {T : ℕ} (lam t₀ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) :
    (∑ k ∈ Finset.univ.filter
      (fun k : Fin T ↦ lam * t₀ - 2 * Real.pi * (k : ℝ) < -Real.pi * T),
      1 / (lam * t₀ + 2 * Real.pi * ((T - (k : ℕ) : ℕ) : ℝ)) ^ 2) < 1 / 24 := by
  let s : Finset (Fin T) := Finset.univ.filter
    (fun k : Fin T ↦ lam * t₀ - 2 * Real.pi * (k : ℝ) < -Real.pi * T)
  let ψ : Fin T → ℕ := fun k ↦ T - (k : ℕ)
  have hinj : Set.InjOn ψ s := fun k₁ _ k₂ _ heq ↦ by
    dsimp [ψ] at heq; exact Fin.ext (by omega)
  have himg : (s.image ψ) ⊆ Finset.Icc 1 T := fun m hm ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt k.isLt, Nat.sub_le T k⟩
  have hterm : ∀ k ∈ s, 1 / (lam * t₀ + 2 * Real.pi * ((ψ k : ℕ) : ℝ)) ^ 2 ≤
      (1 / (4 * Real.pi ^ 2)) * (1 / ((ψ k : ℕ) : ℝ) ^ 2) := fun k _ ↦ by
    have hm_pos : (0 : ℝ) < ((ψ k : ℕ) : ℝ) := by
      dsimp [ψ]; exact_mod_cast Nat.sub_pos_of_lt k.isLt
    have hlt : 2 * Real.pi * ((ψ k : ℕ) : ℝ) < lam * t₀ + 2 * Real.pi * ((ψ k : ℕ) : ℝ) := by
      linarith [mul_pos hlam ht₀]
    have hdiv := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) hlt.le 2)
    linarith [show 1 / (2 * Real.pi * ((ψ k : ℕ) : ℝ)) ^ 2 =
      (1 / (4 * Real.pi ^ 2)) * (1 / ((ψ k : ℕ) : ℝ) ^ 2) by ring]
  have hsum_le : (∑ k ∈ s, 1 / (lam * t₀ + 2 * Real.pi * ((ψ k : ℕ) : ℝ)) ^ 2) ≤
      (1 / (4 * Real.pi ^ 2)) * ∑ m ∈ Finset.Icc 1 T, 1 / (m : ℝ) ^ 2 := by
    calc (∑ k ∈ s, 1 / (lam * t₀ + 2 * Real.pi * ((ψ k : ℕ) : ℝ)) ^ 2)
        ≤ ∑ k ∈ s, (1 / (4 * Real.pi ^ 2)) * (1 / ((ψ k : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (1 / (4 * Real.pi ^ 2)) * ∑ m ∈ s.image ψ, 1 / (m : ℝ) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ (1 / (4 * Real.pi ^ 2)) * ∑ m ∈ Finset.Icc 1 T, 1 / (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ by positivity))
            (by positivity)
  have hT1_not_mem : T + 1 ∉ Finset.Icc 1 T := by rw [Finset.mem_Icc]; omega
  have hT1_pos : (0 : ℝ) < 1 / ((T + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hzeta_lt : (∑ m ∈ Finset.Icc 1 T, 1 / (m : ℝ) ^ 2) < Real.pi ^ 2 / 6 := by
    have hle := Summable.sum_le_tsum (insert (T + 1) (Finset.Icc 1 T))
      (fun _ _ ↦ by positivity) hasSum_zeta_two.summable
    rw [hasSum_zeta_two.tsum_eq, Finset.sum_insert hT1_not_mem] at hle
    linarith
  have hlt_pi := mul_lt_mul_of_pos_left hzeta_lt (by positivity : 0 < 1 / (4 * Real.pi ^ 2))
  have h24 : (1 / (4 * Real.pi ^ 2)) * (Real.pi ^ 2 / 6) = 1 / 24 := by
    field_simp [Real.pi_ne_zero]; ring
  linarith

namespace HHLCircuit

/-- Two-sided inverse-square phase-error tail sum bound `< 1 / 12` for an HHL circuit `cfg` and
eigenstate index `j`. -/
theorem sum_inv_sq_phaseError_filter_lt (cfg : HHLCircuit) (j : Fin cfg.dimI) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin cfg.dimC ↦ 2 * Real.pi < |cfg.phaseError k j|),
      1 / cfg.phaseError k j ^ 2) < 1 / 12 := by
  rw [Finset.sum_congr (Finset.filter_congr (fun k _ ↦ by rw [cfg.phaseError_def]))
    (fun k _ ↦ by rw [cfg.phaseError_def])]
  exact Papers.arxiv_2401_17182.sum_inv_sq_phaseError_filter_lt (cfg.eig j) cfg.t₀

/-- Wrapped one-sided inverse-square phase-error tail sum bound `< 1 / 24` for an HHL circuit
`cfg` and positive eigenvalue `0 < cfg.eig j`. -/
theorem sum_inv_sq_wrappedPhaseError_filter_lt (cfg : HHLCircuit) (j : Fin cfg.dimI)
    (hj : 0 < cfg.eig j) :
    (∑ k ∈ Finset.univ.filter
      (fun k : Fin cfg.dimC ↦ cfg.phaseError k j < -Real.pi * cfg.dimC),
      1 / (cfg.eig j * cfg.t₀ + 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ)) ^ 2) <
      1 / 24 := by
  rw [Finset.sum_congr (Finset.filter_congr (fun k _ ↦ by rw [cfg.phaseError_def]))
    (fun _ _ ↦ rfl)]
  exact Papers.arxiv_2401_17182.sum_inv_sq_wrappedPhaseError_filter_lt
    (cfg.eig j) cfg.t₀ hj cfg.ht₀

end HHLCircuit

end Papers.arxiv_2401_17182
