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

public import Papers.arxiv_2406_05033.CitedAnalysis
public import Papers.arxiv_2406_05033.OneDim
public import Papers.arxiv_2406_05033.Setup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Crossing Dataset, Trajectory Extension, and Smooth Perturbation

Formalizes the three auxiliary lemmas supporting the 1D stable cycle construction in
`arXiv:2406.05033v3`:

* Crossing-over dataset construction (`oneDimCountsDataset`, `one_dim_cross_over`) yielding a
  1D non-separable classification objective with minimizer `w* > 0`, a point `wbar > w*` that
  steps strictly below `0`, and a two-step Jacobian magnitude strictly below `1` for all
  `γ ∈ (1, 2]`.
* Backward trajectory extension (`one_dim_extending_gd_trajectory`).
* Rescaled ReLU perturbation `ellEps1D` and its `C^1` and partial second-derivative regularity
  (`ell_eps_cont_diff`), joint continuity (`continuous_ellEps1D`), nonnegativity, and convexity in
  `w`.

## Main declarations

* `Papers.arxiv_2406_05033.oneDimCountsDataset`: feature vector of `n` copies of `-1` and `m`
  copies of `1`.
* `Papers.arxiv_2406_05033.one_dim_cross_over`: crossing-over construction (`lemma:cross-over`).
* `Papers.arxiv_2406_05033.one_dim_extending_gd_trajectory`: backward GD trajectory extension
  (`lemma:extending-gd-trajectory`).
* `Papers.arxiv_2406_05033.ellEps1D`: rescaled perturbation `ε² ℓ(-w / ε²)` (`max (-w) 0` at
  `ε = 0`).
* `Papers.arxiv_2406_05033.ellEpsDerivW`, `Papers.arxiv_2406_05033.ellEpsDerivEps`,
  `Papers.arxiv_2406_05033.ellEpsDerivWW`, `Papers.arxiv_2406_05033.ellEpsDerivEpsW`,
  `Papers.arxiv_2406_05033.ellEpsDerivEpsEps`: explicit first and second partial derivatives of
  `ellEps1D`.
* `Papers.arxiv_2406_05033.ell_eps_cont_diff`: regularity of `ellEps1D` and its partial
  derivatives (`lemma:ell-eps-cont-diff`).

## Source correspondence

Read against `sections/appendix/app-1d-proofs.tex`
(`arXiv:2406.05033v3`, lines 276–483):
* `\label{lemma:cross-over}` (lines 276–355): `oneDimCountsDataset`, `one_dim_cross_over`.
* `\label{lemma:extending-gd-trajectory}` (lines 358–371): `one_dim_extending_gd_trajectory`.
* `\label{lemma:ell-eps-cont-diff}` (lines 373–483): `ellEps1D`, `ellEpsDerivW`,
  `ellEpsDerivEps`, `ellEpsDerivWW`, `ellEpsDerivEpsW`, `ellEpsDerivEpsEps`,
  `continuous_ellEps1D`, `ell_eps_cont_diff` (noting that in `app-1d-proofs.tex:451`, the
  product-rule coefficient in `∂²_ε ρ` for `ε ≠ 0` omits a factor of `2` in `(4w/ε²) - (2w/ε²)`,
  giving `2ℓ(-w/ε²) + (2w/ε²)ℓ'(-w/ε²) + (4w²/ε⁴)ℓ''(-w/ε²)`, which still tends to `0` as
  `ε → 0` for `w > 0`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2406_05033

/-! ### 1. Asymptotic Tail Decay Consequences of `IndividualLossAssumption` -/

section TailLimits

/-- Rapid tail decay `z^2 * ℓ''(z) → 0` as `z → +∞`. -/
theorem IndividualLossAssumption.tendsto_sq_mul_deriv2_atTop {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) :
    Tendsto (fun z : ℝ ↦ z ^ 2 * deriv (deriv ℓ) z) atTop (𝓝 0) := by
  have hinv : Tendsto (fun z : ℝ ↦ z⁻¹) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_inv_atTop_zero, eventually_atTop.2 ⟨1, fun z hz ↦ inv_ne_zero (by linarith)⟩⟩
  refine (hℓ.tendsto_inv_sq_mul_deriv2.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _; simp [inv_pow]

/-- Rapid tail decay `z^2 * ℓ''(z) → 0` as `z → -∞`. -/
theorem IndividualLossAssumption.tendsto_sq_mul_deriv2_atBot {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) :
    Tendsto (fun z : ℝ ↦ z ^ 2 * deriv (deriv ℓ) z) atBot (𝓝 0) := by
  have hinv : Tendsto (fun z : ℝ ↦ z⁻¹) atBot (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_inv_atBot_zero, eventually_atBot.2 ⟨-1, fun z hz ↦ inv_ne_zero (by linarith)⟩⟩
  refine (hℓ.tendsto_inv_sq_mul_deriv2.comp hinv).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z _; simp [inv_pow]

/-- `ℓ''(z) → 0` as `z → +∞`. -/
theorem IndividualLossAssumption.tendsto_deriv2_atTop {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) : Tendsto (deriv (deriv ℓ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ ↦ (z ^ 2)⁻¹ * (z ^ 2 * deriv (deriv ℓ) z)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))).mul
      hℓ.tendsto_sq_mul_deriv2_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz; field_simp [hz.ne']

/-- `ℓ''(z) → 0` as `z → -∞`. -/
theorem IndividualLossAssumption.tendsto_deriv2_atBot {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) : Tendsto (deriv (deriv ℓ)) atBot (𝓝 0) := by
  have h2 : Tendsto (fun z : ℝ ↦ (-z) ^ 2) atBot atTop :=
    (tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop
  have h1 : Tendsto (fun z : ℝ ↦ (z ^ 2)⁻¹ * (z ^ 2 * deriv (deriv ℓ) z)) atBot (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (h2.congr fun z ↦ by ring)).mul
      hℓ.tendsto_sq_mul_deriv2_atBot
  refine h1.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz; field_simp [hz.ne]

end TailLimits

/-! ### 2. Base Counts Dataset and Crossing Over Zero (`lemma:cross-over`) -/

/-- One-dimensional feature vector with `n` copies of `-1` followed by `m` copies of `1`. -/
def oneDimCountsDataset (n m : ℕ) (i : Fin (n + m)) : ℝ :=
  if i.1 < n then -1 else 1

theorem oneDimCountsDataset_def (n m : ℕ) (i : Fin (n + m)) :
    oneDimCountsDataset n m i = if i.1 < n then -1 else 1 := by rfl

@[simp] theorem oneDimCountsDataset_apply (n m : ℕ) (i : Fin (n + m)) :
    oneDimCountsDataset n m i = if i.1 < n then -1 else 1 := by rfl

theorem oneDimCountsDataset_sum_loss (ℓ : ℝ → ℝ) (n m : ℕ) (w : ℝ) :
    (∑ i : Fin (n + m), ℓ (-(1 : ℝ) * (w * oneDimCountsDataset n m i))) =
      (n : ℝ) * ℓ w + (m : ℝ) * ℓ (-w) := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin n, ℓ (-(1 : ℝ) * (w * oneDimCountsDataset n m (Fin.castAdd m i)))) =
      (n : ℝ) * ℓ w := by
    simp [oneDimCountsDataset_apply]
  have h2 : (∑ j : Fin m, ℓ (-(1 : ℝ) * (w * oneDimCountsDataset n m (Fin.natAdd n j)))) =
      (m : ℝ) * ℓ (-w) := by
    simp [oneDimCountsDataset_apply]
  rw [h1, h2]

theorem classificationLoss1D_oneDimCountsDataset (ℓ : ℝ → ℝ) (n m : ℕ) (w : ℝ) :
    classificationLoss1D ℓ (oneDimCountsDataset n m) (fun _ ↦ 1) w =
      ((n + m : ℕ) : ℝ)⁻¹ * ((n : ℝ) * ℓ w + (m : ℝ) * ℓ (-w)) := by
  rw [classificationLoss1D_apply, oneDimCountsDataset_sum_loss]

theorem oneDimCountsDataset_isNonSeparable1D {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IsNonSeparable1D (oneDimCountsDataset n m) (fun _ ↦ 1) := by
  rw [isNonSeparable1D_iff]; intro w
  rcases le_total w 0 with hw | hw
  · exact ⟨Fin.natAdd n ⟨0, hm⟩, by simp [oneDimCountsDataset_apply, hw]⟩
  · exact ⟨Fin.castAdd m ⟨0, hn⟩, by simp [oneDimCountsDataset_apply, hn, hw]⟩

theorem oneDimCountsDataset_exists_ne_zero {n m : ℕ} (hn : 0 < n) :
    ∃ i : Fin (n + m), oneDimCountsDataset n m i ≠ 0 :=
  ⟨Fin.castAdd m ⟨0, hn⟩, by simp [oneDimCountsDataset_apply, hn]⟩

section ParametricCountsFamily

private def countsFamilyObj (ℓ : ℝ → ℝ) (c w : ℝ) : ℝ :=
  ℓ w + (1 + c ^ 2) * ℓ (-w)

private lemma countsFamilyObj_hasDerivAt {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (c w : ℝ) :
    HasDerivAt (countsFamilyObj ℓ c) (deriv ℓ w - (1 + c ^ 2) * deriv ℓ (-w)) w := by
  have h2 := ((hℓ.hasDerivAt (-w)).comp w (hasDerivAt_id w).neg).const_mul (1 + c ^ 2)
  exact ((hℓ.hasDerivAt w).fun_add h2).congr_deriv (by ring)

private lemma countsFamilyObj_deriv {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) (c w : ℝ) :
    deriv (countsFamilyObj ℓ c) w = deriv ℓ w - (1 + c ^ 2) * deriv ℓ (-w) :=
  (countsFamilyObj_hasDerivAt hℓ c w).deriv

private lemma countsFamilyObj_hasDerivAt_deriv {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (c w : ℝ) :
    HasDerivAt (deriv (countsFamilyObj ℓ c))
      (deriv (deriv ℓ) w + (1 + c ^ 2) * deriv (deriv ℓ) (-w)) w := by
  rw [show deriv (countsFamilyObj ℓ c) = fun z : ℝ ↦ deriv ℓ z - (1 + c ^ 2) * deriv ℓ (-z)
    from funext (countsFamilyObj_deriv hℓ c)]
  have hneg : HasDerivAt (fun z : ℝ ↦ -z) (-1) w := (hasDerivAt_id w).neg
  have h2 : HasDerivAt (fun z : ℝ ↦ (1 + c ^ 2) * deriv ℓ (-z))
      ((1 + c ^ 2) * (deriv (deriv ℓ) (-w) * -1)) w :=
    ((hℓ.hasDerivAt_deriv (-w)).comp w hneg).const_mul _
  exact ((hℓ.hasDerivAt_deriv w).fun_sub h2).congr_deriv (by ring)

private lemma countsFamilyObj_deriv2 {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) (c w : ℝ) :
    deriv (deriv (countsFamilyObj ℓ c)) w =
      deriv (deriv ℓ) w + (1 + c ^ 2) * deriv (deriv ℓ) (-w) :=
  (countsFamilyObj_hasDerivAt_deriv hℓ c w).deriv

private lemma countsFamilyObj_deriv2_pos {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (c w : ℝ) : 0 < deriv (deriv (countsFamilyObj ℓ c)) w := by
  rw [countsFamilyObj_deriv2 hℓ c w]
  have hpos1 := hℓ.deriv2_pos w; have hpos2 := hℓ.deriv2_pos (-w); positivity

private lemma countsFamilyObj0_deriv2_le_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (w : ℝ) : deriv (deriv (countsFamilyObj ℓ 0)) w ≤ deriv (deriv (countsFamilyObj ℓ 0)) 0 := by
  rw [countsFamilyObj_deriv2 hℓ 0 w, countsFamilyObj_deriv2 hℓ 0 0, neg_zero]
  nlinarith [hℓ.deriv2_le_zero w, hℓ.deriv2_le_zero (-w)]

private lemma countsFamilyObj0_deriv2_antitoneOn_Ici {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    AntitoneOn (deriv (deriv (countsFamilyObj ℓ 0))) (Set.Ici 0) := fun a ha b hb hab ↦ by
  rw [countsFamilyObj_deriv2 hℓ 0 a, countsFamilyObj_deriv2 hℓ 0 b]
  linarith [hℓ.deriv2_antitoneOn_Ici ha hb hab,
    hℓ.deriv2_monoOn_Iic (neg_nonpos.2 hb) (neg_nonpos.2 ha) (neg_le_neg hab)]

private lemma countsFamilyObj0_deriv2_continuous {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    Continuous (deriv (deriv (countsFamilyObj ℓ 0))) := by
  rw [show deriv (deriv (countsFamilyObj ℓ 0)) =
    fun w : ℝ ↦ deriv (deriv ℓ) w + (1 + 0 ^ 2) * deriv (deriv ℓ) (-w)
    from funext (countsFamilyObj_deriv2 hℓ 0)]
  exact hℓ.continuous_deriv2.add
    (continuous_const.mul (hℓ.continuous_deriv2.comp continuous_neg))

private lemma countsFamilyObj0_deriv2_tendsto_atTop {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    Tendsto (deriv (deriv (countsFamilyObj ℓ 0))) atTop (𝓝 0) := by
  rw [show deriv (deriv (countsFamilyObj ℓ 0)) =
    fun w : ℝ ↦ deriv (deriv ℓ) w + deriv (deriv ℓ) (-w)
    from funext fun w ↦ by simp [countsFamilyObj_deriv2 hℓ 0 w]]
  simpa using hℓ.tendsto_deriv2_atTop.add
    (hℓ.tendsto_deriv2_atBot.comp tendsto_neg_atTop_atBot)

private lemma exists_countsFamily_minimizer_branch {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) :
    ∃ (I₁ : Set ℝ) (wstarFn : ℝ → ℝ),
      IsOpen I₁ ∧ (0 : ℝ) ∈ I₁ ∧ wstarFn 0 = 0 ∧ ContDiffOn ℝ 1 wstarFn I₁ ∧
      (∀ c ∈ I₁, deriv (countsFamilyObj ℓ c) (wstarFn c) = 0) ∧
      (∀ c ∈ I₁, c ≠ 0 → 0 < wstarFn c) := by
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ deriv ℓ p.2 - (1 + p.1 ^ 2) * deriv ℓ (-p.2)
  have hG₁_cd : ContDiffOn ℝ 1 G₁ Set.univ := by
    have hd : ContDiff ℝ 1 (deriv ℓ) := hℓ.contDiff_deriv_two.of_le (by norm_num)
    exact ((hd.comp contDiff_snd).sub
      ((contDiff_const.add (contDiff_fst.pow 2)).mul (hd.comp contDiff_snd.neg))).contDiffOn
  have hG₁_deriv : deriv (fun w : ℝ ↦ G₁ (0, w)) 0 ≠ 0 := by
    rw [show (fun w : ℝ ↦ G₁ (0, w)) = deriv (countsFamilyObj ℓ 0)
      from funext fun w ↦ by simp [G₁, countsFamilyObj_deriv hℓ 0 w]]
    exact (countsFamilyObj_deriv2_pos hℓ 0 0).ne'
  obtain ⟨I₁, _, _, ω, hI₁_open, h0I₁, _, _, hω0, hω_cd, hω_sol, _⟩ :=
    implicit_function_theorem isOpen_univ (mem_univ (0, 0)) hG₁_cd (by simp [G₁]) hG₁_deriv
  refine ⟨I₁, ω, hI₁_open, h0I₁, hω0, hω_cd, fun c hc ↦ ?_, fun c hc hc0 ↦ ?_⟩
  · rw [countsFamilyObj_deriv hℓ c (ω c)]; exact (hω_sol c hc).2
  · have hzero : deriv (countsFamilyObj ℓ c) (ω c) = 0 := by
      rw [countsFamilyObj_deriv hℓ c (ω c)]; exact (hω_sol c hc).2
    have h0_neg : deriv (countsFamilyObj ℓ c) 0 < 0 := by
      rw [countsFamilyObj_deriv hℓ c 0, neg_zero]
      nlinarith [hℓ.deriv_pos 0, sq_pos_of_ne_zero hc0]
    have hmono : StrictMono (deriv (countsFamilyObj ℓ c)) :=
      strictMono_of_deriv_pos (countsFamilyObj_deriv2_pos hℓ c)
    by_contra hle; push Not at hle; linarith [hmono.monotone hle]

private lemma countsFamilyObj_eq_classificationLoss1D {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {b : ℕ} (hb : 0 < b) (γ : ℝ) {wstar : ℝ}
    (hwstar : deriv (countsFamilyObj ℓ (1 / (b : ℝ))) wstar = 0) :
    let n := b ^ 2
    let m := b ^ 2 + 1
    let L := classificationLoss1D ℓ (oneDimCountsDataset n m) (fun _ ↦ 1)
    let c₀ := (1 : ℝ) / (b : ℝ)
    let η_c := γ / deriv (deriv (countsFamilyObj ℓ c₀)) wstar
    IsMinOn L Set.univ wstar ∧
      (∀ w : ℝ, deriv (deriv L) w =
        ((n : ℝ) / ((n + m : ℕ) : ℝ)) * deriv (deriv (countsFamilyObj ℓ c₀)) w) ∧
      (γ / deriv (deriv L) wstar = (((n + m : ℕ) : ℝ) / (n : ℝ)) * η_c) ∧
      (∀ w : ℝ, gdStep1D L (γ / deriv (deriv L) wstar) w =
        w - η_c * deriv (countsFamilyObj ℓ c₀) w) := by
  intro n m L c₀ η_c
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by positivity
  let s : ℝ := (n : ℝ) / ((n + m : ℕ) : ℝ)
  have hL_fun : L = fun w : ℝ ↦ s * countsFamilyObj ℓ c₀ w := funext fun w ↦ by
    dsimp only [L, s, c₀, countsFamilyObj, n, m]
    rw [classificationLoss1D_oneDimCountsDataset]
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
    push_cast; field_simp [hb_ne, hnm_pos.ne']
  have hL_deriv : ∀ w : ℝ, deriv L w = s * deriv (countsFamilyObj ℓ c₀) w := fun w ↦ by
    rw [hL_fun]
    exact (((countsFamilyObj_hasDerivAt hℓ c₀ w).differentiableAt.hasDerivAt).const_mul s).deriv
  have hL_deriv2 : ∀ w : ℝ, deriv (deriv L) w = s * deriv (deriv (countsFamilyObj ℓ c₀)) w :=
    fun w ↦ by
      rw [show deriv L = fun z : ℝ ↦ s * deriv (countsFamilyObj ℓ c₀) z from funext hL_deriv]
      exact (((countsFamilyObj_hasDerivAt_deriv hℓ c₀ w).differentiableAt.hasDerivAt).const_mul
        s).deriv
  have hmin : IsMinOn L Set.univ wstar := by
    rw [classificationLoss1D_isMinOn_iff_deriv_eq_zero hℓ, hL_deriv wstar, hwstar, mul_zero]
  have hstep : γ / deriv (deriv L) wstar = (((n + m : ℕ) : ℝ) / (n : ℝ)) * η_c := by
    rw [hL_deriv2 wstar]; dsimp only [s, η_c]
    have hd2_ne := (countsFamilyObj_deriv2_pos hℓ c₀ wstar).ne'
    field_simp [hn_pos.ne', hnm_pos.ne', hd2_ne]
  refine ⟨hmin, hL_deriv2, hstep, fun w ↦ ?_⟩
  rw [gdStep1D_apply, hstep, hL_deriv w]; dsimp only [s]; field_simp [hn_pos.ne', hnm_pos.ne']

/-- Symmetric `c = 0` crossing-over point `wtilde > 0` with `T_0(wtilde) < 0`, `T_0'(wtilde) < 0`,
and strict two-step Jacobian product `< 1` for all `γ ∈ (1, 2]`. -/
private lemma exists_c0_crossover_point {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    let L₀ := countsFamilyObj ℓ 0
    let η₀ := γ / deriv (deriv L₀) 0
    let T₀ := fun w : ℝ ↦ w - η₀ * deriv L₀ w
    ∃ wtilde : ℝ, 0 < wtilde ∧ T₀ wtilde < 0 ∧
      1 - η₀ * deriv (deriv L₀) wtilde < 0 ∧
      |1 - η₀ * deriv (deriv L₀) wtilde| * |1 - η₀ * deriv (deriv L₀) (T₀ wtilde)| < 1 := by
  intro L₀ η₀ T₀
  have hd2_0_pos : 0 < deriv (deriv L₀) 0 := countsFamilyObj_deriv2_pos hℓ 0 0
  have hT₀_deriv : ∀ w : ℝ, HasDerivAt T₀ (1 - η₀ * deriv (deriv L₀) w) w := fun w ↦
    (hasDerivAt_id w).fun_sub
      (((countsFamilyObj_hasDerivAt_deriv hℓ 0 w).differentiableAt.hasDerivAt).const_mul η₀)
  have hT₀_cont : Continuous T₀ := continuous_iff_continuousAt.2 fun w ↦ (hT₀_deriv w).continuousAt
  have hderiv_cont : Continuous (fun w : ℝ ↦ 1 - η₀ * deriv (deriv L₀) w) :=
    continuous_const.sub (continuous_const.mul (countsFamilyObj0_deriv2_continuous hℓ))
  let S : Set ℝ := {w : ℝ | 0 ≤ w ∧ deriv (deriv L₀) w = deriv (deriv L₀) 0}
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (isClosed_singleton.preimage (countsFamilyObj0_deriv2_continuous hℓ))
  have hS_bdd : BddAbove S := by
    obtain ⟨M, hM⟩ := eventually_atTop.1
      ((countsFamilyObj0_deriv2_tendsto_atTop hℓ).eventually (Iio_mem_nhds hd2_0_pos))
    exact ⟨M, fun w hw ↦ by by_contra hgt; push Not at hgt; exact (hM w hgt.le).ne hw.2⟩
  let a : ℝ := sSup S
  have ha_mem : a ∈ S := hS_closed.csSup_mem ⟨0, le_rfl, rfl⟩ hS_bdd
  have hT₀'_at_0 : 1 - η₀ * deriv (deriv L₀) 0 < 0 := by
    dsimp only [η₀]; rw [div_mul_cancel₀ _ hd2_0_pos.ne']; linarith [hγ.1]
  have hT₀_zero : T₀ 0 = 0 := by dsimp only [T₀]; rw [countsFamilyObj_deriv hℓ 0 0]; simp
  have hwtilde_ex : ∃ wtilde : ℝ, a < wtilde ∧ T₀ wtilde < 0 ∧
      1 - η₀ * deriv (deriv L₀) wtilde < 0 := by
    rcases eq_or_lt_of_le ha_mem.1 with ha0 | ha_pos
    · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
        (hderiv_cont.continuousAt.eventually (Iio_mem_nhds hT₀'_at_0))
      let wtilde : ℝ := δ / 2
      have hwtilde_pos : 0 < wtilde := half_pos hδ_pos
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope T₀ hwtilde_pos hT₀_cont.continuousOn
        fun w _ ↦ (hT₀_deriv w).differentiableAt.differentiableWithinAt
      have hξ_neg : deriv T₀ ξ < 0 := by
        rw [(hT₀_deriv ξ).deriv]
        exact hδ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hξ_mem.1]
          exact hξ_mem.2.trans (half_lt_self hδ_pos))
      have hT₀_neg : T₀ wtilde < 0 := by
        have hmul : T₀ wtilde - T₀ 0 = deriv T₀ ξ * (wtilde - 0) := by
          rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.2 hwtilde_pos.ne')]
        rw [hT₀_zero, sub_zero, sub_zero] at hmul; nlinarith
      exact ⟨wtilde, by rw [← ha0]; exact hwtilde_pos, hT₀_neg,
        hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hwtilde_pos]; exact half_lt_self hδ_pos)⟩
    · have hconst_Icc : ∀ t ∈ Set.Icc 0 a, deriv (deriv L₀) t = deriv (deriv L₀) 0 :=
        fun t ht ↦ le_antisymm (countsFamilyObj0_deriv2_le_zero hℓ t)
          (ha_mem.2 ▸ countsFamilyObj0_deriv2_antitoneOn_Ici hℓ ht.1 ha_mem.1 ht.2)
      have hL₀'_cont : Continuous (deriv L₀) :=
        continuous_iff_continuousAt.2 fun w ↦ (countsFamilyObj_hasDerivAt_deriv hℓ 0 w).continuousAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (deriv L₀) ha_pos hL₀'_cont.continuousOn
        fun w _ ↦ (countsFamilyObj_hasDerivAt_deriv hℓ 0 w).differentiableAt.differentiableWithinAt
      have hL'a : deriv L₀ a = deriv (deriv L₀) 0 * a := by
        have hL'0 : deriv L₀ 0 = 0 := by rw [countsFamilyObj_deriv hℓ 0 0]; simp
        have hmul : deriv L₀ a - deriv L₀ 0 = deriv (deriv L₀) ξ * (a - 0) := by
          rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.2 ha_pos.ne')]
        rwa [hL'0, sub_zero, sub_zero, hconst_Icc ξ (Set.Ioo_subset_Icc_self hξ_mem)] at hmul
      have hT₀_a : T₀ a < 0 := by
        dsimp only [T₀, η₀]; rw [hL'a, show (γ / deriv (deriv L₀) 0) * (deriv (deriv L₀) 0 * a) =
          γ * a by field_simp [hd2_0_pos.ne']]; nlinarith [hγ.1, ha_pos]
      have hT₀'_a : 1 - η₀ * deriv (deriv L₀) a < 0 := by rw [ha_mem.2]; exact hT₀'_at_0
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
        ((hT₀_cont.continuousAt.eventually (Iio_mem_nhds hT₀_a)).and
          (hderiv_cont.continuousAt.eventually (Iio_mem_nhds hT₀'_a)))
      have hw_dist : dist (a + δ / 2) a < δ := by
        rw [Real.dist_eq, show a + δ / 2 - a = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      exact ⟨a + δ / 2, by linarith [half_pos hδ_pos], (hδ hw_dist).1, (hδ hw_dist).2⟩
  obtain ⟨wtilde, ha_lt, hT₀_neg, hT₀'_neg⟩ := hwtilde_ex
  have hwtilde_pos : 0 < wtilde := lt_of_le_of_lt ha_mem.1 ha_lt
  have hd2_lt : deriv (deriv L₀) wtilde < deriv (deriv L₀) 0 :=
    lt_of_le_of_ne (countsFamilyObj0_deriv2_le_zero hℓ wtilde) fun heq ↦ by
      linarith [le_csSup hS_bdd (show wtilde ∈ S from ⟨hwtilde_pos.le, heq⟩)]
  have hη_pos : 0 < η₀ := div_pos (by linarith [hγ.1]) hd2_0_pos
  have h2 : η₀ * deriv (deriv L₀) 0 = γ := div_mul_cancel₀ _ hd2_0_pos.ne'
  have hfac1 : |1 - η₀ * deriv (deriv L₀) wtilde| < 1 :=
    abs_lt.2 ⟨by linarith [mul_lt_mul_of_pos_left hd2_lt hη_pos, hγ.2], by linarith [hT₀'_neg]⟩
  have hfac2 : |1 - η₀ * deriv (deriv L₀) (T₀ wtilde)| ≤ 1 := abs_le.2
    ⟨by linarith [mul_le_mul_of_nonneg_left (countsFamilyObj0_deriv2_le_zero hℓ (T₀ wtilde))
          hη_pos.le, h2, hγ.2],
      by linarith [mul_pos hη_pos (countsFamilyObj_deriv2_pos hℓ 0 (T₀ wtilde))]⟩
  exact ⟨wtilde, hwtilde_pos, hT₀_neg, hT₀'_neg,
    (mul_le_mul_of_nonneg_left hfac2 (abs_nonneg _)).trans_lt (by simpa using hfac1)⟩

/-- Crossing over `0` (`lemma:cross-over`, `app-1d-proofs.tex:276–355`):
for every `ℓ` satisfying `IndividualLossAssumption` and every `γ ∈ (1, 2]`, there exist integers
`0 < n < m`, a global minimizer `wstar > 0` of `classificationLoss1D ℓ (oneDimCountsDataset n m) 1`,
and a point `wbar > wstar` mapped strictly below `0` in one GD step with `η = γ / L''(wstar)`,
together with the two-step Jacobian product bound `< 1`. -/
theorem one_dim_cross_over {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    ∃ (n m : ℕ) (wstar wbar : ℝ),
      0 < n ∧ n < m ∧ 0 < wstar ∧ wstar < wbar ∧
      IsMinOn (classificationLoss1D ℓ (oneDimCountsDataset n m) (fun _ ↦ 1)) Set.univ wstar ∧
      let L := classificationLoss1D ℓ (oneDimCountsDataset n m) (fun _ ↦ 1)
      let η := γ / deriv (deriv L) wstar
      gdStep1D L η wbar < 0 ∧
      |1 - η * deriv (deriv L) wbar| * |1 - η * deriv (deriv L) (gdStep1D L η wbar)| < 1 := by
  obtain ⟨I₁, wstarFn, hI₁_open, h0I₁, hwstar0, hwstar_cd, hwstar_sol, hwstar_pos⟩ :=
    exists_countsFamily_minimizer_branch hℓ
  obtain ⟨wtilde, hwtilde_pos, hT₀_neg, hT₀'_neg, hprod0⟩ := exists_c0_crossover_point hℓ hγ
  let ηFn : ℝ → ℝ := fun c ↦
    γ / (deriv (deriv ℓ) (wstarFn c) + (1 + c ^ 2) * deriv (deriv ℓ) (-wstarFn c))
  let Tc : ℝ → ℝ → ℝ := fun c w ↦ w - ηFn c * (deriv ℓ w - (1 + c ^ 2) * deriv ℓ (-w))
  let U₂ : Set (ℝ × ℝ) := I₁ ×ˢ Set.univ
  let G₂ : ℝ × ℝ → ℝ := fun p ↦ Tc p.1 p.2 - Tc 0 wtilde
  have hG₂_cd : ContDiffOn ℝ 1 G₂ U₂ := by
    have hw_fst : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ wstarFn p.1) U₂ :=
      hwstar_cd.comp contDiffOn_fst (fun p hp ↦ hp.1)
    have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        deriv (deriv ℓ) (wstarFn p.1) + (1 + p.1 ^ 2) * deriv (deriv ℓ) (-wstarFn p.1)) U₂ :=
      (hℓ.contDiff_deriv2.comp_contDiffOn hw_fst).add ((contDiffOn_const.add
        (contDiffOn_fst.pow 2)).mul (hℓ.contDiff_deriv2.comp_contDiffOn hw_fst.neg))
    have hden_ne : ∀ p ∈ U₂,
        deriv (deriv ℓ) (wstarFn p.1) + (1 + p.1 ^ 2) * deriv (deriv ℓ) (-wstarFn p.1) ≠ 0 :=
      fun p _ ↦ by
        rw [← countsFamilyObj_deriv2 hℓ p.1 (wstarFn p.1)]
        exact (countsFamilyObj_deriv2_pos hℓ p.1 (wstarFn p.1)).ne'
    have hd1 : ContDiff ℝ 1 (deriv ℓ) := hℓ.contDiff_deriv_two.of_le (by norm_num)
    have hgrad_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        deriv ℓ p.2 - (1 + p.1 ^ 2) * deriv ℓ (-p.2)) U₂ :=
      (hd1.comp contDiff_snd).contDiffOn.sub ((contDiffOn_const.add (contDiffOn_fst.pow 2)).mul
        (hd1.comp contDiff_snd.neg).contDiffOn)
    exact (contDiffOn_snd.sub ((contDiffOn_const.div hden hden_ne).mul hgrad_cd)).sub
      contDiffOn_const
  have hTc0_eq : ∀ w : ℝ,
      Tc 0 w = w - (γ / deriv (deriv (countsFamilyObj ℓ 0)) 0) * deriv (countsFamilyObj ℓ 0) w :=
    fun w ↦ by
      simp [Tc, ηFn, hwstar0, countsFamilyObj_deriv hℓ 0 w, countsFamilyObj_deriv2 hℓ 0 0]
  have hG₂_deriv : deriv (fun w : ℝ ↦ G₂ (0, w)) wtilde ≠ 0 := by
    rw [show (fun w : ℝ ↦ G₂ (0, w)) = fun w ↦
        (w - (γ / deriv (deriv (countsFamilyObj ℓ 0)) 0) * deriv (countsFamilyObj ℓ 0) w) -
          Tc 0 wtilde from funext fun w ↦ by dsimp [G₂]; rw [hTc0_eq w]]
    have hd2 := (countsFamilyObj_hasDerivAt_deriv hℓ 0 wtilde).differentiableAt.hasDerivAt
    have hd := ((hasDerivAt_id wtilde).fun_sub
      (hd2.const_mul (γ / deriv (deriv (countsFamilyObj ℓ 0)) 0))).sub_const (Tc 0 wtilde)
    change HasDerivAt (fun w : ℝ ↦
      (w - (γ / deriv (deriv (countsFamilyObj ℓ 0)) 0) * deriv (countsFamilyObj ℓ 0) w) -
        Tc 0 wtilde) _ wtilde at hd
    rw [hd.deriv]; exact hT₀'_neg.ne
  obtain ⟨I₂, _, _, ω, hI₂_open, h0I₂, _, _, hω0, hω_cd, hω_sol, _⟩ :=
    implicit_function_theorem (hI₁_open.prod isOpen_univ) ⟨h0I₁, mem_univ wtilde⟩
      hG₂_cd (by simp [G₂]) hG₂_deriv
  have hwstar_cont : ContinuousAt wstarFn 0 :=
    hwstar_cd.continuousOn.continuousAt (hI₁_open.mem_nhds h0I₁)
  have hω_cont : ContinuousAt ω 0 := hω_cd.continuousOn.continuousAt (hI₂_open.mem_nhds h0I₂)
  let jacFn : ℝ → ℝ := fun c ↦
    |1 - ηFn c * (deriv (deriv ℓ) (ω c) + (1 + c ^ 2) * deriv (deriv ℓ) (-ω c))| *
      |1 - ηFn c * (deriv (deriv ℓ) (Tc c (ω c)) + (1 + c ^ 2) * deriv (deriv ℓ) (-Tc c (ω c)))|
  have hηFn_cont : ContinuousAt ηFn 0 := by
    have hden0 : deriv (deriv ℓ) (wstarFn 0) +
        (1 + (0 : ℝ) ^ 2) * deriv (deriv ℓ) (-wstarFn 0) ≠ 0 := by
      rw [← countsFamilyObj_deriv2 hℓ 0 (wstarFn 0)]; exact (countsFamilyObj_deriv2_pos hℓ 0 _).ne'
    exact continuousAt_const.div ((hℓ.continuous_deriv2.continuousAt.comp hwstar_cont).add
      ((continuousAt_const.add (continuousAt_id.pow 2)).mul
        (hℓ.continuous_deriv2.continuousAt.comp hwstar_cont.neg))) hden0
  have hTc_cont : ContinuousAt (fun c : ℝ ↦ Tc c (ω c)) 0 :=
    hω_cont.sub (hηFn_cont.mul ((hℓ.continuous_deriv.continuousAt.comp hω_cont).sub
      ((continuousAt_const.add (continuousAt_id.pow 2)).mul
        (hℓ.continuous_deriv.continuousAt.comp hω_cont.neg))))
  have hjac_cont : ContinuousAt jacFn 0 := by
    have hD2 : ∀ {f : ℝ → ℝ}, ContinuousAt f 0 → ContinuousAt (fun c : ℝ ↦
        |1 - ηFn c * (deriv (deriv ℓ) (f c) + (1 + c ^ 2) * deriv (deriv ℓ) (-f c))|) 0 :=
      fun {f} hf ↦ (continuousAt_const.sub (hηFn_cont.mul
        ((hℓ.continuous_deriv2.continuousAt.comp hf).add
          ((continuousAt_const.add (continuousAt_id.pow 2)).mul
            (hℓ.continuous_deriv2.continuousAt.comp hf.neg))))).abs
    exact (hD2 hω_cont).mul (hD2 hTc_cont)
  have hjac_0 : jacFn 0 < 1 := by
    simpa [jacFn, ηFn, Tc, hwstar0, hω0, countsFamilyObj_deriv hℓ 0,
      countsFamilyObj_deriv2 hℓ 0] using hprod0
  have hpos0 : 0 < ω 0 - wstarFn 0 := by rw [hwstar0, hω0, sub_zero]; exact hwtilde_pos
  have hev_lt : ∀ᶠ c in 𝓝 (0 : ℝ), c ∈ I₁ ∧ c ∈ I₂ ∧ wstarFn c < ω c ∧ jacFn c < 1 :=
    Filter.inter_mem (hI₁_open.mem_nhds h0I₁) (Filter.inter_mem (hI₂_open.mem_nhds h0I₂)
      ((((hω_cont.sub hwstar_cont).eventually (Ioi_mem_nhds hpos0)).mono fun _ hc ↦
        sub_pos.1 hc).and (hjac_cont.eventually (Iio_mem_nhds hjac_0))))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 hev_lt
  obtain ⟨b_pred, hb_lt⟩ := exists_nat_one_div_lt hr_pos
  let b : ℕ := b_pred + 1
  have hb_pos : 0 < b := Nat.succ_pos b_pred
  let c₀ : ℝ := 1 / (b : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨hc₀_I₁, hc₀_I₂, hwstar_lt_ω, hjac_c₀⟩ := hr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc₀_pos]; simpa [c₀, b] using hb_lt)
  obtain ⟨hmin_L, hL_d2, _, hgd_eq⟩ :=
    countsFamilyObj_eq_classificationLoss1D hℓ hb_pos γ (hwstar_sol c₀ hc₀_I₁)
  have hgd_eq' : gdStep1D (classificationLoss1D ℓ (oneDimCountsDataset (b ^ 2) (b ^ 2 + 1))
      (fun _ ↦ 1))
      (γ / deriv (deriv (classificationLoss1D ℓ (oneDimCountsDataset (b ^ 2) (b ^ 2 + 1))
        (fun _ ↦ 1))) (wstarFn c₀)) (ω c₀) = Tc c₀ (ω c₀) := by
    rw [hgd_eq (ω c₀), show (1 : ℝ) / (b : ℝ) = c₀ from rfl,
      countsFamilyObj_deriv hℓ c₀ (ω c₀), countsFamilyObj_deriv2 hℓ c₀ (wstarFn c₀)]
  refine ⟨b ^ 2, b ^ 2 + 1, wstarFn c₀, ω c₀, by positivity, Nat.lt_succ_self _,
    hwstar_pos c₀ hc₀_I₁ hc₀_pos.ne', hwstar_lt_ω, hmin_L, ?_, ?_⟩
  · rw [hgd_eq']
    have hsol : Tc c₀ (ω c₀) - Tc 0 wtilde = 0 := (hω_sol c₀ hc₀_I₂).2
    have hTc0_wtilde : Tc 0 wtilde < 0 := by rw [hTc0_eq wtilde]; exact hT₀_neg
    linarith
  · have hmul_eq : ∀ w : ℝ,
        (γ / deriv (deriv (classificationLoss1D ℓ (oneDimCountsDataset (b ^ 2) (b ^ 2 + 1))
          (fun _ ↦ 1))) (wstarFn c₀)) *
          deriv (deriv (classificationLoss1D ℓ (oneDimCountsDataset (b ^ 2) (b ^ 2 + 1))
            (fun _ ↦ 1))) w =
          ηFn c₀ * (deriv (deriv ℓ) w + (1 + c₀ ^ 2) * deriv (deriv ℓ) (-w)) := fun w ↦ by
      rw [hL_d2 (wstarFn c₀), hL_d2 w, show (1 : ℝ) / (b : ℝ) = c₀ from rfl]
      have hs_ne : (((b ^ 2 : ℕ) : ℝ) / ((b ^ 2 + (b ^ 2 + 1) : ℕ) : ℝ)) ≠ 0 := by positivity
      have hd2_ne := (countsFamilyObj_deriv2_pos hℓ c₀ (wstarFn c₀)).ne'
      dsimp only [ηFn]
      rw [countsFamilyObj_deriv2 hℓ c₀ (wstarFn c₀), countsFamilyObj_deriv2 hℓ c₀ w]
      field_simp [hs_ne, hd2_ne]
    rw [hgd_eq', hmul_eq (ω c₀), hmul_eq (Tc c₀ (ω c₀))]; exact hjac_c₀

end ParametricCountsFamily

/-! ### 3. Backward Extension of 1D GD Trajectories (`lemma:extending-gd-trajectory`) -/

/-- Backward trajectory extension (`lemma:extending-gd-trajectory`, `app-1d-proofs.tex:358–371`):
when `0 < wstar` minimizes `classificationLoss1D ℓ x y`, for every `w' > wstar` and `η > 0` there
exists `w > w'` mapped to `w'` by one GD step `gdStep1D`. -/
theorem one_dim_extending_gd_trajectory {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar)
    (hwstar : 0 < wstar) {w' η : ℝ} (hw' : wstar < w') (hη : 0 < η) :
    ∃ w : ℝ, w' < w ∧ gdStep1D (classificationLoss1D ℓ x y) η w = w' := by
  let L := classificationLoss1D ℓ x y
  let T := gdStep1D L η
  have hw'_pos : 0 < w' := lt_trans hwstar hw'
  obtain ⟨C, hC_nn, hC_bound⟩ := classificationLoss1D_deriv_bounded hℓ x y
  have hwstar_zero : deriv L wstar = 0 :=
    (classificationLoss1D_isMinOn_iff_deriv_eq_zero hℓ x y wstar).1 hmin
  have hT_wstar : T wstar = wstar := by simp [T, gdStep1D_apply, hwstar_zero]
  let B : ℝ := w' + η * C + 1
  have hwstar_le_B : wstar ≤ B := by
    have : 0 ≤ η * C := mul_nonneg hη.le hC_nn
    dsimp only [B]; linarith
  have hT_B : w' ≤ T B := by
    have hmul : η * deriv L B ≤ η * C :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC_bound B)) hη.le
    dsimp only [T, B]; rw [gdStep1D_apply]; linarith [hw'_pos]
  have hT_cont : Continuous T :=
    continuous_id.sub (continuous_const.mul (classificationLoss1D_continuous_deriv hℓ x y))
  obtain ⟨w, hw_Icc, hw_eq⟩ := intermediate_value_Icc hwstar_le_B hT_cont.continuousOn
    ⟨by rw [hT_wstar]; exact hw'.le, hT_B⟩
  have hw_gt_wstar : wstar < w := by
    rcases eq_or_lt_of_le hw_Icc.1 with rfl | hlt
    · exfalso; rw [hT_wstar] at hw_eq; linarith
    · exact hlt
  have hmono : StrictMono (deriv L) :=
    strictMono_of_deriv_pos (classificationLoss1D_deriv2_pos hℓ hn hy hx)
  have hderiv_pos : 0 < deriv L w := by rw [← hwstar_zero]; exact hmono hw_gt_wstar
  refine ⟨w, ?_, hw_eq⟩
  have hw_eq' : w - η * deriv L w = w' := by simpa [T, gdStep1D_apply] using hw_eq
  linarith [mul_pos hη hderiv_pos]

/-! ### 4. Perturbed Individual Loss `ellEps1D` and Regularity (`lemma:ell-eps-cont-diff`) -/

/-- Rescaled smooth ReLU perturbation `ℓ_ε(w)` (`eq:ell-epsilon-to-add`):
`ε^2 * ℓ(-w / ε^2)` for `ε ≠ 0`, and `max (-w) 0` for `ε = 0`. -/
def ellEps1D (ℓ : ℝ → ℝ) (ε w : ℝ) : ℝ :=
  if ε ≠ 0 then ε ^ 2 * ℓ (-w / ε ^ 2) else max (-w) 0

theorem ellEps1D_def (ℓ : ℝ → ℝ) (ε w : ℝ) :
    ellEps1D ℓ ε w = if ε ≠ 0 then ε ^ 2 * ℓ (-w / ε ^ 2) else max (-w) 0 := by rfl

@[simp] theorem ellEps1D_zero (ℓ : ℝ → ℝ) (w : ℝ) :
    ellEps1D ℓ 0 w = max (-w) 0 := by rw [ellEps1D_def]; simp

theorem ellEps1D_of_ne_zero (ℓ : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℝ) :
    ellEps1D ℓ ε w = ε ^ 2 * ℓ (-w / ε ^ 2) := by rw [ellEps1D_def, ite_eq_left hε]

/-- Partial derivative formula `∂_w ellEps1D`. -/
def ellEpsDerivW (ℓ : ℝ → ℝ) (ε w : ℝ) : ℝ :=
  if ε ≠ 0 then -deriv ℓ (-w / ε ^ 2) else if w < 0 then -1 else 0

theorem ellEpsDerivW_def (ℓ : ℝ → ℝ) (ε w : ℝ) :
    ellEpsDerivW ℓ ε w =
      if ε ≠ 0 then -deriv ℓ (-w / ε ^ 2) else if w < 0 then -1 else 0 := by rfl

@[simp] theorem ellEpsDerivW_zero (ℓ : ℝ → ℝ) (w : ℝ) :
    ellEpsDerivW ℓ 0 w = if w < 0 then -1 else 0 := by rw [ellEpsDerivW_def]; simp

theorem ellEpsDerivW_of_ne_zero (ℓ : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℝ) :
    ellEpsDerivW ℓ ε w = -deriv ℓ (-w / ε ^ 2) := by rw [ellEpsDerivW_def, ite_eq_left hε]

/-- Partial derivative formula `∂_ε ellEps1D`. -/
def ellEpsDerivEps (ℓ : ℝ → ℝ) (ε w : ℝ) : ℝ :=
  if ε ≠ 0 then 2 * ε * ℓ (-w / ε ^ 2) + (2 * w / ε) * deriv ℓ (-w / ε ^ 2) else 0

theorem ellEpsDerivEps_def (ℓ : ℝ → ℝ) (ε w : ℝ) :
    ellEpsDerivEps ℓ ε w =
      if ε ≠ 0 then 2 * ε * ℓ (-w / ε ^ 2) + (2 * w / ε) * deriv ℓ (-w / ε ^ 2) else 0 := by rfl

@[simp] theorem ellEpsDerivEps_zero (ℓ : ℝ → ℝ) (w : ℝ) :
    ellEpsDerivEps ℓ 0 w = 0 := by rw [ellEpsDerivEps_def]; simp

theorem ellEpsDerivEps_of_ne_zero (ℓ : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℝ) :
    ellEpsDerivEps ℓ ε w = 2 * ε * ℓ (-w / ε ^ 2) + (2 * w / ε) * deriv ℓ (-w / ε ^ 2) := by
  rw [ellEpsDerivEps_def, ite_eq_left hε]

/-- Second partial derivative formula `∂²_w ellEps1D`. -/
def ellEpsDerivWW (ℓ : ℝ → ℝ) (ε w : ℝ) : ℝ :=
  if ε ≠ 0 then (ε ^ 2)⁻¹ * deriv (deriv ℓ) (-w / ε ^ 2) else 0

theorem ellEpsDerivWW_def (ℓ : ℝ → ℝ) (ε w : ℝ) :
    ellEpsDerivWW ℓ ε w =
      if ε ≠ 0 then (ε ^ 2)⁻¹ * deriv (deriv ℓ) (-w / ε ^ 2) else 0 := by rfl

@[simp] theorem ellEpsDerivWW_zero (ℓ : ℝ → ℝ) (w : ℝ) :
    ellEpsDerivWW ℓ 0 w = 0 := by rw [ellEpsDerivWW_def]; simp

theorem ellEpsDerivWW_of_ne_zero (ℓ : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℝ) :
    ellEpsDerivWW ℓ ε w = (ε ^ 2)⁻¹ * deriv (deriv ℓ) (-w / ε ^ 2) := by
  rw [ellEpsDerivWW_def, ite_eq_left hε]

/-- Mixed second partial derivative formula `∂_ε ∂_w ellEps1D = ∂_w ∂_ε ellEps1D`. -/
def ellEpsDerivEpsW (ℓ : ℝ → ℝ) (ε w : ℝ) : ℝ :=
  if ε ≠ 0 then -(2 * w / ε ^ 3) * deriv (deriv ℓ) (-w / ε ^ 2) else 0

theorem ellEpsDerivEpsW_def (ℓ : ℝ → ℝ) (ε w : ℝ) :
    ellEpsDerivEpsW ℓ ε w =
      if ε ≠ 0 then -(2 * w / ε ^ 3) * deriv (deriv ℓ) (-w / ε ^ 2) else 0 := by rfl

@[simp] theorem ellEpsDerivEpsW_zero (ℓ : ℝ → ℝ) (w : ℝ) :
    ellEpsDerivEpsW ℓ 0 w = 0 := by rw [ellEpsDerivEpsW_def]; simp

theorem ellEpsDerivEpsW_of_ne_zero (ℓ : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℝ) :
    ellEpsDerivEpsW ℓ ε w = -(2 * w / ε ^ 3) * deriv (deriv ℓ) (-w / ε ^ 2) := by
  rw [ellEpsDerivEpsW_def, ite_eq_left hε]

/-- Second partial derivative formula `∂²_ε ellEps1D`. -/
def ellEpsDerivEpsEps (ℓ : ℝ → ℝ) (ε w : ℝ) : ℝ :=
  if ε ≠ 0 then 2 * ℓ (-w / ε ^ 2) + (2 * w / ε ^ 2) * deriv ℓ (-w / ε ^ 2) +
    (4 * w ^ 2 / ε ^ 4) * deriv (deriv ℓ) (-w / ε ^ 2) else 0

theorem ellEpsDerivEpsEps_def (ℓ : ℝ → ℝ) (ε w : ℝ) :
    ellEpsDerivEpsEps ℓ ε w =
      if ε ≠ 0 then 2 * ℓ (-w / ε ^ 2) + (2 * w / ε ^ 2) * deriv ℓ (-w / ε ^ 2) +
        (4 * w ^ 2 / ε ^ 4) * deriv (deriv ℓ) (-w / ε ^ 2) else 0 := by rfl

@[simp] theorem ellEpsDerivEpsEps_zero (ℓ : ℝ → ℝ) (w : ℝ) :
    ellEpsDerivEpsEps ℓ 0 w = 0 := by rw [ellEpsDerivEpsEps_def]; simp

theorem ellEpsDerivEpsEps_of_ne_zero (ℓ : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℝ) :
    ellEpsDerivEpsEps ℓ ε w =
      2 * ℓ (-w / ε ^ 2) + (2 * w / ε ^ 2) * deriv ℓ (-w / ε ^ 2) +
        (4 * w ^ 2 / ε ^ 4) * deriv (deriv ℓ) (-w / ε ^ 2) := by
  rw [ellEpsDerivEpsEps_def, ite_eq_left hε]

section EllEpsRegularity

theorem ellEps1D_nonneg {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) (ε w : ℝ) :
    0 ≤ ellEps1D ℓ ε w := by
  by_cases hε : ε = 0
  · subst hε; simp
  · rw [ellEps1D_of_ne_zero ℓ hε]; exact mul_nonneg (sq_nonneg ε) (hℓ.nonneg _)

theorem ellEps1D_convexOn_w {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) (ε : ℝ) :
    ConvexOn ℝ Set.univ (fun w : ℝ ↦ ellEps1D ℓ ε w) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  by_cases hε : ε = 0
  · subst hε; simp only [ellEps1D_zero, smul_eq_mul]
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    calc -(a * w₁ + b * w₂) = a * (-w₁) + b * (-w₂) := by ring
      _ ≤ a * max (-w₁) 0 + b * max (-w₂) 0 := by gcongr <;> exact le_max_left _ _
  · simp only [ellEps1D_of_ne_zero ℓ hε, smul_eq_mul]
    rw [show -(a * w₁ + b * w₂) / ε ^ 2 = a * (-w₁ / ε ^ 2) + b * (-w₂ / ε ^ 2) by ring]
    have hc := hℓ.strictConvex.convexOn.2 (mem_univ (-w₁ / ε ^ 2)) (mem_univ (-w₂ / ε ^ 2))
      ha hb hab
    simp only [smul_eq_mul] at hc ⊢; nlinarith [sq_nonneg ε]

private lemma sum_half_pow_le_two (N : ℕ) : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  have h_id : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h_id N]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

/-- Generic dyadic MVT lemma: if `φ → L` at `+∞` and `z^2 * |φ'(z)| → 0` at `+∞`, then
`z * (L - φ(z)) → 0` at `+∞`. -/
private lemma tendsto_mul_sub_of_sq_mul_deriv_atTop {φ : ℝ → ℝ} {L : ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ_lim : Tendsto φ atTop (𝓝 L))
    (hd_lim : Tendsto (fun z : ℝ ↦ z ^ 2 * |deriv φ z|) atTop (𝓝 0)) :
    Tendsto (fun z : ℝ ↦ z * (L - φ z)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hd_lim (ε / 4) (by positivity)
  refine ⟨max M 1, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hz)
  have hzM : M ≤ z := (le_max_left M 1).trans hz
  have hstep : ∀ k : ℕ,
      |φ ((2 : ℝ) ^ (k + 1) * z) - φ ((2 : ℝ) ^ k * z)| ≤ ((ε / 4) / z) * (1 / 2 : ℝ) ^ k :=
    fun k ↦ by
      let a := (2 : ℝ) ^ k * z; let b := (2 : ℝ) ^ (k + 1) * z
      have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have ha_pos : 0 < a := mul_pos (by positivity) hz_pos
      have hab : a ≤ b := by dsimp only [a, b]; rw [pow_succ]; nlinarith
      have hbound : ∀ x ∈ Set.Icc a b, ‖deriv φ x‖ ≤ (ε / 4) / a ^ 2 := fun x hx ↦ by
        have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
        have hd := hM x (hzM.trans ((by dsimp only [a]; nlinarith : z ≤ a).trans hx.1))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg x) (abs_nonneg _))] at hd
        rw [Real.norm_eq_abs]
        exact ((le_div_iff₀' (sq_pos_of_pos hx_pos)).2 hd.le).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha_pos)
            (pow_le_pow_left₀ ha_pos.le hx.1 2))
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hφ_diff x) hbound
        (convex_Icc a b) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab),
        show b - a = a by dsimp only [a, b]; rw [pow_succ]; ring] at hmvt
      refine hmvt.trans_eq ?_
      dsimp only [a]; have h2_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      rw [one_div, inv_pow]; field_simp [hz_pos.ne', h2_ne]
  have htel : ∀ N : ℕ, |φ ((2 : ℝ) ^ N * z) - φ z| ≤ 2 * ((ε / 4) / z) := fun N ↦ by
    have hsum : |φ ((2 : ℝ) ^ N * z) - φ z| ≤
        ∑ k ∈ Finset.range N, |φ ((2 : ℝ) ^ (k + 1) * z) - φ ((2 : ℝ) ^ k * z)| := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        calc |φ ((2 : ℝ) ^ (n + 1) * z) - φ z|
            = |(φ ((2 : ℝ) ^ n * z) - φ z) +
                (φ ((2 : ℝ) ^ (n + 1) * z) - φ ((2 : ℝ) ^ n * z))| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left ih _)
    calc _ ≤ ∑ k ∈ Finset.range N, ((ε / 4) / z) * (1 / 2 : ℝ) ^ k :=
            hsum.trans (Finset.sum_le_sum fun k _ ↦ hstep k)
      _ = ((ε / 4) / z) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((ε / 4) / z) := by
            linarith [mul_le_mul_of_nonneg_left (sum_half_pow_le_two N)
              (show 0 ≤ (ε / 4) / z by positivity)]
  have h2N_top : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N * z) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hz_pos (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hle : |L - φ z| ≤ 2 * ((ε / 4) / z) :=
    le_of_tendsto (((hφ_lim.comp h2N_top).sub tendsto_const_nhds).abs) (Eventually.of_forall htel)
  have hmul_le : z * |L - φ z| ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hle hz_pos.le
    have h2 : z * (2 * ((ε / 4) / z)) = ε / 2 := by field_simp [hz_pos.ne']; ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hz_pos]; linarith

private lemma tendsto_mul_one_sub_deriv_atTop {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    Tendsto (fun z : ℝ ↦ z * (1 - deriv ℓ z)) atTop (𝓝 0) :=
  tendsto_mul_sub_of_sq_mul_deriv_atTop hℓ.differentiable_deriv hℓ.tendsto_deriv_atTop
    (hℓ.tendsto_sq_mul_deriv2_atTop.congr fun z ↦ by rw [abs_of_pos (hℓ.deriv2_pos z)])

private lemma tendsto_mul_deriv_atBot {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    Tendsto (fun z : ℝ ↦ z * deriv ℓ z) atBot (𝓝 0) := by
  let φ : ℝ → ℝ := fun u ↦ deriv ℓ (-u)
  have hφ_deriv : ∀ u : ℝ, deriv φ u = -deriv (deriv ℓ) (-u) := fun u ↦ by
    simpa [φ, Function.comp_def] using
      ((hℓ.hasDerivAt_deriv (-u)).comp u (hasDerivAt_id u).neg).deriv
  have htop : Tendsto (fun u : ℝ ↦ u * (0 - φ u)) atTop (𝓝 0) := by
    refine tendsto_mul_sub_of_sq_mul_deriv_atTop (hℓ.differentiable_deriv.comp differentiable_neg)
      (hℓ.tendsto_deriv_atBot.comp tendsto_neg_atTop_atBot) ?_
    refine (hℓ.tendsto_sq_mul_deriv2_atBot.comp tendsto_neg_atTop_atBot).congr fun u ↦ ?_
    dsimp only [Function.comp_def]; rw [hφ_deriv u, abs_neg, abs_of_pos (hℓ.deriv2_pos (-u))]; ring
  exact (htop.comp tendsto_neg_atBot_atTop).congr fun z ↦ by simp [φ]

/-- Two-piece MVT bound `(z - ℓ(z)) / sqrt(z) → 0` as `z → +∞`. -/
private lemma tendsto_sub_div_sqrt_atTop {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    Tendsto (fun z : ℝ ↦ (z - ℓ z) / Real.sqrt z) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : 3 * δ < ε := by linarith [min_le_left (ε / 4) (1 / 2)]
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (tendsto_mul_one_sub_deriv_atTop hℓ)
    (δ ^ 2) (sq_pos_of_pos hδ_pos)
  let M' : ℝ := max M 1
  let Z₀ : ℝ := max ((M' / δ + 1) ^ 2) (((|ℓ 0| + 1) / δ) ^ 2)
  refine ⟨max Z₀ 4, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := by linarith [le_max_right Z₀ 4]
  have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.2 hz_pos
  have hzZ₀ : Z₀ ≤ z := (le_max_left Z₀ 4).trans hz
  let g : ℝ → ℝ := fun s ↦ s - ℓ s
  have hg_diff : Differentiable ℝ g := differentiable_id.sub hℓ.differentiable
  have hg_deriv : ∀ s : ℝ, deriv g s = 1 - deriv ℓ s := fun s ↦
    ((hasDerivAt_id s).fun_sub (hℓ.hasDerivAt s)).deriv
  let a : ℝ := δ * Real.sqrt z
  have ha_pos : 0 < a := mul_pos hδ_pos hsqrt_pos
  have ha_gt_M' : M' < a := by
    have h2 : M' / δ + 1 ≤ Real.sqrt z :=
      (Real.le_sqrt (by positivity) hz_pos.le).2 ((le_max_left _ _).trans hzZ₀)
    have hm := mul_le_mul_of_nonneg_left h2 hδ_pos.le
    have hsimp : δ * (M' / δ + 1) = M' + δ := by field_simp [hδ_pos.ne']
    dsimp only [a]; linarith
  have ha_le_z : a ≤ z := by
    have hge2 : 2 ≤ Real.sqrt z :=
      (Real.le_sqrt (by norm_num) hz_pos.le).2 (by linarith [le_max_right Z₀ 4])
    have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz_pos.le
    dsimp only [a]; nlinarith
  have hg_a : |g a - g 0| ≤ δ * Real.sqrt z := by
    have hm : ‖g a - g 0‖ ≤ (1 : ℝ) * ‖a - 0‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ hg_diff s)
        (fun s _ ↦ by
          rw [hg_deriv s, Real.norm_eq_abs, abs_of_pos (sub_pos.2 (hℓ.deriv_lt_one s))]
          linarith [hℓ.deriv_pos s])
        (convex_Icc 0 a) (left_mem_Icc.2 ha_pos.le) (right_mem_Icc.2 ha_pos.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos ha_pos, one_mul] at hm; exact hm
  have hg_z : |g z - g a| ≤ δ * Real.sqrt z := by
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ hg_diff s)
      (fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs.1
        have hb := hM s (((le_max_left M 1).trans ha_gt_M'.le).trans hs.1)
        have hp : 0 < 1 - deriv ℓ s := sub_pos.2 (hℓ.deriv_lt_one s)
        rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hs_pos hp)] at hb
        rw [hg_deriv s, Real.norm_eq_abs, abs_of_pos hp]
        exact ((le_div_iff₀' hs_pos).2 hb.le).trans
          (div_le_div_of_nonneg_left (by positivity) ha_pos hs.1))
      (convex_Icc a z) (left_mem_Icc.2 ha_le_z) (right_mem_Icc.2 ha_le_z)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ha_le_z)] at hm
    have hle1 : (δ ^ 2 / a) * (z - a) ≤ (δ ^ 2 / a) * z :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have heq : (δ ^ 2 / (δ * Real.sqrt z)) * z = δ * Real.sqrt z := by
      calc (δ ^ 2 / (δ * Real.sqrt z)) * z
          = (δ ^ 2 / (δ * Real.sqrt z)) * (Real.sqrt z ^ 2) := by rw [Real.sq_sqrt hz_pos.le]
        _ = δ * Real.sqrt z := by field_simp [hδ_pos.ne', hsqrt_pos.ne']
    dsimp only [a] at hle1; linarith [hm.trans hle1]
  have hg0_div : |g 0| / Real.sqrt z < δ := by
    have h2 : (|ℓ 0| + 1) / δ ≤ Real.sqrt z :=
      (Real.le_sqrt (by positivity) hz_pos.le).2 ((le_max_right _ _).trans hzZ₀)
    have hm := (div_le_iff₀ hδ_pos).1 h2
    rw [show |g 0| = |ℓ 0| by simp [g], div_lt_iff₀ hsqrt_pos]; linarith [mul_comm (Real.sqrt z) δ]
  have htot : |g z| ≤ |g 0| + 2 * δ * Real.sqrt z := by
    have htri : |g z| ≤ |g 0| + |g a - g 0| + |g z - g a| := by
      calc |g z| = |(g 0 + (g a - g 0)) + (g z - g a)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith [abs_add_le (g 0) (g a - g 0)])
    linarith [hg_a, hg_z]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hsqrt_pos]
  have hdiv : |g z| / Real.sqrt z ≤ |g 0| / Real.sqrt z + 2 * δ :=
    (div_le_div_of_nonneg_right htot hsqrt_pos.le).trans_eq
      (by rw [add_div, mul_div_cancel_right₀ _ hsqrt_pos.ne'])
  change |g z| / Real.sqrt z < ε; linarith

/-- Uniform `1`-Lipschitzness of `w ↦ ellEps1D ℓ ε w` for every `ε : ℝ`. -/
private lemma abs_ellEps1D_sub_le {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (ε w₁ w₂ : ℝ) : |ellEps1D ℓ ε w₁ - ellEps1D ℓ ε w₂| ≤ |w₁ - w₂| := by
  by_cases hε : ε = 0
  · subst hε; simp only [ellEps1D_zero]
    rcases le_total (-w₁) 0 with h1 | h1 <;> rcases le_total (-w₂) 0 with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)]
      linarith [le_abs_self (w₁ - w₂), neg_le_abs (w₁ - w₂)]
    · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1]
      linarith [le_abs_self (w₁ - w₂), neg_le_abs (w₁ - w₂)]
    · rw [max_eq_left h1, max_eq_left h2, ← abs_neg]; ring_nf; exact le_rfl
  · have hfn : ellEps1D ℓ ε = fun w : ℝ ↦ ε ^ 2 * ℓ (-w / ε ^ 2) :=
      funext (ellEps1D_of_ne_zero ℓ hε)
    have hderiv : ∀ w : ℝ, HasDerivAt (ellEps1D ℓ ε) (-deriv ℓ (-w / ε ^ 2)) w := fun w ↦ by
      rw [hfn]
      have hin : HasDerivAt (fun t : ℝ ↦ -t / ε ^ 2) (-(1 / ε ^ 2)) w := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id w).neg.mul_const (ε ^ 2)⁻¹
      have hcomp := ((hℓ.hasDerivAt (-w / ε ^ 2)).comp w hin).const_mul (ε ^ 2)
      change HasDerivAt (fun t : ℝ ↦ ε ^ 2 * ℓ (-t / ε ^ 2)) _ w at hcomp
      refine hcomp.congr_deriv ?_; field_simp [hε]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ (hderiv w).differentiableAt)
      (fun w _ ↦ by
        rw [(hderiv w).deriv, Real.norm_eq_abs, abs_neg, abs_of_pos (hℓ.deriv_pos _)]
        exact (hℓ.deriv_lt_one _).le) convex_univ (mem_univ w₂) (mem_univ w₁)
    simpa [Real.norm_eq_abs] using hmvt

/-- Joint continuity of `(ε, w) ↦ ellEps1D ℓ ε w` on all of `ℝ × ℝ`. -/
theorem continuous_ellEps1D {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    Continuous (fun p : ℝ × ℝ ↦ ellEps1D ℓ p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨ε₀, w₀⟩
  by_cases hε₀ : ε₀ = 0
  · subst hε₀; rw [Metric.continuousAt_iff]; intro δ hδ
    have hrelu := Metric.tendsto_nhds.1 (hℓ.tendsto_relu_limit (-w₀)) (δ / 2) (half_pos hδ)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hrelu
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hrelu
    refine ⟨min r₁ (δ / 2), lt_min hr₁_pos (half_pos hδ), ?_⟩
    rintro ⟨ε, w⟩ hdist
    have hprod : max (dist ε 0) (dist w w₀) < min r₁ (δ / 2) := by
      rwa [← Prod.dist_eq (x := (ε, w)) (y := (0, w₀))]
    have hd_ε : dist ε 0 < r₁ := (le_max_left _ _).trans_lt (hprod.trans_le (min_le_left _ _))
    have hd_w : |w - w₀| < δ / 2 := by
      rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt (hprod.trans_le (min_le_right _ _))
    have h_eps_term : |ellEps1D ℓ ε w₀ - ellEps1D ℓ 0 w₀| < δ / 2 := by
      by_cases hε : ε = 0
      · subst hε; simp [half_pos hδ]
      · simpa [ellEps1D_of_ne_zero ℓ hε, ellEps1D_zero, Real.dist_eq, neg_div] using hr₁ hd_ε hε
    rw [Real.dist_eq]
    calc |ellEps1D ℓ ε w - ellEps1D ℓ 0 w₀|
        ≤ |ellEps1D ℓ ε w - ellEps1D ℓ ε w₀| + |ellEps1D ℓ ε w₀ - ellEps1D ℓ 0 w₀| :=
          abs_sub_le _ _ _
      _ ≤ |w - w₀| + |ellEps1D ℓ ε w₀ - ellEps1D ℓ 0 w₀| :=
          add_le_add_left (abs_ellEps1D_sub_le hℓ ε w w₀) _
      _ < δ / 2 + δ / 2 := add_lt_add hd_w h_eps_term
      _ = δ := add_halves δ
  · have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 * ℓ (-p.2 / p.1 ^ 2))
        {p : ℝ × ℝ | p.1 ≠ 0} :=
      (continuousOn_fst.pow 2).mul (hℓ.continuous.comp_continuousOn
        (continuousOn_snd.neg.div (continuousOn_fst.pow 2) fun p hp ↦ pow_ne_zero 2 hp))
    exact (hcont_on.congr fun p hp ↦ ellEps1D_of_ne_zero ℓ hp p.2).continuousAt
      (hopen.mem_nhds hε₀)

/-- Continuous partial derivatives on an open set `U ⊆ ℝ × ℝ` imply `ContDiffOn ℝ 1`. -/
private lemma contDiffOn_one_of_partials {f fx fy : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U)
    (hx : ∀ p ∈ U, HasDerivAt (fun x : ℝ ↦ f (x, p.2)) (fx p) p.1)
    (hy : ∀ p ∈ U, HasDerivAt (fun y : ℝ ↦ f (p.1, y)) (fy p) p.2)
    (hfx_cont : ContinuousOn fx U) (hfy_cont : ContinuousOn fy U) :
    ContDiffOn ℝ 1 f U := by
  let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q ↦
    fx q • ContinuousLinearMap.fst ℝ ℝ ℝ + fy q • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfderiv : ∀ p ∈ U, HasFDerivAt f (f' p) p := by
    intro p hp
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hp)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.1
      ((hfx_cont.continuousAt (hU.mem_nhds hp)).eventually
        (Metric.ball_mem_nhds (fx p) (by positivity : 0 < c / 4)))
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.1
      ((hfy_cont.continuousAt (hU.mem_nhds hp)).eventually
        (Metric.ball_mem_nhds (fy p) (by positivity : 0 < c / 4)))
    let r : ℝ := min r₀ (min r₁ r₂)
    have hr_pos : 0 < r := lt_min hr₀_pos (lt_min hr₁_pos hr₂_pos)
    filter_upwards [Metric.ball_mem_nhds p hr_pos] with q hq
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
    let gx : ℝ → ℝ := fun x ↦ f (x, q.2) - x * fx p
    let gy : ℝ → ℝ := fun y ↦ f (p.1, y) - y * fy p
    have hgx : ∀ x ∈ Metric.ball p.1 r, HasDerivAt gx (fx (x, q.2) - fx p) x := fun x hxb ↦ by
      have hd : dist (x, q.2) p < r := by
        rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.1 hxb) hq.2
      exact (hx (x, q.2) (hr₀_sub (Metric.mem_ball.2 (hd.trans_le (min_le_left _ _))))).fun_sub
        (by simpa using (hasDerivAt_id x).mul_const (fx p))
    have hgy : ∀ y ∈ Metric.ball p.2 r, HasDerivAt gy (fy (p.1, y) - fy p) y := fun y hyb ↦ by
      have hd : dist (p.1, y) p < r := by
        rw [Prod.dist_eq]; exact max_lt (by simpa using hr_pos) (Metric.mem_ball.1 hyb)
      exact (hy (p.1, y) (hr₀_sub (Metric.mem_ball.2 (hd.trans_le (min_le_left _ _))))).fun_sub
        (by simpa using (hasDerivAt_id y).mul_const (fy p))
    have hmx := Convex.norm_image_sub_le_of_norm_deriv_le (fun x hxb ↦ (hgx x hxb).differentiableAt)
      (fun x hxb ↦ by
        have hd : dist (x, q.2) p < r := by
          rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.1 hxb) hq.2
        rw [(hgx x hxb).deriv, Real.norm_eq_abs, ← Real.dist_eq]
        exact (hr₁ (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
      (convex_ball p.1 r) (Metric.mem_ball_self hr_pos) (Metric.mem_ball.2 hq.1)
    have hmy := Convex.norm_image_sub_le_of_norm_deriv_le (fun y hyb ↦ (hgy y hyb).differentiableAt)
      (fun y hyb ↦ by
        have hd : dist (p.1, y) p < r := by
          rw [Prod.dist_eq]; exact max_lt (by simpa using hr_pos) (Metric.mem_ball.1 hyb)
        rw [(hgy y hyb).deriv, Real.norm_eq_abs, ← Real.dist_eq]
        exact (hr₂ (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le)
      (convex_ball p.2 r) (Metric.mem_ball_self hr_pos) (Metric.mem_ball.2 hq.2)
    have hn1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := by
      rw [Real.norm_eq_abs, ← Real.dist_eq, ← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have hn2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := by
      rw [Real.norm_eq_abs, ← Real.dist_eq, ← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
    have heval : f' p (q - p) = fx p * (q.1 - p.1) + fy p * (q.2 - p.2) := by
      simp [f', smul_eq_mul]
    have htot : ‖f q - f p - f' p (q - p)‖ ≤ ‖gx q.1 - gx p.1‖ + ‖gy q.2 - gy p.2‖ := by
      rw [heval, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |f q - f p - (fx p * (q.1 - p.1) + fy p * (q.2 - p.2))|
          = |(f (q.1, q.2) - q.1 * fx p - (f (p.1, q.2) - p.1 * fx p)) +
              (f (p.1, q.2) - q.2 * fy p - (f p - p.2 * fy p))| := by congr 1; ring
        _ ≤ |gx q.1 - gx p.1| + |gy q.2 - gy p.2| := abs_add_le _ _
    calc _ ≤ (c / 4) * ‖q.1 - p.1‖ + (c / 4) * ‖q.2 - p.2‖ := htot.trans (add_le_add hmx hmy)
      _ ≤ (c / 4) * ‖q - p‖ + (c / 4) * ‖q - p‖ := by gcongr
      _ ≤ c * ‖q - p‖ := by nlinarith [norm_nonneg (q - p)]
  rw [hU.contDiffOn_iff]; intro p hp
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨f', ⟨U, hU.mem_nhds hp, hfderiv⟩, ?_⟩
  change ContDiffAt ℝ 0 f' p; rw [contDiffAt_zero]
  exact ⟨U, hU.mem_nhds hp,
    (hfx_cont.smul continuousOn_const).add (hfy_cont.smul continuousOn_const)⟩

private lemma tendsto_neg_div_sq_atBot_of_pos {w₀ : ℝ} (hw₀ : 0 < w₀) :
    Tendsto (fun p : ℝ × ℝ ↦ -p.2 / p.1 ^ 2) (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) atBot := by
  rw [tendsto_atBot]; intro M
  let B : ℝ := max (-M) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r₁ : ℝ := Real.sqrt ((w₀ / 2) / B)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.2 (div_pos (half_pos hw₀) hB_pos)
  have hnhds : {p : ℝ × ℝ | p.1 ∈ Metric.ball (0 : ℝ) r₁ ∧ p.2 ∈ Set.Ioi (w₀ / 2)} ∈ 𝓝 (0, w₀) :=
    Filter.inter_mem
      ((continuous_fst.continuousAt (x := (0, w₀))).preimage_mem_nhds
        (Metric.ball_mem_nhds 0 hr₁_pos))
      ((continuous_snd.continuousAt (x := (0, w₀))).preimage_mem_nhds
        (Ioi_mem_nhds (half_lt_self hw₀)))
  rw [eventually_inf_principal]
  filter_upwards [hnhds] with p hp hne
  have hp1_lt : |p.1| < r₁ := by simpa [Metric.mem_ball, Real.dist_eq] using hp.1
  have hp1_sq_lt : p.1 ^ 2 < (w₀ / 2) / B := by
    have h1 : |p.1| ^ 2 < r₁ ^ 2 := pow_lt_pow_left₀ hp1_lt (abs_nonneg _) (by norm_num)
    rwa [sq_abs, Real.sq_sqrt (div_pos (half_pos hw₀) hB_pos).le] at h1
  have hp1_sq_pos : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hne
  have hB_lt : B < (w₀ / 2) / p.1 ^ 2 := (lt_div_iff₀ hp1_sq_pos).2
    (by simpa [mul_comm] using (lt_div_iff₀ hB_pos).1 hp1_sq_lt)
  have hp2_lt : (w₀ / 2) / p.1 ^ 2 < p.2 / p.1 ^ 2 := div_lt_div_of_pos_right hp.2 hp1_sq_pos
  have hle_neg : -M ≤ B := le_max_left _ _; rw [neg_div]; linarith

private lemma tendsto_neg_div_sq_atTop_of_neg {w₀ : ℝ} (hw₀ : w₀ < 0) :
    Tendsto (fun p : ℝ × ℝ ↦ -p.2 / p.1 ^ 2) (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) atTop := by
  have hbot := tendsto_neg_div_sq_atBot_of_pos (neg_pos.2 hw₀)
  have hmap : Tendsto (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0})
      (𝓝 (0, -w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) := by
    rw [tendsto_inf, tendsto_principal]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) (0, w₀) :=
        (continuous_fst.neg.prodMk continuous_snd.neg).continuousAt
      simpa using hc.tendsto.mono_left inf_le_left
    · refine eventually_inf_principal.2 (Eventually.of_forall fun p (hp : p.1 ≠ 0) ↦ ?_)
      change (-p.1, -p.2).1 ≠ 0; simpa using hp
  refine (tendsto_neg_atBot_atTop.comp (hbot.comp hmap)).congr fun p ↦ ?_
  simp only [Function.comp_apply, neg_sq, neg_neg]; ring

private lemma tendsto_sq_nhdsNE_nhdsGT :
    Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨(continuous_pow 2).continuousWithinAt.tendsto.trans_eq (by norm_num),
      eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ hε ↦ sq_pos_of_ne_zero hε)⟩

private lemma tendsto_neg_div_sq_nhdsNE_atBot {w : ℝ} (hw : 0 < w) :
    Tendsto (fun ε : ℝ ↦ -w / ε ^ 2) (𝓝[≠] (0 : ℝ)) atBot := by
  simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop_of_neg
    (neg_lt_zero.2 hw) (tendsto_inv_nhdsGT_zero.comp tendsto_sq_nhdsNE_nhdsGT)

private lemma tendsto_neg_div_sq_nhdsNE_atTop {w : ℝ} (hw : w < 0) :
    Tendsto (fun ε : ℝ ↦ -w / ε ^ 2) (𝓝[≠] (0 : ℝ)) atTop := by
  simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop
    (neg_pos.2 hw) (tendsto_inv_nhdsGT_zero.comp tendsto_sq_nhdsNE_nhdsGT)

private lemma continuousAt_zero_fst_of_tendsto {f : ℝ × ℝ → ℝ} {w₀ : ℝ} (L : ℝ)
    (hf00 : f (0, w₀) = L)
    (hlim : Tendsto f (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 L))
    (hf0 : ∀ᶠ p in 𝓝 (0, w₀), p.1 = 0 → f p = L) : ContinuousAt f (0, w₀) := by
  rw [ContinuousAt, hf00, Metric.tendsto_nhds]; intro δ hδ
  have h1 : ∀ᶠ p in 𝓝 (0, w₀), p.1 ≠ 0 → f p ∈ Metric.ball L δ :=
    eventually_inf_principal.1 (hlim.eventually (Metric.ball_mem_nhds L hδ))
  filter_upwards [h1, hf0] with p hp1 hp0
  rw [← Metric.mem_ball]; by_cases hε : p.1 = 0
  · rw [hp0 hε, Metric.mem_ball, dist_self]; exact hδ
  · exact hp1 hε

private lemma continuousOn_of_fst_ne_zero {f g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hfg : EqOn f g {p : ℝ × ℝ | p.1 ≠ 0})
    (hg : ContinuousOn g {p : ℝ × ℝ | p.1 ≠ 0})
    (hzero : ∀ w₀, (0, w₀) ∈ U → ContinuousAt f (0, w₀)) : ContinuousOn f U := by
  rw [hU.continuousOn_iff]; rintro ⟨ε₀, w₀⟩ hp
  by_cases hε₀ : ε₀ = 0
  · subst hε₀; exact hzero w₀ hp
  · exact (hg.congr hfg).continuousAt ((isOpen_ne.preimage continuous_fst).mem_nhds hε₀)

private lemma tendsto_sq_arg_mul_deriv2_at_zero_fst {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {w₀ : ℝ} (hw₀ : w₀ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ (-p.2 / p.1 ^ 2) ^ 2 * deriv (deriv ℓ) (-p.2 / p.1 ^ 2))
      (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
  rcases lt_or_gt_of_ne hw₀ with hw₀_neg | hw₀_pos
  · exact hℓ.tendsto_sq_mul_deriv2_atTop.comp (tendsto_neg_div_sq_atTop_of_neg hw₀_neg)
  · exact hℓ.tendsto_sq_mul_deriv2_atBot.comp (tendsto_neg_div_sq_atBot_of_pos hw₀_pos)

private lemma hasDerivAt_neg_div_sq {w ε : ℝ} (hε : ε ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -w / t ^ 2) (2 * w / ε ^ 3) ε := by
  have hinv := ((hasDerivAt_pow 2 ε).inv (pow_ne_zero 2 hε)).const_mul (-w)
  convert hinv using 1
  · funext t; simp [div_eq_mul_inv]
  · field_simp [hε]; ring

private lemma hasDerivAt_ellEps1D_eps_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {w₀ : ℝ} (hw₀ : w₀ ≠ 0) : HasDerivAt (fun ε : ℝ ↦ ellEps1D ℓ ε w₀) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  suffices hlim : Tendsto (fun ε : ℝ ↦ (ε ^ 2 * ℓ (-w₀ / ε ^ 2) - max (-w₀) 0) / ε)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    simp only [zero_add, smul_eq_mul, ellEps1D_of_ne_zero ℓ hε, ellEps1D_zero]; ring
  rcases lt_or_gt_of_ne hw₀ with hw₀_neg | hw₀_pos
  · have hmax : max (-w₀) 0 = -w₀ := max_eq_left (neg_pos.2 hw₀_neg).le
    have hnegw : 0 < -w₀ := neg_pos.2 hw₀_neg
    have hzero : Tendsto (fun ε : ℝ ↦ Real.sqrt (-w₀) *
        |(-w₀ / ε ^ 2 - ℓ (-w₀ / ε ^ 2)) / Real.sqrt (-w₀ / ε ^ 2)|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_const_nhds.mul
        ((tendsto_sub_div_sqrt_atTop hℓ).comp (tendsto_neg_div_sq_nhdsNE_atTop hw₀_neg)).abs
    refine (tendsto_zero_iff_abs_tendsto_zero _).2
      (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hzero)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    have hsqrt_div : Real.sqrt (-w₀ / ε ^ 2) = Real.sqrt (-w₀) / |ε| := by
      rw [Real.sqrt_div hnegw.le, Real.sqrt_sq_eq_abs]
    have hs_pos : 0 < Real.sqrt (-w₀) := Real.sqrt_pos.2 hnegw
    have habs_pos : 0 < |ε| := abs_pos.2 hε
    have hsq' : ε ^ 2 * ℓ (-w₀ / ε ^ 2) - -w₀ = ε ^ 2 * (ℓ (-w₀ / ε ^ 2) - (-w₀ / ε ^ 2)) := by
      field_simp [hε]
    dsimp only [Function.comp_def]
    rw [hmax, abs_div, hsq', abs_mul, abs_pow, sq, mul_assoc,
      mul_div_cancel_left₀ _ habs_pos.ne', hsqrt_div, abs_div,
      abs_of_pos (div_pos hs_pos habs_pos), abs_sub_comm]
    refine le_of_eq ?_; field_simp [hs_pos.ne', habs_pos.ne']
  · have hmax : max (-w₀) 0 = 0 := max_eq_right (neg_nonpos.2 hw₀_pos.le)
    have hlim : Tendsto (fun ε : ℝ ↦ ε * ℓ (-w₀ / ε ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuousWithinAt_id (x := (0 : ℝ)) (s := {0}ᶜ)).tendsto.mul
        (hℓ.tendsto_atBot.comp (tendsto_neg_div_sq_nhdsNE_atBot hw₀_pos))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [hmax, sub_zero]; field_simp [hε]

theorem ellEps1D_hasDerivAt_w {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    HasDerivAt (fun w : ℝ ↦ ellEps1D ℓ p.1 w) (ellEpsDerivW ℓ p.1 p.2) p.2 := by
  by_cases hε : p.1 = 0
  · have hw : p.2 ≠ 0 := fun h0 ↦ hp (Prod.ext hε h0)
    rw [hε, ellEpsDerivW_zero, show (fun w : ℝ ↦ ellEps1D ℓ 0 w) = fun w : ℝ ↦ max (-w) 0
      from funext (ellEps1D_zero ℓ)]
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · rw [ite_eq_left hw_neg]
      exact ((hasDerivAt_id p.2).neg).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hw_neg) fun w hw' ↦ max_eq_left (neg_pos.2 hw').le)
    · rw [ite_eq_right (not_lt.2 hw_pos.le)]
      exact (hasDerivAt_const p.2 0).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hw_pos) fun w hw' ↦
          max_eq_right (neg_nonpos.2 hw'.le))
  · rw [ellEpsDerivW_of_ne_zero ℓ hε, show (fun w : ℝ ↦ ellEps1D ℓ p.1 w) =
      fun w : ℝ ↦ p.1 ^ 2 * ℓ (-w / p.1 ^ 2) from funext (ellEps1D_of_ne_zero ℓ hε)]
    have hin : HasDerivAt (fun t : ℝ ↦ -t / p.1 ^ 2) (-(1 / p.1 ^ 2)) p.2 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id p.2).neg.mul_const (p.1 ^ 2)⁻¹
    have hcomp := ((hℓ.hasDerivAt (-p.2 / p.1 ^ 2)).comp p.2 hin).const_mul (p.1 ^ 2)
    change HasDerivAt (fun w : ℝ ↦ p.1 ^ 2 * ℓ (-w / p.1 ^ 2)) _ p.2 at hcomp
    refine hcomp.congr_deriv ?_; field_simp [hε]

theorem ellEps1D_hasDerivAt_eps {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    HasDerivAt (fun ε : ℝ ↦ ellEps1D ℓ ε p.2) (ellEpsDerivEps ℓ p.1 p.2) p.1 := by
  by_cases hε : p.1 = 0
  · have hw : p.2 ≠ 0 := fun h0 ↦ hp (Prod.ext hε h0)
    rw [hε, ellEpsDerivEps_zero]; exact hasDerivAt_ellEps1D_eps_zero hℓ hw
  · rw [ellEpsDerivEps_of_ne_zero ℓ hε]
    have hev : (fun ε : ℝ ↦ ellEps1D ℓ ε p.2) =ᶠ[𝓝 p.1]
        fun ε : ℝ ↦ ε ^ 2 * ℓ (-p.2 / ε ^ 2) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hε) fun ε hε' ↦ ellEps1D_of_ne_zero ℓ hε' p.2
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hprod := (hasDerivAt_pow 2 p.1).mul
      ((hℓ.hasDerivAt (-p.2 / p.1 ^ 2)).comp p.1 (hasDerivAt_neg_div_sq hε))
    change HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * ℓ (-p.2 / ε ^ 2)) _ p.1 at hprod
    refine hprod.congr_deriv ?_; simp only [Function.comp_apply]; field_simp [hε]; ring

theorem ellEpsDerivW_continuousOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ellEpsDerivW ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} := by
  refine continuousOn_of_fst_ne_zero isOpen_ne
    (fun p hp ↦ ellEpsDerivW_of_ne_zero ℓ hp p.2) ?_ (fun w₀ hw₀ ↦ ?_)
  · exact (hℓ.continuous_deriv.comp_continuousOn
      (continuousOn_snd.neg.div (continuousOn_fst.pow 2) fun p hp ↦ pow_ne_zero 2 hp)).neg
  · have hw₀' : w₀ ≠ 0 := fun h0 ↦ hw₀ (Prod.ext rfl h0)
    rcases lt_or_gt_of_ne hw₀' with hw₀_neg | hw₀_pos
    · refine continuousAt_zero_fst_of_tendsto (-1) (by simp [hw₀_neg]) ?_ ?_
      · refine ((hℓ.tendsto_deriv_atTop.comp
            (tendsto_neg_div_sq_atTop_of_neg hw₀_neg)).neg).congr' ?_
        filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun p h ↦ h)] with p hne
        exact (ellEpsDerivW_of_ne_zero ℓ hne p.2).symm
      · filter_upwards [(continuous_snd.continuousAt (x := (0, w₀))).preimage_mem_nhds
          (Iio_mem_nhds hw₀_neg)] with p (hp2 : p.2 < 0) hp1
        simp [hp1, hp2]
    · refine continuousAt_zero_fst_of_tendsto 0 (by simp [not_lt.2 hw₀_pos.le]) ?_ ?_
      · have hlim : Tendsto (fun p : ℝ × ℝ ↦ -deriv ℓ (-p.2 / p.1 ^ 2))
            (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
          simpa using (hℓ.tendsto_deriv_atBot.comp (tendsto_neg_div_sq_atBot_of_pos hw₀_pos)).neg
        refine hlim.congr' ?_
        filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun p h ↦ h)] with p hne
        exact (ellEpsDerivW_of_ne_zero ℓ hne p.2).symm
      · filter_upwards [(continuous_snd.continuousAt (x := (0, w₀))).preimage_mem_nhds
          (Ici_mem_nhds hw₀_pos)] with p (hp2 : 0 ≤ p.2) hp1
        simp [hp1, not_lt.2 hp2]

theorem ellEpsDerivEps_continuousOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ellEpsDerivEps ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} := by
  refine continuousOn_of_fst_ne_zero isOpen_ne
    (fun p hp ↦ ellEpsDerivEps_of_ne_zero ℓ hp p.2) ?_ (fun w₀ hw₀ ↦ ?_)
  · have harg : ContinuousOn (fun p : ℝ × ℝ ↦ -p.2 / p.1 ^ 2) {p | p.1 ≠ 0} :=
      continuousOn_snd.neg.div (continuousOn_fst.pow 2) fun p hp ↦ pow_ne_zero 2 hp
    exact ((continuousOn_const.mul continuousOn_fst).mul (hℓ.continuous.comp_continuousOn harg)).add
      (((continuousOn_const.mul continuousOn_snd).div continuousOn_fst fun p hp ↦ hp).mul
        (hℓ.continuous_deriv.comp_continuousOn harg))
  · have hw₀' : w₀ ≠ 0 := fun h0 ↦ hw₀ (Prod.ext rfl h0)
    refine continuousAt_zero_fst_of_tendsto 0 (by simp) ?_
      (Eventually.of_forall fun p hp1 ↦ by simp [hp1])
    rcases lt_or_gt_of_ne hw₀' with hw₀_neg | hw₀_pos
    · have harg := tendsto_neg_div_sq_atTop_of_neg hw₀_neg
      have hmul1 : Tendsto (fun p : ℝ × ℝ ↦
          2 * p.1 * ((-p.2 / p.1 ^ 2) * (1 - deriv ℓ (-p.2 / p.1 ^ 2))))
          (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
        simpa [Function.comp_def] using ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (continuous_fst.continuousAt.tendsto.mono_left inf_le_left)).mul
          ((tendsto_mul_one_sub_deriv_atTop hℓ).comp harg)
      have hsnd_neg : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}, p.2 < 0 :=
        ((continuous_snd.continuousAt (x := (0, w₀))).eventually
          (Iio_mem_nhds hw₀_neg)).filter_mono inf_le_left
      have hsqrt_w : Tendsto (fun p : ℝ × ℝ ↦ 2 * Real.sqrt (-p.2))
          (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 (2 * Real.sqrt (-w₀))) :=
        tendsto_const_nhds.mul
          ((Real.continuous_sqrt.comp continuous_snd.neg).continuousAt.tendsto.mono_left
            inf_le_left)
      have hterm2_abs : Tendsto (fun p : ℝ × ℝ ↦ 2 * Real.sqrt (-p.2) *
          |(-p.2 / p.1 ^ 2 - ℓ (-p.2 / p.1 ^ 2)) / Real.sqrt (-p.2 / p.1 ^ 2)|)
          (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
        simpa [Function.comp_def] using hsqrt_w.mul ((tendsto_sub_div_sqrt_atTop hℓ).comp harg).abs
      have hterm2 : Tendsto (fun p : ℝ × ℝ ↦
          2 * p.1 * (ℓ (-p.2 / p.1 ^ 2) - (-p.2 / p.1 ^ 2)))
          (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
        refine (tendsto_zero_iff_abs_tendsto_zero _).2
          (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hterm2_abs)
        filter_upwards [hsnd_neg, eventually_inf_principal.2 (Eventually.of_forall fun p h ↦ h)]
          with p hp2 (hp1 : p.1 ≠ 0)
        have hnw : 0 < -p.2 := neg_pos.2 hp2
        have hsqw : 0 < Real.sqrt (-p.2) := Real.sqrt_pos.2 hnw
        have hsqrt_div : Real.sqrt (-p.2 / p.1 ^ 2) = Real.sqrt (-p.2) / |p.1| := by
          rw [Real.sqrt_div hnw.le, Real.sqrt_sq_eq_abs]
        dsimp only [Function.comp_def]
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_sub_comm, hsqrt_div, abs_div,
          abs_of_pos (div_pos hsqw (abs_pos.2 hp1))]
        refine le_of_eq ?_; field_simp [hsqw.ne', (abs_pos.2 hp1).ne']
      have hsum : Tendsto (fun p : ℝ × ℝ ↦ 2 * p.1 * (ℓ (-p.2 / p.1 ^ 2) - -p.2 / p.1 ^ 2) +
          2 * p.1 * (-p.2 / p.1 ^ 2 * (1 - deriv ℓ (-p.2 / p.1 ^ 2))))
          (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
        simpa [neg_div] using hterm2.add hmul1
      refine hsum.congr' ?_
      filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun p h ↦ h)]
        with p (hp1 : p.1 ≠ 0)
      rw [ellEpsDerivEps_of_ne_zero ℓ hp1]; field_simp [hp1]; ring
    · have harg := tendsto_neg_div_sq_atBot_of_pos hw₀_pos
      have h1 : Tendsto (fun p : ℝ × ℝ ↦ 2 * p.1 * ℓ (-p.2 / p.1 ^ 2))
          (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
        simpa [Function.comp_def] using ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (continuous_fst.continuousAt.tendsto.mono_left inf_le_left)).mul
          (hℓ.tendsto_atBot.comp harg)
      have h2 : Tendsto (fun p : ℝ × ℝ ↦ 2 * p.1 * ((-p.2 / p.1 ^ 2) * deriv ℓ (-p.2 / p.1 ^ 2)))
          (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
        simpa [Function.comp_def] using ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (continuous_fst.continuousAt.tendsto.mono_left inf_le_left)).mul
          ((tendsto_mul_deriv_atBot hℓ).comp harg)
      have hsub : Tendsto (fun p : ℝ × ℝ ↦ 2 * p.1 * ℓ (-p.2 / p.1 ^ 2) -
          2 * p.1 * (-p.2 / p.1 ^ 2 * deriv ℓ (-p.2 / p.1 ^ 2)))
          (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by simpa using h1.sub h2
      refine hsub.congr' ?_
      filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun p h ↦ h)]
        with p (hp1 : p.1 ≠ 0)
      rw [ellEpsDerivEps_of_ne_zero ℓ hp1]; field_simp [hp1]; ring

theorem ellEps1D_contDiffOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ellEps1D ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} :=
  contDiffOn_one_of_partials isOpen_ne
    (fun _ hp ↦ ellEps1D_hasDerivAt_eps hℓ hp) (fun _ hp ↦ ellEps1D_hasDerivAt_w hℓ hp)
    (ellEpsDerivEps_continuousOn hℓ) (ellEpsDerivW_continuousOn hℓ)

theorem ellEpsDerivW_hasDerivAt_w {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    HasDerivAt (fun w : ℝ ↦ ellEpsDerivW ℓ p.1 w) (ellEpsDerivWW ℓ p.1 p.2) p.2 := by
  by_cases hε : p.1 = 0
  · have hw : p.2 ≠ 0 := fun h0 ↦ hp (Prod.ext hε h0)
    rw [hε, ellEpsDerivWW_zero, show (fun w : ℝ ↦ ellEpsDerivW ℓ 0 w) =
      fun w : ℝ ↦ if w < 0 then (-1 : ℝ) else 0 from funext (ellEpsDerivW_zero ℓ)]
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · exact (hasDerivAt_const p.2 (-1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hw_neg) fun w (hw' : w < 0) ↦ by simp [hw'])
    · exact (hasDerivAt_const p.2 0).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hw_pos) fun w (hw' : 0 < w) ↦ by
          simp [not_lt.2 hw'.le])
  · rw [ellEpsDerivWW_of_ne_zero ℓ hε, show (fun w : ℝ ↦ ellEpsDerivW ℓ p.1 w) =
      fun w : ℝ ↦ -deriv ℓ (-w / p.1 ^ 2) from funext (ellEpsDerivW_of_ne_zero ℓ hε)]
    have hin : HasDerivAt (fun t : ℝ ↦ -t / p.1 ^ 2) (-(1 / p.1 ^ 2)) p.2 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id p.2).neg.mul_const (p.1 ^ 2)⁻¹
    have hcomp := ((hℓ.hasDerivAt_deriv (-p.2 / p.1 ^ 2)).comp p.2 hin).neg
    change HasDerivAt (fun w : ℝ ↦ -deriv ℓ (-w / p.1 ^ 2)) _ p.2 at hcomp
    refine hcomp.congr_deriv ?_; ring

theorem ellEpsDerivW_hasDerivAt_eps {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    HasDerivAt (fun ε : ℝ ↦ ellEpsDerivW ℓ ε p.2) (ellEpsDerivEpsW ℓ p.1 p.2) p.1 := by
  by_cases hε : p.1 = 0
  · have hw : p.2 ≠ 0 := fun h0 ↦ hp (Prod.ext hε h0)
    rw [hε, ellEpsDerivEpsW_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[≠] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · have hlim : Tendsto (fun ε : ℝ ↦ -(ε / p.2) *
          ((-p.2 / ε ^ 2) * (1 - deriv ℓ (-p.2 / ε ^ 2)))) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa [Function.comp_def] using ((hid.div_const p.2).neg).mul
          ((tendsto_mul_one_sub_deriv_atTop hℓ).comp (tendsto_neg_div_sq_nhdsNE_atTop hw_neg))
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε' : ε ≠ 0)
      simp only [zero_add, smul_eq_mul, ellEpsDerivW_of_ne_zero ℓ hε', ellEpsDerivW_zero,
        ite_eq_left hw_neg]
      field_simp [hε', hw]; ring
    · have hlim : Tendsto (fun ε : ℝ ↦
          (ε / p.2) * ((-p.2 / ε ^ 2) * deriv ℓ (-p.2 / ε ^ 2))) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa [Function.comp_def] using (hid.div_const p.2).mul
          ((tendsto_mul_deriv_atBot hℓ).comp (tendsto_neg_div_sq_nhdsNE_atBot hw_pos))
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε' : ε ≠ 0)
      simp only [zero_add, smul_eq_mul, ellEpsDerivW_of_ne_zero ℓ hε', ellEpsDerivW_zero,
        ite_eq_right (not_lt.2 hw_pos.le)]
      field_simp [hε', hw]; ring
  · rw [ellEpsDerivEpsW_of_ne_zero ℓ hε]
    have hev : (fun ε : ℝ ↦ ellEpsDerivW ℓ ε p.2) =ᶠ[𝓝 p.1]
        fun ε : ℝ ↦ -deriv ℓ (-p.2 / ε ^ 2) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hε) fun ε hε' ↦ ellEpsDerivW_of_ne_zero ℓ hε' p.2
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd := ((hℓ.hasDerivAt_deriv (-p.2 / p.1 ^ 2)).comp p.1 (hasDerivAt_neg_div_sq hε)).neg
    change HasDerivAt (fun ε : ℝ ↦ -deriv ℓ (-p.2 / ε ^ 2)) _ p.1 at hd
    refine hd.congr_deriv ?_; ring

theorem ellEpsDerivEps_hasDerivAt_w {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {p : ℝ × ℝ} (_hp : p ≠ (0, 0)) :
    HasDerivAt (fun w : ℝ ↦ ellEpsDerivEps ℓ p.1 w) (ellEpsDerivEpsW ℓ p.1 p.2) p.2 := by
  by_cases hε : p.1 = 0
  · rw [hε, ellEpsDerivEpsW_zero, show (fun w : ℝ ↦ ellEpsDerivEps ℓ 0 w) = fun _ ↦ (0 : ℝ)
      from funext (ellEpsDerivEps_zero ℓ)]
    exact hasDerivAt_const p.2 0
  · rw [ellEpsDerivEpsW_of_ne_zero ℓ hε, show (fun w : ℝ ↦ ellEpsDerivEps ℓ p.1 w) =
      fun w : ℝ ↦ 2 * p.1 * ℓ (-w / p.1 ^ 2) + (2 * w / p.1) * deriv ℓ (-w / p.1 ^ 2)
      from funext (ellEpsDerivEps_of_ne_zero ℓ hε)]
    have hin : HasDerivAt (fun t : ℝ ↦ -t / p.1 ^ 2) (-(1 / p.1 ^ 2)) p.2 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id p.2).neg.mul_const (p.1 ^ 2)⁻¹
    have h1 := ((hℓ.hasDerivAt (-p.2 / p.1 ^ 2)).comp p.2 hin).const_mul (2 * p.1)
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / p.1) (2 / p.1) p.2 := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id p.2).const_mul 2).div_const p.1
    have hsum := h1.fun_add (hlin.mul ((hℓ.hasDerivAt_deriv (-p.2 / p.1 ^ 2)).comp p.2 hin))
    change HasDerivAt
      (fun w : ℝ ↦ 2 * p.1 * ℓ (-w / p.1 ^ 2) + (2 * w / p.1) * deriv ℓ (-w / p.1 ^ 2)) _ p.2
      at hsum
    refine hsum.congr_deriv ?_; simp only [Function.comp_apply]; field_simp [hε]; ring

theorem ellEpsDerivEps_hasDerivAt_eps {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    HasDerivAt (fun ε : ℝ ↦ ellEpsDerivEps ℓ ε p.2) (ellEpsDerivEpsEps ℓ p.1 p.2) p.1 := by
  by_cases hε : p.1 = 0
  · rw [hε, ellEpsDerivEpsEps_zero, hasDerivAt_iff_tendsto_slope_zero]
    have harg := tendsto_neg_div_sq_nhdsNE_atBot hp
    have h1 : Tendsto (fun ε : ℝ ↦ 2 * ℓ (-p.2 / ε ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul (hℓ.tendsto_atBot.comp harg)
    have h2 : Tendsto (fun ε : ℝ ↦ 2 * ((-p.2 / ε ^ 2) * deriv ℓ (-p.2 / ε ^ 2)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul ((tendsto_mul_deriv_atBot hℓ).comp harg)
    have hsub := h1.sub h2; rw [mul_zero, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε' : ε ≠ 0)
    simp only [zero_add, smul_eq_mul, ellEpsDerivEps_of_ne_zero ℓ hε', ellEpsDerivEps_zero,
      sub_zero]
    field_simp [hε']; ring
  · rw [ellEpsDerivEpsEps_of_ne_zero ℓ hε]
    have hev : (fun ε : ℝ ↦ ellEpsDerivEps ℓ ε p.2) =ᶠ[𝓝 p.1]
        fun ε : ℝ ↦ 2 * ε * ℓ (-p.2 / ε ^ 2) + (2 * p.2 / ε) * deriv ℓ (-p.2 / ε ^ 2) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hε) fun ε hε' ↦
        ellEpsDerivEps_of_ne_zero ℓ hε' p.2
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have harg := hasDerivAt_neg_div_sq hε (w := p.2)
    have h1 := ((hasDerivAt_id p.1).const_mul 2).mul
      ((hℓ.hasDerivAt (-p.2 / p.1 ^ 2)).comp p.1 harg)
    have h2 := ((hasDerivAt_inv hε).const_mul (2 * p.2)).mul
      ((hℓ.hasDerivAt_deriv (-p.2 / p.1 ^ 2)).comp p.1 harg)
    have hsum := h1.fun_add h2
    change HasDerivAt
      (fun ε : ℝ ↦ 2 * ε * ℓ (-p.2 / ε ^ 2) + (2 * p.2 / ε) * deriv ℓ (-p.2 / ε ^ 2)) _ p.1
      at hsum
    refine hsum.congr_deriv ?_; simp only [Function.comp_apply, id_eq]; field_simp [hε]; ring

theorem ellEpsDerivWW_continuousOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ellEpsDerivWW ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} := by
  refine continuousOn_of_fst_ne_zero isOpen_ne
    (fun p hp ↦ ellEpsDerivWW_of_ne_zero ℓ hp p.2) ?_ (fun w₀ hw₀ ↦ ?_)
  · exact ((continuousOn_fst.pow 2).inv₀ fun p hp ↦ pow_ne_zero 2 hp).mul
      (hℓ.continuous_deriv2.comp_continuousOn
        (continuousOn_snd.neg.div (continuousOn_fst.pow 2) fun p hp ↦ pow_ne_zero 2 hp))
  · have hw₀' : w₀ ≠ 0 := fun h0 ↦ hw₀ (Prod.ext rfl h0)
    refine continuousAt_zero_fst_of_tendsto 0 (by simp) ?_
      (Eventually.of_forall fun p hp1 ↦ by simp [hp1])
    have hfac1 : Tendsto (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ 2)
        (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
      have hc : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ 2) (0, w₀) :=
        ((continuousAt_fst.div continuousAt_snd hw₀').pow 2)
      simpa using hc.tendsto.mono_left inf_le_left
    have hmul : Tendsto (fun p : ℝ × ℝ ↦
        (p.1 / p.2) ^ 2 * ((-p.2 / p.1 ^ 2) ^ 2 * deriv (deriv ℓ) (-p.2 / p.1 ^ 2)))
        (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
      simpa using hfac1.mul (tendsto_sq_arg_mul_deriv2_at_zero_fst hℓ hw₀')
    refine hmul.congr' ?_
    have hsnd_ne : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}, p.2 ≠ 0 :=
      ((continuous_snd.continuousAt (x := (0, w₀))).eventually
        (isOpen_ne.mem_nhds hw₀')).filter_mono inf_le_left
    filter_upwards [hsnd_ne, eventually_inf_principal.2 (Eventually.of_forall fun p h ↦ h)]
      with p hp2 (hp1 : p.1 ≠ 0)
    rw [ellEpsDerivWW_of_ne_zero ℓ hp1]; field_simp [hp1, hp2]

theorem ellEpsDerivEpsW_continuousOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ellEpsDerivEpsW ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} := by
  refine continuousOn_of_fst_ne_zero isOpen_ne
    (fun p hp ↦ ellEpsDerivEpsW_of_ne_zero ℓ hp p.2) ?_ (fun w₀ hw₀ ↦ ?_)
  · exact (((continuousOn_const.mul continuousOn_snd).div (continuousOn_fst.pow 3)
      fun p hp ↦ pow_ne_zero 3 hp).neg).mul
      (hℓ.continuous_deriv2.comp_continuousOn
        (continuousOn_snd.neg.div (continuousOn_fst.pow 2) fun p hp ↦ pow_ne_zero 2 hp))
  · have hw₀' : w₀ ≠ 0 := fun h0 ↦ hw₀ (Prod.ext rfl h0)
    refine continuousAt_zero_fst_of_tendsto 0 (by simp) ?_
      (Eventually.of_forall fun p hp1 ↦ by simp [hp1])
    have hfac1 : Tendsto (fun p : ℝ × ℝ ↦ -(2 * p.1 / p.2))
        (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
      have hc : ContinuousAt (fun p : ℝ × ℝ ↦ -(2 * p.1 / p.2)) (0, w₀) :=
        (((continuousAt_const (y := (2 : ℝ))).mul continuousAt_fst).div
          continuousAt_snd hw₀').neg
      simpa using hc.tendsto.mono_left inf_le_left
    have hmul : Tendsto (fun p : ℝ × ℝ ↦
        -(2 * p.1 / p.2) * ((-p.2 / p.1 ^ 2) ^ 2 * deriv (deriv ℓ) (-p.2 / p.1 ^ 2)))
        (𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}) (𝓝 0) := by
      simpa using hfac1.mul (tendsto_sq_arg_mul_deriv2_at_zero_fst hℓ hw₀')
    refine hmul.congr' ?_
    have hsnd_ne : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, w₀) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ 0}, p.2 ≠ 0 :=
      ((continuous_snd.continuousAt (x := (0, w₀))).eventually
        (isOpen_ne.mem_nhds hw₀')).filter_mono inf_le_left
    filter_upwards [hsnd_ne, eventually_inf_principal.2 (Eventually.of_forall fun p h ↦ h)]
      with p hp2 (hp1 : p.1 ≠ 0)
    rw [ellEpsDerivEpsW_of_ne_zero ℓ hp1]; field_simp [hp1, hp2]

theorem ellEpsDerivEpsEps_continuousOn_pos {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ellEpsDerivEpsEps ℓ p.1 p.2) {p : ℝ × ℝ | 0 < p.2} := by
  refine continuousOn_of_fst_ne_zero (isOpen_lt continuous_const continuous_snd)
    (fun p hp ↦ ellEpsDerivEpsEps_of_ne_zero ℓ hp p.2) ?_ (fun w₀ hw₀ ↦ ?_)
  · have harg : ContinuousOn (fun p : ℝ × ℝ ↦ -p.2 / p.1 ^ 2) {p | p.1 ≠ 0} :=
      continuousOn_snd.neg.div (continuousOn_fst.pow 2) fun p hp ↦ pow_ne_zero 2 hp
    exact ((continuousOn_const.mul (hℓ.continuous.comp_continuousOn harg)).add
      (((continuousOn_const.mul continuousOn_snd).div (continuousOn_fst.pow 2)
        fun p hp ↦ pow_ne_zero 2 hp).mul (hℓ.continuous_deriv.comp_continuousOn harg))).add
      (((continuousOn_const.mul (continuousOn_snd.pow 2)).div (continuousOn_fst.pow 4)
        fun p hp ↦ pow_ne_zero 4 hp).mul (hℓ.continuous_deriv2.comp_continuousOn harg))
  · have harg := tendsto_neg_div_sq_atBot_of_pos (show 0 < w₀ from hw₀)
    refine continuousAt_zero_fst_of_tendsto 0 (by simp) ?_
      (Eventually.of_forall fun p hp1 ↦ by simp [hp1])
    have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul (hℓ.tendsto_atBot.comp harg)
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_mul_deriv_atBot hℓ).comp harg)
    have h3 := (tendsto_const_nhds (x := (4 : ℝ))).mul (hℓ.tendsto_sq_mul_deriv2_atBot.comp harg)
    refine (by simpa using (h1.sub h2).add h3 : Tendsto (fun p : ℝ × ℝ ↦
      2 * ℓ (-p.2 / p.1 ^ 2) - 2 * (-p.2 / p.1 ^ 2 * deriv ℓ (-p.2 / p.1 ^ 2)) +
      4 * ((-p.2 / p.1 ^ 2) ^ 2 * deriv (deriv ℓ) (-p.2 / p.1 ^ 2))) _ (𝓝 0)).congr' ?_
    filter_upwards [eventually_inf_principal.2 (Eventually.of_forall fun p h ↦ h)]
      with p (hp1 : p.1 ≠ 0)
    rw [ellEpsDerivEpsEps_of_ne_zero ℓ hp1]; field_simp [hp1]; ring

theorem ellEpsDerivW_contDiffOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ellEpsDerivW ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} :=
  contDiffOn_one_of_partials isOpen_ne (fun _ hp ↦ ellEpsDerivW_hasDerivAt_eps hℓ hp)
    (fun _ hp ↦ ellEpsDerivW_hasDerivAt_w hℓ hp)
    (ellEpsDerivEpsW_continuousOn hℓ) (ellEpsDerivWW_continuousOn hℓ)

/-- Full regularity of `ellEps1D` and its partial derivatives (`lemma:ell-eps-cont-diff`,
`app-1d-proofs.tex:373–483`): `ellEps1D` is `C^1` on `ℝ² \ {(0,0)}` with `C^1` partial
`ellEpsDerivW`, continuous first partials `ellEpsDerivW` and `ellEpsDerivEps`, continuous second
partials `ellEpsDerivWW` and `ellEpsDerivEpsW` on `ℝ² \ {(0,0)}`, and continuous `ellEpsDerivEpsEps`
on `{p : ℝ × ℝ | 0 < p.2}`. -/
theorem ell_eps_cont_diff {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ellEps1D ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} ∧
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ellEpsDerivW ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ellEpsDerivW ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ellEpsDerivEps ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ellEpsDerivWW ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ellEpsDerivEpsW ℓ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)} ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ellEpsDerivEpsEps ℓ p.1 p.2) {p : ℝ × ℝ | 0 < p.2} :=
  ⟨ellEps1D_contDiffOn hℓ, ellEpsDerivW_contDiffOn hℓ, ellEpsDerivW_continuousOn hℓ,
    ellEpsDerivEps_continuousOn hℓ, ellEpsDerivWW_continuousOn hℓ,
    ellEpsDerivEpsW_continuousOn hℓ, ellEpsDerivEpsEps_continuousOn_pos hℓ⟩

end EllEpsRegularity

end Papers.arxiv_2406_05033
