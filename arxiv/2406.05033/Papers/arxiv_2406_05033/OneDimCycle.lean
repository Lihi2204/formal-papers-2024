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

public import Papers.arxiv_2406_05033.OneDimPerturbed

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Stable Cycle Construction (`thm:1d-convergence-to-cycle`)

Formalizes the perturbed 1D classification objective `perturbedLoss1D`, the regularity of its
unique minimizer `w*_ε` and perturbed gradient descent map `ψ(ε, w)`, and the existence of a
stable period-`k` cycle (`k > 1`) for every supercritical step size `γ ∈ (1, 2]` on an explicit
non-separable binary classification dataset under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05033.perturbedLoss1D`: perturbed objective
  `classificationLoss1D ℓ x y w + c * ellEps1D ℓ ε w`.
* `Papers.arxiv_2406_05033.perturbedLoss1D_minimizer_existsUnique`: existence and uniqueness of
  the global minimizer `w*_ε` for every `ε : ℝ`.
* `Papers.arxiv_2406_05033.perturbedMinimizer1D` and
  `Papers.arxiv_2406_05033.continuous_perturbation_wstar_epsilon`: global continuity (via a
  three-point convexity sandwich) and `C^1` smoothness of `ε ↦ w*_ε` on all of `ℝ`.
* `Papers.arxiv_2406_05033.perturbedStepSize1D`,
  `Papers.arxiv_2406_05033.perturbedGDMap1D`,
  `Papers.arxiv_2406_05033.perturbed_T_regularity`, and
  `Papers.arxiv_2406_05033.perturbed_T_contDiffOn_of_deriv3_decay`: regularity of the perturbed
  step size and GD map `ψ(ε, w)`.
* `Papers.arxiv_2406_05033.one_dim_convergence_to_cycle`: main 1D cycle theorem
  (`thm:1d-convergence-to-cycle`).

## Source correspondence

Read against `sections/1d-case.tex` (`arXiv:2406.05033v3`) and
`sections/appendix/app-1d-proofs.tex`:
* `\label{thm:1d-convergence-to-cycle}` (`1d-case.tex:41–50`, `app-1d-proofs.tex:110–274`):
  `one_dim_convergence_to_cycle`.
* `\label{lemma:continuous-perturbation-wstar-epsilon}` (`app-1d-proofs.tex:485–534`):
  `perturbedLoss1D`, `perturbedMinimizer1D`, `continuous_perturbation_wstar_epsilon`.
* `\label{lemma:perturbed-T-differentiable}` (`app-1d-proofs.tex:536–560`):
  `perturbedStepSize1D`, `perturbedGDMap1D`, `perturbed_T_regularity`,
  `perturbed_T_contDiffOn_of_deriv3_decay`.

## Formalization notes

See `Papers.arxiv_2406_05033.ErrataPerturbed` and `Papers/arxiv_2406_05033/README.md`
(`## Formalization Notes`) for why `C^1` smoothness of `ψ` at `(0, w)` (`w ≠ 0`) requires an
extra third-derivative tail decay hypothesis beyond `IndividualLossAssumption`, while
`perturbed_T_regularity` suffices unconditionally for `one_dim_convergence_to_cycle`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2406_05033

/-! ### 1. Perturbed 1D Objective and Minimizer Existence/Uniqueness -/

/-- Perturbed 1D classification objective `L_ε(w) = L(w) + c * ellEps1D ℓ ε w`. -/
def perturbedLoss1D (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c ε w : ℝ) : ℝ :=
  classificationLoss1D ℓ x y w + c * ellEps1D ℓ ε w

theorem perturbedLoss1D_def (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c ε w : ℝ) :
    perturbedLoss1D ℓ x y c ε w = classificationLoss1D ℓ x y w + c * ellEps1D ℓ ε w := by rfl

theorem perturbedLoss1D_apply (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c ε w : ℝ) :
    perturbedLoss1D ℓ x y c ε w = classificationLoss1D ℓ x y w + c * ellEps1D ℓ ε w := by rfl

theorem perturbedLoss1D_zero (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c w : ℝ) :
    perturbedLoss1D ℓ x y c 0 w = classificationLoss1D ℓ x y w + c * max (-w) 0 := by
  rw [perturbedLoss1D_def, ellEps1D_zero]

theorem perturbedLoss1D_of_ne_zero (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (w : ℝ) :
    perturbedLoss1D ℓ x y c ε w =
      classificationLoss1D ℓ x y w + c * (ε ^ 2 * ℓ (-w / ε ^ 2)) := by
  rw [perturbedLoss1D_def, ellEps1D_of_ne_zero ℓ hε]

private lemma ellEpsDerivWW_nonneg {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (ε w : ℝ) : 0 ≤ ellEpsDerivWW ℓ ε w := by
  by_cases hε : ε = 0
  · subst hε; rw [ellEpsDerivWW_zero]
  · rw [ellEpsDerivWW_of_ne_zero ℓ hε]
    exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (hℓ.deriv2_pos _).le

private lemma classificationLoss1D_convexOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (classificationLoss1D ℓ x y) :=
  convexOn_univ_of_deriv2_nonneg
    (fun w ↦ (classificationLoss1D_hasDerivAt hℓ x y w).differentiableAt)
    (fun w ↦ (classificationLoss1D_hasDerivAt_deriv hℓ x y w).differentiableAt)
    (classificationLoss1D_deriv2_nonneg hℓ x y)

private lemma convexOn_isMinOn_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x₀ : ℝ} (hd : HasDerivAt f 0 x₀) :
    IsMinOn f Set.univ x₀ :=
  hf.isMinOn_of_rightDeriv_eq_zero (by rw [interior_univ]; exact mem_univ x₀)
    (by rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x₀)])

theorem perturbedLoss1D_hasDerivAt {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (c : ℝ) {ε w : ℝ} (hp : (ε, w) ≠ (0, 0)) :
    HasDerivAt (perturbedLoss1D ℓ x y c ε)
      (deriv (classificationLoss1D ℓ x y) w + c * ellEpsDerivW ℓ ε w) w := by
  have heq : perturbedLoss1D ℓ x y c ε =
      fun z : ℝ ↦ classificationLoss1D ℓ x y z + c * ellEps1D ℓ ε z :=
    funext (perturbedLoss1D_apply ℓ x y c ε)
  rw [heq]
  exact ((classificationLoss1D_hasDerivAt hℓ x y w).differentiableAt.hasDerivAt).fun_add
    ((ellEps1D_hasDerivAt_w hℓ hp).const_mul c)

theorem perturbedLoss1D_deriv {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (c : ℝ) {ε w : ℝ} (hp : (ε, w) ≠ (0, 0)) :
    deriv (perturbedLoss1D ℓ x y c ε) w =
      deriv (classificationLoss1D ℓ x y) w + c * ellEpsDerivW ℓ ε w :=
  (perturbedLoss1D_hasDerivAt hℓ x y c hp).deriv

theorem perturbedLoss1D_hasDerivAt_deriv {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (c : ℝ) {ε w : ℝ} (hp : (ε, w) ≠ (0, 0)) :
    HasDerivAt (deriv (perturbedLoss1D ℓ x y c ε))
      (deriv (deriv (classificationLoss1D ℓ x y)) w + c * ellEpsDerivWW ℓ ε w) w := by
  have hd : HasDerivAt (fun z : ℝ ↦ deriv (classificationLoss1D ℓ x y) z +
      c * ellEpsDerivW ℓ ε z)
      (deriv (deriv (classificationLoss1D ℓ x y)) w + c * ellEpsDerivWW ℓ ε w) w :=
    ((classificationLoss1D_hasDerivAt_deriv hℓ x y w).differentiableAt.hasDerivAt).fun_add
      ((ellEpsDerivW_hasDerivAt_w hℓ hp).const_mul c)
  have hev : deriv (perturbedLoss1D ℓ x y c ε) =ᶠ[𝓝 w]
      fun z : ℝ ↦ deriv (classificationLoss1D ℓ x y) z + c * ellEpsDerivW ℓ ε z := by
    by_cases hε : ε = 0
    · have hw : w ≠ 0 := fun h0 ↦ hp (Prod.ext hε h0)
      filter_upwards [isOpen_ne.mem_nhds hw] with z hz
      exact perturbedLoss1D_deriv hℓ x y c (fun h0 ↦ hz (Prod.ext_iff.1 h0).2)
    · filter_upwards with z
      exact perturbedLoss1D_deriv hℓ x y c (fun h0 ↦ hε (Prod.ext_iff.1 h0).1)
  exact hd.congr_of_eventuallyEq hev

theorem perturbedLoss1D_deriv2 {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (c : ℝ) {ε w : ℝ} (hp : (ε, w) ≠ (0, 0)) :
    deriv (deriv (perturbedLoss1D ℓ x y c ε)) w =
      deriv (deriv (classificationLoss1D ℓ x y)) w + c * ellEpsDerivWW ℓ ε w :=
  (perturbedLoss1D_hasDerivAt_deriv hℓ x y c hp).deriv

theorem perturbedLoss1D_contDiff_of_ne_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (c : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ 3 (perturbedLoss1D ℓ x y c ε) := by
  have heq : perturbedLoss1D ℓ x y c ε =
      fun w : ℝ ↦ classificationLoss1D ℓ x y w + c * (ε ^ 2 * ℓ (-w / ε ^ 2)) :=
    funext (perturbedLoss1D_of_ne_zero ℓ x y c hε)
  rw [heq]
  exact (classificationLoss1D_contDiff hℓ x y).add
    (contDiff_const.mul (contDiff_const.mul (hℓ.contDiff.comp (contDiff_id.neg.div_const _))))

theorem perturbedLoss1D_convexOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    ConvexOn ℝ Set.univ (perturbedLoss1D ℓ x y c ε) := by
  have heq : perturbedLoss1D ℓ x y c ε =
      classificationLoss1D ℓ x y + (fun w : ℝ ↦ c • ellEps1D ℓ ε w) := by
    ext w; simp [perturbedLoss1D_apply, smul_eq_mul]
  rw [heq]
  exact (classificationLoss1D_convexOn hℓ x y).add ((ellEps1D_convexOn_w hℓ ε).smul hc)

theorem perturbedLoss1D_strictConvex {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    StrictConvexOn ℝ Set.univ (perturbedLoss1D ℓ x y c ε) := by
  have heq : perturbedLoss1D ℓ x y c ε =
      classificationLoss1D ℓ x y + (fun w : ℝ ↦ c • ellEps1D ℓ ε w) := by
    ext w; simp [perturbedLoss1D_apply, smul_eq_mul]
  rw [heq]
  exact (classificationLoss1D_strictConvex hℓ hn hy hx).add_convexOn
    ((ellEps1D_convexOn_w hℓ ε).smul hc)

theorem perturbedLoss1D_continuous {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (c : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ perturbedLoss1D ℓ x y c p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ perturbedLoss1D ℓ x y c p.1 p.2) =
      fun p : ℝ × ℝ ↦ classificationLoss1D ℓ x y p.2 + c * ellEps1D ℓ p.1 p.2 :=
    funext fun p ↦ perturbedLoss1D_apply ℓ x y c p.1 p.2
  rw [heq]
  exact ((classificationLoss1D_continuous hℓ x y).comp continuous_snd).add
    (continuous_const.mul (continuous_ellEps1D hℓ))

theorem perturbedLoss1D_zero_isMinOn {ℓ : ℝ → ℝ}
    {n : ℕ} {x y : Fin n → ℝ} {wstar c : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar)
    (hwstar : 0 < wstar) (hc : 0 ≤ c) :
    IsMinOn (perturbedLoss1D ℓ x y c 0) Set.univ wstar := by
  intro w _
  change perturbedLoss1D ℓ x y c 0 wstar ≤ perturbedLoss1D ℓ x y c 0 w
  rw [perturbedLoss1D_zero, perturbedLoss1D_zero, max_eq_right (neg_nonpos.2 hwstar.le),
    mul_zero, add_zero]
  have h1 : classificationLoss1D ℓ x y wstar ≤ classificationLoss1D ℓ x y w := hmin (mem_univ w)
  have h2 : 0 ≤ c * max (-w) 0 := mul_nonneg hc (le_max_right _ _)
  linarith

theorem perturbedLoss1D_minimizer_existsUnique {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    ∃! w : ℝ, IsMinOn (perturbedLoss1D ℓ x y c ε) Set.univ w := by
  have hstrict := perturbedLoss1D_strictConvex hℓ hn hy hx hc ε
  suffices hex : ∃ w : ℝ, IsMinOn (perturbedLoss1D ℓ x y c ε) Set.univ w by
    obtain ⟨w₀, hw₀⟩ := hex
    exact ⟨w₀, hw₀, fun w hw ↦ hstrict.eq_of_isMinOn hw hw₀ (mem_univ w) (mem_univ w₀)⟩
  by_cases hε : ε = 0
  · subst hε; exact ⟨wstar, perturbedLoss1D_zero_isMinOn hmin hwstar hc⟩
  · let L := classificationLoss1D ℓ x y
    let Lε := perturbedLoss1D ℓ x y c ε
    have hL'_mono : StrictMono (deriv L) :=
      strictMono_of_deriv_pos (classificationLoss1D_deriv2_pos hℓ hn hy hx)
    have hwstar_zero : deriv L wstar = 0 :=
      (classificationLoss1D_isMinOn_iff_deriv_eq_zero hℓ x y wstar).1 hmin
    have hL'1_pos : 0 < deriv L (wstar + 1) := by
      rw [← hwstar_zero]; exact hL'_mono (by linarith)
    have hd_wstar : deriv Lε wstar ≤ 0 := by
      rw [perturbedLoss1D_deriv hℓ x y c (fun h ↦ hε (Prod.ext_iff.1 h).1), hwstar_zero, zero_add,
        ellEpsDerivW_of_ne_zero ℓ hε]
      exact mul_nonpos_of_nonneg_of_nonpos hc (neg_nonpos.2 (hℓ.deriv_pos _).le)
    have harg_bot : Tendsto (fun w : ℝ ↦ -w / ε ^ 2) atTop atBot := by
      have hpos : 0 < (ε ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_ne_zero hε)
      simpa [div_eq_mul_inv] using tendsto_neg_atTop_atBot.atBot_mul_const hpos
    have htail : Tendsto (fun w : ℝ ↦ -c * deriv ℓ (-w / ε ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -c)).mul (hℓ.tendsto_deriv_atBot.comp harg_bot)
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (htail.eventually (Ioi_mem_nhds (by linarith : -(deriv L (wstar + 1) / 2) < 0)))
    let W : ℝ := max M (wstar + 1)
    have hd_W : 0 ≤ deriv Lε W := by
      rw [perturbedLoss1D_deriv hℓ x y c (fun h ↦ hε (Prod.ext_iff.1 h).1),
        ellEpsDerivW_of_ne_zero ℓ hε]
      have h1 : deriv L (wstar + 1) ≤ deriv L W := hL'_mono.monotone (le_max_right _ _)
      have h2 := hM W (le_max_left _ _)
      linarith
    have hd_cont : Continuous (deriv Lε) :=
      ((perturbedLoss1D_contDiff_of_ne_zero hℓ x y c hε).iterate_deriv' 2 1).continuous
    have hw_le_W : wstar ≤ W := by
      dsimp only [W]
      linarith [le_max_right M (wstar + 1)]
    obtain ⟨w₀, _, hw₀_eq⟩ := intermediate_value_Icc hw_le_W hd_cont.continuousOn ⟨hd_wstar, hd_W⟩
    refine ⟨w₀, convexOn_isMinOn_of_hasDerivAt_zero (perturbedLoss1D_convexOn hℓ x y hc ε) ?_⟩
    have hda := perturbedLoss1D_hasDerivAt hℓ x y c (w := w₀) (fun h ↦ hε (Prod.ext_iff.1 h).1)
    rwa [← hda.deriv, hw₀_eq] at hda

/-! ### 2. Smooth Perturbed Minimizer (`lemma:continuous-perturbation-wstar-epsilon`) -/

/-- Unique global minimizer `w*_ε` of `perturbedLoss1D ℓ x y c ε`. -/
def perturbedMinimizer1D (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c ε : ℝ) : ℝ :=
  Classical.epsilon (fun w : ℝ ↦ IsMinOn (perturbedLoss1D ℓ x y c ε) Set.univ w)

theorem perturbedMinimizer1D_def (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c ε : ℝ) :
    perturbedMinimizer1D ℓ x y c ε =
      Classical.epsilon (fun w : ℝ ↦ IsMinOn (perturbedLoss1D ℓ x y c ε) Set.univ w) := by rfl

theorem perturbedMinimizer1D_isMinOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    IsMinOn (perturbedLoss1D ℓ x y c ε) Set.univ (perturbedMinimizer1D ℓ x y c ε) := by
  obtain ⟨w, hw, _⟩ :=
    perturbedLoss1D_minimizer_existsUnique hℓ hn hy hx hmin hwstar hc ε
  exact Classical.epsilon_spec ⟨w, hw⟩

theorem perturbedMinimizer1D_eq_of_isMinOn {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) {ε w : ℝ}
    (hw : IsMinOn (perturbedLoss1D ℓ x y c ε) Set.univ w) :
    perturbedMinimizer1D ℓ x y c ε = w := by
  obtain ⟨u, _, hu_uniq⟩ :=
    perturbedLoss1D_minimizer_existsUnique hℓ hn hy hx hmin hwstar hc ε
  exact (hu_uniq _ (perturbedMinimizer1D_isMinOn hℓ hn hy hx hmin hwstar hc ε)).trans
    (hu_uniq _ hw).symm

theorem perturbedMinimizer1D_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) :
    perturbedMinimizer1D ℓ x y c 0 = wstar :=
  perturbedMinimizer1D_eq_of_isMinOn hℓ hn hy hx hmin hwstar hc
    (perturbedLoss1D_zero_isMinOn hmin hwstar hc)

theorem perturbedMinimizer1D_ge_wstar {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    wstar ≤ perturbedMinimizer1D ℓ x y c ε := by
  by_cases hε : ε = 0
  · subst hε; rw [perturbedMinimizer1D_zero hℓ hn hy hx hmin hwstar hc]
  · let wε := perturbedMinimizer1D ℓ x y c ε
    have hmin_ε := perturbedMinimizer1D_isMinOn hℓ hn hy hx hmin hwstar hc ε
    have hloc : IsLocalMin (perturbedLoss1D ℓ x y c ε) wε :=
      Filter.Eventually.of_forall fun z ↦ hmin_ε (mem_univ z)
    have hderiv_wε : deriv (perturbedLoss1D ℓ x y c ε) wε = 0 := hloc.deriv_eq_zero
    rw [perturbedLoss1D_deriv hℓ x y c (fun h ↦ hε (Prod.ext_iff.1 h).1),
      ellEpsDerivW_of_ne_zero ℓ hε] at hderiv_wε
    have hwstar_zero : deriv (classificationLoss1D ℓ x y) wstar = 0 :=
      (classificationLoss1D_isMinOn_iff_deriv_eq_zero hℓ x y wstar).1 hmin
    have hL'_le : deriv (classificationLoss1D ℓ x y) wstar ≤
        deriv (classificationLoss1D ℓ x y) wε := by
      rw [hwstar_zero]
      have hpos : 0 < deriv ℓ (-wε / ε ^ 2) := hℓ.deriv_pos _
      linarith [mul_nonneg hc hpos.le]
    have hmono : StrictMono (deriv (classificationLoss1D ℓ x y)) :=
      strictMono_of_deriv_pos (classificationLoss1D_deriv2_pos hℓ hn hy hx)
    exact hmono.le_iff_le.1 hL'_le

theorem perturbedMinimizer1D_pos {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    0 < perturbedMinimizer1D ℓ x y c ε :=
  lt_of_lt_of_le hwstar (perturbedMinimizer1D_ge_wstar hℓ hn hy hx hmin hwstar hc ε)

private lemma convexOn_not_mem_segment_of_lt {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {w w₀ v t : ℝ} (hmin : IsMinOn f Set.univ w) (hlt : f w₀ < f v)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hcomb : t * w + (1 - t) * w₀ = v) : False := by
  have hcv := hf.2 (mem_univ w) (mem_univ w₀) ht0 (sub_nonneg.2 ht1) (add_sub_cancel t 1)
  simp only [smul_eq_mul] at hcv
  rw [hcomb] at hcv
  have hle : f w ≤ f w₀ := hmin (mem_univ w₀)
  nlinarith

/-- Continuity of `ε ↦ perturbedMinimizer1D ℓ x y c ε` on `ℝ` via the 3-point convexity
sandwich. -/
theorem perturbedMinimizer1D_continuous {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) :
    Continuous (perturbedMinimizer1D ℓ x y c) := by
  let wfn := perturbedMinimizer1D ℓ x y c
  rw [continuous_iff_continuousAt]
  intro ε₀
  rw [Metric.continuousAt_iff]
  intro δ hδ
  let w₀ := wfn ε₀
  have hw₀_min := perturbedMinimizer1D_isMinOn hℓ hn hy hx hmin hwstar hc ε₀
  have hlt_strict : ∀ u : ℝ, u ≠ w₀ →
      perturbedLoss1D ℓ x y c ε₀ w₀ < perturbedLoss1D ℓ x y c ε₀ u := fun u hu ↦ by
    refine lt_of_le_of_ne (hw₀_min (mem_univ u)) fun heq ↦ hu ?_
    have hu_min : IsMinOn (perturbedLoss1D ℓ x y c ε₀) Set.univ u := fun z hz ↦ by
      rw [← heq]; exact hw₀_min hz
    exact (perturbedMinimizer1D_eq_of_isMinOn hℓ hn hy hx hmin hwstar hc hu_min).symm
  have hlt_left := hlt_strict (w₀ - δ) (by linarith)
  have hlt_right := hlt_strict (w₀ + δ) (by linarith)
  have hcont_at : ∀ u : ℝ, Continuous (fun ε : ℝ ↦ perturbedLoss1D ℓ x y c ε u) := fun u ↦
    (perturbedLoss1D_continuous hℓ x y c).comp (continuous_id.prodMk continuous_const)
  have hev_left : ∀ᶠ ε in 𝓝 ε₀,
      perturbedLoss1D ℓ x y c ε w₀ < perturbedLoss1D ℓ x y c ε (w₀ - δ) :=
    ((hcont_at (w₀ - δ)).continuousAt.sub (hcont_at w₀).continuousAt).eventually
      (Ioi_mem_nhds (by linarith : 0 < perturbedLoss1D ℓ x y c ε₀ (w₀ - δ) -
        perturbedLoss1D ℓ x y c ε₀ w₀))
      |>.mono fun _ h ↦ by dsimp only [Pi.sub_apply] at h; linarith
  have hev_right : ∀ᶠ ε in 𝓝 ε₀,
      perturbedLoss1D ℓ x y c ε w₀ < perturbedLoss1D ℓ x y c ε (w₀ + δ) :=
    ((hcont_at (w₀ + δ)).continuousAt.sub (hcont_at w₀).continuousAt).eventually
      (Ioi_mem_nhds (by linarith : 0 < perturbedLoss1D ℓ x y c ε₀ (w₀ + δ) -
        perturbedLoss1D ℓ x y c ε₀ w₀))
      |>.mono fun _ h ↦ by dsimp only [Pi.sub_apply] at h; linarith
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 (hev_left.and hev_right)
  refine ⟨r, hr_pos, fun {ε} hε ↦ ?_⟩
  obtain ⟨hL_left, hL_right⟩ := hr hε
  have hconv := perturbedLoss1D_convexOn hℓ x y hc ε
  have hwε_min := perturbedMinimizer1D_isMinOn hℓ hn hy hx hmin hwstar hc ε
  have hgt_left : w₀ - δ < wfn ε := by
    by_contra hle; push Not at hle
    have hden : 0 < w₀ - wfn ε := by linarith
    have ht1 : δ / (w₀ - wfn ε) ≤ 1 := (div_le_one hden).2 (by linarith)
    exact convexOn_not_mem_segment_of_lt hconv hwε_min hL_left (by positivity) ht1
      (by field_simp [hden.ne']; ring)
  have hlt_right' : wfn ε < w₀ + δ := by
    by_contra hge; push Not at hge
    have hden : 0 < wfn ε - w₀ := by linarith
    have ht1 : δ / (wfn ε - w₀) ≤ 1 := (div_le_one hden).2 (by linarith)
    exact convexOn_not_mem_segment_of_lt hconv hwε_min hL_right (by positivity) ht1
      (by field_simp [hden.ne']; ring)
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Global `C^1` smoothness of `ε ↦ perturbedMinimizer1D ℓ x y c ε` on all `ℝ` (including
`ε = 0`) via `implicit_function_theorem` on `G(ε, w) = L'(w) + c * ellEpsDerivW ℓ ε w`. -/
theorem perturbedMinimizer1D_contDiff {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) :
    ContDiff ℝ 1 (perturbedMinimizer1D ℓ x y c) := by
  let wfn := perturbedMinimizer1D ℓ x y c
  let G : ℝ × ℝ → ℝ := fun p ↦ deriv (classificationLoss1D ℓ x y) p.2 + c * ellEpsDerivW ℓ p.1 p.2
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ≠ (0, 0)}
  have hG_cd : ContDiffOn ℝ 1 G U := by
    have hL'_cd : ContDiff ℝ 1 (deriv (classificationLoss1D ℓ x y)) := by
      have h1 : deriv (classificationLoss1D ℓ x y) = deriv^[1] (classificationLoss1D ℓ x y) := by
        ext z; simp
      rw [h1]
      exact ((classificationLoss1D_contDiff hℓ x y).iterate_deriv' 2 1).of_le (by norm_num)
    exact (hL'_cd.comp contDiff_snd).contDiffOn.add
      (contDiffOn_const.mul (ellEpsDerivW_contDiffOn hℓ))
  rw [contDiff_iff_contDiffAt]
  intro ε₀
  let w₀ := wfn ε₀
  have hw₀_pos : 0 < w₀ := perturbedMinimizer1D_pos hℓ hn hy hx hmin hwstar hc ε₀
  have hp_mem : (ε₀, w₀) ∈ U := fun h0 ↦ hw₀_pos.ne' (Prod.ext_iff.1 h0).2
  have hG0 : G (ε₀, w₀) = 0 := by
    dsimp only [G]
    rw [← perturbedLoss1D_deriv hℓ x y c hp_mem]
    have hmin₀ := perturbedMinimizer1D_isMinOn hℓ hn hy hx hmin hwstar hc ε₀
    have hloc : IsLocalMin (perturbedLoss1D ℓ x y c ε₀) w₀ :=
      Filter.Eventually.of_forall fun z ↦ hmin₀ (mem_univ z)
    exact hloc.deriv_eq_zero
  have hG_deriv : deriv (fun w : ℝ ↦ G (ε₀, w)) w₀ ≠ 0 := by
    have hd : HasDerivAt (fun w : ℝ ↦ G (ε₀, w))
        (deriv (deriv (classificationLoss1D ℓ x y)) w₀ + c * ellEpsDerivWW ℓ ε₀ w₀) w₀ :=
      ((classificationLoss1D_hasDerivAt_deriv hℓ x y w₀).differentiableAt.hasDerivAt).fun_add
        ((ellEpsDerivW_hasDerivAt_w hℓ hp_mem).const_mul c)
    rw [hd.deriv]
    have hpos1 := classificationLoss1D_deriv2_pos hℓ hn hy hx w₀
    have hnn2 := mul_nonneg hc (ellEpsDerivWW_nonneg hℓ ε₀ w₀)
    linarith
  obtain ⟨I, _, _, ω, hI_open, hε₀I, _, _, hω₀, hω_cd, hω_sol, _⟩ :=
    implicit_function_theorem isOpen_ne hp_mem hG_cd hG0 hG_deriv
  have hω_cont : ContinuousAt ω ε₀ := hω_cd.continuousOn.continuousAt (hI_open.mem_nhds hε₀I)
  have hev_pos : ∀ᶠ ε in 𝓝 ε₀, ε ∈ I ∧ 0 < ω ε :=
    Filter.inter_mem (hI_open.mem_nhds hε₀I) (hω_cont.eventually (Ioi_mem_nhds (by rwa [hω₀])))
  have heq_nhds : ω =ᶠ[𝓝 ε₀] wfn := by
    filter_upwards [hev_pos] with ε ⟨hεI, hωε_pos⟩
    have hpε : (ε, ω ε) ∈ U := fun h0 ↦ hωε_pos.ne' (Prod.ext_iff.1 h0).2
    have hda : HasDerivAt (perturbedLoss1D ℓ x y c ε) 0 (ω ε) := by
      have h := perturbedLoss1D_hasDerivAt hℓ x y c hpε
      have hGε : deriv (classificationLoss1D ℓ x y) (ω ε) + c * ellEpsDerivW ℓ ε (ω ε) = 0 :=
        (hω_sol ε hεI).2
      rwa [hGε] at h
    have hmin_ε := convexOn_isMinOn_of_hasDerivAt_zero (perturbedLoss1D_convexOn hℓ x y hc ε) hda
    exact (perturbedMinimizer1D_eq_of_isMinOn hℓ hn hy hx hmin hwstar hc hmin_ε).symm
  exact (hω_cd.contDiffAt (hI_open.mem_nhds hε₀I)).congr_of_eventuallyEq heq_nhds.symm

/-- Continuity and global `C^1` smoothness of the perturbed minimizer `w*_ε`
(`lemma:continuous-perturbation-wstar-epsilon`, `app-1d-proofs.tex:485–534`). -/
theorem continuous_perturbation_wstar_epsilon {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) :
    Continuous (perturbedMinimizer1D ℓ x y c) ∧
      ContDiff ℝ 1 (perturbedMinimizer1D ℓ x y c) ∧
      perturbedMinimizer1D ℓ x y c 0 = wstar ∧
      (∀ ε : ℝ, IsMinOn (perturbedLoss1D ℓ x y c ε) Set.univ (perturbedMinimizer1D ℓ x y c ε)) :=
  ⟨perturbedMinimizer1D_continuous hℓ hn hy hx hmin hwstar hc,
    perturbedMinimizer1D_contDiff hℓ hn hy hx hmin hwstar hc,
    perturbedMinimizer1D_zero hℓ hn hy hx hmin hwstar hc,
    perturbedMinimizer1D_isMinOn hℓ hn hy hx hmin hwstar hc⟩

/-! ### 3. Perturbed Step Size, GD Map, and Regularity (`lemma:perturbed-T-differentiable`) -/

/-- Perturbed step size `η_ε = γ / L''_ε(w*_ε)` written explicitly via `L''(w*_ε) +
c * ellEpsDerivWW ℓ ε (w*_ε)`. -/
def perturbedStepSize1D (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c γ ε : ℝ) : ℝ :=
  let wε := perturbedMinimizer1D ℓ x y c ε
  γ / (deriv (deriv (classificationLoss1D ℓ x y)) wε + c * ellEpsDerivWW ℓ ε wε)

theorem perturbedStepSize1D_def (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c γ ε : ℝ) :
    perturbedStepSize1D ℓ x y c γ ε =
      let wε := perturbedMinimizer1D ℓ x y c ε
      γ / (deriv (deriv (classificationLoss1D ℓ x y)) wε + c * ellEpsDerivWW ℓ ε wε) := by rfl

@[simp] theorem perturbedStepSize1D_apply (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c γ ε : ℝ) :
    perturbedStepSize1D ℓ x y c γ ε =
      γ / (deriv (deriv (classificationLoss1D ℓ x y)) (perturbedMinimizer1D ℓ x y c ε) +
        c * ellEpsDerivWW ℓ ε (perturbedMinimizer1D ℓ x y c ε)) := by rfl

theorem perturbedStepSize1D_eq_div_deriv2 {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) (γ ε : ℝ) :
    perturbedStepSize1D ℓ x y c γ ε =
      γ / deriv (deriv (perturbedLoss1D ℓ x y c ε)) (perturbedMinimizer1D ℓ x y c ε) := by
  have hpos := perturbedMinimizer1D_pos hℓ hn hy hx hmin hwstar hc ε
  rw [perturbedStepSize1D_apply, perturbedLoss1D_deriv2 hℓ x y c
    (w := perturbedMinimizer1D ℓ x y c ε) (fun h ↦ hpos.ne' (Prod.ext_iff.1 h).2)]

theorem perturbedStepSize1D_pos {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) (ε : ℝ) :
    0 < perturbedStepSize1D ℓ x y c γ ε := by
  rw [perturbedStepSize1D_apply]
  have h1 := classificationLoss1D_deriv2_pos hℓ hn hy hx (perturbedMinimizer1D ℓ x y c ε)
  have h2 := mul_nonneg hc (ellEpsDerivWW_nonneg hℓ ε (perturbedMinimizer1D ℓ x y c ε))
  exact div_pos hγ (by linarith)

theorem perturbedStepSize1D_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) (γ : ℝ) :
    perturbedStepSize1D ℓ x y c γ 0 = γ / deriv (deriv (classificationLoss1D ℓ x y)) wstar := by
  rw [perturbedStepSize1D_apply, perturbedMinimizer1D_zero hℓ hn hy hx hmin hwstar hc,
    ellEpsDerivWW_zero, mul_zero, add_zero]

theorem perturbedStepSize1D_continuous {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) (γ : ℝ) :
    Continuous (perturbedStepSize1D ℓ x y c γ) := by
  let wfn := perturbedMinimizer1D ℓ x y c
  have hw_cont : Continuous wfn := perturbedMinimizer1D_continuous hℓ hn hy hx hmin hwstar hc
  have hww_cont : Continuous (fun ε : ℝ ↦ ellEpsDerivWW ℓ ε (wfn ε)) :=
    (ellEpsDerivWW_continuousOn hℓ).comp_continuous (continuous_id.prodMk hw_cont) fun ε ↦
      fun h0 ↦ (perturbedMinimizer1D_pos hℓ hn hy hx hmin hwstar hc ε).ne'
        (Prod.ext_iff.1 h0).2
  have hden_cont : Continuous (fun ε : ℝ ↦
      deriv (deriv (classificationLoss1D ℓ x y)) (wfn ε) + c * ellEpsDerivWW ℓ ε (wfn ε)) :=
    ((classificationLoss1D_continuous_deriv2 hℓ x y).comp hw_cont).add
      (continuous_const.mul hww_cont)
  have hden_ne : ∀ ε : ℝ,
      deriv (deriv (classificationLoss1D ℓ x y)) (wfn ε) + c * ellEpsDerivWW ℓ ε (wfn ε) ≠ 0 :=
    fun ε ↦ by
      have h1 := classificationLoss1D_deriv2_pos hℓ hn hy hx (wfn ε)
      have h2 := mul_nonneg hc (ellEpsDerivWW_nonneg hℓ ε (wfn ε))
      linarith
  have heq : perturbedStepSize1D ℓ x y c γ = fun ε : ℝ ↦
      γ / (deriv (deriv (classificationLoss1D ℓ x y)) (wfn ε) + c * ellEpsDerivWW ℓ ε (wfn ε)) :=
    funext (perturbedStepSize1D_apply ℓ x y c γ)
  rw [heq]
  exact continuous_const.div hden_cont hden_ne

theorem perturbedStepSize1D_contDiffOn_ne_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) (γ : ℝ) :
    ContDiffOn ℝ 1 (perturbedStepSize1D ℓ x y c γ) {ε : ℝ | ε ≠ 0} := by
  let wfn := perturbedMinimizer1D ℓ x y c
  have hw_cd : ContDiff ℝ 1 wfn := perturbedMinimizer1D_contDiff hℓ hn hy hx hmin hwstar hc
  have hL2_cd : ContDiff ℝ 1 (deriv (deriv (classificationLoss1D ℓ x y))) := by
    have h2 : deriv (deriv (classificationLoss1D ℓ x y)) =
        deriv^[2] (classificationLoss1D ℓ x y) := by ext z; simp
    rw [h2]
    exact (classificationLoss1D_contDiff hℓ x y).iterate_deriv' 1 2
  have hww_cd : ContDiffOn ℝ 1 (fun ε : ℝ ↦ ellEpsDerivWW ℓ ε (wfn ε)) {ε : ℝ | ε ≠ 0} := by
    have heq : EqOn (fun ε : ℝ ↦ ellEpsDerivWW ℓ ε (wfn ε))
        (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * deriv (deriv ℓ) (-wfn ε / ε ^ 2)) {ε : ℝ | ε ≠ 0} :=
      fun ε hε ↦ ellEpsDerivWW_of_ne_zero ℓ hε (wfn ε)
    refine ContDiffOn.congr ?_ heq
    have hsq_ne : ∀ ε ∈ {ε : ℝ | ε ≠ 0}, ε ^ 2 ≠ 0 := fun ε hε ↦ pow_ne_zero 2 hε
    have hinv : ContDiffOn ℝ 1 (fun ε : ℝ ↦ (ε ^ 2)⁻¹) {ε : ℝ | ε ≠ 0} :=
      (contDiffOn_id.pow 2).inv hsq_ne
    have harg : ContDiffOn ℝ 1 (fun ε : ℝ ↦ -wfn ε / ε ^ 2) {ε : ℝ | ε ≠ 0} :=
      hw_cd.contDiffOn.neg.div (contDiffOn_id.pow 2) hsq_ne
    exact hinv.mul (hℓ.contDiff_deriv2.comp_contDiffOn harg)
  have hden_cd : ContDiffOn ℝ 1 (fun ε : ℝ ↦
      deriv (deriv (classificationLoss1D ℓ x y)) (wfn ε) + c * ellEpsDerivWW ℓ ε (wfn ε))
      {ε : ℝ | ε ≠ 0} :=
    (hL2_cd.comp hw_cd).contDiffOn.add (contDiffOn_const.mul hww_cd)
  have hden_ne : ∀ ε ∈ {ε : ℝ | ε ≠ 0},
      deriv (deriv (classificationLoss1D ℓ x y)) (wfn ε) + c * ellEpsDerivWW ℓ ε (wfn ε) ≠ 0 :=
    fun ε _ ↦ by
      have h1 := classificationLoss1D_deriv2_pos hℓ hn hy hx (wfn ε)
      have h2 := mul_nonneg hc (ellEpsDerivWW_nonneg hℓ ε (wfn ε))
      linarith
  have heq : perturbedStepSize1D ℓ x y c γ = fun ε : ℝ ↦
      γ / (deriv (deriv (classificationLoss1D ℓ x y)) (wfn ε) + c * ellEpsDerivWW ℓ ε (wfn ε)) :=
    funext (perturbedStepSize1D_apply ℓ x y c γ)
  rw [heq]
  exact contDiffOn_const.div hden_cd hden_ne

/-- Perturbed 1D gradient descent map `ψ(ε, w) = w - η_ε * (L'(w) + c * ellEpsDerivW ℓ ε w)`. -/
def perturbedGDMap1D (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c γ ε w : ℝ) : ℝ :=
  w - perturbedStepSize1D ℓ x y c γ ε *
    (deriv (classificationLoss1D ℓ x y) w + c * ellEpsDerivW ℓ ε w)

theorem perturbedGDMap1D_def (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c γ ε w : ℝ) :
    perturbedGDMap1D ℓ x y c γ ε w =
      w - perturbedStepSize1D ℓ x y c γ ε *
        (deriv (classificationLoss1D ℓ x y) w + c * ellEpsDerivW ℓ ε w) := by rfl

theorem perturbedGDMap1D_apply (ℓ : ℝ → ℝ) {n : ℕ} (x y : Fin n → ℝ) (c γ ε w : ℝ) :
    perturbedGDMap1D ℓ x y c γ ε w =
      w - perturbedStepSize1D ℓ x y c γ ε *
        (deriv (classificationLoss1D ℓ x y) w + c * ellEpsDerivW ℓ ε w) := by rfl

theorem perturbedGDMap1D_eq_gdStep1D {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (c γ : ℝ) {ε w : ℝ} (hp : (ε, w) ≠ (0, 0)) :
    perturbedGDMap1D ℓ x y c γ ε w =
      gdStep1D (perturbedLoss1D ℓ x y c ε) (perturbedStepSize1D ℓ x y c γ ε) w := by
  rw [perturbedGDMap1D_apply, gdStep1D_apply, perturbedLoss1D_deriv hℓ x y c hp]

theorem perturbedGDMap1D_eq_gdStep1D_of_ne_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (c γ : ℝ) {ε : ℝ} (hε : ε ≠ 0) (w : ℝ) :
    perturbedGDMap1D ℓ x y c γ ε w =
      gdStep1D (perturbedLoss1D ℓ x y c ε) (perturbedStepSize1D ℓ x y c γ ε) w :=
  perturbedGDMap1D_eq_gdStep1D hℓ x y c γ (fun h ↦ hε (Prod.ext_iff.1 h).1)

/-- Unconditional regularity of the perturbed GD map `ψ(ε, w)`: joint continuity on
`ℝ² \ {(0, 0)}`, joint `C^1` smoothness on `{ε ≠ 0}`, and continuous partial derivative `∂_w ψ`
everywhere on `ℝ² \ {(0, 0)}`. -/
theorem perturbed_T_regularity {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) (γ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ perturbedGDMap1D ℓ x y c γ p.1 p.2)
        {p : ℝ × ℝ | p ≠ (0, 0)} ∧
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ perturbedGDMap1D ℓ x y c γ p.1 p.2)
        {p : ℝ × ℝ | p.1 ≠ 0} ∧
      (∀ p : ℝ × ℝ, p ≠ (0, 0) →
        HasDerivAt (fun w : ℝ ↦ perturbedGDMap1D ℓ x y c γ p.1 w)
          (1 - perturbedStepSize1D ℓ x y c γ p.1 *
            (deriv (deriv (classificationLoss1D ℓ x y)) p.2 + c * ellEpsDerivWW ℓ p.1 p.2))
          p.2) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦
        1 - perturbedStepSize1D ℓ x y c γ p.1 *
          (deriv (deriv (classificationLoss1D ℓ x y)) p.2 + c * ellEpsDerivWW ℓ p.1 p.2))
        {p : ℝ × ℝ | p ≠ (0, 0)} := by
  have hη_cont : Continuous (perturbedStepSize1D ℓ x y c γ) :=
    perturbedStepSize1D_continuous hℓ hn hy hx hmin hwstar hc γ
  have hη_cd : ContDiffOn ℝ 1 (perturbedStepSize1D ℓ x y c γ) {ε : ℝ | ε ≠ 0} :=
    perturbedStepSize1D_contDiffOn_ne_zero hℓ hn hy hx hmin hwstar hc γ
  have hL'_cd : ContDiff ℝ 1 (deriv (classificationLoss1D ℓ x y)) := by
    have h1 : deriv (classificationLoss1D ℓ x y) = deriv^[1] (classificationLoss1D ℓ x y) := by
      ext z; simp
    rw [h1]
    exact ((classificationLoss1D_contDiff hℓ x y).iterate_deriv' 2 1).of_le (by norm_num)
  have heq : (fun p : ℝ × ℝ ↦ perturbedGDMap1D ℓ x y c γ p.1 p.2) = fun p : ℝ × ℝ ↦
      p.2 - perturbedStepSize1D ℓ x y c γ p.1 *
        (deriv (classificationLoss1D ℓ x y) p.2 + c * ellEpsDerivW ℓ p.1 p.2) :=
    funext fun p ↦ perturbedGDMap1D_apply ℓ x y c γ p.1 p.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact continuousOn_snd.sub ((hη_cont.comp continuous_fst).continuousOn.mul
      (((classificationLoss1D_continuous_deriv hℓ x y).comp continuous_snd).continuousOn.add
        (continuousOn_const.mul (ellEpsDerivW_continuousOn hℓ))))
  · rw [heq]
    have hη_fst : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ perturbedStepSize1D ℓ x y c γ p.1)
        {p : ℝ × ℝ | p.1 ≠ 0} := hη_cd.comp contDiffOn_fst fun _ hp ↦ hp
    have hw_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ellEpsDerivW ℓ p.1 p.2)
        {p : ℝ × ℝ | p.1 ≠ 0} :=
      (ellEpsDerivW_contDiffOn hℓ).mono fun p hp h0 ↦ hp (Prod.ext_iff.1 h0).1
    exact contDiffOn_snd.sub (hη_fst.mul
      ((hL'_cd.comp contDiff_snd).contDiffOn.add (contDiffOn_const.mul hw_cd)))
  · intro p hp
    have heq' : (fun w : ℝ ↦ perturbedGDMap1D ℓ x y c γ p.1 w) = fun w : ℝ ↦
        w - perturbedStepSize1D ℓ x y c γ p.1 *
          (deriv (classificationLoss1D ℓ x y) w + c * ellEpsDerivW ℓ p.1 w) :=
      funext fun w ↦ perturbedGDMap1D_apply ℓ x y c γ p.1 w
    rw [heq']
    have hd1 := (classificationLoss1D_hasDerivAt_deriv hℓ x y p.2).differentiableAt.hasDerivAt
    have hd2 := (ellEpsDerivW_hasDerivAt_w hℓ hp).const_mul c
    exact (hasDerivAt_id p.2).fun_sub ((hd1.fun_add hd2).const_mul _)
  · exact continuousOn_const.sub ((hη_cont.comp continuous_fst).continuousOn.mul
      (((classificationLoss1D_continuous_deriv2 hℓ x y).comp continuous_snd).continuousOn.add
        (continuousOn_const.mul (ellEpsDerivWW_continuousOn hℓ))))

private lemma tendsto_sq_mul_deriv3_atBot {ℓ : ℝ → ℝ}
    (hℓ_dec : Tendsto (fun z : ℝ ↦ |z| ^ (5 / 2 : ℝ) * deriv (deriv (deriv ℓ)) z) atBot (𝓝 0)) :
    Tendsto (fun z : ℝ ↦ z ^ 2 * deriv (deriv (deriv ℓ)) z) atBot (𝓝 0) := by
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ (by simpa using hℓ_dec.abs)
  filter_upwards [eventually_le_atBot (-1)] with z hz
  have h1 : (1 : ℝ) ≤ |z| := by rw [abs_of_nonpos (by linarith)]; linarith
  have hpow : z ^ 2 ≤ |z| ^ (5 / 2 : ℝ) := by
    have h2 : |z| ^ (2 : ℝ) ≤ |z| ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    simpa [Real.rpow_natCast, sq_abs] using h2
  dsimp only [Function.comp_def]
  rw [abs_mul, abs_pow, sq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _)]
  exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)

private lemma tendsto_neg_wfn_div_sq_atBot {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ ↦ -perturbedMinimizer1D ℓ x y c t / t ^ 2) (𝓝[≠] 0) atBot := by
  have h0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous (fun t : ℝ ↦ t ^ 2)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hpos : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨h0, eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ ht ↦ sq_pos_of_ne_zero ht)⟩
  have hbase : Tendsto (fun t : ℝ ↦ -wstar / t ^ 2) (𝓝[≠] 0) atBot := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.2 hwstar) (tendsto_inv_nhdsGT_zero.comp hpos)
  refine tendsto_atBot_mono (fun t ↦ ?_) hbase
  exact div_le_div_of_nonneg_right
    (neg_le_neg (perturbedMinimizer1D_ge_wstar hℓ hn hy hx hmin hwstar hc t)) (sq_nonneg t)

/-- Conditional `C^1` smoothness of `ψ(ε, w)` on all of `ℝ² \ {(0, 0)}` under the sharp
third-derivative tail decay condition `|z|^(5/2) ℓ'''(z) → 0` as `z → -∞`. -/
theorem perturbed_T_contDiffOn_of_deriv3_decay {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (hℓ_dec : Tendsto (fun z : ℝ ↦ |z| ^ (5 / 2 : ℝ) * deriv (deriv (deriv ℓ)) z) atBot (𝓝 0))
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) (hwstar : 0 < wstar)
    {c : ℝ} (hc : 0 ≤ c) (γ : ℝ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ perturbedGDMap1D ℓ x y c γ p.1 p.2)
      {p : ℝ × ℝ | p ≠ (0, 0)} := by
  let wfn := perturbedMinimizer1D ℓ x y c
  have hw_cd : ContDiff ℝ 1 wfn := perturbedMinimizer1D_contDiff hℓ hn hy hx hmin hwstar hc
  have hw_cont : Continuous wfn := hw_cd.continuous
  have hw_diff : Differentiable ℝ wfn := hw_cd.differentiable (by norm_num)
  have hdw_cont : Continuous (deriv wfn) := (contDiff_one_iff_deriv.1 hw_cd).2
  have hℓ3_cont : Continuous (deriv (deriv (deriv ℓ))) :=
    (contDiff_one_iff_deriv.1 hℓ.contDiff_deriv2).2
  have harg_bot := tendsto_neg_wfn_div_sq_atBot hℓ hn hy hx hmin hwstar hc
  let g : ℝ → ℝ := fun ε ↦ ellEpsDerivWW ℓ ε (wfn ε)
  let g' : ℝ → ℝ := fun ε ↦
    if ε = 0 then 0
    else (-2 / ε ^ 3) * deriv (deriv ℓ) (-wfn ε / ε ^ 2) +
      (ε ^ 2)⁻¹ * deriv (deriv (deriv ℓ)) (-wfn ε / ε ^ 2) *
        (-deriv wfn ε / ε ^ 2 + 2 * wfn ε / ε ^ 3)
  have hg_hasDeriv : ∀ ε : ℝ, HasDerivAt g (g' ε) ε := by
    intro ε
    by_cases hε : ε = 0
    · subst hε
      simp only [g', ite_true]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hg0 : g 0 = 0 := by simp [g]
      have hfac1 : Tendsto (fun t : ℝ ↦ t / (wfn t) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have h0 : ContinuousAt (fun t : ℝ ↦ t / (wfn t) ^ 2) 0 :=
          continuousAt_id.div (hw_cont.continuousAt.pow 2)
            (pow_ne_zero 2 (perturbedMinimizer1D_pos hℓ hn hy hx hmin hwstar hc 0).ne')
        simpa using h0.continuousWithinAt.tendsto
      have hlim : Tendsto (fun t : ℝ ↦ (t / (wfn t) ^ 2) *
          ((-wfn t / t ^ 2) ^ 2 * deriv (deriv ℓ) (-wfn t / t ^ 2))) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hfac1.mul (hℓ.tendsto_sq_mul_deriv2_atBot.comp harg_bot)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have hwt : wfn t ≠ 0 := (perturbedMinimizer1D_pos hℓ hn hy hx hmin hwstar hc t).ne'
      simp only [zero_add, smul_eq_mul, hg0, sub_zero, g, ellEpsDerivWW_of_ne_zero ℓ ht]
      rw [neg_div]
      field_simp [ht, hwt]
    · simp only [g', hε, ite_false]
      have hev : g =ᶠ[𝓝 ε] fun t : ℝ ↦ (t ^ 2)⁻¹ * deriv (deriv ℓ) (-wfn t / t ^ 2) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hε) fun t ht ↦
          ellEpsDerivWW_of_ne_zero ℓ ht (wfn t)
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hinv2 := (hasDerivAt_pow 2 ε).inv (pow_ne_zero 2 hε)
      have hu : HasDerivAt (fun t : ℝ ↦ -wfn t / t ^ 2)
          (-deriv wfn ε / ε ^ 2 + 2 * wfn ε / ε ^ 3) ε := by
        have hnum : HasDerivAt (fun t : ℝ ↦ -wfn t) (-deriv wfn ε) ε :=
          (hw_diff ε).hasDerivAt.neg
        have hden := hasDerivAt_pow 2 ε
        refine (hnum.div hden (pow_ne_zero 2 hε)).congr_deriv ?_
        field_simp [hε]; ring
      have hd2 := ((hℓ.hasDerivAt_deriv2 (-wfn ε / ε ^ 2)).comp ε hu)
      change HasDerivAt (fun t : ℝ ↦ deriv (deriv ℓ) (-wfn t / t ^ 2)) _ ε at hd2
      refine (hinv2.mul hd2).congr_deriv ?_
      norm_num
      field_simp [hε]
  have hg'_cont : Continuous g' := by
    rw [continuous_iff_continuousAt]
    intro ε
    by_cases hε : ε = 0
    · subst hε
      rw [← continuousWithinAt_compl_self]
      change Tendsto g' (𝓝[≠] 0) (𝓝 (g' 0))
      have hg'0 : g' 0 = 0 := by simp [g']
      rw [hg'0]
      have h1 : Tendsto (fun t : ℝ ↦ (-2 * t / (wfn t) ^ 2) *
          ((-wfn t / t ^ 2) ^ 2 * deriv (deriv ℓ) (-wfn t / t ^ 2))) (𝓝[≠] 0) (𝓝 0) := by
        have hc1 : ContinuousAt (fun t : ℝ ↦ -2 * t / (wfn t) ^ 2) 0 :=
          (continuousAt_const.mul continuousAt_id).div (hw_cont.continuousAt.pow 2)
            (pow_ne_zero 2 (perturbedMinimizer1D_pos hℓ hn hy hx hmin hwstar hc 0).ne')
        simpa using hc1.continuousWithinAt.tendsto.mul
          (hℓ.tendsto_sq_mul_deriv2_atBot.comp harg_bot)
      have h2 : Tendsto (fun t : ℝ ↦ (-deriv wfn t / (wfn t) ^ 2) *
          ((-wfn t / t ^ 2) ^ 2 * deriv (deriv (deriv ℓ)) (-wfn t / t ^ 2)))
          (𝓝[≠] 0) (𝓝 0) := by
        have hc2 : ContinuousAt (fun t : ℝ ↦ -deriv wfn t / (wfn t) ^ 2) 0 :=
          hdw_cont.continuousAt.neg.div (hw_cont.continuousAt.pow 2)
            (pow_ne_zero 2 (perturbedMinimizer1D_pos hℓ hn hy hx hmin hwstar hc 0).ne')
        simpa using hc2.continuousWithinAt.tendsto.mul
          ((tendsto_sq_mul_deriv3_atBot hℓ_dec).comp harg_bot)
      have h3 : Tendsto (fun t : ℝ ↦ 2 * wfn t / t ^ 5 *
          deriv (deriv (deriv ℓ)) (-wfn t / t ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
        have hc3 : ContinuousAt (fun t : ℝ ↦ 2 * wfn t / (wfn t) ^ (5 / 2 : ℝ)) 0 := by
          have hw0 : 0 < wfn 0 := perturbedMinimizer1D_pos hℓ hn hy hx hmin hwstar hc 0
          exact (continuousAt_const.mul hw_cont.continuousAt).div
            ((Real.continuousAt_rpow_const (wfn 0) (5 / 2 : ℝ) (Or.inl hw0.ne')).comp
              hw_cont.continuousAt)
            (Real.rpow_pos_of_pos hw0 _).ne'
        have hlim3 : Tendsto (fun t : ℝ ↦ (2 * wfn t / (wfn t) ^ (5 / 2 : ℝ)) *
            |-wfn t / t ^ 2| ^ (5 / 2 : ℝ) *
              |deriv (deriv (deriv ℓ)) (-wfn t / t ^ 2)|) (𝓝[≠] 0) (𝓝 0) := by
          have hdec : Tendsto (fun t : ℝ ↦
              |-wfn t / t ^ 2| ^ (5 / 2 : ℝ) *
                |deriv (deriv (deriv ℓ)) (-wfn t / t ^ 2)|) (𝓝[≠] 0) (𝓝 0) := by
            have h0 := (hℓ_dec.comp harg_bot).abs
            rw [abs_zero] at h0
            refine h0.congr fun t ↦ ?_
            dsimp only [Function.comp_def]
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          have hprod := hc3.continuousWithinAt.tendsto.mul hdec
          rw [mul_zero] at hprod
          exact hprod.congr fun t ↦ by ring
        refine (tendsto_zero_iff_abs_tendsto_zero _).2
          (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim3)
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        have hwt_pos : 0 < wfn t := perturbedMinimizer1D_pos hℓ hn hy hx hmin hwstar hc t
        have hsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
        have hpow5 : |t| ^ 5 = (t ^ 2) ^ (5 / 2 : ℝ) := by
          have h2 : t ^ 2 = |t| ^ ((2 : ℕ) : ℝ) := by simp [sq_abs]
          rw [h2, ← Real.rpow_mul (abs_nonneg t)]
          norm_num [Real.rpow_natCast]
        have hrpow_eq : (t ^ 2) ^ (5 / 2 : ℝ) * |-wfn t / t ^ 2| ^ (5 / 2 : ℝ) =
            (wfn t) ^ (5 / 2 : ℝ) := by
          rw [← Real.mul_rpow hsq_pos.le (abs_nonneg _), abs_div, abs_neg,
            abs_of_pos hwt_pos, abs_of_pos hsq_pos, mul_div_cancel₀ _ hsq_pos.ne']
        dsimp only [Function.comp_def]
        rw [abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos two_pos, abs_of_pos hwt_pos, hpow5]
        refine le_of_eq ?_
        have h1ne : ((wfn t) ^ (5 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hwt_pos _).ne'
        have h2ne : ((t ^ 2) ^ (5 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hsq_pos _).ne'
        calc 2 * wfn t / (t ^ 2) ^ (5 / 2 : ℝ) * |deriv (deriv (deriv ℓ)) (-wfn t / t ^ 2)|
            = (2 * wfn t / (wfn t) ^ (5 / 2 : ℝ)) *
                ((wfn t) ^ (5 / 2 : ℝ) / (t ^ 2) ^ (5 / 2 : ℝ)) *
                |deriv (deriv (deriv ℓ)) (-wfn t / t ^ 2)| := by field_simp [h1ne, h2ne]
          _ = _ := by rw [← hrpow_eq]; field_simp [h2ne]
      have htot := (h1.add h2).add h3
      rw [add_zero, add_zero] at htot
      refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have hwt : wfn t ≠ 0 := (perturbedMinimizer1D_pos hℓ hn hy hx hmin hwstar hc t).ne'
      simp only [g', ht, ite_false]
      field_simp [ht, hwt]
      ring
    · have hcont_nz : ContinuousOn (fun t : ℝ ↦
          (-2 / t ^ 3) * deriv (deriv ℓ) (-wfn t / t ^ 2) +
            (t ^ 2)⁻¹ * deriv (deriv (deriv ℓ)) (-wfn t / t ^ 2) *
              (-deriv wfn t / t ^ 2 + 2 * wfn t / t ^ 3)) {t : ℝ | t ≠ 0} := by
        have harg : ContinuousOn (fun t : ℝ ↦ -wfn t / t ^ 2) {t : ℝ | t ≠ 0} :=
          hw_cont.continuousOn.neg.div (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 ht
        refine ((continuousOn_const.div (continuousOn_id.pow 3)
            fun t ht ↦ pow_ne_zero 3 ht).mul
          (hℓ.continuous_deriv2.comp_continuousOn harg)).add ?_
        refine (((continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 ht).mul
          (hℓ3_cont.comp_continuousOn harg)).mul ?_
        exact (hdw_cont.continuousOn.neg.div (continuousOn_id.pow 2)
          fun t ht ↦ pow_ne_zero 2 ht).add
          ((continuousOn_const.mul hw_cont.continuousOn).div (continuousOn_id.pow 3)
            fun t ht ↦ pow_ne_zero 3 ht)
      have heq_on : EqOn g' (fun t : ℝ ↦
          (-2 / t ^ 3) * deriv (deriv ℓ) (-wfn t / t ^ 2) +
            (t ^ 2)⁻¹ * deriv (deriv (deriv ℓ)) (-wfn t / t ^ 2) *
              (-deriv wfn t / t ^ 2 + 2 * wfn t / t ^ 3)) {t : ℝ | t ≠ 0} :=
        fun t (ht : t ≠ 0) ↦ by simp [g', ht]
      exact (hcont_nz.congr heq_on).continuousAt (isOpen_ne.mem_nhds hε)
  have hg_cd : ContDiff ℝ 1 g := contDiff_one_iff_deriv.2
    ⟨fun ε ↦ (hg_hasDeriv ε).differentiableAt, by
      rw [show deriv g = g' from funext fun ε ↦ (hg_hasDeriv ε).deriv]; exact hg'_cont⟩
  have hη_cd : ContDiff ℝ 1 (perturbedStepSize1D ℓ x y c γ) := by
    have hL2_cd : ContDiff ℝ 1 (deriv (deriv (classificationLoss1D ℓ x y))) := by
      have h2 : deriv (deriv (classificationLoss1D ℓ x y)) =
          deriv^[2] (classificationLoss1D ℓ x y) := by ext z; simp
      rw [h2]
      exact (classificationLoss1D_contDiff hℓ x y).iterate_deriv' 1 2
    have hden_ne : ∀ ε : ℝ,
        deriv (deriv (classificationLoss1D ℓ x y)) (wfn ε) + c * g ε ≠ 0 := fun ε ↦ by
      have h1 := classificationLoss1D_deriv2_pos hℓ hn hy hx (wfn ε)
      have h2 := mul_nonneg hc (ellEpsDerivWW_nonneg hℓ ε (wfn ε))
      linarith
    have heq : perturbedStepSize1D ℓ x y c γ = fun ε : ℝ ↦
        γ / (deriv (deriv (classificationLoss1D ℓ x y)) (wfn ε) + c * g ε) :=
      funext (perturbedStepSize1D_apply ℓ x y c γ)
    rw [heq]
    exact contDiff_const.div ((hL2_cd.comp hw_cd).add (contDiff_const.mul hg_cd)) hden_ne
  have hL'_cd : ContDiff ℝ 1 (deriv (classificationLoss1D ℓ x y)) := by
    have h1 : deriv (classificationLoss1D ℓ x y) = deriv^[1] (classificationLoss1D ℓ x y) := by
      ext z; simp
    rw [h1]
    exact ((classificationLoss1D_contDiff hℓ x y).iterate_deriv' 2 1).of_le (by norm_num)
  have heq : (fun p : ℝ × ℝ ↦ perturbedGDMap1D ℓ x y c γ p.1 p.2) = fun p : ℝ × ℝ ↦
      p.2 - perturbedStepSize1D ℓ x y c γ p.1 *
        (deriv (classificationLoss1D ℓ x y) p.2 + c * ellEpsDerivW ℓ p.1 p.2) :=
    funext fun p ↦ perturbedGDMap1D_apply ℓ x y c γ p.1 p.2
  rw [heq]
  exact contDiffOn_snd.sub ((hη_cd.comp contDiff_fst).contDiffOn.mul
    ((hL'_cd.comp contDiff_snd).contDiffOn.add
      (contDiffOn_const.mul (ellEpsDerivW_contDiffOn hℓ))))

/-! ### 4. Main One-Dimensional Cycle Theorem (`thm:1d-convergence-to-cycle`) -/

private lemma exists_backward_orbit {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar wbar η : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar)
    (hwstar : 0 < wstar) (hwbar : wstar < wbar) (hη : 0 < η) (w_next : ℝ) :
    ∃ (r : ℕ) (b : ℕ → ℝ), 1 ≤ r ∧ b 0 = wbar ∧ w_next < b r ∧
      (∀ j : ℕ, wstar < b j) ∧ (∀ j : ℕ, b j < b (j + 1)) ∧
      (∀ j : ℕ, gdStep1D (classificationLoss1D ℓ x y) η (b (j + 1)) = b j) := by
  let L := classificationLoss1D ℓ x y
  let T := gdStep1D L η
  have hstep : ∀ w : ℝ, wstar < w → ∃ w' : ℝ, w < w' ∧ T w' = w := fun w hw ↦
    one_dim_extending_gd_trajectory hℓ hn hy hx hmin hwstar hw hη
  let next : {w : ℝ // wstar < w} → {w : ℝ // wstar < w} := fun ⟨w, hw⟩ ↦
    ⟨Classical.choose (hstep w hw), lt_trans hw (Classical.choose_spec (hstep w hw)).1⟩
  let seq : ℕ → {w : ℝ // wstar < w} := fun j ↦ Nat.rec ⟨wbar, hwbar⟩ (fun _ cur ↦ next cur) j
  let b : ℕ → ℝ := fun j ↦ (seq j).1
  have hb0 : b 0 = wbar := rfl
  have hb_gt : ∀ j : ℕ, wstar < b j := fun j ↦ (seq j).2
  have hb_inc : ∀ j : ℕ, b j < b (j + 1) := fun j ↦
    (Classical.choose_spec (hstep (seq j).1 (seq j).2)).1
  have hb_T : ∀ j : ℕ, T (b (j + 1)) = b j := fun j ↦
    (Classical.choose_spec (hstep (seq j).1 (seq j).2)).2
  have hL'_mono : StrictMono (deriv L) :=
    strictMono_of_deriv_pos (classificationLoss1D_deriv2_pos hℓ hn hy hx)
  have hwstar_zero : deriv L wstar = 0 :=
    (classificationLoss1D_isMinOn_iff_deriv_eq_zero hℓ x y wstar).1 hmin
  let δ₀ : ℝ := η * deriv L wbar
  have hδ₀_pos : 0 < δ₀ := mul_pos hη (by rw [← hwstar_zero]; exact hL'_mono hwbar)
  have hb_ge_wbar : ∀ j : ℕ, wbar ≤ b j := fun j ↦ by
    induction j with
    | zero => rw [hb0]
    | succ k ih => exact ih.trans (hb_inc k).le
  have hb_step : ∀ j : ℕ, b j + δ₀ ≤ b (j + 1) := fun j ↦ by
    have hT := hb_T j
    dsimp only [T] at hT; rw [gdStep1D_apply] at hT
    have h1 := hL'_mono.monotone (hb_ge_wbar (j + 1))
    linarith [mul_le_mul_of_nonneg_left h1 hη.le]
  have hb_lower : ∀ j : ℕ, wbar + (j : ℝ) * δ₀ ≤ b j := fun j ↦ by
    induction j with
    | zero => simp [hb0]
    | succ k ih =>
      calc wbar + ((k + 1 : ℕ) : ℝ) * δ₀ = (wbar + (k : ℝ) * δ₀) + δ₀ := by push_cast; ring
        _ ≤ b k + δ₀ := add_le_add ih le_rfl
        _ ≤ b (k + 1) := hb_step k
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt ((w_next - wbar) / δ₀)
  let r : ℕ := r₀ + 1
  have hr_gt : w_next < b r := by
    have h1 : (w_next - wbar) / δ₀ < (r : ℝ) :=
      hr₀.trans (by push_cast [r]; linarith)
    linarith [(div_lt_iff₀ hδ₀_pos).1 h1, hb_lower r]
  exact ⟨r, b, Nat.le_add_left 1 r₀, hb0, hr_gt, hb_gt, hb_inc, hb_T⟩

private lemma exists_cycle_open_nhds {ψ : ℝ → ℝ → ℝ} (k : ℕ) {w₀ : ℝ}
    (hψ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.1 p.2) {p : ℝ × ℝ | p ≠ (0, 0)})
    (h_nz : ∀ t : ℕ, t < k → (ψ 0)^[t] w₀ ≠ 0) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0, w₀) ∈ U ∧
      (∀ t : ℕ, t < k → ∀ p ∈ U, (p.1, (ψ p.1)^[t] p.2) ≠ (0, 0)) ∧
      (∀ t : ℕ, t ≤ k → ContinuousOn (fun p : ℝ × ℝ ↦ (ψ p.1)^[t] p.2) U) := by
  induction k with
  | zero =>
    refine ⟨Set.univ, isOpen_univ, mem_univ _, fun t ht ↦ (Nat.not_lt_zero t ht).elim,
      fun t ht ↦ ?_⟩
    simp only [Nat.le_zero.1 ht, Function.iterate_zero_apply]; exact continuousOn_snd
  | succ m ih =>
    obtain ⟨U, hU_open, hU_mem, hU_nz, hU_cont⟩ :=
      ih fun t ht ↦ h_nz t (lt_trans ht (Nat.lt_succ_self m))
    let fm : ℝ × ℝ → ℝ := fun p ↦ (ψ p.1)^[m] p.2
    have hfm_cont : ContinuousOn fm U := hU_cont m le_rfl
    let V : Set (ℝ × ℝ) := U ∩ fm ⁻¹' {z : ℝ | z ≠ 0}
    have hV_open : IsOpen V := by
      rw [isOpen_iff_mem_nhds]; intro p hp
      exact Filter.inter_mem (hU_open.mem_nhds hp.1)
        ((hfm_cont.continuousAt (hU_open.mem_nhds hp.1)).preimage_mem_nhds
          (isOpen_ne.mem_nhds hp.2))
    refine ⟨V, hV_open, ⟨hU_mem, h_nz m (Nat.lt_succ_self m)⟩, fun t ht p hp ↦ ?_,
      fun t ht ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
      · exact hU_nz t ht' p hp.1
      · exact fun h0 ↦ hp.2 (Prod.ext_iff.1 h0).2
    · rcases Nat.lt_or_eq_of_le ht with ht' | rfl
      · exact (hU_cont t (Nat.lt_succ_iff.1 ht')).mono Set.inter_subset_left
      · have hpair : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, fm p)) V :=
          continuousOn_fst.prodMk (hfm_cont.mono Set.inter_subset_left)
        have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1, fm p)) V {q : ℝ × ℝ | q ≠ (0, 0)} :=
          fun _ hp h0 ↦ hp.2 (Prod.ext_iff.1 h0).2
        refine (hψ_cont.comp hpair hmaps).congr fun p _ ↦ ?_
        exact Function.iterate_succ_apply' (ψ p.1) m p.2

private lemma iterate_hasDerivAt_of_ne_zero {ψ Dψ : ℝ → ℝ → ℝ}
    (hstep : ∀ p : ℝ × ℝ, p ≠ (0, 0) → HasDerivAt (fun w : ℝ ↦ ψ p.1 w) (Dψ p.1 p.2) p.2)
    (m : ℕ) {ε w : ℝ} (hnz : ∀ t : ℕ, t < m → (ε, (ψ ε)^[t] w) ≠ (0, 0)) :
    HasDerivAt (fun u : ℝ ↦ (ψ ε)^[m] u)
      (∏ t ∈ Finset.range m, Dψ ε ((ψ ε)^[t] w)) w := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.prod_empty]
    exact hasDerivAt_id w
  | succ k ih =>
    have ihk := ih fun t ht ↦ hnz t (lt_trans ht (Nat.lt_succ_self k))
    have houter := hstep (ε, (ψ ε)^[k] w) (hnz k (Nat.lt_succ_self k))
    have heq : (fun u : ℝ ↦ (ψ ε)^[k + 1] u) = fun u : ℝ ↦ ψ ε ((ψ ε)^[k] u) :=
      funext fun u ↦ Function.iterate_succ_apply' (ψ ε) k u
    rw [heq, Finset.prod_range_succ]
    exact (houter.comp w ihk).congr_deriv (mul_comm _ _)

private lemma sum_tiled_countsDataset {ℓ : ℝ → ℝ} {n m : ℕ} (hnm : 0 < n + m) (q : ℕ) :
    ∀ w : ℝ, (∑ j : Fin (q * (n + m)),
        ℓ (-1 * (w * oneDimCountsDataset n m ⟨j.1 % (n + m), Nat.mod_lt j.1 hnm⟩))) =
      (q : ℝ) * ∑ r : Fin (n + m), ℓ (-1 * (w * oneDimCountsDataset n m r)) := by
  intro w
  induction q with
  | zero => simp
  | succ k ih =>
    let e : Fin ((k + 1) * (n + m)) ≃ Fin (k * (n + m) + (n + m)) :=
      finCongr (Nat.succ_mul k (n + m))
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add]
    have hleft : ∀ i : Fin (k * (n + m)),
        ℓ (-1 * (w * oneDimCountsDataset n m
          ⟨(e.symm (Fin.castAdd (n + m) i)).1 % (n + m), Nat.mod_lt _ hnm⟩)) =
        ℓ (-1 * (w * oneDimCountsDataset n m ⟨i.1 % (n + m), Nat.mod_lt _ hnm⟩)) :=
      fun i ↦ by simp [e]
    have hright : ∀ j : Fin (n + m),
        ℓ (-1 * (w * oneDimCountsDataset n m
          ⟨(e.symm (Fin.natAdd (k * (n + m)) j)).1 % (n + m), Nat.mod_lt _ hnm⟩)) =
        ℓ (-1 * (w * oneDimCountsDataset n m j)) := fun j ↦ by
      have hmod : (k * (n + m) + j.1) % (n + m) = j.1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      simp [e, hmod]
    simp_rw [hleft, hright, ih]; push_cast; ring

private lemma continuousOn_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {U : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x _ ↦ by
      dsimp only [Pi.mul_apply]; rw [Finset.prod_insert ha]

/-- Main 1D cycle theorem (`thm:1d-convergence-to-cycle`, `1d-case.tex:41–50`,
`app-1d-proofs.tex:110–274`): for any `ℓ` satisfying `IndividualLossAssumption` and any
`γ ∈ (1, 2]`, there exists a 1D non-separable binary classification dataset `(x, y)` with a
finite global minimizer `wstar` and an initialization `w_init` whose GD orbit under
`η = γ / L''(wstar)` converges to a genuine cycle of period `k > 1`. -/
theorem one_dim_convergence_to_cycle {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) :
    ∃ (N : ℕ) (x y : Fin N → ℝ) (wstar w_init : ℝ) (k : ℕ) (cycle : Fin k → ℝ),
      0 < N ∧ IsBinaryLabels y ∧ IsNonSeparable1D x y ∧
        IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar ∧
        let L := classificationLoss1D ℓ x y
        let η := γ / deriv (deriv L) wstar
        ConvergesToCycle (gdStep1D L η) w_init cycle := by
  obtain ⟨n, m, wstar_b, wbar, hn, hnm, hwstar_b, hwbar, hmin_b, hneg, hjac2⟩ :=
    one_dim_cross_over hℓ hγ
  have hnm_pos : 0 < n + m := by omega
  let x_b := oneDimCountsDataset n m
  let y_b : Fin (n + m) → ℝ := fun _ ↦ 1
  have hy_b : IsBinaryLabels y_b := fun _ ↦ Or.inl rfl
  have hx_b : ∃ i : Fin (n + m), x_b i ≠ 0 := oneDimCountsDataset_exists_ne_zero hn
  let L_b := classificationLoss1D ℓ x_b y_b
  let η_b := γ / deriv (deriv L_b) wstar_b
  have hη_b_pos : 0 < η_b :=
    div_pos (by linarith [hγ.1]) (classificationLoss1D_deriv2_pos hℓ hnm_pos hy_b hx_b wstar_b)
  let w_neg := gdStep1D L_b η_b wbar
  let w_next := gdStep1D L_b η_b w_neg
  obtain ⟨r, b, _, hb0, hr_gt, hb_gt, hb_inc, hb_T⟩ :=
    exists_backward_orbit hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hwbar hη_b_pos w_next
  let k : ℕ := r + 2
  have hk_gt1 : 1 < k := by omega
  let w₀ : ℝ := b r
  let c : ℝ := (w₀ - w_next) / η_b
  have hc_pos : 0 < c := div_pos (sub_pos.2 hr_gt) hη_b_pos
  let ψ : ℝ → ℝ → ℝ := perturbedGDMap1D ℓ x_b y_b c γ
  let Dψ : ℝ → ℝ → ℝ := fun ε w ↦
    1 - perturbedStepSize1D ℓ x_b y_b c γ ε * (deriv (deriv L_b) w + c * ellEpsDerivWW ℓ ε w)
  obtain ⟨hψ_cont, _, hψ_hasDeriv, hDψ_cont⟩ :=
    perturbed_T_regularity hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hc_pos.le γ
  have hη0 : perturbedStepSize1D ℓ x_b y_b c γ 0 = η_b :=
    perturbedStepSize1D_zero hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hc_pos.le γ
  have hψ0_pos : ∀ w : ℝ, 0 < w → ψ 0 w = gdStep1D L_b η_b w := fun w hw ↦ by
    dsimp only [ψ, L_b]
    rw [perturbedGDMap1D_apply, hη0, ellEpsDerivW_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd hw h.not_gt), mul_zero, add_zero, gdStep1D_apply]
  have hψ0_neg : ∀ w : ℝ, w < 0 → ψ 0 w = gdStep1D L_b η_b w + (w₀ - w_next) := fun w hw ↦ by
    dsimp only [ψ, L_b]
    rw [perturbedGDMap1D_apply, hη0, ellEpsDerivW_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd hw h), gdStep1D_apply]
    have hmul : η_b * c = w₀ - w_next := mul_div_cancel₀ _ hη_b_pos.ne'
    linarith
  have h_orb_le_r : ∀ t : ℕ, t ≤ r → (ψ 0)^[t] w₀ = b (r - t) := by
    intro t ht
    induction t with
    | zero => simp [w₀]
    | succ s ih =>
      have hs : s ≤ r := Nat.le_of_succ_le ht
      have hpos_s : 0 < b (r - s) := lt_trans hwstar_b (hb_gt (r - s))
      have hsub : r - s = (r - (s + 1)) + 1 := by omega
      rw [Function.iterate_succ_apply', ih hs, hψ0_pos _ hpos_s, hsub, hb_T]
  have h_orb_r1 : (ψ 0)^[r + 1] w₀ = w_neg := by
    rw [Function.iterate_succ_apply', h_orb_le_r r le_rfl, Nat.sub_self, hb0,
      hψ0_pos _ (lt_trans hwstar_b hwbar)]
  have h_orb_k : (ψ 0)^[k] w₀ = w₀ := by
    rw [show k = (r + 1) + 1 from rfl, Function.iterate_succ_apply', h_orb_r1, hψ0_neg _ hneg]
    dsimp only [w_next]; ring
  have h_orb_nz : ∀ t : ℕ, t < k → (ψ 0)^[t] w₀ ≠ 0 := fun t ht ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with htr | rfl
    · rw [h_orb_le_r t (Nat.lt_succ_iff.1 htr)]
      exact (lt_trans hwstar_b (hb_gt (r - t))).ne'
    · rw [h_orb_r1]; exact hneg.ne
  have h_orb_strictAnti : StrictAnti (fun t : Fin k ↦ (ψ 0)^[t.1] w₀) := by
    have hb_mono : StrictMono b := strictMono_nat_of_lt_succ hb_inc
    intro i j hij; dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 j.isLt) with hj_r | hj_eq
    · have hj_le : j.1 ≤ r := Nat.lt_succ_iff.1 hj_r
      rw [h_orb_le_r i.1 (by omega), h_orb_le_r j.1 hj_le]
      exact hb_mono (by omega)
    · rw [hj_eq, h_orb_r1, h_orb_le_r i.1 (by omega)]
      exact hneg.trans (lt_trans hwstar_b (hb_gt (r - i.1)))
  have h_orb_inj : Function.Injective (fun t : Fin k ↦ (ψ 0)^[t.1] w₀) :=
    h_orb_strictAnti.injective
  have hjac_le_one : ∀ t : ℕ, t < r → |Dψ 0 ((ψ 0)^[t] w₀)| ≤ 1 := fun t ht ↦ by
    rw [h_orb_le_r t ht.le]
    simp only [Dψ, hη0, ellEpsDerivWW_zero, mul_zero, add_zero]
    have hge := (hb_gt (r - t)).le
    have hd2_le : deriv (deriv L_b) (b (r - t)) ≤ deriv (deriv L_b) wstar_b :=
      (classificationLoss1D_deriv2_antitoneOn_Ici hℓ x_b y_b) hwstar_b.le
        (hwstar_b.le.trans hge) hge
    have hd2_pos : 0 < deriv (deriv L_b) (b (r - t)) :=
      classificationLoss1D_deriv2_pos hℓ hnm_pos hy_b hx_b _
    have hmul : η_b * deriv (deriv L_b) wstar_b = γ :=
      div_mul_cancel₀ _ (classificationLoss1D_deriv2_pos hℓ hnm_pos hy_b hx_b wstar_b).ne'
    have hle_γ : η_b * deriv (deriv L_b) (b (r - t)) ≤ γ := by
      linarith [mul_le_mul_of_nonneg_left hd2_le hη_b_pos.le]
    exact abs_le.2 ⟨by linarith [hγ.2], by linarith [mul_pos hη_b_pos hd2_pos]⟩
  let Dk : ℝ × ℝ → ℝ := fun p ↦ ∏ t ∈ Finset.range k, Dψ p.1 ((ψ p.1)^[t] p.2)
  have hDk_lt_one : |Dk (0, w₀)| < 1 := by
    dsimp only [Dk]
    rw [Finset.abs_prod, show k = (r + 1) + 1 from rfl, Finset.prod_range_succ,
      Finset.prod_range_succ, h_orb_r1, h_orb_le_r r le_rfl, Nat.sub_self, hb0]
    have hprod_le : (∏ t ∈ Finset.range r, |Dψ 0 ((ψ 0)^[t] w₀)|) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun t ht ↦
        hjac_le_one t (Finset.mem_range.1 ht)
    have htail_lt : |Dψ 0 wbar| * |Dψ 0 w_neg| < 1 := by
      simp only [Dψ, hη0, ellEpsDerivWW_zero, mul_zero, add_zero]; exact hjac2
    have hnn : 0 ≤ |Dψ 0 wbar| * |Dψ 0 w_neg| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc (∏ t ∈ Finset.range r, |Dψ 0 ((ψ 0)^[t] w₀)|) * |Dψ 0 wbar| * |Dψ 0 w_neg|
        = (∏ t ∈ Finset.range r, |Dψ 0 ((ψ 0)^[t] w₀)|) *
            (|Dψ 0 wbar| * |Dψ 0 w_neg|) := by ring
      _ ≤ 1 * (|Dψ 0 wbar| * |Dψ 0 w_neg|) := mul_le_mul_of_nonneg_right hprod_le hnn
      _ < 1 := by linarith
  obtain ⟨U, hU_open, hU_mem, hU_nz, hU_cont⟩ := exists_cycle_open_nhds k hψ_cont h_orb_nz
  let G : ℝ × ℝ → ℝ := fun p ↦ (ψ p.1)^[k] p.2 - p.2
  let J : ℝ × ℝ → (ℝ →L[ℝ] ℝ) := fun p ↦ (Dk p - 1) • ContinuousLinearMap.id ℝ ℝ
  have hG_cont : ContinuousOn G U := (hU_cont k le_rfl).sub continuousOn_snd
  have hG_fderiv : ∀ p ∈ U, HasFDerivAt (fun w : ℝ ↦ G (p.1, w)) (J p) p.2 := fun p hp ↦ by
    have hd := (iterate_hasDerivAt_of_ne_zero (Dψ := Dψ) hψ_hasDeriv k
      (fun t ht ↦ hU_nz t ht p hp)).fun_sub (hasDerivAt_id p.2)
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext; simp [J, Dk, ψ, smul_eq_mul]
  have hDk_cont : ContinuousOn Dk U :=
    continuousOn_finset_prod' (Finset.range k) fun t ht ↦ hDψ_cont.comp
      (continuousOn_fst.prodMk (hU_cont t (Finset.mem_range.1 ht).le))
      fun p hp ↦ hU_nz t (Finset.mem_range.1 ht) p hp
  have hJ_cont : ContinuousAt J (0, w₀) :=
    ((hDk_cont.continuousAt (hU_open.mem_nhds hU_mem)).sub continuousAt_const).smul
      continuousAt_const
  have ha₀_ne : Dk (0, w₀) - 1 ≠ 0 := by linarith [(abs_lt.1 hDk_lt_one).2]
  let A : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v ↦ (Dk (0, w₀) - 1) * v
      invFun := fun v ↦ (Dk (0, w₀) - 1)⁻¹ * v
      left_inv := fun v ↦ by field_simp [ha₀_ne]
      right_inv := fun v ↦ by field_simp [ha₀_ne]
      map_add' := fun u v ↦ mul_add _ u v
      map_smul' := fun a v ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hJ0 : J (0, w₀) = A.toContinuousLinearMap := by ext; simp [J, A, smul_eq_mul]
  obtain ⟨I, _, ω, hI_open, h0I, _, hω0, hω_cont, hω_sol, _⟩ :=
    continuous_implicit_function_banach A hU_open hU_mem hG_cont hG_fderiv hJ_cont
      (by simp [G, h_orb_k]) hJ0
  let ρ : ℝ := (|Dk (0, w₀)| + 1) / 2
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hDk_at : ContinuousAt (fun p : ℝ × ℝ ↦ |Dk p|) (0, w₀) :=
    (hDk_cont.continuousAt (hU_open.mem_nhds hU_mem)).abs
  have hev_contr : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, w₀), p ∈ U ∧ |Dk p| ≤ ρ :=
    Filter.inter_mem (hU_open.mem_nhds hU_mem)
      ((hDk_at.eventually (Iio_mem_nhds (by dsimp only [ρ]; linarith))).mono fun _ h ↦ h.le)
  have hev_inj : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, w₀),
      ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → (ψ p.1)^[t₁.1] p.2 ≠ (ψ p.1)^[t₂.1] p.2 := by
    rw [eventually_all]; intro t₁; rw [eventually_all]; intro t₂
    by_cases hne : t₁ = t₂
    · exact Eventually.of_forall fun _ h ↦ absurd hne h
    · have hdiff_at : ContinuousAt
          (fun p : ℝ × ℝ ↦ (ψ p.1)^[t₁.1] p.2 - (ψ p.1)^[t₂.1] p.2) (0, w₀) :=
        ((hU_cont t₁.1 t₁.isLt.le).continuousAt (hU_open.mem_nhds hU_mem)).sub
          ((hU_cont t₂.1 t₂.isLt.le).continuousAt (hU_open.mem_nhds hU_mem))
      have h0 : (ψ 0)^[t₁.1] w₀ - (ψ 0)^[t₂.1] w₀ ≠ 0 := sub_ne_zero.2 (h_orb_inj.ne hne)
      exact (hdiff_at.eventually_ne h0).mono fun _ hp _ ↦ sub_ne_zero.1 hp
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.1 (hev_contr.and hev_inj)
  let δ_w : ℝ := r₁ / 2
  have hδ_w_pos : 0 < δ_w := half_pos hr₁_pos
  have hev_ε : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ I ∧ |ε| < r₁ ∧ |ω ε - w₀| < δ_w := by
    have hω_at : ContinuousAt ω 0 := hω_cont.continuousAt (hI_open.mem_nhds h0I)
    have hev_ω : ∀ᶠ ε in 𝓝 (0 : ℝ), |ω ε - w₀| < δ_w := by
      simpa [Real.dist_eq, hω0] using Metric.tendsto_nhds.1 hω_at.tendsto δ_w hδ_w_pos
    exact Filter.inter_mem (hI_open.mem_nhds h0I) (Filter.inter_mem
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr₁_pos) fun _ h ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h; exact h)
      hev_ω)
  obtain ⟨δ_ε, hδ_ε_pos, hδ_ε⟩ := Metric.eventually_nhds_iff.1 hev_ε
  obtain ⟨q_pred, hq_lt⟩ := exists_nat_one_div_lt
    (mul_pos (mul_pos hc_pos (Nat.cast_pos.2 hnm_pos)) (sq_pos_of_pos hδ_ε_pos))
  let q_int : ℕ := q_pred + 1
  have hq_pos : 0 < q_int := Nat.succ_pos q_pred
  let ε₀ : ℝ := Real.sqrt (1 / (c * ((n + m : ℕ) : ℝ) * (q_int : ℝ)))
  have hε₀_sq : ε₀ ^ 2 = 1 / (c * ((n + m : ℕ) : ℝ) * (q_int : ℝ)) := Real.sq_sqrt (by positivity)
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.2 (by positivity)
  have hε₀_lt : ε₀ < δ_ε := by
    rw [← Real.sqrt_sq hδ_ε_pos.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h1 : (1 : ℝ) / (q_int : ℝ) < c * ((n + m : ℕ) : ℝ) * δ_ε ^ 2 := by
      simpa [q_int] using hq_lt
    have hden : 0 < c * ((n + m : ℕ) : ℝ) := by positivity
    calc 1 / (c * ((n + m : ℕ) : ℝ) * (q_int : ℝ))
        = (1 / (q_int : ℝ)) / (c * ((n + m : ℕ) : ℝ)) := by
            rw [div_div, mul_comm (q_int : ℝ)]
      _ < δ_ε ^ 2 := (div_lt_iff₀ hden).2 (by linarith)
  obtain ⟨hε₀I, hε₀_r₁, hω_close⟩ := hδ_ε (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]; exact hε₀_lt)
  have h_ball_sub : ∀ w ∈ Metric.closedBall (ω ε₀) δ_w, dist (ε₀, w) (0, w₀) < r₁ := fun w hw ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq] at hw
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    refine ⟨hε₀_r₁, ?_⟩
    have htr : |w - w₀| ≤ |w - ω ε₀| + |ω ε₀ - w₀| := abs_sub_le _ _ _
    dsimp only [δ_w] at hw hω_close; linarith
  have hfp : (ψ ε₀)^[k] (ω ε₀) = ω ε₀ := by
    have hsol := (hω_sol ε₀ hε₀I).2; dsimp only [G] at hsol; linarith
  have hinj : Function.Injective (fun t : Fin k ↦ (ψ ε₀)^[t.1] (ω ε₀)) :=
    fun t₁ t₂ heq ↦ by_contra fun hne ↦
      (hr₁ (h_ball_sub (ω ε₀) (Metric.mem_closedBall_self hδ_w_pos.le))).2 t₁ t₂ hne heq
  have hcontr : ∀ w ∈ Metric.closedBall (ω ε₀) δ_w,
      dist ((ψ ε₀)^[k] w) (ω ε₀) ≤ ρ * dist w (ω ε₀) := fun w hw ↦ by
    have hdiff_on : ∀ u ∈ Metric.closedBall (ω ε₀) δ_w,
        DifferentiableAt ℝ (fun z : ℝ ↦ (ψ ε₀)^[k] z) u := fun u hu ↦
      (iterate_hasDerivAt_of_ne_zero (Dψ := Dψ) hψ_hasDeriv k
        (fun t ht ↦ hU_nz t ht (ε₀, u) (hr₁ (h_ball_sub u hu)).1.1)).differentiableAt
    have hbound : ∀ u ∈ Metric.closedBall (ω ε₀) δ_w,
        ‖deriv (fun z : ℝ ↦ (ψ ε₀)^[k] z) u‖ ≤ ρ := fun u hu ↦ by
      have hd := iterate_hasDerivAt_of_ne_zero (Dψ := Dψ) hψ_hasDeriv k
        (fun t ht ↦ hU_nz t ht (ε₀, u) (hr₁ (h_ball_sub u hu)).1.1)
      rw [hd.deriv, Real.norm_eq_abs]
      exact (hr₁ (h_ball_sub u hu)).1.2
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_on hbound
      (convex_closedBall (ω ε₀) δ_w) (Metric.mem_closedBall_self hδ_w_pos.le) hw
    simpa [Real.dist_eq, Real.norm_eq_abs, hfp] using hmvt
  let N : ℕ := q_int * (n + m) + 1
  let x : Fin N → ℝ := fun i ↦
    if i.1 < q_int * (n + m) then x_b ⟨i.1 % (n + m), Nat.mod_lt i.1 hnm_pos⟩
    else (ε₀ ^ 2)⁻¹
  let y : Fin N → ℝ := fun _ ↦ 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hy_bin : IsBinaryLabels y := fun _ ↦ Or.inl rfl
  have hx_nonsep : IsNonSeparable1D x y := by
    rw [isNonSeparable1D_iff]; intro w
    have hlt0 : 0 < q_int * (n + m) := Nat.mul_pos hq_pos hnm_pos
    have hltn : n < q_int * (n + m) := by nlinarith
    rcases le_total 0 w with hw | hw
    · refine ⟨0, ?_⟩
      have hx0 : x 0 = -1 := by
        change x ⟨0, hN_pos⟩ = -1
        simp [x, hlt0, x_b, oneDimCountsDataset_apply, hn]
      simp only [y, hx0]; nlinarith
    · refine ⟨⟨n, by omega⟩, ?_⟩
      have hxn : x ⟨n, by omega⟩ = 1 := by
        have hmod : n % (n + m) = n := Nat.mod_eq_of_lt (by omega)
        simp [x, hltn, x_b, oneDimCountsDataset_apply, hmod]
      simp only [y, hxn]; nlinarith
  let α : ℝ := ((q_int * (n + m) : ℕ) : ℝ) / (N : ℝ)
  have hα_pos : 0 < α := by positivity
  have hL_eq : classificationLoss1D ℓ x y =
      fun w : ℝ ↦ α * perturbedLoss1D ℓ x_b y_b c ε₀ w := by
    ext w
    rw [classificationLoss1D_apply, Fin.sum_univ_castSucc]
    have hfirst : ∀ j : Fin (q_int * (n + m)),
        ℓ (-y (Fin.castSucc j) * (w * x (Fin.castSucc j))) =
        ℓ (-1 * (w * x_b ⟨j.1 % (n + m), Nat.mod_lt j.1 hnm_pos⟩)) :=
      fun j ↦ by simp [x, y, j.isLt]
    have hlast : ℓ (-y (Fin.last (q_int * (n + m))) * (w * x (Fin.last (q_int * (n + m))))) =
        ℓ (-w / ε₀ ^ 2) := by
      simp [x, y, div_eq_mul_inv]
    simp_rw [hfirst]
    rw [hlast, sum_tiled_countsDataset hnm_pos q_int w,
      perturbedLoss1D_of_ne_zero ℓ x_b y_b c hε₀_pos.ne', classificationLoss1D_apply]
    have hsum_eq : (∑ r : Fin (n + m), ℓ (-y_b r * (w * x_b r))) =
        ∑ r : Fin (n + m), ℓ (-1 * (w * x_b r)) := rfl
    rw [hsum_eq]
    have hnm_ne : ((n + m : ℕ) : ℝ) ≠ 0 := by positivity
    have hq_ne : (q_int : ℝ) ≠ 0 := by positivity
    have hce : c * ε₀ ^ 2 = (((n + m : ℕ) : ℝ) * (q_int : ℝ))⁻¹ := by
      rw [hε₀_sq]; field_simp [hc_pos.ne', hnm_ne, hq_ne]
    calc (N : ℝ)⁻¹ * ((q_int : ℝ) * ∑ r : Fin (n + m), ℓ (-1 * (w * x_b r)) + ℓ (-w / ε₀ ^ 2))
        = (N : ℝ)⁻¹ * ((q_int : ℝ) * ((n + m : ℕ) : ℝ) *
            (((n + m : ℕ) : ℝ)⁻¹ * ∑ r : Fin (n + m), ℓ (-1 * (w * x_b r))) +
            ((q_int : ℝ) * ((n + m : ℕ) : ℝ) * (c * ε₀ ^ 2)) * ℓ (-w / ε₀ ^ 2)) := by
              rw [hce]; field_simp [hnm_ne, hq_ne]
      _ = α * (((n + m : ℕ) : ℝ)⁻¹ * ∑ r : Fin (n + m), ℓ (-1 * (w * x_b r)) +
            c * (ε₀ ^ 2 * ℓ (-w / ε₀ ^ 2))) := by dsimp only [α]; push_cast; ring
  have hL_deriv : ∀ w : ℝ, deriv (classificationLoss1D ℓ x y) w =
      α * deriv (perturbedLoss1D ℓ x_b y_b c ε₀) w := fun w ↦ by
    rw [hL_eq]
    have hd := (perturbedLoss1D_contDiff_of_ne_zero hℓ x_b y_b c hε₀_pos.ne').differentiable
      (by norm_num) w
    exact (hd.hasDerivAt.const_mul α).deriv
  have hL_deriv2 : ∀ w : ℝ, deriv (deriv (classificationLoss1D ℓ x y)) w =
      α * deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) w := fun w ↦ by
    rw [show deriv (classificationLoss1D ℓ x y) =
      fun z : ℝ ↦ α * deriv (perturbedLoss1D ℓ x_b y_b c ε₀) z from funext hL_deriv]
    have hd := ((perturbedLoss1D_contDiff_of_ne_zero hℓ x_b y_b c hε₀_pos.ne').iterate_deriv'
      2 1).differentiable (by norm_num) w
    exact (hd.hasDerivAt.const_mul α).deriv
  let wstar := perturbedMinimizer1D ℓ x_b y_b c ε₀
  have hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar := by
    have hmin_ε := perturbedMinimizer1D_isMinOn hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hc_pos.le ε₀
    intro w _; rw [hL_eq]; exact mul_le_mul_of_nonneg_left (hmin_ε (mem_univ w)) hα_pos.le
  have hgd_eq : gdStep1D (classificationLoss1D ℓ x y)
      (γ / deriv (deriv (classificationLoss1D ℓ x y)) wstar) = ψ ε₀ := by
    ext w
    have hd2_ne : deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) wstar ≠ 0 := by
      have hp : (ε₀, wstar) ≠ (0, 0) := fun h0 ↦ hε₀_pos.ne' (Prod.ext_iff.1 h0).1
      rw [perturbedLoss1D_deriv2 hℓ x_b y_b c hp]
      have h1 := classificationLoss1D_deriv2_pos hℓ hnm_pos hy_b hx_b wstar
      have h2 := mul_nonneg hc_pos.le (ellEpsDerivWW_nonneg hℓ ε₀ wstar)
      linarith
    have hstep_eq : γ / (α * deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) wstar) =
        α⁻¹ * (γ / deriv (deriv (perturbedLoss1D ℓ x_b y_b c ε₀)) wstar) := by
      field_simp [hα_pos.ne', hd2_ne]
    rw [gdStep1D_apply, hL_deriv2 wstar, hL_deriv w, hstep_eq,
      ← perturbedStepSize1D_eq_div_deriv2 hℓ hnm_pos hy_b hx_b hmin_b hwstar_b hc_pos.le γ ε₀]
    calc w - α⁻¹ * perturbedStepSize1D ℓ x_b y_b c γ ε₀ *
          (α * deriv (perturbedLoss1D ℓ x_b y_b c ε₀) w)
        = w - (α⁻¹ * α) * (perturbedStepSize1D ℓ x_b y_b c γ ε₀ *
            deriv (perturbedLoss1D ℓ x_b y_b c ε₀) w) := by ring
      _ = w - perturbedStepSize1D ℓ x_b y_b c γ ε₀ *
            deriv (perturbedLoss1D ℓ x_b y_b c ε₀) w := by
              rw [inv_mul_cancel₀ hα_pos.ne', one_mul]
      _ = ψ ε₀ w := by
            dsimp only [ψ]
            rw [perturbedGDMap1D_eq_gdStep1D_of_ne_zero hℓ x_b y_b c γ hε₀_pos.ne' w,
              gdStep1D_apply]
  have hψ_cont_ε₀ : Continuous (ψ ε₀) := by
    have heq : ψ ε₀ = fun w : ℝ ↦
        gdStep1D (perturbedLoss1D ℓ x_b y_b c ε₀) (perturbedStepSize1D ℓ x_b y_b c γ ε₀) w :=
      funext fun w ↦ perturbedGDMap1D_eq_gdStep1D_of_ne_zero hℓ x_b y_b c γ hε₀_pos.ne' w
    rw [heq]
    have hd1 := ((perturbedLoss1D_contDiff_of_ne_zero hℓ x_b y_b c hε₀_pos.ne').iterate_deriv'
      2 1).continuous
    exact continuous_id.sub (continuous_const.mul hd1)
  have hcyc : ConvergesToCycle (ψ ε₀) (ω ε₀ + δ_w / 2)
      (fun t : Fin k ↦ (ψ ε₀)^[t.1] (ω ε₀)) :=
    convergesToCycle_of_contracting_iterate hk_gt1 hfp hinj
      (fun t ↦ (hψ_cont_ε₀.iterate t.1).continuousAt)
      hδ_w_pos hρ_nn hρ_lt1 hcontr (by
        rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (half_pos hδ_w_pos)]
        exact (half_lt_self hδ_w_pos).le)
  refine ⟨N, x, y, wstar, ω ε₀ + δ_w / 2, k, fun t : Fin k ↦ (ψ ε₀)^[t.1] (ω ε₀),
    hN_pos, hy_bin, hx_nonsep, hmin, ?_⟩
  dsimp only; rw [hgd_eq]; exact hcyc

end Papers.arxiv_2406_05033
