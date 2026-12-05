module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v1),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Papers.arxiv_2405_09742.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Composite Online Mirror Descent and SGDM Equivalence (`Section \ref{sec:sgdm}` and
`Appendix \ref{app:sgdm}`)

This module formalizes the composite Online Mirror Descent (OMD) analysis and its exact algebraic
equivalence to Stochastic Gradient Descent with Momentum (SGDM) and exponential random scaling:
1. **One-step composite OMD inequality (`Lemma \ref{lem:OMD-one-step}`)**: `omd_one_step_le` for
   arbitrary Fréchet-differentiable convex potentials `ψ` and convex composite regularizers `φ`.
2. **Implicit OGD minimizer characterization and regret bound (`Theorem \ref{thm:OGD-brief}`,
   `Theorem \ref{thm:OGD-formal}`)**: `isMinOn_ogdImplicitObjective_iff` and
   `ogdImplicit_regret_le` for non-increasing step sizes `0 < η_{t+1} ≤ η_t` and `μ_t ≥ 0`.
3. **Explicit OGD regret bound (`\eqref{eq:ogd-explicit}`)**: `ogdExplicit_regret_le` proved
   directly by completing the square for the explicit update `ogdExplicitUpdate` actually
   executed in `Theorem \ref{thm:sgdm}` (which differs from `ogdImplicitUpdate` by a factor of `2`
   in the `(1/η_{t+1} - 1/η_t)` denominator term).
4. **Exact equivalence with SGDM (`\eqref{eq:sgdm-1}`)**: `sgdmExpIterate_eq_expO2NCIterate`
   showing that Exponentiated O2NC instantiated with `ogdExplicitUpdate` and geometric step-size /
   regularization schedules reproduces `sgdmExpMomentum` and `sgdmExpIterate`.

## Main declarations

- `omd_one_step_le`: one-step composite OMD inequality (`Lemma \ref{lem:OMD-one-step}`).
- `isMinOn_ogdImplicitObjective_iff`, `isMinOn_ogdImplicitObjective_step_iff`: exact closed-form
  minimizer characterization for `ogdImplicitObjective`.
- `ogdImplicit_regret_le`: cumulative regularized regret bound for implicit OGD
  (`Theorem \ref{thm:OGD-brief}`, `Theorem \ref{thm:OGD-formal}`).
- `ogdExplicit_regret_le`: cumulative regularized regret bound for explicit OGD
  (`ogdExplicitUpdate`).
- `ogdExplicitActionSeq`, `ogdExplicitOCOStep`, `sgdmExpIterate_eq_expO2NCIterate`,
  `sgdmRandomTrace_eq_expO2NCIterate`: exact trajectory equivalence between Exponentiated O2NC
  with explicit OGD and SGDM with random scaling (`\eqref{eq:sgdm-1}`).
- `omd_ogd_witness`: unconditional non-degenerate joint-hypothesis witness for composite OMD and
  implicit/explicit OGD.

## Source correspondence

- `sgdm.tex`: `\label{eq:omd-update}`, `Theorem \ref{thm:OGD-brief}`, `\eqref{eq:ogd-explicit}`,
  `\eqref{eq:sgdm-1}`.
- `appendix/sgdm_proof.tex`: `Lemma \ref{lem:OMD-one-step}`, `Theorem \ref{thm:OGD-formal}`.

## Formalization Notes

- `appendix/sgdm_proof.tex:10` writes `D_ψ(x, y) = ψ(x) - ψ(y) - ⟨∇ψ(y), y - x⟩` with reversed
  inner-product argument `y - x` instead of `x - y`, and line 37 drops the subscript `t` on `w`.
  We use the canonical `bregmanDivergence ψ x y = ψ x - ψ y - fderiv ℝ ψ y (x - y)`.
- `sgdm.tex:36` states that the explicit update `\eqref{eq:ogd-explicit}` equals the implicit
  minimizer in `Theorem \ref{thm:OGD-brief}`; in fact the implicit minimizer has coefficient
  `2 * η_t * (1 / η_{t+1} - 1 / η_t)` in the denominator whereas `\eqref{eq:ogd-explicit}` has
  `η_t * (1 / η_{t+1} - 1 / η_t)`. `ogdExplicit_regret_le` proves the exact regret bound
  directly for `ogdExplicitUpdate`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### One-step composite OMD inequality (`Lemma \ref{lem:OMD-one-step}`) -/

section CompositeOMD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma D.1 (`\label{lem:OMD-one-step}`, `appendix/sgdm_proof.tex:18-24`):**
For functions `ψ, φ : E → ℝ` where `ψ` is everywhere Fréchet differentiable with gradient
`gradΨ` and `φ` is convex, if `wNext` minimizes
`w ↦ ⟪gTilde, w⟫_ℝ + bregmanDivergence ψ w wPrev + φ w`
over `Set.univ`, then for every comparator `u : E`:
`⟪gTilde, wPrev - u⟫_ℝ ≤ ⟪gTilde, wPrev - wNext⟫_ℝ + D_ψ(u, wPrev) - D_ψ(u, wNext) -
  D_ψ(wNext, wPrev) + φ u - φ wNext`. -/
theorem omd_one_step_le
    {ψ φ : E → ℝ} {gradΨ : E → E} {gTilde wPrev wNext : E}
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hψ_diff : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gradΨ x)) x)
    (hmin : IsMinOn (omdCompositeObjective gTilde (bregmanDivergence ψ) wPrev φ) Set.univ wNext)
    (u : E) :
    ⟪gTilde, wPrev - u⟫_ℝ ≤
      ⟪gTilde, wPrev - wNext⟫_ℝ +
        bregmanDivergence ψ u wPrev - bregmanDivergence ψ u wNext -
        bregmanDivergence ψ wNext wPrev + φ u - φ wNext := by
  let hSm : E → ℝ := fun w ↦ ⟪gTilde, w⟫_ℝ + bregmanDivergence ψ w wPrev
  have hhSm_eq : hSm = Optimization.bregmanProxObj ψ (innerSL ℝ gTilde) 1 wPrev := by
    ext w
    dsimp only [hSm]
    rw [Optimization.bregmanProxObj_def, innerSL_apply_apply, one_mul]
  let L : E →L[ℝ] ℝ :=
    innerSL ℝ gTilde + (1 : ℝ) • (innerSL ℝ (gradΨ wNext) - fderiv ℝ ψ wPrev)
  have hhSm_fderiv : HasFDerivAt hSm L wNext := by
    rw [hhSm_eq]
    exact Optimization.hasFDerivAt_bregmanProxObj (innerSL ℝ gTilde) 1 wPrev (hψ_diff wNext)
  let d : E := u - wNext
  let gLine : ℝ → ℝ := fun t ↦ hSm (wNext + t • d)
  have hgLine_deriv : HasDerivAt gLine (L d) 0 := by
    have hseg : HasDerivAt (fun t : ℝ ↦ wNext + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add wNext
    have hhSm0 : HasFDerivAt hSm L (wNext + (0 : ℝ) • d) := by simpa using hhSm_fderiv
    simpa [gLine, Function.comp_def] using hhSm0.comp_hasDerivAt 0 hseg
  have hslope_tendsto : Tendsto (fun t : ℝ ↦ (gLine t - gLine 0) / t) (𝓝[>] 0) (𝓝 (L d)) := by
    have h0 := (hasDerivWithinAt_iff_tendsto_slope'
      (by simp : (0 : ℝ) ∉ Set.Ioi (0 : ℝ))).1 hgLine_deriv.hasDerivWithinAt
    exact h0.congr fun t ↦ by simp [slope_def_field]
  have hnonneg_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (gLine t - gLine 0) / t + (φ u - φ wNext) := by
    refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hle_min : omdCompositeObjective gTilde (bregmanDivergence ψ) wPrev φ wNext ≤
        omdCompositeObjective gTilde (bregmanDivergence ψ) wPrev φ (wNext + t • d) :=
      hmin (Set.mem_univ _)
    rw [omdCompositeObjective_def, omdCompositeObjective_def] at hle_min
    have hcomb : wNext + t • d = (1 - t) • wNext + t • u := by
      dsimp only [d]
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hφ_ineq : φ (wNext + t • d) ≤ (1 - t) * φ wNext + t * φ u := by
      rw [hcomb]
      simpa [smul_eq_mul] using
        hφ_conv.2 (Set.mem_univ wNext) (Set.mem_univ u) (by linarith) ht0.le (by ring)
    have hg0 : gLine 0 = ⟪gTilde, wNext⟫_ℝ + bregmanDivergence ψ wNext wPrev := by
      simp [gLine, hSm]
    have hgt : gLine t = ⟪gTilde, wNext + t • d⟫_ℝ + bregmanDivergence ψ (wNext + t • d) wPrev :=
      rfl
    have hdiff_nn : 0 ≤ (gLine t - gLine 0) + t * (φ u - φ wNext) := by
      linarith
    have hdiv_nn : 0 ≤ ((gLine t - gLine 0) + t * (φ u - φ wNext)) / t :=
      div_nonneg hdiff_nn ht0.le
    have hdiv_eq : ((gLine t - gLine 0) + t * (φ u - φ wNext)) / t =
        (gLine t - gLine 0) / t + (φ u - φ wNext) := by
      rw [add_div, mul_div_cancel_left₀ _ ht0.ne']
    rwa [hdiv_eq] at hdiv_nn
  have htendsto_tot : Tendsto (fun t : ℝ ↦ (gLine t - gLine 0) / t + (φ u - φ wNext))
      (𝓝[>] 0) (𝓝 (L d + (φ u - φ wNext))) :=
    hslope_tendsto.add tendsto_const_nhds
  have hvar : 0 ≤ L d + (φ u - φ wNext) := ge_of_tendsto htendsto_tot hnonneg_ev
  have h3pt : bregmanDivergence ψ u wPrev =
      bregmanDivergence ψ u wNext + bregmanDivergence ψ wNext wPrev +
        (innerSL ℝ (gradΨ wNext) - innerSL ℝ (gradΨ wPrev)) (u - wNext) :=
    (hψ_diff wNext).bregmanDivergence_three_point (hψ_diff wPrev) u
  have hL_eval : L d =
      ⟪gTilde, wPrev - wNext⟫_ℝ - ⟪gTilde, wPrev - u⟫_ℝ +
        (bregmanDivergence ψ u wPrev - bregmanDivergence ψ u wNext -
          bregmanDivergence ψ wNext wPrev) := by
    have hfderiv_prev : fderiv ℝ ψ wPrev = innerSL ℝ (gradΨ wPrev) := (hψ_diff wPrev).fderiv
    have hlin_g : ⟪gTilde, u - wNext⟫_ℝ = ⟪gTilde, wPrev - wNext⟫_ℝ - ⟪gTilde, wPrev - u⟫_ℝ := by
      have hvec : u - wNext = (wPrev - wNext) - (wPrev - u) := by abel
      rw [hvec, inner_sub_right]
    dsimp only [L, d]
    rw [hfderiv_prev, add_apply, smul_apply, one_smul,
      innerSL_apply_apply, hlin_g]
    linarith
  linarith

end CompositeOMD

/-! ### Implicit OGD minimizer and regret bound (`Theorem \ref{thm:OGD-brief}`,
`Theorem \ref{thm:OGD-formal}`) -/

section ImplicitOGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma ogdImplicitObjective_sub_update
    {ηCurr ηNext μNext : ℝ} (hηCurr : 0 < ηCurr) (hηNext : 0 < ηNext)
    (hηMono : ηNext ≤ ηCurr) (hμ : 0 ≤ μNext) (ΔCurr gTilde Δ : E) :
    let c : ℝ := 1 + ηCurr * μNext + 2 * ηCurr * (1 / ηNext - 1 / ηCurr)
    let ΔStar : E := ogdImplicitUpdate ηCurr ηNext μNext ΔCurr gTilde
    ogdImplicitObjective ηCurr ηNext μNext ΔCurr gTilde Δ =
      ogdImplicitObjective ηCurr ηNext μNext ΔCurr gTilde ΔStar +
        (c / (2 * ηCurr)) * ‖Δ - ΔStar‖ ^ 2 := by
  intro c ΔStar
  have hdiff_inv : 0 ≤ 1 / ηNext - 1 / ηCurr :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hηNext hηMono)
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : 0 ≤ ηCurr * μNext := mul_nonneg hηCurr.le hμ
    have h2 : 0 ≤ 2 * ηCurr * (1 / ηNext - 1 / ηCurr) := by positivity
    linarith
  have hc_ΔStar : c • ΔStar = ΔCurr - ηCurr • gTilde := by
    dsimp only [ΔStar, c]
    rw [ogdImplicitUpdate_def, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  set h : E := Δ - ΔStar
  have hΔ : Δ = ΔStar + h := by dsimp only [h]; abel
  have hΔ_sub : (ΔStar + h) - ΔCurr = (ΔStar - ΔCurr) + h := by abel
  rw [ogdImplicitObjective_def, ogdImplicitObjective_def]
  conv_lhs => rw [hΔ, hΔ_sub]
  rw [inner_add_right, norm_add_sq_real (ΔStar - ΔCurr) h, norm_add_sq_real ΔStar h]
  have hlin_zero :
      ⟪gTilde, h⟫_ℝ + (1 / (2 * ηCurr)) * (2 * ⟪ΔStar - ΔCurr, h⟫_ℝ) +
        (μNext / 2) * (2 * ⟪ΔStar, h⟫_ℝ) +
        (1 / ηNext - 1 / ηCurr) * (2 * ⟪ΔStar, h⟫_ℝ) = 0 := by
    have hcomb_vec :
        ηCurr • gTilde + (ΔStar - ΔCurr) + (ηCurr * μNext) • ΔStar +
          (2 * ηCurr * (1 / ηNext - 1 / ηCurr)) • ΔStar = 0 := by
      have h1 : ΔStar + (ηCurr * μNext) • ΔStar +
          (2 * ηCurr * (1 / ηNext - 1 / ηCurr)) • ΔStar = c • ΔStar := by
        dsimp only [c]
        rw [add_smul, add_smul, one_smul]
      have h2 : ηCurr • gTilde + (ΔStar - ΔCurr) + (ηCurr * μNext) • ΔStar +
          (2 * ηCurr * (1 / ηNext - 1 / ηCurr)) • ΔStar =
          (ΔStar + (ηCurr * μNext) • ΔStar +
            (2 * ηCurr * (1 / ηNext - 1 / ηCurr)) • ΔStar) - (ΔCurr - ηCurr • gTilde) := by
        abel
      rw [h2, h1, hc_ΔStar, sub_self]
    have hinner0 : ⟪ηCurr • gTilde + (ΔStar - ΔCurr) + (ηCurr * μNext) • ΔStar +
        (2 * ηCurr * (1 / ηNext - 1 / ηCurr)) • ΔStar, h⟫_ℝ = 0 := by
      rw [hcomb_vec, inner_zero_left]
    rw [inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left] at hinner0
    have hdiv0 := congrArg (fun x : ℝ ↦ x / ηCurr) hinner0
    field_simp [hηCurr.ne', hηNext.ne'] at hdiv0 ⊢
    rw [mul_zero] at hdiv0
    rw [mul_zero]
    exact hdiv0
  have hquad_eq :
      (1 / (2 * ηCurr)) * ‖h‖ ^ 2 + (μNext / 2) * ‖h‖ ^ 2 + (1 / ηNext - 1 / ηCurr) * ‖h‖ ^ 2 =
        (c / (2 * ηCurr)) * ‖h‖ ^ 2 := by
    dsimp only [c]
    field_simp [hηCurr.ne']
  linarith

/-- Closed-form global minimizer characterization for `ogdImplicitObjective` when
`0 < ηNext ≤ ηCurr` and `0 ≤ μNext`. -/
theorem isMinOn_ogdImplicitObjective_iff
    {ηCurr ηNext μNext : ℝ} (hηNext : 0 < ηNext) (hηMono : ηNext ≤ ηCurr) (hμ : 0 ≤ μNext)
    (ΔCurr gTilde ΔNext : E) :
    IsMinOn (ogdImplicitObjective ηCurr ηNext μNext ΔCurr gTilde) Set.univ ΔNext ↔
      ΔNext = ogdImplicitUpdate ηCurr ηNext μNext ΔCurr gTilde := by
  have hηCurr : 0 < ηCurr := lt_of_lt_of_le hηNext hηMono
  have hdiff_inv : 0 ≤ 1 / ηNext - 1 / ηCurr :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hηNext hηMono)
  let c : ℝ := 1 + ηCurr * μNext + 2 * ηCurr * (1 / ηNext - 1 / ηCurr)
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : 0 ≤ ηCurr * μNext := mul_nonneg hηCurr.le hμ
    have h2 : 0 ≤ 2 * ηCurr * (1 / ηNext - 1 / ηCurr) := by positivity
    linarith
  have hcoeff_pos : 0 < c / (2 * ηCurr) := div_pos hc_pos (mul_pos zero_lt_two hηCurr)
  constructor
  · intro hmin
    set ΔStar : E := ogdImplicitUpdate ηCurr ηNext μNext ΔCurr gTilde
    have hle : ogdImplicitObjective ηCurr ηNext μNext ΔCurr gTilde ΔNext ≤
        ogdImplicitObjective ηCurr ηNext μNext ΔCurr gTilde ΔStar :=
      hmin (Set.mem_univ ΔStar)
    have hid := ogdImplicitObjective_sub_update hηCurr hηNext hηMono hμ ΔCurr gTilde ΔNext
    dsimp only at hid
    have hsq_le : (c / (2 * ηCurr)) * ‖ΔNext - ΔStar‖ ^ 2 ≤ 0 := by linarith
    have hsq_nonpos : ‖ΔNext - ΔStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le hcoeff_pos
    have hnorm0 : ‖ΔNext - ΔStar‖ = 0 := by
      nlinarith [norm_nonneg (ΔNext - ΔStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl Δ _
    change ogdImplicitObjective ηCurr ηNext μNext ΔCurr gTilde
        (ogdImplicitUpdate ηCurr ηNext μNext ΔCurr gTilde) ≤
      ogdImplicitObjective ηCurr ηNext μNext ΔCurr gTilde Δ
    have hid := ogdImplicitObjective_sub_update hηCurr hηNext hηMono hμ ΔCurr gTilde Δ
    dsimp only at hid
    have hnn : 0 ≤ (c / (2 * ηCurr)) * ‖Δ - ogdImplicitUpdate ηCurr ηNext μNext ΔCurr gTilde‖ ^ 2 :=
      mul_nonneg hcoeff_pos.le (sq_nonneg _)
    linarith

/-- Step-indexed version of `isMinOn_ogdImplicitObjective_iff` for step sequences `η, μ : ℕ → ℝ`. -/
theorem isMinOn_ogdImplicitObjective_step_iff
    {η μ : ℕ → ℝ} (hη_pos : ∀ t : ℕ, 0 < η t) (hη_anti : ∀ t : ℕ, η (t + 1) ≤ η t)
    (hμ_nonneg : ∀ t : ℕ, 0 ≤ μ t) (Δ gTilde : ℕ → E) (t : ℕ) :
    IsMinOn (ogdImplicitObjective (η t) (η (t + 1)) (μ (t + 1)) (Δ t) (gTilde t))
      Set.univ (Δ (t + 1)) ↔
      Δ (t + 1) = ogdImplicitUpdate (η t) (η (t + 1)) (μ (t + 1)) (Δ t) (gTilde t) :=
  isMinOn_ogdImplicitObjective_iff (hη_pos (t + 1)) (hη_anti t) (hμ_nonneg (t + 1))
    (Δ t) (gTilde t) (Δ (t + 1))

private lemma inner_le_half_mul_norm_sq_add {η : ℝ} (hη : 0 < η) (g d : E) :
    ⟪g, d⟫_ℝ ≤ (η / 2) * ‖g‖ ^ 2 + (1 / (2 * η)) * ‖d‖ ^ 2 := by
  have hsq : 0 ≤ ‖η • g - d‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, real_inner_smul_left] at hsq
  have hnn : 0 ≤ ((η * ‖g‖) ^ 2 - 2 * (η * ⟪g, d⟫_ℝ) + ‖d‖ ^ 2) / (2 * η) :=
    div_nonneg hsq (by positivity)
  have halg : ((η * ‖g‖) ^ 2 - 2 * (η * ⟪g, d⟫_ℝ) + ‖d‖ ^ 2) / (2 * η) =
      (η / 2) * ‖g‖ ^ 2 + (1 / (2 * η)) * ‖d‖ ^ 2 - ⟪g, d⟫_ℝ := by
    field_simp [hη.ne']
    ring
  linarith

private lemma norm_sub_sq_le_two_mul_norm_sq_add (u w : E) :
    ‖u - w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have hnn : 0 ≤ ‖u + w‖ ^ 2 := sq_nonneg _
  have hpar := norm_add_sq_real u w
  have hsub := norm_sub_sq_real u w
  linarith

/-- **Theorem 4.1 / Theorem D.2 (`\label{thm:OGD-brief}`, `\label{thm:OGD-formal}`):**
For implicit OGD updates
`Δ (t + 1) = ogdImplicitUpdate (η t) (η (t + 1)) (μ (t + 1)) (Δ t) (gTilde t)`
starting from `Δ 0 = 0` with `0 < η (t + 1) ≤ η t` and `0 ≤ μ t`, the regularized regret against
any comparator `u : E` satisfies:
`∑ t ∈ Finset.range n, (⟪gTilde t, Δ t - u⟫_ℝ + (μ t / 2) * ‖Δ t‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2) ≤`
`(2 / η n + μ n / 2) * ‖u‖ ^ 2 + (1 / 2) * ∑ t ∈ Finset.range n, η t * ‖gTilde t‖ ^ 2`. -/
theorem ogdImplicit_regret_le
    {η μ : ℕ → ℝ} (hη_pos : ∀ t : ℕ, 0 < η t) (hη_anti : ∀ t : ℕ, η (t + 1) ≤ η t)
    (hμ_nonneg : ∀ t : ℕ, 0 ≤ μ t)
    {Δ gTilde : ℕ → E} (hΔ0 : Δ 0 = 0)
    (hΔ_step : ∀ t : ℕ,
      Δ (t + 1) = ogdImplicitUpdate (η t) (η (t + 1)) (μ (t + 1)) (Δ t) (gTilde t))
    (n : ℕ) (u : E) :
    ∑ t ∈ Finset.range n,
        (⟪gTilde t, Δ t - u⟫_ℝ + (μ t / 2) * ‖Δ t‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2) ≤
      (2 / η n + μ n / 2) * ‖u‖ ^ 2 +
        (1 / 2) * ∑ t ∈ Finset.range n, η t * ‖gTilde t‖ ^ 2 := by
  have hstep : ∀ t : ℕ,
      ⟪gTilde t, Δ t - u⟫_ℝ + (μ t / 2) * ‖Δ t‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2 ≤
        (η t / 2) * ‖gTilde t‖ ^ 2 +
          ((1 / (2 * η t)) * ‖u - Δ t‖ ^ 2 - (1 / (2 * η (t + 1))) * ‖u - Δ (t + 1)‖ ^ 2) +
          ((2 / η (t + 1)) * ‖u‖ ^ 2 - (2 / η t) * ‖u‖ ^ 2) +
          ((μ t / 2) * ‖Δ t‖ ^ 2 - (μ (t + 1) / 2) * ‖Δ (t + 1)‖ ^ 2) +
          ((μ (t + 1) / 2) * ‖u‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2) := by
    intro t
    have hηt : 0 < η t := hη_pos t
    have hηt1 : 0 < η (t + 1) := hη_pos (t + 1)
    have hdiff_inv : 0 ≤ 1 / η (t + 1) - 1 / η t :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hηt1 (hη_anti t))
    let ψ : E → ℝ := fun w ↦ (η t)⁻¹ * ((1 / 2 : ℝ) * ‖w‖ ^ 2)
    let φ : E → ℝ := fun w ↦
      (μ (t + 1) / 2) * ‖w‖ ^ 2 + (1 / η (t + 1) - 1 / η t) * ‖w‖ ^ 2
    have hconv_half : ConvexOn ℝ Set.univ (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
      refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hsc := (Optimization.strongConvexOn_half_norm_sq convex_univ).2 hx hy ha hb hab
      have hnn : 0 ≤ a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ 2) := by positivity
      simp only [smul_eq_mul] at hsc ⊢
      linarith
    have hconv_sq : ConvexOn ℝ Set.univ (fun w : E ↦ ‖w‖ ^ 2) := by
      have h2 : (fun w : E ↦ ‖w‖ ^ 2) = fun w : E ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := by
        ext w; ring
      rw [h2]
      exact hconv_half.smul zero_le_two
    have hφ_conv : ConvexOn ℝ Set.univ φ :=
      (hconv_sq.smul (div_nonneg (hμ_nonneg (t + 1)) zero_le_two)).add
        (hconv_sq.smul hdiff_inv)
    have hψ_diff : ∀ x : E, HasFDerivAt ψ (innerSL ℝ ((η t)⁻¹ • x)) x := fun x ↦ by
      have h1 : HasFDerivAt (fun w : E ↦ (η t)⁻¹ * ((1 / 2 : ℝ) * ‖w‖ ^ 2))
          ((η t)⁻¹ • innerSL ℝ x) x :=
        (hasFDerivAt_half_norm_sq x).const_mul (η t)⁻¹
      have hsmul : (η t)⁻¹ • innerSL ℝ x = innerSL ℝ ((η t)⁻¹ • x) := by
        ext v
        simp [innerSL_apply_apply]
      rwa [hsmul] at h1
    have hbreg : ∀ x y : E, bregmanDivergence ψ x y = (1 / (2 * η t)) * ‖x - y‖ ^ 2 := fun x y ↦ by
      dsimp only [ψ]
      rw [bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]
      field_simp [hηt.ne']
    have hobj_eq : omdCompositeObjective (gTilde t) (bregmanDivergence ψ) (Δ t) φ =
        ogdImplicitObjective (η t) (η (t + 1)) (μ (t + 1)) (Δ t) (gTilde t) := by
      ext w
      rw [omdCompositeObjective_def, ogdImplicitObjective_def, hbreg]
      dsimp only [φ]
      ring
    have hmin : IsMinOn (omdCompositeObjective (gTilde t) (bregmanDivergence ψ) (Δ t) φ)
        Set.univ (Δ (t + 1)) := by
      rw [hobj_eq]
      exact (isMinOn_ogdImplicitObjective_step_iff hη_pos hη_anti hμ_nonneg Δ gTilde t).2
        (hΔ_step t)
    have homd := omd_one_step_le hφ_conv hψ_diff hmin u
    rw [hbreg, hbreg, hbreg] at homd
    have hyoung : ⟪gTilde t, Δ t - Δ (t + 1)⟫_ℝ - (1 / (2 * η t)) * ‖Δ (t + 1) - Δ t‖ ^ 2 ≤
        (η t / 2) * ‖gTilde t‖ ^ 2 := by
      have h1 := inner_le_half_mul_norm_sq_add hηt (gTilde t) (Δ t - Δ (t + 1))
      rw [norm_sub_rev (Δ t) (Δ (t + 1))] at h1
      linarith
    have hquad_u :
        ((1 / (2 * η (t + 1))) - (1 / (2 * η t))) * ‖u - Δ (t + 1)‖ ^ 2 +
          (1 / η (t + 1) - 1 / η t) * (‖u‖ ^ 2 - ‖Δ (t + 1)‖ ^ 2) ≤
          (2 / η (t + 1) - 2 / η t) * ‖u‖ ^ 2 := by
      have hhalf_nn : 0 ≤ (1 / (2 * η (t + 1))) - (1 / (2 * η t)) := by
        have h1 : (1 / (2 * η (t + 1))) - (1 / (2 * η t)) =
            (1 / η (t + 1) - 1 / η t) / 2 := by ring
        rw [h1]
        exact div_nonneg hdiff_inv zero_le_two
      have h1 := mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_mul_norm_sq_add u (Δ (t + 1)))
        hhalf_nn
      have h2 :
          ((1 / (2 * η (t + 1))) - (1 / (2 * η t))) * (2 * ‖u‖ ^ 2 + 2 * ‖Δ (t + 1)‖ ^ 2) +
            (1 / η (t + 1) - 1 / η t) * (‖u‖ ^ 2 - ‖Δ (t + 1)‖ ^ 2) =
            (2 / η (t + 1) - 2 / η t) * ‖u‖ ^ 2 := by
        ring
      linarith
    dsimp only [φ] at homd
    linarith
  have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.range n) ↦ hstep t
  simp only [Finset.sum_add_distrib] at hsum_le
  have htel1 : ∑ t ∈ Finset.range n,
      ((1 / (2 * η t)) * ‖u - Δ t‖ ^ 2 - (1 / (2 * η (t + 1))) * ‖u - Δ (t + 1)‖ ^ 2) =
      (1 / (2 * η 0)) * ‖u - Δ 0‖ ^ 2 - (1 / (2 * η n)) * ‖u - Δ n‖ ^ 2 :=
    Finset.sum_range_sub' (fun t ↦ (1 / (2 * η t)) * ‖u - Δ t‖ ^ 2) n
  have htel2 : ∑ t ∈ Finset.range n,
      ((2 / η (t + 1)) * ‖u‖ ^ 2 - (2 / η t) * ‖u‖ ^ 2) =
      (2 / η n) * ‖u‖ ^ 2 - (2 / η 0) * ‖u‖ ^ 2 :=
    Finset.sum_range_sub (fun t ↦ (2 / η t) * ‖u‖ ^ 2) n
  have htel3 : ∑ t ∈ Finset.range n,
      ((μ t / 2) * ‖Δ t‖ ^ 2 - (μ (t + 1) / 2) * ‖Δ (t + 1)‖ ^ 2) =
      (μ 0 / 2) * ‖Δ 0‖ ^ 2 - (μ n / 2) * ‖Δ n‖ ^ 2 :=
    Finset.sum_range_sub' (fun t ↦ (μ t / 2) * ‖Δ t‖ ^ 2) n
  have htel4 : ∑ t ∈ Finset.range n,
      ((μ (t + 1) / 2) * ‖u‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2) =
      (μ n / 2) * ‖u‖ ^ 2 - (μ 0 / 2) * ‖u‖ ^ 2 :=
    Finset.sum_range_sub (fun t ↦ (μ t / 2) * ‖u‖ ^ 2) n
  rw [htel1, htel2, htel3, htel4, hΔ0] at hsum_le
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_sub] at hsum_le
  have hnn_rem1 : 0 ≤ (1 / (2 * η n)) * ‖u - Δ n‖ ^ 2 :=
    mul_nonneg (div_nonneg zero_le_one (by positivity [hη_pos n])) (sq_nonneg _)
  have hnn_rem2 : 0 ≤ (μ n / 2) * ‖Δ n‖ ^ 2 :=
    mul_nonneg (div_nonneg (hμ_nonneg n) zero_le_two) (sq_nonneg _)
  have hnn_rem3 : 0 ≤ (μ 0 / 2) * ‖u‖ ^ 2 :=
    mul_nonneg (div_nonneg (hμ_nonneg 0) zero_le_two) (sq_nonneg _)
  have hinit_le : (1 / (2 * η 0)) * ‖u‖ ^ 2 ≤ (2 / η 0) * ‖u‖ ^ 2 := by
    have hη0 := hη_pos 0
    have hc : 1 / (2 * η 0) ≤ 2 / η 0 := by
      rw [div_le_div_iff₀ (by positivity) hη0]
      linarith
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hsum_g : ∑ t ∈ Finset.range n, (η t / 2) * ‖gTilde t‖ ^ 2 =
      (1 / 2) * ∑ t ∈ Finset.range n, η t * ‖gTilde t‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

end ImplicitOGD

/-! ### Direct completing-the-square regret bound for explicit OGD (`\eqref{eq:ogd-explicit}`) -/

section ExplicitOGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Direct regret bound for explicit OGD (`\eqref{eq:ogd-explicit}`, `sgdm.tex:36, 51`):**
For the explicit update
`Δ (t + 1) = ogdExplicitUpdate (η t) (η (t + 1)) (μ (t + 1)) (Δ t) (gTilde t)`
starting from `Δ 0 = 0` with `0 < η (t + 1) ≤ η t` and `0 ≤ μ t`, the regularized regret against
any comparator `u : E` satisfies:
`∑ t ∈ Finset.range n, (⟪gTilde t, Δ t - u⟫_ℝ + (μ t / 2) * ‖Δ t‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2) ≤`
`(2 / η n + μ n / 2) * ‖u‖ ^ 2 + (1 / 2) * ∑ t ∈ Finset.range n, η t * ‖gTilde t‖ ^ 2`. -/
theorem ogdExplicit_regret_le
    {η μ : ℕ → ℝ} (hη_pos : ∀ t : ℕ, 0 < η t) (hη_anti : ∀ t : ℕ, η (t + 1) ≤ η t)
    (hμ_nonneg : ∀ t : ℕ, 0 ≤ μ t)
    {Δ gTilde : ℕ → E} (hΔ0 : Δ 0 = 0)
    (hΔ_step : ∀ t : ℕ,
      Δ (t + 1) = ogdExplicitUpdate (η t) (η (t + 1)) (μ (t + 1)) (Δ t) (gTilde t))
    (n : ℕ) (u : E) :
    ∑ t ∈ Finset.range n,
        (⟪gTilde t, Δ t - u⟫_ℝ + (μ t / 2) * ‖Δ t‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2) ≤
      (2 / η n + μ n / 2) * ‖u‖ ^ 2 +
        (1 / 2) * ∑ t ∈ Finset.range n, η t * ‖gTilde t‖ ^ 2 := by
  have hstep : ∀ t : ℕ,
      ⟪gTilde t, Δ t - u⟫_ℝ + (μ t / 2) * ‖Δ t‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2 ≤
        (η t / 2) * ‖gTilde t‖ ^ 2 +
          ((1 / (2 * η t)) * ‖Δ t - u‖ ^ 2 - (1 / (2 * η (t + 1))) * ‖Δ (t + 1) - u‖ ^ 2) +
          ((1 / (2 * η (t + 1))) * ‖u‖ ^ 2 - (1 / (2 * η t)) * ‖u‖ ^ 2) +
          ((μ t / 2) * ‖Δ t‖ ^ 2 - (μ (t + 1) / 2) * ‖Δ (t + 1)‖ ^ 2) +
          ((μ (t + 1) / 2) * ‖u‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2) := by
    intro t
    have hηt : 0 < η t := hη_pos t
    have hηt1 : 0 < η (t + 1) := hη_pos (t + 1)
    have hμt1 : 0 ≤ μ (t + 1) := hμ_nonneg (t + 1)
    have hdiff_inv : 0 ≤ 1 / η (t + 1) - 1 / η t :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hηt1 (hη_anti t))
    let γ : ℝ := η t * μ (t + 1) + η t * (1 / η (t + 1) - 1 / η t)
    have hγ_nn : 0 ≤ γ := by
      dsimp only [γ]
      have h1 : 0 ≤ η t * μ (t + 1) := mul_nonneg hηt.le hμt1
      have h2 : 0 ≤ η t * (1 / η (t + 1) - 1 / η t) := mul_nonneg hηt.le hdiff_inv
      linarith
    have h1γ_pos : 0 < 1 + γ := by linarith
    have hupdate : (1 + γ) • Δ (t + 1) = Δ t - η t • gTilde t := by
      have h := hΔ_step t
      rw [ogdExplicitUpdate_def] at h
      calc (1 + γ) • Δ (t + 1)
          = (1 + γ) • ((1 + γ)⁻¹ • (Δ t - η t • gTilde t)) := by
              dsimp only [γ]; rw [h, ← add_assoc]
        _ = Δ t - η t • gTilde t := by
              rw [smul_smul, mul_inv_cancel₀ h1γ_pos.ne', one_smul]
    have hg_vec : η t • gTilde t = (Δ t - Δ (t + 1)) - γ • Δ (t + 1) := by
      rw [add_smul, one_smul] at hupdate
      have h1 : Δ (t + 1) + γ • Δ (t + 1) + η t • gTilde t = Δ t := by
        rw [hupdate]; abel
      calc η t • gTilde t
          = (Δ (t + 1) + γ • Δ (t + 1) + η t • gTilde t) - Δ (t + 1) - γ • Δ (t + 1) := by abel
        _ = (Δ t - Δ (t + 1)) - γ • Δ (t + 1) := by rw [h1]
    have hinner_g : η t * ⟪gTilde t, Δ (t + 1) - u⟫_ℝ =
        ⟪Δ t - Δ (t + 1), Δ (t + 1) - u⟫_ℝ - γ * ⟪Δ (t + 1), Δ (t + 1) - u⟫_ℝ := by
      have h1 := congrArg (fun v : E ↦ ⟪v, Δ (t + 1) - u⟫_ℝ) hg_vec
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left] at h1
      exact h1
    have hid1 : 2 * ⟪Δ t - Δ (t + 1), Δ (t + 1) - u⟫_ℝ =
        ‖Δ t - u‖ ^ 2 - ‖Δ (t + 1) - u‖ ^ 2 - ‖Δ t - Δ (t + 1)‖ ^ 2 := by
      have hvec : Δ t - u = (Δ t - Δ (t + 1)) + (Δ (t + 1) - u) := by abel
      have hsq := norm_add_sq_real (Δ t - Δ (t + 1)) (Δ (t + 1) - u)
      rw [← hvec] at hsq
      linarith
    have hid2 : 2 * ⟪Δ (t + 1), Δ (t + 1) - u⟫_ℝ =
        ‖Δ (t + 1)‖ ^ 2 + ‖Δ (t + 1) - u‖ ^ 2 - ‖u‖ ^ 2 := by
      have hsq := norm_sub_sq_real (Δ (t + 1)) u
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    have hdiv_g : ⟪gTilde t, Δ (t + 1) - u⟫_ℝ =
        (1 / (2 * η t)) * (‖Δ t - u‖ ^ 2 - ‖Δ (t + 1) - u‖ ^ 2 - ‖Δ t - Δ (t + 1)‖ ^ 2) -
          (γ / (2 * η t)) * (‖Δ (t + 1)‖ ^ 2 + ‖Δ (t + 1) - u‖ ^ 2 - ‖u‖ ^ 2) := by
      have h2 := congrArg (fun x : ℝ ↦ (2 * x) / (2 * η t)) hinner_g
      have hmul2 : 2 * (⟪Δ t - Δ (t + 1), Δ (t + 1) - u⟫_ℝ -
          γ * ⟪Δ (t + 1), Δ (t + 1) - u⟫_ℝ) =
          (2 * ⟪Δ t - Δ (t + 1), Δ (t + 1) - u⟫_ℝ) -
            γ * (2 * ⟪Δ (t + 1), Δ (t + 1) - u⟫_ℝ) := by ring
      rw [hmul2, hid1, hid2] at h2
      field_simp [hηt.ne'] at h2 ⊢
      linarith
    have hγ_div : γ / (2 * η t) = μ (t + 1) / 2 + (1 / η (t + 1) - 1 / η t) / 2 := by
      dsimp only [γ]
      field_simp [hηt.ne', hηt1.ne']
    have hyoung : ⟪gTilde t, Δ t - Δ (t + 1)⟫_ℝ - (1 / (2 * η t)) * ‖Δ t - Δ (t + 1)‖ ^ 2 ≤
        (η t / 2) * ‖gTilde t‖ ^ 2 := by
      have h1 := inner_le_half_mul_norm_sq_add hηt (gTilde t) (Δ t - Δ (t + 1))
      linarith
    have hsplit_inner : ⟪gTilde t, Δ t - u⟫_ℝ =
        ⟪gTilde t, Δ t - Δ (t + 1)⟫_ℝ + ⟪gTilde t, Δ (t + 1) - u⟫_ℝ := by
      have hvec : Δ t - u = (Δ t - Δ (t + 1)) + (Δ (t + 1) - u) := by abel
      rw [hvec, inner_add_right]
    have hμ_drop : 0 ≤ (μ (t + 1) / 2) * ‖Δ (t + 1) - u‖ ^ 2 :=
      mul_nonneg (div_nonneg hμt1 zero_le_two) (sq_nonneg _)
    have hinv_drop : 0 ≤ ((1 / η (t + 1) - 1 / η t) / 2) * ‖Δ (t + 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg hdiff_inv zero_le_two) (sq_nonneg _)
    have halg_step :
        (1 / (2 * η t)) * (‖Δ t - u‖ ^ 2 - ‖Δ (t + 1) - u‖ ^ 2 - ‖Δ t - Δ (t + 1)‖ ^ 2) -
          (μ (t + 1) / 2 + (1 / η (t + 1) - 1 / η t) / 2) *
            (‖Δ (t + 1)‖ ^ 2 + ‖Δ (t + 1) - u‖ ^ 2 - ‖u‖ ^ 2) +
          (μ t / 2) * ‖Δ t‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2 =
        -(1 / (2 * η t)) * ‖Δ t - Δ (t + 1)‖ ^ 2 +
          ((1 / (2 * η t)) * ‖Δ t - u‖ ^ 2 - (1 / (2 * η (t + 1))) * ‖Δ (t + 1) - u‖ ^ 2) +
          ((1 / (2 * η (t + 1))) * ‖u‖ ^ 2 - (1 / (2 * η t)) * ‖u‖ ^ 2) +
          ((μ t / 2) * ‖Δ t‖ ^ 2 - (μ (t + 1) / 2) * ‖Δ (t + 1)‖ ^ 2) +
          ((μ (t + 1) / 2) * ‖u‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2) -
          (μ (t + 1) / 2) * ‖Δ (t + 1) - u‖ ^ 2 -
          ((1 / η (t + 1) - 1 / η t) / 2) * ‖Δ (t + 1)‖ ^ 2 := by
      ring
    rw [hγ_div] at hdiv_g
    linarith
  have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.range n) ↦ hstep t
  simp only [Finset.sum_add_distrib] at hsum_le
  have htel1 : ∑ t ∈ Finset.range n,
      ((1 / (2 * η t)) * ‖Δ t - u‖ ^ 2 - (1 / (2 * η (t + 1))) * ‖Δ (t + 1) - u‖ ^ 2) =
      (1 / (2 * η 0)) * ‖Δ 0 - u‖ ^ 2 - (1 / (2 * η n)) * ‖Δ n - u‖ ^ 2 :=
    Finset.sum_range_sub' (fun t ↦ (1 / (2 * η t)) * ‖Δ t - u‖ ^ 2) n
  have htel2 : ∑ t ∈ Finset.range n,
      ((1 / (2 * η (t + 1))) * ‖u‖ ^ 2 - (1 / (2 * η t)) * ‖u‖ ^ 2) =
      (1 / (2 * η n)) * ‖u‖ ^ 2 - (1 / (2 * η 0)) * ‖u‖ ^ 2 :=
    Finset.sum_range_sub (fun t ↦ (1 / (2 * η t)) * ‖u‖ ^ 2) n
  have htel3 : ∑ t ∈ Finset.range n,
      ((μ t / 2) * ‖Δ t‖ ^ 2 - (μ (t + 1) / 2) * ‖Δ (t + 1)‖ ^ 2) =
      (μ 0 / 2) * ‖Δ 0‖ ^ 2 - (μ n / 2) * ‖Δ n‖ ^ 2 :=
    Finset.sum_range_sub' (fun t ↦ (μ t / 2) * ‖Δ t‖ ^ 2) n
  have htel4 : ∑ t ∈ Finset.range n,
      ((μ (t + 1) / 2) * ‖u‖ ^ 2 - (μ t / 2) * ‖u‖ ^ 2) =
      (μ n / 2) * ‖u‖ ^ 2 - (μ 0 / 2) * ‖u‖ ^ 2 :=
    Finset.sum_range_sub (fun t ↦ (μ t / 2) * ‖u‖ ^ 2) n
  rw [htel1, htel2, htel3, htel4, hΔ0] at hsum_le
  simp only [zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at hsum_le
  have hnn_rem1 : 0 ≤ (1 / (2 * η n)) * ‖Δ n - u‖ ^ 2 :=
    mul_nonneg (div_nonneg zero_le_one (by positivity [hη_pos n])) (sq_nonneg _)
  have hnn_rem2 : 0 ≤ (μ n / 2) * ‖Δ n‖ ^ 2 :=
    mul_nonneg (div_nonneg (hμ_nonneg n) zero_le_two) (sq_nonneg _)
  have hnn_rem3 : 0 ≤ (μ 0 / 2) * ‖u‖ ^ 2 :=
    mul_nonneg (div_nonneg (hμ_nonneg 0) zero_le_two) (sq_nonneg _)
  have hfinal_le : (1 / (2 * η n)) * ‖u‖ ^ 2 ≤ (2 / η n) * ‖u‖ ^ 2 := by
    have hηn := hη_pos n
    have hc : 1 / (2 * η n) ≤ 2 / η n := by
      rw [div_le_div_iff₀ (by positivity) hηn]
      linarith
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hsum_g : ∑ t ∈ Finset.range n, (η t / 2) * ‖gTilde t‖ ^ 2 =
      (1 / 2) * ∑ t ∈ Finset.range n, η t * ‖gTilde t‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

end ExplicitOGD

/-! ### Exact trajectory equivalence between Exponentiated O2NC + OGD and SGDM
(`\eqref{eq:sgdm-1}`) -/

section SGDMEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit OGD action recursion `Δ_0 = 0`,
`Δ_{t+1} = ogdExplicitUpdate (ηSeq t) (ηSeq (t + 1)) (μSeq (t + 1)) (Δ t) (gTilde t)`. -/
def ogdExplicitActionSeq (ηSeq μSeq : ℕ → ℝ) (gTilde : ℕ → E) : ℕ → E
  | 0 => 0
  | t + 1 =>
      ogdExplicitUpdate (ηSeq t) (ηSeq (t + 1)) (μSeq (t + 1))
        (ogdExplicitActionSeq ηSeq μSeq gTilde t) (gTilde t)

@[simp]
theorem ogdExplicitActionSeq_zero (ηSeq μSeq : ℕ → ℝ) (gTilde : ℕ → E) :
    ogdExplicitActionSeq ηSeq μSeq gTilde 0 = 0 := by
  simp [ogdExplicitActionSeq]

@[simp]
theorem ogdExplicitActionSeq_succ (ηSeq μSeq : ℕ → ℝ) (gTilde : ℕ → E) (t : ℕ) :
    ogdExplicitActionSeq ηSeq μSeq gTilde (t + 1) =
      ogdExplicitUpdate (ηSeq t) (ηSeq (t + 1)) (μSeq (t + 1))
        (ogdExplicitActionSeq ηSeq μSeq gTilde t) (gTilde t) := by
  simp [ogdExplicitActionSeq]

/-- Congruence of `ogdExplicitActionSeq` when `gTilde` agrees strictly before round `t`. -/
theorem ogdExplicitActionSeq_congr_lt (ηSeq μSeq : ℕ → ℝ) {g₁ g₂ : ℕ → E} {t : ℕ}
    (h : ∀ k < t, g₁ k = g₂ k) :
    ogdExplicitActionSeq ηSeq μSeq g₁ t = ogdExplicitActionSeq ηSeq μSeq g₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [ogdExplicitActionSeq_succ]
      rw [ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h t (Nat.lt_succ_self t)]

/-- OCO subroutine running `ogdExplicitUpdate` on exponentiated gradients
`g̃_k = β ^ (-(k + 1 : ℤ)) • g_k` (`\eqref{eq:ogd-explicit}`, `sgdm.tex:51`). -/
def ogdExplicitOCOStep (β : ℝ) (ηSeq μSeq : ℕ → ℝ) (t : ℕ) (hist : Fin t → E) : E :=
  ogdExplicitActionSeq ηSeq μSeq
    (fun k ↦ if hk : k < t then β ^ (-(k + 1 : ℤ)) • hist ⟨k, hk⟩ else 0) t

theorem ogdExplicitOCOStep_def (β : ℝ) (ηSeq μSeq : ℕ → ℝ) (t : ℕ) (hist : Fin t → E) :
    ogdExplicitOCOStep β ηSeq μSeq t hist =
      ogdExplicitActionSeq ηSeq μSeq
        (fun k ↦ if hk : k < t then β ^ (-(k + 1 : ℤ)) • hist ⟨k, hk⟩ else 0) t := by
  rfl

/-- Along any Exponentiated O2NC trajectory, `expO2NCAction` under `ogdExplicitOCOStep` agrees
with `ogdExplicitActionSeq` fed the exponentiated stochastic gradients `expO2NCGrad`. -/
theorem expO2NCAction_ogdExplicitOCOStep_eq {Z : Type*}
    (β : ℝ) (ηSeq μSeq : ℕ → ℝ) (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z)
    (t : ℕ) :
    expO2NCAction (ogdExplicitOCOStep β ηSeq μSeq) gradEst x₀ s z t =
      ogdExplicitActionSeq ηSeq μSeq
        (fun k ↦ β ^ (-(k + 1 : ℤ)) •
          expO2NCGrad (ogdExplicitOCOStep β ηSeq μSeq) gradEst x₀ s z k) t := by
  rw [expO2NCAction_def]
  dsimp only [ogdExplicitOCOStep]
  refine ogdExplicitActionSeq_congr_lt ηSeq μSeq fun k hk ↦ ?_
  rw [dite_eq_left hk, expO2NCTrace_snd_apply]

/-- Closed-form algebraic relation between `ogdExplicitActionSeq` under geometric schedules
`ηSeq t = β ^ (t + 1) * η`, `μSeq t = β ^ (-(t + 1 : ℤ)) * μ` and `sgdmExpMomentum`:
`Δ_t = -((β * η) / (η * μ + (1 - β))) • m_t`. -/
theorem ogdExplicitActionSeq_eq_neg_smul_sgdmExpMomentum
    {β η μ : ℝ} (hβ0 : β ≠ 0) (hη0 : η ≠ 0) (h1 : η * μ + (1 - β) ≠ 0) (h2 : 1 + η * μ ≠ 0)
    (g : ℕ → E) (t : ℕ) :
    let ηSeq : ℕ → ℝ := fun k ↦ β ^ (k + 1) * η
    let μSeq : ℕ → ℝ := fun k ↦ β ^ (-(k + 1 : ℤ)) * μ
    ogdExplicitActionSeq ηSeq μSeq (fun k ↦ β ^ (-(k + 1 : ℤ)) • g k) t =
      -((β * η) / (η * μ + (1 - β))) • sgdmExpMomentum β η μ g t := by
  intro ηSeq μSeq
  induction t with
  | zero =>
      simp [ogdExplicitActionSeq_zero, sgdmExpMomentum_zero]
  | succ t ih =>
      rw [ogdExplicitActionSeq_succ, sgdmExpMomentum_succ, ih, ogdExplicitUpdate_def]
      have hpow_ne : β ^ (t + 1) ≠ 0 := pow_ne_zero _ hβ0
      have hpow2_ne : β ^ (t + 2) ≠ 0 := pow_ne_zero _ hβ0
      have hzp1 : β ^ (-(t + 1 : ℤ)) = (β ^ (t + 1))⁻¹ := by
        rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast]
      have hzp2 : β ^ (-((t + 1 : ℕ) + 1 : ℤ)) = (β ^ (t + 2))⁻¹ := by
        have heq : (-((t + 1 : ℕ) + 1 : ℤ)) = -((t + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [heq, zpow_neg, zpow_natCast]
      have hdenom :
          (1 + ηSeq t * μSeq (t + 1) + ηSeq t * (1 / ηSeq (t + 1) - 1 / ηSeq t))⁻¹ =
            β / (1 + η * μ) := by
        dsimp only [ηSeq, μSeq]
        rw [hzp2, pow_succ β (t + 1)]
        field_simp [hpow_ne, hβ0, hη0, h2]
        have hden : β + η * μ + (1 - β) = 1 + η * μ := by ring
        rw [hden, div_self h2]
      have hg_cancel : ηSeq t • (β ^ (-(t + 1 : ℤ)) • g t) = η • g t := by
        dsimp only [ηSeq]
        rw [smul_smul, hzp1]
        have hc : β ^ (t + 1) * η * (β ^ (t + 1))⁻¹ = η := by
          field_simp [hpow_ne]
        rw [hc]
      rw [hdenom, hg_cancel, smul_sub, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
      have hc1 : (β / (1 + η * μ)) * -((β * η) / (η * μ + (1 - β))) =
          -((β * η) / (η * μ + (1 - β))) * (β / (1 + η * μ)) := by ring
      have hc2 : (β / (1 + η * μ)) * η =
          ((β * η) / (η * μ + (1 - β))) * ((1 - β + η * μ) / (1 + η * μ)) := by
        field_simp [h1, h2]
        ring
      rw [hc1, hc2]
      module

/-- **SGDM equivalence (`\eqref{eq:sgdm-1}`, `sgdm.tex:71-86`):**
When `0 < β < 1`, `α = 1 - β`, `0 < η`, `0 ≤ μ`, `ηSeq t = β ^ (t + 1) * η`,
`μSeq t = β ^ (-(t + 1 : ℤ)) * μ`, and `ocoStep = ogdExplicitOCOStep β ηSeq μSeq`, the OCO
actions satisfy `Δ_t = -((β * η) / (η * μ + α)) • m_t` (`Δ_0 = 0`, so `x_1 = x_0`) and the
shifted iterates `x_{t+1}` coincide identically with
`sgdmExpIterate β η μ x₀ (fun k ↦ s (k + 1)) g t` along the realized stochastic gradient
sequence `g t = expO2NCGrad ... t`. -/
theorem sgdmExpIterate_eq_expO2NCIterate {Z : Type*}
    {β η μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η) (hμ : 0 ≤ μ)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) :
    let α : ℝ := 1 - β
    let ηSeq : ℕ → ℝ := fun k ↦ β ^ (k + 1) * η
    let μSeq : ℕ → ℝ := fun k ↦ β ^ (-(k + 1 : ℤ)) * μ
    let ocoStep := ogdExplicitOCOStep β ηSeq μSeq
    let g : ℕ → E := expO2NCGrad ocoStep gradEst x₀ s z
    (∀ t : ℕ, expO2NCAction ocoStep gradEst x₀ s z t =
      -((β * η) / (η * μ + α)) • sgdmExpMomentum β η μ g t) ∧
    (∀ t : ℕ, expO2NCIterate ocoStep gradEst x₀ s z (t + 1) =
      sgdmExpIterate β η μ x₀ (fun k ↦ s (k + 1)) g t) := by
  intro α ηSeq μSeq ocoStep g
  have hα : 0 < α := sub_pos.mpr hβ1
  have h1μ : 1 + η * μ ≠ 0 := by positivity
  have hden1 : η * μ + (1 - β) ≠ 0 := by
    have : 0 < η * μ + (1 - β) := add_pos_of_nonneg_of_pos (mul_nonneg hη.le hμ) hα
    exact this.ne'
  have hact : ∀ t : ℕ, expO2NCAction ocoStep gradEst x₀ s z t =
      -((β * η) / (η * μ + α)) • sgdmExpMomentum β η μ g t := by
    intro t
    dsimp only [α, ocoStep, g]
    rw [expO2NCAction_ogdExplicitOCOStep_eq]
    exact ogdExplicitActionSeq_eq_neg_smul_sgdmExpMomentum hβ0.ne' hη.ne' hden1 h1μ _ t
  refine ⟨hact, fun t ↦ ?_⟩
  induction t with
  | zero =>
      rw [expO2NCIterate_succ, expO2NCIterate_zero, hact 0, sgdmExpMomentum_zero,
        sgdmExpIterate_zero]
      simp
  | succ t ih =>
      rw [expO2NCIterate_succ, ih, sgdmExpIterate_succ, hact (t + 1)]
      dsimp only [α]
      module

/-- **Standalone SGDM trajectory equivalence (`\eqref{eq:sgdm-1}`, `sgdm.tex:71-86`):**
When `0 < β < 1`, `α = 1 - β`, `0 < η`, `0 ≤ μ`, `ηSeq k = β ^ (k + 1) * η`,
`μSeq k = β ^ (-(k + 1 : ℤ)) * μ`, and `ocoStep = ogdExplicitOCOStep β ηSeq μSeq`, the
Exponentiated O2NC iterates `x_{t+1}` and actions `Δ_t` coincide identically with the standalone
SGDM recursion `sgdmRandomIterate` and scaled momentum `-((β * η) / (η * μ + α)) • sgdmRandomMom`
evaluated on the shifted scaling schedule `fun k ↦ s (k + 1)`. -/
theorem sgdmRandomTrace_eq_expO2NCIterate {Z : Type*}
    {β η μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η) (hμ : 0 ≤ μ)
    (gradEst : E → Z → E) (x₀ : E) (s : ℕ → ℝ) (z : ℕ → Z) :
    let α : ℝ := 1 - β
    let ηSeq : ℕ → ℝ := fun k ↦ β ^ (k + 1) * η
    let μSeq : ℕ → ℝ := fun k ↦ β ^ (-(k + 1 : ℤ)) * μ
    let ocoStep := ogdExplicitOCOStep β ηSeq μSeq
    (∀ t : ℕ, expO2NCIterate ocoStep gradEst x₀ s z (t + 1) =
      sgdmRandomIterate β η μ gradEst x₀ (fun k ↦ s (k + 1)) z t) ∧
    (∀ t : ℕ, expO2NCAction ocoStep gradEst x₀ s z t =
      -((β * η) / (η * μ + α)) •
        sgdmRandomMom β η μ gradEst x₀ (fun k ↦ s (k + 1)) z t) := by
  intro α ηSeq μSeq ocoStep
  obtain ⟨hact, hit⟩ := sgdmExpIterate_eq_expO2NCIterate hβ0 hβ1 hη hμ gradEst x₀ s z
  set g : ℕ → E := expO2NCGrad ocoStep gradEst x₀ s z
  have hrec : ∀ t : ℕ,
      sgdmExpMomentum β η μ g t =
        sgdmRandomMom β η μ gradEst x₀ (fun k ↦ s (k + 1)) z t ∧
      sgdmExpIterate β η μ x₀ (fun k ↦ s (k + 1)) g t =
        sgdmRandomIterate β η μ gradEst x₀ (fun k ↦ s (k + 1)) z t := by
    intro t
    induction t with
    | zero =>
        simp [sgdmExpMomentum_zero, sgdmRandomMom_zero, sgdmExpIterate_zero,
          sgdmRandomIterate_zero]
    | succ t ih =>
        have hg_eq : g t =
            gradEst (sgdmRandomIterate β η μ gradEst x₀ (fun k ↦ s (k + 1)) z t) (z t) := by
          dsimp only [g]
          rw [expO2NCGrad_def, hit t, ih.2]
        have hmom : sgdmExpMomentum β η μ g (t + 1) =
            sgdmRandomMom β η μ gradEst x₀ (fun k ↦ s (k + 1)) z (t + 1) := by
          rw [sgdmExpMomentum_succ, sgdmRandomMom_succ, ih.1, hg_eq]
        have hiter : sgdmExpIterate β η μ x₀ (fun k ↦ s (k + 1)) g (t + 1) =
            sgdmRandomIterate β η μ gradEst x₀ (fun k ↦ s (k + 1)) z (t + 1) := by
          rw [sgdmExpIterate_succ, sgdmRandomIterate_succ, ih.2, hmom]
        exact ⟨hmom, hiter⟩
  exact ⟨fun t ↦ (hit t).trans (hrec t).2, fun t ↦ by rw [hact t, (hrec t).1]⟩

end SGDMEquivalence

/-- Unconditional non-degenerate joint-hypothesis witness for composite OMD (`omd_one_step_le`),
implicit OGD (`ogdImplicit_regret_le`), and explicit OGD (`ogdExplicit_regret_le`). -/
theorem omd_ogd_witness :
    ∃ (ηSeq μSeq : ℕ → ℝ)
      (gTilde ΔImp ΔExp : ℕ → EuclideanSpace ℝ (Fin 1))
      (u : EuclideanSpace ℝ (Fin 1))
      (ψ φ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradΨ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      (∀ t : ℕ, 0 < ηSeq t ∧ ηSeq (t + 1) < ηSeq t) ∧
      (∀ t : ℕ, 0 < μSeq t) ∧
      (∀ t : ℕ, gTilde t ≠ 0) ∧
      u ≠ 0 ∧
      ConvexOn ℝ Set.univ φ ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt ψ (innerSL ℝ (gradΨ x)) x) ∧
      IsMinOn (omdCompositeObjective (gTilde 0) (bregmanDivergence ψ) (ΔImp 0) φ)
        Set.univ (ΔImp 1) ∧
      ΔImp 0 = 0 ∧
      (∀ t : ℕ,
        ΔImp (t + 1) =
          ogdImplicitUpdate (ηSeq t) (ηSeq (t + 1)) (μSeq (t + 1)) (ΔImp t) (gTilde t)) ∧
      ΔExp 0 = 0 ∧
      (∀ t : ℕ,
        ΔExp (t + 1) =
          ogdExplicitUpdate (ηSeq t) (ηSeq (t + 1)) (μSeq (t + 1)) (ΔExp t) (gTilde t)) ∧
      ΔImp 1 ≠ 0 ∧
      ΔExp 1 ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have hnorm := congrArg norm h
    simp [he₀_norm] at hnorm
  let ηSeq : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) ^ (t + 1)
  let μSeq : ℕ → ℝ := fun _ ↦ 1
  let gTilde : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let u : EuclideanSpace ℝ (Fin 1) := e₀
  let ΔImp : ℕ → EuclideanSpace ℝ (Fin 1) :=
    Nat.rec 0 fun t prev ↦ ogdImplicitUpdate (ηSeq t) (ηSeq (t + 1)) (μSeq (t + 1)) prev (gTilde t)
  let ΔExp : ℕ → EuclideanSpace ℝ (Fin 1) := ogdExplicitActionSeq ηSeq μSeq gTilde
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (ηSeq 0)⁻¹ * ((1 / 2 : ℝ) * ‖w‖ ^ 2)
  let gradΨ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun w ↦ (ηSeq 0)⁻¹ • w
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦
    (μSeq 1 / 2) * ‖w‖ ^ 2 + (1 / ηSeq 1 - 1 / ηSeq 0) * ‖w‖ ^ 2
  have hη : ∀ t : ℕ, 0 < ηSeq t ∧ ηSeq (t + 1) < ηSeq t := fun t ↦ by
    refine ⟨by dsimp only [ηSeq]; positivity, ?_⟩
    dsimp only [ηSeq]
    rw [pow_succ]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (t + 1) := by positivity
    linarith
  have hμ : ∀ t : ℕ, 0 < μSeq t := fun _ ↦ zero_lt_one
  have hconv_half :
      ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsc := (Optimization.strongConvexOn_half_norm_sq convex_univ).2 hx hy ha hb hab
    have hnn : 0 ≤ a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ 2) := by positivity
    simp only [smul_eq_mul] at hsc ⊢
    linarith
  have hconv_sq : ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) := by
    have h2 : (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) =
        fun w : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := by
      ext w; ring
    rw [h2]
    exact hconv_half.smul zero_le_two
  have hdiff_inv : 0 ≤ 1 / ηSeq 1 - 1 / ηSeq 0 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (hη 1).1 (hη 0).2.le)
  have hφ_conv : ConvexOn ℝ Set.univ φ :=
    (hconv_sq.smul (div_nonneg (hμ 1).le zero_le_two)).add (hconv_sq.smul hdiff_inv)
  have hψ_diff : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt ψ (innerSL ℝ (gradΨ x)) x := by
    intro x
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (ηSeq 0)⁻¹ * ((1 / 2 : ℝ) * ‖w‖ ^ 2))
        ((ηSeq 0)⁻¹ • innerSL ℝ x) x :=
      (hasFDerivAt_half_norm_sq x).const_mul (ηSeq 0)⁻¹
    have hsmul : (ηSeq 0)⁻¹ • innerSL ℝ x = innerSL ℝ ((ηSeq 0)⁻¹ • x) := by
      ext v
      simp [innerSL_apply_apply]
    rwa [hsmul] at h1
  have hbreg : ∀ x y : EuclideanSpace ℝ (Fin 1),
      bregmanDivergence ψ x y = (1 / (2 * ηSeq 0)) * ‖x - y‖ ^ 2 := fun x y ↦ by
    dsimp only [ψ]
    rw [bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]
    have hη0_ne : ηSeq 0 ≠ 0 := (hη 0).1.ne'
    field_simp [hη0_ne]
  have hobj_eq : omdCompositeObjective (gTilde 0) (bregmanDivergence ψ) (ΔImp 0) φ =
      ogdImplicitObjective (ηSeq 0) (ηSeq 1) (μSeq 1) (ΔImp 0) (gTilde 0) := by
    ext w
    rw [omdCompositeObjective_def, ogdImplicitObjective_def, hbreg]
    dsimp only [φ]
    ring
  have hmin : IsMinOn (omdCompositeObjective (gTilde 0) (bregmanDivergence ψ) (ΔImp 0) φ)
      Set.univ (ΔImp 1) := by
    rw [hobj_eq]
    exact (isMinOn_ogdImplicitObjective_step_iff (fun t ↦ (hη t).1) (fun t ↦ (hη t).2.le)
      (fun t ↦ (hμ t).le) ΔImp gTilde 0).2 rfl
  have hΔImp1 : ΔImp 1 ≠ 0 := by
    have hΔImp1_eq : ΔImp 1 = (-(1 / 7 : ℝ)) • e₀ := by
      change ogdImplicitUpdate (ηSeq 0) (ηSeq 1) (μSeq 1) 0 e₀ = (-(1 / 7 : ℝ)) • e₀
      rw [ogdImplicitUpdate_def]
      dsimp only [ηSeq, μSeq]
      norm_num
      rw [smul_smul]
      norm_num
    rw [hΔImp1_eq]
    exact smul_ne_zero (by norm_num) he₀_ne
  have hΔExp1 : ΔExp 1 ≠ 0 := by
    have hΔExp1_eq : ΔExp 1 = (-(1 / 5 : ℝ)) • e₀ := by
      dsimp only [ΔExp]
      rw [ogdExplicitActionSeq_succ, ogdExplicitActionSeq_zero, ogdExplicitUpdate_def]
      dsimp only [ηSeq, μSeq, gTilde]
      norm_num
      rw [smul_smul]
      norm_num
    rw [hΔExp1_eq]
    exact smul_ne_zero (by norm_num) he₀_ne
  refine ⟨ηSeq, μSeq, gTilde, ΔImp, ΔExp, u, ψ, φ, gradΨ, hη, hμ, fun _ ↦ he₀_ne, he₀_ne,
    hφ_conv, hψ_diff, hmin, rfl, fun _ ↦ rfl, ogdExplicitActionSeq_zero ηSeq μSeq gTilde,
    ogdExplicitActionSeq_succ ηSeq μSeq gTilde, hΔImp1, hΔExp1⟩

end Papers.arxiv_2405_09742

end

end
