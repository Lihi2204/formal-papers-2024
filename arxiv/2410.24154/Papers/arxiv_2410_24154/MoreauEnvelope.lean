/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Hassaan Hashmi,
   Dionysis Kalogerias, "Data-Driven Learning of Two-Stage Beamformers in Passive IRS-Assisted
   Systems with Inexact Oracles", arXiv:2410.24154 (v1), https://arxiv.org/abs/2410.24154.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2410_24154.ProblemSetup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Constrained Weakly Convex Moreau Envelope and Proximal Descent Inequalities

Formalizes the constrained Moreau envelope and proximal operator theory used in Section III
of Pougkakiotis, Hashmi, and Kalogerias (`arXiv:2410.24154v1`), specialized to the extended-real
objective `φ(θ) = -f(θ) + δ_Θ(θ)` on a closed convex set `Θ` in a real Hilbert space `E`:

1. **Constrained objective, Moreau envelope, and proximal map**: `constrainedNegObj`,
   `constrainedMoreauEnv`, and `constrainedProx` on `TauCeti.moreauEnvelope`,
   `TauCeti.proximalMap`, and `VariationalAnalysis.charIndicator`.
2. **Shifted-convex reduction**: when `f` is continuous and `ρ`-weakly concave on closed
   nonempty `Θ` (`NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f`) and `0 < ρbar` with `ρ < ρbar`,
   the quadratic shift `z ↦ φ(z) + (ρ / 2) ‖z‖ ^ 2` is proper, lower semicontinuous, and
   epigraphically convex, yielding `constrainedProx Θ f ρbar u ∈ Θ`, `constrainedMoreauEnv_eq`,
   `constrainedMoreauEnv_le`, and `le_constrainedMoreauEnv_of_isMaxOn`.
3. **Smoothness and Davis–Drusvyatskiy gradient formula**: `hasGradientAt_constrainedMoreauEnv`,
   `gradient_constrainedMoreauEnv`, `differentiable_constrainedMoreauEnv`, and
   `norm_sub_constrainedProx_sq_eq`.
4. **Weak-concavity gradient inequality and strong-convexity descent gap**:
   `weaklyConcaveOn_sub_le_of_hasFDerivWithinAt`, `weaklyConcaveOn_sub_le`,
   `constrainedMoreauEnv_add_sq_le`, `constrainedMoreauEnv_descent_gap_ge`, and
   `constrainedMoreauEnv_descent_gap_grad_ge`, together with `Optimization.metricProj`
   nonexpansiveness helpers `metricProj_constrainedProx` and
   `norm_constrainedProx_sub_metricProj_sq_le`.

## Main declarations

- `constrainedNegObj`, `constrainedMoreauEnv`, `constrainedProx`
- `constrainedProx_mem`, `constrainedMoreauEnv_eq`, `constrainedMoreauEnv_le`,
  `le_constrainedMoreauEnv_of_isMaxOn`
- `hasGradientAt_constrainedMoreauEnv`, `gradient_constrainedMoreauEnv`,
  `differentiable_constrainedMoreauEnv`, `norm_sub_constrainedProx_sq_eq`,
  `norm_gradient_constrainedMoreauEnv_sq_eq`
- `weaklyConcaveOn_sub_le`, `constrainedMoreauEnv_descent_gap_ge`,
  `constrainedMoreauEnv_descent_gap_grad_ge`, `norm_constrainedProx_sub_metricProj_sq_le`

## Source correspondence

- `iZoSGA_TWC.tex:345-350` (`Moreau Envelope`): `constrainedNegObj`, `constrainedMoreauEnv`,
  `constrainedProx`.
- `iZoSGA_TWC.tex:377-379`: `metricProj_constrainedProx`,
  `norm_constrainedProx_sub_metricProj_le`, `norm_constrainedProx_sub_metricProj_sq_le`.
- `iZoSGA_TWC.tex:402-405`: `weaklyConcaveOn_sub_le`.
- `iZoSGA_TWC.tex:407-413`: `constrainedMoreauEnv_descent_gap_ge`,
  `constrainedMoreauEnv_descent_gap_grad_ge`, `norm_sub_constrainedProx_sq_eq`.
- `iZoSGA_TWC.tex:435-436`: `le_constrainedMoreauEnv_of_isMaxOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_24154

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### 1. Constrained Objective, Moreau Envelope, and Proximal Operator -/

section Definitions

variable {E : Type*}

/-- Extended-real constrained minimization objective `θ ↦ -f θ + δ_Θ θ`. -/
noncomputable def constrainedNegObj (Θ : Set E) (f : E → ℝ) (θ : E) : EReal :=
  ((-f θ : ℝ) : EReal) + VariationalAnalysis.charIndicator Θ θ

/-- Definitional unfolding of `constrainedNegObj`. -/
theorem constrainedNegObj_def (Θ : Set E) (f : E → ℝ) :
    constrainedNegObj Θ f =
      fun θ ↦ ((-f θ : ℝ) : EReal) + VariationalAnalysis.charIndicator Θ θ := by
  ext θ; rw [constrainedNegObj]

/-- Pointwise evaluation formula for `constrainedNegObj`. -/
@[simp]
theorem constrainedNegObj_apply (Θ : Set E) (f : E → ℝ) (θ : E) :
    constrainedNegObj Θ f θ = ((-f θ : ℝ) : EReal) + VariationalAnalysis.charIndicator Θ θ := by
  rw [constrainedNegObj]

/-- On the constraint set `Θ`, `constrainedNegObj Θ f θ` equals `((-f θ : ℝ) : EReal)`. -/
theorem constrainedNegObj_of_mem {Θ : Set E} {f : E → ℝ} {θ : E} (hθ : θ ∈ Θ) :
    constrainedNegObj Θ f θ = ((-f θ : ℝ) : EReal) := by simp [hθ]

/-- Outside the constraint set `Θ`, `constrainedNegObj Θ f θ` equals `⊤`. -/
theorem constrainedNegObj_of_notMem {Θ : Set E} {f : E → ℝ} {θ : E} (hθ : θ ∉ Θ) :
    constrainedNegObj Θ f θ = ⊤ := by simp [hθ]

/-- `constrainedNegObj Θ f` never takes the value `⊥`. -/
theorem constrainedNegObj_ne_bot (Θ : Set E) (f : E → ℝ) (θ : E) :
    constrainedNegObj Θ f θ ≠ ⊥ := by
  by_cases hθ : θ ∈ Θ
  · rw [constrainedNegObj_of_mem hθ]; exact EReal.coe_ne_bot _
  · rw [constrainedNegObj_of_notMem hθ]; exact top_ne_bot

/-- `constrainedNegObj Θ f θ ≠ ⊤` holds if and only if `θ ∈ Θ`. -/
theorem constrainedNegObj_ne_top_iff {Θ : Set E} {f : E → ℝ} {θ : E} :
    constrainedNegObj Θ f θ ≠ ⊤ ↔ θ ∈ Θ := by
  by_cases hθ : θ ∈ Θ <;> simp [hθ]

/-- For nonempty `Θ`, `constrainedNegObj Θ f` is proper. -/
theorem isProper_constrainedNegObj {Θ : Set E} (hΘ : Θ.Nonempty) (f : E → ℝ) :
    TauCeti.IsProper (constrainedNegObj Θ f) :=
  TauCeti.isProper_iff.2 ⟨constrainedNegObj_ne_bot Θ f,
    let ⟨θ₀, hθ₀⟩ := hΘ; ⟨θ₀, constrainedNegObj_ne_top_iff.2 hθ₀⟩⟩

variable [NormedAddCommGroup E]

/-- Constrained Moreau envelope `φ^{1/ρbar}(u)` of `φ = -f + δ_Θ` with penalty parameter
`ρbar`. -/
noncomputable def constrainedMoreauEnv (Θ : Set E) (f : E → ℝ) (ρbar : ℝ) (u : E) : ℝ :=
  TauCeti.moreauEnvelope (constrainedNegObj Θ f) (Real.toNNReal ρbar⁻¹) u

/-- Definitional unfolding of `constrainedMoreauEnv`. -/
theorem constrainedMoreauEnv_def (Θ : Set E) (f : E → ℝ) (ρbar : ℝ) :
    constrainedMoreauEnv Θ f ρbar =
      fun u ↦ TauCeti.moreauEnvelope (constrainedNegObj Θ f) (Real.toNNReal ρbar⁻¹) u := by
  ext u; rw [constrainedMoreauEnv]

/-- Pointwise evaluation formula for `constrainedMoreauEnv`. -/
@[simp]
theorem constrainedMoreauEnv_apply (Θ : Set E) (f : E → ℝ) (ρbar : ℝ) (u : E) :
    constrainedMoreauEnv Θ f ρbar u =
      TauCeti.moreauEnvelope (constrainedNegObj Θ f) (Real.toNNReal ρbar⁻¹) u := by
  rw [constrainedMoreauEnv]

/-- Constrained proximal operator `prox_{(1/ρbar) φ}(u)` of `φ = -f + δ_Θ`. -/
noncomputable def constrainedProx (Θ : Set E) (f : E → ℝ) (ρbar : ℝ) (u : E) : E :=
  TauCeti.proximalMap (constrainedNegObj Θ f) (Real.toNNReal ρbar⁻¹) u

/-- Definitional unfolding of `constrainedProx`. -/
theorem constrainedProx_def (Θ : Set E) (f : E → ℝ) (ρbar : ℝ) :
    constrainedProx Θ f ρbar =
      fun u ↦ TauCeti.proximalMap (constrainedNegObj Θ f) (Real.toNNReal ρbar⁻¹) u := by
  ext u; rw [constrainedProx]

/-- Pointwise evaluation formula for `constrainedProx`. -/
@[simp]
theorem constrainedProx_apply (Θ : Set E) (f : E → ℝ) (ρbar : ℝ) (u : E) :
    constrainedProx Θ f ρbar u =
      TauCeti.proximalMap (constrainedNegObj Θ f) (Real.toNNReal ρbar⁻¹) u := by
  rw [constrainedProx]

end Definitions

/-! ### 2. Shifted-Convex Reduction and Moreau Envelope Properties -/

section ShiftedConvexReduction

private noncomputable def shiftedNegObj {E : Type*} [NormedAddCommGroup E]
    (Θ : Set E) (f : E → ℝ) (ρ : ℝ) (z : E) : EReal :=
  constrainedNegObj Θ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)

private lemma shiftedNegObj_of_mem {E : Type*} [NormedAddCommGroup E]
    {Θ : Set E} {f : E → ℝ} {ρ : ℝ} {z : E} (hz : z ∈ Θ) :
    shiftedNegObj Θ f ρ z = ((-f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  simp only [shiftedNegObj, constrainedNegObj_of_mem hz, ← EReal.coe_add]

private lemma shiftedNegObj_of_notMem {E : Type*} [NormedAddCommGroup E]
    {Θ : Set E} {f : E → ℝ} {ρ : ℝ} {z : E} (hz : z ∉ Θ) :
    shiftedNegObj Θ f ρ z = ⊤ := by
  simp only [shiftedNegObj, constrainedNegObj_of_notMem hz, EReal.top_add_coe]

private lemma shiftedNegObj_ne_bot {E : Type*} [NormedAddCommGroup E]
    (Θ : Set E) (f : E → ℝ) (ρ : ℝ) (z : E) : shiftedNegObj Θ f ρ z ≠ ⊥ := by
  by_cases hz : z ∈ Θ
  · rw [shiftedNegObj_of_mem hz]; exact EReal.coe_ne_bot _
  · rw [shiftedNegObj_of_notMem hz]; exact top_ne_bot

private lemma shiftedNegObj_ne_top_iff {E : Type*} [NormedAddCommGroup E]
    {Θ : Set E} {f : E → ℝ} {ρ : ℝ} {z : E} :
    shiftedNegObj Θ f ρ z ≠ ⊤ ↔ z ∈ Θ := by
  by_cases hz : z ∈ Θ
  · rw [shiftedNegObj_of_mem hz]; exact iff_of_true (EReal.coe_ne_top _) hz
  · rw [shiftedNegObj_of_notMem hz]; simp [hz]

private lemma shifted_constrained_data {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Θ : Set E} (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    {f : E → ℝ} (hfc : ContinuousOn f Θ) {ρ : ℝ}
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f) :
    TauCeti.IsProper (shiftedNegObj Θ f ρ) ∧
      Convex ℝ {p : E × ℝ | shiftedNegObj Θ f ρ p.1 ≤ p.2} ∧
      LowerSemicontinuous (shiftedNegObj Θ f ρ) := by
  have hconv_on := NonsmoothOptimization.isWeaklyConcaveOn_iff.1 hfwc
  refine ⟨TauCeti.isProper_iff.2 ⟨shiftedNegObj_ne_bot Θ f ρ, let ⟨z₀, hz₀⟩ := hΘ_ne
      ⟨z₀, shiftedNegObj_ne_top_iff.2 hz₀⟩⟩, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    have hp₁_mem : p₁.1 ∈ Θ := shiftedNegObj_ne_top_iff.1 fun htop ↦ by
      rw [htop, top_le_iff] at hp₁; exact EReal.coe_ne_top p₁.2 hp₁
    have hp₂_mem : p₂.1 ∈ Θ := shiftedNegObj_ne_top_iff.1 fun htop ↦ by
      rw [htop, top_le_iff] at hp₂; exact EReal.coe_ne_top p₂.2 hp₂
    rw [shiftedNegObj_of_mem hp₁_mem, EReal.coe_le_coe_iff] at hp₁
    rw [shiftedNegObj_of_mem hp₂_mem, EReal.coe_le_coe_iff] at hp₂
    rw [shiftedNegObj_of_mem (hconv_on.1 hp₁_mem hp₂_mem ha hb hab), EReal.coe_le_coe_iff]
    have hc := hconv_on.2 hp₁_mem hp₂_mem ha hb hab
    simp only [smul_eq_mul] at hc
    nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases eq_or_ne y ⊥ with rfl | hy_bot
    · rw [show shiftedNegObj Θ f ρ ⁻¹' Set.Iic ⊥ = ∅ by
        ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        exact fun hle ↦ shiftedNegObj_ne_bot Θ f ρ z (le_bot_iff.1 hle)]
      exact isClosed_empty
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · rw [show shiftedNegObj Θ f ρ ⁻¹' Set.Iic ⊤ = Set.univ by ext z; simp]; exact isClosed_univ
    lift y to ℝ using ⟨hy_top, hy_bot⟩
    have hpre : shiftedNegObj Θ f ρ ⁻¹' Set.Iic (y : EReal) =
        Θ ∩ (fun z : E ↦ -f z + (ρ / 2) * ‖z‖ ^ 2) ⁻¹' Set.Iic y := by
      ext z; by_cases hz : z ∈ Θ
      · simp only [mem_preimage, mem_Iic, mem_inter_iff, hz, true_and]
        rw [shiftedNegObj_of_mem hz, EReal.coe_le_coe_iff]
      · simp [shiftedNegObj_of_notMem hz, hz]
    rw [hpre]
    exact (hfc.neg.add (continuousOn_const.mul
      (continuous_norm.continuousOn.pow 2))).preimage_isClosed_of_isClosed hΘ_closed isClosed_Iic

private lemma penalized_eq_shifted_constrained {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Θ : Set E) (f : E → ℝ) {ρ : ℝ} {γ : ℝ≥0}
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (u z : E) :
    constrainedNegObj Θ f z + (edist u z ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞) =
      (shiftedNegObj Θ f ρ z +
        (edist ((1 - ρ * (γ : ℝ))⁻¹ • u) z ^ 2 /
          (2 * ((Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ))) : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞)) -
        ((ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖u‖ ^ 2 : ℝ) : EReal) := by
  by_cases hz : z ∈ Θ
  · have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
    set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))
    have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hγ' hργ)
    have hσ_coe : (σ : ℝ) = (γ : ℝ) / (1 - ρ * (γ : ℝ)) :=
      Real.coe_toNNReal _ (div_pos hγ' hργ).le
    set u' : E := (1 - ρ * (γ : ℝ))⁻¹ • u
    rw [constrainedNegObj_of_mem hz, shiftedNegObj_of_mem hz,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, dist_eq_norm, dist_eq_norm,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    have hsum_eq : -(ρ / 2) + (2 * (γ : ℝ))⁻¹ = (1 - ρ * (γ : ℝ)) / (2 * γ) := by
      field_simp; ring
    have hcs := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (a := -(ρ / 2)) (b := (2 * (γ : ℝ))⁻¹)
      (hsum_eq ▸ div_ne_zero hργ.ne' (by positivity)) u z
    rw [show (2 * (γ : ℝ))⁻¹ / (-(ρ / 2) + (2 * (γ : ℝ))⁻¹) = (1 - ρ * (γ : ℝ))⁻¹ by
        field_simp; ring,
      show -(ρ / 2) * (2 * (γ : ℝ))⁻¹ / (-(ρ / 2) + (2 * (γ : ℝ))⁻¹) =
        -(ρ / (2 * (1 - ρ * (γ : ℝ)))) by rw [hsum_eq]; field_simp,
      show -(ρ / 2) + (2 * (γ : ℝ))⁻¹ = (2 * (σ : ℝ))⁻¹ by rw [hσ_coe]; field_simp; ring,
      norm_sub_rev z u'] at hcs
    linarith [show (2 * (σ : ℝ))⁻¹ * ‖u' - z‖ ^ 2 = ‖u' - z‖ ^ 2 / (2 * (σ : ℝ)) by ring,
      show (2 * (γ : ℝ))⁻¹ * ‖u - z‖ ^ 2 = ‖u - z‖ ^ 2 / (2 * (γ : ℝ)) by ring]
  · rw [constrainedNegObj_of_notMem hz, shiftedNegObj_of_notMem hz,
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _), EReal.top_sub_coe]

private lemma moreauYosida_constrainedNegObj_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Θ : Set E) (f : E → ℝ) {ρ : ℝ} {γ : ℝ≥0}
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (u : E) :
    TauCeti.moreauYosida (constrainedNegObj Θ f) γ u =
      TauCeti.moreauYosida (shiftedNegObj Θ f ρ)
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • u) -
        ((ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖u‖ ^ 2 : ℝ) : EReal) := by
  set ψ : E → EReal := shiftedNegObj Θ f ρ
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))
  set u' : E := (1 - ρ * (γ : ℝ))⁻¹ • u
  set c : ℝ := ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖u‖ ^ 2
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf]
  refine le_antisymm ?_ (le_iInf fun z ↦ by
    rw [penalized_eq_shifted_constrained Θ f hγ hργ u z]
    exact EReal.sub_le_sub
      (iInf_le (fun w : E ↦ ψ w + (edist u' w ^ 2 / (2 * (σ : ℝ≥0∞)) : ℝ≥0∞)) z) le_rfl)
  have hle_iInf : (⨅ w : E, constrainedNegObj Θ f w +
      (edist u w ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞)) + (c : EReal) ≤
      ⨅ w : E, ψ w + (edist u' w ^ 2 / (2 * (σ : ℝ≥0∞)) : ℝ≥0∞) := le_iInf fun z ↦ by
    have hle := iInf_le
      (fun w : E ↦ constrainedNegObj Θ f w + (edist u w ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞)) z
    rw [penalized_eq_shifted_constrained Θ f hγ hργ u z] at hle
    exact (add_le_add_left hle (c : EReal)).trans_eq EReal.sub_add_cancel
  have hsub := EReal.sub_le_sub hle_iInf (le_refl (c : EReal))
  rwa [show ∀ a : EReal, a + (c : EReal) - (c : EReal) = a from fun a ↦ by
    rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,
      EReal.coe_zero, add_zero]] at hsub

private lemma moreauYosidaResolvent_constrainedNegObj_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Θ : Set E) (f : E → ℝ) {ρ : ℝ} {γ : ℝ≥0}
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (u : E) :
    TauCeti.moreauYosidaResolvent (constrainedNegObj Θ f) γ u =
      TauCeti.moreauYosidaResolvent (shiftedNegObj Θ f ρ)
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • u) := by
  ext p
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [penalized_eq_shifted_constrained Θ f hγ hργ u p,
    penalized_eq_shifted_constrained Θ f hγ hργ u z]
  set c : ℝ := ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖u‖ ^ 2
  exact ⟨fun h ↦ by
      have h' := add_le_add_left h (c : EReal)
      rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at h',
    fun h ↦ EReal.sub_le_sub h le_rfl⟩

private lemma shifted_step_pos {ρ ρbar : ℝ} (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) :
    0 < Real.toNNReal ρbar⁻¹ ∧ 0 < 1 - ρ * ((Real.toNNReal ρbar⁻¹ : ℝ≥0) : ℝ) ∧
      0 < Real.toNNReal (((Real.toNNReal ρbar⁻¹ : ℝ≥0) : ℝ) /
        (1 - ρ * ((Real.toNNReal ρbar⁻¹ : ℝ≥0) : ℝ))) := by
  have hγ : 0 < Real.toNNReal ρbar⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hρbar_pos)
  have hργ : 0 < 1 - ρ * ((Real.toNNReal ρbar⁻¹ : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ (inv_pos.2 hρbar_pos).le,
      show 1 - ρ * ρbar⁻¹ = (ρbar - ρ) / ρbar by field_simp [hρbar_pos.ne']]
    exact div_pos (sub_pos.2 hρ_lt) hρbar_pos
  exact ⟨hγ, hργ, Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hργ)⟩

section HilbertConstrainedMoreau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Θ : Set E} {f : E → ℝ} {ρ ρbar : ℝ}

private lemma constrainedMoreauEnv_eq_shifted (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) :
    let γ : ℝ≥0 := Real.toNNReal ρbar⁻¹
    let α : ℝ := 1 - ρ * (γ : ℝ)
    let σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / α)
    constrainedMoreauEnv Θ f ρbar u =
      TauCeti.moreauEnvelope (shiftedNegObj Θ f ρ) σ (α⁻¹ • u) -
        ρ / (2 * α) * ‖u‖ ^ 2 := by
  obtain ⟨hγ, hργ, hσ⟩ := shifted_step_pos hρbar_pos hρ_lt
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_constrained_data hΘ_ne hΘ_closed hfc hfwc
  rw [constrainedMoreauEnv_apply, TauCeti.moreauEnvelope_def,
    moreauYosida_constrainedNegObj_eq Θ f hγ hργ u,
    ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hψ_prop hψ_conv hψ_lsc hσ _,
    ← EReal.coe_sub, EReal.toReal_coe]

private lemma constrainedProx_eq_shifted (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) :
    let γ : ℝ≥0 := Real.toNNReal ρbar⁻¹
    let α : ℝ := 1 - ρ * (γ : ℝ)
    let σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / α)
    constrainedProx Θ f ρbar u = TauCeti.proximalMap (shiftedNegObj Θ f ρ) σ (α⁻¹ • u) := by
  intro γ α σ
  obtain ⟨hγ, hργ, hσ⟩ := shifted_step_pos hρbar_pos hρ_lt
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_constrained_data hΘ_ne hΘ_closed hfc hfwc
  have hres := moreauYosidaResolvent_constrainedNegObj_eq Θ f hγ hργ u
  have huniq := TauCeti.existsUnique_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc hσ (α⁻¹ • u)
  have hp1 : constrainedProx Θ f ρbar u ∈
      TauCeti.moreauYosidaResolvent (shiftedNegObj Θ f ρ) σ (α⁻¹ • u) := by
    rw [← hres, constrainedProx_apply]
    exact TauCeti.proximalMap_mem_of_nonempty (hres.symm ▸ huniq.exists)
  exact huniq.unique hp1
    (TauCeti.proximalMap_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc hσ (α⁻¹ • u))

private lemma constrainedProx_mem_resolvent (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) :
    constrainedProx Θ f ρbar u ∈
      TauCeti.moreauYosidaResolvent (constrainedNegObj Θ f) (Real.toNNReal ρbar⁻¹) u := by
  obtain ⟨hγ, hργ, hσ⟩ := shifted_step_pos hρbar_pos hρ_lt
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_constrained_data hΘ_ne hΘ_closed hfc hfwc
  rw [moreauYosidaResolvent_constrainedNegObj_eq Θ f hγ hργ u,
    constrainedProx_eq_shifted hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u]
  exact TauCeti.proximalMap_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc hσ _

/-- The constrained proximal point `constrainedProx Θ f ρbar u` always lies in `Θ`. -/
theorem constrainedProx_mem (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) :
    constrainedProx Θ f ρbar u ∈ Θ :=
  constrainedNegObj_ne_top_iff.1 <| TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent
    (constrainedProx_mem_resolvent hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u)
    (TauCeti.moreauYosida_ne_top_of_isProper (isProper_constrainedNegObj hΘ_ne f)
      (Real.toNNReal_pos.2 (inv_pos.2 hρbar_pos)) u)

/-- Attainment identity for the constrained Moreau envelope:
`φ^{1/ρbar}(u) = -f (prox u) + (ρbar / 2) * ‖u - prox u‖ ^ 2`. -/
theorem constrainedMoreauEnv_eq (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) :
    constrainedMoreauEnv Θ f ρbar u =
      -f (constrainedProx Θ f ρbar u) +
        (ρbar / 2) * ‖u - constrainedProx Θ f ρbar u‖ ^ 2 := by
  set γ : ℝ≥0 := Real.toNNReal ρbar⁻¹
  have hγ : 0 < γ := Real.toNNReal_pos.2 (inv_pos.2 hρbar_pos)
  have hγ_coe : (γ : ℝ) = ρbar⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hρbar_pos).le
  have hp_mem := constrainedProx_mem hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u
  have hp_eq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
    (constrainedProx_mem_resolvent hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u)).2
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm,
    constrainedNegObj_of_mem hp_mem, ← EReal.coe_add] at hp_eq
  rw [constrainedMoreauEnv_apply, TauCeti.moreauEnvelope_def, ← hp_eq, EReal.toReal_coe, hγ_coe]
  field_simp [hρbar_pos.ne']

/-- Strong-convexity quadratic growth inequality for the constrained proximal subproblem: for all
`u : E` and `z ∈ Θ`,
`φ^{1/ρbar}(u) + ((ρbar - ρ) / 2) * ‖z - prox u‖ ^ 2 ≤ -f z + (ρbar / 2) * ‖u - z‖ ^ 2`. -/
theorem constrainedMoreauEnv_add_sq_le (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) {z : E} (hz : z ∈ Θ) :
    constrainedMoreauEnv Θ f ρbar u +
        ((ρbar - ρ) / 2) * ‖z - constrainedProx Θ f ρbar u‖ ^ 2 ≤
      -f z + (ρbar / 2) * ‖u - z‖ ^ 2 := by
  set γ : ℝ≥0 := Real.toNNReal ρbar⁻¹
  set α : ℝ := 1 - ρ * (γ : ℝ)
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / α)
  obtain ⟨hγ, hργ, hσ⟩ := shifted_step_pos hρbar_pos hρ_lt
  have hγ_coe : (γ : ℝ) = ρbar⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hρbar_pos).le
  have hσ_coe : (σ : ℝ) = (γ : ℝ) / α :=
    Real.coe_toNNReal _ (div_pos (NNReal.coe_pos.2 hγ) hργ).le
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_constrained_data hΘ_ne hΘ_closed hfc hfwc
  have hgrowth := TauCeti.moreauEnvelope_add_div_le_toReal_add_div hψ_prop hψ_conv hψ_lsc hσ
    (α⁻¹ • u) (shiftedNegObj_ne_top_iff.2 hz)
  rw [← constrainedProx_eq_shifted hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u] at hgrowth
  have hpen := penalized_eq_shifted_constrained Θ f hγ hργ u z
  rw [constrainedNegObj_of_mem hz, shiftedNegObj_of_mem hz,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, dist_eq_norm, dist_eq_norm,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hpen
  rw [show (shiftedNegObj Θ f ρ z).toReal = -f z + (ρ / 2) * ‖z‖ ^ 2 by
    rw [shiftedNegObj_of_mem hz, EReal.toReal_coe]] at hgrowth
  have hcoef_σ : 1 / (2 * (σ : ℝ)) = (ρbar - ρ) / 2 := by
    rw [hσ_coe, show α = (ρbar - ρ) / ρbar by simp only [α, hγ_coe]; field_simp [hρbar_pos.ne'],
      hγ_coe]
    field_simp [hρbar_pos.ne', (sub_pos.2 hρ_lt).ne']
  have hcoef_γ : ‖u - z‖ ^ 2 / (2 * (γ : ℝ)) = (ρbar / 2) * ‖u - z‖ ^ 2 := by
    rw [hγ_coe]; field_simp [hρbar_pos.ne']
  have henv := constrainedMoreauEnv_eq_shifted hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u
  dsimp only at henv
  have h1 : ‖z - constrainedProx Θ f ρbar u‖ ^ 2 / (2 * (σ : ℝ)) =
      ((ρbar - ρ) / 2) * ‖z - constrainedProx Θ f ρbar u‖ ^ 2 := by rw [← hcoef_σ]; ring
  linarith

/-- Upper bound on the constrained Moreau envelope at any feasible point `θ ∈ Θ`:
`φ^{1/ρbar}(u) ≤ -f θ + (ρbar / 2) * ‖u - θ‖ ^ 2`. -/
theorem constrainedMoreauEnv_le (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) {θ : E} (hθ : θ ∈ Θ) :
    constrainedMoreauEnv Θ f ρbar u ≤ -f θ + (ρbar / 2) * ‖u - θ‖ ^ 2 := by
  have hq : 0 ≤ ((ρbar - ρ) / 2) * ‖θ - constrainedProx Θ f ρbar u‖ ^ 2 :=
    mul_nonneg (div_nonneg (sub_pos.2 hρ_lt).le two_pos.le) (sq_nonneg _)
  linarith [constrainedMoreauEnv_add_sq_le hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u hθ]

/-- Any global maximizer `θ_star` of `f` on `Θ` bounds the constrained Moreau envelope below:
`-f θ_star ≤ constrainedMoreauEnv Θ f ρbar u`. -/
theorem le_constrainedMoreauEnv_of_isMaxOn (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) {θ_star : E} (hmax : IsMaxOn f Θ θ_star)
    (u : E) :
    -f θ_star ≤ constrainedMoreauEnv Θ f ρbar u := by
  rw [constrainedMoreauEnv_eq hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u]
  have hp_le := isMaxOn_iff.1 hmax _
    (constrainedProx_mem hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u)
  linarith [show 0 ≤ (ρbar / 2) * ‖u - constrainedProx Θ f ρbar u‖ ^ 2 by positivity]

/-! ### 3. Differentiability and Gradient of the Constrained Moreau Envelope -/

private lemma hasStrictFDerivAt_mul_half_norm_sq_innerSL {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (c : ℝ) (u : F) :
    HasStrictFDerivAt (fun y : F ↦ (c / 2) * ‖y‖ ^ 2) (innerSL ℝ (c • u)) u := by
  convert (hasStrictFDerivAt_norm_sq u).const_mul (c / 2) using 1
  ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring

/-- **Davis–Drusvyatskiy gradient formula**: on a Hilbert space `E`,
`constrainedMoreauEnv Θ f ρbar` has Fréchet gradient `ρbar • (u - constrainedProx Θ f ρbar u)`
at every `u : E`. -/
theorem hasGradientAt_constrainedMoreauEnv (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) :
    HasGradientAt (constrainedMoreauEnv Θ f ρbar)
      (ρbar • (u - constrainedProx Θ f ρbar u)) u := by
  set γ : ℝ≥0 := Real.toNNReal ρbar⁻¹
  set α : ℝ := 1 - ρ * (γ : ℝ)
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / α)
  obtain ⟨hγ, hργ, hσ⟩ := shifted_step_pos hρbar_pos hρ_lt
  have hγ_coe : (γ : ℝ) = ρbar⁻¹ := Real.coe_toNNReal _ (inv_pos.2 hρbar_pos).le
  have hσ_coe : (σ : ℝ) = (γ : ℝ) / α :=
    Real.coe_toNNReal _ (div_pos (NNReal.coe_pos.2 hγ) hργ).le
  set ψ : E → EReal := shiftedNegObj Θ f ρ
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_constrained_data hΘ_ne hΘ_closed hfc hfwc
  have hcomp := (TauCeti.hasGradientAt_moreauEnvelope hψ_prop hψ_conv hψ_lsc hσ
    (α⁻¹ • u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul α⁻¹)
  have hquad : HasFDerivAt (fun y : E ↦ (ρ / (2 * α)) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((ρ / α) • u)) u := by
    rw [show (fun y : E ↦ (ρ / (2 * α)) * ‖y‖ ^ 2) = fun y : E ↦ ((ρ / α) / 2) * ‖y‖ ^ 2 by
      ext y; field_simp]
    convert (hasStrictFDerivAt_mul_half_norm_sq_innerSL (ρ / α) u).hasFDerivAt using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [show constrainedMoreauEnv Θ f ρbar =
      (TauCeti.moreauEnvelope ψ σ ∘ (α⁻¹ • ·)) - (fun y : E ↦ (ρ / (2 * α)) * ‖y‖ ^ 2) from
      funext fun y ↦ constrainedMoreauEnv_eq_shifted hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt y,
    hasGradientAt_iff_hasFDerivAt]
  convert hcomp.sub hquad using 1
  rw [constrainedProx_eq_shifted hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u]
  set p := TauCeti.proximalMap ψ σ (α⁻¹ • u)
  ext d
  simp only [sub_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left]
  have hα_val : α = (ρbar - ρ) / ρbar := by
    simp only [α, hγ_coe]; field_simp [hρbar_pos.ne']
  rw [hσ_coe, hγ_coe, hα_val]
  have hc1 : (ρbar⁻¹ / ((ρbar - ρ) / ρbar))⁻¹ * (((ρbar - ρ) / ρbar)⁻¹ * ((ρbar - ρ) / ρbar)⁻¹) -
      ρ / ((ρbar - ρ) / ρbar) = ρbar := by
    field_simp [hρbar_pos.ne', (sub_pos.2 hρ_lt).ne']
  have hc2 : (ρbar⁻¹ / ((ρbar - ρ) / ρbar))⁻¹ * ((ρbar - ρ) / ρbar)⁻¹ = ρbar := by
    field_simp [hρbar_pos.ne', (sub_pos.2 hρ_lt).ne']
  linear_combination -⟪u, d⟫ * hc1 + ⟪p, d⟫ * hc2

/-- Gradient formula
`∇ (constrainedMoreauEnv Θ f ρbar) u = ρbar • (u - constrainedProx Θ f ρbar u)`. -/
theorem gradient_constrainedMoreauEnv (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) :
    ∇ (constrainedMoreauEnv Θ f ρbar) u = ρbar • (u - constrainedProx Θ f ρbar u) :=
  (hasGradientAt_constrainedMoreauEnv hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u).gradient

/-- Global Fréchet differentiability of `constrainedMoreauEnv Θ f ρbar`. -/
theorem differentiable_constrainedMoreauEnv (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) :
    Differentiable ℝ (constrainedMoreauEnv Θ f ρbar) :=
  fun u ↦ (hasGradientAt_constrainedMoreauEnv
    hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u).differentiableAt

/-- Relation between the squared Moreau gradient norm and the squared proximal step:
`‖u - constrainedProx Θ f ρbar u‖ ^ 2 = ‖∇ (constrainedMoreauEnv Θ f ρbar) u‖ ^ 2 / ρbar ^ 2`. -/
theorem norm_sub_constrainedProx_sq_eq (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) :
    ‖u - constrainedProx Θ f ρbar u‖ ^ 2 =
      ‖∇ (constrainedMoreauEnv Θ f ρbar) u‖ ^ 2 / ρbar ^ 2 := by
  rw [gradient_constrainedMoreauEnv hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u,
    norm_smul, Real.norm_of_nonneg hρbar_pos.le, mul_pow]
  field_simp [hρbar_pos.ne']

/-- Squared gradient norm identity:
`‖∇ (constrainedMoreauEnv Θ f ρbar) u‖ ^ 2 = ρbar ^ 2 * ‖u - constrainedProx Θ f ρbar u‖ ^ 2`. -/
theorem norm_gradient_constrainedMoreauEnv_sq_eq (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) :
    ‖∇ (constrainedMoreauEnv Θ f ρbar) u‖ ^ 2 =
      ρbar ^ 2 * ‖u - constrainedProx Θ f ρbar u‖ ^ 2 := by
  rw [gradient_constrainedMoreauEnv hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u,
    norm_smul, Real.norm_of_nonneg hρbar_pos.le, mul_pow]

/-- Strong-convexity descent gap in proximal-step form: for `u ∈ Θ` and
`p = constrainedProx Θ f ρbar u`,
`(ρbar - ρ) * ‖u - p‖ ^ 2 ≤ f p - f u - (ρ / 2) * ‖u - p‖ ^ 2`. -/
theorem constrainedMoreauEnv_descent_gap_ge (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) {u : E} (hu : u ∈ Θ) :
    (ρbar - ρ) * ‖u - constrainedProx Θ f ρbar u‖ ^ 2 ≤
      f (constrainedProx Θ f ρbar u) - f u -
        (ρ / 2) * ‖u - constrainedProx Θ f ρbar u‖ ^ 2 := by
  have hgrowth := constrainedMoreauEnv_add_sq_le hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u hu
  rw [constrainedMoreauEnv_eq hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u, sub_self, norm_zero,
    zero_pow two_ne_zero, mul_zero, add_zero] at hgrowth
  linarith

/-- Strong-convexity descent gap in Moreau-gradient form: for `u ∈ Θ` and
`p = constrainedProx Θ f ρbar u`,
`((ρbar - ρ) / ρbar ^ 2) * ‖∇ (constrainedMoreauEnv Θ f ρbar) u‖ ^ 2 ≤
  f p - f u - (ρ / 2) * ‖u - p‖ ^ 2`. -/
theorem constrainedMoreauEnv_descent_gap_grad_ge (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) {u : E} (hu : u ∈ Θ) :
    ((ρbar - ρ) / ρbar ^ 2) * ‖∇ (constrainedMoreauEnv Θ f ρbar) u‖ ^ 2 ≤
      f (constrainedProx Θ f ρbar u) - f u -
        (ρ / 2) * ‖u - constrainedProx Θ f ρbar u‖ ^ 2 := by
  have hprox := constrainedMoreauEnv_descent_gap_ge hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt hu
  calc ((ρbar - ρ) / ρbar ^ 2) * ‖∇ (constrainedMoreauEnv Θ f ρbar) u‖ ^ 2
      = (ρbar - ρ) * (‖∇ (constrainedMoreauEnv Θ f ρbar) u‖ ^ 2 / ρbar ^ 2) := by ring
    _ = (ρbar - ρ) * ‖u - constrainedProx Θ f ρbar u‖ ^ 2 := by
        rw [norm_sub_constrainedProx_sq_eq hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u]
    _ ≤ f (constrainedProx Θ f ρbar u) - f u -
        (ρ / 2) * ‖u - constrainedProx Θ f ρbar u‖ ^ 2 := hprox

/-- Metric projection fixes the constrained proximal point `constrainedProx Θ f ρbar u`. -/
theorem metricProj_constrainedProx (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : E) :
    Optimization.metricProj Θ (constrainedProx Θ f ρbar u) = constrainedProx Θ f ρbar u :=
  Optimization.metricProj_eq_self
    (constrainedProx_mem hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u)

/-- Nonexpansiveness of `Optimization.metricProj Θ` relative to `constrainedProx Θ f ρbar u`. -/
theorem norm_constrainedProx_sub_metricProj_le (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u v : E) :
    ‖constrainedProx Θ f ρbar u - Optimization.metricProj Θ v‖ ≤
      ‖constrainedProx Θ f ρbar u - v‖ := by
  conv_lhs => rw [← metricProj_constrainedProx hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u]
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    (Optimization.lipschitzWith_one_metricProj Θ).dist_le_mul (constrainedProx Θ f ρbar u) v

/-- Squared nonexpansiveness of `Optimization.metricProj Θ` relative to
`constrainedProx Θ f ρbar u`. -/
theorem norm_constrainedProx_sub_metricProj_sq_le (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ)
    (hfc : ContinuousOn f Θ) (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u v : E) :
    ‖constrainedProx Θ f ρbar u - Optimization.metricProj Θ v‖ ^ 2 ≤
      ‖constrainedProx Θ f ρbar u - v‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    (norm_constrainedProx_sub_metricProj_le hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u v) 2

end HilbertConstrainedMoreau

end ShiftedConvexReduction

/-! ### 4. First-Order Weak-Concavity Inequality on `Θ` -/

section WeakConcavityGradient

/-- First-order quadratic upper bound for `ρ`-weakly concave functions differentiable within a
convex set `Θ`: for `u, v ∈ Θ` and a within-`Θ` gradient `g`,
`f v - f u ≤ ⟪g, v - u⟫ + (ρ / 2) * ‖u - v‖ ^ 2`. -/
theorem weaklyConcaveOn_sub_le_of_hasFDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ} {Θ : Set E} {f : E → ℝ}
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f) {u v g : E}
    (hu : u ∈ Θ) (hv : v ∈ Θ)
    (hg : HasFDerivWithinAt f (innerSL ℝ g) Θ u) :
    f v - f u ≤ ⟪g, v - u⟫ + (ρ / 2) * ‖u - v‖ ^ 2 := by
  have hconv := NonsmoothOptimization.isWeaklyConcaveOn_iff.1 hfwc
  let h : E → ℝ := fun z ↦ -f z + (ρ / 2) * ‖z‖ ^ 2
  let γ : ℝ → E := fun t ↦ u + t • (v - u)
  have hγ_eq (t : ℝ) : γ t = (1 - t) • u + t • v := by simp only [γ]; module
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) Θ := fun t ht ↦ by
    rw [hγ_eq]; exact hconv.1 hu hv (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : HasDerivWithinAt γ (v - u) (Icc (0 : ℝ) 1) 0 := by
    simpa [γ] using (((hasDerivAt_id (0 : ℝ)).smul_const (v - u)).const_add u).hasDerivWithinAt
  have hf_deriv : HasDerivWithinAt (f ∘ γ) ⟪g, v - u⟫ (Icc (0 : ℝ) 1) 0 := by
    have hg0 : HasFDerivWithinAt f (innerSL ℝ g) Θ (γ 0) := by
      rwa [show γ 0 = u by simp [γ]]
    simpa [innerSL_apply_apply] using hg0.comp_hasDerivWithinAt 0 hγ_deriv hmaps
  have hq_deriv : HasDerivWithinAt (fun t ↦ (ρ / 2) * ‖γ t‖ ^ 2)
      (ρ * ⟪u, v - u⟫) (Icc (0 : ℝ) 1) 0 := by
    have hq0 := ((hasStrictFDerivAt_mul_half_norm_sq_innerSL ρ
        (u + (0 : ℝ) • (v - u))).hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id (0 : ℝ)).smul_const (v - u)).const_add u))
    simpa [Function.comp_def, γ, innerSL_apply_apply, real_inner_smul_left] using
      hq0.hasDerivWithinAt
  have hh_deriv : HasDerivWithinAt (h ∘ γ) (-⟪g, v - u⟫ + ρ * ⟪u, v - u⟫) (Icc (0 : ℝ) 1) 0 :=
    hf_deriv.neg.add hq_deriv
  have htend_full := hasDerivWithinAt_iff_tendsto_slope.1 hh_deriv
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1 \ {0}] (0 : ℝ) :=
    nhdsWithin_le_of_mem <| mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦
      ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩
  have hmem_Ioo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have htend : Tendsto (fun t : ℝ ↦ (h (γ t) - h u) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (-⟪g, v - u⟫ + ρ * ⟪u, v - u⟫)) := by
    refine (htend_full.mono_left hsub).congr' ?_
    filter_upwards [hmem_Ioo] with t _
    simp [slope, γ, zero_smul, add_zero, sub_zero, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hsecant : ∀ᶠ t in 𝓝[>] (0 : ℝ), (h (γ t) - h u) / t ≤ h v - h u := by
    filter_upwards [hmem_Ioo] with t ht
    have hc := hconv.2 hu hv (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, ← hγ_eq t] at hc
    rw [div_le_iff₀ ht.1]; dsimp only [h]; linarith
  have hlim := le_of_tendsto htend hsecant
  have hnorm_sq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hinner : ⟪u, v - u⟫ = ⟪u, v⟫ - ‖u‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hquad_id : ρ * (⟪u, v⟫ - ‖u‖ ^ 2) =
      (ρ / 2) * ‖v‖ ^ 2 - (ρ / 2) * ‖u‖ ^ 2 - (ρ / 2) * ‖u - v‖ ^ 2 := by
    rw [hnorm_sq]; ring
  dsimp only [h] at hlim
  rw [hinner, hquad_id] at hlim
  linarith

/-- First-order quadratic upper bound for `ρ`-weakly concave functions differentiable at `u ∈ Θ`:
for `u, v ∈ Θ` and `HasGradientAt f g u`, `f v - f u ≤ ⟪g, v - u⟫ + (ρ / 2) * ‖u - v‖ ^ 2`. -/
theorem weaklyConcaveOn_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ρ : ℝ} {Θ : Set E} {f : E → ℝ}
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f) {u v g : E}
    (hu : u ∈ Θ) (hv : v ∈ Θ) (hg : HasGradientAt f g u) :
    f v - f u ≤ ⟪g, v - u⟫ + (ρ / 2) * ‖u - v‖ ^ 2 := by
  have hg' : HasFDerivWithinAt f (innerSL ℝ g) Θ u := by
    convert hg.hasFDerivAt.hasFDerivWithinAt using 1
    ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  exact weaklyConcaveOn_sub_le_of_hasFDerivWithinAt hfwc hu hv hg'

end WeakConcavityGradient

end Papers.arxiv_2410_24154
