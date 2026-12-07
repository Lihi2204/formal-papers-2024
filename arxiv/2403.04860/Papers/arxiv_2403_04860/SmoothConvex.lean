module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v2), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability

/-!
# Smooth Convex Optimization Assumptions and Extended Descent Lemma (`arxiv-2403.04860`)

Smooth convex optimization standing assumption `(H)`, metric projection onto the global minimizer
set, Baillon–Haddad co-coercive gradient bounds, extended descent inequality, linearly tilted
objectives, and quadratic non-vacuity witness on real Hilbert spaces from Section 1 and Appendix A
of Hedy Attouch, Jalal Fadili, and Vyacheslav Kungurtsev, *"The stochastic Ravine accelerated
gradient method with general extrapolation coefficients"* (`arXiv:2403.04860v2`).

## Main declarations

- `Papers.«arxiv-2403.04860».IsConvexLSmoothMin`,
  `Papers.«arxiv-2403.04860».isConvexLSmoothMin_def`,
  `Papers.«arxiv-2403.04860».isConvexLSmoothMin_iff`: standing smooth convex minimization
  hypothesis `(H)`.
- `Papers.«arxiv-2403.04860».IsConvexLSmoothMin.projArgmin`,
  `Papers.«arxiv-2403.04860».IsConvexLSmoothMin.lipschitzWith_projArgmin`: `1`-Lipschitz metric
  projection onto the global minimizer set `{x : H | IsMinOn f Set.univ x}`.
- `Papers.«arxiv-2403.04860».apply_add_inner_gradient_le`,
  `Papers.«arxiv-2403.04860».apply_le_add_inner_gradient_add_half_lip`,
  `Papers.«arxiv-2403.04860».add_inner_gradient_add_inv_two_lip_le`: tangent, quadratic upper, and
  Baillon–Haddad co-coercivity inequalities.
- `Papers.«arxiv-2403.04860».IsConvexLSmoothMin.norm_gradient_sq_le_two_lip_sub_iInf`,
  `Papers.«arxiv-2403.04860».IsConvexLSmoothMin.sub_iInf_le_half_lip_norm_sub_sq`,
  `Papers.«arxiv-2403.04860».IsConvexLSmoothMin.norm_gradient_le_lip_norm_sub`: suboptimality and
  gradient growth bounds at global minimizers.
- `Papers.«arxiv-2403.04860».extended_descent_le`,
  `Papers.«arxiv-2403.04860».tiltedObj`,
  `Papers.«arxiv-2403.04860».IsConvexLSmoothMin.extended_descent_tiltedObj_le`: extended descent
  inequality and its specialization to linearly tilted objectives `f x + ⟪e, x⟫_ℝ`.
- `Papers.«arxiv-2403.04860».isConvexLSmoothMin_half_norm_sub_sq`: quadratic non-vacuity witness
  `fun x ↦ (1 / 2 : ℝ) * ‖x - x_star‖ ^ 2`.

## Source correspondence

From `main.tex` (`arXiv:2403.04860v2`):
- Standing assumption `(H)` (`\label{assum:H}`, lines 215–220):
  `Papers.«arxiv-2403.04860».IsConvexLSmoothMin`,
  `Papers.«arxiv-2403.04860».IsConvexLSmoothMin.projArgmin`.
- Extended descent lemma (`\label{ext_descent_lemma}`, `\label{eq:extdesclem}`, lines 1806–1811)
  and tilted objective `f_k(x) = f(x) + ⟪e_k, x⟫` (line 894):
  `Papers.«arxiv-2403.04860».extended_descent_le`,
  `Papers.«arxiv-2403.04860».tiltedObj`,
  `Papers.«arxiv-2403.04860».IsConvexLSmoothMin.extended_descent_tiltedObj_le`.

-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2403_04860

section SmoothConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Standing assumption for smooth convex optimization on a real Hilbert space `H`: `f : H → ℝ` is
globally convex and differentiable with `L`-Lipschitz gradient (`0 < L`) and nonempty global
minimizer set `{x : H | IsMinOn f Set.univ x}`. -/
def IsConvexLSmoothMin (f : H → ℝ) (L : ℝ≥0) : Prop :=
  ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧ 0 < L ∧ LipschitzWith L (gradient f) ∧
    {x : H | IsMinOn f Set.univ x}.Nonempty

/-- Definitional unfolding of `IsConvexLSmoothMin`. -/
theorem isConvexLSmoothMin_def (f : H → ℝ) (L : ℝ≥0) :
    IsConvexLSmoothMin f L =
      (ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧ 0 < L ∧ LipschitzWith L (gradient f) ∧
        {x : H | IsMinOn f Set.univ x}.Nonempty) := by
  rfl

/-- Characterization of `IsConvexLSmoothMin`. -/
@[simp, grind =]
theorem isConvexLSmoothMin_iff {f : H → ℝ} {L : ℝ≥0} :
    IsConvexLSmoothMin f L ↔
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧ 0 < L ∧ LipschitzWith L (gradient f) ∧
        {x : H | IsMinOn f Set.univ x}.Nonempty := by
  rfl

namespace IsConvexLSmoothMin

/-- Global convexity extracted from `IsConvexLSmoothMin`. -/
theorem convexOn {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) :
    ConvexOn ℝ Set.univ f :=
  hf.1

/-- Global differentiability extracted from `IsConvexLSmoothMin`. -/
theorem differentiable {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) :
    Differentiable ℝ f :=
  hf.2.1

/-- Positivity of the Lipschitz constant extracted from `IsConvexLSmoothMin`. -/
theorem lip_pos {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) : 0 < L :=
  hf.2.2.1

/-- Global `L`-Lipschitz continuity of `gradient f` extracted from `IsConvexLSmoothMin`. -/
theorem lipschitzWith {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) :
    LipschitzWith L (gradient f) :=
  hf.2.2.2.1

/-- Nonemptiness of the global minimizer set extracted from `IsConvexLSmoothMin`. -/
theorem argmin_nonempty {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) :
    {x : H | IsMinOn f Set.univ x}.Nonempty :=
  hf.2.2.2.2

/-- Continuity of `gradient f` under `IsConvexLSmoothMin`. -/
theorem continuous_gradient {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) :
    Continuous (gradient f) :=
  hf.lipschitzWith.continuous

/-- Continuity of `f` under `IsConvexLSmoothMin`. -/
theorem continuous {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) : Continuous f :=
  hf.differentiable.continuous

/-- The global minimizer set `{x : H | IsMinOn f Set.univ x}` is closed. -/
theorem isClosed_argmin {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) :
    IsClosed {x : H | IsMinOn f Set.univ x} := by
  have heq : {x : H | IsMinOn f Set.univ x} = ⋂ y : H, f ⁻¹' Set.Iic (f y) := by
    ext x
    simp only [Set.mem_ofPred_eq, isMinOn_univ_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_Iic.preimage hf.continuous

/-- The global minimizer set `{x : H | IsMinOn f Set.univ x}` is convex. -/
theorem convex_argmin {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) :
    Convex ℝ {x : H | IsMinOn f Set.univ x} := by
  have heq : {x : H | IsMinOn f Set.univ x} = ⋂ y : H, {x ∈ Set.univ | f x ≤ f y} := by
    ext x
    simp only [Set.mem_ofPred_eq, isMinOn_univ_iff, Set.mem_iInter, Set.mem_univ, true_and]
  rw [heq]
  exact convex_iInter fun y ↦ hf.convexOn.convex_le (f y)

/-- The range of `f` is bounded below when `{x : H | IsMinOn f Set.univ x}` is nonempty. -/
theorem bddBelow_range {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) :
    BddBelow (Set.range f) := by
  obtain ⟨x_star, hx_star⟩ := hf.argmin_nonempty
  exact ⟨f x_star, Set.forall_mem_range.mpr fun y ↦ hx_star (Set.mem_univ y)⟩

/-- At any global minimizer `x`, `⨅ z, f z` equals `f x`. -/
theorem iInf_eq_of_mem_argmin {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {x : H} (hx : IsMinOn f Set.univ x) : (⨅ z, f z) = f x :=
  le_antisymm (ciInf_le hf.bddBelow_range x) (le_ciInf fun z ↦ hx (Set.mem_univ z))

/-- Suboptimality `f x - ⨅ z, f z` is everywhere nonnegative. -/
theorem sub_iInf_nonneg {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) (x : H) :
    0 ≤ f x - ⨅ z, f z :=
  sub_nonneg.mpr (ciInf_le hf.bddBelow_range x)

/-- Characterization of global minimizers via equality with the global infimum `⨅ z, f z`. -/
theorem mem_argmin_iff_eq_iInf {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) {x : H} :
    IsMinOn f Set.univ x ↔ f x = ⨅ z, f z :=
  ⟨fun hx ↦ (hf.iInf_eq_of_mem_argmin hx).symm,
    fun h _ _ ↦ h ▸ ciInf_le hf.bddBelow_range _⟩

/-- First-order Fermat stationarity: `gradient f x = 0` at every global minimizer `x`. -/
theorem gradient_eq_zero_of_mem_argmin {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {x : H} (hx : IsMinOn f Set.univ x) : gradient f x = 0 := by
  have hloc : IsLocalMin f x := Filter.Eventually.of_forall fun y ↦ hx (Set.mem_univ y)
  have hfd := hloc.hasFDerivAt_eq_zero (hf.differentiable x).hasFDerivAt
  rw [gradient, hfd, map_zero]

/-- Linear growth bound `‖gradient f y‖ ≤ (L : ℝ) * ‖y - x_star‖` around any global minimizer
`x_star`. -/
theorem norm_gradient_le_lip_norm_sub {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {x_star : H} (hx_star : IsMinOn f Set.univ x_star) (y : H) :
    ‖gradient f y‖ ≤ (L : ℝ) * ‖y - x_star‖ := by
  have hlip := hf.lipschitzWith.dist_le_mul y x_star
  simpa only [dist_eq_norm, hf.gradient_eq_zero_of_mem_argmin hx_star, sub_zero] using hlip

/-- Metric projection of `z : H` onto the nonempty closed convex minimizer set
`{x : H | IsMinOn f Set.univ x}`. -/
noncomputable def projArgmin {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) (z : H) : H :=
  Classical.choose
    (exists_norm_eq_iInf_of_complete_convex hf.argmin_nonempty hf.isClosed_argmin.isComplete
      hf.convex_argmin z)

/-- The metric projection `hf.projArgmin z` belongs to `{x : H | IsMinOn f Set.univ x}`. -/
theorem projArgmin_mem {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) (z : H) :
    hf.projArgmin z ∈ {x : H | IsMinOn f Set.univ x} :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hf.argmin_nonempty hf.isClosed_argmin.isComplete
      hf.convex_argmin z)).1

private theorem norm_sub_projArgmin_eq_iInf {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) (z : H) :
    ‖z - hf.projArgmin z‖ = ⨅ w : {x : H | IsMinOn f Set.univ x}, ‖z - w‖ :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hf.argmin_nonempty hf.isClosed_argmin.isComplete
      hf.convex_argmin z)).2

/-- Distance identity `‖z - hf.projArgmin z‖ = Metric.infDist z {x : H | IsMinOn f Set.univ x}`. -/
theorem norm_sub_projArgmin {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) (z : H) :
    ‖z - hf.projArgmin z‖ = Metric.infDist z {x : H | IsMinOn f Set.univ x} := by
  rw [norm_sub_projArgmin_eq_iInf hf z, Metric.infDist_eq_iInf]
  simp only [dist_eq_norm]

/-- Upper bound `Metric.infDist z {u : H | IsMinOn f Set.univ u} ≤ ‖z - x‖` for any minimizer
`x`. -/
theorem infDist_le_norm_sub {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {z x : H} (hx : IsMinOn f Set.univ x) :
    Metric.infDist z {u : H | IsMinOn f Set.univ u} ≤ ‖z - x‖ := by
  rw [← hf.norm_sub_projArgmin z, norm_sub_projArgmin_eq_iInf hf z]
  exact ciInf_le (f := fun w : {u : H | IsMinOn f Set.univ u} ↦ ‖z - w‖)
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨x, hx⟩

/-- Global `1`-Lipschitz continuity (nonexpansiveness) of `hf.projArgmin`. -/
theorem lipschitzWith_projArgmin {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) :
    LipschitzWith 1 hf.projArgmin := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set p₁ := hf.projArgmin z₁
  set p₂ := hf.projArgmin z₂
  have hvi₁ : ∀ w ∈ {x : H | IsMinOn f Set.univ x}, ⟪z₁ - p₁, w - p₁⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hf.convex_argmin (hf.projArgmin_mem z₁)).mp
      (norm_sub_projArgmin_eq_iInf hf z₁)
  have hvi₂ : ∀ w ∈ {x : H | IsMinOn f Set.univ x}, ⟪z₂ - p₂, w - p₂⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hf.convex_argmin (hf.projArgmin_mem z₂)).mp
      (norm_sub_projArgmin_eq_iInf hf z₂)
  have h1 := hvi₁ p₂ (hf.projArgmin_mem z₂)
  have h2 := hvi₂ p₁ (hf.projArgmin_mem z₁)
  have h2' : 0 ≤ ⟪z₂ - p₂, p₂ - p₁⟫_ℝ := by
    rw [show p₂ - p₁ = -(p₁ - p₂) by abel, inner_neg_right]
    linarith
  have hdiff : ⟪(z₁ - z₂) - (p₁ - p₂), p₂ - p₁⟫_ℝ ≤ 0 := by
    rw [show (z₁ - z₂) - (p₁ - p₂) = (z₁ - p₁) - (z₂ - p₂) by abel, inner_sub_left]
    linarith
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ⟪z₁ - z₂, p₁ - p₂⟫_ℝ := by
    rw [inner_sub_left, show p₂ - p₁ = -(p₁ - p₂) by abel, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq] at hdiff
    linarith
  have hcs := hsq.trans (real_inner_le_norm (z₁ - z₂) (p₁ - p₂))
  rcases eq_or_lt_of_le (norm_nonneg (p₁ - p₂)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hcs) hpos

/-- Continuity of the minimizer-set metric projection `hf.projArgmin`. -/
theorem continuous_projArgmin {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L) :
    Continuous hf.projArgmin :=
  hf.lipschitzWith_projArgmin.continuous

/-- Every global minimizer `x_star` is a fixed point of `hf.projArgmin`. -/
theorem projArgmin_eq_self {f : H → ℝ} {L : ℝ≥0} (hf : IsConvexLSmoothMin f L)
    {x_star : H} (hx_star : IsMinOn f Set.univ x_star) :
    hf.projArgmin x_star = x_star := by
  have hle : ‖x_star - hf.projArgmin x_star‖ ≤ ‖x_star - x_star‖ := by
    rw [hf.norm_sub_projArgmin]
    exact hf.infDist_le_norm_sub hx_star
  rw [sub_self, norm_zero] at hle
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm

end IsConvexLSmoothMin

/-- First-order convexity inequality for a differentiable convex function `g : H → ℝ`:
`g y + ⟪gradient g y, x - y⟫_ℝ ≤ g x`. -/
theorem apply_add_inner_gradient_le {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (x y : H) :
    g y + ⟪gradient g y, x - y⟫_ℝ ≤ g x := by
  linarith [hg_conv.inner_gradient_sub_le (hg_diff y) x]

/-- Quadratic descent upper bound for a differentiable function `g : H → ℝ` with `L`-Lipschitz
gradient: `g x ≤ g y + ⟪gradient g y, x - y⟫_ℝ + ((L : ℝ) / 2) * ‖x - y‖ ^ 2`. -/
theorem apply_le_add_inner_gradient_add_half_lip {g : H → ℝ} {L : ℝ≥0}
    (hg_diff : Differentiable ℝ g) (hg_lip : LipschitzWith L (gradient g)) (x y : H) :
    g x ≤ g y + ⟪gradient g y, x - y⟫_ℝ + ((L : ℝ) / 2) * ‖x - y‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦
    g (y + t • (x - y)) - t * ⟪gradient g y, x - y⟫_ℝ - ((L : ℝ) / 2) * ‖x - y‖ ^ 2 * t ^ 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (⟪gradient g (y + t • (x - y)) - gradient g y, x - y⟫_ℝ -
        (L : ℝ) * ‖x - y‖ ^ 2 * t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x - y)).const_add y
    have hg_t : HasDerivAt (fun s : ℝ ↦ g (y + s • (x - y)))
        ⟪gradient g (y + t • (x - y)), x - y⟫_ℝ t := by
      have hc := ((hg_diff (y + t • (x - y))).hasGradientAt.hasFDerivAt).comp_hasDerivAt t hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
    have hlin_t : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient g y, x - y⟫_ℝ)
        ⟪gradient g y, x - y⟫_ℝ t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const ⟪gradient g y, x - y⟫_ℝ
    have hquad_t : HasDerivAt (fun s : ℝ ↦ ((L : ℝ) / 2) * ‖x - y‖ ^ 2 * s ^ 2)
        ((L : ℝ) * ‖x - y‖ ^ 2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hp.const_mul (((L : ℝ) / 2) * ‖x - y‖ ^ 2)).congr_deriv (by ring)
    exact ((hg_t.sub hlin_t).sub hquad_t).congr_deriv (by rw [inner_sub_left])
  have hφ_cont : Continuous φ :=
    Differentiable.continuous fun t ↦ (hφ_deriv t).differentiableAt
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hφ_cont.continuousOn
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have ht_pos : 0 < t := (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht).1
    rw [(hφ_deriv t).deriv]
    have hcs := real_inner_le_norm (gradient g (y + t • (x - y)) - gradient g y) (x - y)
    have hlip := hg_lip.dist_le_mul (y + t • (x - y)) y
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hlip
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (x - y))
    linarith [show (L : ℝ) * (t * ‖x - y‖) * ‖x - y‖ = (L : ℝ) * ‖x - y‖ ^ 2 * t by ring]
  have h10 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [φ] at h10
  rw [one_smul, one_mul, one_pow, mul_one, zero_smul, add_zero, zero_mul, sub_zero,
    zero_pow two_ne_zero, mul_zero, sub_zero, add_sub_cancel] at h10
  linarith

/-- Baillon–Haddad co-coercive convexity lower bound for a differentiable convex function
`g : H → ℝ` with `L`-Lipschitz gradient:
`g y + ⟪gradient g y, x - y⟫_ℝ + (1 / (2 * (L : ℝ))) * ‖gradient g x - gradient g y‖ ^ 2 ≤ g x`.
-/
theorem add_inner_gradient_add_inv_two_lip_le {g : H → ℝ} {L : ℝ≥0}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hL : 0 < L) (hg_lip : LipschitzWith L (gradient g)) (x y : H) :
    g y + ⟪gradient g y, x - y⟫_ℝ + (1 / (2 * (L : ℝ))) * ‖gradient g x - gradient g y‖ ^ 2 ≤
      g x := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL
  let φ : H → ℝ := fun w ↦ g w - ⟪gradient g y, w⟫_ℝ
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hcv := hg_conv.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    have hin : ⟪gradient g y, a • u + b • v⟫_ℝ =
        a * ⟪gradient g y, u⟫_ℝ + b * ⟪gradient g y, v⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    dsimp only [φ] at hcv ⊢
    simp only [smul_eq_mul] at hcv ⊢
    linarith
  have hφ_diff : Differentiable ℝ φ :=
    hg_diff.sub ((innerSL ℝ (gradient g y)).differentiable)
  have hφ_grad : ∀ w : H, gradient φ w = gradient g w - gradient g y := fun w ↦ by
    have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ H (gradient g w) -
        innerSL ℝ (gradient g y)) w :=
      (hg_diff w).hasGradientAt.hasFDerivAt.sub (innerSL ℝ (gradient g y)).hasFDerivAt
    have hgr : HasGradientAt φ (gradient g w - gradient g y) w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv ?_
      ext v
      simp
    exact hgr.gradient
  have hφ_lip : LipschitzWith L (gradient φ) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hφ_grad u, hφ_grad v, sub_sub_sub_cancel_right]
    simpa only [dist_eq_norm] using hg_lip.dist_le_mul u v
  let z : H := x - (1 / (L : ℝ)) • gradient φ x
  have hmin_y : φ y ≤ φ z := by
    have htan := apply_add_inner_gradient_le hφ_conv hφ_diff z y
    rw [hφ_grad y, sub_self, inner_zero_left, add_zero] at htan
    exact htan
  have hdesc := apply_le_add_inner_gradient_add_half_lip hφ_diff hφ_lip z x
  have hzx : z - x = -((1 / (L : ℝ)) • gradient φ x) := by dsimp [z]; abel
  have hinner : ⟪gradient φ x, z - x⟫_ℝ = -(1 / (L : ℝ)) * ‖gradient φ x‖ ^ 2 := by
    rw [hzx, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hznorm : ‖z - x‖ ^ 2 = (1 / (L : ℝ)) ^ 2 * ‖gradient φ x‖ ^ 2 := by
    rw [hzx, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [hinner, hznorm] at hdesc
  have hL0 : (L : ℝ) ≠ 0 := hL_pos.ne'
  have hcoef : -(1 / (L : ℝ)) * ‖gradient φ x‖ ^ 2 +
      ((L : ℝ) / 2) * ((1 / (L : ℝ)) ^ 2 * ‖gradient φ x‖ ^ 2) =
      -(1 / (2 * (L : ℝ))) * ‖gradient φ x‖ ^ 2 := by
    field_simp
    ring
  have hdiff : φ y ≤ φ x - (1 / (2 * (L : ℝ))) * ‖gradient φ x‖ ^ 2 := by linarith
  rw [hφ_grad x] at hdiff
  have hsub_inner : ⟪gradient g y, x - y⟫_ℝ = ⟪gradient g y, x⟫_ℝ - ⟪gradient g y, y⟫_ℝ :=
    inner_sub_right _ _ _
  dsimp only [φ] at hdiff
  linarith

/-- Co-coercive suboptimality gradient bound at any `y : H`:
`‖gradient f y‖ ^ 2 ≤ 2 * (L : ℝ) * (f y - ⨅ z, f z)`. -/
theorem IsConvexLSmoothMin.norm_gradient_sq_le_two_lip_sub_iInf {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) (y : H) :
    ‖gradient f y‖ ^ 2 ≤ 2 * (L : ℝ) * (f y - ⨅ z, f z) := by
  obtain ⟨x_star, hx_star⟩ := hf.argmin_nonempty
  have hgrad0 : gradient f x_star = 0 := hf.gradient_eq_zero_of_mem_argmin hx_star
  have hinf : (⨅ z, f z) = f x_star := hf.iInf_eq_of_mem_argmin hx_star
  have hbh := add_inner_gradient_add_inv_two_lip_le hf.convexOn hf.differentiable hf.lip_pos
    hf.lipschitzWith y x_star
  rw [hgrad0, inner_zero_left, add_zero, sub_zero] at hbh
  have hL_pos : (0 : ℝ) < 2 * (L : ℝ) := mul_pos two_pos (NNReal.coe_pos.mpr hf.lip_pos)
  have hle : (1 / (2 * (L : ℝ))) * ‖gradient f y‖ ^ 2 ≤ f y - ⨅ z, f z := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle hL_pos.le
  rw [← mul_assoc, mul_one_div_cancel hL_pos.ne', one_mul] at hmul
  exact hmul

/-- Quadratic upper bound at a global minimizer `x_star`:
`f y - (⨅ z, f z) ≤ ((L : ℝ) / 2) * ‖y - x_star‖ ^ 2`. -/
theorem IsConvexLSmoothMin.sub_iInf_le_half_lip_norm_sub_sq {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) {x_star : H} (hx_star : IsMinOn f Set.univ x_star) (y : H) :
    f y - (⨅ z, f z) ≤ ((L : ℝ) / 2) * ‖y - x_star‖ ^ 2 := by
  have hub := apply_le_add_inner_gradient_add_half_lip hf.differentiable hf.lipschitzWith y x_star
  rw [hf.gradient_eq_zero_of_mem_argmin hx_star, inner_zero_left, add_zero,
    ← hf.iInf_eq_of_mem_argmin hx_star] at hub
  linarith

/-- Extended descent inequality for a convex differentiable function `g : H → ℝ` with
`L`-Lipschitz gradient (`0 < L`) and step size `s ∈ Set.Ioc 0 (1 / (L : ℝ))`:
`g (y - s • gradient g y) ≤ g x + ⟪gradient g y, y - x⟫_ℝ -`
`(s / 2) * ‖gradient g y‖ ^ 2 - (s / 2) * ‖gradient g x - gradient g y‖ ^ 2`. -/
theorem extended_descent_le {g : H → ℝ} {L : ℝ≥0}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hL : 0 < L) (hg_lip : LipschitzWith L (gradient g))
    {s : ℝ} (hs : s ∈ Set.Ioc 0 (1 / (L : ℝ))) (x y : H) :
    g (y - s • gradient g y) ≤
      g x + ⟪gradient g y, y - x⟫_ℝ - (s / 2) * ‖gradient g y‖ ^ 2 -
        (s / 2) * ‖gradient g x - gradient g y‖ ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hs_pos : 0 < s := hs.1
  have hs_le : s ≤ 1 / (L : ℝ) := hs.2
  have hub := apply_le_add_inner_gradient_add_half_lip hg_diff hg_lip (y - s • gradient g y) y
  have hdiff : (y - s • gradient g y) - y = -(s • gradient g y) := by abel
  have hinner : ⟪gradient g y, (y - s • gradient g y) - y⟫_ℝ = -s * ‖gradient g y‖ ^ 2 := by
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm : ‖(y - s • gradient g y) - y‖ ^ 2 = s ^ 2 * ‖gradient g y‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
  rw [hinner, hnorm] at hub
  have hLs : (L : ℝ) * s ≤ 1 := (le_div_iff₀' hL_pos).mp (by simpa [one_div] using hs_le)
  have hdesc_y : g (y - s • gradient g y) ≤ g y - (s / 2) * ‖gradient g y‖ ^ 2 := by
    have hquad : -s * ‖gradient g y‖ ^ 2 + ((L : ℝ) / 2) * (s ^ 2 * ‖gradient g y‖ ^ 2) ≤
        -(s / 2) * ‖gradient g y‖ ^ 2 := by
      nlinarith [sq_nonneg ‖gradient g y‖]
    linarith
  have hbh := add_inner_gradient_add_inv_two_lip_le hg_conv hg_diff hL hg_lip x y
  have hinner_yx : -⟪gradient g y, x - y⟫_ℝ = ⟪gradient g y, y - x⟫_ℝ := by
    rw [show x - y = -(y - x) by abel, inner_neg_right, neg_neg]
  have hs_half_le : s / 2 ≤ 1 / (2 * (L : ℝ)) := by
    rw [show 1 / (2 * (L : ℝ)) = (1 / (L : ℝ)) / 2 by ring]
    exact div_le_div_of_nonneg_right hs_le (by norm_num)
  have hdiff_sq : (s / 2) * ‖gradient g x - gradient g y‖ ^ 2 ≤
      (1 / (2 * (L : ℝ))) * ‖gradient g x - gradient g y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hs_half_le (sq_nonneg _)
  linarith

section TiltedObjBase

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- Linearly tilted objective `f x + ⟪e, x⟫_ℝ` associated with perturbation vector `e : H'`. -/
def tiltedObj (f : H' → ℝ) (e x : H') : ℝ := f x + ⟪e, x⟫_ℝ

/-- Definitional unfolding of `tiltedObj`. -/
theorem tiltedObj_def (f : H' → ℝ) (e x : H') : tiltedObj f e x = f x + ⟪e, x⟫_ℝ := by rfl

/-- Evaluation formula for `tiltedObj`. -/
@[simp, grind =]
theorem tiltedObj_apply (f : H' → ℝ) (e x : H') : tiltedObj f e x = f x + ⟪e, x⟫_ℝ := by rfl

/-- Difference formula `tiltedObj f e x - tiltedObj f e y = (f x - f y) + ⟪e, x - y⟫_ℝ`. -/
theorem tiltedObj_sub_tiltedObj (f : H' → ℝ) (e x y : H') :
    tiltedObj f e x - tiltedObj f e y = (f x - f y) + ⟪e, x - y⟫_ℝ := by
  rw [tiltedObj_apply, tiltedObj_apply, inner_sub_right]
  ring

/-- Global convexity is preserved by linear tilting `tiltedObj`. -/
theorem convexOn_tiltedObj {f : H' → ℝ} (hf : ConvexOn ℝ Set.univ f) (e : H') :
    ConvexOn ℝ Set.univ (tiltedObj f e) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcv := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hin : ⟪e, a • x + b • y⟫_ℝ = a * ⟪e, x⟫_ℝ + b * ⟪e, y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [tiltedObj_apply, smul_eq_mul] at hcv ⊢
  linarith

/-- Global Fréchet differentiability is preserved by linear tilting `tiltedObj`. -/
theorem differentiable_tiltedObj {f : H' → ℝ} (hf : Differentiable ℝ f) (e : H') :
    Differentiable ℝ (tiltedObj f e) :=
  hf.add (innerSL ℝ e).differentiable

end TiltedObjBase

section TiltedObjGrad

/-- Gradient of the linearly tilted objective `tiltedObj f e`:
`gradient (tiltedObj f e) x = gradient f x + e`. -/
theorem gradient_tiltedObj {f : H → ℝ} (hf : Differentiable ℝ f) (e x : H) :
    gradient (tiltedObj f e) x = gradient f x + e := by
  have hfd : HasFDerivAt (tiltedObj f e)
      (InnerProductSpace.toDual ℝ H (gradient f x) + innerSL ℝ e) x :=
    (hf x).hasGradientAt.hasFDerivAt.add (innerSL ℝ e).hasFDerivAt
  have hgr : HasGradientAt (tiltedObj f e) (gradient f x + e) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv ?_
    ext v
    simp
  exact hgr.gradient

/-- Global `L`-Lipschitz continuity of `gradient (tiltedObj f e)` for differentiable `f` with
`L`-Lipschitz gradient. -/
theorem lipschitzWith_gradient_tiltedObj {f : H → ℝ} {L : ℝ≥0} (hf : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (e : H) :
    LipschitzWith L (gradient (tiltedObj f e)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, gradient_tiltedObj hf, gradient_tiltedObj hf,
    add_sub_add_right_eq_sub]
  simpa only [dist_eq_norm] using hlip.dist_le_mul x y

/-- Extended descent inequality instantiated on the linearly tilted objective `tiltedObj f e`. -/
theorem IsConvexLSmoothMin.extended_descent_tiltedObj_le {f : H → ℝ} {L : ℝ≥0}
    (hf : IsConvexLSmoothMin f L) {s : ℝ} (hs : s ∈ Set.Ioc 0 (1 / (L : ℝ))) (e x y : H) :
    tiltedObj f e (y - s • gradient (tiltedObj f e) y) ≤
      tiltedObj f e x + ⟪gradient (tiltedObj f e) y, y - x⟫_ℝ -
        (s / 2) * ‖gradient (tiltedObj f e) y‖ ^ 2 -
        (s / 2) * ‖gradient (tiltedObj f e) x - gradient (tiltedObj f e) y‖ ^ 2 :=
  extended_descent_le (convexOn_tiltedObj hf.convexOn e)
    (differentiable_tiltedObj hf.differentiable e) hf.lip_pos
    (lipschitzWith_gradient_tiltedObj hf.differentiable hf.lipschitzWith e) hs x y

end TiltedObjGrad

section Witness

/-- Concrete gradient formula for `fun x : H ↦ (1 / 2 : ℝ) * ‖x - x_star‖ ^ 2`. -/
theorem gradient_half_norm_sub_sq (x_star x : H) :
    gradient (fun y : H ↦ (1 / 2 : ℝ) * ‖y - x_star‖ ^ 2) x = x - x_star := by
  have h1 : gradient (fun y : H ↦ ‖y - x_star‖ ^ 2) x = (2 : ℝ) • (x - x_star) :=
    TauCeti.gradient_norm_sq_sub x_star x
  have hsmul : (fun y : H ↦ (1 / 2 : ℝ) * ‖y - x_star‖ ^ 2) =
      (1 / 2 : ℝ) • fun y : H ↦ ‖y - x_star‖ ^ 2 := rfl
  rw [hsmul, TauCeti.gradient_const_smul, h1, RCLike.conj_to_real, smul_smul]
  norm_num

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- `x_star` is the unique global minimizer of `fun y : H ↦ (1 / 2 : ℝ) * ‖y - x_star‖ ^ 2`. -/
theorem isMinOn_half_norm_sub_sq_iff (x_star x : H) :
    IsMinOn (fun y : H ↦ (1 / 2 : ℝ) * ‖y - x_star‖ ^ 2) Set.univ x ↔ x = x_star := by
  constructor
  · intro hmin
    have hle := isMinOn_iff.mp hmin x_star (Set.mem_univ x_star)
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
    have hsq : ‖x - x_star‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl
    refine isMinOn_iff.mpr fun y _ ↦ ?_
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity

/-- Non-vacuity witness for `IsConvexLSmoothMin`: the half-squared-distance potential
`fun x : H ↦ (1 / 2 : ℝ) * ‖x - x_star‖ ^ 2` satisfies `IsConvexLSmoothMin ... 1`. -/
theorem isConvexLSmoothMin_half_norm_sub_sq (x_star : H) :
    IsConvexLSmoothMin (fun x : H ↦ (1 / 2 : ℝ) * ‖x - x_star‖ ^ 2) 1 := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_, one_pos, ?_, ⟨x_star, ?_⟩⟩
  · have hdecomp : a • x + b • y - x_star = a • (x - x_star) + b • (y - x_star) := by
      calc a • x + b • y - x_star
          = a • x + b • y - (a + b) • x_star := by rw [hab, one_smul]
        _ = a • (x - x_star) + b • (y - x_star) := by rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖a • x + b • y - x_star‖ ≤ a * ‖x - x_star‖ + b * ‖y - x_star‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    have hsq_mono := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : 0 ≤ a * b * (‖x - x_star‖ - ‖y - x_star‖) ^ 2 := by positivity
    simp only [smul_eq_mul]
    nlinarith
  · exact fun x ↦ ((TauCeti.hasGradientAt_norm_sq_sub x_star x).hasFDerivAt.const_smul
      (1 / 2 : ℝ)).differentiableAt
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, gradient_half_norm_sub_sq,
      gradient_half_norm_sub_sq]
    simp only [sub_sub_sub_cancel_right, le_refl]
  · exact (isMinOn_half_norm_sub_sq_iff x_star x_star).mpr rfl

end Witness

end SmoothConvex

end Papers.arxiv_2403_04860
