module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Betty Shea, Mark Schmidt, "Don't Be So
   Positive: Negative Step Sizes in Second-Order Methods", arXiv:2411.11224 (v1),
   https://arxiv.org/abs/2411.11224v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.LiminfLimsup

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ascent-Descent Directions, Signed Wolfe Conditions, and Zoutendijk Definitions

Core definitions and API lemmas for *Don't Be So Positive: Negative Step Sizes in Second-Order
Methods* (`arXiv:2411.11224v1`) on real Hilbert spaces, extending the weak and strong Wolfe
line-search predicates of `PaperLib.Optimization.FirstOrder.WolfeLineSearch` to allow both
descent directions with positive step sizes and ascent directions with negative step sizes.

## Main declarations

- **Search directions & cosine similarity**:
  `Papers.arxiv_2411_11224.IsDescentDirection`, `Papers.arxiv_2411_11224.IsAscentDirection`,
  `Papers.arxiv_2411_11224.cosineSimilarity`,
  `Papers.arxiv_2411_11224.NotOrthogonalToGradient`.
- **Signed Armijo and Wolfe conditions**:
  `Papers.arxiv_2411_11224.SatisfiesSignedArmijo`,
  `Papers.arxiv_2411_11224.SatisfiesDescentCurvature`,
  `Papers.arxiv_2411_11224.SatisfiesAscentCurvature`,
  `Papers.arxiv_2411_11224.SatisfiesSignedWolfe`, together with bridges to
  `Optimization.SatisfiesWeakWolfe` and `Optimization.SatisfiesStrongWolfe` along `p` and `-p`.
- **Zoutendijk and global convergence predicates**:
  `Papers.arxiv_2411_11224.SatisfiesZoutendijk`,
  `Papers.arxiv_2411_11224.TendstoGradientZero`,
  `Papers.arxiv_2411_11224.IsGloballyConvergent`.

## Source correspondence

Read against `negativeStepSize.tex` (`arXiv:2411.11224v1`):
- Section 3 (`\label{sec:convergence}`, lines 97–105): descent/ascent directions
  (`IsDescentDirection`, `IsAscentDirection`) and update rule `x (k + 1) = x k + α k • p k`
  (`\eqref{eq:update_rule}`).
- Appendix A (`\label{sec:app_notation}`, lines 178–220): global convergence
  (`\eqref{eq:globally_convergent}`, `IsGloballyConvergent`), cosine similarity
  (`\eqref{eq:cosine_similarity}`, `cosineSimilarity`), non-orthogonality
  (`NotOrthogonalToGradient`), Zoutendijk's condition (`\eqref{eq:zoutendijk}`,
  `SatisfiesZoutendijk`), Armijo condition (`\eqref{eq:Armijo}`, `SatisfiesSignedArmijo`), and
  descent/ascent Wolfe curvature conditions (`\eqref{eq:Wolfe}`, `\eqref{eq:Wolfe_ascent}`,
  `SatisfiesDescentCurvature`, `SatisfiesAscentCurvature`, `SatisfiesSignedWolfe`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_11224

open Filter Optimization
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section DirectionsAndCosine

/-! ### Search directions and cosine similarity -/

/-- A search direction `p` is a *descent direction* for `f` at `x` if the directional derivative
`⟪∇ f x, p⟫_ℝ` is strictly negative. -/
def IsDescentDirection (f : E → ℝ) (x p : E) : Prop :=
  ⟪∇ f x, p⟫_ℝ < 0

/-- Definitional unfolding of `IsDescentDirection`. -/
theorem isDescentDirection_def (f : E → ℝ) (x p : E) :
    IsDescentDirection f x p = (⟪∇ f x, p⟫_ℝ < 0) := rfl

@[simp, grind =]
theorem isDescentDirection_iff (f : E → ℝ) (x p : E) :
    IsDescentDirection f x p ↔ ⟪∇ f x, p⟫_ℝ < 0 := Iff.rfl

/-- A search direction `p` is an *ascent direction* for `f` at `x` if the directional derivative
`⟪∇ f x, p⟫_ℝ` is strictly positive. -/
def IsAscentDirection (f : E → ℝ) (x p : E) : Prop :=
  0 < ⟪∇ f x, p⟫_ℝ

/-- Definitional unfolding of `IsAscentDirection`. -/
theorem isAscentDirection_def (f : E → ℝ) (x p : E) :
    IsAscentDirection f x p = (0 < ⟪∇ f x, p⟫_ℝ) := rfl

@[simp, grind =]
theorem isAscentDirection_iff (f : E → ℝ) (x p : E) :
    IsAscentDirection f x p ↔ 0 < ⟪∇ f x, p⟫_ℝ := Iff.rfl

/-- Negating a search direction swaps ascent and descent. -/
theorem isDescentDirection_neg_iff (f : E → ℝ) (x p : E) :
    IsDescentDirection f x (-p) ↔ IsAscentDirection f x p := by
  simp [inner_neg_right]

/-- Negating a search direction swaps descent and ascent. -/
theorem isAscentDirection_neg_iff (f : E → ℝ) (x p : E) :
    IsAscentDirection f x (-p) ↔ IsDescentDirection f x p := by
  simp [inner_neg_right]

/-- The cosine similarity `cos θ = -⟪∇ f x, p⟫_ℝ / (‖∇ f x‖ * ‖p‖)` between a search direction `p`
and the steepest descent direction `-∇ f x` (`\eqref{eq:cosine_similarity}`). -/
noncomputable def cosineSimilarity (f : E → ℝ) (x p : E) : ℝ :=
  -⟪∇ f x, p⟫_ℝ / (‖∇ f x‖ * ‖p‖)

/-- Definitional unfolding of `cosineSimilarity`. -/
theorem cosineSimilarity_def (f : E → ℝ) (x p : E) :
    cosineSimilarity f x p = -⟪∇ f x, p⟫_ℝ / (‖∇ f x‖ * ‖p‖) := rfl

@[simp, grind =]
theorem cosineSimilarity_zero_right (f : E → ℝ) (x : E) :
    cosineSimilarity f x 0 = 0 := by
  simp [cosineSimilarity_def]

/-- If `∇ f x = 0`, the cosine similarity vanishes. -/
theorem cosineSimilarity_of_gradient_eq_zero {f : E → ℝ} {x p : E} (hg : ∇ f x = 0) :
    cosineSimilarity f x p = 0 := by
  simp [cosineSimilarity_def, hg]

/-- Squared cosine similarity times `‖∇ f x‖ ^ 2` equals `⟪∇ f x, p⟫_ℝ ^ 2 / ‖p‖ ^ 2` whenever
`∇ f x ≠ 0`. -/
theorem sq_cosineSimilarity_mul_norm_sq {f : E → ℝ} {x p : E} (hg : ∇ f x ≠ 0) :
    cosineSimilarity f x p ^ 2 * ‖∇ f x‖ ^ 2 = ⟪∇ f x, p⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
  rw [cosineSimilarity_def]
  by_cases hp : p = 0
  · simp [hp]
  · have hg_pos : 0 < ‖∇ f x‖ := norm_pos_iff.mpr hg
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    field_simp [hg_pos.ne', hp_pos.ne']

/-- Search direction `p` is bounded away from orthogonality to `∇ f x` with margin `δ`:
`δ ≤ |cosineSimilarity f x p|`. -/
def NotOrthogonalToGradient (f : E → ℝ) (x p : E) (δ : ℝ) : Prop :=
  δ ≤ |cosineSimilarity f x p|

/-- Definitional unfolding of `NotOrthogonalToGradient`. -/
theorem notOrthogonalToGradient_def (f : E → ℝ) (x p : E) (δ : ℝ) :
    NotOrthogonalToGradient f x p δ = (δ ≤ |cosineSimilarity f x p|) := rfl

@[simp, grind =]
theorem notOrthogonalToGradient_iff (f : E → ℝ) (x p : E) (δ : ℝ) :
    NotOrthogonalToGradient f x p δ ↔ δ ≤ |cosineSimilarity f x p| := Iff.rfl

/-- Non-orthogonality with `0 < δ` forces both `∇ f x ≠ 0` and `p ≠ 0`, as well as
`⟪∇ f x, p⟫_ℝ ≠ 0`. -/
theorem NotOrthogonalToGradient.ne_zero {f : E → ℝ} {x p : E} {δ : ℝ}
    (hδ : 0 < δ) (h : NotOrthogonalToGradient f x p δ) :
    ∇ f x ≠ 0 ∧ p ≠ 0 ∧ ⟪∇ f x, p⟫_ℝ ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    have h0 : cosineSimilarity f x p = 0 := cosineSimilarity_of_gradient_eq_zero hg
    rw [notOrthogonalToGradient_def, h0, abs_zero] at h
    linarith
  · intro hp
    rw [notOrthogonalToGradient_def, hp, cosineSimilarity_zero_right, abs_zero] at h
    linarith
  · intro hinner
    have h0 : cosineSimilarity f x p = 0 := by simp [cosineSimilarity_def, hinner]
    rw [notOrthogonalToGradient_def, h0, abs_zero] at h
    linarith

/-- Lower bound `δ ^ 2 ≤ cosineSimilarity f x p ^ 2` from `NotOrthogonalToGradient` with `0 ≤ δ`. -/
theorem NotOrthogonalToGradient.sq_le {f : E → ℝ} {x p : E} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : NotOrthogonalToGradient f x p δ) :
    δ ^ 2 ≤ cosineSimilarity f x p ^ 2 := by
  have habs : δ ≤ |cosineSimilarity f x p| := h
  nlinarith [sq_abs (cosineSimilarity f x p), abs_nonneg (cosineSimilarity f x p)]

end DirectionsAndCosine

section SignedWolfeConditions

/-! ### Signed Armijo and Wolfe conditions -/

/-- The Armijo sufficient-decrease condition (`\eqref{eq:Armijo}`):
`f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ`, applicable to both positive and negative `α`. -/
def SatisfiesSignedArmijo (f : E → ℝ) (x p : E) (c₁ α : ℝ) : Prop :=
  f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ

/-- Definitional unfolding of `SatisfiesSignedArmijo`. -/
theorem satisfiesSignedArmijo_def (f : E → ℝ) (x p : E) (c₁ α : ℝ) :
    SatisfiesSignedArmijo f x p c₁ α = (f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ) := rfl

@[simp, grind =]
theorem satisfiesSignedArmijo_iff (f : E → ℝ) (x p : E) (c₁ α : ℝ) :
    SatisfiesSignedArmijo f x p c₁ α ↔ f (x + α • p) ≤ f x + c₁ * α * ⟪∇ f x, p⟫_ℝ := Iff.rfl

/-- Curvature condition for a descent direction (`\eqref{eq:Wolfe}`):
`⟪∇ f (x + α • p), p⟫_ℝ ≤ 0` and `c₂ * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f (x + α • p), p⟫_ℝ`. -/
def SatisfiesDescentCurvature (f : E → ℝ) (x p : E) (c₂ α : ℝ) : Prop :=
  ⟪∇ f (x + α • p), p⟫_ℝ ≤ 0 ∧ c₂ * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f (x + α • p), p⟫_ℝ

/-- Definitional unfolding of `SatisfiesDescentCurvature`. -/
theorem satisfiesDescentCurvature_def (f : E → ℝ) (x p : E) (c₂ α : ℝ) :
    SatisfiesDescentCurvature f x p c₂ α =
      (⟪∇ f (x + α • p), p⟫_ℝ ≤ 0 ∧ c₂ * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f (x + α • p), p⟫_ℝ) := rfl

@[simp, grind =]
theorem satisfiesDescentCurvature_iff (f : E → ℝ) (x p : E) (c₂ α : ℝ) :
    SatisfiesDescentCurvature f x p c₂ α ↔
      ⟪∇ f (x + α • p), p⟫_ℝ ≤ 0 ∧ c₂ * ⟪∇ f x, p⟫_ℝ ≤ ⟪∇ f (x + α • p), p⟫_ℝ := Iff.rfl

/-- Curvature condition for an ascent direction (`\eqref{eq:Wolfe_ascent}`):
`0 ≤ ⟪∇ f (x + α • p), p⟫_ℝ` and `⟪∇ f (x + α • p), p⟫_ℝ ≤ c₂ * ⟪∇ f x, p⟫_ℝ`. -/
def SatisfiesAscentCurvature (f : E → ℝ) (x p : E) (c₂ α : ℝ) : Prop :=
  0 ≤ ⟪∇ f (x + α • p), p⟫_ℝ ∧ ⟪∇ f (x + α • p), p⟫_ℝ ≤ c₂ * ⟪∇ f x, p⟫_ℝ

/-- Definitional unfolding of `SatisfiesAscentCurvature`. -/
theorem satisfiesAscentCurvature_def (f : E → ℝ) (x p : E) (c₂ α : ℝ) :
    SatisfiesAscentCurvature f x p c₂ α =
      (0 ≤ ⟪∇ f (x + α • p), p⟫_ℝ ∧ ⟪∇ f (x + α • p), p⟫_ℝ ≤ c₂ * ⟪∇ f x, p⟫_ℝ) := rfl

@[simp, grind =]
theorem satisfiesAscentCurvature_iff (f : E → ℝ) (x p : E) (c₂ α : ℝ) :
    SatisfiesAscentCurvature f x p c₂ α ↔
      0 ≤ ⟪∇ f (x + α • p), p⟫_ℝ ∧ ⟪∇ f (x + α • p), p⟫_ℝ ≤ c₂ * ⟪∇ f x, p⟫_ℝ := Iff.rfl

/-- Reflection symmetry between ascent curvature along `(p, α)` and descent curvature along
`(-p, -α)`. -/
theorem satisfiesAscentCurvature_iff_neg_descent (f : E → ℝ) (x p : E) (c₂ α : ℝ) :
    SatisfiesAscentCurvature f x p c₂ α ↔ SatisfiesDescentCurvature f x (-p) c₂ (-α) := by
  simp only [satisfiesAscentCurvature_iff, satisfiesDescentCurvature_iff, neg_smul, smul_neg,
    neg_neg, inner_neg_right, Right.neg_nonpos_iff, mul_neg, neg_le_neg_iff]

/-- Reflection symmetry for `SatisfiesSignedArmijo` under `(p, α) ↦ (-p, -α)`. -/
theorem satisfiesSignedArmijo_neg_neg (f : E → ℝ) (x p : E) (c₁ α : ℝ) :
    SatisfiesSignedArmijo f x (-p) c₁ (-α) ↔ SatisfiesSignedArmijo f x p c₁ α := by
  simp only [satisfiesSignedArmijo_iff, neg_smul, smul_neg, neg_neg, inner_neg_right]
  ring_nf

/-- Generalized signed Wolfe conditions (`\eqref{eq:Armijo}`, `\eqref{eq:Wolfe}`,
`\eqref{eq:Wolfe_ascent}`): Armijo decrease together with either a descent direction
(`⟪∇ f x, p⟫_ℝ < 0`) and positive step (`0 < α`) satisfying `SatisfiesDescentCurvature`, or an
ascent direction (`0 < ⟪∇ f x, p⟫_ℝ`) and negative step (`α < 0`) satisfying
`SatisfiesAscentCurvature`. -/
def SatisfiesSignedWolfe (f : E → ℝ) (x p : E) (c₁ c₂ α : ℝ) : Prop :=
  SatisfiesSignedArmijo f x p c₁ α ∧
    ((IsDescentDirection f x p ∧ 0 < α ∧ SatisfiesDescentCurvature f x p c₂ α) ∨
     (IsAscentDirection f x p ∧ α < 0 ∧ SatisfiesAscentCurvature f x p c₂ α))

/-- Definitional unfolding of `SatisfiesSignedWolfe`. -/
theorem satisfiesSignedWolfe_def (f : E → ℝ) (x p : E) (c₁ c₂ α : ℝ) :
    SatisfiesSignedWolfe f x p c₁ c₂ α =
      (SatisfiesSignedArmijo f x p c₁ α ∧
        ((IsDescentDirection f x p ∧ 0 < α ∧ SatisfiesDescentCurvature f x p c₂ α) ∨
         (IsAscentDirection f x p ∧ α < 0 ∧ SatisfiesAscentCurvature f x p c₂ α))) := rfl

@[simp, grind =]
theorem satisfiesSignedWolfe_iff (f : E → ℝ) (x p : E) (c₁ c₂ α : ℝ) :
    SatisfiesSignedWolfe f x p c₁ c₂ α ↔
      SatisfiesSignedArmijo f x p c₁ α ∧
        ((⟪∇ f x, p⟫_ℝ < 0 ∧ 0 < α ∧ SatisfiesDescentCurvature f x p c₂ α) ∨
         (0 < ⟪∇ f x, p⟫_ℝ ∧ α < 0 ∧ SatisfiesAscentCurvature f x p c₂ α)) := Iff.rfl

/-- Projection to Armijo decrease. -/
theorem SatisfiesSignedWolfe.armijo {f : E → ℝ} {x p : E} {c₁ c₂ α : ℝ}
    (h : SatisfiesSignedWolfe f x p c₁ c₂ α) : SatisfiesSignedArmijo f x p c₁ α := h.1

/-- Every signed Wolfe step is nonzero. -/
theorem SatisfiesSignedWolfe.ne_zero {f : E → ℝ} {x p : E} {c₁ c₂ α : ℝ}
    (h : SatisfiesSignedWolfe f x p c₁ c₂ α) : α ≠ 0 := by
  rcases h.2 with ⟨_, hα, _⟩ | ⟨_, hα, _⟩
  · exact hα.ne'
  · exact hα.ne

/-- Every signed Wolfe step satisfies `α * ⟪∇ f x, p⟫_ℝ < 0`. -/
theorem SatisfiesSignedWolfe.step_mul_inner_neg {f : E → ℝ} {x p : E} {c₁ c₂ α : ℝ}
    (h : SatisfiesSignedWolfe f x p c₁ c₂ α) : α * ⟪∇ f x, p⟫_ℝ < 0 := by
  rcases h.2 with ⟨hdesc, hα, _⟩ | ⟨hasc, hα, _⟩
  · exact mul_neg_of_pos_of_neg hα hdesc
  · exact mul_neg_of_neg_of_pos hα hasc

/-- In the descent case (`IsDescentDirection f x p` and `0 ≤ c₂`), `SatisfiesSignedWolfe`
implies `Optimization.SatisfiesStrongWolfe` along `t ↦ f (x + t • p)`. -/
theorem SatisfiesSignedWolfe.satisfiesStrongWolfe_of_descent {f : E → ℝ} {x p : E} {c₁ c₂ α : ℝ}
    (h : SatisfiesSignedWolfe f x p c₁ c₂ α)
    (hfx : DifferentiableAt ℝ f x) (hfα : DifferentiableAt ℝ f (x + α • p))
    (hdesc : IsDescentDirection f x p) (hc₂ : 0 ≤ c₂) :
    SatisfiesStrongWolfe (fun t : ℝ ↦ f (x + t • p)) c₁ c₂ α := by
  rw [isDescentDirection_iff] at hdesc
  rw [satisfiesStrongWolfe_line_iff hfx hfα hdesc.le]
  rcases h with ⟨harm, ⟨_, hα, hcurv_hi, hcurv_lo⟩ | ⟨hasc, _, _⟩⟩
  · refine ⟨hα, harm, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith
    · have hnonneg : 0 ≤ -c₂ * ⟪∇ f x, p⟫_ℝ :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc₂) hdesc.le
      linarith
  · exfalso
    rw [isAscentDirection_iff] at hasc
    linarith

/-- Conversely, `Optimization.SatisfiesStrongWolfe` along a descent direction `p` together with
`⟪∇ f (x + α • p), p⟫_ℝ ≤ 0` implies `SatisfiesSignedWolfe`. -/
theorem satisfiesSignedWolfe_of_strongWolfe_of_nonpos {f : E → ℝ} {x p : E} {c₁ c₂ α : ℝ}
    (hsw : SatisfiesStrongWolfe (fun t : ℝ ↦ f (x + t • p)) c₁ c₂ α)
    (hfx : DifferentiableAt ℝ f x) (hfα : DifferentiableAt ℝ f (x + α • p))
    (hdesc : IsDescentDirection f x p) (hnonpos : ⟪∇ f (x + α • p), p⟫_ℝ ≤ 0) :
    SatisfiesSignedWolfe f x p c₁ c₂ α := by
  rw [isDescentDirection_iff] at hdesc
  rw [satisfiesStrongWolfe_line_iff hfx hfα hdesc.le] at hsw
  rcases hsw with ⟨hα, harm, habs⟩
  refine ⟨harm, Or.inl ⟨hdesc, hα, hnonpos, ?_⟩⟩
  have hlo := (abs_le.mp habs).1
  linarith

/-- In the ascent case (`IsAscentDirection f x p` and `0 ≤ c₂`), `SatisfiesSignedWolfe` at step `α`
along `p` implies `Optimization.SatisfiesStrongWolfe` at positive step `-α` along `-p`. -/
theorem SatisfiesSignedWolfe.satisfiesStrongWolfe_of_ascent {f : E → ℝ} {x p : E} {c₁ c₂ α : ℝ}
    (h : SatisfiesSignedWolfe f x p c₁ c₂ α)
    (hfx : DifferentiableAt ℝ f x) (hfα : DifferentiableAt ℝ f (x + α • p))
    (hasc : IsAscentDirection f x p) (hc₂ : 0 ≤ c₂) :
    SatisfiesStrongWolfe (fun t : ℝ ↦ f (x + t • (-p))) c₁ c₂ (-α) := by
  have hfα' : DifferentiableAt ℝ f (x + (-α) • (-p)) := by
    simpa [neg_smul, smul_neg, neg_neg] using hfα
  have hdesc_neg : IsDescentDirection f x (-p) := (isDescentDirection_neg_iff f x p).mpr hasc
  refine SatisfiesSignedWolfe.satisfiesStrongWolfe_of_descent ?_ hfx hfα' hdesc_neg hc₂
  rw [isAscentDirection_iff] at hasc
  rcases h with ⟨harm, ⟨h1, _, _⟩ | ⟨_, hα, hcurv⟩⟩
  · exfalso
    rw [isDescentDirection_iff] at h1
    linarith
  · refine ⟨(satisfiesSignedArmijo_neg_neg f x p c₁ α).mpr harm,
      Or.inl ⟨hdesc_neg, neg_pos.mpr hα,
        (satisfiesAscentCurvature_iff_neg_descent f x p c₂ α).mp hcurv⟩⟩

/-- Conversely, `Optimization.SatisfiesStrongWolfe` at positive step `β` along `-p` (for an ascent
direction `p`) together with `0 ≤ ⟪∇ f (x + (-β) • p), p⟫_ℝ` implies `SatisfiesSignedWolfe` at
negative step `-β` along `p`. -/
theorem satisfiesSignedWolfe_of_neg_strongWolfe_of_nonneg {f : E → ℝ} {x p : E} {c₁ c₂ β : ℝ}
    (hsw : SatisfiesStrongWolfe (fun t : ℝ ↦ f (x + t • (-p))) c₁ c₂ β)
    (hfx : DifferentiableAt ℝ f x) (hfβ : DifferentiableAt ℝ f (x + (-β) • p))
    (hasc : IsAscentDirection f x p) (hnonneg : 0 ≤ ⟪∇ f (x + (-β) • p), p⟫_ℝ) :
    SatisfiesSignedWolfe f x p c₁ c₂ (-β) := by
  have hfβ' : DifferentiableAt ℝ f (x + β • (-p)) := by
    simpa [neg_smul, smul_neg] using hfβ
  have hdesc_neg : IsDescentDirection f x (-p) := (isDescentDirection_neg_iff f x p).mpr hasc
  have hnonpos_neg : ⟪∇ f (x + β • (-p)), -p⟫_ℝ ≤ 0 := by
    simpa [neg_smul, smul_neg, inner_neg_right] using neg_nonpos.mpr hnonneg
  have hneg := satisfiesSignedWolfe_of_strongWolfe_of_nonpos hsw hfx hfβ' hdesc_neg hnonpos_neg
  rw [isAscentDirection_iff] at hasc
  rcases hneg with ⟨harm, ⟨_, hβ, hcurv⟩ | ⟨h2, _, _⟩⟩
  · refine ⟨?_, Or.inr ⟨hasc, neg_neg_of_pos hβ, ?_⟩⟩
    · simpa [neg_smul, smul_neg, inner_neg_right] using harm
    · rw [satisfiesAscentCurvature_iff_neg_descent, neg_neg]
      exact hcurv
  · exfalso
    rw [isAscentDirection_iff, inner_neg_right] at h2
    linarith

end SignedWolfeConditions

section ConvergencePredicates

/-! ### Zoutendijk and global convergence predicates -/

/-- Zoutendijk's summability condition (`\eqref{eq:zoutendijk}`):
`∑' k, cosineSimilarity f (x k) (p k) ^ 2 * ‖∇ f (x k)‖ ^ 2` converges (`Summable`). -/
def SatisfiesZoutendijk (f : E → ℝ) (x p : ℕ → E) : Prop :=
  Summable (fun k : ℕ ↦ cosineSimilarity f (x k) (p k) ^ 2 * ‖∇ f (x k)‖ ^ 2)

/-- Definitional unfolding of `SatisfiesZoutendijk`. -/
theorem satisfiesZoutendijk_def (f : E → ℝ) (x p : ℕ → E) :
    SatisfiesZoutendijk f x p =
      Summable (fun k : ℕ ↦ cosineSimilarity f (x k) (p k) ^ 2 * ‖∇ f (x k)‖ ^ 2) := rfl

@[simp, grind =]
theorem satisfiesZoutendijk_iff (f : E → ℝ) (x p : ℕ → E) :
    SatisfiesZoutendijk f x p ↔
      Summable (fun k : ℕ ↦ cosineSimilarity f (x k) (p k) ^ 2 * ‖∇ f (x k)‖ ^ 2) := Iff.rfl

/-- Zoutendijk's condition implies `cosineSimilarity f (x k) (p k) ^ 2 * ‖∇ f (x k)‖ ^ 2 → 0`. -/
theorem SatisfiesZoutendijk.tendsto_zero {f : E → ℝ} {x p : ℕ → E}
    (h : SatisfiesZoutendijk f x p) :
    Tendsto (fun k : ℕ ↦ cosineSimilarity f (x k) (p k) ^ 2 * ‖∇ f (x k)‖ ^ 2) atTop (𝓝 0) :=
  h.tendsto_atTop_zero

/-- Convergence of the full gradient norm sequence `‖∇ f (x k)‖ → 0` (Appendix B line 281). -/
def TendstoGradientZero (f : E → ℝ) (x : ℕ → E) : Prop :=
  Tendsto (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop (𝓝 0)

/-- Definitional unfolding of `TendstoGradientZero`. -/
theorem tendstoGradientZero_def (f : E → ℝ) (x : ℕ → E) :
    TendstoGradientZero f x = Tendsto (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop (𝓝 0) := rfl

@[simp, grind =]
theorem tendstoGradientZero_iff (f : E → ℝ) (x : ℕ → E) :
    TendstoGradientZero f x ↔ Tendsto (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop (𝓝 0) := Iff.rfl

/-- Global convergence (`\eqref{eq:globally_convergent}`): `liminf_{k → ∞} ‖∇ f (x k)‖ = 0`. -/
def IsGloballyConvergent (f : E → ℝ) (x : ℕ → E) : Prop :=
  Filter.liminf (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop = 0

/-- Definitional unfolding of `IsGloballyConvergent`. -/
theorem isGloballyConvergent_def (f : E → ℝ) (x : ℕ → E) :
    IsGloballyConvergent f x = (Filter.liminf (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop = 0) := rfl

@[simp, grind =]
theorem isGloballyConvergent_iff (f : E → ℝ) (x : ℕ → E) :
    IsGloballyConvergent f x ↔ Filter.liminf (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop = 0 := Iff.rfl

/-- Full gradient convergence `‖∇ f (x k)‖ → 0` implies global convergence
`liminf_{k → ∞} ‖∇ f (x k)‖ = 0`. -/
theorem TendstoGradientZero.isGloballyConvergent {f : E → ℝ} {x : ℕ → E}
    (h : TendstoGradientZero f x) : IsGloballyConvergent f x :=
  h.liminf_eq

end ConvergencePredicates

end Papers.arxiv_2411_11224
