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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_11224.Convergence
public import Papers.arxiv_2411_11224.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Generalized `Wolfe±` Line Search (Algorithm 1), Existence, and Non-Vacuity Witnesses

Formalization of Appendix C (`\label{sec:app_wolfepm}`, Algorithm 1 `\label{alg:Wolfepm}`) of
*Don't Be So Positive: Negative Step Sizes in Second-Order Methods* (`arXiv:2411.11224v1`),
together with step-size existence along lines and concrete mixed ascent-descent witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Algorithm 1**:
  `Papers.arxiv_2411_11224.IsStandardWolfeOracle`,
  `Papers.arxiv_2411_11224.wolfePmStep`,
  `Papers.arxiv_2411_11224.wolfePmStep_of_descent`,
  `Papers.arxiv_2411_11224.wolfePmStep_of_ascent`,
  `Papers.arxiv_2411_11224.wolfePmStep_satisfiesSignedWolfe`,
  `Papers.arxiv_2411_11224.wolfePmStep_ne_zero`.
- **Signed Wolfe step-size existence & end-to-end convergence**:
  `Papers.arxiv_2411_11224.exists_satisfiesSignedWolfe_of_bddBelow`,
  `Papers.arxiv_2411_11224.wolfePm_global_convergence`.
- **Concrete non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `Papers.arxiv_2411_11224.ascent_step_witness_euclidean2`,
  `Papers.arxiv_2411_11224.signedWolfe_trajectory_witness_euclidean2`.

## Source correspondence

Read against `negativeStepSize.tex` (`arXiv:2411.11224v1`):
- Appendix C (`\label{sec:app_wolfepm}`, lines 285–301) and Algorithm 1 (`\label{alg:Wolfepm}`,
  lines 290–301): `IsStandardWolfeOracle`, `wolfePmStep`, `wolfePmStep_satisfiesSignedWolfe`,
  and `wolfePm_global_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_11224

open Filter Optimization
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

section AlgorithmWolfePm

/-! ### Algorithm 1 (`Wolfe±`) reduction to standard descent Wolfe line search -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Specification of a standard descent Wolfe line-search routine `wolfe : E → ℝ → ℝ` at `(f, x)`
with parameters `(c₁, c₂)` and maximum step length `αMax`: whenever `d` is a descent direction
(`IsDescentDirection f x d`), `β = wolfe d αMax` is strictly positive and satisfies the Armijo
(`\eqref{eq:Armijo}`) and descent Wolfe curvature (`\eqref{eq:Wolfe}`) conditions. -/
def IsStandardWolfeOracle (f : E → ℝ) (x : E) (c₁ c₂ αMax : ℝ)
    (wolfe : E → ℝ → ℝ) : Prop :=
  ∀ d : E, IsDescentDirection f x d →
    0 < wolfe d αMax ∧
      SatisfiesSignedArmijo f x d c₁ (wolfe d αMax) ∧
      SatisfiesDescentCurvature f x d c₂ (wolfe d αMax)

/-- Definitional unfolding of `IsStandardWolfeOracle`. -/
theorem isStandardWolfeOracle_def (f : E → ℝ) (x : E) (c₁ c₂ αMax : ℝ)
    (wolfe : E → ℝ → ℝ) :
    IsStandardWolfeOracle f x c₁ c₂ αMax wolfe =
      (∀ d : E, IsDescentDirection f x d →
        0 < wolfe d αMax ∧
          SatisfiesSignedArmijo f x d c₁ (wolfe d αMax) ∧
          SatisfiesDescentCurvature f x d c₂ (wolfe d αMax)) := rfl

@[simp, grind =]
theorem isStandardWolfeOracle_iff (f : E → ℝ) (x : E) (c₁ c₂ αMax : ℝ)
    (wolfe : E → ℝ → ℝ) :
    IsStandardWolfeOracle f x c₁ c₂ αMax wolfe ↔
      ∀ d : E, IsDescentDirection f x d →
        0 < wolfe d αMax ∧
          SatisfiesSignedArmijo f x d c₁ (wolfe d αMax) ∧
          SatisfiesDescentCurvature f x d c₂ (wolfe d αMax) := Iff.rfl

/-- **Algorithm 1**: generalized `Wolfe±` step-size selection built from
a standard descent Wolfe routine `wolfe : E → ℝ → ℝ`. If `⟪∇ f x, p⟫_ℝ < 0`, it returns
`wolfe p αMax`; otherwise it negates `p`, calls `wolfe (-p) αMax`, and negates the returned
step size. -/
noncomputable def wolfePmStep (f : E → ℝ) (wolfe : E → ℝ → ℝ) (x p : E) (αMax : ℝ) : ℝ :=
  if ⟪∇ f x, p⟫_ℝ < 0 then wolfe p αMax else -wolfe (-p) αMax

/-- Definitional unfolding of `wolfePmStep`. -/
theorem wolfePmStep_def (f : E → ℝ) (wolfe : E → ℝ → ℝ) (x p : E) (αMax : ℝ) :
    wolfePmStep f wolfe x p αMax =
      if ⟪∇ f x, p⟫_ℝ < 0 then wolfe p αMax else -wolfe (-p) αMax := rfl

/-- On a descent direction `IsDescentDirection f x p`, `wolfePmStep` returns `wolfe p αMax`. -/
theorem wolfePmStep_of_descent {f : E → ℝ} {wolfe : E → ℝ → ℝ} {x p : E} {αMax : ℝ}
    (hdesc : IsDescentDirection f x p) :
    wolfePmStep f wolfe x p αMax = wolfe p αMax := by
  rw [isDescentDirection_iff] at hdesc
  rw [wolfePmStep_def]
  split_ifs
  rfl

/-- On an ascent direction `IsAscentDirection f x p`, `wolfePmStep` returns
`-wolfe (-p) αMax`. -/
theorem wolfePmStep_of_ascent {f : E → ℝ} {wolfe : E → ℝ → ℝ} {x p : E} {αMax : ℝ}
    (hasc : IsAscentDirection f x p) :
    wolfePmStep f wolfe x p αMax = -wolfe (-p) αMax := by
  rw [isAscentDirection_iff] at hasc
  rw [wolfePmStep_def]
  split_ifs with hlt
  · linarith
  · rfl

/-- **Soundness of Algorithm 1**: given any valid standard descent Wolfe
oracle `wolfe` at `(f, x)` and any direction `p` not orthogonal to `∇ f x` (`⟪∇ f x, p⟫_ℝ ≠ 0`),
the step size returned by `wolfePmStep` satisfies `SatisfiesSignedWolfe f x p c₁ c₂`. -/
theorem wolfePmStep_satisfiesSignedWolfe {f : E → ℝ} {wolfe : E → ℝ → ℝ} {x p : E}
    {c₁ c₂ αMax : ℝ}
    (horacle : IsStandardWolfeOracle f x c₁ c₂ αMax wolfe)
    (hinner : ⟪∇ f x, p⟫_ℝ ≠ 0) :
    SatisfiesSignedWolfe f x p c₁ c₂ (wolfePmStep f wolfe x p αMax) := by
  rcases lt_trichotomy ⟪∇ f x, p⟫_ℝ 0 with hlt | heq | hgt
  · have hdesc : IsDescentDirection f x p := hlt
    rw [wolfePmStep_of_descent hdesc]
    obtain ⟨hpos, harm, hcurv⟩ := horacle p hdesc
    exact ⟨harm, Or.inl ⟨hdesc, hpos, hcurv⟩⟩
  · exact absurd heq hinner
  · have hasc : IsAscentDirection f x p := hgt
    have hdesc_neg : IsDescentDirection f x (-p) := (isDescentDirection_neg_iff f x p).mpr hasc
    rw [wolfePmStep_of_ascent hasc]
    obtain ⟨hpos, harm_neg, hcurv_neg⟩ := horacle (-p) hdesc_neg
    refine ⟨?_, Or.inr ⟨hasc, neg_neg_of_pos hpos, ?_⟩⟩
    · rw [← satisfiesSignedArmijo_neg_neg, neg_neg]
      exact harm_neg
    · rw [satisfiesAscentCurvature_iff_neg_descent, neg_neg]
      exact hcurv_neg

/-- The step size produced by `wolfePmStep` on any non-orthogonal direction is nonzero. -/
theorem wolfePmStep_ne_zero {f : E → ℝ} {wolfe : E → ℝ → ℝ} {x p : E}
    {c₁ c₂ αMax : ℝ}
    (horacle : IsStandardWolfeOracle f x c₁ c₂ αMax wolfe)
    (hinner : ⟪∇ f x, p⟫_ℝ ≠ 0) :
    wolfePmStep f wolfe x p αMax ≠ 0 :=
  (wolfePmStep_satisfiesSignedWolfe horacle hinner).ne_zero

/-- **End-to-end global convergence of `Wolfe±` methods**: any algorithm
`x (k + 1) = x k + α k • p k` whose directions satisfy `NotOrthogonalToGradient f (x k) (p k) δ`
(`0 < δ`) and whose step sizes are chosen via Algorithm 1 `wolfePmStep` satisfies Zoutendijk's
condition, `‖∇ f (x k)‖ → 0`, and global convergence. -/
theorem wolfePm_global_convergence {f : E → ℝ} {N : Set E} {x p : ℕ → E}
    {wolfe : ℕ → E → ℝ → ℝ} {αMax : ℕ → ℝ} {c₁ c₂ L δ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hL : 0 < L) (hδ : 0 < δ)
    (hbdd : BddBelow (Set.range f))
    (hsub : sublevelSet f (x 0) ⊆ N)
    (hlip : ∀ u ∈ N, ∀ v ∈ N, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnonorth : ∀ k, NotOrthogonalToGradient f (x k) (p k) δ)
    (horacle : ∀ k, IsStandardWolfeOracle f (x k) c₁ c₂ (αMax k) (wolfe k))
    (hstep : ∀ k, x (k + 1) = x k + wolfePmStep f (wolfe k) (x k) (p k) (αMax k) • p k) :
    SatisfiesZoutendijk f x p ∧ TendstoGradientZero f x ∧ IsGloballyConvergent f x := by
  refine prop_global_convergence hc₁ hc₂ hL hδ hbdd hsub hlip hstep hnonorth fun k ↦ ?_
  have hinner : ⟪∇ f (x k), p k⟫_ℝ ≠ 0 := ((hnonorth k).ne_zero hδ).2.2
  exact wolfePmStep_satisfiesSignedWolfe (horacle k) hinner

end AlgorithmWolfePm

section StepSizeExistence

/-! ### Existence of signed Wolfe step sizes along lines -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma exists_descent_signedWolfe_of_bddBelow {f : E → ℝ} {x d : E} {c₁ c₂ : ℝ}
    (hf : Differentiable ℝ f)
    (hbdd : BddBelow ((fun t : ℝ ↦ f (x + t • d)) '' Set.Ici 0))
    (hdesc : IsDescentDirection f x d)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂_lt : c₂ < 1) :
    ∃ α > 0, SatisfiesSignedArmijo f x d c₁ α ∧ SatisfiesDescentCurvature f x d c₂ α := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • d)
  have hd_all : ∀ t : ℝ, HasDerivAt φ ⟪∇ f (x + t • d), d⟫_ℝ t := fun t ↦
    hasDerivAt_line_eq_inner_gradient (hf (x + t • d))
  have hdiff_all : Differentiable ℝ φ := fun t ↦ (hd_all t).differentiableAt
  have hdesc_val : ⟪∇ f x, d⟫_ℝ < 0 := (isDescentDirection_iff f x d).mp hdesc
  have hd0 : deriv φ 0 < 0 := by
    have h0 := (hd_all 0).deriv
    simp only [zero_smul, add_zero] at h0
    rwa [h0]
  obtain ⟨α, hα, harm, hderiv_eq⟩ := exists_strictArmijo_and_deriv_eq_of_bddBelow
    hdiff_all.continuous.continuousOn (hdiff_all 0) (fun t _ ↦ hdiff_all t)
    hbdd hd0 hc₁ (lt_of_le_of_lt hc₁₂ hc₂_lt)
  have h0 := (hd_all 0).deriv
  simp only [zero_smul, add_zero] at h0
  have hα_deriv : ⟪∇ f (x + α • d), d⟫_ℝ = c₁ * ⟪∇ f x, d⟫_ℝ := by
    rw [← (hd_all α).deriv, hderiv_eq, h0]
  refine ⟨α, hα, ?_, ?_, ?_⟩
  · rw [satisfiesSignedArmijo_iff]
    have harm' : φ α ≤ φ 0 + c₁ * α * deriv φ 0 := harm.le
    simpa only [φ, zero_smul, add_zero, h0] using harm'
  · rw [hα_deriv]
    exact mul_nonpos_of_nonneg_of_nonpos hc₁.le hdesc_val.le
  · rw [hα_deriv]
    exact mul_le_mul_of_nonpos_right hc₁₂ hdesc_val.le

/-- **Existence of signed Wolfe step sizes**: for any Fréchet differentiable function `f : E → ℝ`
bounded below along `{x + t • p | t : ℝ}`, constants `0 < c₁ ≤ c₂ < 1`, and any non-orthogonal
direction `p` (`⟪∇ f x, p⟫_ℝ ≠ 0`), there exists a nonzero step size `α ≠ 0` satisfying
`SatisfiesSignedWolfe f x p c₁ c₂ α` (`α > 0` in the descent case and `α < 0` in the ascent
case). -/
theorem exists_satisfiesSignedWolfe_of_bddBelow {f : E → ℝ} {x p : E} {c₁ c₂ : ℝ}
    (hf : Differentiable ℝ f)
    (hbdd : BddBelow (Set.range (fun t : ℝ ↦ f (x + t • p))))
    (hinner : ⟪∇ f x, p⟫_ℝ ≠ 0)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂_lt : c₂ < 1) :
    ∃ α : ℝ, α ≠ 0 ∧ SatisfiesSignedWolfe f x p c₁ c₂ α := by
  rcases lt_trichotomy ⟪∇ f x, p⟫_ℝ 0 with hlt | heq | hgt
  · have hdesc : IsDescentDirection f x p := hlt
    have hbdd_pos : BddBelow ((fun t : ℝ ↦ f (x + t • p)) '' Set.Ici 0) :=
      hbdd.mono (Set.image_subset_range _ _)
    obtain ⟨α, hα, harm, hcurv⟩ :=
      exists_descent_signedWolfe_of_bddBelow hf hbdd_pos hdesc hc₁ hc₁₂ hc₂_lt
    exact ⟨α, hα.ne', harm, Or.inl ⟨hdesc, hα, hcurv⟩⟩
  · exact absurd heq hinner
  · have hasc : IsAscentDirection f x p := hgt
    have hdesc_neg : IsDescentDirection f x (-p) := (isDescentDirection_neg_iff f x p).mpr hasc
    have hbdd_neg : BddBelow ((fun t : ℝ ↦ f (x + t • (-p))) '' Set.Ici 0) := by
      refine hbdd.mono ?_
      rintro y ⟨t, _, rfl⟩
      exact ⟨-t, by simp [neg_smul, smul_neg]⟩
    obtain ⟨β, hβ, harm_neg, hcurv_neg⟩ :=
      exists_descent_signedWolfe_of_bddBelow hf hbdd_neg hdesc_neg hc₁ hc₁₂ hc₂_lt
    refine ⟨-β, neg_ne_zero.mpr hβ.ne', ?_, Or.inr ⟨hasc, neg_neg_of_pos hβ, ?_⟩⟩
    · rw [← satisfiesSignedArmijo_neg_neg, neg_neg]
      exact harm_neg
    · rw [satisfiesAscentCurvature_iff_neg_descent, neg_neg]
      exact hcurv_neg

end StepSizeExistence

section NonVacuityWitnesses

/-! ### Concrete non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

private lemma hasGradientAt_half_norm_sq_e2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := h1.const_mul (1 / 2 : ℝ)
  have hsmul : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x := by
    ext v
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hsmul ▸ h2

private lemma gradient_half_norm_sq_e2 (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x :=
  (hasGradientAt_half_norm_sq_e2 x).gradient

/-- **Positive ascent-step non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: for the smooth
quadratic objective `f z = (1 / 2) * ‖z‖ ^ 2` at `x₀ = (1, 0)` with ascent search direction
`p₀ = (1, 0)` (`⟪∇ f x₀, p₀⟫_ℝ = 1 > 0`), the negative step size `α₀ = -1 / 2 < 0` satisfies
`SatisfiesSignedWolfe f x₀ p₀ (1 / 4) (3 / 4) (-1 / 2)`. -/
theorem ascent_step_witness_euclidean2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let p₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsAscentDirection f x₀ p₀ ∧ (-1 / 2 : ℝ) < 0 ∧
      SatisfiesSignedWolfe f x₀ p₀ (1 / 4) (3 / 4) (-1 / 2) := by
  intro f x₀ p₀
  have hgrad : ∀ z, ∇ f z = z := gradient_half_norm_sq_e2
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hinner0 : ⟪∇ f x₀, p₀⟫_ℝ = 1 := by
    rw [hgrad]
    simp [x₀, p₀]
  have hstep_pt : x₀ + (-1 / 2 : ℝ) • p₀ = (1 / 2 : ℝ) • x₀ := by
    simp only [x₀, p₀]
    module
  have hinner1 : ⟪∇ f (x₀ + (-1 / 2 : ℝ) • p₀), p₀⟫_ℝ = 1 / 2 := by
    rw [hgrad, hstep_pt, real_inner_smul_left]
    simp [x₀, p₀]
  have hasc : IsAscentDirection f x₀ p₀ := by
    rw [isAscentDirection_iff, hinner0]
    norm_num
  refine ⟨hasc, by norm_num, ?_, Or.inr ⟨hasc, by norm_num, ?_, ?_⟩⟩
  · rw [satisfiesSignedArmijo_iff, hinner0]
    have hf0 : f x₀ = 1 / 2 := by simp [f, hx₀_norm]
    have hf1 : f (x₀ + (-1 / 2 : ℝ) • p₀) = 1 / 8 := by
      rw [hstep_pt]
      simp only [f, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hx₀_norm]
      norm_num
    linarith
  · rw [hinner1]
    norm_num
  · rw [hinner1, hinner0]
    norm_num

/-- **Joint non-vacuity witness for Proposition 1 on `EuclideanSpace ℝ (Fin 2)`**: an alternating
ascent-descent Newton/anti-Newton trajectory `x k = ((1 / 2) ^ k) • e₀` with alternating
descent/ascent directions `p k = ((-1) ^ (k + 1) * (1 / 2) ^ k) • e₀` and alternating
positive/negative step sizes `α k = ((-1) ^ k) * (1 / 2)` satisfies every hypothesis of
`prop_global_convergence_euclidean` jointly on `f z = (1 / 2) * ‖z‖ ^ 2`. -/
theorem signedWolfe_trajectory_witness_euclidean2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((1 / 2 : ℝ) ^ k) • e₀
    let p : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ ((-1 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k) • e₀
    let α : ℕ → ℝ := fun k ↦ ((-1 : ℝ) ^ k) * (1 / 2 : ℝ)
    BddBelow (Set.range f) ∧
      sublevelSet f (x 0) ⊆ Set.univ ∧
      (∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
          ‖∇ f u - ∇ f v‖ ≤ (1 : ℝ) * ‖u - v‖) ∧
      (∀ k, x (k + 1) = x k + α k • p k) ∧
      (∀ k, NotOrthogonalToGradient f (x k) (p k) 1) ∧
      (∀ k, SatisfiesSignedWolfe f (x k) (p k) (1 / 4) (3 / 4) (α k)) := by
  intro f e₀ x p α
  have hgrad : ∀ z, ∇ f z = z := gradient_half_norm_sq_e2
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have hneg1_sq : ∀ k : ℕ, ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := fun k ↦ by
    rw [← mul_pow]
    norm_num
  have hstep : ∀ k, x (k + 1) = x k + α k • p k := by
    intro k
    simp only [x, p, α, smul_smul, ← add_smul]
    congr 1
    calc (1 / 2 : ℝ) ^ (k + 1)
        = (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring
      _ = (1 / 2 : ℝ) ^ k + (((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k)) * (-1 / 2 : ℝ) *
            (1 / 2 : ℝ) ^ k := by rw [hneg1_sq k]; ring
      _ = (1 / 2 : ℝ) ^ k + ((-1 : ℝ) ^ k * (1 / 2 : ℝ)) *
            ((-1 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k) := by rw [pow_succ (-1 : ℝ) k]; ring
  have hinner_k : ∀ k, ⟪∇ f (x k), p k⟫_ℝ = ((-1 : ℝ) ^ (k + 1)) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    intro k
    rw [hgrad]
    simp only [x, p, real_inner_smul_left, real_inner_smul_right, he₀_inner, mul_one]
    ring
  have hinner_next : ∀ k,
      ⟪∇ f (x k + α k • p k), p k⟫_ℝ =
        ((-1 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    intro k
    rw [← hstep k, hgrad]
    simp only [x, p, real_inner_smul_left, real_inner_smul_right, he₀_inner, mul_one]
    rw [pow_succ ((1 / 2 : ℝ)) k]
    ring
  refine ⟨⟨0, ?_⟩, Set.subset_univ _, ?_, hstep, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    dsimp [f]
    positivity
  · intro u _ v _
    rw [hgrad u, hgrad v, one_mul]
  · intro k
    rw [notOrthogonalToGradient_iff, cosineSimilarity_def, hinner_k k, hgrad]
    have hx_norm : ‖x k‖ = (1 / 2 : ℝ) ^ k := by
      simp only [x, norm_smul, norm_pow, he₀_norm, mul_one]
      norm_num
    have hp_norm : ‖p k‖ = (1 / 2 : ℝ) ^ k := by
      simp only [p, norm_smul, norm_mul, norm_pow, he₀_norm, mul_one]
      norm_num
    rw [hx_norm, hp_norm]
    have hpow_ne : ((1 / 2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have hdiv : -(((-1 : ℝ) ^ (k + 1)) * ((1 / 2 : ℝ) ^ k) ^ 2) /
        ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) = (-1 : ℝ) ^ k := by
      rw [pow_succ (-1 : ℝ) k]
      field_simp [hpow_ne]
    rw [hdiv, abs_pow, abs_neg, abs_one, one_pow]
  · intro k
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hsq_pos : (0 : ℝ) < ((1 / 2 : ℝ) ^ k) ^ 2 := sq_pos_of_pos hpow_pos
    have harm : SatisfiesSignedArmijo f (x k) (p k) (1 / 4) (α k) := by
      rw [satisfiesSignedArmijo_iff, ← hstep k, hinner_k k]
      have hfx : f (x k) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
        simp only [f, x, norm_smul, norm_pow, he₀_norm, mul_one]
        norm_num
      have hfx1 : f (x (k + 1)) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
        simp only [f, x, norm_smul, norm_pow, he₀_norm, mul_one]
        norm_num
      rw [hfx, hfx1]
      have heq_mul : (1 / 4 : ℝ) * α k * (((-1 : ℝ) ^ (k + 1)) * ((1 / 2 : ℝ) ^ k) ^ 2) =
          -(1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
        dsimp [α]
        calc (1 / 4 : ℝ) * ((-1 : ℝ) ^ k * (1 / 2 : ℝ)) *
              ((-1 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ k) ^ 2)
            = -(1 / 8 : ℝ) * (((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k)) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
              rw [pow_succ (-1 : ℝ) k]; ring
          _ = -(1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by rw [hneg1_sq k]; ring
      have hlhs : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 =
          (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
        rw [pow_succ]; ring
      rw [hlhs, heq_mul]
      linarith
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨harm, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [isDescentDirection_iff, hinner_k (m + m)]
        have h1 : (-1 : ℝ) ^ (m + m + 1) = -1 := by
          rw [pow_succ, ← two_mul, pow_mul]
          norm_num
        rw [h1]
        nlinarith
      · dsimp [α]
        have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
          rw [← two_mul, pow_mul]
          norm_num
        rw [h1]
        norm_num
      · rw [hinner_next (m + m)]
        have h1 : (-1 : ℝ) ^ (m + m + 1) = -1 := by
          rw [pow_succ, ← two_mul, pow_mul]
          norm_num
        rw [h1]
        nlinarith
      · rw [hinner_next (m + m), hinner_k (m + m)]
        have h1 : (-1 : ℝ) ^ (m + m + 1) = -1 := by
          rw [pow_succ, ← two_mul, pow_mul]
          norm_num
        rw [h1]
        nlinarith
    · refine ⟨harm, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [isAscentDirection_iff, hinner_k (2 * m + 1)]
        have h1 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
          have : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
          rw [this, pow_mul]
          norm_num
        rw [h1]
        nlinarith
      · dsimp [α]
        have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul]
          norm_num
        rw [h1]
        norm_num
      · rw [hinner_next (2 * m + 1)]
        have h1 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
          have : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
          rw [this, pow_mul]
          norm_num
        rw [h1]
        nlinarith
      · rw [hinner_next (2 * m + 1), hinner_k (2 * m + 1)]
        have h1 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
          have : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
          rw [this, pow_mul]
          norm_num
        rw [h1]
        nlinarith

end NonVacuityWitnesses

end Papers.arxiv_2411_11224
