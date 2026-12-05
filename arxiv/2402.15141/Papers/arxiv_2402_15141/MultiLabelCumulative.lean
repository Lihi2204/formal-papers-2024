module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "A note on the adjoint method for
   neural ordinary differential equation network", arXiv:2402.15141v1,
   https://arxiv.org/abs/2402.15141v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15141.MultiLabel

/-!
# Cumulative Multi-Label Adjoint Form, Superposition, and Section 6 Erratum

This module formalizes Section 6 of Pipi Hu, *"A note on the adjoint method for neural ordinary
differential equation network"* (`arXiv:2402.15141v1`, `main.tex:394-449`):

1. **Cumulative multi-interval Lagrange form** (`main.tex:408-442`, Eqs. (43)–(48)):
   - Cumulative Lagrange functional $J(\theta) = L(z(t_1), \dots, z(t_N)) +
     \sum_{i=1}^N \int_{t_0}^{t_i} a_i(s)(\dot{z}(s) - f(s, z(s), \theta(s)))\,ds$ with
     branch-indexed adjoint multipliers $a_i$ satisfying $\dot{a}_i = -a_i \circ_L f_z$ on
     $[t_0, t_i]$ and $a_i(t_i) = -L_{z(t_i)}$
     (`multiLabelCumulativeLagrangeCost`, `section6_cumulative_first_variation_decomposition`,
     `section6_cumulative_first_variation_eq_of_adjoint_ode`,
     `section6_cumulative_adjoint_gradient`, `section6_cumulative_adjoint_gradient_of_ode`,
     `hasFDerivAt_multiLabelCost_of_cumulative_adjoint_ode`).
   - Superposition equivalence (`section5_eq_section6_grad_of_ode`): on ODE trajectories, the
     repaired branch-indexed Section 6 cumulative gradient coincides identically with the Section 5
     piecewise jump-adjoint gradient.
2. **Algebraic Fubini identity and Section 6 counterexample** (`main.tex:444-449`, Eq. (49)):
   - Algebraic Fubini triangular-sum identity for a single unindexed integrand
     (`sum_cumulative_intervalIntegral_eq_weighted_sum`, Eq. (49)).
   - Counterexample (`section6_piecewise_reset_weighted_grad_counterexample`) showing that
     combining the triangular weights $(N - i)$ of Eq. (49) with a single unindexed multiplier
     $a(t)$ reset to $-L_{z(t_i)}$ on each subinterval $[t_{i-1}, t_i]$ overcounts earlier
     intervals ($2 \ne 1$ on $N = 2$, $\dot{z} = \theta$, $L(z_1, z_2) = z_1$), together with a
     joint non-vacuity witness (`section5_and_section6_instantiation_nonvacuous`).

## Main declarations

- `Papers.arxiv_2402_15141.multiLabelCumulativeLagrangeCost`: Section 6 cumulative functional.
- `Papers.arxiv_2402_15141.multiLabelCumulativeAdjointGradCLM`: Section 6 cumulative gradient.
- `Papers.arxiv_2402_15141.section6_cumulative_adjoint_gradient_of_ode`: Section 6 main theorem.
- `Papers.arxiv_2402_15141.section5_eq_section6_grad_of_ode`: equivalence between Section 5 and
  repaired Section 6 gradients.
- `Papers.arxiv_2402_15141.sum_cumulative_intervalIntegral_eq_weighted_sum`: Eq. (49) Fubini sum.
- `Papers.arxiv_2402_15141.section6_piecewise_reset_weighted_grad_counterexample`: refutation of
  the unindexed piecewise-reset interpretation of Eq. (49).
- `Papers.arxiv_2402_15141.section5_and_section6_instantiation_nonvacuous`: joint non-vacuity
  witness for Sections 5 and 6.

## Source correspondence

- Section 6 cumulative form (`main.tex:408-442`, Eqs. (43)–(48)) ↔
  `multiLabelCumulativeLagrangeCost`, `section6_cumulative_first_variation_decomposition`,
  `section6_cumulative_adjoint_gradient_of_ode`, `section5_eq_section6_grad_of_ode`
- Section 6 Eq. (49) (`main.tex:444-449`) ↔ `sum_cumulative_intervalIntegral_eq_weighted_sum`,
  `section6PiecewiseResetGrad`, `section6_piecewise_reset_weighted_grad_counterexample`

## Formalization Notes

See `README.md#formalization-notes` Item 1 for the Section 6 Eq. (49) (`main.tex:444-448`)
discrepancy, counterexample,
and branch-indexed repair.
-/

public section

namespace Papers.arxiv_2402_15141

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators

section Section6CumulativeMultiInterval

variable {N : ℕ} {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- **Equation (43)** (`main.tex:408-410`): Section 6 cumulative multi-interval Lagrange cost
functional $J(\theta) = L(z(t_1), \dots, z(t_N)) +
\sum_{i=1}^N \int_{t_0}^{t_i} a_i(s)(\dot{z}(s) - f(s, z(s), \theta(s)))\,ds$, where `a i` is the
adjoint multiplier branch on $[t_0, t_{i+1}]$. -/
noncomputable def multiLabelCumulativeLagrangeCost (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ : ℝ → Θ) (z z' : ℝ → Z) : ℝ :=
  multiLabelCost L t z +
    ∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' s - f s (z s) (θ s))

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
@[simp]
theorem multiLabelCumulativeLagrangeCost_apply (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ : ℝ → Θ) (z z' : ℝ → Z) :
    multiLabelCumulativeLagrangeCost L f a t θ z z' =
      multiLabelCost L t z +
        ∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' s - f s (z s) (θ s)) := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
theorem multiLabelCumulativeLagrangeCost_def (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ : ℝ → Θ) (z z' : ℝ → Z) :
    multiLabelCumulativeLagrangeCost L f a t θ z z' =
      multiLabelCost L t z +
        ∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' s - f s (z s) (θ s)) := by rfl

/-- Section 6 cumulative Lagrange cost functional for a time-independent parameter
$\theta(s) \equiv \theta \in \Theta$ (`main.tex:439`). -/
noncomputable def multiLabelCumulativeLagrangeCostConst (L : (Fin N → Z) → ℝ)
    (f : ℝ → Z → Θ → Z) (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (θ : Θ) (z z' : ℝ → Z) : ℝ :=
  multiLabelCumulativeLagrangeCost L f a t (fun _ ↦ θ) z z'

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
@[simp]
theorem multiLabelCumulativeLagrangeCostConst_apply (L : (Fin N → Z) → ℝ)
    (f : ℝ → Z → Θ → Z) (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (θ : Θ) (z z' : ℝ → Z) :
    multiLabelCumulativeLagrangeCostConst L f a t θ z z' =
      multiLabelCost L t z +
        ∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' s - f s (z s) θ) := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
theorem multiLabelCumulativeLagrangeCostConst_def (L : (Fin N → Z) → ℝ)
    (f : ℝ → Z → Θ → Z) (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (θ : Θ) (z z' : ℝ → Z) :
    multiLabelCumulativeLagrangeCostConst L f a t θ z z' =
      multiLabelCumulativeLagrangeCost L f a t (fun _ ↦ θ) z z' := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Along any trajectory satisfying $\dot{z}(s) = f(s, z(s), \theta(s))$ on $[t_0, t_{i+1}]$ for
each $i$, the Section 6 cumulative Lagrange cost coincides with `multiLabelCost L t z`. -/
theorem multiLabelCumulativeLagrangeCost_eq_multiLabelCost_of_ode (L : (Fin N → Z) → ℝ)
    (f : ℝ → Z → Θ → Z) (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (θ : ℝ → Θ) (z z' : ℝ → Z)
    (hode : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), z' s = f s (z s) (θ s)) :
    multiLabelCumulativeLagrangeCost L f a t θ z z' = multiLabelCost L t z := by
  simp only [multiLabelCumulativeLagrangeCost_apply]
  have hsum : (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' s - f s (z s) (θ s))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hint : (∫ s in t 0..t i.succ, a i s (z' s - f s (z s) (θ s))) =
        ∫ _ in t 0..t i.succ, (0 : ℝ) :=
      integral_congr fun s hs ↦ by rw [hode i s hs, sub_self, map_zero]
    rw [hint, intervalIntegral.integral_zero]
  rw [hsum, add_zero]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (44)** (`main.tex:414-420`): Three-term decomposition of the Section 6 cumulative
Lagrange cost difference $J(\theta) - J(\theta^*)$. -/
theorem multiLabelCumulativeLagrangeCost_sub (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ θ_star : ℝ → Θ)
    (z z' z_star z_star' : ℝ → Z)
    (h1 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (z' s)) volume (t 0) (t i.succ))
    (h2 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (f s (z s) (θ s)))
      volume (t 0) (t i.succ))
    (h3 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (z_star' s))
      volume (t 0) (t i.succ))
    (h4 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (f s (z_star s) (θ_star s)))
      volume (t 0) (t i.succ)) :
    multiLabelCumulativeLagrangeCost L f a t θ z z' -
        multiLabelCumulativeLagrangeCost L f a t θ_star z_star z_star' =
      (multiLabelCost L t z - multiLabelCost L t z_star) +
        (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' s - z_star' s)) -
        (∑ i : Fin N, ∫ s in t 0..t i.succ,
          a i s (f s (z s) (θ s) - f s (z_star s) (θ_star s))) := by
  simp only [multiLabelCumulativeLagrangeCost_apply]
  have hsub : ∀ i : Fin N,
      (∫ s in t 0..t i.succ, a i s (z' s - f s (z s) (θ s))) -
        (∫ s in t 0..t i.succ, a i s (z_star' s - f s (z_star s) (θ_star s))) =
      (∫ s in t 0..t i.succ, a i s (z' s - z_star' s)) -
        (∫ s in t 0..t i.succ,
          a i s (f s (z s) (θ s) - f s (z_star s) (θ_star s))) := by
    intro i
    simp only [map_sub]
    rw [integral_sub (h1 i) (h2 i), integral_sub (h3 i) (h4 i),
      integral_sub (h1 i) (h3 i), integral_sub (h2 i) (h4 i)]
    ring
  calc
    (multiLabelCost L t z +
        ∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' s - f s (z s) (θ s))) -
      (multiLabelCost L t z_star +
        ∑ i : Fin N, ∫ s in t 0..t i.succ,
          a i s (z_star' s - f s (z_star s) (θ_star s)))
      = (multiLabelCost L t z - multiLabelCost L t z_star) +
          ∑ i : Fin N,
            ((∫ s in t 0..t i.succ, a i s (z' s - f s (z s) (θ s))) -
              (∫ s in t 0..t i.succ,
                a i s (z_star' s - f s (z_star s) (θ_star s)))) := by
        rw [Finset.sum_sub_distrib]; ring
    _ = (multiLabelCost L t z - multiLabelCost L t z_star) +
          (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' s - z_star' s)) -
          (∑ i : Fin N, ∫ s in t 0..t i.succ,
            a i s (f s (z s) (θ s) - f s (z_star s) (θ_star s))) := by
        simp only [hsub, Finset.sum_sub_distrib]; ring

/-- **Equation (45)** (`main.tex:423-429`): First-variation decomposition of the Section 6
cumulative Lagrange cost functional. Note that `main.tex:425` has a minor typographical slip
writing $\eta(t)$ instead of $\eta(t_i)$ in $\sum_{i=1}^N (a_i(t_i) + L_{z(t_i)})\epsilon\eta(t_i)$.
-/
theorem section6_cumulative_first_variation_decomposition
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {η η' : ℝ → Z} {ζ : ℝ → Θ}
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hη : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), HasDerivAt η (η' s) s)
    (hη₀ : η (t 0) = 0)
    (hia : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (η s)) volume (t 0) (t i.succ))
    (hiη : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (η' s)) volume (t 0) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fz s (η s)))
      volume (t 0) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fθ s (ζ s)))
      volume (t 0) (t i.succ)) :
    (∑ i : Fin N, Lz i (η (t i.succ))) +
        (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (η' s)) -
        (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fz s (η s) + fθ s (ζ s))) =
      (∑ i : Fin N, (a i (t i.succ) + Lz i) (η (t i.succ))) -
        (∑ i : Fin N, ∫ s in t 0..t i.succ, (a' i s + a i s ∘L fz s) (η s)) -
        (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fθ s (ζ s))) := by
  have hterm : ∀ i : Fin N,
      Lz i (η (t i.succ)) + (∫ s in t 0..t i.succ, a i s (η' s)) -
        (∫ s in t 0..t i.succ, a i s (fz s (η s) + fθ s (ζ s))) =
      (a i (t i.succ) + Lz i) (η (t i.succ)) -
        (∫ s in t 0..t i.succ, (a' i s + a i s ∘L fz s) (η s)) -
        (∫ s in t 0..t i.succ, a i s (fθ s (ζ s))) :=
    fun i ↦ lagrangeCost_first_variation_decomposition
      (ha i) (hη i) hη₀ (hia i) (hiη i) (hifz i) (hifθ i)
  calc
    (∑ i : Fin N, Lz i (η (t i.succ))) +
        (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (η' s)) -
        (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fz s (η s) + fθ s (ζ s)))
      = ∑ i : Fin N, (Lz i (η (t i.succ)) + (∫ s in t 0..t i.succ, a i s (η' s)) -
          (∫ s in t 0..t i.succ, a i s (fz s (η s) + fθ s (ζ s)))) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (∑ i : Fin N, (a i (t i.succ) + Lz i) (η (t i.succ))) -
          (∑ i : Fin N, ∫ s in t 0..t i.succ, (a' i s + a i s ∘L fz s) (η s)) -
          (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fθ s (ζ s))) := by
        simp only [hterm, Finset.sum_sub_distrib]

/-- Cumulative first variation $-\sum_{i=1}^N \int_{t_0}^{t_i} a_i(s)(f_\theta(s)\zeta(s))\,ds$
(`main.tex:436-438`). -/
noncomputable def multiLabelCumulativeAdjointGradVariation (fθ : ℝ → Θ →L[ℝ] Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (ζ : ℝ → Θ) : ℝ :=
  -∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fθ s (ζ s))

@[simp]
theorem multiLabelCumulativeAdjointGradVariation_apply (fθ : ℝ → Θ →L[ℝ] Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (ζ : ℝ → Θ) :
    multiLabelCumulativeAdjointGradVariation fθ a t ζ =
      -∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fθ s (ζ s)) := by rfl

theorem multiLabelCumulativeAdjointGradVariation_def (fθ : ℝ → Θ →L[ℝ] Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (ζ : ℝ → Θ) :
    multiLabelCumulativeAdjointGradVariation fθ a t ζ =
      -∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fθ s (ζ s)) := by rfl

/-- **Equation (48)** (`\label{eq.lossg}`, `main.tex:440-442`): Section 6 cumulative multi-label
adjoint gradient $-\sum_{i=1}^N \int_{t_0}^{t_i} a_i(s) \circ_L f_\theta(s)\,ds \in
\Theta \toL[\mathbb{R}] \mathbb{R}$. -/
noncomputable def multiLabelCumulativeAdjointGradCLM (fθ : ℝ → Θ →L[ℝ] Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) : Θ →L[ℝ] ℝ :=
  -∑ i : Fin N, ∫ s in t 0..t i.succ, a i s ∘L fθ s

theorem multiLabelCumulativeAdjointGradCLM_def (fθ : ℝ → Θ →L[ℝ] Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) :
    multiLabelCumulativeAdjointGradCLM fθ a t =
      -∑ i : Fin N, ∫ s in t 0..t i.succ, a i s ∘L fθ s := by rfl

@[simp]
theorem multiLabelCumulativeAdjointGradCLM_apply {fθ : ℝ → Θ →L[ℝ] Z}
    {a : Fin N → ℝ → Z →L[ℝ] ℝ} {t : Fin (N + 1) → ℝ}
    (hint : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fθ s) volume (t 0) (t i.succ))
    (ζ : Θ) :
    multiLabelCumulativeAdjointGradCLM fθ a t ζ =
      -∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fθ s ζ) := by
  simp only [multiLabelCumulativeAdjointGradCLM_def, neg_apply, sum_apply, neg_inj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.intervalIntegral_apply (hint i) ζ]
  rfl

/-- **Equations (46)–(47)** (`main.tex:431-438`): When each branch $a_i$ satisfies the backward
adjoint ODE $\dot{a}_i(s) = -(a_i(s) \circ_L f_z(s))$ on $[t_0, t_{i+1}]$ with terminal condition
$a_i(t_{i+1}) = -L_{z(t_{i+1})}$, the first variation of the cumulative Lagrange cost reduces to
`multiLabelCumulativeAdjointGradVariation fθ a t ζ`. -/
theorem section6_cumulative_first_variation_eq_of_adjoint_ode
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {η η' : ℝ → Z} {ζ : ℝ → Θ}
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hη : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), HasDerivAt η (η' s) s)
    (hη₀ : η (t 0) = 0)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), a' i s = adjointRhs fz (a i) s)
    (hadj_tf : ∀ i : Fin N, a i (t i.succ) = -Lz i)
    (hia : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (η s)) volume (t 0) (t i.succ))
    (hiη : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (η' s)) volume (t 0) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fz s (η s)))
      volume (t 0) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fθ s (ζ s)))
      volume (t 0) (t i.succ)) :
    (∑ i : Fin N, Lz i (η (t i.succ))) +
        (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (η' s)) -
        (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fz s (η s) + fθ s (ζ s))) =
      multiLabelCumulativeAdjointGradVariation fθ a t ζ := by
  rw [section6_cumulative_first_variation_decomposition ha hη hη₀ hia hiη hifz hifθ]
  have hbdry : (∑ i : Fin N, (a i (t i.succ) + Lz i) (η (t i.succ))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hadj_tf i, neg_add_cancel, zero_apply]
  have hint :
      (∑ i : Fin N, ∫ s in t 0..t i.succ, (a' i s + a i s ∘L fz s) (η s)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzero :
        (∫ s in t 0..t i.succ, (a' i s + a i s ∘L fz s) (η s)) =
          ∫ _ in t 0..t i.succ, (0 : ℝ) :=
      integral_congr fun s hs ↦ by
        rw [hadj_ode i s hs, adjointRhs_def, neg_add_cancel, zero_apply]
    rw [hzero, intervalIntegral.integral_zero]
  rw [hbdry, hint, sub_zero, zero_sub, multiLabelCumulativeAdjointGradVariation_apply]

/-- Directional $\epsilon$-derivative at $\epsilon = 0$ of the Section 6 cumulative Lagrange cost
under the branch-indexed cumulative adjoint equations (`main.tex:431-438`). -/
theorem hasDerivAt_multiLabelCumulativeLagrangeCost_perturbation
    {L : (Fin N → Z) → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {θ₀ ζ : ℝ → Θ} {z z' : ℝ → ℝ → Z} {η η' : ℝ → Z}
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hη : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), HasDerivAt η (η' s) s)
    (hη₀ : η (t 0) = 0)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), a' i s = adjointRhs fz (a i) s)
    (hadj_tf : ∀ i : Fin N, a i (t i.succ) = -Lz i)
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z 0 (t i.succ)))
    (hz : ∀ i : Fin N, HasDerivAt (fun ε : ℝ ↦ z ε (t i.succ)) (η (t i.succ)) 0)
    (hint_deriv : HasDerivAt
      (fun ε : ℝ ↦ ∑ i : Fin N, ∫ s in t 0..t i.succ,
        a i s (z' ε s - f s (z ε s) (paramPerturbation θ₀ ζ ε s)))
      ((∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (η' s)) -
        (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fz s (η s) + fθ s (ζ s)))) 0)
    (hia : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (η s)) volume (t 0) (t i.succ))
    (hiη : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (η' s)) volume (t 0) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fz s (η s)))
      volume (t 0) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fθ s (ζ s)))
      volume (t 0) (t i.succ)) :
    HasDerivAt
      (fun ε : ℝ ↦
        multiLabelCumulativeLagrangeCost L f a t (paramPerturbation θ₀ ζ ε) (z ε) (z' ε))
      (multiLabelCumulativeAdjointGradVariation fθ a t ζ) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ multiLabelCost L t (z ε))
      (∑ i : Fin N, Lz i (η (t i.succ))) 0 := by
    simpa only [sub_add_cancel] using
      (hasDerivAt_multiLabelCost_perturbation hL hz).add_const (multiLabelCost L t (z 0))
  have hsum := h1.add hint_deriv
  rw [← add_sub_assoc, section6_cumulative_first_variation_eq_of_adjoint_ode
    ha hη hη₀ hadj_ode hadj_tf hia hiη hifz hifθ] at hsum
  exact hsum

/-- **Section 6 Cumulative Adjoint Gradient Theorem** (general Lagrange form, `main.tex:431-442`,
Eqs. (46)–(48)): For a time-independent parameter $\theta \in \Theta$, when each branch $a_i$
solves $\dot{a}_i(s) = -(a_i(s) \circ_L f_z(s))$ across $[t_0, t_{i+1}]$ with terminal condition
$a_i(t_{i+1}) = -L_{z(t_{i+1})}$, the Fréchet derivative of
`multiLabelCumulativeLagrangeCostConst` at $\theta^*$ is
`multiLabelCumulativeAdjointGradCLM fθ a t`. -/
theorem section6_cumulative_adjoint_gradient
    {L : (Fin N → Z) → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {θ_star : Θ}
    {z z' : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z}
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hzθ_deriv : ∀ ζ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ),
      HasDerivAt (fun r ↦ zθ r ζ) (z'θ s ζ) s)
    (hzθ₀ : zθ (t 0) = 0)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), a' i s = adjointRhs fz (a i) s)
    (hadj_tf : ∀ i : Fin N, a i (t i.succ) = -Lz i)
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z θ_star (t i.succ)))
    (hz : ∀ i : Fin N, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star)
    (hint_fderiv : HasFDerivAt
      (fun θ ↦ ∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' θ s - f s (z θ s) θ))
      ((∑ i : Fin N, ∫ s in t 0..t i.succ, a i s ∘L z'θ s) -
        (∑ i : Fin N, ∫ s in t 0..t i.succ,
          (a i s ∘L fz s ∘L zθ s + a i s ∘L fθ s))) θ_star)
    (hia : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (zθ s ζ))
      volume (t 0) (t i.succ))
    (hiz' : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L z'θ s)
      volume (t 0) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fz s ∘L zθ s)
      volume (t 0) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fθ s)
      volume (t 0) (t i.succ)) :
    HasFDerivAt (fun θ ↦ multiLabelCumulativeLagrangeCostConst L f a t θ (z θ) (z' θ))
      (multiLabelCumulativeAdjointGradCLM fθ a t) θ_star := by
  have hL_comp := hasFDerivAt_multiLabelCost hL hz
  have htotal := hL_comp.add hint_fderiv
  refine htotal.congr_fderiv ?_
  ext ζ
  have hiη : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (z'θ s ζ))
      volume (t 0) (t i.succ) :=
    fun i ↦ ⟨(ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hiz' i).1,
      (ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hiz' i).2⟩
  have hifz_ζ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fz s (zθ s ζ)))
      volume (t 0) (t i.succ) :=
    fun i ↦ ⟨(ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hifz i).1,
      (ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hifz i).2⟩
  have hifθ_ζ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fθ s ζ))
      volume (t 0) (t i.succ) :=
    fun i ↦ ⟨(ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hifθ i).1,
      (ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hifθ i).2⟩
  simp only [add_apply, sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    multiLabelCumulativeAdjointGradCLM_apply hifθ]
  have hsum1 :
      (∑ i : Fin N, (∫ s in t 0..t i.succ, a i s ∘L z'θ s) ζ) =
        ∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z'θ s ζ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.intervalIntegral_apply (hiz' i) ζ]
    rfl
  have hsum2 :
      (∑ i : Fin N,
        (∫ s in t 0..t i.succ, (a i s ∘L fz s ∘L zθ s + a i s ∘L fθ s)) ζ) =
        ∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (fz s (zθ s ζ) + fθ s ζ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.intervalIntegral_apply ((hifz i).add (hifθ i)) ζ]
    refine integral_congr fun s _ ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
  have hη₀ : zθ (t 0) ζ = 0 := by simp [hzθ₀]
  have hcancel := section6_cumulative_first_variation_eq_of_adjoint_ode
    ha (hzθ_deriv ζ) hη₀ hadj_ode hadj_tf (hia ζ) hiη hifz_ζ hifθ_ζ
  simp only [multiLabelCumulativeAdjointGradVariation_apply] at hcancel
  rw [hsum1, hsum2, ← add_sub_assoc]
  exact hcancel

/-- **Section 6 Cumulative Adjoint Gradient Theorem on ODE trajectories** (`main.tex:431-442`,
Eqs. (46)–(48)): When $z(\theta, \cdot)$ satisfies the ODE constraint
$\dot{z}(\theta, s) = f(s, z(\theta, s), \theta)$ and $z_\theta(s)$ satisfies the variational ODE
$\dot{z}_\theta(s) = f_z(s) \circ_L z_\theta(s) + f_\theta(s)$ with $z_\theta(t_0) = 0$, the
Section 6 cumulative Lagrange cost has Fréchet derivative
`multiLabelCumulativeAdjointGradCLM fθ a t`. -/
theorem section6_cumulative_adjoint_gradient_of_ode
    {L : (Fin N → Z) → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {θ_star : Θ}
    {z z' : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z}
    (hode : ∀ θ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), z' θ s = f s (z θ s) θ)
    (hvar : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), z'θ s = fz s ∘L zθ s + fθ s)
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hzθ_deriv : ∀ ζ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ),
      HasDerivAt (fun r ↦ zθ r ζ) (z'θ s ζ) s)
    (hzθ₀ : zθ (t 0) = 0)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), a' i s = adjointRhs fz (a i) s)
    (hadj_tf : ∀ i : Fin N, a i (t i.succ) = -Lz i)
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z θ_star (t i.succ)))
    (hz : ∀ i : Fin N, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star)
    (hia : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (zθ s ζ))
      volume (t 0) (t i.succ))
    (hiz' : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L z'θ s)
      volume (t 0) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fz s ∘L zθ s)
      volume (t 0) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fθ s)
      volume (t 0) (t i.succ)) :
    HasFDerivAt (fun θ ↦ multiLabelCumulativeLagrangeCostConst L f a t θ (z θ) (z' θ))
      (multiLabelCumulativeAdjointGradCLM fθ a t) θ_star := by
  have hint_zero :
      (fun θ ↦ ∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' θ s - f s (z θ s) θ)) =
        fun _ ↦ (0 : ℝ) := by
    ext θ
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcongr : (∫ s in t 0..t i.succ, a i s (z' θ s - f s (z θ s) θ)) =
        ∫ _ in t 0..t i.succ, (0 : ℝ) :=
      integral_congr fun s hs ↦ by rw [hode θ i s hs, sub_self, map_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hfderiv_eq :
      (∑ i : Fin N, ∫ s in t 0..t i.succ, a i s ∘L z'θ s) -
        (∑ i : Fin N, ∫ s in t 0..t i.succ,
          (a i s ∘L fz s ∘L zθ s + a i s ∘L fθ s)) = 0 := by
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine integral_congr fun s hs ↦ ?_
    rw [hvar i s hs]
    ext ζ
    simp only [ContinuousLinearMap.comp_apply, add_apply, map_add]
  have hint_fderiv : HasFDerivAt
      (fun θ ↦ ∑ i : Fin N, ∫ s in t 0..t i.succ, a i s (z' θ s - f s (z θ s) θ))
      ((∑ i : Fin N, ∫ s in t 0..t i.succ, a i s ∘L z'θ s) -
        (∑ i : Fin N, ∫ s in t 0..t i.succ,
          (a i s ∘L fz s ∘L zθ s + a i s ∘L fθ s))) θ_star := by
    rw [hint_zero, hfderiv_eq]
    exact hasFDerivAt_const (0 : ℝ) θ_star
  exact section6_cumulative_adjoint_gradient ha hzθ_deriv hzθ₀ hadj_ode hadj_tf
    hL hz hint_fderiv hia hiz' hifz hifθ

/-- Under the hypotheses of `section6_cumulative_adjoint_gradient_of_ode`, the multi-label loss
$\theta \mapsto L(z(\theta, t_1), \dots, z(\theta, t_N))$ has Fréchet derivative
`multiLabelCumulativeAdjointGradCLM fθ a t` at $\theta^*$. -/
theorem hasFDerivAt_multiLabelCost_of_cumulative_adjoint_ode
    {L : (Fin N → Z) → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {θ_star : Θ}
    {z z' : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z}
    (hode : ∀ θ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), z' θ s = f s (z θ s) θ)
    (hvar : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), z'θ s = fz s ∘L zθ s + fθ s)
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hzθ_deriv : ∀ ζ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ),
      HasDerivAt (fun r ↦ zθ r ζ) (z'θ s ζ) s)
    (hzθ₀ : zθ (t 0) = 0)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), a' i s = adjointRhs fz (a i) s)
    (hadj_tf : ∀ i : Fin N, a i (t i.succ) = -Lz i)
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z θ_star (t i.succ)))
    (hz : ∀ i : Fin N, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star)
    (hia : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (zθ s ζ))
      volume (t 0) (t i.succ))
    (hiz' : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L z'θ s)
      volume (t 0) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fz s ∘L zθ s)
      volume (t 0) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fθ s)
      volume (t 0) (t i.succ)) :
    HasFDerivAt (fun θ ↦ multiLabelCost L t (z θ))
      (multiLabelCumulativeAdjointGradCLM fθ a t) θ_star := by
  have heq : (fun θ ↦ multiLabelCost L t (z θ)) =
      (fun θ ↦ multiLabelCumulativeLagrangeCostConst L f a t θ (z θ) (z' θ)) := by
    ext θ
    exact (multiLabelCumulativeLagrangeCost_eq_multiLabelCost_of_ode L f a t (fun _ ↦ θ)
      (z θ) (z' θ) (hode θ)).symm
  rw [heq]
  exact section6_cumulative_adjoint_gradient_of_ode hode hvar ha hzθ_deriv hzθ₀
    hadj_ode hadj_tf hL hz hia hiz' hifz hifθ

/-- **Superposition equivalence between Section 5 and repaired Section 6** (`main.tex:388-391,
440-448`): Whenever the Section 5 piecewise jump-adjoint system (`a_sec5`) and the repaired
Section 6 branch-indexed cumulative adjoint system (`a_sec6`) satisfy their respective adjoint
hypotheses along the same ODE trajectory, both yield the exact same Fréchet derivative of
`multiLabelCost L t (z θ)` at $\theta^*$. -/
theorem section5_eq_section6_grad_of_ode
    {L : (Fin N → Z) → ℝ} {f : ℝ → Z → Θ → Z}
    {a_sec5 a_sec5' a_sec6 a_sec6' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {θ_star : Θ}
    {z z' : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z}
    (hode5 : ∀ θ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), z' θ s = f s (z θ s) θ)
    (hvar5 : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), z'θ s = fz s ∘L zθ s + fθ s)
    (ha5 : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt (a_sec5 i) (a_sec5' i s) s)
    (hzθ_deriv5 : ∀ ζ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt (fun r ↦ zθ r ζ) (z'θ s ζ) s)
    (hzθ₀ : zθ (t 0) = 0)
    (hadj_ode5 : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      a_sec5' i s = adjointRhs fz (a_sec5 i) s)
    (hadj_jump5 : ∀ i : Fin N, a_sec5 i (t i.succ) = multiLabelAdjointAfter a_sec5 t i - Lz i)
    (hia5 : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ a_sec5' i s (zθ s ζ))
      volume (t i.castSucc) (t i.succ))
    (hiz'5 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a_sec5 i s ∘L z'θ s)
      volume (t i.castSucc) (t i.succ))
    (hifz5 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a_sec5 i s ∘L fz s ∘L zθ s)
      volume (t i.castSucc) (t i.succ))
    (hifθ5 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a_sec5 i s ∘L fθ s)
      volume (t i.castSucc) (t i.succ))
    (hode6 : ∀ θ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), z' θ s = f s (z θ s) θ)
    (hvar6 : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), z'θ s = fz s ∘L zθ s + fθ s)
    (ha6 : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ), HasDerivAt (a_sec6 i) (a_sec6' i s) s)
    (hzθ_deriv6 : ∀ ζ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ),
      HasDerivAt (fun r ↦ zθ r ζ) (z'θ s ζ) s)
    (hadj_ode6 : ∀ i : Fin N, ∀ s ∈ uIcc (t 0) (t i.succ),
      a_sec6' i s = adjointRhs fz (a_sec6 i) s)
    (hadj_tf6 : ∀ i : Fin N, a_sec6 i (t i.succ) = -Lz i)
    (hia6 : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ a_sec6' i s (zθ s ζ))
      volume (t 0) (t i.succ))
    (hiz'6 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a_sec6 i s ∘L z'θ s)
      volume (t 0) (t i.succ))
    (hifz6 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a_sec6 i s ∘L fz s ∘L zθ s)
      volume (t 0) (t i.succ))
    (hifθ6 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a_sec6 i s ∘L fθ s)
      volume (t 0) (t i.succ))
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z θ_star (t i.succ)))
    (hz : ∀ i : Fin N, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star) :
    multiLabelAdjointGradCLM fθ a_sec5 t = multiLabelCumulativeAdjointGradCLM fθ a_sec6 t := by
  have h5 := hasFDerivAt_multiLabelCost_of_adjoint_ode hode5 hvar5 ha5 hzθ_deriv5 hzθ₀
    hadj_ode5 hadj_jump5 hL hz hia5 hiz'5 hifz5 hifθ5
  have h6 := hasFDerivAt_multiLabelCost_of_cumulative_adjoint_ode hode6 hvar6 ha6 hzθ_deriv6 hzθ₀
    hadj_ode6 hadj_tf6 hL hz hia6 hiz'6 hifz6 hifθ6
  exact h5.unique h6

end Section6CumulativeMultiInterval

section FubiniTriangularIdentityAndCounterexample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Equation (49) algebraic triangular-sum Fubini identity** (`main.tex:445-447`):
For any single unindexed integrand $g : \mathbb{R} \to E$ integrable between all grid points of
$t : \mathrm{Fin}(N + 1) \to \mathbb{R}$,
$\sum_{i=0}^{N-1} \int_{t_0}^{t_{i+1}} g(s)\,ds
= \sum_{j=0}^{N-1} (N - j) \int_{t_j}^{t_{j+1}} g(s)\,ds$. -/
theorem sum_cumulative_intervalIntegral_eq_weighted_sum :
    ∀ {N : ℕ} (t : Fin (N + 1) → ℝ) (g : ℝ → E)
      (_hg : ∀ a b : Fin (N + 1), IntervalIntegrable g volume (t a) (t b)),
      (∑ i : Fin N, ∫ s in t 0..t i.succ, g s) =
        ∑ j : Fin N, (N - j.val : ℝ) • ∫ s in t j.castSucc..t j.succ, g s
  | 0, _, _, _ => by simp
  | m + 1, t, g, hg => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hsplit : ∀ k : Fin m,
        (∫ s in t 0..t k.succ.succ, g s) =
          (∫ s in t 0..t (0 : Fin (m + 1)).succ, g s) +
            (∫ s in t (0 : Fin (m + 1)).succ..t k.succ.succ, g s) :=
      fun k ↦ (integral_add_adjacent_intervals
        (hg 0 (0 : Fin (m + 1)).succ) (hg (0 : Fin (m + 1)).succ k.succ.succ)).symm
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hih := sum_cumulative_intervalIntegral_eq_weighted_sum
      (t ∘ Fin.succ) g (fun a b ↦ hg a.succ b.succ)
    simp only [Function.comp_apply] at hih
    rw [hih, ← add_assoc]
    congr 1
    · simp only [Fin.val_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
      rw [← Nat.cast_smul_eq_nsmul ℝ, add_smul, one_smul, add_comm]
      rfl
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub,
        Fin.succ_castSucc]

variable {N : ℕ} {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Unindexed piecewise-reset weighted gradient formula from Section 6 (`main.tex:444-448`,
Eq. (49)): $-\sum_{i=0}^{N-1} (N - i) \int_{t_i}^{t_{i+1}} a_{\mathrm{reset}, i}(s) \circ_L
f_\theta(s)\,ds$, where each $a_{\mathrm{reset}, i}$ is computed on $[t_i, t_{i+1}]$ with reset
terminal value $-L_{z(t_{i+1})}$. -/
noncomputable def section6PiecewiseResetGrad (fθ : ℝ → Θ →L[ℝ] Z)
    (a_reset : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) : Θ →L[ℝ] ℝ :=
  -∑ i : Fin N, (N - i.val : ℝ) • ∫ s in t i.castSucc..t i.succ, a_reset i s ∘L fθ s

theorem section6PiecewiseResetGrad_def (fθ : ℝ → Θ →L[ℝ] Z)
    (a_reset : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) :
    section6PiecewiseResetGrad fθ a_reset t =
      -∑ i : Fin N, (N - i.val : ℝ) • ∫ s in t i.castSucc..t i.succ, a_reset i s ∘L fθ s := by
  rfl

/-- When all cumulative branches share a single unindexed multiplier $a(s)$ (`a_cum i = a`),
`multiLabelCumulativeAdjointGradCLM` coincides with `section6PiecewiseResetGrad` by the algebraic
Fubini identity of Eq. (49). -/
theorem multiLabelCumulativeAdjointGradCLM_const_branch_eq_section6PiecewiseResetGrad
    (fθ : ℝ → Θ →L[ℝ] Z) (a : ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (hg : ∀ u v : Fin (N + 1), IntervalIntegrable (fun s ↦ a s ∘L fθ s) volume (t u) (t v)) :
    multiLabelCumulativeAdjointGradCLM fθ (fun _ ↦ a) t =
      section6PiecewiseResetGrad fθ (fun _ ↦ a) t := by
  simp only [multiLabelCumulativeAdjointGradCLM_def, section6PiecewiseResetGrad_def, neg_inj]
  exact sum_cumulative_intervalIntegral_eq_weighted_sum t (fun s ↦ a s ∘L fθ s) hg

/-- **Errata Counterexample for Section 6 (`main.tex:444-448`, Eq. (49))**:
On the concrete $N = 2$ multi-label system with $Z = \Theta = \mathbb{R}$, checkpoints
$t_0 = 0 < t_1 = 1 < t_2 = 2$, ODE $\dot{z}(s) = \theta$ with $z(0) = 0$ (so $z(\theta, s) =
\theta s$), and multi-label loss $L(z_1, z_2) = z_1$:
1. Every standing hypothesis of Section 2, Section 5, and Section 6 holds (`f_z = 0`,
   `f_θ = id`, `L_{z_1} = 1`, `L_{z_2} = 0`).
2. The true Fréchet derivative of $\theta \mapsto L(z(\theta, t_1), z(\theta, t_2)) = \theta$,
   the Section 5 jump-adjoint gradient `multiLabelAdjointGradCLM`, and the repaired Section 6
   branch-indexed cumulative gradient `multiLabelCumulativeAdjointGradCLM` all evaluate to $1$.
3. The Section 6 piecewise-reset weighted formula `section6PiecewiseResetGrad` (`main.tex:444-448`,
   Eq. (49)), which resets $a_{\mathrm{reset}, 0}(t_1) = -L_{z_1} = -1$ on $[t_0, t_1]$ and
   $a_{\mathrm{reset}, 1}(t_2) = -L_{z_2} = 0$ on $[t_1, t_2]$ while weighting $[t_0, t_1]$ by
   $N - 0 = 2$, evaluates to $2 \ne 1$, and therefore is not the Fréchet derivative of the
   multi-label loss. -/
theorem section6_piecewise_reset_weighted_grad_counterexample (θ_star : ℝ) :
    let t : Fin 3 → ℝ := ![0, 1, 2]
    let L : (Fin 2 → ℝ) → ℝ := fun v ↦ v 0
    let z : ℝ → ℝ → ℝ := fun θ s ↦ θ * s
    let fz : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
    let fθ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let Lz : Fin 2 → ℝ →L[ℝ] ℝ := ![ContinuousLinearMap.id ℝ ℝ, 0]
    let a_sec5 : Fin 2 → ℝ → ℝ →L[ℝ] ℝ := ![fun _ ↦ -ContinuousLinearMap.id ℝ ℝ, fun _ ↦ 0]
    let a_sec6_indexed : Fin 2 → ℝ → ℝ →L[ℝ] ℝ :=
      ![fun _ ↦ -ContinuousLinearMap.id ℝ ℝ, fun _ ↦ 0]
    let a_reset : Fin 2 → ℝ → ℝ →L[ℝ] ℝ := ![fun _ ↦ -ContinuousLinearMap.id ℝ ℝ, fun _ ↦ 0]
    (∀ θ : ℝ, z θ (t 0) = 0 ∧ ∀ s : ℝ, HasDerivAt (z θ) θ s) ∧
      (∀ i : Fin 2, ∀ s : ℝ, HasDerivAt (a_reset i) (adjointRhs fz (a_reset i) s) s) ∧
      (∀ i : Fin 2, a_reset i (t i.succ) = -Lz i) ∧
      HasFDerivAt (fun θ ↦ multiLabelCost L t (z θ)) (ContinuousLinearMap.id ℝ ℝ) θ_star ∧
      multiLabelAdjointGradCLM fθ a_sec5 t (1 : ℝ) = 1 ∧
      multiLabelCumulativeAdjointGradCLM fθ a_sec6_indexed t (1 : ℝ) = 1 ∧
      section6PiecewiseResetGrad fθ a_reset t (1 : ℝ) = 2 ∧
      section6PiecewiseResetGrad fθ a_reset t ≠ ContinuousLinearMap.id ℝ ℝ ∧
      ¬HasFDerivAt (fun θ ↦ multiLabelCost L t (z θ))
        (section6PiecewiseResetGrad fθ a_reset t) θ_star := by
  intro t L z fz fθ Lz a_sec5 a_sec6_indexed a_reset
  have hode_init : ∀ θ : ℝ, z θ (t 0) = 0 ∧ ∀ s : ℝ, HasDerivAt (z θ) θ s := by
    intro θ
    refine ⟨by simp [z, t], fun s ↦ ?_⟩
    simpa [z] using (hasDerivAt_id s).const_mul θ
  have hadj_reset_ode :
      ∀ i : Fin 2, ∀ s : ℝ, HasDerivAt (a_reset i) (adjointRhs fz (a_reset i) s) s := by
    intro i s
    have hrhs : adjointRhs fz (a_reset i) s = 0 := by ext; simp [adjointRhs_apply, fz]
    rw [hrhs]
    fin_cases i <;> exact hasDerivAt_const s _
  have hreset : ∀ i : Fin 2, a_reset i (t i.succ) = -Lz i := by
    intro i
    fin_cases i <;> simp [a_reset, Lz]
  have hcost_eq : (fun θ : ℝ ↦ multiLabelCost L t (z θ)) = id := by
    ext θ
    simp [multiLabelCost_apply, L, z, t]
  have hfderiv :
      HasFDerivAt (fun θ ↦ multiLabelCost L t (z θ)) (ContinuousLinearMap.id ℝ ℝ) θ_star := by
    rw [hcost_eq]
    exact hasFDerivAt_id θ_star
  have hsec5 : multiLabelAdjointGradCLM fθ a_sec5 t (1 : ℝ) = 1 := by
    simp [multiLabelAdjointGradCLM_def, Fin.sum_univ_two, a_sec5, fθ, t]
  have hsec6_idx : multiLabelCumulativeAdjointGradCLM fθ a_sec6_indexed t (1 : ℝ) = 1 := by
    simp [multiLabelCumulativeAdjointGradCLM_def, Fin.sum_univ_two, a_sec6_indexed, fθ, t]
  have hsec6_reset : section6PiecewiseResetGrad fθ a_reset t (1 : ℝ) = 2 := by
    simp [section6PiecewiseResetGrad_def, Fin.sum_univ_two, a_reset, fθ, t]
  have hneq : section6PiecewiseResetGrad fθ a_reset t ≠ ContinuousLinearMap.id ℝ ℝ := by
    intro h
    have h1 := congrArg (fun φ : ℝ →L[ℝ] ℝ ↦ φ 1) h
    rw [hsec6_reset, ContinuousLinearMap.id_apply] at h1
    norm_num at h1
  have hnot_fderiv :
      ¬HasFDerivAt (fun θ ↦ multiLabelCost L t (z θ))
        (section6PiecewiseResetGrad fθ a_reset t) θ_star := by
    intro hbad
    exact hneq (hbad.unique hfderiv)
  exact ⟨hode_init, hadj_reset_ode, hreset, hfderiv, hsec5, hsec6_idx, hsec6_reset, hneq,
    hnot_fderiv⟩

/-- **Non-vacuity witness for Sections 5 and 6**:
On the concrete $N = 2$ multi-label neural ODE system ($\dot{z}(s) = \theta$, $z(0) = 0$,
$t = (0, 1, 2)$, $L(z_1, z_2) = z_1$), all hypotheses of both
`hasFDerivAt_multiLabelCost_of_adjoint_ode` (Section 5) and
`hasFDerivAt_multiLabelCost_of_cumulative_adjoint_ode` (Section 6) are jointly satisfied and
produce the exact Fréchet derivative of the multi-label loss. -/
theorem section5_and_section6_instantiation_nonvacuous (θ_star : ℝ) :
    let t : Fin 3 → ℝ := ![0, 1, 2]
    let L : (Fin 2 → ℝ) → ℝ := fun v ↦ v 0
    let z : ℝ → ℝ → ℝ := fun θ s ↦ θ * s
    let fθ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let a : Fin 2 → ℝ → ℝ →L[ℝ] ℝ := ![fun _ ↦ -ContinuousLinearMap.id ℝ ℝ, fun _ ↦ 0]
    HasFDerivAt (fun θ ↦ multiLabelCost L t (z θ))
        (multiLabelAdjointGradCLM fθ a t) θ_star ∧
      HasFDerivAt (fun θ ↦ multiLabelCost L t (z θ))
        (multiLabelCumulativeAdjointGradCLM fθ a t) θ_star := by
  intro t L z fθ a
  let f : ℝ → ℝ → ℝ → ℝ := fun _ _ θ ↦ θ
  let z' : ℝ → ℝ → ℝ := fun θ _ ↦ θ
  let zθ : ℝ → ℝ →L[ℝ] ℝ := fun s ↦ s • ContinuousLinearMap.id ℝ ℝ
  let z'θ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let fz : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
  let Lz : Fin 2 → ℝ →L[ℝ] ℝ := ![ContinuousLinearMap.id ℝ ℝ, 0]
  let a' : Fin 2 → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ 0
  have ha_deriv5 : ∀ i : Fin 2, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt (a i) (a' i s) s := by
    intro i s _
    fin_cases i <;> exact hasDerivAt_const s _
  have ha_deriv6 : ∀ i : Fin 2, ∀ s ∈ uIcc (t 0) (t i.succ),
      HasDerivAt (a i) (a' i s) s := by
    intro i s _
    fin_cases i <;> exact hasDerivAt_const s _
  have hzθ_deriv : ∀ ζ : ℝ, ∀ s : ℝ, HasDerivAt (fun r ↦ zθ r ζ) (z'θ s ζ) s := by
    intro ζ s
    simpa [zθ, z'θ, smul_eq_mul] using (hasDerivAt_id s).mul_const ζ
  have hzθ₀ : zθ (t 0) = 0 := by
    ext; simp [zθ, t]
  have hadj_ode5 : ∀ i : Fin 2, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      a' i s = adjointRhs fz (a i) s := by
    intro i s _; ext; simp [a', adjointRhs_apply, fz]
  have hadj_ode6 : ∀ i : Fin 2, ∀ s ∈ uIcc (t 0) (t i.succ),
      a' i s = adjointRhs fz (a i) s := by
    intro i s _; ext; simp [a', adjointRhs_apply, fz]
  have hadj_jump : ∀ i : Fin 2, a i (t i.succ) = multiLabelAdjointAfter a t i - Lz i := by
    intro i
    fin_cases i
    · ext; simp [a, Lz]
    · ext; simp [a, Lz]
  have hadj_tf : ∀ i : Fin 2, a i (t i.succ) = -Lz i := by
    intro i; fin_cases i <;> (ext; simp [a, Lz])
  have hL : HasFDerivAt L (∑ i : Fin 2, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin 2 ↦ z θ_star (t i.succ)) := by
    have hproj : HasFDerivAt L
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))
        (fun i : Fin 2 ↦ z θ_star (t i.succ)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
    refine hproj.congr_fderiv ?_
    ext v
    simp [Fin.sum_univ_two, Lz]
  have hz : ∀ i : Fin 2, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star := by
    intro i
    refine ((hasFDerivAt_id θ_star).mul_const (t i.succ)).congr_fderiv ?_
    ext
    simp [zθ]
  refine ⟨hasFDerivAt_multiLabelCost_of_adjoint_ode (f := f) (z' := z')
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ by ext; simp [z'θ, fz, fθ])
      ha_deriv5 (fun ζ i s _ ↦ hzθ_deriv ζ s) hzθ₀ hadj_ode5 hadj_jump hL hz
      (fun _ _ ↦ intervalIntegrable_const)
      (fun i ↦ by fin_cases i <;> (dsimp [a, z'θ]; exact intervalIntegrable_const))
      (fun _ ↦ by simp [fz])
      (fun i ↦ by fin_cases i <;> (dsimp [a, fθ]; exact intervalIntegrable_const)),
    hasFDerivAt_multiLabelCost_of_cumulative_adjoint_ode (f := f) (z' := z')
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ by ext; simp [z'θ, fz, fθ])
      ha_deriv6 (fun ζ i s _ ↦ hzθ_deriv ζ s) hzθ₀ hadj_ode6 hadj_tf hL hz
      (fun _ _ ↦ intervalIntegrable_const)
      (fun i ↦ by fin_cases i <;> (dsimp [a, z'θ]; exact intervalIntegrable_const))
      (fun _ ↦ by simp [fz])
      (fun i ↦ by fin_cases i <;> (dsimp [a, fθ]; exact intervalIntegrable_const))⟩

end FubiniTriangularIdentityAndCounterexample

end Papers.arxiv_2402_15141
