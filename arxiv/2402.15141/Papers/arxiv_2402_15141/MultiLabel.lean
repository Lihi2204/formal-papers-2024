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

public import Papers.arxiv_2402_15141.AdjointProof
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Multi-Label Adjoint Method: Piecewise Jump Adjoint (Section 5)

This module formalizes the multi-label optimization setup and Section 5 of Pipi Hu, *"A note on
the adjoint method for neural ordinary differential equation network"* (`arXiv:2402.15141v1`,
`main.tex:310-392`):

1. **Multi-label optimization setup** (`main.tex:314-321`, Eq. (31) `\label{eq.ml}`):
   - Objective $\mathcal{L}(t_0, t_1, \dots, t_N, \theta, z(t_0)) = L(z(t_1), \dots, z(t_N))$
     evaluated at $N$ trajectory checkpoints $t_1, \dots, t_N$ subject to the neural ODE
     $\dot{z}(t) = f(t, z(t), \theta(t))$.
   - Chain rule for the multi-label loss variation (`hasDerivAt_multiLabelCost_perturbation`,
     `hasFDerivAt_multiLabelCost`, Eq. (34) `\label{eq.first}`).
2. **Section 5: Piecewise adjoint method with jump conditions** (`main.tex:323-391`,
   Eqs. (32)–(41)):
   - Piecewise Lagrange functional $J(\theta) = L(z(t_1), \dots, z(t_N)) +
     \sum_{i=0}^{N-1} \int_{t_i}^{t_{i+1}} a_i(s)(\dot{z}(s) - f(s, z(s), \theta(s)))\,ds$.
   - Telescoping integration by parts across $[t_i, t_{i+1}]$ with terminal condition
     $a(t_N^+) = 0$ and checkpoint jumps $a_i(t_{i+1}) = a_{i+1}(t_{i+1}) - L_{z(t_{i+1})}$
     (`sum_multiLabel_boundary_pairing_eq`, `sum_integral_multiLabel_adjoint_eta_deriv_by_parts`,
     `section5_multiLabel_first_variation_decomposition`,
     `section5_multiLabel_first_variation_eq_of_adjoint_ode`).
   - Adjoint gradient theorem (`section5_multiLabel_adjoint_gradient`,
     `section5_multiLabel_adjoint_gradient_of_ode`,
     `hasFDerivAt_multiLabelCost_of_adjoint_ode`).

Section 6 (the cumulative multi-interval formulation, superposition equivalence, and Section 6
errata counterexample) is formalized in `Papers.arxiv_2402_15141.MultiLabelCumulative`.

## Main declarations

- `Papers.arxiv_2402_15141.multiLabelCost`: multi-label loss $L(z(t_1), \dots, z(t_N))$.
- `Papers.arxiv_2402_15141.multiLabelLagrangeCost`: Section 5 piecewise Lagrange functional.
- `Papers.arxiv_2402_15141.multiLabelAdjointAfter`: right-limit adjoint value $a^+(t_{i+1})$.
- `Papers.arxiv_2402_15141.multiLabelAdjointGradCLM`: Section 5 multi-label adjoint gradient.
- `Papers.arxiv_2402_15141.section5_multiLabel_adjoint_gradient_of_ode`: Section 5 main theorem.

## Source correspondence

- Multi-label setup (`main.tex:314-321`, Eq. (31)) ↔ `multiLabelCost`,
  `hasDerivAt_multiLabelCost_perturbation`, `hasFDerivAt_multiLabelCost`
- Section 5 jump-adjoint proof (`main.tex:323-391`, Eqs. (32)–(41)) ↔ `multiLabelLagrangeCost`,
  `multiLabelAdjointAfter`, `sum_integral_multiLabel_adjoint_eta_deriv_by_parts`,
  `section5_multiLabel_first_variation_decomposition`, `section5_multiLabel_adjoint_gradient`,
  `section5_multiLabel_adjoint_gradient_of_ode`, `hasFDerivAt_multiLabelCost_of_adjoint_ode`

## Formalization Notes

None in Section 5 (see `README.md#formalization-notes` for Section 6 and Subsection 7.1).
-/

public section

namespace Papers.arxiv_2402_15141

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators

section MultiLabelSetup

variable {N : ℕ} {Z Θ : Type*}

/-- Multi-label cost functional $\mathcal{L}(t_0, t_1, \dots, t_N, \theta, z(t_0)) =
L(z(t_1), \dots, z(t_N))$ evaluated at the $N$ checkpoint times $t_1, \dots, t_N$ represented by
`t i.succ` for `i : Fin N`, with initial time `t 0` (`main.tex:314-321`, and
`main.tex:398-405`). -/
def multiLabelCost (L : (Fin N → Z) → ℝ) (t : Fin (N + 1) → ℝ) (z : ℝ → Z) : ℝ :=
  L (fun i : Fin N ↦ z (t i.succ))

@[simp]
theorem multiLabelCost_apply (L : (Fin N → Z) → ℝ) (t : Fin (N + 1) → ℝ) (z : ℝ → Z) :
    multiLabelCost L t z = L (fun i : Fin N ↦ z (t i.succ)) := by rfl

theorem multiLabelCost_def (L : (Fin N → Z) → ℝ) (t : Fin (N + 1) → ℝ) (z : ℝ → Z) :
    multiLabelCost L t z = L (fun i : Fin N ↦ z (t i.succ)) := by rfl

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (34)** (`\label{eq.first}`, `main.tex:345-351`): First-order $\epsilon$-derivative
at $\epsilon = 0$ of the multi-label loss perturbation
$L(z_\epsilon(t_1), \dots, z_\epsilon(t_N)) - L(z^*(t_1), \dots, z^*(t_N))
= \sum_{i=1}^N L_{z(t_i)}\big|_* \epsilon \eta(t_i) + \mathcal{O}(\epsilon^2)$. -/
theorem hasDerivAt_multiLabelCost_perturbation {L : (Fin N → Z) → ℝ}
    {t : Fin (N + 1) → ℝ} {z : ℝ → ℝ → Z} {η : ℝ → Z} {Lz : Fin N → Z →L[ℝ] ℝ}
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z 0 (t i.succ)))
    (hz : ∀ i : Fin N, HasDerivAt (fun ε : ℝ ↦ z ε (t i.succ)) (η (t i.succ)) 0) :
    HasDerivAt (fun ε : ℝ ↦ multiLabelCost L t (z ε) - multiLabelCost L t (z 0))
      (∑ i : Fin N, Lz i (η (t i.succ))) 0 := by
  have hpi : HasFDerivAt (fun ε : ℝ ↦ fun i : Fin N ↦ z ε (t i.succ))
      (ContinuousLinearMap.pi fun i : Fin N ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (η (t i.succ))) 0 :=
    hasFDerivAt_pi.mpr fun i ↦ (hz i).hasFDerivAt
  have hpi_deriv : HasDerivAt (fun ε : ℝ ↦ fun i : Fin N ↦ z ε (t i.succ))
      (fun i : Fin N ↦ η (t i.succ)) 0 := by
    simpa using hpi.hasDerivAt
  have hcomp : HasDerivAt (L ∘ fun ε : ℝ ↦ fun i : Fin N ↦ z ε (t i.succ))
      ((∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
        (fun i : Fin N ↦ η (t i.succ))) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hL hpi_deriv
  have hsum : ((∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ η (t i.succ))) = ∑ i : Fin N, Lz i (η (t i.succ)) := by
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
  rw [hsum] at hcomp
  exact hcomp.sub_const (multiLabelCost L t (z 0))

/-- Fréchet derivative of the multi-label loss functional $\theta \mapsto L(z(\theta, t_1), \dots,
z(\theta, t_N))$ with respect to a time-independent parameter $\theta \in \Theta$ at $\theta^*$. -/
theorem hasFDerivAt_multiLabelCost {L : (Fin N → Z) → ℝ} {t : Fin (N + 1) → ℝ}
    {z : Θ → ℝ → Z} {zθ : ℝ → Θ →L[ℝ] Z} {Lz : Fin N → Z →L[ℝ] ℝ} {θ_star : Θ}
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z θ_star (t i.succ)))
    (hz : ∀ i : Fin N, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star) :
    HasFDerivAt (fun θ ↦ multiLabelCost L t (z θ))
      (∑ i : Fin N, (Lz i).comp (zθ (t i.succ))) θ_star := by
  have hpi : HasFDerivAt (fun θ : Θ ↦ fun i : Fin N ↦ z θ (t i.succ))
      (ContinuousLinearMap.pi fun i : Fin N ↦ zθ (t i.succ)) θ_star :=
    hasFDerivAt_pi.mpr hz
  have hcomp := hL.comp θ_star hpi
  refine hcomp.congr_fderiv ?_
  ext ζ
  simp only [ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply]

end MultiLabelSetup

section Section5PiecewiseJumpAdjoint

variable {N : ℕ} {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- **Equation (32)** (`main.tex:324-326`): Section 5 piecewise Lagrange cost functional
$J(\theta) = L(z(t_1), \dots, z(t_N)) +
\sum_{i=0}^{N-1} \int_{t_i}^{t_{i+1}} a_i(s)(\dot{z}(s) - f(s, z(s), \theta(s)))\,ds$,
where `a i` is the smooth adjoint branch on the $i$-th subinterval $[t_i, t_{i+1}]$. -/
noncomputable def multiLabelLagrangeCost (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ : ℝ → Θ) (z z' : ℝ → Z) : ℝ :=
  multiLabelCost L t z +
    ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (z' s - f s (z s) (θ s))

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
@[simp]
theorem multiLabelLagrangeCost_apply (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ : ℝ → Θ) (z z' : ℝ → Z) :
    multiLabelLagrangeCost L f a t θ z z' =
      multiLabelCost L t z +
        ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (z' s - f s (z s) (θ s)) := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
theorem multiLabelLagrangeCost_def (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ : ℝ → Θ) (z z' : ℝ → Z) :
    multiLabelLagrangeCost L f a t θ z z' =
      multiLabelCost L t z +
        ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (z' s - f s (z s) (θ s)) := by rfl

/-- Section 5 piecewise Lagrange cost functional for a time-independent parameter
$\theta(s) \equiv \theta \in \Theta$ (`main.tex:387`). -/
noncomputable def multiLabelLagrangeCostConst (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ : Θ) (z z' : ℝ → Z) : ℝ :=
  multiLabelLagrangeCost L f a t (fun _ ↦ θ) z z'

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
@[simp]
theorem multiLabelLagrangeCostConst_apply (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ : Θ) (z z' : ℝ → Z) :
    multiLabelLagrangeCostConst L f a t θ z z' =
      multiLabelCost L t z +
        ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (z' s - f s (z s) θ) := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
theorem multiLabelLagrangeCostConst_def (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ : Θ) (z z' : ℝ → Z) :
    multiLabelLagrangeCostConst L f a t θ z z' =
      multiLabelLagrangeCost L f a t (fun _ ↦ θ) z z' := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Along any trajectory satisfying the ODE constraint $\dot{z}(s) = f(s, z(s), \theta(s))$ on
each subinterval $[t_i, t_{i+1}]$, the Section 5 Lagrange cost equals `multiLabelCost L t z`. -/
theorem multiLabelLagrangeCost_eq_multiLabelCost_of_ode (L : (Fin N → Z) → ℝ)
    (f : ℝ → Z → Θ → Z) (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (θ : ℝ → Θ) (z z' : ℝ → Z)
    (hode : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), z' s = f s (z s) (θ s)) :
    multiLabelLagrangeCost L f a t θ z z' = multiLabelCost L t z := by
  simp only [multiLabelLagrangeCost_apply]
  have hsum : (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (z' s - f s (z s) (θ s))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hint : (∫ s in t i.castSucc..t i.succ, a i s (z' s - f s (z s) (θ s))) =
        ∫ _ in t i.castSucc..t i.succ, (0 : ℝ) :=
      integral_congr fun s hs ↦ by rw [hode i s hs, sub_self, map_zero]
    rw [hint, intervalIntegral.integral_zero]
  rw [hsum, add_zero]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (33)** (`main.tex:336-342`): Three-term decomposition of the Section 5 piecewise
Lagrange cost difference $J(\theta) - J(\theta^*)$. -/
theorem multiLabelLagrangeCost_sub (L : (Fin N → Z) → ℝ) (f : ℝ → Z → Θ → Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (θ θ_star : ℝ → Θ)
    (z z' z_star z_star' : ℝ → Z)
    (h1 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (z' s)) volume (t i.castSucc) (t i.succ))
    (h2 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (f s (z s) (θ s)))
      volume (t i.castSucc) (t i.succ))
    (h3 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (z_star' s))
      volume (t i.castSucc) (t i.succ))
    (h4 : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (f s (z_star s) (θ_star s)))
      volume (t i.castSucc) (t i.succ)) :
    multiLabelLagrangeCost L f a t θ z z' -
        multiLabelLagrangeCost L f a t θ_star z_star z_star' =
      (multiLabelCost L t z - multiLabelCost L t z_star) +
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (z' s - z_star' s)) -
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
          a i s (f s (z s) (θ s) - f s (z_star s) (θ_star s))) := by
  simp only [multiLabelLagrangeCost_apply]
  have hsub : ∀ i : Fin N,
      (∫ s in t i.castSucc..t i.succ, a i s (z' s - f s (z s) (θ s))) -
        (∫ s in t i.castSucc..t i.succ, a i s (z_star' s - f s (z_star s) (θ_star s))) =
      (∫ s in t i.castSucc..t i.succ, a i s (z' s - z_star' s)) -
        (∫ s in t i.castSucc..t i.succ,
          a i s (f s (z s) (θ s) - f s (z_star s) (θ_star s))) := by
    intro i
    simp only [map_sub]
    rw [integral_sub (h1 i) (h2 i), integral_sub (h3 i) (h4 i),
      integral_sub (h1 i) (h3 i), integral_sub (h2 i) (h4 i)]
    ring
  calc
    (multiLabelCost L t z +
        ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (z' s - f s (z s) (θ s))) -
      (multiLabelCost L t z_star +
        ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
          a i s (z_star' s - f s (z_star s) (θ_star s)))
      = (multiLabelCost L t z - multiLabelCost L t z_star) +
          ∑ i : Fin N,
            ((∫ s in t i.castSucc..t i.succ, a i s (z' s - f s (z s) (θ s))) -
              (∫ s in t i.castSucc..t i.succ,
                a i s (z_star' s - f s (z_star s) (θ_star s)))) := by
        rw [Finset.sum_sub_distrib]; ring
    _ = (multiLabelCost L t z - multiLabelCost L t z_star) +
          (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (z' s - z_star' s)) -
          (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
            a i s (f s (z s) (θ s) - f s (z_star s) (θ_star s))) := by
        simp only [hsub, Finset.sum_sub_distrib]; ring

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Right-side adjoint limit $a^+(t_{i+1})$ at checkpoint $t_{i+1}$ (`main.tex:361, 381`):
equals the next branch's initial value $a_{i+1}(t_{i+1})$ at interior checkpoints
($i + 1 < N$) and vanishes ($a(t_N^+) = 0$, Eq. (36)) at the final horizon $i = N - 1$. -/
def multiLabelAdjointAfter (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (i : Fin N) : Z →L[ℝ] ℝ :=
  if h : i.val + 1 < N then a ⟨i.val + 1, h⟩ (t i.succ) else 0

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
theorem multiLabelAdjointAfter_def (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (i : Fin N) :
    multiLabelAdjointAfter a t i =
      if h : i.val + 1 < N then a ⟨i.val + 1, h⟩ (t i.succ) else 0 := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
@[simp]
theorem multiLabelAdjointAfter_of_lt (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (i : Fin N) (h : i.val + 1 < N) :
    multiLabelAdjointAfter a t i = a ⟨i.val + 1, h⟩ (t i.succ) := by
  simp [multiLabelAdjointAfter, h]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
@[simp]
theorem multiLabelAdjointAfter_of_not_lt (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (i : Fin N) (h : ¬(i.val + 1 < N)) :
    multiLabelAdjointAfter a t i = 0 := by
  simp [multiLabelAdjointAfter, h]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Telescoping boundary pairing identity across the $N$ subintervals $[t_i, t_{i+1}]$:
when $\eta(t_0) = 0$ and $a^+(t_N) = 0$ (Eq. (36), `main.tex:359-362`),
$\sum_{i=0}^{N-1} \bigl(a_i(t_{i+1})\eta(t_{i+1}) - a_i(t_i)\eta(t_i)\bigr)
= \sum_{i=0}^{N-1} \bigl(a_i(t_{i+1}) - a^+(t_{i+1})\bigr)\eta(t_{i+1})$. -/
theorem sum_multiLabel_boundary_pairing_eq (a : Fin N → ℝ → Z →L[ℝ] ℝ)
    (t : Fin (N + 1) → ℝ) (η : ℝ → Z) (hη₀ : η (t 0) = 0) :
    (∑ i : Fin N, (a i (t i.succ) (η (t i.succ)) - a i (t i.castSucc) (η (t i.castSucc)))) =
      ∑ i : Fin N, (a i (t i.succ) - multiLabelAdjointAfter a t i) (η (t i.succ)) := by
  simp only [sub_apply, Finset.sum_sub_distrib]
  congr 1
  cases N with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hfirst : a 0 (t (0 : Fin (m + 1)).castSucc) (η (t (0 : Fin (m + 1)).castSucc)) = 0 := by
      change a 0 (t 0) (η (t 0)) = 0
      rw [hη₀, map_zero]
    have hlast : multiLabelAdjointAfter a t (Fin.last m) (η (t (Fin.last m).succ)) = 0 := by
      have hnot : ¬((Fin.last m).val + 1 < m + 1) := by simp
      rw [multiLabelAdjointAfter_of_not_lt a t (Fin.last m) hnot, zero_apply]
    rw [hfirst, zero_add, hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : (j.castSucc : Fin (m + 1)).val + 1 < m + 1 :=
      Nat.succ_lt_succ j.isLt
    rw [multiLabelAdjointAfter_of_lt a t j.castSucc hlt]
    rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (35)** (`\label{eq.second}`, `main.tex:353-362`): Piecewise integration by parts of
$\sum_{i=0}^{N-1} \int_{t_i}^{t_{i+1}} a_i(s)\dot{\eta}(s)\,ds$ across the checkpoint grid using
$\eta(t_0) = 0$ and $a^+(t_N) = 0$. -/
theorem sum_integral_multiLabel_adjoint_eta_deriv_by_parts
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {t : Fin (N + 1) → ℝ} {η η' : ℝ → Z}
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hη : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt η (η' s) s)
    (hη₀ : η (t 0) = 0)
    (hia : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (η s))
      volume (t i.castSucc) (t i.succ))
    (hiη : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (η' s))
      volume (t i.castSucc) (t i.succ)) :
    (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (η' s)) =
      (∑ i : Fin N, (a i (t i.succ) - multiLabelAdjointAfter a t i) (η (t i.succ))) -
        ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a' i s (η s) := by
  have hparts : ∀ i : Fin N,
      (∫ s in t i.castSucc..t i.succ, a i s (η' s)) =
        (a i (t i.succ) (η (t i.succ)) - a i (t i.castSucc) (η (t i.castSucc))) -
          ∫ s in t i.castSucc..t i.succ, a' i s (η s) :=
    fun i ↦ integral_clm_deriv_by_parts (ha i) (hη i) (hia i) (hiη i)
  simp only [hparts, Finset.sum_sub_distrib, sum_multiLabel_boundary_pairing_eq a t η hη₀]

/-- **Equation (38)** (`main.tex:372-377`): Full first-variation decomposition of the Section 5
multi-label Lagrange cost into checkpoint jump terms, interior adjoint-ODE terms, and parameter
gradient terms. -/
theorem section5_multiLabel_first_variation_decomposition
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {η η' : ℝ → Z} {ζ : ℝ → Θ}
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hη : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt η (η' s) s)
    (hη₀ : η (t 0) = 0)
    (hia : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (η s))
      volume (t i.castSucc) (t i.succ))
    (hiη : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (η' s))
      volume (t i.castSucc) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fz s (η s)))
      volume (t i.castSucc) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fθ s (ζ s)))
      volume (t i.castSucc) (t i.succ)) :
    (∑ i : Fin N, Lz i (η (t i.succ))) +
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (η' s)) -
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (fz s (η s) + fθ s (ζ s))) =
      (∑ i : Fin N, (a i (t i.succ) - multiLabelAdjointAfter a t i + Lz i) (η (t i.succ))) -
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, (a' i s + a i s ∘L fz s) (η s)) -
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (fθ s (ζ s))) := by
  rw [sum_integral_multiLabel_adjoint_eta_deriv_by_parts ha hη hη₀ hia hiη]
  have hsplit : ∀ i : Fin N,
      (∫ s in t i.castSucc..t i.succ, a i s (fz s (η s) + fθ s (ζ s))) =
        (∫ s in t i.castSucc..t i.succ, a i s (fz s (η s))) +
          (∫ s in t i.castSucc..t i.succ, a i s (fθ s (ζ s))) := by
    intro i
    have hfun : (fun s ↦ a i s (fz s (η s) + fθ s (ζ s))) =
        (fun s ↦ a i s (fz s (η s)) + a i s (fθ s (ζ s))) := by
      ext s; exact map_add (a i s) _ _
    rw [hfun, integral_add (hifz i) (hifθ i)]
  have hcomb : ∀ i : Fin N,
      (∫ s in t i.castSucc..t i.succ, (a' i s + a i s ∘L fz s) (η s)) =
        (∫ s in t i.castSucc..t i.succ, a' i s (η s)) +
          (∫ s in t i.castSucc..t i.succ, a i s (fz s (η s))) := by
    intro i
    have hfun : (fun s ↦ (a' i s + a i s ∘L fz s) (η s)) =
        (fun s ↦ a' i s (η s) + a i s (fz s (η s))) := by
      ext s; rfl
    rw [hfun, integral_add (hia i) (hifz i)]
  have hbdry :
      (∑ i : Fin N, (a i (t i.succ) - multiLabelAdjointAfter a t i + Lz i) (η (t i.succ))) =
        (∑ i : Fin N, (a i (t i.succ) - multiLabelAdjointAfter a t i) (η (t i.succ))) +
          (∑ i : Fin N, Lz i (η (t i.succ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  simp only [hsplit, hcomb, hbdry, Finset.sum_add_distrib]
  ring

/-- Multi-label first variation $-\sum_{i=0}^{N-1} \int_{t_i}^{t_{i+1}} a_i(s)(f_\theta(s)\zeta(s))
\,ds$ under a time-dependent perturbation $\zeta(s)$ (`main.tex:384-386`). -/
noncomputable def multiLabelAdjointGradVariation (fθ : ℝ → Θ →L[ℝ] Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (ζ : ℝ → Θ) : ℝ :=
  -∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (fθ s (ζ s))

@[simp]
theorem multiLabelAdjointGradVariation_apply (fθ : ℝ → Θ →L[ℝ] Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (ζ : ℝ → Θ) :
    multiLabelAdjointGradVariation fθ a t ζ =
      -∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (fθ s (ζ s)) := by rfl

theorem multiLabelAdjointGradVariation_def (fθ : ℝ → Θ →L[ℝ] Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) (ζ : ℝ → Θ) :
    multiLabelAdjointGradVariation fθ a t ζ =
      -∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (fθ s (ζ s)) := by rfl

/-- **Equation (41)** (`\label{eq.lossg}`, `main.tex:388-390`): Section 5 multi-label adjoint
gradient $-\sum_{i=0}^{N-1} \int_{t_i}^{t_{i+1}} a_i(s) \circ_L f_\theta(s)\,ds \in
\Theta \toL[\mathbb{R}] \mathbb{R}$. -/
noncomputable def multiLabelAdjointGradCLM (fθ : ℝ → Θ →L[ℝ] Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) : Θ →L[ℝ] ℝ :=
  -∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s ∘L fθ s

theorem multiLabelAdjointGradCLM_def (fθ : ℝ → Θ →L[ℝ] Z)
    (a : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) :
    multiLabelAdjointGradCLM fθ a t =
      -∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s ∘L fθ s := by rfl

@[simp]
theorem multiLabelAdjointGradCLM_apply {fθ : ℝ → Θ →L[ℝ] Z}
    {a : Fin N → ℝ → Z →L[ℝ] ℝ} {t : Fin (N + 1) → ℝ}
    (hint : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fθ s)
      volume (t i.castSucc) (t i.succ))
    (ζ : Θ) :
    multiLabelAdjointGradCLM fθ a t ζ =
      -∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (fθ s ζ) := by
  simp only [multiLabelAdjointGradCLM_def, neg_apply,
    sum_apply, neg_inj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.intervalIntegral_apply (hint i) ζ]
  rfl

/-- **Equations (39)–(40)** (`\label{eq.adjoint}`, `main.tex:379-386`): When each branch $a_i$
solves the backward adjoint ODE $\dot{a}_i(s) = -(a_i(s) \circ_L f_z(s))$ on $[t_i, t_{i+1}]$ and
satisfies the checkpoint jump condition $a_i(t_{i+1}) = a^+(t_{i+1}) - L_{z(t_{i+1})}$, all terms
involving $\eta$ cancel from the first variation. -/
theorem section5_multiLabel_first_variation_eq_of_adjoint_ode
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {η η' : ℝ → Z} {ζ : ℝ → Θ}
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hη : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt η (η' s) s)
    (hη₀ : η (t 0) = 0)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      a' i s = adjointRhs fz (a i) s)
    (hadj_jump : ∀ i : Fin N, a i (t i.succ) = multiLabelAdjointAfter a t i - Lz i)
    (hia : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (η s))
      volume (t i.castSucc) (t i.succ))
    (hiη : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (η' s))
      volume (t i.castSucc) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fz s (η s)))
      volume (t i.castSucc) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fθ s (ζ s)))
      volume (t i.castSucc) (t i.succ)) :
    (∑ i : Fin N, Lz i (η (t i.succ))) +
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (η' s)) -
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (fz s (η s) + fθ s (ζ s))) =
      multiLabelAdjointGradVariation fθ a t ζ := by
  rw [section5_multiLabel_first_variation_decomposition ha hη hη₀ hia hiη hifz hifθ]
  have hbdry :
      (∑ i : Fin N, (a i (t i.succ) - multiLabelAdjointAfter a t i + Lz i) (η (t i.succ))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hadj_jump i, sub_right_comm, sub_self, zero_sub, neg_add_cancel,
      zero_apply]
  have hint :
      (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, (a' i s + a i s ∘L fz s) (η s)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzero :
        (∫ s in t i.castSucc..t i.succ, (a' i s + a i s ∘L fz s) (η s)) =
          ∫ _ in t i.castSucc..t i.succ, (0 : ℝ) :=
      integral_congr fun s hs ↦ by
        rw [hadj_ode i s hs, adjointRhs_def, neg_add_cancel, zero_apply]
    rw [hzero, intervalIntegral.integral_zero]
  rw [hbdry, hint, sub_zero, zero_sub, multiLabelAdjointGradVariation_apply]

/-- Directional $\epsilon$-derivative at $\epsilon = 0$ of the Section 5 multi-label Lagrange cost
under the piecewise jump-adjoint equations (`main.tex:379-386`). -/
theorem hasDerivAt_multiLabelLagrangeCost_perturbation
    {L : (Fin N → Z) → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {θ₀ ζ : ℝ → Θ} {z z' : ℝ → ℝ → Z} {η η' : ℝ → Z}
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hη : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt η (η' s) s)
    (hη₀ : η (t 0) = 0)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      a' i s = adjointRhs fz (a i) s)
    (hadj_jump : ∀ i : Fin N, a i (t i.succ) = multiLabelAdjointAfter a t i - Lz i)
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z 0 (t i.succ)))
    (hz : ∀ i : Fin N, HasDerivAt (fun ε : ℝ ↦ z ε (t i.succ)) (η (t i.succ)) 0)
    (hint_deriv : HasDerivAt
      (fun ε : ℝ ↦ ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
        a i s (z' ε s - f s (z ε s) (paramPerturbation θ₀ ζ ε s)))
      ((∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (η' s)) -
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (fz s (η s) + fθ s (ζ s)))) 0)
    (hia : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (η s))
      volume (t i.castSucc) (t i.succ))
    (hiη : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (η' s))
      volume (t i.castSucc) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fz s (η s)))
      volume (t i.castSucc) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fθ s (ζ s)))
      volume (t i.castSucc) (t i.succ)) :
    HasDerivAt
      (fun ε : ℝ ↦ multiLabelLagrangeCost L f a t (paramPerturbation θ₀ ζ ε) (z ε) (z' ε))
      (multiLabelAdjointGradVariation fθ a t ζ) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ multiLabelCost L t (z ε))
      (∑ i : Fin N, Lz i (η (t i.succ))) 0 := by
    simpa only [sub_add_cancel] using
      (hasDerivAt_multiLabelCost_perturbation hL hz).add_const (multiLabelCost L t (z 0))
  have hsum := h1.add hint_deriv
  rw [← add_sub_assoc, section5_multiLabel_first_variation_eq_of_adjoint_ode
    ha hη hη₀ hadj_ode hadj_jump hia hiη hifz hifθ] at hsum
  exact hsum

/-- **Section 5 Adjoint Gradient Theorem** (general Lagrange form, `main.tex:379-390`): For a
time-independent parameter $\theta \in \Theta$,
when the piecewise adjoint branches $a_i$ satisfy $\dot{a}_i(s) = -(a_i(s) \circ_L f_z(s))$ on
$[t_i, t_{i+1}]$ and the jump condition $a_i(t_{i+1}) = a^+(t_{i+1}) - L_{z(t_{i+1})}$, the
Fréchet derivative of `multiLabelLagrangeCostConst` at $\theta^*$ is
`multiLabelAdjointGradCLM fθ a t`. -/
theorem section5_multiLabel_adjoint_gradient
    {L : (Fin N → Z) → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {θ_star : Θ}
    {z z' : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z}
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hzθ_deriv : ∀ ζ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt (fun r ↦ zθ r ζ) (z'θ s ζ) s)
    (hzθ₀ : zθ (t 0) = 0)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      a' i s = adjointRhs fz (a i) s)
    (hadj_jump : ∀ i : Fin N, a i (t i.succ) = multiLabelAdjointAfter a t i - Lz i)
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z θ_star (t i.succ)))
    (hz : ∀ i : Fin N, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star)
    (hint_fderiv : HasFDerivAt
      (fun θ ↦ ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
        a i s (z' θ s - f s (z θ s) θ))
      ((∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s ∘L z'θ s) -
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
          (a i s ∘L fz s ∘L zθ s + a i s ∘L fθ s))) θ_star)
    (hia : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (zθ s ζ))
      volume (t i.castSucc) (t i.succ))
    (hiz' : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L z'θ s)
      volume (t i.castSucc) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fz s ∘L zθ s)
      volume (t i.castSucc) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fθ s)
      volume (t i.castSucc) (t i.succ)) :
    HasFDerivAt (fun θ ↦ multiLabelLagrangeCostConst L f a t θ (z θ) (z' θ))
      (multiLabelAdjointGradCLM fθ a t) θ_star := by
  have hL_comp := hasFDerivAt_multiLabelCost hL hz
  have htotal := hL_comp.add hint_fderiv
  refine htotal.congr_fderiv ?_
  ext ζ
  have hiη : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (z'θ s ζ))
      volume (t i.castSucc) (t i.succ) :=
    fun i ↦ ⟨(ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hiz' i).1,
      (ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hiz' i).2⟩
  have hifz_ζ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fz s (zθ s ζ)))
      volume (t i.castSucc) (t i.succ) :=
    fun i ↦ ⟨(ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hifz i).1,
      (ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hifz i).2⟩
  have hifθ_ζ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s (fθ s ζ))
      volume (t i.castSucc) (t i.succ) :=
    fun i ↦ ⟨(ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hifθ i).1,
      (ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp (hifθ i).2⟩
  simp only [add_apply, sub_apply,
    sum_apply, ContinuousLinearMap.comp_apply,
    multiLabelAdjointGradCLM_apply hifθ]
  have hsum1 :
      (∑ i : Fin N, (∫ s in t i.castSucc..t i.succ, a i s ∘L z'θ s) ζ) =
        ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (z'θ s ζ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.intervalIntegral_apply (hiz' i) ζ]
    rfl
  have hsum2 :
      (∑ i : Fin N,
        (∫ s in t i.castSucc..t i.succ, (a i s ∘L fz s ∘L zθ s + a i s ∘L fθ s)) ζ) =
        ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (fz s (zθ s ζ) + fθ s ζ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.intervalIntegral_apply ((hifz i).add (hifθ i)) ζ]
    refine integral_congr fun s _ ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
  have hη₀ : zθ (t 0) ζ = 0 := by simp [hzθ₀]
  have hcancel := section5_multiLabel_first_variation_eq_of_adjoint_ode
    ha (hzθ_deriv ζ) hη₀ hadj_ode hadj_jump (hia ζ) hiη hifz_ζ hifθ_ζ
  simp only [multiLabelAdjointGradVariation_apply] at hcancel
  rw [hsum1, hsum2, ← add_sub_assoc]
  exact hcancel

/-- **Section 5 Adjoint Gradient Theorem on ODE trajectories** (`main.tex:379-390`): When
$z(\theta, \cdot)$ satisfies the ODE constraint
$\dot{z}(\theta, s) = f(s, z(\theta, s), \theta)$ and its parameter sensitivity $z_\theta(s)$
satisfies the variational ODE $\dot{z}_\theta(s) = f_z(s) \circ_L z_\theta(s) + f_\theta(s)$ with
$z_\theta(t_0) = 0$, the Section 5 Lagrange cost functional has Fréchet derivative
`multiLabelAdjointGradCLM fθ a t`. -/
theorem section5_multiLabel_adjoint_gradient_of_ode
    {L : (Fin N → Z) → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {θ_star : Θ}
    {z z' : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z}
    (hode : ∀ θ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      z' θ s = f s (z θ s) θ)
    (hvar : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      z'θ s = fz s ∘L zθ s + fθ s)
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hzθ_deriv : ∀ ζ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt (fun r ↦ zθ r ζ) (z'θ s ζ) s)
    (hzθ₀ : zθ (t 0) = 0)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      a' i s = adjointRhs fz (a i) s)
    (hadj_jump : ∀ i : Fin N, a i (t i.succ) = multiLabelAdjointAfter a t i - Lz i)
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z θ_star (t i.succ)))
    (hz : ∀ i : Fin N, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star)
    (hia : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (zθ s ζ))
      volume (t i.castSucc) (t i.succ))
    (hiz' : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L z'θ s)
      volume (t i.castSucc) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fz s ∘L zθ s)
      volume (t i.castSucc) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fθ s)
      volume (t i.castSucc) (t i.succ)) :
    HasFDerivAt (fun θ ↦ multiLabelLagrangeCostConst L f a t θ (z θ) (z' θ))
      (multiLabelAdjointGradCLM fθ a t) θ_star := by
  have hint_zero :
      (fun θ ↦ ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s (z' θ s - f s (z θ s) θ)) =
        fun _ ↦ (0 : ℝ) := by
    ext θ
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcongr : (∫ s in t i.castSucc..t i.succ, a i s (z' θ s - f s (z θ s) θ)) =
        ∫ _ in t i.castSucc..t i.succ, (0 : ℝ) :=
      integral_congr fun s hs ↦ by rw [hode θ i s hs, sub_self, map_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hfderiv_eq :
      (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s ∘L z'θ s) -
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
          (a i s ∘L fz s ∘L zθ s + a i s ∘L fθ s)) = 0 := by
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine integral_congr fun s hs ↦ ?_
    rw [hvar i s hs]
    ext ζ
    simp only [ContinuousLinearMap.comp_apply, add_apply, map_add]
  have hint_fderiv : HasFDerivAt
      (fun θ ↦ ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
        a i s (z' θ s - f s (z θ s) θ))
      ((∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, a i s ∘L z'θ s) -
        (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
          (a i s ∘L fz s ∘L zθ s + a i s ∘L fθ s))) θ_star := by
    rw [hint_zero, hfderiv_eq]
    exact hasFDerivAt_const (0 : ℝ) θ_star
  exact section5_multiLabel_adjoint_gradient ha hzθ_deriv hzθ₀ hadj_ode hadj_jump
    hL hz hint_fderiv hia hiz' hifz hifθ

/-- Under the hypotheses of `section5_multiLabel_adjoint_gradient_of_ode`, the multi-label loss
$\theta \mapsto L(z(\theta, t_1), \dots, z(\theta, t_N))$ itself has Fréchet derivative
`multiLabelAdjointGradCLM fθ a t` at $\theta^*$. -/
theorem hasFDerivAt_multiLabelCost_of_adjoint_ode
    {L : (Fin N → Z) → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : Fin N → ℝ → Z →L[ℝ] ℝ} {Lz : Fin N → Z →L[ℝ] ℝ}
    {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {t : Fin (N + 1) → ℝ} {θ_star : Θ}
    {z z' : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z}
    (hode : ∀ θ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      z' θ s = f s (z θ s) θ)
    (hvar : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      z'θ s = fz s ∘L zθ s + fθ s)
    (ha : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ), HasDerivAt (a i) (a' i s) s)
    (hzθ_deriv : ∀ ζ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt (fun r ↦ zθ r ζ) (z'θ s ζ) s)
    (hzθ₀ : zθ (t 0) = 0)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      a' i s = adjointRhs fz (a i) s)
    (hadj_jump : ∀ i : Fin N, a i (t i.succ) = multiLabelAdjointAfter a t i - Lz i)
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z θ_star (t i.succ)))
    (hz : ∀ i : Fin N, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star)
    (hia : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ a' i s (zθ s ζ))
      volume (t i.castSucc) (t i.succ))
    (hiz' : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L z'θ s)
      volume (t i.castSucc) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fz s ∘L zθ s)
      volume (t i.castSucc) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ a i s ∘L fθ s)
      volume (t i.castSucc) (t i.succ)) :
    HasFDerivAt (fun θ ↦ multiLabelCost L t (z θ))
      (multiLabelAdjointGradCLM fθ a t) θ_star := by
  have heq : (fun θ ↦ multiLabelCost L t (z θ)) =
      (fun θ ↦ multiLabelLagrangeCostConst L f a t θ (z θ) (z' θ)) := by
    ext θ
    exact (multiLabelLagrangeCost_eq_multiLabelCost_of_ode L f a t (fun _ ↦ θ)
      (z θ) (z' θ) (hode θ)).symm
  rw [heq]
  exact section5_multiLabel_adjoint_gradient_of_ode hode hvar ha hzθ_deriv hzθ₀
    hadj_ode hadj_jump hL hz hia hiz' hifz hifθ

end Section5PiecewiseJumpAdjoint

end Papers.arxiv_2402_15141
