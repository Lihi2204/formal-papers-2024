module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Luca Saluzzi, and Tizian
   Wenzel, "A comparison study of supervised learning techniques for the approximation of high
   dimensional functions and feedback control", arXiv:2402.01402 (v1, 2024-02-02),
   https://arxiv.org/abs/2402.01402. Original paper copyright (c) 2024 Mathias Oster, Luca Saluzzi,
   and Tizian Wenzel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Infinite-Horizon Control-Affine Optimal Control and HJB Verification

Lean 4 formalization of the control-affine infinite-horizon optimal control problem and
Hamilton–Jacobi–Bellman (HJB) verification theory from Section 2 (`\label{sec:OC}`, Eqs.
`\label{eq}`–`\label{hjbu}`) of Mathias Oster, Luca Saluzzi, and Tizian Wenzel, *A comparison
study of supervised learning techniques for the approximation of high dimensional functions and
feedback control* (`arXiv:2402.01402v1`).

## Main declarations

* `Papers.arxiv_2402_01402.OptimalControl.IsControlAffineTrajectory`,
  `Papers.arxiv_2402_01402.OptimalControl.admissibleControls`,
  `Papers.arxiv_2402_01402.OptimalControl.stageCost`,
  `Papers.arxiv_2402_01402.OptimalControl.infiniteHorizonCost`,
  `Papers.arxiv_2402_01402.OptimalControl.optimalFeedback`,
  `Papers.arxiv_2402_01402.OptimalControl.hjbResidual`.
* `Papers.arxiv_2402_01402.OptimalControl.hamiltonian_eq_hjbResidual_add_quad`,
  `Papers.arxiv_2402_01402.OptimalControl.isLeast_hamiltonian_optimalFeedback`,
  `Papers.arxiv_2402_01402.OptimalControl.sInf_hamiltonian_eq_zero_iff_hjbResidual`,
  `Papers.arxiv_2402_01402.OptimalControl.integral_stageCost_eq_of_hjbResidual`,
  `Papers.arxiv_2402_01402.OptimalControl.le_infiniteHorizonCost_of_hjbResidual`,
  `Papers.arxiv_2402_01402.OptimalControl.infiniteHorizonCost_eq_of_optimalFeedback`,
  `Papers.arxiv_2402_01402.OptimalControl.infiniteHorizonCost_eq_of_optimalFeedback_of_nonneg`,
  `Papers.arxiv_2402_01402.OptimalControl.isLeast_infiniteHorizonCost_of_hjbResidual`.

## Source correspondence

* `main.tex` (`arXiv:2402.01402v1`):
  - Section 2 (`\label{eq}`, lines 191–223): `IsControlAffineTrajectory` through
    `isLeast_infiniteHorizonCost_of_hjbResidual`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_01402.OptimalControl

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Topology

section ControlAffineDefs

variable {n m : Type*} [Fintype m]

/-- A curve `y : ℝ → n → ℝ` is a **control-affine trajectory** for drift `f`, input matrix `B`,
initial state `x`, and control `u` if `y 0 = x` and `HasDerivAt y (f (y s) + B (y s) *ᵥ u s) s`
for all `s ≥ 0`. -/
def IsControlAffineTrajectory (f : (n → ℝ) → (n → ℝ)) (B : (n → ℝ) → Matrix n m ℝ)
    (x : n → ℝ) (u : ℝ → m → ℝ) (y : ℝ → n → ℝ) : Prop :=
  y 0 = x ∧ ∀ s ≥ (0 : ℝ), HasDerivAt y (f (y s) + B (y s) *ᵥ u s) s

/-- Definitional formula for `OptimalControl.IsControlAffineTrajectory`. -/
theorem isControlAffineTrajectory_def (f : (n → ℝ) → (n → ℝ)) (B : (n → ℝ) → Matrix n m ℝ)
    (x : n → ℝ) (u : ℝ → m → ℝ) (y : ℝ → n → ℝ) :
    IsControlAffineTrajectory f B x u y =
      (y 0 = x ∧ ∀ s ≥ (0 : ℝ), HasDerivAt y (f (y s) + B (y s) *ᵥ u s) s) := rfl

@[simp, grind =]
theorem isControlAffineTrajectory_iff {f : (n → ℝ) → (n → ℝ)} {B : (n → ℝ) → Matrix n m ℝ}
    {x : n → ℝ} {u : ℝ → m → ℝ} {y : ℝ → n → ℝ} :
    IsControlAffineTrajectory f B x u y ↔
      y 0 = x ∧ ∀ s ≥ (0 : ℝ), HasDerivAt y (f (y s) + B (y s) *ᵥ u s) s := Iff.rfl

/-- The set `L^∞([0, +∞); U)` of **admissible controls**: measurable essentially bounded control
signals on `[0, +∞)` taking values in `U ⊆ m → ℝ` for all `s ≥ 0`. -/
def admissibleControls (U : Set (m → ℝ)) : Set (ℝ → m → ℝ) :=
  {u | MeasureTheory.MemLp u ⊤ (Measure.restrict volume (Set.Ici (0 : ℝ))) ∧
    ∀ s ≥ (0 : ℝ), u s ∈ U}

/-- Definitional formula for `OptimalControl.admissibleControls`. -/
theorem admissibleControls_def (U : Set (m → ℝ)) :
    admissibleControls U =
      {u | MeasureTheory.MemLp u ⊤ (Measure.restrict volume (Set.Ici (0 : ℝ))) ∧
        ∀ s ≥ (0 : ℝ), u s ∈ U} := rfl

@[simp, grind =]
theorem mem_admissibleControls_iff {U : Set (m → ℝ)} {u : ℝ → m → ℝ} :
    u ∈ admissibleControls U ↔
      MeasureTheory.MemLp u ⊤ (Measure.restrict volume (Set.Ici (0 : ℝ))) ∧
        ∀ s ≥ (0 : ℝ), u s ∈ U := Iff.rfl

/-- The quadratic-control **stage cost** `r(y_s) + u_sᵀ R u_s`. -/
def stageCost (r : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (y_s : n → ℝ) (u_s : m → ℝ) : ℝ :=
  r y_s + u_s ⬝ᵥ (R *ᵥ u_s)

/-- Definitional formula for `OptimalControl.stageCost`. -/
theorem stageCost_def (r : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (y_s : n → ℝ) (u_s : m → ℝ) :
    stageCost r R y_s u_s = r y_s + u_s ⬝ᵥ (R *ᵥ u_s) := rfl

@[simp, grind =]
theorem stageCost_apply (r : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (y_s : n → ℝ) (u_s : m → ℝ) :
    stageCost r R y_s u_s = r y_s + u_s ⬝ᵥ (R *ᵥ u_s) := rfl

/-- The **infinite-horizon cost functional** `∫ s in [0, +∞), (r (y s) + u s ⬝ᵥ (R *ᵥ u s))`. -/
noncomputable def infiniteHorizonCost (r : (n → ℝ) → ℝ) (R : Matrix m m ℝ)
    (y : ℝ → n → ℝ) (u : ℝ → m → ℝ) : ℝ :=
  ∫ s in Set.Ici (0 : ℝ), stageCost r R (y s) (u s)

/-- Definitional formula for `OptimalControl.infiniteHorizonCost`. -/
theorem infiniteHorizonCost_def (r : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (y : ℝ → n → ℝ)
    (u : ℝ → m → ℝ) :
    infiniteHorizonCost r R y u = ∫ s in Set.Ici (0 : ℝ), stageCost r R (y s) (u s) := rfl
end ControlAffineDefs

section ControlAffineHJB
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The unconstrained **optimal feedback control law**
`u^*(x) = -(1 / 2) • (R⁻¹ *ᵥ ((B x)ᵀ *ᵥ gradV x))`. -/
noncomputable def optimalFeedback (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : m → ℝ :=
  -(1 / 2 : ℝ) • (R⁻¹ *ᵥ ((B x)ᵀ *ᵥ gradV x))

/-- Definitional formula for `OptimalControl.optimalFeedback`. -/
theorem optimalFeedback_def (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    optimalFeedback B R gradV x = -(1 / 2 : ℝ) • (R⁻¹ *ᵥ ((B x)ᵀ *ᵥ gradV x)) := rfl

/-- Bridge identifying `OptimalControl.optimalFeedback` with `Matrix.quadAffineMinimizer`. -/
theorem optimalFeedback_eq_quadAffineMinimizer (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    optimalFeedback B R gradV x = Matrix.quadAffineMinimizer (B x) R (gradV x) := by
  rw [optimalFeedback_def, Matrix.quadAffineMinimizer_def]

@[simp, grind =]
theorem optimalFeedback_apply (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (j : m) :
    optimalFeedback B R gradV x j = -((1 / 2 : ℝ) * (R⁻¹ *ᵥ ((B x)ᵀ *ᵥ gradV x)) j) := by
  simp [optimalFeedback_def]

/-- The **reduced unconstrained Hamilton–Jacobi–Bellman residual**
`∇V(x)ᵀ f(x) - (1 / 4) ∇V(x)ᵀ B(x) R⁻¹ B(x)ᵀ ∇V(x) + r(x)`. -/
noncomputable def hjbResidual (f : (n → ℝ) → (n → ℝ)) (B : (n → ℝ) → Matrix n m ℝ)
    (r : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : ℝ :=
  gradV x ⬝ᵥ f x - (1 / 4 : ℝ) * (gradV x ⬝ᵥ ((B x * R⁻¹ * (B x)ᵀ) *ᵥ gradV x)) + r x

/-- Definitional formula for `OptimalControl.hjbResidual`. -/
theorem hjbResidual_def (f : (n → ℝ) → (n → ℝ)) (B : (n → ℝ) → Matrix n m ℝ)
    (r : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    hjbResidual f B r R gradV x =
      gradV x ⬝ᵥ f x - (1 / 4 : ℝ) * (gradV x ⬝ᵥ ((B x * R⁻¹ * (B x)ᵀ) *ᵥ gradV x)) + r x := rfl

@[simp, grind =]
theorem hjbResidual_apply (f : (n → ℝ) → (n → ℝ)) (B : (n → ℝ) → Matrix n m ℝ)
    (r : (n → ℝ) → ℝ) (R : Matrix m m ℝ) (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    hjbResidual f B r R gradV x =
      gradV x ⬝ᵥ f x - (1 / 4 : ℝ) * (gradV x ⬝ᵥ ((B x * R⁻¹ * (B x)ᵀ) *ᵥ gradV x)) + r x := rfl

/-- **Pointwise completion of squares for the HJB Hamiltonian**: for `R.PosDef`, the unconstrained
Hamiltonian decomposes into `hjbResidual` plus the quadratic feedback-deviation penalty. -/
theorem hamiltonian_eq_hjbResidual_add_quad (f : (n → ℝ) → (n → ℝ))
    (B : (n → ℝ) → Matrix n m ℝ) (r : (n → ℝ) → ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    (f x + B x *ᵥ u) ⬝ᵥ gradV x + r x + u ⬝ᵥ (R *ᵥ u) =
      hjbResidual f B r R gradV x +
        (u - optimalFeedback B R gradV x) ⬝ᵥ (R *ᵥ (u - optimalFeedback B R gradV x)) := by
  simpa only [Matrix.quadAffineHamiltonian_apply, optimalFeedback_eq_quadAffineMinimizer,
    hjbResidual_def] using
    Matrix.quadAffineHamiltonian_eq_completion_of_squares (f x) (B x) (r x) hR (gradV x) u

/-- **Unique global minimization of the unconstrained HJB Hamiltonian**: for `R.PosDef`,
`optimalFeedback B R gradV x` achieves the global minimum `hjbResidual f B r R gradV x` of
`u ↦ (f x + B x *ᵥ u) ⬝ᵥ gradV x + r x + u ⬝ᵥ (R *ᵥ u)`, and equality holds iff
`u = optimalFeedback B R gradV x`. -/
theorem isLeast_hamiltonian_optimalFeedback (f : (n → ℝ) → (n → ℝ))
    (B : (n → ℝ) → Matrix n m ℝ) (r : (n → ℝ) → ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    IsLeast (Set.range fun u : m → ℝ ↦ (f x + B x *ᵥ u) ⬝ᵥ gradV x + r x + u ⬝ᵥ (R *ᵥ u))
      (hjbResidual f B r R gradV x) ∧
      ∀ u : m → ℝ,
        (f x + B x *ᵥ u) ⬝ᵥ gradV x + r x + u ⬝ᵥ (R *ᵥ u) = hjbResidual f B r R gradV x ↔
          u = optimalFeedback B R gradV x := by
  have hval := Matrix.quadAffineHamiltonian_minimizer (f x) (B x) (r x) hR (gradV x)
  have hleast := Matrix.isLeast_range_quadAffineHamiltonian (f x) (B x) (r x) hR (gradV x)
  rw [hval, Matrix.quadAffineHamiltonian_def] at hleast
  refine ⟨by rwa [← hjbResidual_def] at hleast, fun u ↦ ?_⟩
  have hiff := Matrix.quadAffineHamiltonian_eq_minimizer_iff (f x) (B x) (r x) hR (gradV x) u
  rwa [hval, Matrix.quadAffineHamiltonian_apply, ← optimalFeedback_eq_quadAffineMinimizer,
    ← hjbResidual_def] at hiff

/-- **Equivalence of the unreduced and reduced HJB PDEs**: for `R.PosDef`, the unconstrained
Hamiltonian infimum vanishes at `x` if and only if `hjbResidual f B r R gradV x = 0`. -/
theorem sInf_hamiltonian_eq_zero_iff_hjbResidual (f : (n → ℝ) → (n → ℝ))
    (B : (n → ℝ) → Matrix n m ℝ) (r : (n → ℝ) → ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    sInf (Set.range fun u : m → ℝ ↦ (f x + B x *ᵥ u) ⬝ᵥ gradV x + r x + u ⬝ᵥ (R *ᵥ u)) = 0 ↔
      hjbResidual f B r R gradV x = 0 := by
  have hsInf := Matrix.sInf_range_quadAffineHamiltonian (f x) (B x) (r x) hR (gradV x)
  rw [Matrix.quadAffineHamiltonian_def, ← hjbResidual_def] at hsInf
  rw [hsInf]

/-- **Finite-horizon HJB completion of squares**: if `R.PosDef`, `hjbResidual = 0` everywhere, and
`V ∘ y` has chain-rule derivative along a control-affine trajectory `(y, u)`, then on `[0, T]`
(`0 ≤ T`) the stage cost integrates to `V x - V (y T)` plus the integrated feedback-deviation
penalty. -/
theorem integral_stageCost_eq_of_hjbResidual {f : (n → ℝ) → (n → ℝ)}
    {B : (n → ℝ) → Matrix n m ℝ} {r : (n → ℝ) → ℝ} {R : Matrix m m ℝ}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {x : n → ℝ}
    {u : ℝ → m → ℝ} {y : ℝ → n → ℝ} {T : ℝ}
    (hR : R.PosDef) (hhjb : ∀ z, hjbResidual f B r R gradV z = 0)
    (htraj : IsControlAffineTrajectory f B x u y)
    (hVderiv : ∀ s ≥ (0 : ℝ),
      HasDerivAt (V ∘ y) (gradV (y s) ⬝ᵥ (f (y s) + B (y s) *ᵥ u s)) s)
    (hT : 0 ≤ T)
    (hint_stage : IntervalIntegrable (fun s ↦ stageCost r R (y s) (u s)) volume 0 T)
    (hint_res : IntervalIntegrable
      (fun s ↦ (u s - optimalFeedback B R gradV (y s)) ⬝ᵥ
        (R *ᵥ (u s - optimalFeedback B R gradV (y s)))) volume 0 T) :
    (∫ s in (0 : ℝ)..T, stageCost r R (y s) (u s)) =
      V x - V (y T) +
        ∫ s in (0 : ℝ)..T, (u s - optimalFeedback B R gradV (y s)) ⬝ᵥ
          (R *ᵥ (u s - optimalFeedback B R gradV (y s))) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt (V ∘ y)
      (((u s - optimalFeedback B R gradV (y s)) ⬝ᵥ
          (R *ᵥ (u s - optimalFeedback B R gradV (y s)))) -
        stageCost r R (y s) (u s)) s := fun s hs ↦ by
    rw [uIcc_of_le hT] at hs
    have hcomp := hamiltonian_eq_hjbResidual_add_quad f B r hR gradV (y s) (u s)
    rw [hhjb (y s), zero_add, dotProduct_comm (f (y s) + B (y s) *ᵥ u s) (gradV (y s))] at hcomp
    exact (hVderiv s hs.1).congr_deriv (by rw [stageCost_def]; linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_res.sub hint_stage)
  rw [intervalIntegral.integral_sub hint_res hint_stage, Function.comp_apply, Function.comp_apply,
    htraj.1] at hftc
  linarith

private lemma le_integral_Ici_of_hasDerivAt_add_nonneg {φ ψ L : ℝ → ℝ}
    (hφ_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt φ (ψ s) s) (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hL_int : IntegrableOn L (Set.Ici 0) volume) (hnonneg : ∀ s ≥ (0 : ℝ), 0 ≤ L s + ψ s) :
    φ 0 ≤ ∫ s in Set.Ici (0 : ℝ), L s := by
  have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
    fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hbound : ∀ T ≥ (0 : ℝ), φ 0 - φ T ≤ ∫ s in (0 : ℝ)..T, L s := fun T hT ↦ by
    have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT
      (hφ_cont.mono Icc_subset_Ici_self).fun_neg
      (fun s hs ↦ (hφ_deriv s hs.1.le).neg.hasDerivWithinAt)
      (hL_int.mono_set Icc_subset_Ici_self) (fun s hs ↦ by linarith [hnonneg s hs.1.le])
    linarith
  have hlim_rhs : Tendsto (fun T ↦ ∫ s in (0 : ℝ)..T, L s) atTop
      (𝓝 (∫ s in Set.Ici (0 : ℝ), L s)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hL_int) tendsto_id
  exact le_of_tendsto_of_tendsto (by simpa [sub_zero] using tendsto_const_nhds.sub hφ_lim)
    hlim_rhs ((eventually_ge_atTop (0 : ℝ)).mono hbound)

/-- **Infinite-horizon HJB verification lower bound**: under `R.PosDef`, `hjbResidual = 0`,
chain-rule differentiability of `V ∘ y` on `[0, +∞)`, asymptotic decay `V(y(s)) → 0`, and
integrability of the stage cost on `[0, +∞)`, one has `V x ≤ infiniteHorizonCost r R y u`. -/
theorem le_infiniteHorizonCost_of_hjbResidual {f : (n → ℝ) → (n → ℝ)}
    {B : (n → ℝ) → Matrix n m ℝ} {r : (n → ℝ) → ℝ} {R : Matrix m m ℝ}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {x : n → ℝ}
    {u : ℝ → m → ℝ} {y : ℝ → n → ℝ}
    (hR : R.PosDef) (hhjb : ∀ z, hjbResidual f B r R gradV z = 0)
    (htraj : IsControlAffineTrajectory f B x u y)
    (hVderiv : ∀ s ≥ (0 : ℝ),
      HasDerivAt (V ∘ y) (gradV (y s) ⬝ᵥ (f (y s) + B (y s) *ᵥ u s)) s)
    (hVlim : Tendsto (V ∘ y) atTop (𝓝 0))
    (hint : IntegrableOn (fun s ↦ stageCost r R (y s) (u s)) (Set.Ici 0) volume) :
    V x ≤ infiniteHorizonCost r R y u := by
  have hnonneg : ∀ s ≥ (0 : ℝ),
      0 ≤ stageCost r R (y s) (u s) + gradV (y s) ⬝ᵥ (f (y s) + B (y s) *ᵥ u s) := fun s _ ↦ by
    have hcomp := hamiltonian_eq_hjbResidual_add_quad f B r hR gradV (y s) (u s)
    rw [hhjb (y s), zero_add, dotProduct_comm (f (y s) + B (y s) *ᵥ u s) (gradV (y s))] at hcomp
    have hq : 0 ≤ (u s - optimalFeedback B R gradV (y s)) ⬝ᵥ
        (R *ᵥ (u s - optimalFeedback B R gradV (y s))) := by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
    rw [stageCost_def]; linarith
  simpa only [Function.comp_apply, htraj.1, infiniteHorizonCost_def] using
    le_integral_Ici_of_hasDerivAt_add_nonneg hVderiv hVlim hint hnonneg

/-- **Infinite-horizon HJB exact optimality under optimal feedback**: assuming integrability of the
stage cost on `[0, +∞)`, when `u s = optimalFeedback B R gradV (y s)` for all `s ≥ 0`, one has
`infiniteHorizonCost r R y u = V x`. -/
theorem infiniteHorizonCost_eq_of_optimalFeedback {f : (n → ℝ) → (n → ℝ)}
    {B : (n → ℝ) → Matrix n m ℝ} {r : (n → ℝ) → ℝ} {R : Matrix m m ℝ}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {x : n → ℝ} {u : ℝ → m → ℝ} {y : ℝ → n → ℝ}
    (hR : R.PosDef) (hhjb : ∀ z, hjbResidual f B r R gradV z = 0)
    (htraj : IsControlAffineTrajectory f B x u y)
    (hVderiv : ∀ s ≥ (0 : ℝ), HasDerivAt (V ∘ y) (gradV (y s) ⬝ᵥ (f (y s) + B (y s) *ᵥ u s)) s)
    (hVlim : Tendsto (V ∘ y) atTop (𝓝 0))
    (hint : IntegrableOn (fun s ↦ stageCost r R (y s) (u s)) (Set.Ici 0) volume)
    (hu_opt : ∀ s ≥ (0 : ℝ), u s = optimalFeedback B R gradV (y s)) :
    infiniteHorizonCost r R y u = V x := by
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun τ ↦ -(V (y τ))) (stageCost r R (y s) (u s)) s := fun s hs ↦ by
    have hcomp := hamiltonian_eq_hjbResidual_add_quad f B r hR gradV (y s) (u s)
    rw [hhjb (y s), zero_add, hu_opt s hs, sub_self, Matrix.mulVec_zero, dotProduct_zero,
      dotProduct_comm (f (y s) + B (y s) *ᵥ _) (gradV (y s)), ← hu_opt s hs] at hcomp
    exact (hVderiv s hs).neg.congr_deriv (by rw [stageCost_def]; linarith)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hint) (by simpa using hVlim.neg)
  rw [infiniteHorizonCost_def, integral_Ici_eq_integral_Ioi, hftc, htraj.1, zero_sub, neg_neg]

/-- **Infinite-horizon HJB exact optimality under optimal feedback** (nonnegative state cost): when
`u s = optimalFeedback B R gradV (y s)` and `0 ≤ r (y s)` for all `s ≥ 0`, the stage cost is
integrable on `[0, +∞)` and `infiniteHorizonCost r R y u = V x`. -/
theorem infiniteHorizonCost_eq_of_optimalFeedback_of_nonneg {f : (n → ℝ) → (n → ℝ)}
    {B : (n → ℝ) → Matrix n m ℝ} {r : (n → ℝ) → ℝ} {R : Matrix m m ℝ}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {x : n → ℝ} {u : ℝ → m → ℝ} {y : ℝ → n → ℝ}
    (hR : R.PosDef) (hhjb : ∀ z, hjbResidual f B r R gradV z = 0)
    (htraj : IsControlAffineTrajectory f B x u y)
    (hVderiv : ∀ s ≥ (0 : ℝ), HasDerivAt (V ∘ y) (gradV (y s) ⬝ᵥ (f (y s) + B (y s) *ᵥ u s)) s)
    (hVlim : Tendsto (V ∘ y) atTop (𝓝 0)) (hr_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ r (y s))
    (hu_opt : ∀ s ≥ (0 : ℝ), u s = optimalFeedback B R gradV (y s)) :
    IntegrableOn (fun s ↦ stageCost r R (y s) (u s)) (Set.Ici 0) volume ∧
      infiniteHorizonCost r R y u = V x := by
  have hderiv_pos : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun τ ↦ -(V (y τ))) (stageCost r R (y s) (u s)) s := fun s hs ↦ by
    have hcomp := hamiltonian_eq_hjbResidual_add_quad f B r hR gradV (y s) (u s)
    rw [hhjb (y s), zero_add, hu_opt s hs, sub_self, Matrix.mulVec_zero, dotProduct_zero,
      dotProduct_comm (f (y s) + B (y s) *ᵥ _) (gradV (y s)), ← hu_opt s hs] at hcomp
    exact (hVderiv s hs).neg.congr_deriv (by rw [stageCost_def]; linarith)
  have hstage_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ stageCost r R (y s) (u s) := fun s hs ↦ by
    have hq : 0 ≤ u s ⬝ᵥ (R *ᵥ u s) := by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u s)
    rw [stageCost_def]; linarith [hr_nonneg s hs.le]
  have hint : IntegrableOn (fun s ↦ stageCost r R (y s) (u s)) (Set.Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_Ioi_deriv_of_nonneg' hderiv_pos hstage_nn (by simpa using hVlim.neg))
  exact ⟨hint,
    infiniteHorizonCost_eq_of_optimalFeedback hR hhjb htraj hVderiv hVlim hint hu_opt⟩

/-- **Value-function characterization over stabilizing trajectories**: if `V` solves
the reduced HJB equation and `(y_opt, u_opt)` is an admissible stabilizing closed-loop trajectory
under `optimalFeedback B R gradV`, then `V x` is the least infinite-horizon cost over all
admissible stabilizing trajectory–control pairs starting at `x`. -/
theorem isLeast_infiniteHorizonCost_of_hjbResidual {f : (n → ℝ) → (n → ℝ)}
    {B : (n → ℝ) → Matrix n m ℝ} {r : (n → ℝ) → ℝ} {R : Matrix m m ℝ}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {x : n → ℝ}
    {U : Set (m → ℝ)} {u_opt : ℝ → m → ℝ} {y_opt : ℝ → n → ℝ}
    (hR : R.PosDef) (hhjb : ∀ z, hjbResidual f B r R gradV z = 0)
    (hu_adm : u_opt ∈ admissibleControls U)
    (htraj_opt : IsControlAffineTrajectory f B x u_opt y_opt)
    (hVderiv_opt : ∀ s ≥ (0 : ℝ),
      HasDerivAt (V ∘ y_opt) (gradV (y_opt s) ⬝ᵥ (f (y_opt s) + B (y_opt s) *ᵥ u_opt s)) s)
    (hVlim_opt : Tendsto (V ∘ y_opt) atTop (𝓝 0))
    (hint_opt : IntegrableOn (fun s ↦ stageCost r R (y_opt s) (u_opt s)) (Set.Ici 0) volume)
    (hu_opt : ∀ s ≥ (0 : ℝ), u_opt s = optimalFeedback B R gradV (y_opt s)) :
    IsLeast {J : ℝ | ∃ (u : ℝ → m → ℝ) (y : ℝ → n → ℝ),
      u ∈ admissibleControls U ∧ IsControlAffineTrajectory f B x u y ∧
      (∀ s ≥ (0 : ℝ), HasDerivAt (V ∘ y) (gradV (y s) ⬝ᵥ (f (y s) + B (y s) *ᵥ u s)) s) ∧
      Tendsto (V ∘ y) atTop (𝓝 0) ∧
      IntegrableOn (fun s ↦ stageCost r R (y s) (u s)) (Set.Ici 0) volume ∧
      J = infiniteHorizonCost r R y u} (V x) :=
  ⟨⟨u_opt, y_opt, hu_adm, htraj_opt, hVderiv_opt, hVlim_opt, hint_opt,
    (infiniteHorizonCost_eq_of_optimalFeedback hR hhjb htraj_opt hVderiv_opt hVlim_opt hint_opt
      hu_opt).symm⟩,
    fun _ ⟨_, _, _, htraj, hVderiv, hVlim, hint, hJ⟩ ↦
      hJ ▸ le_infiniteHorizonCost_of_hjbResidual hR hhjb htraj hVderiv hVlim hint⟩
end ControlAffineHJB

end Papers.arxiv_2402_01402.OptimalControl
