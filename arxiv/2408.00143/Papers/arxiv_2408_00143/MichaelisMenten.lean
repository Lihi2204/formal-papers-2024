module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargav Karamched, Jack Schmidt, David
   Murrugarra, "Observability of complex systems via conserved quantities", arXiv:2408.00143v2,
   https://arxiv.org/abs/2408.00143v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00143.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Michaelis–Menten Enzyme Kinetics: Conserved Quantities, QSSA Reduction, and Inference Digraphs

This module formalizes Section 3.2 (*Michaelis-Menten Kinetics*, Eqs. `\ref{eq:michael}`–
`\ref{eq:michael_red_3}`) of Bhargav Karamched, Jack Schmidt, and David Murrugarra,
*"Observability of complex systems via conserved quantities"* (`arXiv:2408.00143`), under
standard Lean axioms:

1. **Full 4D Michaelis–Menten mass-action system and conserved quantities
   (Eqs. `\ref{eq:michael}`, `\ref{eq:conserved_mm}`)**:
   - The four-species ODE vector field `mmField k1 km1 k2` on `Fin 4 → ℝ` representing
     $(e, s, c, p) = ([E], [S], [ES], [P])$.
   - Conservation of total enzyme `mmEnzymeTotal x = x 0 + x 2`
     (`mmEnzymeTotal_isConservedQuantity`) and total substrate
     `mmSubstrateTotal x = x 1 + x 2 + x 3` (`mmSubstrateTotal_isConservedQuantity`), proved via
     coordinate gradient orthogonality (`isConservedQuantity_of_grad_sum_zero`).
2. **Planar reduction, nondimensionalization, and QSSA slow manifold
   (Eqs. `\ref{eq:michael2}`–`\ref{eq:michael4}`)**:
   - Reduction of any forward-time trajectory of `mmField k1 km1 k2` with initial total enzyme
     `mmEnzymeTotal (x 0) = E0` to a trajectory `t ↦ ![x t 1, x t 2]` of the planar vector field
     `mmPlanarField k1 km1 k2 E0` (`mm_planar_reduction`).
   - Dimensionless parameters `mmEps`, `mmEta`, maximum velocity `mmVmax`, and dissociation
     constant `mmDissocConst`, the exact nondimensionalized ODE algebra (`mm_nondim_ode_algebra`
     and `mm_nondim_trajectory_derivatives`), and the quasi-steady-state approximation (QSSA)
     Michaelis–Menten product formation rate law (`mm_qssa_rate_law`).
3. **Inference digraph source nodes across all four conservation regimes
   (Subsubsections 3.2.1–3.2.3, Eqs. `\ref{eq:michael_red_1}`–`\ref{eq:michael_red_3}`)**:
   - `isSourceNode_mmField_iff`: in the full 4D system, $P$ (`j = 3`) is the unique source node.
   - `isSourceNode_mmEnzymeRedField_iff`: imposing only enzyme conservation $e = E_0 - c$ yields
     two source nodes, $E$ (`j = 0`) and $P$ (`j = 3`).
   - `isSourceNode_mmSubstrateRedField_iff` and `isSourceNode_mmSubstrateRedSField_iff`: imposing
     substrate conservation via $c = S_0 - s - p$ (respectively $s = S_0 - c - p$) shifts the unique
     source node to $C$ (`j = 2`) (respectively $S$, `j = 1`).
   - `isSourceNode_mmBothRedField_iff`: imposing both $c = S_0 - s - p$ and $e = E_0 - S_0 + s + p$
     yields two source nodes, $E$ (`j = 0`) and $C$ (`j = 2`).

-/

@[expose] public section

namespace Papers.arxiv_2408_00143

/-! ### 1. Full 4D Michaelis–Menten Mass-Action System and Conserved Quantities -/

section MassActionSystem

/-- Vector field of the full 4D Michaelis–Menten enzyme kinetics model (Eq. `\ref{eq:michael}`):
`de/dt = (k_{-1} + k_2) c - k_1 e s`,
`ds/dt = k_{-1} c - k_1 e s`,
`dc/dt = k_1 e s - (k_{-1} + k_2) c`,
`dp/dt = k_2 c`,
with state coordinates `x 0 = e`, `x 1 = s`, `x 2 = c`, `x 3 = p`. -/
def mmField (k1 km1 k2 : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(km1 + k2) * x 2 - k1 * x 0 * x 1,
    km1 * x 2 - k1 * x 0 * x 1,
    k1 * x 0 * x 1 - (km1 + k2) * x 2,
    k2 * x 2]

@[simp]
theorem mmField_zero (k1 km1 k2 : ℝ) (x : Fin 4 → ℝ) :
    mmField k1 km1 k2 x 0 = (km1 + k2) * x 2 - k1 * x 0 * x 1 :=
  rfl

@[simp]
theorem mmField_one (k1 km1 k2 : ℝ) (x : Fin 4 → ℝ) :
    mmField k1 km1 k2 x 1 = km1 * x 2 - k1 * x 0 * x 1 :=
  rfl

@[simp]
theorem mmField_two (k1 km1 k2 : ℝ) (x : Fin 4 → ℝ) :
    mmField k1 km1 k2 x 2 = k1 * x 0 * x 1 - (km1 + k2) * x 2 :=
  rfl

@[simp]
theorem mmField_three (k1 km1 k2 : ℝ) (x : Fin 4 → ℝ) :
    mmField k1 km1 k2 x 3 = k2 * x 2 :=
  rfl

/-- Total enzyme concentration `E_0(e, s, c, p) = e + c` (Eq. `\ref{eq:conserved_mm}`). -/
def mmEnzymeTotal (x : Fin 4 → ℝ) : ℝ :=
  x 0 + x 2

@[simp]
theorem mmEnzymeTotal_apply (x : Fin 4 → ℝ) :
    mmEnzymeTotal x = x 0 + x 2 :=
  rfl

/-- Total substrate concentration `S_0(e, s, c, p) = s + c + p` (Eq. `\ref{eq:conserved_mm}`). -/
def mmSubstrateTotal (x : Fin 4 → ℝ) : ℝ :=
  x 1 + x 2 + x 3

@[simp]
theorem mmSubstrateTotal_apply (x : Fin 4 → ℝ) :
    mmSubstrateTotal x = x 1 + x 2 + x 3 :=
  rfl

/-- Coordinate projection `x ↦ x k` as a continuous linear functional on `Fin 4 → ℝ`. -/
private noncomputable def mmCoordCLM (k : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k

private noncomputable def mmEnzymeTotalCLM : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  mmCoordCLM 0 + mmCoordCLM 2

private theorem mmEnzymeTotal_eq_clm : mmEnzymeTotal = ⇑mmEnzymeTotalCLM := by
  ext x
  simp [mmEnzymeTotalCLM, mmCoordCLM]

private noncomputable def mmSubstrateTotalCLM : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  mmCoordCLM 1 + mmCoordCLM 2 + mmCoordCLM 3

private theorem mmSubstrateTotal_eq_clm : mmSubstrateTotal = ⇑mmSubstrateTotalCLM := by
  ext x
  simp [mmSubstrateTotalCLM, mmCoordCLM]

/-- Total enzyme `e + c` is a conserved quantity of the 4D Michaelis–Menten vector field
`mmField k1 km1 k2` (Eq. `\ref{eq:conserved_mm}`). -/
theorem mmEnzymeTotal_isConservedQuantity (k1 km1 k2 : ℝ) :
    IsConservedQuantity (mmField k1 km1 k2) mmEnzymeTotal := by
  refine isConservedQuantity_of_grad_sum_zero
    (fun z ↦ by rw [mmEnzymeTotal_eq_clm]; exact mmEnzymeTotalCLM.differentiableAt) fun z ↦ ?_
  rw [mmEnzymeTotal_eq_clm, mmEnzymeTotalCLM.fderiv, Fin.sum_univ_four]
  simp only [mmEnzymeTotalCLM, mmCoordCLM, add_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_ne_one, mmField_zero,
    mmField_one, mmField_two, mmField_three]
  ring

/-- Total substrate `s + c + p` is a conserved quantity of the 4D Michaelis–Menten vector field
`mmField k1 km1 k2` (Eq. `\ref{eq:conserved_mm}`). -/
theorem mmSubstrateTotal_isConservedQuantity (k1 km1 k2 : ℝ) :
    IsConservedQuantity (mmField k1 km1 k2) mmSubstrateTotal := by
  refine isConservedQuantity_of_grad_sum_zero
    (fun z ↦ by rw [mmSubstrateTotal_eq_clm]; exact mmSubstrateTotalCLM.differentiableAt) fun z ↦ ?_
  rw [mmSubstrateTotal_eq_clm, mmSubstrateTotalCLM.fderiv, Fin.sum_univ_four]
  simp only [mmSubstrateTotalCLM, mmCoordCLM, add_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero, mmField_zero,
    mmField_one, mmField_two, mmField_three]
  ring

end MassActionSystem

/-! ### 2. Planar Reduction, Nondimensionalization, and QSSA Slow Manifold -/

section PlanarAndQSSA

/-- Planar `(s, c)` vector field obtained by eliminating `e = E_0 - c` using enzyme conservation
(Eq. `\ref{eq:michael2}`):
`ds/dt = k_{-1} c - k_1 (E_0 - c) s`,
`dc/dt = k_1 (E_0 - c) s - (k_{-1} + k_2) c`,
with state coordinates `y 0 = s`, `y 1 = c`. -/
def mmPlanarField (k1 km1 k2 E0 : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![km1 * y 1 - k1 * (E0 - y 1) * y 0,
    k1 * (E0 - y 1) * y 0 - (km1 + k2) * y 1]

@[simp]
theorem mmPlanarField_zero (k1 km1 k2 E0 : ℝ) (y : Fin 2 → ℝ) :
    mmPlanarField k1 km1 k2 E0 y 0 = km1 * y 1 - k1 * (E0 - y 1) * y 0 :=
  rfl

@[simp]
theorem mmPlanarField_one (k1 km1 k2 E0 : ℝ) (y : Fin 2 → ℝ) :
    mmPlanarField k1 km1 k2 E0 y 1 = k1 * (E0 - y 1) * y 0 - (km1 + k2) * y 1 :=
  rfl

/-- If `x : ℝ → Fin 4 → ℝ` is a forward-time trajectory of `mmField k1 km1 k2` with initial total
enzyme `mmEnzymeTotal (x 0) = E0`, then `t ↦ ![x t 1, x t 2]` is a forward-time trajectory of the
planar system `mmPlanarField k1 km1 k2 E0` (Eq. `\ref{eq:michael2}`). -/
theorem mm_planar_reduction {k1 km1 k2 E0 : ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx : IsTrajectory (mmField k1 km1 k2) x) (hE0 : mmEnzymeTotal (x 0) = E0) :
    IsTrajectory (mmPlanarField k1 km1 k2 E0) (fun t ↦ ![x t 1, x t 2]) := by
  intro t ht
  have hcons : x t 0 + x t 2 = E0 := by
    have h := mmEnzymeTotal_isConservedQuantity k1 km1 k2 x hx t ht
    simp only [mmEnzymeTotal_apply] at h hE0
    linarith
  have he : E0 - x t 2 = x t 0 := by linarith
  have hcoord : ∀ k : Fin 4, HasFDerivAt (fun s ↦ x s k)
      (ContinuousLinearMap.toSpanSingleton ℝ (mmField k1 km1 k2 (x t) k)) t := by
    intro k
    have hcomp := (mmCoordCLM k).hasFDerivAt.comp t (hasDerivAt_iff_hasFDerivAt.mp (hx t ht))
    have hdf : (mmCoordCLM k ∘L ContinuousLinearMap.toSpanSingleton ℝ (mmField k1 km1 k2 (x t))) =
        ContinuousLinearMap.toSpanSingleton ℝ (mmField k1 km1 k2 (x t) k) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [mmCoordCLM]
    rwa [hdf] at hcomp
  rw [hasDerivAt_iff_hasFDerivAt]
  have hf : ContinuousLinearMap.toSpanSingleton ℝ (mmPlanarField k1 km1 k2 E0 ![x t 1, x t 2]) =
      ContinuousLinearMap.pi fun i : Fin 2 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (mmPlanarField k1 km1 k2 E0 ![x t 1, x t 2] i) := by
    refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
    fin_cases i <;> simp
  rw [hf, hasFDerivAt_pi]
  intro i
  fin_cases i
  · simpa [mmPlanarField, mmField, he] using hcoord 1
  · simpa [mmPlanarField, mmField, he] using hcoord 2

/-- Dimensionless parameter `ε = E_0 k_1 / (k_{-1} + k_2)` measuring the ratio of initial enzyme
concentration to the Michaelis–Menten dissociation constant (line 423). -/
noncomputable def mmEps (k1 km1 k2 E0 : ℝ) : ℝ :=
  E0 * k1 / (km1 + k2)

@[simp]
theorem mmEps_def (k1 km1 k2 E0 : ℝ) :
    mmEps k1 km1 k2 E0 = E0 * k1 / (km1 + k2) :=
  rfl

/-- Dimensionless catalytic efficiency ratio `η = k_2 / (k_{-1} + k_2)` (line 423). -/
noncomputable def mmEta (km1 k2 : ℝ) : ℝ :=
  k2 / (km1 + k2)

@[simp]
theorem mmEta_def (km1 k2 : ℝ) :
    mmEta km1 k2 = k2 / (km1 + k2) :=
  rfl

/-- Maximum product formation velocity `V_{\max} = k_2 E_0` (line 428). -/
def mmVmax (k2 E0 : ℝ) : ℝ :=
  k2 * E0

@[simp]
theorem mmVmax_def (k2 E0 : ℝ) :
    mmVmax k2 E0 = k2 * E0 :=
  rfl

/-- Michaelis–Menten dissociation constant `K = (k_{-1} + k_2) / k_1` (line 428). -/
noncomputable def mmDissocConst (k1 km1 k2 : ℝ) : ℝ :=
  (km1 + k2) / k1

@[simp]
theorem mmDissocConst_def (k1 km1 k2 : ℝ) :
    mmDissocConst k1 km1 k2 = (km1 + k2) / k1 :=
  rfl

/-- Exact nondimensionalized ODE algebra (Eq. `\ref{eq:michael3}`): under the rescaling
`σ = k_1 s / (k_{-1} + k_2)`, `ρ = c / E_0`, and `τ = k_1 E_0 t`, the planar vector field
transforms into `dσ/dτ = -σ + (1 - η + σ) ρ` and `ε dρ/dτ = σ - (1 + σ) ρ`. -/
theorem mm_nondim_ode_algebra {k1 km1 k2 E0 s c : ℝ}
    (hk12 : km1 + k2 ≠ 0) (hk1 : k1 ≠ 0) (hE0 : E0 ≠ 0) :
    let σ := k1 * s / (km1 + k2)
    let ρ := c / E0
    (k1 / (km1 + k2)) * (km1 * c - k1 * (E0 - c) * s) / (k1 * E0) =
      -σ + (1 - mmEta km1 k2 + σ) * ρ ∧
    mmEps k1 km1 k2 E0 * ((1 / E0) * (k1 * (E0 - c) * s - (km1 + k2) * c) / (k1 * E0)) =
      σ - (1 + σ) * ρ := by
  dsimp only [mmEta, mmEps]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Quasi-steady-state approximation (QSSA) Michaelis–Menten rate law (Eq. `\ref{eq:michael4}`):
projecting onto the slow manifold `ρ = σ / (1 + σ)` with `σ = k_1 s / (k_{-1} + k_2)` and
`c = E_0 ρ` yields `dp/dt = k_2 c = V_{\max} s / (K + s)`. -/
theorem mm_qssa_rate_law {k1 km1 k2 E0 s : ℝ}
    (hk1 : k1 ≠ 0) (hk12 : km1 + k2 ≠ 0) (hdenom : km1 + k2 + k1 * s ≠ 0) :
    let σ := k1 * s / (km1 + k2)
    let ρ := σ / (1 + σ)
    k2 * (E0 * ρ) = mmVmax k2 E0 * s / (mmDissocConst k1 km1 k2 + s) := by
  dsimp only [mmVmax, mmDissocConst]
  have h1σ : 1 + k1 * s / (km1 + k2) ≠ 0 := by
    intro h
    have hmul : (1 + k1 * s / (km1 + k2)) * (km1 + k2) = 0 := by rw [h, zero_mul]
    have hnum : (1 + k1 * s / (km1 + k2)) * (km1 + k2) = km1 + k2 + k1 * s := by
      field_simp
    exact hdenom (hnum ▸ hmul)
  have hKs : (km1 + k2) / k1 + s ≠ 0 := by
    intro h
    have hmul : ((km1 + k2) / k1 + s) * k1 = 0 := by rw [h, zero_mul]
    have hnum : ((km1 + k2) / k1 + s) * k1 = km1 + k2 + k1 * s := by
      field_simp
    exact hdenom (hnum ▸ hmul)
  field_simp

end PlanarAndQSSA

/-! ### 3. Inference Digraph Source Nodes Across Conservation Regimes -/

section InferenceDigraphs

/-- In the inference digraph of the full 4D Michaelis–Menten vector field `mmField k1 km1 k2`
with `k1 ≠ 0` and `k2 ≠ 0`, the product `P` (`j = 3`) is the unique source node
(Section 3.2, line 434). -/
theorem isSourceNode_mmField_iff (k1 km1 k2 : ℝ)
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) (j : Fin 4) :
    isSourceNode (inferenceDigraph (mmField k1 km1 k2)) j ↔ j = 3 := by
  rw [isSourceNode_inferenceDigraph_iff]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨0, ![0, 1, 0, 0], 1, ?_⟩
    simp [mmField, hk1]
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨0, ![1, 0, 0, 0], 1, ?_⟩
    simp [mmField, hk1]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨3, ![0, 0, 0, 0], 1, ?_⟩
    simp [mmField, hk2]
  · simp only [Fin.reduceFinMk, Fin.isValue, iff_true]
    intro i x v
    fin_cases i <;> simp [mmField, Function.update]

/-- Reduced Michaelis–Menten vector field obtained by imposing enzyme conservation `e = E_0 - c`
(Subsubsection 3.2.1, Eq. `\ref{eq:michael_red_1}`). -/
def mmEnzymeRedField (k1 km1 k2 E0 : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(km1 + k2) * x 2 - k1 * (E0 - x 2) * x 1,
    km1 * x 2 - k1 * (E0 - x 2) * x 1,
    k1 * (E0 - x 2) * x 1 - (km1 + k2) * x 2,
    k2 * x 2]

@[simp]
theorem mmEnzymeRedField_zero (k1 km1 k2 E0 : ℝ) (x : Fin 4 → ℝ) :
    mmEnzymeRedField k1 km1 k2 E0 x 0 = (km1 + k2) * x 2 - k1 * (E0 - x 2) * x 1 :=
  rfl

@[simp]
theorem mmEnzymeRedField_one (k1 km1 k2 E0 : ℝ) (x : Fin 4 → ℝ) :
    mmEnzymeRedField k1 km1 k2 E0 x 1 = km1 * x 2 - k1 * (E0 - x 2) * x 1 :=
  rfl

@[simp]
theorem mmEnzymeRedField_two (k1 km1 k2 E0 : ℝ) (x : Fin 4 → ℝ) :
    mmEnzymeRedField k1 km1 k2 E0 x 2 = k1 * (E0 - x 2) * x 1 - (km1 + k2) * x 2 :=
  rfl

@[simp]
theorem mmEnzymeRedField_three (k1 km1 k2 E0 : ℝ) (x : Fin 4 → ℝ) :
    mmEnzymeRedField k1 km1 k2 E0 x 3 = k2 * x 2 :=
  rfl

/-- `mmEnzymeRedField k1 km1 k2 E0` agrees with `mmField k1 km1 k2` on the level set
`mmEnzymeTotal x = E0`. -/
theorem mmEnzymeRedField_eq_mmField_of_enzymeTotal {k1 km1 k2 E0 : ℝ} {x : Fin 4 → ℝ}
    (hxE : mmEnzymeTotal x = E0) :
    mmEnzymeRedField k1 km1 k2 E0 x = mmField k1 km1 k2 x := by
  have hx0 : E0 - x 2 = x 0 := by
    simp only [mmEnzymeTotal_apply] at hxE
    linarith
  ext i
  fin_cases i <;> simp [hx0]

/-- After imposing only enzyme conservation `e = E_0 - c`, the inference digraph of
`mmEnzymeRedField k1 km1 k2 E0` has two source nodes: `E` (`j = 0`) and `P` (`j = 3`)
(Subsubsection 3.2.1, line 452). -/
theorem isSourceNode_mmEnzymeRedField_iff (k1 km1 k2 : ℝ)
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) (E0 : ℝ) (j : Fin 4) :
    isSourceNode (inferenceDigraph (mmEnzymeRedField k1 km1 k2 E0)) j ↔ j = 0 ∨ j = 3 := by
  rw [isSourceNode_inferenceDigraph_iff]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, true_or, iff_true]
    intro i x v
    fin_cases i <;> simp [mmEnzymeRedField, Function.update]
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, or_self, iff_false, not_forall]
    by_cases hE0 : E0 = 0
    · refine ⟨1, ![0, 0, 1, 0], 1, ?_⟩
      subst hE0
      simp [mmEnzymeRedField, hk1]
    · refine ⟨1, ![0, 0, 0, 0], 1, ?_⟩
      simp [mmEnzymeRedField, hk1, hE0]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, or_self, iff_false, not_forall]
    refine ⟨3, ![0, 0, 0, 0], 1, ?_⟩
    simp [mmEnzymeRedField, hk2]
  · simp only [Fin.reduceFinMk, Fin.isValue, or_true, iff_true]
    intro i x v
    fin_cases i <;> simp [mmEnzymeRedField, Function.update]

/-- Reduced Michaelis–Menten vector field obtained by imposing substrate conservation
`c = S_0 - s - p` (Subsubsection 3.2.2, Eq. `\ref{eq:michael_red_2}`). -/
def mmSubstrateRedField (k1 km1 k2 S0 : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(km1 + k2) * (S0 - x 1 - x 3) - k1 * x 0 * x 1,
    km1 * (S0 - x 1 - x 3) - k1 * x 0 * x 1,
    k1 * x 0 * x 1 - (km1 + k2) * (S0 - x 1 - x 3),
    k2 * (S0 - x 1 - x 3)]

@[simp]
theorem mmSubstrateRedField_zero (k1 km1 k2 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmSubstrateRedField k1 km1 k2 S0 x 0 = (km1 + k2) * (S0 - x 1 - x 3) - k1 * x 0 * x 1 :=
  rfl

@[simp]
theorem mmSubstrateRedField_one (k1 km1 k2 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmSubstrateRedField k1 km1 k2 S0 x 1 = km1 * (S0 - x 1 - x 3) - k1 * x 0 * x 1 :=
  rfl

@[simp]
theorem mmSubstrateRedField_two (k1 km1 k2 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmSubstrateRedField k1 km1 k2 S0 x 2 = k1 * x 0 * x 1 - (km1 + k2) * (S0 - x 1 - x 3) :=
  rfl

@[simp]
theorem mmSubstrateRedField_three (k1 km1 k2 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmSubstrateRedField k1 km1 k2 S0 x 3 = k2 * (S0 - x 1 - x 3) :=
  rfl

/-- `mmSubstrateRedField k1 km1 k2 S0` agrees with `mmField k1 km1 k2` on the level set
`mmSubstrateTotal x = S0`. -/
theorem mmSubstrateRedField_eq_mmField_of_substrateTotal {k1 km1 k2 S0 : ℝ} {x : Fin 4 → ℝ}
    (hxS : mmSubstrateTotal x = S0) :
    mmSubstrateRedField k1 km1 k2 S0 x = mmField k1 km1 k2 x := by
  have hx2 : S0 - x 1 - x 3 = x 2 := by
    simp only [mmSubstrateTotal_apply] at hxS
    linarith
  ext i
  fin_cases i <;> simp [hx2]

/-- After imposing substrate conservation `c = S_0 - s - p`, the complex `C` (`j = 2`) becomes
the unique source node in `inferenceDigraph (mmSubstrateRedField k1 km1 k2 S0)` when `k1 ≠ 0` and
`k2 ≠ 0` (Subsubsection 3.2.2, line 467). -/
theorem isSourceNode_mmSubstrateRedField_iff (k1 km1 k2 : ℝ)
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) (S0 : ℝ) (j : Fin 4) :
    isSourceNode (inferenceDigraph (mmSubstrateRedField k1 km1 k2 S0)) j ↔ j = 2 := by
  rw [isSourceNode_inferenceDigraph_iff]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨0, ![0, 1, 0, 0], 1, ?_⟩
    simp [mmSubstrateRedField, hk1]
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨3, ![0, 0, 0, 0], 1, ?_⟩
    suffices h : k2 * (S0 - 1 - 0) ≠ k2 * (S0 - 0 - 0) by
      simpa only [Fin.isValue, mmSubstrateRedField_three, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, Matrix.cons_val_three, Function.update_self, Matrix.cons_val_one,
        Matrix.cons_val]
    intro h
    exact hk2 (by linarith)
  · simp only [Fin.reduceFinMk, Fin.isValue, iff_true]
    intro i x v
    fin_cases i <;> simp [mmSubstrateRedField, Function.update]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨3, ![0, 0, 0, 0], 1, ?_⟩
    suffices h : k2 * (S0 - 0 - 1) ≠ k2 * (S0 - 0 - 0) by
      simpa only [Fin.isValue, mmSubstrateRedField_three, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, Matrix.cons_val_one, Function.update_self, Matrix.cons_val_three,
        Matrix.cons_val]
    intro h
    exact hk2 (by linarith)

/-- Symmetrically reduced Michaelis–Menten vector field obtained by substituting
`s = S_0 - c - p` (Subsubsection 3.2.2, line 467). -/
def mmSubstrateRedSField (k1 km1 k2 S0 : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(km1 + k2) * x 2 - k1 * x 0 * (S0 - x 2 - x 3),
    km1 * x 2 - k1 * x 0 * (S0 - x 2 - x 3),
    k1 * x 0 * (S0 - x 2 - x 3) - (km1 + k2) * x 2,
    k2 * x 2]

@[simp]
theorem mmSubstrateRedSField_zero (k1 km1 k2 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmSubstrateRedSField k1 km1 k2 S0 x 0 = (km1 + k2) * x 2 - k1 * x 0 * (S0 - x 2 - x 3) :=
  rfl

@[simp]
theorem mmSubstrateRedSField_one (k1 km1 k2 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmSubstrateRedSField k1 km1 k2 S0 x 1 = km1 * x 2 - k1 * x 0 * (S0 - x 2 - x 3) :=
  rfl

@[simp]
theorem mmSubstrateRedSField_two (k1 km1 k2 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmSubstrateRedSField k1 km1 k2 S0 x 2 = k1 * x 0 * (S0 - x 2 - x 3) - (km1 + k2) * x 2 :=
  rfl

@[simp]
theorem mmSubstrateRedSField_three (k1 km1 k2 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmSubstrateRedSField k1 km1 k2 S0 x 3 = k2 * x 2 :=
  rfl

/-- `mmSubstrateRedSField k1 km1 k2 S0` agrees with `mmField k1 km1 k2` on the level set
`mmSubstrateTotal x = S0`. -/
theorem mmSubstrateRedSField_eq_mmField_of_substrateTotal {k1 km1 k2 S0 : ℝ} {x : Fin 4 → ℝ}
    (hxS : mmSubstrateTotal x = S0) :
    mmSubstrateRedSField k1 km1 k2 S0 x = mmField k1 km1 k2 x := by
  have hx1 : S0 - x 2 - x 3 = x 1 := by
    simp only [mmSubstrateTotal_apply] at hxS
    linarith
  ext i
  fin_cases i <;> simp [hx1]

/-- After imposing substrate conservation via `s = S_0 - c - p`, the substrate `S` (`j = 1`)
becomes the unique source node in `inferenceDigraph (mmSubstrateRedSField k1 km1 k2 S0)` when
`k1 ≠ 0` and `k2 ≠ 0` (Subsubsection 3.2.2, line 467). -/
theorem isSourceNode_mmSubstrateRedSField_iff (k1 km1 k2 : ℝ)
    (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) (S0 : ℝ) (j : Fin 4) :
    isSourceNode (inferenceDigraph (mmSubstrateRedSField k1 km1 k2 S0)) j ↔ j = 1 := by
  rw [isSourceNode_inferenceDigraph_iff]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    by_cases hS0 : S0 = 0
    · refine ⟨0, ![0, 0, 1, 0], 1, ?_⟩
      subst hS0
      simp [mmSubstrateRedSField, hk1]
    · refine ⟨0, ![0, 0, 0, 0], 1, ?_⟩
      simp [mmSubstrateRedSField, hk1, hS0]
  · simp only [Fin.mk_one, Fin.isValue, iff_true]
    intro i x v
    fin_cases i <;> simp [mmSubstrateRedSField, Function.update]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨3, ![0, 0, 0, 0], 1, ?_⟩
    simp [mmSubstrateRedSField, hk2]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨0, ![1, 0, 0, 0], 1, ?_⟩
    suffices h :
        (km1 + k2) * 0 - k1 * 1 * (S0 - 0 - 1) ≠ (km1 + k2) * 0 - k1 * 1 * (S0 - 0 - 0) by
      simpa only [Fin.isValue, mmSubstrateRedSField_zero, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, Matrix.cons_val_two, Matrix.cons_val_zero, Function.update_self,
        Matrix.cons_val_three, Matrix.cons_val]
    intro h
    exact hk1 (by linarith)

/-- Reduced Michaelis–Menten vector field obtained by imposing both substrate conservation
`c = S_0 - s - p` and enzyme conservation `e = E_0 - c = E_0 - S_0 + s + p`
(Subsubsection 3.2.3, Eq. `\ref{eq:michael_red_3}`). -/
def mmBothRedField (k1 km1 k2 E0 S0 : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(km1 + k2) * (S0 - x 1 - x 3) - k1 * (E0 - S0 + x 1 + x 3) * x 1,
    km1 * (S0 - x 1 - x 3) - k1 * (E0 - S0 + x 1 + x 3) * x 1,
    k1 * (E0 - S0 + x 1 + x 3) * x 1 - (km1 + k2) * (S0 - x 1 - x 3),
    k2 * (S0 - x 1 - x 3)]

@[simp]
theorem mmBothRedField_zero (k1 km1 k2 E0 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmBothRedField k1 km1 k2 E0 S0 x 0 =
      (km1 + k2) * (S0 - x 1 - x 3) - k1 * (E0 - S0 + x 1 + x 3) * x 1 :=
  rfl

@[simp]
theorem mmBothRedField_one (k1 km1 k2 E0 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmBothRedField k1 km1 k2 E0 S0 x 1 =
      km1 * (S0 - x 1 - x 3) - k1 * (E0 - S0 + x 1 + x 3) * x 1 :=
  rfl

@[simp]
theorem mmBothRedField_two (k1 km1 k2 E0 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmBothRedField k1 km1 k2 E0 S0 x 2 =
      k1 * (E0 - S0 + x 1 + x 3) * x 1 - (km1 + k2) * (S0 - x 1 - x 3) :=
  rfl

@[simp]
theorem mmBothRedField_three (k1 km1 k2 E0 S0 : ℝ) (x : Fin 4 → ℝ) :
    mmBothRedField k1 km1 k2 E0 S0 x 3 = k2 * (S0 - x 1 - x 3) :=
  rfl

/-- `mmBothRedField k1 km1 k2 E0 S0` agrees with `mmField k1 km1 k2` on the joint level set
`mmEnzymeTotal x = E0 ∧ mmSubstrateTotal x = S0`. -/
theorem mmBothRedField_eq_mmField_of_conserved {k1 km1 k2 E0 S0 : ℝ} {x : Fin 4 → ℝ}
    (hxE : mmEnzymeTotal x = E0) (hxS : mmSubstrateTotal x = S0) :
    mmBothRedField k1 km1 k2 E0 S0 x = mmField k1 km1 k2 x := by
  simp only [mmEnzymeTotal_apply, mmSubstrateTotal_apply] at hxE hxS
  have hx2 : S0 - x 1 - x 3 = x 2 := by linarith
  have hx0 : E0 - S0 + x 1 + x 3 = x 0 := by linarith
  ext i
  fin_cases i <;> simp [hx0, hx2]

/-- After imposing both enzyme and substrate conservation (`c = S_0 - s - p` and
`e = E_0 - S_0 + s + p`), the inference digraph of `mmBothRedField k1 km1 k2 E0 S0` has two source
nodes: `E` (`j = 0`) and `C` (`j = 2`) (Subsubsection 3.2.3, line 479). -/
theorem isSourceNode_mmBothRedField_iff (k1 km1 k2 : ℝ)
    (hk2 : k2 ≠ 0) (E0 S0 : ℝ) (j : Fin 4) :
    isSourceNode (inferenceDigraph (mmBothRedField k1 km1 k2 E0 S0)) j ↔ j = 0 ∨ j = 2 := by
  rw [isSourceNode_inferenceDigraph_iff]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, true_or, iff_true]
    intro i x v
    fin_cases i <;> simp [mmBothRedField, Function.update]
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, or_self, iff_false, not_forall]
    refine ⟨3, ![0, 0, 0, 0], 1, ?_⟩
    suffices h : k2 * (S0 - 1 - 0) ≠ k2 * (S0 - 0 - 0) by
      simpa only [Fin.isValue, mmBothRedField_three, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, Matrix.cons_val_three, Function.update_self, Matrix.cons_val_one,
        Matrix.cons_val]
    intro h
    exact hk2 (by linarith)
  · simp only [Fin.reduceFinMk, Fin.isValue, or_true, iff_true]
    intro i x v
    fin_cases i <;> simp [mmBothRedField, Function.update]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, or_self, iff_false, not_forall]
    refine ⟨3, ![0, 0, 0, 0], 1, ?_⟩
    suffices h : k2 * (S0 - 0 - 1) ≠ k2 * (S0 - 0 - 0) by
      simpa only [Fin.isValue, mmBothRedField_three, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, Matrix.cons_val_one, Function.update_self, Matrix.cons_val_three,
        Matrix.cons_val]
    intro h
    exact hk2 (by linarith)

end InferenceDigraphs

end Papers.arxiv_2408_00143
