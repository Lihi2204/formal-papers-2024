module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. J. J. Heuts, M. C. F. Donkers, "A
   Modelling Framework for Energy-Management and Eco-Driving Problems using Convex Relaxations",
   arXiv:2405.00447 (v1), https://arxiv.org/abs/2405.00447v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00447.Framework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Convex Relaxations, Dual Multiplier Stationarity, and Output Regularization

This module formalizes, under standard Lean axioms, exactness criteria, Karush–Kuhn–Tucker dual
stationarity, and output-penalty regularization for convex-relaxed power-network optimal control
problems:

1. **Unique converter root tightening**: first-order convex subgradient inequalities, strict
   antitonicity, Newton-step bracketing, Intermediate Value Theorem root uniqueness, and
   `PowerNetworkOCP.tightenTrajectory`.
2. **Unconditional exactness under output-node dissipativity**: under `ReqConvex`,
   `ReqStrictDecOutput`, `ReqNonnegCostAndGain`, and `IsOutputNodeDissipative`, output tightening
   projects relaxed trajectories into `nonconvexFeasibleSet` without increasing cost, yielding
   `pCR = pNC` unconditionally in `EReal` and exactness of relaxed minimizers on `0 < b_m`.
3. **KKT / dual-multiplier exactness on general conservative–dissipative networks**: output
   stationarity `b_m + (Gᵀ λ_k)_m + (∂h_m/∂y) μ_{k,m} = 0`, nonnegativity `0 ≤ λ_{k,j}` at
   dissipative nodes, partial Lagrangian saddle-point optimality (`dCR = pCR`), and primal-dual
   exactness (`w ∈ nonconvexFeasibleSet` and `pCR = pNC`) whenever `0 < b_m + (Gᵀ λ_k)_m`.
4. **Output-penalty regularization (`PowerNetworkOCP.regularize`)**: enforcing converter equality
   on all relaxed global minimizers via `0 < b_m + σ_m` with quantitative suboptimality bounds,
   illustrated on `dissipativeMultiMinOCP`.

## Main declarations

- `Papers.arxiv_2405_00447.convexOn_add_fderiv_sub_le`,
  `Papers.arxiv_2405_00447.existsUnique_root_of_convexOn_univ_deriv_neg`,
  `Papers.arxiv_2405_00447.quadConverter_reqConvex_and_strictDec`.
- `Papers.arxiv_2405_00447.PowerNetworkOCP.tightenTrajectory`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.IsOutputNodeDissipative`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.pCR_eq_pNC_of_outputNodeDissipative`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.isMinOn_tightenTrajectory_of_isMinOn_relaxed`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.evalConverter_eq_zero_of_isMinOn_of_pos_b`.
- `Papers.arxiv_2405_00447.PowerNetworkOCP.kktConvMult`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.kktNetMult`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.kkt_y_stationarity`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.kktNetMult_nonneg_of_isDissipative`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.exact_nonconvex_and_pCR_eq_pNC_of_isKKTPoint`.
- `Papers.arxiv_2405_00447.PowerNetworkOCP.regularize`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.mem_nonconvexFeasibleSet_of_isMinOn_regularize`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.objective_le_add_penalty_of_isMinOn_regularize`,
  `Papers.arxiv_2405_00447.dissipativeMultiMinOCP_regularize_exact`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.00447v1`):
- `\label{th}`, `\label{eq:dual}` (Section III-A): `tightenTrajectory`, `IsOutputNodeDissipative`,
  `pCR_eq_pNC_of_outputNodeDissipative`, `kkt_y_stationarity`,
  `exact_nonconvex_and_pCR_eq_pNC_of_isKKTPoint`.
- Section III-B (Enforcing Exact Relaxations): `regularize`,
  `mem_nonconvexFeasibleSet_of_isMinOn_regularize`,
  `objective_le_add_penalty_of_isMinOn_regularize`,
  `dissipativeMultiMinOCP`, `dissipativeMultiMinOCP_regularize_exact`.

## Formalization Notes

In `main.tex` (`arXiv:2405.00447v1`, lines 339–357),
the proof argues from `b > 0`, `G > 0`, `∂h/∂y < 0`, and `bᵀ + Gᵀ λ_k + (∂h/∂y) μ_k = 0` that
`λ_k < 0` cannot occur without violating `μ_k ≥ 0`, and that if `bᵀ + Gᵀ λ_k = 0` and `μ_k = 0`
then `y_k` can be reduced until `h_m = 0`. Both steps hold when converter outputs feed dissipative
nodes (`IsOutputNodeDissipative`), giving `pCR = pNC` unconditionally. At an energy-conserving node
(`s_{k,j} = 0`), however, the equality multiplier `λ_{k,j}` is sign-unrestricted and can satisfy
`-b_m / G_{j,m} ≤ λ_{k,j} < 0` while `μ_{k,m} ≥ 0`, and reducing `y_{k,m}` cannot be absorbed into
`s_{k,j} = 0` (see `ConservativeGapCounterexample` for a witness with `pCR = 1 / 2 < 1 = pNC`).
On general networks with conservative nodes, exactness holds under `0 < b_m + (Gᵀ λ_k)_m`
(`exact_nonconvex_and_pCR_eq_pNC_of_isKKTPoint`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2405_00447

/-! ### 1. First-Order Convexity and Unique Converter Root Tightening -/

/-- First-order subgradient inequality for Fréchet-differentiable convex functions on a convex set:
`f x + f' (y - x) ≤ f y` for all `x, y ∈ s`. -/
theorem convexOn_add_fderiv_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {x y : E} {f' : E →L[ℝ] ℝ}
    (hconv : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hf : HasFDerivAt f f' x) :
    f x + f' (y - x) ≤ f y := by
  let φ : ℝ → E := fun t ↦ x + t • (y - x)
  have hφ : HasDerivAt φ (y - x) 0 := by
    simpa [φ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hcomp : HasDerivAt (f ∘ φ) (f' (y - x)) 0 :=
    (by simpa [φ] using hf : HasFDerivAt f f' (φ 0)).comp_hasDerivAt 0 hφ
  have hslope : Tendsto (fun t : ℝ ↦ (f (φ t) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 (f' (y - x))) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _; simp [slope_def_field, φ]
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (f (φ t) - f x) / t ≤ f y - f x := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht0 ht1
    have hcomb : (1 - t) • x + t • y = φ t := by
      dsimp only [φ]; rw [sub_smul, one_smul, smul_sub]; abel
    have hle := hconv.2 hx hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [hcomb] at hle; simp only [smul_eq_mul] at hle
    rw [div_le_iff₀ ht0]; linarith
  linarith [le_of_tendsto hslope hbound]

/-- Scalar first-order convexity inequality `g yStar + deriv g yStar * (y - yStar) ≤ g y` on `ℝ`. -/
theorem convexOn_univ_add_deriv_sub_le {g : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ g)
    {yStar : ℝ} (hd : DifferentiableAt ℝ g yStar) (y : ℝ) :
    g yStar + deriv g yStar * (y - yStar) ≤ g y := by
  have h := convexOn_add_fderiv_sub_le hconv (mem_univ yStar) (mem_univ y) hd.hasDerivAt.hasFDerivAt
  simpa [ContinuousLinearMap.smulRight_apply, mul_comm] using h

/-- A differentiable convex function on `ℝ` with strictly negative derivative everywhere is
strictly decreasing (`StrictAnti`) and continuous on `ℝ`. -/
theorem strictAnti_and_continuous_of_convexOn_univ_deriv_neg {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (hdec : ∀ y : ℝ, DifferentiableAt ℝ g y ∧ deriv g y < 0) :
    StrictAnti g ∧ Continuous g :=
  ⟨fun y₁ y₂ hy ↦ by
      linarith [convexOn_univ_add_deriv_sub_le hconv (hdec y₂).1 y₁,
        mul_pos_of_neg_of_neg (hdec y₂).2 (sub_neg.2 hy)],
    Differentiable.continuous fun y ↦ (hdec y).1⟩

/-- Newton-step lower bracketing for a convex strictly decreasing scalar function: if `g yStar ≤ 0`,
then `y₀ := yStar - g yStar / deriv g yStar` satisfies `y₀ ≤ yStar` and `0 ≤ g y₀`. -/
theorem newtonStep_le_and_nonneg_of_convexOn_univ_deriv_neg {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (hdec : ∀ y : ℝ, DifferentiableAt ℝ g y ∧ deriv g y < 0)
    {yStar : ℝ} (hyStar : g yStar ≤ 0) :
    yStar - g yStar / deriv g yStar ≤ yStar ∧ 0 ≤ g (yStar - g yStar / deriv g yStar) := by
  have hd_neg : deriv g yStar < 0 := (hdec yStar).2
  refine ⟨sub_le_self yStar (div_nonneg_of_nonpos hyStar hd_neg.le), ?_⟩
  have hsub := convexOn_univ_add_deriv_sub_le hconv (hdec yStar).1 (yStar - g yStar / deriv g yStar)
  have hcancel : g yStar + deriv g yStar * (yStar - g yStar / deriv g yStar - yStar) = 0 := by
    have hne : deriv g yStar ≠ 0 := hd_neg.ne; field_simp [hne]; ring
  linarith

/-- Existence, uniqueness, and order comparison of the root `g yTilde = 0` for a convex
differentiable scalar function `g : ℝ → ℝ` with `deriv g < 0` given `g yStar ≤ 0`. -/
theorem existsUnique_root_of_convexOn_univ_deriv_neg {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (hdec : ∀ y : ℝ, DifferentiableAt ℝ g y ∧ deriv g y < 0)
    {yStar : ℝ} (hyStar : g yStar ≤ 0) :
    (∃! yTilde : ℝ, g yTilde = 0) ∧
      ∀ yTilde : ℝ, g yTilde = 0 →
        yTilde ≤ yStar ∧ (yTilde = yStar ↔ g yStar = 0) ∧ (yTilde < yStar ↔ g yStar < 0) := by
  obtain ⟨hanti, hcont⟩ := strictAnti_and_continuous_of_convexOn_univ_deriv_neg hconv hdec
  obtain ⟨hy0_le, hy0_nonneg⟩ :=
    newtonStep_le_and_nonneg_of_convexOn_univ_deriv_neg hconv hdec hyStar
  rcases intermediate_value_Icc' hy0_le hcont.continuousOn ⟨hyStar, hy0_nonneg⟩ with
    ⟨yTilde, ⟨_, hyTilde_le⟩, hyTilde_eq⟩
  have huniq : ∀ y : ℝ, g y = 0 → y = yTilde := fun y hy ↦
    hanti.injective (hy.trans hyTilde_eq.symm)
  refine ⟨⟨yTilde, hyTilde_eq, huniq⟩, fun y hy ↦ ?_⟩
  have hy_eq : y = yTilde := huniq y hy
  have heq_iff : y = yStar ↔ g yStar = 0 :=
    ⟨fun h ↦ h ▸ hy, fun h ↦ hy_eq.trans (huniq yStar h).symm⟩
  exact ⟨hy_eq ▸ hyTilde_le, heq_iff, ⟨fun hlt ↦ lt_of_le_of_ne hyStar (mt heq_iff.2 hlt.ne),
    fun hlt ↦ lt_of_le_of_ne (hy_eq ▸ hyTilde_le) (mt heq_iff.1 hlt.ne)⟩⟩

namespace PowerNetworkOCP
section Tightening
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Under `ReqConvex`, for any subsystem slice `(xm, um) ∈ P.subsysBox k m`, the scalar output map
`y ↦ P.h m xm um y` is convex on `Set.univ`. -/
theorem ReqConvex.convexOn_univ_output {P : PowerNetworkOCP M J K nx nu} (hconv : P.ReqConvex)
    {k : Fin K} {m : Fin M} {xm : Fin (nx m) → ℝ} {um : Fin (nu m) → ℝ}
    (hbox : (xm, um) ∈ P.subsysBox k m) : ConvexOn ℝ Set.univ (fun y : ℝ ↦ P.h m xm um y) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hle := ((P.reqConvex_iff.1 hconv) k m).2
    ((P.mem_subsysCyl_iff k m (z := (xm, um, y₁))).2 hbox)
    ((P.mem_subsysCyl_iff k m (z := (xm, um, y₂))).2 hbox) ha hb hab
  have hxm : a • xm + b • xm = xm := by rw [← add_smul, hab, one_smul]
  have hum : a • um + b • um = um := by rw [← add_smul, hab, one_smul]
  simpa [hTuple_apply, Prod.smul_mk, Prod.mk_add_mk, hxm, hum, smul_eq_mul] using hle

/-- Under `ReqStrictDecOutput`, for any `(xm, um) ∈ P.subsysBox k m`, the scalar output map
`y ↦ P.h m xm um y` is differentiable everywhere on `ℝ` with strictly negative derivative. -/
theorem ReqStrictDecOutput.differentiableAt_and_deriv_neg_output {P : PowerNetworkOCP M J K nx nu}
    (hdec : P.ReqStrictDecOutput) {k : Fin K} {m : Fin M}
    {xm : Fin (nx m) → ℝ} {um : Fin (nu m) → ℝ}
    (hbox : (xm, um) ∈ P.subsysBox k m) (ym : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ ↦ P.h m xm um y) ym ∧
      deriv (fun y : ℝ ↦ P.h m xm um y) ym < 0 := by
  obtain ⟨hd, hneg⟩ := (P.reqStrictDecOutput_iff.1 hdec) k m xm um ym hbox
  have hemb : DifferentiableAt ℝ (fun y : ℝ ↦ (xm, um, y)) ym :=
    (differentiableAt_const xm).prodMk ((differentiableAt_const um).prodMk differentiableAt_id)
  have hcomp : (fun y : ℝ ↦ P.h m xm um y) = P.hTuple m ∘ fun y : ℝ ↦ (xm, um, y) := rfl
  exact ⟨hcomp ▸ hd.comp ym hemb, hneg⟩

/-- Existence and uniqueness of the tightened converter output root `ỹ ≤ w.y k m` for any
box-feasible trajectory `w` satisfying `P.evalConverter w k m ≤ 0`. -/
theorem existsUnique_converter_root {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    {w : Trajectory M J K nx nu} (hbox : P.IsBoxFeasible w)
    (k : Fin K) (m : Fin M) (heval : P.evalConverter w k m ≤ 0) :
    (∃! yTilde : ℝ,
        P.h m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) yTilde = 0) ∧
      ∀ yTilde : ℝ,
        P.h m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) yTilde = 0 →
        yTilde ≤ w.y k m ∧ (yTilde = w.y k m ↔ P.evalConverter w k m = 0) ∧
          (yTilde < w.y k m ↔ P.evalConverter w k m < 0) := by
  have hm := P.mem_subsysBox_of_isBoxFeasible hbox k m
  rw [evalConverter_apply] at heval ⊢
  exact existsUnique_root_of_convexOn_univ_deriv_neg
    (hconv.convexOn_univ_output hm) (hdec.differentiableAt_and_deriv_neg_output hm) heval

/-- Tightens converter outputs along trajectory `w` by replacing each `w.y k m` with the scalar
root of `P.h m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) · = 0` and absorbing the
output reduction `P.G *ᵥ (w.y k - ỹ k)` into the node slack `s k`. -/
noncomputable def tightenTrajectory (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : Trajectory M J K nx nu :=
  let yTilde : Fin K → Fin M → ℝ := fun k m ↦
    Classical.epsilon fun y : ℝ ↦
      P.h m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) y = 0
  ⟨w.x, w.u, yTilde, fun k ↦ w.s k + P.G *ᵥ (w.y k - yTilde k)⟩

theorem tightenTrajectory_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.tightenTrajectory w =
      let yTilde : Fin K → Fin M → ℝ := fun k m ↦
        Classical.epsilon fun y : ℝ ↦
          P.h m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) y = 0
      ⟨w.x, w.u, yTilde, fun k ↦ w.s k + P.G *ᵥ (w.y k - yTilde k)⟩ := rfl

@[simp, grind =] theorem tightenTrajectory_x (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : (P.tightenTrajectory w).x = w.x := rfl
@[simp, grind =] theorem tightenTrajectory_u (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : (P.tightenTrajectory w).u = w.u := rfl
@[simp, grind =] theorem tightenTrajectory_s (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (k : Fin K) :
    (P.tightenTrajectory w).s k = w.s k + P.G *ᵥ (w.y k - (P.tightenTrajectory w).y k) := rfl

/-- Under `ReqConvex` and `ReqStrictDecOutput`, `tightenTrajectory` satisfies every converter
equality `P.evalConverter (P.tightenTrajectory w) k m = 0` whenever `P.IsBoxFeasible w` and
`P.evalConverter w k m ≤ 0`. -/
theorem evalConverter_tightenTrajectory_eq_zero {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput) {w : Trajectory M J K nx nu}
    (hbox : P.IsBoxFeasible w) {k : Fin K} {m : Fin M} (heval : P.evalConverter w k m ≤ 0) :
    P.evalConverter (P.tightenTrajectory w) k m = 0 := by
  obtain ⟨⟨yTilde, hyTilde, _⟩, _⟩ := P.existsUnique_converter_root hconv hdec hbox k m heval
  rw [evalConverter_apply, tightenTrajectory_x, tightenTrajectory_u]
  exact Classical.epsilon_spec (p := fun y : ℝ ↦
    P.h m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) y = 0) ⟨yTilde, hyTilde⟩

/-- Tightening never increases any converter output: `(P.tightenTrajectory w).y k m ≤ w.y k m`. -/
theorem tightenTrajectory_y_le {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput) {w : Trajectory M J K nx nu}
    (hbox : P.IsBoxFeasible w) {k : Fin K} {m : Fin M} (heval : P.evalConverter w k m ≤ 0) :
    (P.tightenTrajectory w).y k m ≤ w.y k m := by
  have hroot := P.evalConverter_tightenTrajectory_eq_zero hconv hdec hbox heval
  rw [evalConverter_apply, tightenTrajectory_x, tightenTrajectory_u] at hroot
  exact ((P.existsUnique_converter_root hconv hdec hbox k m heval).2 _ hroot).1

/-- Tightened converter output `(k, m)` equals `w.y k m` iff converter `(k, m)` is active at `w`. -/
theorem tightenTrajectory_y_eq_iff {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput) {w : Trajectory M J K nx nu}
    (hbox : P.IsBoxFeasible w) {k : Fin K} {m : Fin M} (heval : P.evalConverter w k m ≤ 0) :
    (P.tightenTrajectory w).y k m = w.y k m ↔ P.evalConverter w k m = 0 := by
  have hroot := P.evalConverter_tightenTrajectory_eq_zero hconv hdec hbox heval
  rw [evalConverter_apply, tightenTrajectory_x, tightenTrajectory_u] at hroot
  exact ((P.existsUnique_converter_root hconv hdec hbox k m heval).2 _ hroot).2.1

/-- Tightened converter output `(k, m)` is strictly below `w.y k m` iff converter `(k, m)` is
strictly slack (`P.evalConverter w k m < 0`). -/
theorem tightenTrajectory_y_lt_iff {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput) {w : Trajectory M J K nx nu}
    (hbox : P.IsBoxFeasible w) {k : Fin K} {m : Fin M} (heval : P.evalConverter w k m ≤ 0) :
    (P.tightenTrajectory w).y k m < w.y k m ↔ P.evalConverter w k m < 0 := by
  have hroot := P.evalConverter_tightenTrajectory_eq_zero hconv hdec hbox heval
  rw [evalConverter_apply, tightenTrajectory_x, tightenTrajectory_u] at hroot
  exact ((P.existsUnique_converter_root hconv hdec hbox k m heval).2 _ hroot).2.2

/-- Output tightening preserves buffer dynamics feasibility. -/
theorem isDynamicsFeasible_tightenTrajectory {P : PowerNetworkOCP M J K nx nu}
    {w : Trajectory M J K nx nu} (hdyn : P.IsDynamicsFeasible w) :
    P.IsDynamicsFeasible (P.tightenTrajectory w) := by simpa [isDynamicsFeasible_iff] using hdyn

/-- Output tightening preserves state and input box feasibility. -/
theorem isBoxFeasible_tightenTrajectory {P : PowerNetworkOCP M J K nx nu}
    {w : Trajectory M J K nx nu} (hbox : P.IsBoxFeasible w) :
    P.IsBoxFeasible (P.tightenTrajectory w) := by simpa [isBoxFeasible_iff] using hbox

/-- Output tightening preserves node power-balance equations unconditionally by absorbing
`P.G *ᵥ (w.y k - ỹ k)` into the slack vector. -/
theorem isNetworkFeasible_tightenTrajectory {P : PowerNetworkOCP M J K nx nu}
    {w : Trajectory M J K nx nu} (hnet : P.IsNetworkFeasible w) :
    P.IsNetworkFeasible (P.tightenTrajectory w) := by
  rw [isNetworkFeasible_iff] at hnet ⊢; intro k
  rw [tightenTrajectory_x, tightenTrajectory_u, tightenTrajectory_s]
  calc P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ (P.tightenTrajectory w).y k +
        (w.s k + P.G *ᵥ (w.y k - (P.tightenTrajectory w).y k))
      = P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k +
          (P.G *ᵥ (P.tightenTrajectory w).y k + P.G *ᵥ (w.y k - (P.tightenTrajectory w).y k)) +
          w.s k := by abel
    _ = P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ w.y k + w.s k := by
          rw [← Matrix.mulVec_add, add_sub_cancel]
    _ = P.v k := hnet k

end Tightening

/-! ### 2. Unconditional Exactness under Output-Node Dissipativity -/

section OutputNodeDissipative
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Structural condition that every network node receiving a nonzero converter output connection
(`P.G j m ≠ 0`) is dissipative (`P.isDissipative j = true`). -/
def IsOutputNodeDissipative (P : PowerNetworkOCP M J K nx nu) : Prop :=
  ∀ (j : Fin J) (m : Fin M), P.G j m ≠ 0 → P.isDissipative j = true

theorem isOutputNodeDissipative_def (P : PowerNetworkOCP M J K nx nu) :
    P.IsOutputNodeDissipative =
      ∀ (j : Fin J) (m : Fin M), P.G j m ≠ 0 → P.isDissipative j = true := rfl
@[simp, grind =] theorem isOutputNodeDissipative_iff (P : PowerNetworkOCP M J K nx nu) :
    P.IsOutputNodeDissipative ↔
      ∀ (j : Fin J) (m : Fin M), P.G j m ≠ 0 → P.isDissipative j = true := Iff.rfl

/-- Networks where all interconnection nodes are dissipative satisfy `IsOutputNodeDissipative`. -/
theorem IsOutputNodeDissipative.of_forall_isDissipative {P : PowerNetworkOCP M J K nx nu}
    (h : ∀ j : Fin J, P.isDissipative j = true) : P.IsOutputNodeDissipative := fun j _ _ ↦ h j

/-- Under nonnegative output gains `0 ≤ P.G j m` and `IsOutputNodeDissipative`, output tightening
preserves node slack nonnegativity and vanishing conservative-node slacks. -/
theorem isSlackFeasible_tightenTrajectory {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    (hG : ∀ (j : Fin J) (m : Fin M), 0 ≤ P.G j m) (hdiss : P.IsOutputNodeDissipative)
    {w : Trajectory M J K nx nu} (hbox : P.IsBoxFeasible w) (hslack : P.IsSlackFeasible w)
    (heval : ∀ (k : Fin K) (m : Fin M), P.evalConverter w k m ≤ 0) :
    P.IsSlackFeasible (P.tightenTrajectory w) := by
  rw [isSlackFeasible_iff] at hslack ⊢
  refine ⟨fun k j ↦ ?_, fun k j hj ↦ ?_⟩
  · rw [tightenTrajectory_s, Pi.add_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine add_nonneg (hslack.1 k j) (Finset.sum_nonneg fun m _ ↦ ?_)
    exact mul_nonneg (hG j m)
      (sub_nonneg.2 (P.tightenTrajectory_y_le hconv hdec hbox (heval k m)))
  · rw [tightenTrajectory_s, Pi.add_apply, hslack.2 k j hj, zero_add]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hGzero : P.G j m = 0 := by
      by_contra hne
      exact Bool.false_ne_true (hj ▸ (P.isOutputNodeDissipative_iff.1 hdiss) j m hne)
    simp [hGzero]

/-- Under `ReqConvex`, `ReqStrictDecOutput`, nonnegative output gains `0 ≤ P.G`, and
`IsOutputNodeDissipative`, tightening maps every relaxed-feasible trajectory into
`P.nonconvexFeasibleSet`. -/
theorem tightenTrajectory_mem_nonconvexFeasibleSet {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    (hG : ∀ (j : Fin J) (m : Fin M), 0 ≤ P.G j m) (hdiss : P.IsOutputNodeDissipative)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet) :
    P.tightenTrajectory w ∈ P.nonconvexFeasibleSet := by
  rw [mem_relaxedFeasibleSet_iff, isRelaxedFeasible_iff, isOmegaFeasible_iff] at hw
  rcases hw with ⟨⟨hdyn, hbox, hslack⟩, hnet, heval⟩
  rw [mem_nonconvexFeasibleSet_iff, isNonconvexFeasible_iff, isOmegaFeasible_iff]
  exact ⟨⟨P.isDynamicsFeasible_tightenTrajectory hdyn, P.isBoxFeasible_tightenTrajectory hbox,
      P.isSlackFeasible_tightenTrajectory hconv hdec hG hdiss hbox hslack heval⟩,
    P.isNetworkFeasible_tightenTrajectory hnet,
    fun k m ↦ P.evalConverter_tightenTrajectory_eq_zero hconv hdec hbox (heval k m)⟩

/-- Under nonnegative output cost weights `0 ≤ P.b`, output tightening never increases the linear
objective value. -/
theorem objective_tightenTrajectory_le {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput) (hb : ∀ m : Fin M, 0 ≤ P.b m)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet) :
    P.objective (P.tightenTrajectory w) ≤ P.objective w := by
  rw [mem_relaxedFeasibleSet_iff, isRelaxedFeasible_iff, isOmegaFeasible_iff] at hw
  rcases hw with ⟨⟨_, hbox, _⟩, _, heval⟩
  rw [objective_apply, objective_apply, tightenTrajectory_u]
  refine Finset.sum_le_sum fun k _ ↦ add_le_add le_rfl ?_
  simp only [dotProduct]
  exact Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left (P.tightenTrajectory_y_le hconv hdec hbox (heval k m)) (hb m)

/-- If `0 ≤ P.b`, `0 < P.b m₀`, and converter `(k₀, m₀)` is strictly slack at `w`, then output
tightening strictly decreases `P.objective`. -/
theorem objective_tightenTrajectory_lt_of_pos_b {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput) (hb : ∀ m : Fin M, 0 ≤ P.b m)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    {k₀ : Fin K} {m₀ : Fin M} (hbm₀ : 0 < P.b m₀) (hslack : P.evalConverter w k₀ m₀ < 0) :
    P.objective (P.tightenTrajectory w) < P.objective w := by
  rw [mem_relaxedFeasibleSet_iff, isRelaxedFeasible_iff, isOmegaFeasible_iff] at hw
  rcases hw with ⟨⟨_, hbox, _⟩, _, heval⟩
  rw [objective_apply, objective_apply, tightenTrajectory_u]
  have hle_y : ∀ k : Fin K, dotProduct P.b ((P.tightenTrajectory w).y k) ≤ dotProduct P.b (w.y k) :=
    fun k ↦ by
      simp only [dotProduct]
      exact Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (P.tightenTrajectory_y_le hconv hdec hbox (heval k m)) (hb m)
  have hlt_y : dotProduct P.b ((P.tightenTrajectory w).y k₀) < dotProduct P.b (w.y k₀) := by
    simp only [dotProduct]
    exact Finset.sum_lt_sum (fun m _ ↦ mul_le_mul_of_nonneg_left
      (P.tightenTrajectory_y_le hconv hdec hbox (heval k₀ m)) (hb m))
      ⟨m₀, Finset.mem_univ m₀, mul_lt_mul_of_pos_left
        ((P.tightenTrajectory_y_lt_iff hconv hdec hbox (heval k₀ m₀)).2 hslack) hbm₀⟩
  exact Finset.sum_lt_sum (fun k _ ↦ add_le_add le_rfl (hle_y k))
    ⟨k₀, Finset.mem_univ k₀, by linarith⟩

/-- Equivalence of nonconvex and relaxed feasibility under `ReqConvex`, `ReqStrictDecOutput`,
`ReqNonnegCostAndGain`, and `IsOutputNodeDissipative`. -/
theorem nonconvexFeasibleSet_nonempty_iff_relaxedFeasibleSet {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    (hnn : P.ReqNonnegCostAndGain) (hdiss : P.IsOutputNodeDissipative) :
    P.nonconvexFeasibleSet.Nonempty ↔ P.relaxedFeasibleSet.Nonempty := by
  have hG := (P.reqNonnegCostAndGain_iff.1 hnn).2
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨P.tightenTrajectory w,
      P.tightenTrajectory_mem_nonconvexFeasibleSet hconv hdec hG hdiss hw⟩⟩

/-- **Unconditional exactness of the convex relaxation under output-node dissipativity**:
`P.pCR = P.pNC` in `EReal` (covering infeasible, bounded, and unbounded regimes). -/
theorem pCR_eq_pNC_of_outputNodeDissipative {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    (hnn : P.ReqNonnegCostAndGain) (hdiss : P.IsOutputNodeDissipative) :
    P.pCR = P.pNC := by
  obtain ⟨hb, hG⟩ := P.reqNonnegCostAndGain_iff.1 hnn
  refine le_antisymm P.pCR_le_pNC ?_; rw [P.pCR_def]; refine le_iInf₂ fun w hw ↦ ?_
  exact (P.pNC_le_coe_of_mem (P.tightenTrajectory_mem_nonconvexFeasibleSet hconv hdec hG hdiss hw))
    |>.trans (EReal.coe_le_coe_iff.2 (P.objective_tightenTrajectory_le hconv hdec hb hw))

/-- Given any global minimizer `wStar` of the convex relaxation under `IsOutputNodeDissipative`,
`P.tightenTrajectory wStar` lies in `P.nonconvexFeasibleSet` and globally minimizes `P.objective`
over both `P.relaxedFeasibleSet` and `P.nonconvexFeasibleSet`. -/
theorem isMinOn_tightenTrajectory_of_isMinOn_relaxed {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    (hnn : P.ReqNonnegCostAndGain) (hdiss : P.IsOutputNodeDissipative)
    {wStar : Trajectory M J K nx nu} (hwStar : wStar ∈ P.relaxedFeasibleSet)
    (hmin : IsMinOn P.objective P.relaxedFeasibleSet wStar) :
    P.tightenTrajectory wStar ∈ P.nonconvexFeasibleSet ∧
      IsMinOn P.objective P.relaxedFeasibleSet (P.tightenTrajectory wStar) ∧
      IsMinOn P.objective P.nonconvexFeasibleSet (P.tightenTrajectory wStar) := by
  obtain ⟨hb, hG⟩ := P.reqNonnegCostAndGain_iff.1 hnn
  have hmin_rel : IsMinOn P.objective P.relaxedFeasibleSet (P.tightenTrajectory wStar) :=
    fun _ hw ↦ (P.objective_tightenTrajectory_le hconv hdec hb hwStar).trans (hmin hw)
  exact ⟨P.tightenTrajectory_mem_nonconvexFeasibleSet hconv hdec hG hdiss hwStar, hmin_rel,
    fun _ hw ↦ hmin_rel (P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hw)⟩

/-- Under `IsOutputNodeDissipative`, every global minimizer `wStar` of the convex relaxation
automatically satisfies `P.evalConverter wStar k m = 0` at every converter `m` with `0 < P.b m`. -/
theorem evalConverter_eq_zero_of_isMinOn_of_pos_b {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    (hnn : P.ReqNonnegCostAndGain) (hdiss : P.IsOutputNodeDissipative)
    {wStar : Trajectory M J K nx nu} (hwStar : wStar ∈ P.relaxedFeasibleSet)
    (hmin : IsMinOn P.objective P.relaxedFeasibleSet wStar)
    {m : Fin M} (hbm : 0 < P.b m) (k : Fin K) :
    P.evalConverter wStar k m = 0 := by
  obtain ⟨hb, hG⟩ := P.reqNonnegCostAndGain_iff.1 hnn
  have heval_le :=
    ((P.isRelaxedFeasible_iff wStar).1 ((P.mem_relaxedFeasibleSet_iff).1 hwStar)).2.2 k m
  by_contra hne
  have hmem_rel := P.nonconvexFeasibleSet_subset_relaxedFeasibleSet
    (P.tightenTrajectory_mem_nonconvexFeasibleSet hconv hdec hG hdiss hwStar)
  linarith [P.objective_tightenTrajectory_lt_of_pos_b hconv hdec hb hwStar hbm
    (lt_of_le_of_ne heval_le hne),
    show P.objective wStar ≤ P.objective (P.tightenTrajectory wStar) from hmin hmem_rel]

/-- When all converter output weights are strictly positive (`∀ m, 0 < P.b m`) and
`IsOutputNodeDissipative` holds, every global minimizer of the convex relaxation already belongs
to `P.nonconvexFeasibleSet` and solves the original nonconvex problem. -/
theorem mem_nonconvexFeasibleSet_of_isMinOn_of_forall_pos_b {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    (hG : ∀ (j : Fin J) (m : Fin M), 0 ≤ P.G j m) (hdiss : P.IsOutputNodeDissipative)
    (hb : ∀ m : Fin M, 0 < P.b m) {wStar : Trajectory M J K nx nu}
    (hwStar : wStar ∈ P.relaxedFeasibleSet)
    (hmin : IsMinOn P.objective P.relaxedFeasibleSet wStar) :
    wStar ∈ P.nonconvexFeasibleSet ∧ IsMinOn P.objective P.nonconvexFeasibleSet wStar := by
  have hnn : P.ReqNonnegCostAndGain := P.reqNonnegCostAndGain_iff.2 ⟨fun m ↦ (hb m).le, hG⟩
  have hrel := (P.isRelaxedFeasible_iff wStar).1 ((P.mem_relaxedFeasibleSet_iff).1 hwStar)
  exact ⟨(P.mem_nonconvexFeasibleSet_iff).2 ((P.isNonconvexFeasible_iff wStar).2
    ⟨hrel.1, hrel.2.1, fun k m ↦
      P.evalConverter_eq_zero_of_isMinOn_of_pos_b hconv hdec hnn hdiss hwStar hmin (hb m) k⟩),
    fun _ hw ↦ hmin (P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hw)⟩

end OutputNodeDissipative

/-! ### 3. KKT / Dual-Multiplier Exactness on General Conservative–Dissipative Networks -/

section KKTExactness
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Extracts the stage-`k`, subsystem-`m` converter inequality multiplier `μ_{k,m}` from an
inequality multiplier vector of `P.toRelaxedNLP`. -/
def kktConvMult (P : PowerNetworkOCP M J K nx nu) (lamIneq : P.RelaxedIneqIdx → ℝ)
    (k : Fin K) (m : Fin M) : ℝ := lamIneq (Sum.inl (k, m))

theorem kktConvMult_def (P : PowerNetworkOCP M J K nx nu) (lamIneq : P.RelaxedIneqIdx → ℝ)
    (k : Fin K) (m : Fin M) : P.kktConvMult lamIneq k m = lamIneq (Sum.inl (k, m)) := rfl
@[simp, grind =] theorem kktConvMult_apply (P : PowerNetworkOCP M J K nx nu)
    (lamIneq : P.RelaxedIneqIdx → ℝ) (k : Fin K) (m : Fin M) :
    P.kktConvMult lamIneq k m = lamIneq (Sum.inl (k, m)) := rfl

/-- Extracts the stage-`k`, node-`j` power-balance dual multiplier `λ_{k,j}` (matching the sign
convention `+ λ_kᵀ (E x_k + F u_k + G y_k + s_k - v_k)` of `partialLagrangian`) from an equality
multiplier vector of `P.toRelaxedNLP`. -/
def kktNetMult (P : PowerNetworkOCP M J K nx nu) (μEq : P.RelaxedEqIdx → ℝ)
    (k : Fin K) (j : Fin J) : ℝ := -μEq (Sum.inr (Sum.inr (Sum.inl (k, j))))

theorem kktNetMult_def (P : PowerNetworkOCP M J K nx nu) (μEq : P.RelaxedEqIdx → ℝ)
    (k : Fin K) (j : Fin J) : P.kktNetMult μEq k j = -μEq (Sum.inr (Sum.inr (Sum.inl (k, j)))) :=
  rfl
@[simp, grind =] theorem kktNetMult_apply (P : PowerNetworkOCP M J K nx nu)
    (μEq : P.RelaxedEqIdx → ℝ) (k : Fin K) (j : Fin J) :
    P.kktNetMult μEq k j = -μEq (Sum.inr (Sum.inr (Sum.inl (k, j)))) := rfl

private lemma stationarity_decomp {P : PowerNetworkOCP M J K nx nu}
    {w : Trajectory M J K nx nu} {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq)
    (dw : Trajectory M J K nx nu) :
    P.objective dw -
      ((∑ i : StateIdx nx, μEq (Sum.inl i) * dw.x 0 i) +
        (∑ p : Fin K × StateIdx nx, μEq (Sum.inr (Sum.inl p)) *
          (dw.x p.1.succ p.2 - (P.A *ᵥ dw.x p.1.castSucc + P.B *ᵥ dw.u p.1) p.2)) +
        (∑ p : Fin K × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
          (P.E *ᵥ dw.x p.1.castSucc + P.F *ᵥ dw.u p.1 + P.G *ᵥ dw.y p.1 + dw.s p.1) p.2) +
        (∑ p : Fin K × {j : Fin J // P.isDissipative j = false},
          μEq (Sum.inr (Sum.inr (Sum.inr p))) * dw.s p.1 p.2.1)) -
      ((∑ p : Fin K × Fin M, lamIneq (Sum.inl p) *
          fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p))
            (Trajectory.equivEuclidean w) (Trajectory.equivEuclidean dw)) +
        (∑ p : Fin (K + 1) × StateIdx nx, lamIneq (Sum.inr (Sum.inl p)) * dw.x p.1 p.2) +
        (∑ p : Fin (K + 1) × StateIdx nx,
          lamIneq (Sum.inr (Sum.inr (Sum.inl p))) * (-dw.x p.1 p.2)) +
        (∑ p : Fin K × InputIdx nu,
          lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) * dw.u p.1 p.2) +
        (∑ p : Fin K × InputIdx nu,
          lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) * (-dw.u p.1 p.2)) +
        (∑ p : Fin K × {j : Fin J // P.isDissipative j = true},
          lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) * dw.s p.1 p.2.1)) = 0 := by
  have hstat := congr_arg (fun L ↦ L (Trajectory.equivEuclidean dw)) hkkt.stationarity
  simp only [sub_apply, zero_apply, sum_apply, smul_apply, smul_eq_mul,
    fderiv_toRelaxedNLP_obj_apply] at hstat
  repeat rw [Fintype.sum_sum_type] at hstat
  simp only [Fintype.sum_prod_type] at hstat ⊢
  simp only [fderiv_toRelaxedNLP_eqCon_init_apply, fderiv_toRelaxedNLP_eqCon_dyn_apply,
    fderiv_toRelaxedNLP_eqCon_net_apply, fderiv_toRelaxedNLP_eqCon_slack_apply,
    fderiv_toRelaxedNLP_ineqCon_xLower_apply, fderiv_toRelaxedNLP_ineqCon_xUpper_apply,
    fderiv_toRelaxedNLP_ineqCon_uLower_apply, fderiv_toRelaxedNLP_ineqCon_uUpper_apply,
    fderiv_toRelaxedNLP_ineqCon_slack_apply] at hstat
  linarith

/-- **KKT output stationarity equation**: at any relaxed-feasible KKT point of `P.toRelaxedNLP`
under `ReqStrictDecOutput`,
`b_m + (Gᵀ λ_k)_m + (∂h_m/∂y)(x_{m,k}, u_{m,k}, y_{m,k}) * μ_{k,m} = 0`. -/
theorem kkt_y_stationarity {P : PowerNetworkOCP M J K nx nu} (hdec : P.ReqStrictDecOutput)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq)
    (k : Fin K) (m : Fin M) :
    P.b m + (P.Gᵀ *ᵥ P.kktNetMult μEq k) m +
      P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m) *
        P.kktConvMult lamIneq k m = 0 := by
  have hbox := ((P.isOmegaFeasible_iff w).1 ((P.isRelaxedFeasible_iff w).1
    ((P.mem_relaxedFeasibleSet_iff).1 hw)).1).2.1
  let dw : Trajectory M J K nx nu := ⟨0, 0, Pi.single k (Pi.single m 1), 0⟩
  have hdx : dw.x = 0 := rfl; have hdu : dw.u = 0 := rfl; have hds : dw.s = 0 := rfl
  have hstat := stationarity_decomp hkkt dw
  have hobj : P.objective dw = P.b m := by
    rw [objective_apply, Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [dw, hk'])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [dw, dotProduct, Pi.single_apply, mul_ite]
  have heq_net : ∑ p : Fin K × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
      (P.G *ᵥ dw.y p.1) p.2 = -(P.Gᵀ *ᵥ P.kktNetMult μEq k) m := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k
      (fun k' _ hk' ↦ by simp [dw, hk']) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [dw, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply,
      kktNetMult_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_neg]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hterm : ∀ p : Fin K × Fin M, lamIneq (Sum.inl p) *
      fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p))
        (Trajectory.equivEuclidean w) (Trajectory.equivEuclidean dw) =
      if p = (k, m) then -(P.outputPartial m (subsysState (w.x k.castSucc) m)
        (subsysInput (w.u k) m) (w.y k m) * P.kktConvMult lamIneq k m) else 0 := by
    rintro ⟨k', m'⟩
    have hd := ((P.reqStrictDecOutput_iff.1 hdec) k' m' _ _ (w.y k' m')
      (P.mem_subsysBox_of_isBoxFeasible hbox k' m')).1
    rw [P.fderiv_toRelaxedNLP_ineqCon_conv_apply k' m' w dw hd, hdx, hdu, Pi.zero_apply,
      Pi.zero_apply, subsysState_zero, subsysInput_zero, dotProduct_zero, dotProduct_zero,
      add_zero, zero_add]
    by_cases hkm : (k', m') = (k, m)
    · rcases Prod.mk.inj hkm with ⟨rfl, rfl⟩
      have hdy1 : dw.y k' m' = 1 := by simp [dw]
      rw [hdy1, ite_eq_left rfl, kktConvMult_apply]; ring
    · have hdy0 : dw.y k' m' = 0 := by
        dsimp only [dw]; by_cases hk' : k' = k
        · subst hk'; simp [show m' ≠ m from fun hm' ↦ hkm (congr_arg (Prod.mk k') hm')]
        · simp [hk']
      rw [hdy0, ite_eq_right hkm, mul_zero, neg_zero, mul_zero]
  have hineq_conv : ∑ p : Fin K × Fin M, lamIneq (Sum.inl p) *
      fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p))
        (Trajectory.equivEuclidean w) (Trajectory.equivEuclidean dw) =
      -(P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m) *
        P.kktConvMult lamIneq k m) := by
    simp only [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  simp only [hdx, hdu, hds, Pi.zero_apply, neg_zero, mul_zero, sub_zero, add_zero, zero_add,
    Matrix.mulVec_zero, Finset.sum_const_zero] at hstat
  linarith

/-- At any KKT point of `P.toRelaxedNLP`, the network multiplier `λ_{k,j}` at every dissipative
node (`P.isDissipative j = true`) is nonnegative. -/
theorem kktNetMult_nonneg_of_isDissipative {P : PowerNetworkOCP M J K nx nu}
    {w : Trajectory M J K nx nu} {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq)
    (k : Fin K) {j : Fin J} (hj : P.isDissipative j = true) :
    0 ≤ P.kktNetMult μEq k j := by
  let ds : Trajectory M J K nx nu := ⟨0, 0, 0, Pi.single k (Pi.single j 1)⟩
  have hdx : ds.x = 0 := rfl; have hdu : ds.u = 0 := rfl; have hdy : ds.y = 0 := rfl
  have hstat := stationarity_decomp hkkt ds
  have hobj : P.objective ds = 0 := by rw [objective_apply]; simp [ds]
  have hcons := Finset.sum_eq_zero (s := Finset.univ)
    (f := fun p : Fin K × {j' : Fin J // P.isDissipative j' = false} ↦
      μEq (Sum.inr (Sum.inr (Sum.inr p))) * ds.s p.1 p.2.1) fun ⟨k', j', hj'⟩ _ ↦ by
      have hjne : j' ≠ j := fun h ↦ Bool.false_ne_true (hj'.symm.trans (h ▸ hj))
      dsimp only [ds]; by_cases hk' : k' = k <;> [subst hk'; skip] <;> simp [*]
  have heq_net : ∑ p : Fin K × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) * ds.s p.1 p.2 =
      -P.kktNetMult μEq k j := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k
      (fun k' _ hk' ↦ by simp [ds, hk']) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [ds, Pi.single_apply, kktNetMult_apply]
  have hineq_conv := Finset.sum_eq_zero (s := Finset.univ) (f := fun p : Fin K × Fin M ↦
      lamIneq (Sum.inl p) * fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p))
        (Trajectory.equivEuclidean w) (Trajectory.equivEuclidean ds)) fun ⟨k', m'⟩ _ ↦ by
    have hconst : ∀ t : ℝ, P.toRelaxedNLP.ineqCon (Sum.inl (k', m'))
        (Trajectory.equivEuclidean w + t • Trajectory.equivEuclidean ds) =
        P.toRelaxedNLP.ineqCon (Sum.inl (k', m')) (Trajectory.equivEuclidean w) := fun t ↦ by
      rw [← map_smul, ← map_add, toRelaxedNLP_ineqCon_conv, toRelaxedNLP_ineqCon_conv,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, evalConverter_apply,
        evalConverter_apply]; simp [ds]
    by_cases hd : DifferentiableAt ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
        (Trajectory.equivEuclidean w)
    · have hline : HasDerivAt (fun t : ℝ ↦
          Trajectory.equivEuclidean w + t • Trajectory.equivEuclidean ds)
          (Trajectory.equivEuclidean ds) 0 := by
        simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const
          (Trajectory.equivEuclidean ds)).const_add (Trajectory.equivEuclidean w)
      have hAt : HasFDerivAt (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
          (fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k', m'))) (Trajectory.equivEuclidean w))
          (Trajectory.equivEuclidean w + (0 : ℝ) • Trajectory.equivEuclidean ds) := by
        simpa using hd.hasFDerivAt
      have hcomp0 : HasDerivAt (fun t : ℝ ↦ P.toRelaxedNLP.ineqCon (Sum.inl (k', m'))
          (Trajectory.equivEuclidean w + t • Trajectory.equivEuclidean ds)) 0 0 := by
        rw [funext hconst]; exact hasDerivAt_const 0 _
      rw [(HasFDerivAt.comp_hasDerivAt 0 hAt hline).unique hcomp0, mul_zero]
    · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply, mul_zero]
  have hineq_slack : ∑ p : Fin K × {j' : Fin J // P.isDissipative j' = true},
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) * ds.s p.1 p.2.1 =
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, ⟨j, hj⟩)))))) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k
      (fun k' _ hk' ↦ by simp [ds, hk']) (fun hk ↦ absurd (Finset.mem_univ k) hk),
      Finset.sum_eq_single ⟨j, hj⟩
      (fun j' _ hj' ↦ by simp [ds, show j'.1 ≠ j from fun h ↦ hj' (Subtype.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [ds]
  simp only [hdx, hdu, hdy, Pi.zero_apply, neg_zero, mul_zero, sub_zero, add_zero, zero_add,
    Matrix.mulVec_zero, Finset.sum_const_zero] at hstat
  have hnonneg := (Optimization.NonlinearProgram.isKKTPoint_iff _ _ _ _).1 hkkt |>.2.1
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, ⟨j, hj⟩))))))
  linarith

/-- Necessary dual bound `0 ≤ P.b m + (P.Gᵀ *ᵥ P.kktNetMult μEq k) m` at any relaxed-feasible KKT
point under `ReqStrictDecOutput`. -/
theorem nonneg_b_add_transpose_G_mulVec_kktNetMult {P : PowerNetworkOCP M J K nx nu}
    (hdec : P.ReqStrictDecOutput) {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq)
    (k : Fin K) (m : Fin M) : 0 ≤ P.b m + (P.Gᵀ *ᵥ P.kktNetMult μEq k) m := by
  have hstat := P.kkt_y_stationarity hdec hw hkkt k m
  have hbox := ((P.isOmegaFeasible_iff w).1 ((P.isRelaxedFeasible_iff w).1
    ((P.mem_relaxedFeasibleSet_iff).1 hw)).1).2.1
  have hout_neg :
      P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m) < 0 := by
    rw [outputPartial_apply]
    exact ((P.reqStrictDecOutput_iff.1 hdec) k m _ _ (w.y k m)
      (P.mem_subsysBox_of_isBoxFeasible hbox k m)).2
  have hμ_nonneg : 0 ≤ P.kktConvMult lamIneq k m :=
    (Optimization.NonlinearProgram.isKKTPoint_iff _ _ _ _).1 hkkt |>.2.1 (Sum.inl (k, m))
  linarith [mul_nonpos_of_nonpos_of_nonneg hout_neg.le hμ_nonneg]

/-- Whenever `0 < P.b m + (P.Gᵀ *ᵥ P.kktNetMult μEq k) m` at a relaxed-feasible KKT point under
`ReqStrictDecOutput`, the converter multiplier `μ_{k,m}` is strictly positive and converter `(k, m)`
holds with equality (`P.evalConverter w k m = 0`). -/
theorem kktConvMult_pos_and_evalConverter_eq_zero_of_pos {P : PowerNetworkOCP M J K nx nu}
    (hdec : P.ReqStrictDecOutput) {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq)
    {k : Fin K} {m : Fin M} (hpos : 0 < P.b m + (P.Gᵀ *ᵥ P.kktNetMult μEq k) m) :
    0 < P.kktConvMult lamIneq k m ∧ P.evalConverter w k m = 0 := by
  have hstat := P.kkt_y_stationarity hdec hw hkkt k m
  have hμ_nonneg : 0 ≤ P.kktConvMult lamIneq k m :=
    (Optimization.NonlinearProgram.isKKTPoint_iff _ _ _ _).1 hkkt |>.2.1 (Sum.inl (k, m))
  have hμ_ne : P.kktConvMult lamIneq k m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hstat; linarith
  have hcs := hkkt.compl_slackness (Sum.inl (k, m))
  rw [toRelaxedNLP_ineqCon_conv, LinearEquiv.symm_apply_apply, mul_neg, neg_eq_zero,
    ← P.kktConvMult_apply lamIneq k m] at hcs
  exact ⟨lt_of_le_of_ne hμ_nonneg hμ_ne.symm, (mul_eq_zero.1 hcs).resolve_left hμ_ne⟩

/-- Under `ReqNonnegCostAndGain`, nonnegative stage-`k` network multipliers `0 ≤ λ_{k,j}`, and
`0 < P.b m`, converter `(k, m)` is active (`0 < μ_{k,m}` and `P.evalConverter w k m = 0`) at any
relaxed-feasible KKT point. -/
theorem evalConverter_eq_zero_of_isKKTPoint_of_nonneg_kktNetMult {P : PowerNetworkOCP M J K nx nu}
    (hdec : P.ReqStrictDecOutput) (hnn : P.ReqNonnegCostAndGain)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq)
    {k : Fin K} (hlam : ∀ j : Fin J, 0 ≤ P.kktNetMult μEq k j)
    {m : Fin M} (hbm : 0 < P.b m) :
    0 < P.kktConvMult lamIneq k m ∧ P.evalConverter w k m = 0 := by
  have hG := (P.reqNonnegCostAndGain_iff.1 hnn).2
  have hG_nonneg : 0 ≤ (P.Gᵀ *ᵥ P.kktNetMult μEq k) m := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG j m) (hlam j)
  exact P.kktConvMult_pos_and_evalConverter_eq_zero_of_pos hdec hw hkkt (by linarith)

/-- First-order convexity sufficiency on `Ω`: under `ReqConvex` and `ReqStrictDecOutput`, every
relaxed-feasible KKT point `w` of `P.toRelaxedNLP` minimizes `P.partialLagrangian · μ lam` over
all `Ω`-feasible trajectories `w'`. -/
theorem partialLagrangian_le_of_isKKTPoint {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq)
    {w' : Trajectory M J K nx nu} (hw' : P.IsOmegaFeasible w') :
    P.partialLagrangian w (P.kktConvMult lamIneq) (P.kktNetMult μEq) ≤
      P.partialLagrangian w' (P.kktConvMult lamIneq) (P.kktNetMult μEq) := by
  have hrel := (P.isRelaxedFeasible_iff w).1 ((P.mem_relaxedFeasibleSet_iff).1 hw)
  obtain ⟨hdyn, hbox, hslack⟩ := (P.isOmegaFeasible_iff w).1 hrel.1
  obtain ⟨hdyn', hbox', hslack'⟩ := (P.isOmegaFeasible_iff w').1 hw'
  have hlam_nonneg := (Optimization.NonlinearProgram.isKKTPoint_iff _ _ _ _).1 hkkt |>.2.1
  have hcs_conv : ∀ k m, P.kktConvMult lamIneq k m * P.evalConverter w k m = 0 := fun k m ↦ by
    have hcs := hkkt.compl_slackness (Sum.inl (k, m))
    rwa [toRelaxedNLP_ineqCon_conv, LinearEquiv.symm_apply_apply, mul_neg, neg_eq_zero,
      ← P.kktConvMult_apply lamIneq k m] at hcs
  rw [P.partialLagrangian_eq_objective_of_compl_slackness hrel.2.1 hcs_conv]
  let dw := w' - w
  have hstat := stationarity_decomp hkkt dw
  have hobj : P.objective dw = P.objective w' - P.objective w := by
    simpa [dw] using map_sub P.objectiveLinearMap w' w
  have heq_init : ∑ i : StateIdx nx, μEq (Sum.inl i) * dw.x 0 i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      dsimp only [dw]; simp [(P.isDynamicsFeasible_iff w).1 hdyn |>.1,
        (P.isDynamicsFeasible_iff w').1 hdyn' |>.1]
  have heq_dyn : ∑ p : Fin K × StateIdx nx, μEq (Sum.inr (Sum.inl p)) *
      (dw.x p.1.succ p.2 - (P.A *ᵥ dw.x p.1.castSucc + P.B *ᵥ dw.u p.1) p.2) = 0 :=
    Finset.sum_eq_zero fun ⟨k, i⟩ _ ↦ by
      have hk := congr_fun ((P.isDynamicsFeasible_iff w).1 hdyn |>.2 k) i
      have hk' := congr_fun ((P.isDynamicsFeasible_iff w').1 hdyn' |>.2 k) i
      dsimp only [dw]; simp only [Trajectory.sub_x, Trajectory.sub_u, Pi.sub_apply,
        Matrix.mulVec_sub, Pi.add_apply] at hk hk' ⊢
      have hzero : w'.x k.succ i - w.x k.succ i -
          ((P.A *ᵥ w'.x k.castSucc) i - (P.A *ᵥ w.x k.castSucc) i +
            ((P.B *ᵥ w'.u k) i - (P.B *ᵥ w.u k) i)) = 0 := by linarith
      rw [hzero, mul_zero]
  have heq_slack : ∑ p : Fin K × {j : Fin J // P.isDissipative j = false},
      μEq (Sum.inr (Sum.inr (Sum.inr p))) * dw.s p.1 p.2.1 = 0 :=
    Finset.sum_eq_zero fun ⟨k, j, hj⟩ _ ↦ by
      dsimp only [dw]; simp [(P.isSlackFeasible_iff w).1 hslack |>.2 k j hj,
        (P.isSlackFeasible_iff w').1 hslack' |>.2 k j hj]
  have heq_net : ∑ p : Fin K × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
      (P.E *ᵥ dw.x p.1.castSucc + P.F *ᵥ dw.u p.1 + P.G *ᵥ dw.y p.1 + dw.s p.1) p.2 =
      -∑ k : Fin K, dotProduct (P.kktNetMult μEq k)
        (P.E *ᵥ w'.x k.castSucc + P.F *ᵥ w'.u k + P.G *ᵥ w'.y k + w'.s k - P.v k) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnkj := congr_fun ((P.isNetworkFeasible_iff w).1 hrel.2.1 k) j
    dsimp only [dw]; simp only [Trajectory.sub_x, Trajectory.sub_u, Trajectory.sub_y,
      Trajectory.sub_s, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, kktNetMult_apply] at hnkj ⊢
    rw [← hnkj]; ring
  have hcs_ge (idx : P.RelaxedIneqIdx) (d g' : ℝ) (hg' : 0 ≤ g')
      (hd : d = g' - P.toRelaxedNLP.ineqCon idx (Trajectory.equivEuclidean w)) :
      0 ≤ lamIneq idx * d := by
    have hcs := hkkt.compl_slackness idx
    rw [show lamIneq idx * d = lamIneq idx * g' by rw [hd]; linarith]
    exact mul_nonneg (hlam_nonneg idx) hg'
  obtain ⟨hxB', huB'⟩ := (P.isBoxFeasible_iff w').1 hbox'
  have hsPos' := (P.isSlackFeasible_iff w').1 hslack' |>.1
  have h1 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦
    hcs_ge (Sum.inr (Sum.inl p)) (dw.x p.1 p.2) (w'.x p.1 p.2 - P.xLower p.1 p.2)
      (sub_nonneg.2 (hxB' p.1 p.2).1) (by rcases p with ⟨k, i⟩; dsimp only [dw]; simp)
  have h2 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦
    hcs_ge (Sum.inr (Sum.inr (Sum.inl p))) (-dw.x p.1 p.2) (P.xUpper p.1 p.2 - w'.x p.1 p.2)
      (sub_nonneg.2 (hxB' p.1 p.2).2) (by rcases p with ⟨k, i⟩; dsimp only [dw]; simp)
  have h3 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦
    hcs_ge (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) (dw.u p.1 p.2)
      (w'.u p.1 p.2 - P.uLower p.1 p.2) (sub_nonneg.2 (huB' p.1 p.2).1)
      (by rcases p with ⟨k, i⟩; dsimp only [dw]; simp)
  have h4 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦
    hcs_ge (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) (-dw.u p.1 p.2)
      (P.uUpper p.1 p.2 - w'.u p.1 p.2) (sub_nonneg.2 (huB' p.1 p.2).2)
      (by rcases p with ⟨k, i⟩; dsimp only [dw]; simp)
  have h5 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦
    hcs_ge (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) (dw.s p.1 p.2.1)
      (w'.s p.1 p.2.1) (hsPos' p.1 p.2.1) (by rcases p with ⟨k, j⟩; dsimp only [dw]; simp)
  have hineq_conv : -(∑ p : Fin K × Fin M, lamIneq (Sum.inl p) *
      fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p))
        (Trajectory.equivEuclidean w) (Trajectory.equivEuclidean dw)) ≤
      ∑ k : Fin K, dotProduct (P.kktConvMult lamIneq k) (fun m ↦ P.evalConverter w' k m) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [dotProduct, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun m _ ↦ ?_
    have hd := ((P.reqStrictDecOutput_iff.1 hdec) k m _ _ (w.y k m)
      (P.mem_subsysBox_of_isBoxFeasible hbox k m)).1
    rw [P.fderiv_toRelaxedNLP_ineqCon_conv_apply k m w dw hd,
      ← P.fderiv_hTuple_apply m _ _ _ _ _ _ hd]
    have hsub := convexOn_add_fderiv_sub_le ((P.reqConvex_iff.1 hconv) k m)
      ((P.mem_subsysCyl_iff k m (z := (subsysState (w.x k.castSucc) m,
        subsysInput (w.u k) m, w.y k m))).2 (P.mem_subsysBox_of_isBoxFeasible hbox k m))
      ((P.mem_subsysCyl_iff k m (z := (subsysState (w'.x k.castSucc) m,
        subsysInput (w'.u k) m, w'.y k m))).2 (P.mem_subsysBox_of_isBoxFeasible hbox' k m))
      hd.hasFDerivAt
    have hdiff_eq : (subsysState (dw.x k.castSucc) m, subsysInput (dw.u k) m, dw.y k m) =
        (subsysState (w'.x k.castSucc) m, subsysInput (w'.u k) m, w'.y k m) -
          (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m) := by
      dsimp only [dw]; simp
    rw [hdiff_eq]
    rw [hTuple_apply, hTuple_apply, ← evalConverter_apply, ← evalConverter_apply] at hsub
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      fderiv ℝ (P.hTuple m) (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m)
        ((subsysState (w'.x k.castSucc) m, subsysInput (w'.u k) m, w'.y k m) -
          (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m)) ≤
      P.evalConverter w' k m - P.evalConverter w k m) (hlam_nonneg (Sum.inl (k, m)))
    have hcs_km := hcs_conv k m
    rw [← P.kktConvMult_apply lamIneq k m, mul_sub] at hmul
    rw [mul_neg, neg_neg, ← P.kktConvMult_apply lamIneq k m]
    linarith
  rw [hobj, heq_init, heq_dyn, heq_slack, heq_net] at hstat
  rw [partialLagrangian_apply, Finset.sum_add_distrib]
  linarith

/-- Under `ReqConvex` and `ReqStrictDecOutput`, every relaxed-feasible KKT point `w` of
`P.toRelaxedNLP` achieves strong Lagrangian duality `P.dCR = P.pCR`, attains `P.pCR`, and globally
minimizes `P.objective` on `P.relaxedFeasibleSet`. -/
theorem dCR_eq_pCR_and_isMinOn_of_isKKTPoint {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq) :
    P.dCR = P.pCR ∧ P.pCR = (P.objective w : EReal) ∧
      IsMinOn P.objective P.relaxedFeasibleSet w := by
  have hμ : ∀ k m, 0 ≤ P.kktConvMult lamIneq k m := fun k m ↦
    (Optimization.NonlinearProgram.isKKTPoint_iff _ _ _ _).1 hkkt |>.2.1 (Sum.inl (k, m))
  have hcs : ∀ k m, P.kktConvMult lamIneq k m * P.evalConverter w k m = 0 := fun k m ↦ by
    have h := hkkt.compl_slackness (Sum.inl (k, m))
    rwa [toRelaxedNLP_ineqCon_conv, LinearEquiv.symm_apply_apply, mul_neg, neg_eq_zero,
      ← P.kktConvMult_apply lamIneq k m] at h
  obtain ⟨hd, hp⟩ := P.dCR_eq_pCR_of_omega_min ((P.mem_relaxedFeasibleSet_iff).1 hw) hμ hcs
    fun w' hw' ↦ P.partialLagrangian_le_of_isKKTPoint hconv hdec hw hkkt hw'
  exact ⟨hd, hp, P.isMinOn_relaxed_of_pCR_eq_coe hp⟩

/-- **KKT exactness theorem on general conservative–dissipative networks**: if `P.ReqConvex` and
`P.ReqStrictDecOutput` hold and `(w, μEq, lamIneq)` is a relaxed-feasible KKT point satisfying
`0 < P.b m + (P.Gᵀ *ᵥ P.kktNetMult μEq k) m` for all `k, m`, then `w` belongs to
`P.nonconvexFeasibleSet`, globally minimizes `P.objective` on `P.nonconvexFeasibleSet`, and
establishes `P.pCR = P.pNC`. -/
theorem exact_nonconvex_and_pCR_eq_pNC_of_isKKTPoint {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq)
    (hpos : ∀ (k : Fin K) (m : Fin M), 0 < P.b m + (P.Gᵀ *ᵥ P.kktNetMult μEq k) m) :
    w ∈ P.nonconvexFeasibleSet ∧ IsMinOn P.objective P.nonconvexFeasibleSet w ∧
      P.pCR = P.pNC := by
  obtain ⟨_, hpCR, hmin_rel⟩ := P.dCR_eq_pCR_and_isMinOn_of_isKKTPoint hconv hdec hw hkkt
  have hrel := (P.isRelaxedFeasible_iff w).1 ((P.mem_relaxedFeasibleSet_iff).1 hw)
  have hnc : w ∈ P.nonconvexFeasibleSet := (P.mem_nonconvexFeasibleSet_iff).2
    ((P.isNonconvexFeasible_iff w).2 ⟨hrel.1, hrel.2.1, fun k m ↦
      (P.kktConvMult_pos_and_evalConverter_eq_zero_of_pos hdec hw hkkt (hpos k m)).2⟩)
  have hmin_nc : IsMinOn P.objective P.nonconvexFeasibleSet w :=
    fun _ hw ↦ hmin_rel (P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hw)
  exact ⟨hnc, hmin_nc, hpCR.trans (P.pNC_eq_coe_of_isMinOn hnc hmin_nc).symm⟩

end KKTExactness
end PowerNetworkOCP

section QuadraticConverterHelper

/-- Convexity and strict output decrease for quadratic scalar-output converters
`h m xm um ym = cx * (xm 0) ^ 2 + cu * (um 0) ^ 2 - ym` with `0 ≤ cx` and `0 ≤ cu`. -/
theorem quadConverter_reqConvex_and_strictDec {M J K : ℕ}
    {P : PowerNetworkOCP M J K (fun _ ↦ 1) (fun _ ↦ 1)} {cx cu : ℝ}
    (hcx : 0 ≤ cx) (hcu : 0 ≤ cu)
    (hh : ∀ m xm um ym, P.h m xm um ym = cx * (xm 0) ^ 2 + cu * (um 0) ^ 2 - ym) :
    P.ReqConvex ∧ P.ReqStrictDecOutput := by
  refine ⟨P.reqConvex_iff.2 fun k m ↦ ⟨P.convex_subsysCyl k m, ?_⟩,
    P.reqStrictDecOutput_iff.2 fun k m xm um ym _ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x₁, u₁, y₁⟩ _ ⟨x₂, u₂, y₂⟩ _ a b ha hb hab
    simp only [PowerNetworkOCP.hTuple_apply, hh, Prod.smul_mk, Prod.mk_add_mk,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg hcx (sq_nonneg (x₁ 0 - x₂ 0)),
      mul_nonneg hcu (sq_nonneg (u₁ 0 - u₂ 0)), mul_nonneg ha hb]
  · have hfn : P.hTuple m = fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦
        cx * (z.1 0) ^ 2 + cu * (z.2.1 0) ^ 2 - z.2.2 :=
      funext fun z ↦ by rw [PowerNetworkOCP.hTuple_apply, hh]
    rw [hfn]
    have hx : DifferentiableAt ℝ (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ z.1 0) (xm, um, ym) :=
      (differentiableAt_pi.1 differentiableAt_fst) 0
    have hu : DifferentiableAt ℝ (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ z.2.1 0) (xm, um, ym) :=
      (differentiableAt_pi.1 (differentiableAt_fst.comp (xm, um, ym) differentiableAt_snd)) 0
    have hy : DifferentiableAt ℝ (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ z.2.2) (xm, um, ym) :=
      differentiableAt_snd.comp (xm, um, ym) differentiableAt_snd
    exact (((differentiableAt_const cx).fun_mul (hx.fun_pow 2)).fun_add
      ((differentiableAt_const cu).fun_mul (hu.fun_pow 2))).fun_sub hy
  · have hd : HasDerivAt (fun y : ℝ ↦ cx * (xm 0) ^ 2 + cu * (um 0) ^ 2 - y) (0 - 1) ym :=
      (hasDerivAt_const ym (cx * (xm 0) ^ 2 + cu * (um 0) ^ 2)).fun_sub (hasDerivAt_id ym)
    have hfn : (fun y : ℝ ↦ P.h m xm um y) =
        fun y : ℝ ↦ cx * (xm 0) ^ 2 + cu * (um 0) ^ 2 - y := funext fun y ↦ hh m xm um y
    rw [hfn, hd.deriv]; norm_num

end QuadraticConverterHelper

/-! ### 4. Output-Penalty Regularization and Dissipative Multi-Minimizer Example -/

namespace PowerNetworkOCP
section Regularize
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Output-regularized optimal control problem obtained by adding penalty weights `σ` to the
stage converter-output cost vector `P.b`. -/
def regularize (P : PowerNetworkOCP M J K nx nu) (σ : Fin M → ℝ) : PowerNetworkOCP M J K nx nu :=
  { P with b := P.b + σ }

theorem regularize_def (P : PowerNetworkOCP M J K nx nu) (σ : Fin M → ℝ) :
    P.regularize σ = { P with b := P.b + σ } := rfl
@[simp, grind =] theorem regularize_a (P : PowerNetworkOCP M J K nx nu) (σ : Fin M → ℝ) :
    (P.regularize σ).a = P.a := rfl
@[simp, grind =] theorem regularize_b (P : PowerNetworkOCP M J K nx nu) (σ : Fin M → ℝ) :
    (P.regularize σ).b = P.b + σ := rfl
@[simp, grind =] theorem regularize_h (P : PowerNetworkOCP M J K nx nu) (σ : Fin M → ℝ) :
    (P.regularize σ).h = P.h := rfl
@[simp, grind =] theorem regularize_G (P : PowerNetworkOCP M J K nx nu) (σ : Fin M → ℝ) :
    (P.regularize σ).G = P.G := rfl
@[simp, grind =] theorem regularize_isDissipative (P : PowerNetworkOCP M J K nx nu)
    (σ : Fin M → ℝ) : (P.regularize σ).isDissipative = P.isDissipative := rfl
@[simp, grind =] theorem evalConverter_regularize (P : PowerNetworkOCP M J K nx nu)
    (σ : Fin M → ℝ) (w : Trajectory M J K nx nu) (k : Fin K) (m : Fin M) :
    (P.regularize σ).evalConverter w k m = P.evalConverter w k m := rfl
@[simp, grind =] theorem nonconvexFeasibleSet_regularize (P : PowerNetworkOCP M J K nx nu)
    (σ : Fin M → ℝ) : (P.regularize σ).nonconvexFeasibleSet = P.nonconvexFeasibleSet := rfl
@[simp, grind =] theorem relaxedFeasibleSet_regularize (P : PowerNetworkOCP M J K nx nu)
    (σ : Fin M → ℝ) : (P.regularize σ).relaxedFeasibleSet = P.relaxedFeasibleSet := rfl
theorem reqConvex_regularize_iff (P : PowerNetworkOCP M J K nx nu)
    (σ : Fin M → ℝ) : (P.regularize σ).ReqConvex ↔ P.ReqConvex := Iff.rfl
theorem reqStrictDecOutput_regularize_iff (P : PowerNetworkOCP M J K nx nu)
    (σ : Fin M → ℝ) : (P.regularize σ).ReqStrictDecOutput ↔ P.ReqStrictDecOutput := Iff.rfl
theorem isOutputNodeDissipative_regularize_iff (P : PowerNetworkOCP M J K nx nu)
    (σ : Fin M → ℝ) : (P.regularize σ).IsOutputNodeDissipative ↔ P.IsOutputNodeDissipative :=
  Iff.rfl

/-- Output regularization shifts the primal objective by `∑ k, dotProduct σ (w.y k)`. -/
theorem objective_regularize (P : PowerNetworkOCP M J K nx nu) (σ : Fin M → ℝ)
    (w : Trajectory M J K nx nu) :
    (P.regularize σ).objective w = P.objective w + ∑ k : Fin K, dotProduct σ (w.y k) := by
  rw [objective_apply, objective_apply, regularize_a, regularize_b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_dotProduct, add_assoc]

/-- **Exactness of output-regularized convex relaxations**: under `ReqConvex`,
`ReqStrictDecOutput`, `IsOutputNodeDissipative`, nonnegative output gains `0 ≤ P.G`, and strictly
positive regularized weights `0 < P.b m + σ m`, every relaxed global minimizer `wStar` of
`P.regularize σ` belongs to `P.nonconvexFeasibleSet` (`∀ k m, P.evalConverter wStar k m = 0`). -/
theorem mem_nonconvexFeasibleSet_of_isMinOn_regularize {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput) (hdiss : P.IsOutputNodeDissipative)
    (hG : ∀ (j : Fin J) (m : Fin M), 0 ≤ P.G j m) {σ : Fin M → ℝ}
    (hpos : ∀ m : Fin M, 0 < P.b m + σ m) {wStar : Trajectory M J K nx nu}
    (hwStar : wStar ∈ P.relaxedFeasibleSet)
    (hmin : IsMinOn (P.regularize σ).objective P.relaxedFeasibleSet wStar) :
    wStar ∈ P.nonconvexFeasibleSet ∧ ∀ (k : Fin K) (m : Fin M), P.evalConverter wStar k m = 0 := by
  have hmem := ((P.regularize σ).mem_nonconvexFeasibleSet_of_isMinOn_of_forall_pos_b
    ((P.reqConvex_regularize_iff σ).2 hconv) ((P.reqStrictDecOutput_regularize_iff σ).2 hdec)
    (fun j m ↦ hG j m) ((P.isOutputNodeDissipative_regularize_iff σ).2 hdiss) (fun m ↦ hpos m)
    (by rwa [P.relaxedFeasibleSet_regularize σ]) (by rwa [P.relaxedFeasibleSet_regularize σ])).1
  rw [P.nonconvexFeasibleSet_regularize σ] at hmem
  exact ⟨hmem, ((P.isNonconvexFeasible_iff wStar).1
    ((P.mem_nonconvexFeasibleSet_iff).1 hmem)).2.2⟩

/-- **Quantitative suboptimality bound for output-regularized solutions**: for any global minimizer
`wStar` of `(P.regularize σ).objective` on `P.relaxedFeasibleSet` and any
`wNC ∈ P.nonconvexFeasibleSet`,
`P.objective wStar ≤ P.objective wNC + ∑ k, dotProduct σ (wNC.y k - wStar.y k)`. -/
theorem objective_le_add_penalty_of_isMinOn_regularize {P : PowerNetworkOCP M J K nx nu}
    {σ : Fin M → ℝ} {wStar : Trajectory M J K nx nu}
    (hmin : IsMinOn (P.regularize σ).objective P.relaxedFeasibleSet wStar)
    {wNC : Trajectory M J K nx nu} (hwNC : wNC ∈ P.nonconvexFeasibleSet) :
    P.objective wStar ≤ P.objective wNC + ∑ k : Fin K, dotProduct σ (wNC.y k - wStar.y k) := by
  have hle : (P.regularize σ).objective wStar ≤ (P.regularize σ).objective wNC :=
    hmin (P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hwNC)
  rw [P.objective_regularize σ wStar, P.objective_regularize σ wNC] at hle
  have hdiff : (∑ k : Fin K, dotProduct σ (wNC.y k - wStar.y k)) =
      (∑ k : Fin K, dotProduct σ (wNC.y k)) - ∑ k : Fin K, dotProduct σ (wStar.y k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ dotProduct_sub σ (wNC.y k) (wStar.y k)
  linarith

end Regularize
end PowerNetworkOCP

section DissipativeMultiMinExample

/-- Two-converter (`M = 2`), single-dissipative-node (`J = 1`), single-stage (`K = 1`) quadratic
power-network problem with `b = ![1, 0]`, exhibiting multiple relaxed global minimizers (one exact
and one strictly slack) that collapse to exact solutions under any positive regularization `σ > 0`
on converter `1`. -/
noncomputable def dissipativeMultiMinOCP : PowerNetworkOCP 2 1 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨fun _ ↦ 0, ![1, 0], fun _ xm um ym ↦ 0 * (xm 0) ^ 2 + (1 / 2) * (um 0) ^ 2 - ym,
    0, Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, fun _ ↦ 0, fun _ _ ↦ 0, 0, 0,
    Matrix.of fun _ _ ↦ 1, fun _ _ ↦ 2, fun _ ↦ true,
    fun _ _ ↦ -10, fun _ _ ↦ 10, fun _ _ ↦ 1, fun _ _ ↦ 2⟩

theorem dissipativeMultiMinOCP_def : dissipativeMultiMinOCP =
    ⟨fun _ ↦ 0, ![1, 0], fun _ xm um ym ↦ 0 * (xm 0) ^ 2 + (1 / 2) * (um 0) ^ 2 - ym,
      0, Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, fun _ ↦ 0, fun _ _ ↦ 0, 0, 0,
      Matrix.of fun _ _ ↦ 1, fun _ _ ↦ 2, fun _ ↦ true,
      fun _ _ ↦ -10, fun _ _ ↦ 10, fun _ _ ↦ 1, fun _ _ ↦ 2⟩ := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_a (i : InputIdx (fun _ : Fin 2 ↦ 1)) :
    dissipativeMultiMinOCP.a i = 0 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_b : dissipativeMultiMinOCP.b = ![1, 0] := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_h (m : Fin 2) (xm um : Fin 1 → ℝ) (ym : ℝ) :
    dissipativeMultiMinOCP.h m xm um ym = 0 * (xm 0) ^ 2 + (1 / 2) * (um 0) ^ 2 - ym := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_A : dissipativeMultiMinOCP.A = 0 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_B (i : StateIdx (fun _ : Fin 2 ↦ 1))
    (j : InputIdx (fun _ : Fin 2 ↦ 1)) :
    dissipativeMultiMinOCP.B i j = if i.1 = j.1 then 1 else 0 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_xInit (i : StateIdx (fun _ : Fin 2 ↦ 1)) :
    dissipativeMultiMinOCP.xInit i = 0 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_f (k : Fin 1) (i : StateIdx (fun _ : Fin 2 ↦ 1)) :
    dissipativeMultiMinOCP.f k i = 0 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_E : dissipativeMultiMinOCP.E = 0 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_F : dissipativeMultiMinOCP.F = 0 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_G (j : Fin 1) (m : Fin 2) :
    dissipativeMultiMinOCP.G j m = 1 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_v (k : Fin 1) (j : Fin 1) :
    dissipativeMultiMinOCP.v k j = 2 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_isDissipative (j : Fin 1) :
    dissipativeMultiMinOCP.isDissipative j = true := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_xLower (k : Fin 2)
    (i : StateIdx (fun _ : Fin 2 ↦ 1)) : dissipativeMultiMinOCP.xLower k i = -10 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_xUpper (k : Fin 2)
    (i : StateIdx (fun _ : Fin 2 ↦ 1)) : dissipativeMultiMinOCP.xUpper k i = 10 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_uLower (k : Fin 1)
    (i : InputIdx (fun _ : Fin 2 ↦ 1)) : dissipativeMultiMinOCP.uLower k i = 1 := rfl
@[simp, grind =] theorem dissipativeMultiMinOCP_uUpper (k : Fin 1)
    (i : InputIdx (fun _ : Fin 2 ↦ 1)) : dissipativeMultiMinOCP.uUpper k i = 2 := rfl

/-- `dissipativeMultiMinOCP` satisfies `ReqConvex` and `ReqStrictDecOutput`. -/
theorem dissipativeMultiMinOCP_reqConvex_and_strictDec :
    dissipativeMultiMinOCP.ReqConvex ∧ dissipativeMultiMinOCP.ReqStrictDecOutput :=
  quadConverter_reqConvex_and_strictDec le_rfl (by norm_num) dissipativeMultiMinOCP_h

/-- `dissipativeMultiMinOCP` satisfies `ReqNonnegCostAndGain` and `IsOutputNodeDissipative`. -/
theorem dissipativeMultiMinOCP_reqNonneg_and_dissipative :
    dissipativeMultiMinOCP.ReqNonnegCostAndGain ∧ dissipativeMultiMinOCP.IsOutputNodeDissipative :=
  ⟨dissipativeMultiMinOCP.reqNonnegCostAndGain_iff.2
      ⟨fun m ↦ by fin_cases m <;> norm_num, fun _ _ ↦ by norm_num⟩,
    PowerNetworkOCP.IsOutputNodeDissipative.of_forall_isDissipative fun _ ↦ rfl⟩

/-- Canonical trajectory family `x = ![0, 1]`, `u = 1`, `y = ![1/2, y1]`, `s = ![s0]` for
`dissipativeMultiMinOCP`. -/
noncomputable def mkDissipativeTraj (y1 s0 : ℝ) : Trajectory 2 1 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨fun k _ ↦ ![0, 1] k, fun _ _ ↦ 1, fun _ m ↦ ![1 / 2, y1] m, fun _ _ ↦ s0⟩

theorem mkDissipativeTraj_def (y1 s0 : ℝ) : mkDissipativeTraj y1 s0 =
    ⟨fun k _ ↦ ![0, 1] k, fun _ _ ↦ 1, fun _ m ↦ ![1 / 2, y1] m, fun _ _ ↦ s0⟩ := rfl
@[simp, grind =] theorem mkDissipativeTraj_x (y1 s0 : ℝ) (k : Fin 2)
    (i : StateIdx (fun _ : Fin 2 ↦ 1)) :
    (mkDissipativeTraj y1 s0).x k i = (![0, 1] : Fin 2 → ℝ) k := rfl
@[simp, grind =] theorem mkDissipativeTraj_u (y1 s0 : ℝ) (k : Fin 1)
    (i : InputIdx (fun _ : Fin 2 ↦ 1)) : (mkDissipativeTraj y1 s0).u k i = 1 := rfl
@[simp, grind =] theorem mkDissipativeTraj_y (y1 s0 : ℝ) (k : Fin 1) (m : Fin 2) :
    (mkDissipativeTraj y1 s0).y k m = (![1 / 2, y1] : Fin 2 → ℝ) m := rfl
@[simp, grind =] theorem mkDissipativeTraj_s (y1 s0 : ℝ) (k : Fin 1) (j : Fin 1) :
    (mkDissipativeTraj y1 s0).s k j = s0 := rfl

/-- Exact global minimizer `u = ![1, 1]`, `y = ![1/2, 1/2]`, `s = ![1]` of
`dissipativeMultiMinOCP`. -/
noncomputable def dissipativeExactTraj : Trajectory 2 1 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
  mkDissipativeTraj (1 / 2) 1
theorem dissipativeExactTraj_def : dissipativeExactTraj = mkDissipativeTraj (1 / 2) 1 := rfl
@[simp, grind =] theorem dissipativeExactTraj_apply :
    dissipativeExactTraj = mkDissipativeTraj (1 / 2) 1 := rfl

/-- Strictly slack relaxed global minimizer `u = ![1, 1]`, `y = ![1/2, 3/2]`, `s = ![0]` of
`dissipativeMultiMinOCP`. -/
noncomputable def dissipativeSlackTraj : Trajectory 2 1 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
  mkDissipativeTraj (3 / 2) 0
theorem dissipativeSlackTraj_def : dissipativeSlackTraj = mkDissipativeTraj (3 / 2) 0 := rfl
@[simp, grind =] theorem dissipativeSlackTraj_apply :
    dissipativeSlackTraj = mkDissipativeTraj (3 / 2) 0 := rfl

private lemma mkDissipativeTraj_omega_net (y1 s0 : ℝ) (hs0 : 0 ≤ s0)
    (hbal : 1 / 2 + y1 + s0 = 2) :
    dissipativeMultiMinOCP.IsOmegaFeasible (mkDissipativeTraj y1 s0) ∧
      dissipativeMultiMinOCP.IsNetworkFeasible (mkDissipativeTraj y1 s0) := by
  rw [PowerNetworkOCP.isOmegaFeasible_iff, PowerNetworkOCP.isDynamicsFeasible_iff,
    PowerNetworkOCP.isBoxFeasible_iff, PowerNetworkOCP.isSlackFeasible_iff,
    PowerNetworkOCP.isNetworkFeasible_iff]
  refine ⟨⟨⟨by ext ⟨m, i⟩; fin_cases m <;> fin_cases i <;> simp, fun k ↦ ?_⟩,
    ⟨fun k ⟨m, i⟩ ↦ by fin_cases k <;> fin_cases m <;> fin_cases i <;> simp <;> norm_num,
     fun k ⟨m, i⟩ ↦ by fin_cases k; fin_cases m <;> fin_cases i <;> simp⟩,
    ⟨fun _ _ ↦ by simpa using hs0, fun _ _ hj ↦ by simp at hj⟩⟩, fun k ↦ ?_⟩
  · ext ⟨m, i⟩; fin_cases k; dsimp only [Fin.zero_eta]
    simp only [mkDissipativeTraj_x, mkDissipativeTraj_u, dissipativeMultiMinOCP_A,
      dissipativeMultiMinOCP_f, Matrix.zero_mulVec, Pi.add_apply, zero_add, add_zero,
      Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, dissipativeMultiMinOCP_B, mul_one]
    fin_cases m <;> simp
  · ext j; fin_cases k; fin_cases j; dsimp only [Fin.zero_eta]
    simp only [dissipativeMultiMinOCP_E, dissipativeMultiMinOCP_F, Matrix.zero_mulVec,
      Pi.add_apply, zero_add, mkDissipativeTraj_y, mkDissipativeTraj_s, dissipativeMultiMinOCP_v,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, dissipativeMultiMinOCP_G,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    linarith

private lemma dissipativeMultiMinOCP_lower_bounds
    {w : Trajectory 2 1 1 (fun _ ↦ 1) (fun _ ↦ 1)}
    (hw : w ∈ dissipativeMultiMinOCP.relaxedFeasibleSet) :
    1 / 2 ≤ w.y 0 0 ∧ 1 / 2 ≤ w.y 0 1 ∧ dissipativeMultiMinOCP.objective w = w.y 0 0 := by
  have hrel := (dissipativeMultiMinOCP.isRelaxedFeasible_iff w).1
    ((dissipativeMultiMinOCP.mem_relaxedFeasibleSet_iff).1 hw)
  have huB := ((dissipativeMultiMinOCP.isBoxFeasible_iff w).1
    ((dissipativeMultiMinOCP.isOmegaFeasible_iff w).1 hrel.1).2.1).2
  have hu0 : 1 ≤ w.u 0 ⟨0, 0⟩ := by simpa using (huB 0 ⟨0, 0⟩).1
  have hu1 : 1 ≤ w.u 0 ⟨1, 0⟩ := by simpa using (huB 0 ⟨1, 0⟩).1
  have hc0 := hrel.2.2 0 0; have hc1 := hrel.2.2 0 1
  simp only [PowerNetworkOCP.evalConverter_apply, dissipativeMultiMinOCP_h, subsysInput_apply]
    at hc0 hc1
  have hobj : dissipativeMultiMinOCP.objective w = w.y 0 0 := by
    rw [PowerNetworkOCP.objective_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    simp [dotProduct, Fin.sum_univ_two]
  exact ⟨by nlinarith, by nlinarith, hobj⟩

/-- `dissipativeMultiMinOCP` admits multiple global minimizers on `relaxedFeasibleSet`:
`dissipativeExactTraj ∈ nonconvexFeasibleSet` and `dissipativeSlackTraj ∉ nonconvexFeasibleSet`
(with `evalConverter dissipativeSlackTraj 0 1 < 0`). -/
theorem dissipativeMultiMinOCP_has_exact_and_slack_minimizers :
    dissipativeExactTraj ∈ dissipativeMultiMinOCP.nonconvexFeasibleSet ∧
      IsMinOn dissipativeMultiMinOCP.objective dissipativeMultiMinOCP.relaxedFeasibleSet
        dissipativeExactTraj ∧
      dissipativeSlackTraj ∈ dissipativeMultiMinOCP.relaxedFeasibleSet ∧
      IsMinOn dissipativeMultiMinOCP.objective dissipativeMultiMinOCP.relaxedFeasibleSet
        dissipativeSlackTraj ∧
      dissipativeMultiMinOCP.evalConverter dissipativeSlackTraj 0 1 < 0 ∧
      dissipativeSlackTraj ∉ dissipativeMultiMinOCP.nonconvexFeasibleSet := by
  obtain ⟨hom_ex, hnet_ex⟩ := mkDissipativeTraj_omega_net (1 / 2) 1 zero_le_one (by norm_num)
  have hexact_nc : dissipativeExactTraj ∈ dissipativeMultiMinOCP.nonconvexFeasibleSet :=
    (dissipativeMultiMinOCP.mem_nonconvexFeasibleSet_iff).2
      ((dissipativeMultiMinOCP.isNonconvexFeasible_iff _).2 ⟨hom_ex, hnet_ex, fun k m ↦ by
        fin_cases k; fin_cases m <;> simp [PowerNetworkOCP.evalConverter_apply]⟩)
  obtain ⟨hom_sl, hnet_sl⟩ := mkDissipativeTraj_omega_net (3 / 2) 0 le_rfl (by norm_num)
  have hslack_rel : dissipativeSlackTraj ∈ dissipativeMultiMinOCP.relaxedFeasibleSet :=
    (dissipativeMultiMinOCP.mem_relaxedFeasibleSet_iff).2
      ((dissipativeMultiMinOCP.isRelaxedFeasible_iff _).2 ⟨hom_sl, hnet_sl, fun k m ↦ by
        fin_cases k; fin_cases m <;> simp [PowerNetworkOCP.evalConverter_apply]; norm_num⟩)
  have hmin_of_y0 {w₀ : Trajectory 2 1 1 (fun _ ↦ 1) (fun _ ↦ 1)}
      (hw₀ : w₀ ∈ dissipativeMultiMinOCP.relaxedFeasibleSet) (hy₀ : w₀.y 0 0 = 1 / 2) :
      IsMinOn dissipativeMultiMinOCP.objective dissipativeMultiMinOCP.relaxedFeasibleSet w₀ :=
    fun w hw ↦ by
      change dissipativeMultiMinOCP.objective w₀ ≤ dissipativeMultiMinOCP.objective w
      rw [(dissipativeMultiMinOCP_lower_bounds hw₀).2.2,
        (dissipativeMultiMinOCP_lower_bounds hw).2.2, hy₀]
      exact (dissipativeMultiMinOCP_lower_bounds hw).1
  have heval_lt : dissipativeMultiMinOCP.evalConverter dissipativeSlackTraj 0 1 < 0 := by
    simp [PowerNetworkOCP.evalConverter_apply]; norm_num
  refine ⟨hexact_nc, hmin_of_y0
      (dissipativeMultiMinOCP.nonconvexFeasibleSet_subset_relaxedFeasibleSet hexact_nc) (by simp),
    hslack_rel, hmin_of_y0 hslack_rel (by simp), heval_lt, fun hnc ↦ ?_⟩
  linarith [((dissipativeMultiMinOCP.isNonconvexFeasible_iff _).1
    ((dissipativeMultiMinOCP.mem_nonconvexFeasibleSet_iff).1 hnc)).2.2 0 1]

/-- For every positive penalty `0 < σ` on converter `1`, `dissipativeExactTraj` globally minimizes
`dissipativeMultiMinOCP.regularize ![0, σ]` on `relaxedFeasibleSet`, and **every** relaxed global
minimizer of `dissipativeMultiMinOCP.regularize ![0, σ]` satisfies converter equality
(`∈ nonconvexFeasibleSet`) and globally solves the original unregularized nonconvex problem. -/
theorem dissipativeMultiMinOCP_regularize_exact {σ : ℝ} (hσ : 0 < σ) :
    IsMinOn (dissipativeMultiMinOCP.regularize ![0, σ]).objective
        dissipativeMultiMinOCP.relaxedFeasibleSet dissipativeExactTraj ∧
      ∀ wStar ∈ dissipativeMultiMinOCP.relaxedFeasibleSet,
        IsMinOn (dissipativeMultiMinOCP.regularize ![0, σ]).objective
          dissipativeMultiMinOCP.relaxedFeasibleSet wStar →
        wStar ∈ dissipativeMultiMinOCP.nonconvexFeasibleSet ∧
          IsMinOn dissipativeMultiMinOCP.objective dissipativeMultiMinOCP.nonconvexFeasibleSet
            wStar := by
  have hexact_nc := dissipativeMultiMinOCP_has_exact_and_slack_minimizers.1
  have hexact_rel :=
    dissipativeMultiMinOCP.nonconvexFeasibleSet_subset_relaxedFeasibleSet hexact_nc
  have hex_obj := (dissipativeMultiMinOCP_lower_bounds hexact_rel).2.2
  have hmin_reg : IsMinOn (dissipativeMultiMinOCP.regularize ![0, σ]).objective
      dissipativeMultiMinOCP.relaxedFeasibleSet dissipativeExactTraj := fun w hw ↦ by
    obtain ⟨hy0, hy1, hobj⟩ := dissipativeMultiMinOCP_lower_bounds hw
    change (dissipativeMultiMinOCP.regularize ![0, σ]).objective dissipativeExactTraj ≤
      (dissipativeMultiMinOCP.regularize ![0, σ]).objective w
    rw [dissipativeMultiMinOCP.objective_regularize, dissipativeMultiMinOCP.objective_regularize,
      hex_obj, hobj]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add, dissipativeExactTraj_apply, mkDissipativeTraj_y]; nlinarith
  refine ⟨hmin_reg, fun wStar hwStar hmin ↦ ?_⟩
  have hpos : ∀ m : Fin 2, 0 < dissipativeMultiMinOCP.b m + (![0, σ] : Fin 2 → ℝ) m := fun m ↦ by
    fin_cases m <;> simp [hσ]
  have hnc := (dissipativeMultiMinOCP.mem_nonconvexFeasibleSet_of_isMinOn_regularize
    dissipativeMultiMinOCP_reqConvex_and_strictDec.1
    dissipativeMultiMinOCP_reqConvex_and_strictDec.2
    dissipativeMultiMinOCP_reqNonneg_and_dissipative.2 (fun _ _ ↦ by norm_num) hpos hwStar hmin).1
  refine ⟨hnc, fun w hw ↦ ?_⟩
  obtain ⟨hy0_w, _, hobj_w⟩ := dissipativeMultiMinOCP_lower_bounds
    (dissipativeMultiMinOCP.nonconvexFeasibleSet_subset_relaxedFeasibleSet hw)
  obtain ⟨_, hy1_star, hobj_star⟩ := dissipativeMultiMinOCP_lower_bounds hwStar
  have hle_reg : (dissipativeMultiMinOCP.regularize ![0, σ]).objective wStar ≤
      (dissipativeMultiMinOCP.regularize ![0, σ]).objective dissipativeExactTraj := hmin hexact_rel
  rw [dissipativeMultiMinOCP.objective_regularize, dissipativeMultiMinOCP.objective_regularize,
    hobj_star, hex_obj] at hle_reg
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, zero_add, dissipativeExactTraj_apply, mkDissipativeTraj_y] at hle_reg
  change dissipativeMultiMinOCP.objective wStar ≤ dissipativeMultiMinOCP.objective w
  rw [hobj_star, hobj_w]; nlinarith

end DissipativeMultiMinExample

export PowerNetworkOCP (IsOutputNodeDissipative tightenTrajectory regularize)

end Papers.arxiv_2405_00447
