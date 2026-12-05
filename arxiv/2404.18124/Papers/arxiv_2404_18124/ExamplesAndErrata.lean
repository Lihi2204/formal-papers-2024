module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Liu, Wasilij Barsukow, "An
   Arbitrarily High-Order Fully Well-balanced Hybrid Finite Element-Finite Volume Method for a
   One-dimensional Blood Flow Model", arXiv:2404.18124, https://arxiv.org/abs/2404.18124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18124.WellBalancedScheme
public import Papers.arxiv_2404_18124.PositivityAndMOOD
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Examples, Concrete Steady-State Witnesses, and Errata Counterexamples

This module formalizes:
1. Discrete $L^1$ and $L^\infty$ error norms and zero-error preservation across SSP-RK3 steps.
2. Concrete steady-state and conservation witnesses: loaded arterial blood-at-rest equilibrium,
   arterial subcritical inlet Shapiro number, smooth arterial and venous moving-blood equilibria
   with spatially varying $(\mathcal{K}, A_0, p_{\rm ext})$, and $4$-periodic exact conservation.
3. Counterexamples documenting compiled-source discrepancies: critical-point exponent mismatch,
   failure of well-balancing under branch mismatch, and non-conservation under mixed branches.

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2404_18124

open NumericalAnalysis PaperLib.NumericalAnalysis.ActiveFlux NumericalAnalysis.FiniteVolume

/-! ## 1. Discrete $L^1$ and $L^\infty$ Error Norms -/

/-- Discrete $L^1$ error norm $\Delta x \sum_{j} |\mu_j - \nu_j|$ between two finite vectors. -/
def discreteL1Error (dx : ℝ) {N : ℕ} (μ ν : Fin N → ℝ) : ℝ := dx * ∑ j : Fin N, |μ j - ν j|
theorem discreteL1Error_def (dx : ℝ) {N : ℕ} (μ ν : Fin N → ℝ) :
    discreteL1Error dx μ ν = dx * ∑ j : Fin N, |μ j - ν j| := by rfl

/-- The discrete $L^1$ error of any vector with itself vanishes. -/
@[simp] theorem discreteL1Error_self (dx : ℝ) {N : ℕ} (μ : Fin N → ℝ) :
    discreteL1Error dx μ μ = 0 := by simp [discreteL1Error_def]

/-- The discrete $L^1$ error is nonnegative whenever `0 ≤ dx`. -/
theorem discreteL1Error_nonneg {dx : ℝ} (hdx : 0 ≤ dx) {N : ℕ} (μ ν : Fin N → ℝ) :
    0 ≤ discreteL1Error dx μ ν := mul_nonneg hdx (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Discrete $L^\infty$ error norm $\max_j |\mu_j - \nu_j|$ on a nonempty finite grid. -/
def discreteLInfError {N : ℕ} [NeZero N] (μ ν : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |μ j - ν j|)
theorem discreteLInfError_def {N : ℕ} [NeZero N] (μ ν : Fin N → ℝ) :
    discreteLInfError μ ν = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |μ j - ν j|) := by rfl

/-- Every pointwise absolute discrepancy is bounded above by `discreteLInfError`. -/
theorem abs_sub_le_discreteLInfError {N : ℕ} [NeZero N] (μ ν : Fin N → ℝ) (j : Fin N) :
    |μ j - ν j| ≤ discreteLInfError μ ν :=
  Finset.le_sup' (f := fun k : Fin N ↦ |μ k - ν k|) (Finset.mem_univ j)

/-- The discrete $L^\infty$ error of any vector with itself vanishes. -/
@[simp] theorem discreteLInfError_self {N : ℕ} [NeZero N] (μ : Fin N → ℝ) :
    discreteLInfError μ μ = 0 := by
  refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) ?_
  obtain ⟨j₀, _⟩ := Finset.univ_nonempty (α := Fin N)
  simpa using abs_sub_le_discreteLInfError μ μ j₀

/-- The discrete $L^\infty$ error is always nonnegative. -/
theorem discreteLInfError_nonneg {N : ℕ} [NeZero N] (μ ν : Fin N → ℝ) :
    0 ≤ discreteLInfError μ ν := by
  obtain ⟨j₀, _⟩ := Finset.univ_nonempty (α := Fin N)
  exact le_trans (abs_nonneg _) (abs_sub_le_discreteLInfError μ ν j₀)

/-- Zero discrete $L^1$ error after any number `n` of SSP-RK3 steps from a steady state. -/
theorem discreteL1Error_ssprk3_steadyState_zero (tl : TubeLaw) (branch : FlowBranch) (dx : ℝ)
    (r : ℕ) (Kedge A0edge pExtEdge : ℤ → ℝ) (Kmom A0mom pExtMom : ℤ → Fin (r - 1) → ℝ) (dt : ℝ)
    {state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)}
    (hrhs : hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom state = 0)
    (n N : ℕ) (idx : Fin N → ℤ) (ℓ : Fin (r - 1)) (c : Fin 2) :
    discreteL1Error dx (fun j ↦ ((hybridSSPRK3Step tl branch dx r Kedge A0edge pExtEdge
      Kmom A0mom pExtMom dt)^[n] state).1 (idx j) ℓ c) (fun j ↦ state.1 (idx j) ℓ c) = 0 := by
  rw [hybridSSPRK3Step_iterate_eq_self_of_rhs_zero tl branch dx r Kedge A0edge pExtEdge Kmom
    A0mom pExtMom dt hrhs n, discreteL1Error_self]

/-- Zero discrete $L^\infty$ error after any number `n` of SSP-RK3 steps from a steady state. -/
theorem discreteLInfError_ssprk3_steadyState_zero (tl : TubeLaw) (branch : FlowBranch) (dx : ℝ)
    (r : ℕ) (Kedge A0edge pExtEdge : ℤ → ℝ) (Kmom A0mom pExtMom : ℤ → Fin (r - 1) → ℝ) (dt : ℝ)
    {state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)}
    (hrhs : hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom state = 0)
    (n N : ℕ) [NeZero N] (idx : Fin N → ℤ) (ℓ : Fin (r - 1)) (c : Fin 2) :
    discreteLInfError (fun j ↦ ((hybridSSPRK3Step tl branch dx r Kedge A0edge pExtEdge
      Kmom A0mom pExtMom dt)^[n] state).1 (idx j) ℓ c) (fun j ↦ state.1 (idx j) ℓ c) = 0 := by
  rw [hybridSSPRK3Step_iterate_eq_self_of_rhs_zero tl branch dx r Kedge A0edge pExtEdge Kmom
    A0mom pExtMom dt hrhs n, discreteLInfError_self]

/-! ## 2. Concrete Steady-State and Conservation Witnesses -/

/-- Interface sampling of a continuous parameter function `f` at right cell edges `x_{j+1/2}`. -/
def gllParamEdge (dx : ℝ) (f : ℝ → ℝ) (j : ℤ) : ℝ := f (cellRightEdge dx j)
theorem gllParamEdge_def (dx : ℝ) (f : ℝ → ℝ) (j : ℤ) :
    gllParamEdge dx f j = f (cellRightEdge dx j) := by rfl

/-- Discrete GLL-quadrature moments of a continuous parameter function `f` on cell `K_j`. -/
def gllParamMom (dx : ℝ) (r : ℕ) (f : ℝ → ℝ) (j : ℤ) (ℓ : Fin (r - 1)) : ℝ :=
  gllCellMoment dx r ℓ.1 (fun k ↦ f (cellGLLNode dx j r k))
theorem gllParamMom_def (dx : ℝ) (r : ℕ) (f : ℝ → ℝ) (j : ℤ) (ℓ : Fin (r - 1)) :
    gllParamMom dx r f j ℓ = gllCellMoment dx r ℓ.1 (fun k ↦ f (cellGLLNode dx j r k)) := by rfl

private theorem cellGLLQuad_zero_local {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (r : ℕ) : cellGLLQuad dx r (fun _ ↦ (0 : E)) = 0 := by simp [cellGLLQuad_def]

private theorem cellParamNodal_of_fn {dx : ℝ} (hdx : dx ≠ 0) {r : ℕ} (hr : 2 ≤ r)
    (f : ℝ → ℝ) (j : ℤ) (k : Fin (r + 1)) :
    cellParamNodal dx r (gllParamEdge dx f) (gllParamMom dx r f) j k =
      f (cellGLLNode dx j r k) := by
  rw [cellParamNodal_def, show gllParamEdge dx f (j - 1) = f (cellGLLNode dx j r 0) by
    rw [gllParamEdge_def, cellGLLNode_zero, cellRightEdge_eq_succ_cellLeftEdge, sub_add_cancel],
    show gllParamEdge dx f j = f (cellGLLNode dx j r (Fin.last r)) by
    rw [gllParamEdge_def, cellGLLNode_last (by omega : 1 ≤ r)]]
  exact cellMomentReconstruct_gllCellMoment_node hdx j hr (fun m ↦ f (cellGLLNode dx j r m)) k

private theorem cellGLLNode_pred_last {dx : ℝ} {r : ℕ} (hr : 1 ≤ r) (j : ℤ) :
    cellGLLNode dx (j - 1) r (Fin.last r) = cellGLLNode dx j r 0 := by
  rw [cellGLLNode_last hr, cellGLLNode_zero, cellRightEdge_eq_succ_cellLeftEdge, sub_add_cancel]

private theorem hasEquilibriumRoot_of_refArea_trial (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hbound : Q ^ 2 / (2 * A₀ ^ 2) + pExt / tl.ρ ≤ E) :
    HasEquilibriumRoot tl Q E K A₀ pExt := by
  rw [hasEquilibriumRoot_def]
  exact (exists_root_iff_digamma_criticalArea_le_zero tl hK hA₀ hQ).mpr
    (le_trans (digamma_criticalArea_le tl hK hA₀ hQ hA₀) (by
      rw [digamma_def, div_self hA₀.ne', transmuralPressure_one, mul_zero, add_zero]; linarith))

private theorem solveEquilibriumArea_subcritical_gt (tl : TubeLaw) {Q E K A₀ pExt A_ref : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hroot : HasEquilibriumRoot tl Q E K A₀ pExt)
    (hcrit : criticalArea tl Q K A₀ ≤ A_ref) (hneg : digamma tl Q E K A₀ pExt A_ref < 0) :
    A_ref < solveEquilibriumArea tl .subcritical Q E K A₀ pExt := by
  have hz := digamma_solveEquilibriumArea_eq_zero tl .subcritical hK hA₀ hroot
  by_contra hge; push Not at hge
  have := (strictMonoOn_digamma_Ici tl (E := E) (pExt := pExt) hK hA₀ hQ).monotoneOn
    (criticalArea_le_solveEquilibriumArea_subcritical tl hK hA₀ hQ hroot) hcrit hge; linarith

private theorem solveEquilibriumArea_subcritical_lt (tl : TubeLaw) {Q E K A₀ pExt A_ref : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hroot : HasEquilibriumRoot tl Q E K A₀ pExt)
    (hcrit : criticalArea tl Q K A₀ ≤ A_ref) (hpos : 0 < digamma tl Q E K A₀ pExt A_ref) :
    solveEquilibriumArea tl .subcritical Q E K A₀ pExt < A_ref := by
  have hz := digamma_solveEquilibriumArea_eq_zero tl .subcritical hK hA₀ hroot
  by_contra hge; push Not at hge
  have := (strictMonoOn_digamma_Ici tl (E := E) (pExt := pExt) hK hA₀ hQ).monotoneOn
    hcrit (criticalArea_le_solveEquilibriumArea_subcritical tl hK hA₀ hQ hroot) hge; linarith

private theorem criticalArea_lt_refArea_of_bound (tl : TubeLaw) {Q K A₀ : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hvel : (Q / A₀) ^ 2 < K / tl.ρ * (tl.m - tl.n)) :
    criticalArea tl Q K A₀ < A₀ := by
  rw [← digammaDeriv_pos_iff_criticalArea_lt tl hK hA₀ hQ hA₀,
    digammaDeriv_eq_waveSpeedSq_sub tl hA₀ hA₀]
  refine div_pos ?_ hA₀
  rw [waveSpeedSq_def, transmuralPressureDeriv_def, div_self hA₀.ne', Real.one_rpow,
    Real.one_rpow, mul_one, mul_one, mul_one]; linarith

private theorem gll_subcritical_steady_witness (tl : TubeLaw) {dx : ℝ} (hdx : dx ≠ 0)
    {r : ℕ} (hr : 2 ≤ r) (Kfn A0fn pExtfn : ℝ → ℝ) (Q_s E_s dt : ℝ) (n : ℕ)
    (hK : ∀ x, 0 < Kfn x) (hA0 : ∀ x, 0 < A0fn x)
    (hroot : ∀ x, HasEquilibriumRoot tl Q_s E_s (Kfn x) (A0fn x) (pExtfn x)) :
    let Udata : ℤ → Fin (r + 1) → Fin 2 → ℝ := fun j k ↦
      ![solveEquilibriumArea tl .subcritical Q_s E_s (Kfn (cellGLLNode dx j r k))
        (A0fn (cellGLLNode dx j r k)) (pExtfn (cellGLLNode dx j r k)), Q_s]
    let Umom₀ : ℤ → Fin (r - 1) → Fin 2 → ℝ := fun j ℓ ↦ gllCellMoment dx r ℓ.1 (Udata j)
    let Vedge₀ : ℤ → Fin 2 → ℝ :=
      fun j ↦ ![Udata j (Fin.last r) 0, Udata j (Fin.last r) 1 / Udata j (Fin.last r) 0]
    hybridSchemeRHS tl .subcritical dx r (gllParamEdge dx Kfn) (gllParamEdge dx A0fn)
        (gllParamEdge dx pExtfn) (gllParamMom dx r Kfn) (gllParamMom dx r A0fn)
        (gllParamMom dx r pExtfn) (Umom₀, Vedge₀) = 0 ∧
      (hybridSSPRK3Step tl .subcritical dx r (gllParamEdge dx Kfn) (gllParamEdge dx A0fn)
        (gllParamEdge dx pExtfn) (gllParamMom dx r Kfn) (gllParamMom dx r A0fn)
        (gllParamMom dx r pExtfn) dt)^[n] (Umom₀, Vedge₀) = (Umom₀, Vedge₀) := by
  dsimp only
  have hrhs := proposition1_wellBalanced_subcritical tl hdx hr
    (Kedge := gllParamEdge dx Kfn) (A0edge := gllParamEdge dx A0fn)
    (pExtEdge := gllParamEdge dx pExtfn) (Kmom := gllParamMom dx r Kfn)
    (A0mom := gllParamMom dx r A0fn) (pExtMom := gllParamMom dx r pExtfn)
    (Udata := fun j k ↦ ![solveEquilibriumArea tl .subcritical Q_s E_s
      (Kfn (cellGLLNode dx j r k)) (A0fn (cellGLLNode dx j r k))
      (pExtfn (cellGLLNode dx j r k)), Q_s])
    (fun _ _ ↦ by rw [cellParamNodal_of_fn hdx hr Kfn]; exact hK _)
    (fun _ _ ↦ by rw [cellParamNodal_of_fn hdx hr A0fn]; exact hA0 _)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by simp only [cellGLLNode_pred_last (by omega : 1 ≤ r)])
    (fun _ _ ↦ solveEquilibriumArea_pos tl .subcritical (hK _) (hA0 _) (hroot _))
    (Q_s := Q_s) (E_s := E_s) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by
      rw [cellParamNodal_of_fn hdx hr Kfn, cellParamNodal_of_fn hdx hr A0fn,
        cellParamNodal_of_fn hdx hr pExtfn]
      exact equilibriumEnergy_solveEquilibriumArea tl .subcritical (hK _) (hA0 _) (hroot _))
    (fun _ _ ↦ by
      rw [cellParamNodal_of_fn hdx hr Kfn, cellParamNodal_of_fn hdx hr A0fn]
      exact shapiroNumber_solveEquilibriumArea_subcritical_le_one tl (hK _) (hA0 _) (hroot _))
  exact ⟨hrhs, hybridSSPRK3Step_iterate_eq_self_of_rhs_zero tl .subcritical dx r
    _ _ _ _ _ _ dt hrhs n⟩

/-! ### 2.1 Arterial Loaded Blood-at-Rest Steady State -/

/-- Loaded arterial equilibrium cross-sectional area $(10^{-3} + \sqrt{\pi}\, R_0(x))^2$. -/
def example2LoadedArea (R₀ : ℝ → ℝ) (x : ℝ) : ℝ := (1 / 1000 + Real.sqrt Real.pi * R₀ x) ^ 2
theorem example2LoadedArea_def (R₀ : ℝ → ℝ) (x : ℝ) :
    example2LoadedArea R₀ x = (1 / 1000 + Real.sqrt Real.pi * R₀ x) ^ 2 := by rfl

/-- Arterial wall stiffness $\mathcal{K} = (\kappa / \sqrt{\pi}) \sqrt{A_0}$. -/
def arterialStiffness (κ : ℝ) (A₀ : ℝ) : ℝ := κ / Real.sqrt Real.pi * Real.sqrt A₀
theorem arterialStiffness_def (κ : ℝ) (A₀ : ℝ) :
    arterialStiffness κ A₀ = κ / Real.sqrt Real.pi * Real.sqrt A₀ := by rfl

/-- Smooth, strictly positive, non-constant resting radius profile for the loaded witness. -/
def example2Radius (x : ℝ) : ℝ := 4 / 1000 + (1 / 2000) * Real.cos x ^ 2

/-- Positivity of `example2Radius` everywhere on `ℝ`. -/
theorem example2Radius_pos (x : ℝ) : 0 < example2Radius x := by
  rw [example2Radius]; linarith [sq_nonneg (Real.cos x)]

/-- Positivity of `example2LoadedArea`, `A₀ = π R₀²`, and `arterialStiffness`. -/
theorem example2Loaded_pos {κ : ℝ} {R₀ : ℝ → ℝ} {x : ℝ} (hκ : 0 < κ) (hR : 0 < R₀ x) :
    0 < example2LoadedArea R₀ x ∧ 0 < Real.pi * (R₀ x) ^ 2 ∧
      0 < arterialStiffness κ (Real.pi * (R₀ x) ^ 2) := by
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have hA₀ := mul_pos Real.pi_pos (sq_pos_of_pos hR)
  exact ⟨by rw [example2LoadedArea_def]; exact sq_pos_of_pos (by positivity), hA₀,
    by rw [arterialStiffness_def]; exact mul_pos (div_pos hκ hpi) (Real.sqrt_pos.mpr hA₀)⟩

/-- Constant internal pressure for the loaded arterial blood-at-rest profile. -/
theorem example2Loaded_internalPressure {ρ κ p₀ : ℝ} {R₀ : ℝ → ℝ} {x : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R₀ x) :
    internalPressure (arteryTubeLaw ρ hρ) (arterialStiffness κ (Real.pi * (R₀ x) ^ 2))
      (Real.pi * (R₀ x) ^ 2) p₀ (example2LoadedArea R₀ x) =
      (1 / 1000) * κ / Real.sqrt Real.pi + p₀ := by
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  rw [internalPressure_def, arteryTubeLaw_transmuralPressure, arterialStiffness_def,
    Real.sqrt_div (example2Loaded_pos one_pos hR).1.le, example2LoadedArea_def,
    Real.sqrt_sq (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR.le]
  have hne1 := hpi.ne'; have hne2 := hR.ne'; field_simp; ring

/-- Constant equilibrium energy of the loaded arterial blood-at-rest profile. -/
theorem example2Loaded_equilibriumEnergy {ρ κ p₀ : ℝ} {R₀ : ℝ → ℝ} {x : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R₀ x) :
    equilibriumVarsOfCons (arteryTubeLaw ρ hρ) (arterialStiffness κ (Real.pi * (R₀ x) ^ 2))
      (Real.pi * (R₀ x) ^ 2) p₀ ![example2LoadedArea R₀ x, 0] 1 =
      ((1 / 1000) * κ / Real.sqrt Real.pi + p₀) / ρ := by
  rw [equilibriumVarsOfCons_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, zero_pow two_ne_zero, zero_add]
  rw [← internalPressure_def, example2Loaded_internalPressure hρ hR, arteryTubeLaw_ρ]

/-- Concrete well-balanced and SSP-RK3 invariance witness for a non-constant loaded arterial
blood-at-rest equilibrium (`ρ = 1060`, `κ = 10⁸`, arbitrary order `r ≥ 2`, `dx > 0`). -/
theorem example2_loaded_wellBalanced_witness (branch : FlowBranch) {dx : ℝ} (hdx : 0 < dx)
    {r : ℕ} (hr : 2 ≤ r) (p₀ dt : ℝ) (n : ℕ) :
    let tl := arteryTubeLaw 1060 (by norm_num)
    let A0fn : ℝ → ℝ := fun x ↦ Real.pi * (example2Radius x) ^ 2
    let Kfn : ℝ → ℝ := fun x ↦ arterialStiffness (10 ^ 8) (A0fn x)
    let pExtEdge : ℤ → ℝ := fun _ ↦ p₀
    let pExtMom : ℤ → Fin (r - 1) → ℝ := fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ p₀)
    let Udata : ℤ → Fin (r + 1) → Fin 2 → ℝ :=
      fun j k ↦ ![example2LoadedArea example2Radius (cellGLLNode dx j r k), 0]
    let Umom₀ : ℤ → Fin (r - 1) → Fin 2 → ℝ := fun j ℓ ↦ gllCellMoment dx r ℓ.1 (Udata j)
    let Vedge₀ : ℤ → Fin 2 → ℝ :=
      fun j ↦ ![Udata j (Fin.last r) 0, Udata j (Fin.last r) 1 / Udata j (Fin.last r) 0]
    A0fn 0 ≠ A0fn (Real.pi / 2) ∧
      hybridSchemeRHS tl branch dx r (gllParamEdge dx Kfn) (gllParamEdge dx A0fn) pExtEdge
        (gllParamMom dx r Kfn) (gllParamMom dx r A0fn) pExtMom (Umom₀, Vedge₀) = 0 ∧
      (hybridSSPRK3Step tl branch dx r (gllParamEdge dx Kfn) (gllParamEdge dx A0fn) pExtEdge
        (gllParamMom dx r Kfn) (gllParamMom dx r A0fn) pExtMom dt)^[n]
        (Umom₀, Vedge₀) = (Umom₀, Vedge₀) := by
  dsimp only; set A0fn : ℝ → ℝ := fun x ↦ Real.pi * (example2Radius x) ^ 2
  set Kfn : ℝ → ℝ := fun x ↦ arterialStiffness (10 ^ 8) (A0fn x)
  have hnc : A0fn 0 ≠ A0fn (Real.pi / 2) := fun h ↦ by
    simp only [A0fn, example2Radius, Real.cos_zero, Real.cos_pi_div_two] at h
    have := mul_left_cancel₀ Real.pi_pos.ne' h; norm_num at this
  have hpos := fun x ↦ example2Loaded_pos (by norm_num : (0 : ℝ) < 10 ^ 8) (example2Radius_pos x)
  have hrhs := proposition1_wellBalanced_bloodAtRest (arteryTubeLaw 1060 (by norm_num)) hdx.ne' hr
    (Kedge := gllParamEdge dx Kfn) (A0edge := gllParamEdge dx A0fn) (pExtEdge := fun _ ↦ p₀)
    (Kmom := gllParamMom dx r Kfn) (A0mom := gllParamMom dx r A0fn)
    (pExtMom := fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ p₀))
    (Udata := fun j k ↦ ![example2LoadedArea example2Radius (cellGLLNode dx j r k), 0])
    (fun _ _ ↦ by rw [cellParamNodal_of_fn hdx.ne' hr Kfn]; exact (hpos _).2.2)
    (fun _ _ ↦ by rw [cellParamNodal_of_fn hdx.ne' hr A0fn]; exact (hpos _).2.1)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by simp only [cellGLLNode_pred_last (by omega : 1 ≤ r)])
    (fun _ _ ↦ (hpos _).1) branch (p_s := (1 / 1000) * (10 ^ 8 : ℝ) / Real.sqrt Real.pi + p₀)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by
      rw [cellParamNodal_of_fn hdx.ne' hr Kfn, cellParamNodal_of_fn hdx.ne' hr A0fn,
        cellParamNodal_const_gll hdx.ne' hr p₀]
      exact example2Loaded_internalPressure (by norm_num) (example2Radius_pos _))
  exact ⟨hnc, hrhs, hybridSSPRK3Step_iterate_eq_self_of_rhs_zero _ branch dx r
    _ _ _ _ _ _ dt hrhs n⟩

/-! ### 2.2 Arterial Moving-Blood Inlet Subcriticality -/

/-- Inlet cross-sectional area $A_{\rm in} = A_0(0)(1 + S_{\rm in})^2$. -/
def example4InletArea (A₀in S_in : ℝ) : ℝ := A₀in * (1 + S_in) ^ 2
theorem example4InletArea_def (A₀in S_in : ℝ) :
    example4InletArea A₀in S_in = A₀in * (1 + S_in) ^ 2 := by rfl

/-- Moens–Korteweg pulse-wave speed $\sqrt{\kappa \sqrt{A_{\rm in}} / (2\rho\sqrt{\pi})}$. -/
def example4InletWaveSpeed (ρ κ A_in : ℝ) : ℝ :=
  Real.sqrt (κ * Real.sqrt A_in / (2 * ρ * Real.sqrt Real.pi))
theorem example4InletWaveSpeed_def (ρ κ A_in : ℝ) :
    example4InletWaveSpeed ρ κ A_in =
      Real.sqrt (κ * Real.sqrt A_in / (2 * ρ * Real.sqrt Real.pi)) := by rfl

/-- Inlet discharge $Q_{\rm in} = A_{\rm in} S_{\rm in} C_{\rm in}$. -/
def example4InletFlow (ρ κ A₀in S_in : ℝ) : ℝ :=
  example4InletArea A₀in S_in * S_in * example4InletWaveSpeed ρ κ (example4InletArea A₀in S_in)
theorem example4InletFlow_def (ρ κ A₀in S_in : ℝ) : example4InletFlow ρ κ A₀in S_in =
    example4InletArea A₀in S_in * S_in *
      example4InletWaveSpeed ρ κ (example4InletArea A₀in S_in) := by rfl

/-- Exact Shapiro number and subcriticality of the moving-blood arterial inlet state. -/
theorem example4Inlet_isSubcritical {ρ κ A₀in S_in : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hA₀ : 0 < A₀in) (hS0 : 0 ≤ S_in) (hS1 : S_in < 1) :
    let A_in := example4InletArea A₀in S_in
    let u_in := example4InletFlow ρ κ A₀in S_in / A_in
    shapiroNumber (arteryTubeLaw ρ hρ) (arterialStiffness κ A₀in) A₀in A_in u_in = S_in ∧
      IsSubcritical (arteryTubeLaw ρ hρ) (arterialStiffness κ A₀in) A₀in A_in u_in := by
  dsimp only
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have hA_pos : 0 < example4InletArea A₀in S_in := by
    rw [example4InletArea_def]; exact mul_pos hA₀ (sq_pos_of_pos (by linarith))
  have hc_eq : waveSpeed (arteryTubeLaw ρ hρ) (arterialStiffness κ A₀in) A₀in
      (example4InletArea A₀in S_in) =
      example4InletWaveSpeed ρ κ (example4InletArea A₀in S_in) := by
    rw [arterialStiffness_def, artery_waveSpeed_eq hρ hκ hA₀ hA_pos, example4InletWaveSpeed_def,
      show (example4InletArea A₀in S_in) ^ (1 / 4 : ℝ) =
        Real.sqrt (Real.sqrt (example4InletArea A₀in S_in)) by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hA_pos.le]; norm_num,
      ← Real.sqrt_mul (by positivity : 0 ≤ κ / (ρ * Real.sqrt Real.pi) / 2)]
    congr 1; field_simp
  have hc_pos : 0 < example4InletWaveSpeed ρ κ (example4InletArea A₀in S_in) := by
    rw [← hc_eq]; exact waveSpeed_pos (arteryTubeLaw ρ hρ)
      (by rw [arterialStiffness_def]; exact mul_pos (div_pos hκ hpi) (Real.sqrt_pos.mpr hA₀))
      hA₀ hA_pos
  have hsh : shapiroNumber (arteryTubeLaw ρ hρ) (arterialStiffness κ A₀in) A₀in
      (example4InletArea A₀in S_in)
      (example4InletFlow ρ κ A₀in S_in / example4InletArea A₀in S_in) = S_in := by
    rw [shapiroNumber_def, show example4InletFlow ρ κ A₀in S_in / example4InletArea A₀in S_in =
      S_in * example4InletWaveSpeed ρ κ (example4InletArea A₀in S_in) by
      rw [example4InletFlow_def]; have hne := hA_pos.ne'; field_simp,
      hc_eq, abs_of_nonneg (mul_nonneg hS0 hc_pos.le), mul_div_cancel_right₀ _ hc_pos.ne']
  exact ⟨hsh, by rw [isSubcritical_iff, hsh]; exact hS1⟩

/-- Subcriticality specialized to the inlet Shapiro numbers `S_in ∈ {0.5, 0.1, 0.01}`. -/
theorem example4Inlet_isSubcritical_paper_cases {ρ κ A₀in S_in : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hA₀ : 0 < A₀in)
    (hS : S_in = 1 / 2 ∨ S_in = 1 / 10 ∨ S_in = 1 / 100) :
    let A_in := example4InletArea A₀in S_in
    let u_in := example4InletFlow ρ κ A₀in S_in / A_in
    IsSubcritical (arteryTubeLaw ρ hρ) (arterialStiffness κ A₀in) A₀in A_in u_in := by
  rcases hS with rfl | rfl | rfl <;>
    exact (example4Inlet_isSubcritical hρ hκ hA₀ (by norm_num) (by norm_num)).2

/-! ### 2.3 Smooth Arterial Moving-Blood Steady State with All Parameters Spatially Varying -/

/-- Gaussian spatial profile $\mathcal{E}(x) = e^{-10(x - 5/2)^2}$. -/
def example8Bump (x : ℝ) : ℝ := Real.exp (-10 * (x - 5 / 2) ^ 2)
theorem example8Bump_def (x : ℝ) : example8Bump x = Real.exp (-10 * (x - 5 / 2) ^ 2) := by rfl

/-- Spatially varying arterial stiffness $\mathcal{K}(x) = 58725 + 100\,\mathcal{E}(x)$. -/
def example8Stiffness (x : ℝ) : ℝ := 58725 + 100 * example8Bump x
theorem example8Stiffness_def (x : ℝ) :
    example8Stiffness x = 58725 + 100 * example8Bump x := by rfl

/-- Spatially varying arterial reference area
$A_0(x) = 5 \times 10^{-4} + 10^{-4}\mathcal{E}(x)$. -/
def example8RefArea (x : ℝ) : ℝ := 5 / 10000 + (1 / 10000) * example8Bump x
theorem example8RefArea_def (x : ℝ) :
    example8RefArea x = 5 / 10000 + (1 / 10000) * example8Bump x := by rfl

/-- Spatially varying arterial external pressure
$p_{\rm ext}(x) = 10000 + 100\,\mathcal{E}(x)$. -/
def example8ExtPressure (x : ℝ) : ℝ := 10000 + 100 * example8Bump x
theorem example8ExtPressure_def (x : ℝ) :
    example8ExtPressure x = 10000 + 100 * example8Bump x := by rfl

/-- The Gaussian profile `example8Bump` satisfies `0 < example8Bump x ≤ 1` for every `x : ℝ`. -/
theorem example8Bump_bounds (x : ℝ) : 0 < example8Bump x ∧ example8Bump x ≤ 1 := by
  rw [example8Bump_def]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (x - 5 / 2)])⟩

/-- Strict positivity of all three spatially varying arterial parameters everywhere on `ℝ`. -/
theorem example8_params_pos (x : ℝ) :
    0 < example8Stiffness x ∧ 0 < example8RefArea x ∧ 0 < example8ExtPressure x := by
  have hb := (example8Bump_bounds x).1
  rw [example8Stiffness_def, example8RefArea_def, example8ExtPressure_def]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Constant moving-blood discharge $Q_s = 1.0228 \times 10^{-3}$ for the arterial witness. -/
def example8Discharge : ℝ := 10228 / 10000000
/-- Constant equilibrium energy $E_s = 25$ for the smooth arterial witness with $\rho = 1050$. -/
def example8Energy : ℝ := 25
/-- Smooth arterial subcritical steady-state area profile solved on the subcritical branch. -/
def example8SteadyArea (x : ℝ) : ℝ :=
  solveEquilibriumArea (arteryTubeLaw 1050 (by norm_num)) .subcritical example8Discharge
    example8Energy (example8Stiffness x) (example8RefArea x) (example8ExtPressure x)

private theorem example8_hasEquilibriumRoot (x : ℝ) :
    HasEquilibriumRoot (arteryTubeLaw 1050 (by norm_num)) example8Discharge example8Energy
      (example8Stiffness x) (example8RefArea x) (example8ExtPressure x) := by
  have hpos := example8_params_pos x; have hb := example8Bump_bounds x
  refine hasEquilibriumRoot_of_refArea_trial _ hpos.1 hpos.2.1
    (by rw [example8Discharge]; norm_num) ?_
  rw [arteryTubeLaw_ρ, example8Energy]
  have hA0 : (5 / 10000 : ℝ) < example8RefArea x := by rw [example8RefArea_def]; linarith
  have hp : example8ExtPressure x ≤ 10100 := by rw [example8ExtPressure_def]; linarith
  have hq : example8Discharge / example8RefArea x ≤ 21 / 10 := by
    rw [div_le_iff₀ hpos.2.1, example8Discharge]; linarith
  have hq0 : 0 ≤ example8Discharge / example8RefArea x :=
    div_nonneg (by rw [example8Discharge]; norm_num) hpos.2.1.le
  rw [show example8Discharge ^ 2 / (2 * example8RefArea x ^ 2) =
    (example8Discharge / example8RefArea x) ^ 2 / 2 by ring]; nlinarith

private theorem example8SteadyArea_nonconst :
    example8SteadyArea 0 ≠ example8SteadyArea (5 / 2) := by
  set tl := arteryTubeLaw 1050 (by norm_num)
  have hQne : example8Discharge ≠ 0 := by rw [example8Discharge]; norm_num
  have hcrit_lt : ∀ x : ℝ,
      criticalArea tl example8Discharge (example8Stiffness x) (example8RefArea x) <
        9 / 10000 := fun x ↦ by
    have hpos := example8_params_pos x; have hb := example8Bump_bounds x
    have hK : (58725 : ℝ) < example8Stiffness x := by rw [example8Stiffness_def]; linarith
    have hA0 : (5 / 10000 : ℝ) < example8RefArea x := by rw [example8RefArea_def]; linarith
    have hA0_le : example8RefArea x ≤ 6 / 10000 := by rw [example8RefArea_def]; linarith
    have hq : example8Discharge / example8RefArea x ≤ 21 / 10 := by
      rw [div_le_iff₀ hpos.2.1, example8Discharge]; linarith
    have hq0 : 0 ≤ example8Discharge / example8RefArea x :=
      div_nonneg (by rw [example8Discharge]; norm_num) hpos.2.1.le
    exact lt_trans (criticalArea_lt_refArea_of_bound tl hpos.1 hpos.2.1 hQne
      (by rw [arteryTubeLaw_ρ, arteryTubeLaw_m, arteryTubeLaw_n]; nlinarith)) (by linarith)
  have hgt : (9 / 10000 : ℝ) < example8SteadyArea (5 / 2) := by
    have hbM : example8Bump (5 / 2) = 1 := by rw [example8Bump_def]; norm_num
    have hsM : Real.sqrt ((9 / 10000 : ℝ) / example8RefArea (5 / 2)) < 5 / 4 := by
      rw [example8RefArea_def, hbM, Real.sqrt_lt' (by norm_num)]; norm_num
    refine solveEquilibriumArea_subcritical_gt tl (example8_params_pos (5 / 2)).1
      (example8_params_pos (5 / 2)).2.1 hQne (example8_hasEquilibriumRoot (5 / 2))
      (hcrit_lt (5 / 2)).le ?_
    rw [digamma_def, arteryTubeLaw_transmuralPressure, arteryTubeLaw_ρ, example8Energy,
      example8Discharge, example8Stiffness_def, example8ExtPressure_def, hbM]; nlinarith
  have hlt : example8SteadyArea 0 < 9 / 10000 := by
    have hexp0 : example8Bump 0 ≤ 1 / 60 := by
      rw [example8Bump_def, show -10 * (0 - 5 / 2 : ℝ) ^ 2 = -(10 * (0 - 5 / 2 : ℝ) ^ 2) by ring,
        Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.add_one_le_exp (10 * (0 - 5 / 2 : ℝ) ^ 2)])
    have hA0_le : example8RefArea 0 ≤ 502 / 1000000 := by rw [example8RefArea_def]; linarith
    have hs0 : (13 / 10 : ℝ) < Real.sqrt ((9 / 10000 : ℝ) / example8RefArea 0) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num)
        ((lt_div_iff₀ (example8_params_pos 0).2.1).mpr (by linarith))
    have hK0 : (58725 : ℝ) < example8Stiffness 0 := by
      rw [example8Stiffness_def]; linarith [(example8Bump_bounds 0).1]
    have hp0 : (10000 : ℝ) < example8ExtPressure 0 := by
      rw [example8ExtPressure_def]; linarith [(example8Bump_bounds 0).1]
    refine solveEquilibriumArea_subcritical_lt tl (example8_params_pos 0).1
      (example8_params_pos 0).2.1 hQne (example8_hasEquilibriumRoot 0) (hcrit_lt 0).le ?_
    rw [digamma_def, arteryTubeLaw_transmuralPressure, arteryTubeLaw_ρ, example8Energy,
      example8Discharge]; nlinarith
  exact (lt_trans hlt hgt).ne

/-- Concrete well-balanced witness for a smooth arterial moving-blood subcritical steady state
(`Q_s > 0`, `ρ = 1050`) with all three vessel parameters `(K, A₀, pExt)` spatially varying,
instantiating `proposition1_wellBalanced_subcritical` for every order `r ≥ 2` and `dx > 0`. -/
theorem example8_subcritical_wellBalanced_witness {dx : ℝ} (hdx : 0 < dx) {r : ℕ} (hr : 2 ≤ r)
    (dt : ℝ) (n : ℕ) :
    let tl := arteryTubeLaw 1050 (by norm_num)
    let Udata : ℤ → Fin (r + 1) → Fin 2 → ℝ :=
      fun j k ↦ ![example8SteadyArea (cellGLLNode dx j r k), example8Discharge]
    let Umom₀ : ℤ → Fin (r - 1) → Fin 2 → ℝ := fun j ℓ ↦ gllCellMoment dx r ℓ.1 (Udata j)
    let Vedge₀ : ℤ → Fin 2 → ℝ :=
      fun j ↦ ![Udata j (Fin.last r) 0, Udata j (Fin.last r) 1 / Udata j (Fin.last r) 0]
    0 < example8Discharge ∧ example8SteadyArea 0 ≠ example8SteadyArea (5 / 2) ∧
      hybridSchemeRHS tl .subcritical dx r (gllParamEdge dx example8Stiffness)
        (gllParamEdge dx example8RefArea) (gllParamEdge dx example8ExtPressure)
        (gllParamMom dx r example8Stiffness) (gllParamMom dx r example8RefArea)
        (gllParamMom dx r example8ExtPressure) (Umom₀, Vedge₀) = 0 ∧
      (hybridSSPRK3Step tl .subcritical dx r (gllParamEdge dx example8Stiffness)
        (gllParamEdge dx example8RefArea) (gllParamEdge dx example8ExtPressure)
        (gllParamMom dx r example8Stiffness) (gllParamMom dx r example8RefArea)
        (gllParamMom dx r example8ExtPressure) dt)^[n] (Umom₀, Vedge₀) = (Umom₀, Vedge₀) := by
  have h := gll_subcritical_steady_witness (arteryTubeLaw 1050 (by norm_num)) hdx.ne' hr
    example8Stiffness example8RefArea example8ExtPressure example8Discharge example8Energy dt n
    (fun x ↦ (example8_params_pos x).1) (fun x ↦ (example8_params_pos x).2.1)
    example8_hasEquilibriumRoot
  exact ⟨by rw [example8Discharge]; norm_num, example8SteadyArea_nonconst, h.1, h.2⟩

/-! ### 2.4 Venous Moving-Blood Subcritical Steady-State Witness -/

/-- Smooth spatially varying venous stiffness profile for the venous moving-blood witness. -/
def example9Stiffness (x : ℝ) : ℝ := 58725 + 10000 * Real.cos x ^ 2
/-- Smooth spatially varying venous reference area profile. -/
def example9RefArea (x : ℝ) : ℝ := 6 / 10000 + (1 / 10000) * Real.cos x ^ 2
/-- Smooth spatially varying venous external pressure profile. -/
def example9ExtPressure (x : ℝ) : ℝ := 10000 + 1000 * Real.cos x ^ 2
/-- Venous subcritical moving-blood steady-state cross-sectional area profile. -/
def example9SteadyArea (x : ℝ) : ℝ :=
  solveEquilibriumArea (veinTubeLaw 1050 (by norm_num)) .subcritical (6 / 10000) 15
    (example9Stiffness x) (example9RefArea x) (example9ExtPressure x)

private theorem example9_params_pos (x : ℝ) :
    0 < example9Stiffness x ∧ 0 < example9RefArea x ∧ 0 < example9ExtPressure x := by
  have hc := sq_nonneg (Real.cos x)
  exact ⟨by rw [example9Stiffness]; linarith, by rw [example9RefArea]; linarith,
    by rw [example9ExtPressure]; linarith⟩

private theorem example9_hasEquilibriumRoot (x : ℝ) :
    HasEquilibriumRoot (veinTubeLaw 1050 (by norm_num)) (6 / 10000) 15
      (example9Stiffness x) (example9RefArea x) (example9ExtPressure x) := by
  have hpos := example9_params_pos x; have hc0 := sq_nonneg (Real.cos x)
  have hc1 := Real.cos_sq_le_one x
  have hA0 : (6 / 10000 : ℝ) ≤ example9RefArea x := by rw [example9RefArea]; linarith
  have hp : example9ExtPressure x ≤ 11000 := by rw [example9ExtPressure]; linarith
  refine hasEquilibriumRoot_of_refArea_trial _ hpos.1 hpos.2.1 (by norm_num) ?_
  rw [veinTubeLaw_ρ, show (6 / 10000 : ℝ) ^ 2 / (2 * example9RefArea x ^ 2) =
    ((6 / 10000 : ℝ) / example9RefArea x) ^ 2 / 2 by ring]
  have hq := (div_le_one hpos.2.1).mpr hA0; have hq0 : 0 ≤ (6 / 10000 : ℝ) / example9RefArea x :=
    by positivity
  nlinarith

private theorem example9SteadyArea_nonconst :
    example9SteadyArea (Real.pi / 2) ≠ example9SteadyArea 0 := by
  set tl := veinTubeLaw 1050 (by norm_num)
  have hcrit : ∀ x : ℝ,
      criticalArea tl (6 / 10000) (example9Stiffness x) (example9RefArea x) <
        example9RefArea x := fun x ↦ by
    have hpos := example9_params_pos x; have hc := sq_nonneg (Real.cos x)
    have hK : (58725 : ℝ) ≤ example9Stiffness x := by rw [example9Stiffness]; linarith
    have hA0 : (6 / 10000 : ℝ) ≤ example9RefArea x := by rw [example9RefArea]; linarith
    have hq := (div_le_one hpos.2.1).mpr hA0; have hq0 : 0 ≤ (6 / 10000 : ℝ) / example9RefArea x :=
      by positivity
    exact criticalArea_lt_refArea_of_bound tl hpos.1 hpos.2.1 (by norm_num)
      (by rw [veinTubeLaw_ρ, veinTubeLaw_m, veinTubeLaw_n]; nlinarith)
  have hA0_0 : example9RefArea 0 = 7 / 10000 := by rw [example9RefArea, Real.cos_zero]; norm_num
  have hA0_P : example9RefArea (Real.pi / 2) = 6 / 10000 := by
    rw [example9RefArea, Real.cos_pi_div_two]; norm_num
  have hgt : (7 / 10000 : ℝ) < example9SteadyArea 0 :=
    solveEquilibriumArea_subcritical_gt tl (example9_params_pos 0).1 (example9_params_pos 0).2.1
      (by norm_num) (example9_hasEquilibriumRoot 0) (hA0_0 ▸ (hcrit 0).le) (by
        rw [← hA0_0, digamma_def, div_self (example9_params_pos 0).2.1.ne', transmuralPressure_one,
          mul_zero, add_zero, veinTubeLaw_ρ, hA0_0, example9ExtPressure, Real.cos_zero]; norm_num)
  have hlt : example9SteadyArea (Real.pi / 2) < 7 / 10000 :=
    solveEquilibriumArea_subcritical_lt tl (example9_params_pos (Real.pi / 2)).1
      (example9_params_pos (Real.pi / 2)).2.1 (by norm_num)
      (example9_hasEquilibriumRoot (Real.pi / 2))
      (le_trans (hcrit (Real.pi / 2)).le (by rw [hA0_P]; norm_num)) (by
        rw [digamma_def, transmuralPressure_def, veinTubeLaw_ρ, veinTubeLaw_m, veinTubeLaw_n,
          example9Stiffness, example9ExtPressure, hA0_P, Real.cos_pi_div_two,
          show (7 / 10000 : ℝ) / (6 / 10000) = 7 / 6 by norm_num,
          show (7 / 6 : ℝ) ^ (10 : ℝ) = (7 / 6 : ℝ) ^ (10 : ℕ) from Real.rpow_natCast _ 10]
        have hnp : (7 / 6 : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
        norm_num at hnp ⊢; linarith)
  exact (lt_trans hlt hgt).ne

/-- Concrete well-balanced witness for a non-constant venous (`m = 10`, `n = -3/2`, `ρ = 1050`)
subcritical moving-blood steady state (`Q_s > 0`), instantiating
`proposition1_wellBalanced_subcritical` for every order `r ≥ 2` and `dx > 0`. -/
theorem example9_venous_subcritical_wellBalanced_witness {dx : ℝ} (hdx : 0 < dx)
    {r : ℕ} (hr : 2 ≤ r) (dt : ℝ) (n : ℕ) :
    let tl := veinTubeLaw 1050 (by norm_num)
    let Udata : ℤ → Fin (r + 1) → Fin 2 → ℝ :=
      fun j k ↦ ![example9SteadyArea (cellGLLNode dx j r k), 6 / 10000]
    let Umom₀ : ℤ → Fin (r - 1) → Fin 2 → ℝ := fun j ℓ ↦ gllCellMoment dx r ℓ.1 (Udata j)
    let Vedge₀ : ℤ → Fin 2 → ℝ :=
      fun j ↦ ![Udata j (Fin.last r) 0, Udata j (Fin.last r) 1 / Udata j (Fin.last r) 0]
    example9SteadyArea (Real.pi / 2) ≠ example9SteadyArea 0 ∧
      hybridSchemeRHS tl .subcritical dx r (gllParamEdge dx example9Stiffness)
        (gllParamEdge dx example9RefArea) (gllParamEdge dx example9ExtPressure)
        (gllParamMom dx r example9Stiffness) (gllParamMom dx r example9RefArea)
        (gllParamMom dx r example9ExtPressure) (Umom₀, Vedge₀) = 0 ∧
      (hybridSSPRK3Step tl .subcritical dx r (gllParamEdge dx example9Stiffness)
        (gllParamEdge dx example9RefArea) (gllParamEdge dx example9ExtPressure)
        (gllParamMom dx r example9Stiffness) (gllParamMom dx r example9RefArea)
        (gllParamMom dx r example9ExtPressure) dt)^[n] (Umom₀, Vedge₀) = (Umom₀, Vedge₀) := by
  have h := gll_subcritical_steady_witness (veinTubeLaw 1050 (by norm_num)) hdx.ne' hr
    example9Stiffness example9RefArea example9ExtPressure (6 / 10000) 15 dt n
    (fun x ↦ (example9_params_pos x).1) (fun x ↦ (example9_params_pos x).2.1)
    example9_hasEquilibriumRoot
  exact ⟨example9SteadyArea_nonconst, h.1, h.2⟩

/-! ### 2.5 Concrete Periodic Exact Conservation Witness -/

/-- Concrete non-constant $4$-periodic arterial grid state instantiating exact SSP-RK3
conservation under spatially constant vessel parameters for every order `r ≥ 2`. -/
theorem proposition2_periodic_conservation_witness (branch : FlowBranch) {dx : ℝ} (hdx : dx ≠ 0)
    {r : ℕ} (hr : 2 ≤ r) (dt : ℝ) (jMin : ℤ) :
    let tl := arteryTubeLaw 1060 (by norm_num)
    let Vedge : ℤ → Fin 2 → ℝ := fun j ↦ ![1 + ((j % 4 : ℤ) : ℝ) / 10, 1 / 2]
    let Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ :=
      fun j _ ↦ ![1 + ((j % 4 : ℤ) : ℝ) / 10, (1 + ((j % 4 : ℤ) : ℝ) / 10) / 2]
    (∀ j, 0 < Vedge j 0) ∧ Vedge 0 0 ≠ Vedge 1 0 ∧
      ∑ j ∈ Finset.Icc jMin (jMin + 4 - 1),
        (hybridSSPRK3Step tl branch dx r (fun _ ↦ 58725) (fun _ ↦ 5 / 10000) (fun _ ↦ 10000)
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ 58725))
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ 5 / 10000))
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ 10000)) dt (Umom, Vedge)).1
          j ⟨0, by omega⟩ =
        ∑ j ∈ Finset.Icc jMin (jMin + 4 - 1), Umom j ⟨0, by omega⟩ := by
  dsimp only
  refine ⟨fun j ↦ ?_, by norm_num,
    proposition2_ssprk3_exact_conservation (arteryTubeLaw 1060 (by norm_num)) branch hdx hr
      58725 (5 / 10000) 10000 dt (by decide : (1 : ℤ) ≤ 4) jMin
      (fun _ ↦ by simp only [Int.add_emod_right]) (fun _ ↦ by simp only [Int.add_emod_right])⟩
  have hm : (0 : ℝ) ≤ ((j % 4 : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg j (by decide : (4 : ℤ) ≠ 0)
  simp only [Matrix.cons_val_zero]; linarith

/-! ## 3. Compiled-Source Discrepancy Counterexamples -/

/-! ### 3.1 Critical-Point Equation Exponent Mismatch -/

/-- Counterexample to the printed exponent `A^(n + 1)` in the critical-point equivalence:
for the venous tube law (`m = 10`, `n = -3/2`, `ρ = 1`) at `K = 1`, `A₀ = 1`, `A = 4`, and
`Q = √167772163`, both `digammaDeriv` and `criticalPoly` vanish, whereas the expression with
`A^(n + 1)` evaluates to `-9 / 4 ≠ 0`. -/
theorem erratum_rmk_iota_exponent_counterexample :
    let tl := veinTubeLaw 1 one_pos
    let Q := Real.sqrt (167772163 : ℝ)
    digammaDeriv tl Q 1 1 4 = 0 ∧ criticalPoly tl Q 1 1 4 = 0 ∧
      (1 / tl.ρ) * (tl.m * (4 : ℝ) ^ (tl.m + 2) / (1 : ℝ) ^ tl.m -
        tl.n * (4 : ℝ) ^ (tl.n + 1) / (1 : ℝ) ^ tl.n) - Q ^ 2 = -9 / 4 ∧
      (1 / tl.ρ) * (tl.m * (4 : ℝ) ^ (tl.m + 2) / (1 : ℝ) ^ tl.m -
        tl.n * (4 : ℝ) ^ (tl.n + 1) / (1 : ℝ) ^ tl.n) - Q ^ 2 ≠ 0 := by
  dsimp only
  have hQsq : (Real.sqrt (167772163 : ℝ)) ^ 2 = 167772163 := Real.sq_sqrt (by norm_num)
  have h4_9 : (4 : ℝ) ^ ((10 : ℝ) - 1) = 262144 := by
    rw [show (10 : ℝ) - 1 = (9 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have h4_12 : (4 : ℝ) ^ ((10 : ℝ) + 2) = 16777216 := by
    rw [show (10 : ℝ) + 2 = (12 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have h4_m52 : (4 : ℝ) ^ ((-3 / 2 : ℝ) - 1) = 1 / 32 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * ((-3 / 2 : ℝ) - 1) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  have h4_m12 : (4 : ℝ) ^ ((-3 / 2 : ℝ) + 1) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * ((-3 / 2 : ℝ) + 1) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have hderiv : digammaDeriv (veinTubeLaw 1 one_pos) (Real.sqrt 167772163) 1 1 4 = 0 := by
    rw [digammaDeriv_def, transmuralPressureDeriv_def, veinTubeLaw_ρ, veinTubeLaw_m,
      veinTubeLaw_n, div_one, hQsq, h4_9, h4_m52]; norm_num
  have hcrit := (digammaDeriv_eq_zero_iff_criticalPoly_eq_zero _ one_pos (by norm_num)).mp hderiv
  have hprinted : (1 / (veinTubeLaw 1 one_pos).ρ) *
      ((veinTubeLaw 1 one_pos).m * (4 : ℝ) ^ ((veinTubeLaw 1 one_pos).m + 2) /
          (1 : ℝ) ^ (veinTubeLaw 1 one_pos).m -
        (veinTubeLaw 1 one_pos).n * (4 : ℝ) ^ ((veinTubeLaw 1 one_pos).n + 1) /
          (1 : ℝ) ^ (veinTubeLaw 1 one_pos).n) - (Real.sqrt 167772163) ^ 2 = -9 / 4 := by
    rw [veinTubeLaw_ρ, veinTubeLaw_m, veinTubeLaw_n, Real.one_rpow, Real.one_rpow,
      hQsq, h4_12, h4_m12]; norm_num
  exact ⟨hderiv, hcrit, hprinted, by rw [hprinted]; norm_num⟩

/-! ### 3.2 Branch Mismatch Breaks Well-Balancedness -/

private theorem symmGLLWeight_two_eq :
    symmGLLWeight 2 0 = 1 / 6 ∧ symmGLLWeight 2 1 = 2 / 3 ∧ symmGLLWeight 2 2 = 1 / 6 := by
  have hsum : symmGLLWeight 2 0 + symmGLLWeight 2 1 + symmGLLWeight 2 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_symmGLLWeight (r := 2) (by decide)
  have h1 : symmGLLWeight 2 0 * (-1 / 2 : ℝ) + symmGLLWeight 2 1 * 0 +
      symmGLLWeight 2 2 * (1 / 2) = 0 := by
    have h := sum_symmGLLWeight_mul_eval_eq_integral (r := 2) (by decide) (p := Polynomial.X)
      (by simp)
    rw [Fin.sum_univ_three] at h
    simp only [Polynomial.eval_X, symmGLLNode_two_zero, symmGLLNode_two_one,
      symmGLLNode_two_two] at h
    rw [h, show (fun ξ : ℝ ↦ ξ) = fun ξ ↦ ξ ^ 1 by ext; simp, integral_pow]; norm_num
  have h2 : symmGLLWeight 2 0 * (-1 / 2 : ℝ) ^ 2 + symmGLLWeight 2 1 * 0 ^ 2 +
      symmGLLWeight 2 2 * (1 / 2) ^ 2 = 1 / 12 := by
    have h := sum_symmGLLWeight_mul_eval_eq_integral (r := 2) (by decide) (p := Polynomial.X ^ 2)
      (by simp)
    rw [Fin.sum_univ_three] at h
    simp only [Polynomial.eval_pow, Polynomial.eval_X, symmGLLNode_two_zero, symmGLLNode_two_one,
      symmGLLNode_two_two] at h
    rw [h, integral_pow]; norm_num
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Counterexample showing that steady-state well-balancing fails without matching the equilibrium
root branch to the physical flow regime: on a globally valid discrete arterial steady state
satisfying every unbranched equilibrium condition (`Q ≡ 1`, `E ≡ 65/32`, `r = 2`, `dx = 1`),
selecting `.subcritical` on supercritical nodal states yields `cellLocalRefState 0 ≠ Udata 0`
and a strictly negative zeroth-moment momentum right-hand side `momentRHS ... 0 0 1 < 0`. -/
theorem erratum_proposition1_branch_mismatch_counterexample :
    let tl := arteryTubeLaw 1 one_pos
    let Kedge : ℤ → ℝ := fun _ ↦ 2
    let Kmom : ℤ → Fin 1 → ℝ := fun _ ℓ ↦ gllCellMoment 1 2 ℓ.1 (fun _ ↦ 2)
    let A0edge : ℤ → ℝ := fun _ ↦ 1
    let A0mom : ℤ → Fin 1 → ℝ := fun _ ℓ ↦ gllCellMoment 1 2 ℓ.1 (fun _ ↦ 1)
    ∃ (A_sup : ℝ) (pExtEdge : ℤ → ℝ) (pExtMom : ℤ → Fin 1 → ℝ)
      (Udata : ℤ → Fin 3 → Fin 2 → ℝ) (Vedge : ℤ → Fin 2 → ℝ) (Umom : ℤ → Fin 1 → Fin 2 → ℝ),
      0 < A_sup ∧ A_sup < 49 / 100 ∧
      (∀ j k, 0 < cellParamNodal 1 2 Kedge Kmom j k) ∧
      (∀ j k, 0 < cellParamNodal 1 2 A0edge A0mom j k) ∧
      (∀ j k, 0 < Udata j k 0) ∧ (∀ j k, Udata j k 1 = 1) ∧
      (∀ j k, equilibriumVarsOfCons tl
        (cellParamNodal 1 2 Kedge Kmom j k) (cellParamNodal 1 2 A0edge A0mom j k)
        (cellParamNodal 1 2 pExtEdge pExtMom j k) (Udata j k) 1 = 65 / 32) ∧
      (∀ j ℓ, Umom j ℓ = gllCellMoment 1 2 ℓ.1 (Udata j)) ∧
      (∀ j, Vedge j = consToPrim (Udata j (Fin.last 2))) ∧
      (∀ j, Udata (j - 1) (Fin.last 2) = Udata j 0) ∧
      cellLocalRefState tl .subcritical 1 2 Kedge A0edge pExtEdge Kmom A0mom pExtMom
        Vedge Umom 0 = some ![ ![4, 1], ![4, 1], ![1, 1] ] ∧
      momentRHS tl .subcritical 1 2 Kedge A0edge pExtEdge Kmom A0mom pExtMom
        Vedge Umom 0 ⟨0, by decide⟩ 1 < 0 ∧
      hybridSchemeRHS tl .subcritical 1 2 Kedge A0edge pExtEdge Kmom A0mom pExtMom
        (Umom, Vedge) ≠ 0 := by
  dsimp only
  set tl := arteryTubeLaw 1 one_pos
  set Kedge : ℤ → ℝ := fun _ ↦ 2
  set Kmom : ℤ → Fin 1 → ℝ := fun _ ℓ ↦ gllCellMoment 1 2 ℓ.1 (fun _ ↦ 2)
  set A0edge : ℤ → ℝ := fun _ ↦ 1
  set A0mom : ℤ → Fin 1 → ℝ := fun _ ℓ ↦ gllCellMoment 1 2 ℓ.1 (fun _ ↦ 1)
  obtain ⟨hcrit, hroot4, _, A_sup, ⟨hAsup_pos, hAsup_lt1⟩, hdig_sup, _, _⟩ :=
    artery_two_distinct_roots_example
  have hAsup_lt49 : A_sup < 49 / 100 := by
    have hdig49 : digamma tl 1 (65 / 32) 2 1 0 (49 / 100) < 0 := by
      rw [digamma_def, arteryTubeLaw_transmuralPressure, arteryTubeLaw_ρ, div_one, div_one,
        zero_div, add_zero, show Real.sqrt (49 / 100) = 7 / 10 by
          rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      norm_num
    by_contra hge; push Not at hge
    have := (strictAntiOn_digamma_Ioc tl (Q := 1) (E := 65 / 32) (K := 2) (A₀ := 1) (pExt := 0)
      (by norm_num) one_pos one_ne_zero).antitoneOn (by rw [hcrit]; norm_num)
      (by rw [hcrit]; exact ⟨hAsup_pos, hAsup_lt1.le⟩) hge
    linarith
  let pNodal : Fin 3 → ℝ := ![0, 0, 49 / 32]
  let pData : ℤ → Fin 3 → ℝ := fun j ↦ if j % 2 = 0 then pNodal else ![49 / 32, 0, 0]
  let pExtEdge : ℤ → ℝ := fun j ↦ if j % 2 = 0 then 49 / 32 else 0
  let pExtMom : ℤ → Fin 1 → ℝ := fun j ℓ ↦ gllCellMoment 1 2 ℓ.1 (pData j)
  let Ucell : Fin 3 → Fin 2 → ℝ := ![ ![A_sup, 1], ![A_sup, 1], ![1, 1] ]
  let Udata : ℤ → Fin 3 → Fin 2 → ℝ :=
    fun j ↦ if j % 2 = 0 then Ucell else ![ ![1, 1], ![A_sup, 1], ![A_sup, 1] ]
  let Vedge : ℤ → Fin 2 → ℝ := fun j ↦ consToPrim (Udata j (Fin.last 2))
  let Umom : ℤ → Fin 1 → Fin 2 → ℝ := fun j ℓ ↦ gllCellMoment 1 2 ℓ.1 (Udata j)
  have hKn : ∀ j k, cellParamNodal 1 2 Kedge Kmom j k = 2 :=
    cellParamNodal_const_gll one_ne_zero (by decide : 2 ≤ 2) 2
  have hA0n : ∀ j k, cellParamNodal 1 2 A0edge A0mom j k = 1 :=
    cellParamNodal_const_gll one_ne_zero (by decide : 2 ≤ 2) 1
  have hpar1 : ∀ j : ℤ, j % 2 = 0 → ¬ (j - 1) % 2 = 0 := fun _ h ↦ by omega
  have hpar2 : ∀ j : ℤ, ¬ j % 2 = 0 → (j - 1) % 2 = 0 := fun _ h ↦ by omega
  have hpData_rec : ∀ j k, cellParamNodal 1 2 pExtEdge pExtMom j k = pData j k := fun j k ↦ by
    rw [cellParamNodal_def]
    have hpL : pExtEdge (j - 1) = pData j 0 := by
      by_cases hj : j % 2 = 0
      · simp only [pExtEdge, pData, pNodal, hj, hpar1 j hj, ↓reduceIte]; rfl
      · simp only [pExtEdge, pData, hj, hpar2 j hj, ↓reduceIte]; rfl
    have hpR : pExtEdge j = pData j (Fin.last 2) := by
      by_cases hj : j % 2 = 0 <;> simp only [pExtEdge, pData, pNodal, hj, ↓reduceIte] <;> rfl
    rw [hpL, hpR]
    exact cellMomentReconstruct_gllCellMoment_node one_ne_zero j (by decide) (pData j) k
  have hUcont : ∀ j, Udata (j - 1) (Fin.last 2) = Udata j 0 := fun j ↦ by
    by_cases hj : j % 2 = 0
    · simp only [Udata, Ucell, hj, hpar1 j hj, ↓reduceIte]; rfl
    · simp only [Udata, Ucell, hj, hpar2 j hj, ↓reduceIte]; rfl
  have hUpos : ∀ j k, 0 < Udata j k 0 := fun j k ↦ by
    by_cases hj : j % 2 = 0 <;> simp only [Udata, Ucell, hj, ↓reduceIte] <;>
      (fin_cases k <;> simp [hAsup_pos])
  have hUQ : ∀ j k, Udata j k 1 = 1 := fun j k ↦ by
    by_cases hj : j % 2 = 0 <;> simp only [Udata, Ucell, hj, ↓reduceIte] <;> (fin_cases k <;> rfl)
  have hE_sup := (digamma_eq_zero_iff_equilibriumEnergy tl 1 (65 / 32) 2 1 0 A_sup).mp hdig_sup
  have hE_sonic : equilibriumVarsOfCons tl 2 1 (49 / 32) ![1, 1] 1 = 65 / 32 := by
    rw [equilibriumVarsOfCons_one, arteryTubeLaw_transmuralPressure, arteryTubeLaw_ρ]; norm_num
  have hUE : ∀ j k, equilibriumVarsOfCons tl (cellParamNodal 1 2 Kedge Kmom j k)
      (cellParamNodal 1 2 A0edge A0mom j k) (cellParamNodal 1 2 pExtEdge pExtMom j k)
      (Udata j k) 1 = 65 / 32 := fun j k ↦ by
    rw [hKn, hA0n, hpData_rec]
    by_cases hj : j % 2 = 0 <;> simp only [pData, pNodal, Udata, Ucell, hj, ↓reduceIte] <;>
      (fin_cases k <;> first | exact hE_sup | exact hE_sonic)
  have hcons0 : ∀ k, cellConsNodal 1 2 Vedge Umom 0 k = Ucell k := fun k ↦ by
    simpa only [Udata, Int.zero_emod, ↓reduceIte] using cellConsNodal_of_gllInitialData
      one_ne_zero (by decide) (Udata := Udata) (Vedge := Vedge) (Umom := Umom) 0
      (consToPrim_def _) (consToPrim_def _) (fun _ ↦ rfl) (hUcont 0)
      (hUpos (0 - 1) (Fin.last 2)) (hUpos 0 (Fin.last 2)) k
  have href0 : cellLocalRefState tl .subcritical 1 2 Kedge A0edge pExtEdge Kmom A0mom pExtMom
      Vedge Umom 0 = some ![ ![4, 1], ![4, 1], ![1, 1] ] := by
    rw [cellLocalRefState_def]
    have hQ0 : (fun k ↦ cellEquilNodal tl 1 2 Kedge A0edge pExtEdge Kmom A0mom pExtMom
        Vedge Umom 0 k 0) = fun _ ↦ 1 := funext fun k ↦ by
      rw [cellEquilNodal_zero, hcons0]; fin_cases k <;> rfl
    have hE0 : (fun k ↦ cellEquilNodal tl 1 2 Kedge A0edge pExtEdge Kmom A0mom pExtMom
        Vedge Umom 0 k 1) = fun _ ↦ 65 / 32 := funext fun k ↦ by
      rw [cellEquilNodal_one, hcons0]; simpa only [Udata, Int.zero_emod, ↓reduceIte] using hUE 0 k
    have hp0 : cellParamNodal 1 2 pExtEdge pExtMom 0 = pNodal := funext fun k ↦ by
      simpa only [pData, Int.zero_emod, ↓reduceIte] using hpData_rec 0 k
    rw [hQ0, hE0, funext (hKn 0), funext (hA0n 0), hp0]
    have hdig_s := (digamma_eq_zero_iff_equilibriumEnergy tl 1 (65 / 32) 2 1 (49 / 32) 1).mpr
      hE_sonic
    have hfind : findRefIndex tl (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 65 / 32)
        (fun _ ↦ 2) (fun _ ↦ 1) pNodal = some 0 :=
      findRefIndex_eq_some_zero_of_admissible tl ((isAdmissibleRefIndex_iff ..).mpr fun k ↦ by
        rw [hasEquilibriumRoot_def]; fin_cases k
        · exact ⟨4, by norm_num, hroot4⟩
        · exact ⟨4, by norm_num, hroot4⟩
        · exact ⟨1, one_pos, hdig_s⟩)
    rw [localRefState_of_findRefIndex_some tl .subcritical hfind]
    have hs0 := solveEquilibriumArea_subcritical_eq_of_steady tl (by norm_num) one_pos
      (by norm_num) hroot4 (Or.inr (by rw [hcrit]; norm_num))
    have hs2 := solveEquilibriumArea_subcritical_eq_of_steady tl (by norm_num) one_pos one_pos
      hdig_s (Or.inr (by rw [hcrit]))
    congr 1; ext k i; fin_cases k <;> fin_cases i <;> simp [pNodal, hs0, hs2]
  have hpDeriv0 : ∀ k : Fin 3, cellParamDerivNodal 1 2 pExtEdge pExtMom 0 k =
      (![-49 / 32, 49 / 32, 147 / 32] : Fin 3 → ℝ) k := fun k ↦ by
    rw [cellParamDerivNodal_def]
    have hpoly : cellMomentReconstruct 1 0 2 (pExtEdge (0 - 1)) (pExtEdge 0) (pExtMom 0) =
        fun x : ℝ ↦ (49 / 32 : ℝ) * (2 * x ^ 2 + x) := by
      ext x
      rw [show pExtEdge (0 - 1) = pNodal 0 by simp [pExtEdge, pNodal],
        show pExtEdge 0 = pNodal (Fin.last 2) by simp [pExtEdge, pNodal],
        show pExtMom 0 = fun ℓ ↦ gllCellMoment 1 2 ℓ.1 pNodal by ext ℓ; simp [pExtMom, pData],
        cellMomentReconstruct_gllCellMoment_eq_cellGLLReconstruct one_ne_zero 0 (by decide)
          pNodal x, cellGLLReconstruct_def, symmGLLReconstruct_def, cellCenter_zero, sub_zero,
        div_one, symmGLLBasis_two_eq_gllLagrange3, Fin.sum_univ_three]
      simp only [Fin.isValue, gllLagrange3_zero, gllLagrange3_one, gllLagrange3_two, pNodal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, smul_eq_mul, mul_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_one]; ring
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (49 / 32 : ℝ) * (2 * t ^ 2 + t))
        ((49 / 32 : ℝ) * (4 * x + 1)) x := fun x ↦
      ((((hasDerivAt_pow 2 x).const_mul 2).add (hasDerivAt_id x)).congr_deriv
        (by ring)).const_mul (49 / 32)
    rw [hpoly, (hd _).deriv, cellGLLNode_def, cellCenter_zero, zero_add, one_mul]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      symmGLLNode_two_zero, symmGLLNode_two_one, symmGLLNode_two_two] <;> norm_num
  have hmom_lt : momentRHS tl .subcritical 1 2 Kedge A0edge pExtEdge Kmom A0mom pExtMom
      Vedge Umom 0 ⟨0, by decide⟩ 1 < 0 := by
    rw [momentRHS_def, href0, discreteMomentSourceRHS_some]
    simp only [momentNormConst_zero, div_one, one_smul, monomialBasis_apply,
      pow_zero, monomialBasisDeriv_zero, zero_smul, cellGLLQuad_zero_local, add_zero, hKn, hA0n]
    have hV0 : primToCons (Vedge 0) = ![1, 1] := by
      simpa only [Vedge, show Udata 0 (Fin.last 2) = ![1, 1] by simp [Udata, Ucell]] using
        primToCons_consToPrim (hUpos 0 (Fin.last 2))
    have hVm1 : primToCons (Vedge (0 - 1)) = ![A_sup, 1] := by
      have h1l : Udata (0 - 1) (Fin.last 2) = ![A_sup, 1] := by rw [hUcont 0]; simp [Udata, Ucell]
      simpa only [Vedge, h1l] using primToCons_consToPrim (hUpos (0 - 1) (Fin.last 2))
    have hKd : ∀ k, cellParamDerivNodal 1 2 Kedge Kmom 0 k = 0 :=
      cellParamDerivNodal_const_gll one_ne_zero (by decide : 2 ≤ 2) 2 0
    have hA0d : ∀ k, cellParamDerivNodal 1 2 A0edge A0mom 0 k = 0 :=
      cellParamDerivNodal_const_gll one_ne_zero (by decide : 2 ≤ 2) 1 0
    obtain ⟨hw0, hw1, hw2⟩ := symmGLLWeight_two_eq
    rw [hV0, hVm1, Pi.sub_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, cellGLLQuad_def,
      Finset.sum_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cellGLLWeight_def,
      one_mul, hw0, hw1, hw2, hKd, hA0d, hpDeriv0, hcons0, sourceTerm_one, tl, arteryTubeLaw_ρ,
      Kedge, A0edge, mul_zero, zero_add, div_one, Ucell, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    set s : ℝ := Real.sqrt A_sup
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hAsup_pos
    have hs_sq : s ^ 2 = A_sup := Real.sq_sqrt hAsup_pos.le
    have hs_lt : s < 7 / 10 := by
      rw [show s = Real.sqrt A_sup from rfl, Real.sqrt_lt' (by norm_num)]; linarith
    have hinv_Asup : 1 / A_sup = (129 / 16 : ℝ) * s ^ 2 - 4 * s ^ 3 := by
      rw [digamma_def, arteryTubeLaw_transmuralPressure, arteryTubeLaw_ρ, div_one, div_one,
        zero_div, add_zero] at hdig_sup
      have h1 : 1 / A_sup ^ 2 = 129 / 16 - 4 * s := by
        rw [show (1 : ℝ) ^ 2 / (2 * A_sup ^ 2) = (1 / A_sup ^ 2) / 2 by ring] at hdig_sup
        change _ + 2 * (s - 1) - 65 / 32 = 0 at hdig_sup; linarith
      calc 1 / A_sup = (1 / A_sup ^ 2) * A_sup := by have hne := hAsup_pos.ne'; field_simp
        _ = (129 / 16 : ℝ) * s ^ 2 - 4 * s ^ 3 := by rw [h1, ← hs_sq]; ring
    have hF_sup : conservativeFlux (arteryTubeLaw 1 one_pos) 2 1 ![A_sup, 1] 1 =
        (129 / 16 : ℝ) * s ^ 2 - (10 / 3 : ℝ) * s ^ 3 := by
      rw [conservativeFlux_one, arteryTubeLaw_transmuralFluxPotential, arteryTubeLaw_ρ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, div_one, mul_one]
      rw [hinv_Asup, show A_sup ^ (3 / 2 : ℝ) = s ^ 3 by
        rw [← hs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; norm_num]; ring
    have hF_4 : conservativeFlux (arteryTubeLaw 1 one_pos) 2 1 ![4, 1] 1 = 67 / 12 := by
      rw [conservativeFlux_one, arteryTubeLaw_transmuralFluxPotential, arteryTubeLaw_ρ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, div_one, mul_one]
      rw [show (4 : ℝ) ^ (3 / 2 : ℝ) = 8 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num]; norm_num
    rw [show (![ ![4, 1], ![4, 1], ![1, 1] ] : Fin 3 → Fin 2 → ℝ) (Fin.last 2) = ![1, 1] from rfl,
      hF_4, hF_sup, ← hs_sq]
    have hstep : 0 < (7 / 10 - s) *
        ((467 / 64 * (7 / 10) - 49 / 30) + s * (467 / 64 - 7 / 3 - 10 / 3 * s)) :=
      mul_pos (by linarith) (by nlinarith)
    linarith
  refine ⟨A_sup, pExtEdge, pExtMom, Udata, Vedge, Umom, hAsup_pos, hAsup_lt49,
    fun j k ↦ by rw [hKn]; norm_num, fun j k ↦ by rw [hA0n]; norm_num,
    hUpos, hUQ, hUE, fun _ _ ↦ rfl, fun _ ↦ rfl, hUcont, href0, hmom_lt, fun hzero ↦ ?_⟩
  have h1 := congr_fun (congr_fun (congr_fun (congr_arg Prod.fst hzero) 0) ⟨0, by decide⟩) 1
  simp only [hybridSchemeRHS_fst, Prod.fst_zero, Pi.zero_apply] at h1; linarith

/-! ### 3.3 Mixed-Branch Selection Breaks Exact Conservation -/

/-- Strict momentum-flux inequality between supercritical and subcritical roots: for any tube law
with `n ≠ -1`, positive `(K, A₀)`, and nonzero discharge `Q`, if `0 < A_sup < A* < A_sub` are
distinct roots of the same equilibrium equation `digamma(A) = 0`, then the conservative momentum
flux at `A_sup` is strictly less than at `A_sub`. -/
theorem conservativeFlux_one_strict_lt_of_super_sub (tl : TubeLaw) (hn : tl.n ≠ -1)
    {Q E K A₀ pExt A_sup A_sub : ℝ} (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0)
    (hAsup_pos : 0 < A_sup) (hAsup_lt : A_sup < criticalArea tl Q K A₀)
    (hAsub_gt : criticalArea tl Q K A₀ < A_sub)
    (hdig_sup : digamma tl Q E K A₀ pExt A_sup = 0)
    (hdig_sub : digamma tl Q E K A₀ pExt A_sub = 0) :
    conservativeFlux tl K A₀ ![A_sup, Q] 1 < conservativeFlux tl K A₀ ![A_sub, Q] 1 := by
  set Astar := criticalArea tl Q K A₀
  have hAstar_pos : 0 < Astar := criticalArea_pos tl hK hA₀ hQ
  let h : ℝ → ℝ := fun A ↦
    conservativeFlux tl K A₀ ![A, Q] 1 - Astar * digamma tl Q E K A₀ pExt A
  have hh_deriv : ∀ A : ℝ, 0 < A →
      HasDerivAt h ((A - Astar) * digammaDeriv tl Q K A₀ A) A := fun A hA ↦ by
    have hF := hasDerivAt_conservativeFlux_one_area tl (K := K) (Q := Q) hA₀ hA hn
    have hD := (hasDerivAt_digamma tl (Q := Q) (E := E) (K := K) (pExt := pExt) hA₀ hA).const_mul
      Astar
    convert hF.sub hD using 1
    rw [fluxJacobian_10, digammaDeriv_eq_waveSpeedSq_sub tl hA₀ hA]
    have hAne := hA.ne'; field_simp; ring
  have hh_cont : ContinuousOn h (Set.Ioi 0) :=
    fun A hA ↦ (hh_deriv A hA).continuousAt.continuousWithinAt
  have hmono_left : StrictMonoOn h (Set.Ioc 0 Astar) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 Astar) (hh_cont.mono fun _ hA ↦ hA.1) fun A hA ↦ by
      rw [interior_Ioc] at hA; rw [(hh_deriv A hA.1).deriv]
      exact mul_pos_of_neg_of_neg (by linarith [hA.2])
        ((digammaDeriv_neg_iff_lt_criticalArea tl hK hA₀ hQ hA.1).mpr hA.2)
  have hmono_right : StrictMonoOn h (Set.Ici Astar) :=
    strictMonoOn_of_deriv_pos (convex_Ici Astar)
      (hh_cont.mono fun _ hA ↦ lt_of_lt_of_le hAstar_pos hA) fun A hA ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hA; have hA_pos := lt_trans hAstar_pos hA
      rw [(hh_deriv A hA_pos).deriv]
      exact mul_pos (by linarith)
        ((digammaDeriv_pos_iff_criticalArea_lt tl hK hA₀ hQ hA_pos).mpr hA)
  simpa only [h, hdig_sup, hdig_sub, mul_zero, sub_zero] using lt_trans
    (hmono_left ⟨hAsup_pos, hAsup_lt.le⟩ ⟨hAstar_pos, le_rfl⟩ hAsup_lt)
    (hmono_right le_rfl hAsub_gt.le hAsub_gt)

/-- Counterexample showing that exact conservation under constant parameters requires
node-independent branch selection: for constant arterial parameters (`K = 2`, `A₀ = 1`,
`pExt = 0`, `Q = 1`, `E = 65/32`), any mixed-branch reference state placing the supercritical
root at the left endpoint and the subcritical root `A = 4` at the right endpoint produces a
strictly positive zeroth-moment momentum source term `discreteMomentSourceRHS ... 1 > 0`. -/
theorem erratum_proposition2_mixed_branch_counterexample :
    let tl := arteryTubeLaw 1 one_pos
    ∃ A_sup ∈ Set.Ioo (0 : ℝ) 1,
      digamma tl 1 (65 / 32) 2 1 0 A_sup = 0 ∧ digamma tl 1 (65 / 32) 2 1 0 4 = 0 ∧
      ∀ {dx : ℝ}, 0 < dx → ∀ {r : ℕ}, 2 ≤ r →
        (∃ UhatMixed : Fin (r + 1) → Fin 2 → ℝ,
          UhatMixed 0 = ![A_sup, 1] ∧ UhatMixed (Fin.last r) = ![4, 1] ∧
          ∀ k, 0 < UhatMixed k 0 ∧ UhatMixed k 1 = 1 ∧
            digamma tl 1 (65 / 32) 2 1 0 (UhatMixed k 0) = 0) ∧
        ∀ (Uvals UhatMixed : Fin (r + 1) → Fin 2 → ℝ),
          UhatMixed 0 = ![A_sup, 1] → UhatMixed (Fin.last r) = ![4, 1] →
          0 < discreteMomentSourceRHS tl dx r 0 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0)
              (fun _ ↦ 0) (fun _ ↦ 0) Uvals (some UhatMixed) 1 ∧
            discreteMomentSourceRHS tl dx r 0 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0)
              (fun _ ↦ 0) (fun _ ↦ 0) Uvals (some UhatMixed) ≠ 0 := by
  dsimp only; set tl := arteryTubeLaw 1 one_pos
  obtain ⟨hcrit, hroot4, _, A_sup, ⟨hAsup_pos, hAsup_lt1⟩, hdig_sup, _, _⟩ :=
    artery_two_distinct_roots_example
  refine ⟨A_sup, ⟨hAsup_pos, hAsup_lt1⟩, hdig_sup, hroot4, fun {dx} hdx {r} hr ↦ ?_⟩
  have hlast_ne : Fin.last r ≠ 0 := fun h ↦ by
    have hv := congr_arg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at hv; omega
  refine ⟨⟨fun k ↦ if k = 0 then ![A_sup, 1] else ![4, 1], by simp, by simp [hlast_ne],
    fun k ↦ by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
        exact ⟨hAsup_pos, hdig_sup⟩
      · simp only [hk, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
        exact ⟨by norm_num, hroot4⟩⟩, fun Uvals UhatMixed h0 hlast ↦ ?_⟩
  have hflux_lt := conservativeFlux_one_strict_lt_of_super_sub tl
    (arteryTubeLaw_n_ne_neg_one 1 one_pos) (by norm_num) one_pos one_ne_zero hAsup_pos
    (by rw [hcrit]; exact hAsup_lt1) (by rw [hcrit]; norm_num) hdig_sup hroot4
  have hpos : 0 < discreteMomentSourceRHS tl dx r 0 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) Uvals (some UhatMixed) 1 := by
    rw [discreteMomentSourceRHS_some, h0, hlast]
    simp only [momentNormConst_zero, monomialBasis_apply, pow_zero, one_smul,
      monomialBasisDeriv_zero, zero_smul, sourceTerm_zero_of_const_params, sub_self,
      cellGLLQuad_zero_local, smul_zero, add_zero, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact mul_pos (one_div_pos.mpr hdx) (sub_pos.mpr hflux_lt)
  exact ⟨hpos, fun hz ↦ by have h1 := congr_fun hz 1; simp only [Pi.zero_apply] at h1; linarith⟩

end Papers.arxiv_2404_18124
end
end
