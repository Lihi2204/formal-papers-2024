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

public import Papers.arxiv_2404_18124.BloodFlowPDE
public import Papers.arxiv_2404_18124.MomentSpace
public import Papers.arxiv_2404_18124.LocalSteadyState
public import Papers.arxiv_2404_18124.PointValueUpdate
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arbitrarily High-Order Well-Balanced Hybrid Scheme, Propositions 1–2, and SSP-RK3

This module formalizes the continuous moment source reformulation, discrete Gauss–Lobatto
quadrature source discretization, coupled semi-discrete hybrid finite element–finite volume
scheme (Algorithm 2), forward Euler and three-stage SSP-RK3 time integration, the well-balanced
property (Proposition 1), and the exact conservation property for spatially constant vessel
parameters (Proposition 2) of Liu & Barsukow (arXiv:2404.18124).

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2404_18124

open NumericalAnalysis PaperLib.NumericalAnalysis.ActiveFlux NumericalAnalysis.FiniteVolume

/-! ## Private Helpers -/

private theorem cellGLLQuad_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (r : ℕ) : cellGLLQuad dx r (fun _ ↦ (0 : E)) = 0 := by simp [cellGLLQuad_def]

private theorem fin2_eta (u : Fin 2 → ℝ) : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl

private theorem shuOsherRK3_stages_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (u₀ : V) :
    let S := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀
    S 1 = u₀ + dt • L u₀ ∧
    S 2 = u₀ + dt • ((1 / 4 : ℝ) • L u₀ + (1 / 4 : ℝ) • L (S 1)) ∧
    S 3 = u₀ + dt • ((1 / 6 : ℝ) • L u₀ + (1 / 6 : ℝ) • L (S 1) + (2 / 3 : ℝ) • L (S 2)) := by
  have hs := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u₀)
  refine ⟨?_, ?_, ?_⟩
  · have h := (hs 1).symm; rw [Fin.sum_univ_three] at h
    simpa [shuOsherRK3Tableau_matrix_one_zero, shuOsherStages_zero,
      shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2)] using h
  · have h := (hs 2).symm; rw [Fin.sum_univ_three] at h
    simpa [shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), shuOsherStages_zero] using h
  · rw [shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
      shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
      shuOsherRK3Tableau_weights_two]

private theorem shuOsherRK3_stages_preserve {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {P : V → Prop} {M : V → W} {L : V → V}
    (hP_add : ∀ {u v}, P u → P v → P (u + v)) (hP_smul : ∀ (c : ℝ) {u}, P u → P (c • u))
    (hM_add : ∀ u v, M (u + v) = M u + M v) (hM_smul : ∀ (c : ℝ) u, M (c • u) = c • M u)
    (hPL : ∀ u, P u → P (L u)) (hML : ∀ u, P u → M (L u) = 0) (dt : ℝ) {u₀ : V} (hu₀ : P u₀) :
    ∀ i ≤ 3, P (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ i) ∧
      M (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ i) = M u₀ := by
  obtain ⟨hs1, hs2, hs3⟩ := shuOsherRK3_stages_eq L dt u₀
  set S := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀
  have h1 : P (S 1) ∧ M (S 1) = M u₀ := by
    rw [hs1]; exact ⟨hP_add hu₀ (hP_smul dt (hPL u₀ hu₀)),
      by rw [hM_add, hM_smul, hML u₀ hu₀, smul_zero, add_zero]⟩
  have h2 : P (S 2) ∧ M (S 2) = M u₀ := by
    rw [hs2]; exact ⟨hP_add hu₀ (hP_smul dt (hP_add (hP_smul _ (hPL u₀ hu₀))
      (hP_smul _ (hPL _ h1.1)))),
      by rw [hM_add, hM_smul, hM_add, hM_smul, hM_smul, hML u₀ hu₀, hML _ h1.1]; simp⟩
  have h3 : P (S 3) ∧ M (S 3) = M u₀ := by
    rw [hs3]; exact ⟨hP_add hu₀ (hP_smul dt (hP_add (hP_add (hP_smul _ (hPL u₀ hu₀))
      (hP_smul _ (hPL _ h1.1))) (hP_smul _ (hPL _ h2.1)))),
      by rw [hM_add, hM_smul, hM_add, hM_add, hM_smul, hM_smul, hM_smul,
        hML u₀ hu₀, hML _ h1.1, hML _ h2.1]; simp⟩
  intro i hi; interval_cases i
  · exact ⟨by simpa [S, shuOsherStages_zero] using hu₀, by simp [S, shuOsherStages_zero]⟩
  · exact h1
  · exact h2
  · exact h3

/-! ## 1. Continuous Moment Source Reformulation -/

/-- Derivative $b'_\ell(x)$ of the monomial moment test function $b_\ell(x) = x^\ell$. -/
def monomialBasisDeriv (ℓ : ℕ) (x : ℝ) : ℝ := if ℓ = 0 then 0 else (ℓ : ℝ) * x ^ (ℓ - 1)
theorem monomialBasisDeriv_def (ℓ : ℕ) (x : ℝ) :
    monomialBasisDeriv ℓ x = if ℓ = 0 then 0 else (ℓ : ℝ) * x ^ (ℓ - 1) := by rfl
@[simp, grind =] theorem monomialBasisDeriv_zero (x : ℝ) : monomialBasisDeriv 0 x = 0 := by
  simp [monomialBasisDeriv_def]
@[simp, grind =] theorem monomialBasisDeriv_succ (ℓ : ℕ) (x : ℝ) :
    monomialBasisDeriv (ℓ + 1) x = ((ℓ + 1 : ℕ) : ℝ) * x ^ ℓ := by simp [monomialBasisDeriv_def]
/-- Exact derivative of `monomialBasis ℓ` on `ℝ`. -/
theorem hasDerivAt_monomialBasis (ℓ : ℕ) (x : ℝ) :
    HasDerivAt (monomialBasis ℓ) (monomialBasisDeriv ℓ x) x := by
  rw [show monomialBasis ℓ = fun y : ℝ ↦ y ^ ℓ from funext (monomialBasis_apply ℓ)]
  cases ℓ with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ n => simpa using hasDerivAt_pow (n + 1) x
/-- Continuity of `monomialBasisDeriv ℓ` on `ℝ`. -/
theorem continuous_monomialBasisDeriv (ℓ : ℕ) : Continuous (monomialBasisDeriv ℓ) := by
  cases ℓ with
  | zero => exact (funext monomialBasisDeriv_zero : monomialBasisDeriv 0 = fun _ ↦ 0) ▸
      continuous_const
  | succ n => exact (funext (monomialBasisDeriv_succ n) : monomialBasisDeriv (n + 1) =
      fun x : ℝ ↦ ((n + 1 : ℕ) : ℝ) * x ^ n) ▸ continuous_const.mul (continuous_pow n)

/-- Continuous bulk flux moment term $C_\ell \int_{K_j} b'_\ell(x - x_j) \bm F(x)\,{\rm d}x$. -/
def continuousFluxBulk (dx : ℝ) (j : ℤ) (ℓ : ℕ) (F : ℝ → Fin 2 → ℝ) : Fin 2 → ℝ :=
  momentNormConst dx ℓ • ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
    monomialBasisDeriv ℓ (x - cellCenter dx j) • F x
theorem continuousFluxBulk_def (dx : ℝ) (j : ℤ) (ℓ : ℕ) (F : ℝ → Fin 2 → ℝ) :
    continuousFluxBulk dx j ℓ F = momentNormConst dx ℓ •
      ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
        monomialBasisDeriv ℓ (x - cellCenter dx j) • F x := by rfl

/-- Continuous bulk source moment term $C_\ell \int_{K_j} b_\ell(x - x_j) \bm S(x)\,{\rm d}x$. -/
def continuousSourceBulk (dx : ℝ) (j : ℤ) (ℓ : ℕ) (S : ℝ → Fin 2 → ℝ) : Fin 2 → ℝ :=
  momentNormConst dx ℓ • ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
    monomialBasis ℓ (x - cellCenter dx j) • S x
theorem continuousSourceBulk_def (dx : ℝ) (j : ℤ) (ℓ : ℕ) (S : ℝ → Fin 2 → ℝ) :
    continuousSourceBulk dx j ℓ S = momentNormConst dx ℓ •
      ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
        monomialBasis ℓ (x - cellCenter dx j) • S x := by rfl
theorem continuousSourceBulk_eq_cellMoment (dx : ℝ) (j : ℤ) (ℓ : ℕ) (S : ℝ → Fin 2 → ℝ) :
    continuousSourceBulk dx j ℓ S = cellMoment dx j monomialBasis (momentNormConst dx) ℓ S := by
  rw [continuousSourceBulk_def, cellMoment_def]

/-- **Continuous moment source reformulation**: for any reference steady-state flux/source pair
$(\widehat{\bm F}, \widehat{\bm S})$ with $\partial_x \widehat{\bm F} = \widehat{\bm S}$ on cell
$K_j$, the combined bulk term admits the exact integration-by-parts splitting. -/
theorem continuous_moment_source_reformulation (dx : ℝ) (j : ℤ) (ℓ : ℕ)
    {F S Fhat Shat : ℝ → Fin 2 → ℝ}
    (hF : IntervalIntegrable (fun x ↦ monomialBasisDeriv ℓ (x - cellCenter dx j) • F x)
      MeasureTheory.volume (cellLeftEdge dx j) (cellRightEdge dx j))
    (hS : IntervalIntegrable (fun x ↦ monomialBasis ℓ (x - cellCenter dx j) • S x)
      MeasureTheory.volume (cellLeftEdge dx j) (cellRightEdge dx j))
    (hShat : IntervalIntegrable Shat MeasureTheory.volume
      (cellLeftEdge dx j) (cellRightEdge dx j))
    (hFhat : ∀ i : Fin 2, ∀ x ∈ Set.uIcc (cellLeftEdge dx j) (cellRightEdge dx j),
      HasDerivAt (fun t ↦ Fhat t i) (Shat x i) x) :
    continuousFluxBulk dx j ℓ F + continuousSourceBulk dx j ℓ S =
      momentNormConst dx ℓ • (monomialBasis ℓ (dx / 2) • Fhat (cellRightEdge dx j) -
          monomialBasis ℓ (-dx / 2) • Fhat (cellLeftEdge dx j)) +
      continuousFluxBulk dx j ℓ (fun x ↦ F x - Fhat x) +
      continuousSourceBulk dx j ℓ (fun x ↦ S x - Shat x) := by
  have hb_cont : Continuous (fun x : ℝ ↦ monomialBasis ℓ (x - cellCenter dx j)) := by
    simp_rw [monomialBasis_apply]
    exact (continuous_pow ℓ).comp (continuous_id.sub continuous_const)
  have hFhat_int : IntervalIntegrable
      (fun x ↦ monomialBasisDeriv ℓ (x - cellCenter dx j) • Fhat x)
      MeasureTheory.volume (cellLeftEdge dx j) (cellRightEdge dx j) :=
    (((continuous_monomialBasisDeriv ℓ).comp
      (continuous_id.sub continuous_const)).continuousOn.smul (continuousOn_pi.mpr fun i x hx ↦
        (hFhat i x hx).continuousAt.continuousWithinAt)).intervalIntegrable
  have hShat_int : IntervalIntegrable (fun x ↦ monomialBasis ℓ (x - cellCenter dx j) • Shat x)
      MeasureTheory.volume (cellLeftEdge dx j) (cellRightEdge dx j) :=
    hShat.continuousOn_smul hb_cont.continuousOn
  have hFsub : continuousFluxBulk dx j ℓ (fun x ↦ F x - Fhat x) =
      continuousFluxBulk dx j ℓ F - continuousFluxBulk dx j ℓ Fhat := by
    simp only [continuousFluxBulk_def, smul_sub]
    rw [intervalIntegral.integral_sub hF hFhat_int, smul_sub]
  have hSsub : continuousSourceBulk dx j ℓ (fun x ↦ S x - Shat x) =
      continuousSourceBulk dx j ℓ S - continuousSourceBulk dx j ℓ Shat := by
    simp only [continuousSourceBulk_def, smul_sub]
    rw [intervalIntegral.integral_sub hS hShat_int, smul_sub]
  have hibp : continuousSourceBulk dx j ℓ Shat =
      momentNormConst dx ℓ • (monomialBasis ℓ (dx / 2) • Fhat (cellRightEdge dx j) -
          monomialBasis ℓ (-dx / 2) • Fhat (cellLeftEdge dx j)) -
      continuousFluxBulk dx j ℓ Fhat := by
    ext i; let hproj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
    have hcm := cellMoment_deriv_eq dx j monomialBasis (momentNormConst dx) ℓ (hFhat i)
      (fun y _ ↦ hasDerivAt_monomialBasis ℓ y)
      ⟨hproj.integrable_comp hShat.1, hproj.integrable_comp hShat.2⟩
      ((continuous_monomialBasisDeriv ℓ).intervalIntegrable _ _)
    rw [cellMoment_def] at hcm; simp only [smul_eq_mul] at hcm
    have hpiS := (hproj.intervalIntegral_comp_comm hShat_int).symm
    have hpiF := (hproj.intervalIntegral_comp_comm hFhat_int).symm
    simp only [hproj, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at hpiS hpiF
    simp only [continuousSourceBulk_def, continuousFluxBulk_def, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hpiS, hpiF]
    rw [show (fun x ↦ monomialBasisDeriv ℓ (x - cellCenter dx j) * Fhat x i) =
      fun x ↦ Fhat x i * monomialBasisDeriv ℓ (x - cellCenter dx j) by ext x; ring, hcm]; ring
  rw [hFsub, hSsub, hibp]; abel

/-! ## 2. Discrete Nodal Evaluation, Quadrature Source Term, and Algorithm 2 -/

section CellNodal
variable (dx : ℝ) (r : ℕ)

/-- Conservative nodal evaluation $\bm U_{j, k}$ at the $k$-th GLL point of cell $K_j$. -/
def cellConsNodal (Vedge : ℤ → Fin 2 → ℝ) (Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ)
    (j : ℤ) (k : Fin (r + 1)) : Fin 2 → ℝ :=
  cellMomentReconstruct dx j r (primToCons (Vedge (j - 1))) (primToCons (Vedge j))
    (Umom j) (cellGLLNode dx j r k)
theorem cellConsNodal_def (Vedge : ℤ → Fin 2 → ℝ) (Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ)
    (j : ℤ) (k : Fin (r + 1)) :
    cellConsNodal dx r Vedge Umom j k = cellMomentReconstruct dx j r
      (primToCons (Vedge (j - 1))) (primToCons (Vedge j)) (Umom j)
      (cellGLLNode dx j r k) := by rfl
/-- Scalar parameter nodal evaluation at the $k$-th GLL point of cell $K_j$. -/
def cellParamNodal (pedge : ℤ → ℝ) (pmom : ℤ → Fin (r - 1) → ℝ)
    (j : ℤ) (k : Fin (r + 1)) : ℝ :=
  cellMomentReconstruct dx j r (pedge (j - 1)) (pedge j) (pmom j) (cellGLLNode dx j r k)
theorem cellParamNodal_def (pedge : ℤ → ℝ) (pmom : ℤ → Fin (r - 1) → ℝ)
    (j : ℤ) (k : Fin (r + 1)) :
    cellParamNodal dx r pedge pmom j k = cellMomentReconstruct dx j r
      (pedge (j - 1)) (pedge j) (pmom j) (cellGLLNode dx j r k) := by rfl
/-- Spatial derivative of the cell parameter polynomial at `cellGLLNode dx j r k`. -/
def cellParamDerivNodal (pedge : ℤ → ℝ) (pmom : ℤ → Fin (r - 1) → ℝ)
    (j : ℤ) (k : Fin (r + 1)) : ℝ :=
  deriv (cellMomentReconstruct dx j r (pedge (j - 1)) (pedge j) (pmom j)) (cellGLLNode dx j r k)
theorem cellParamDerivNodal_def (pedge : ℤ → ℝ) (pmom : ℤ → Fin (r - 1) → ℝ)
    (j : ℤ) (k : Fin (r + 1)) :
    cellParamDerivNodal dx r pedge pmom j k =
      deriv (cellMomentReconstruct dx j r (pedge (j - 1)) (pedge j) (pmom j))
        (cellGLLNode dx j r k) := by rfl
end CellNodal

section CellNodalAPI
variable {dx : ℝ} {r : ℕ}
theorem cellConsNodal_zero (hdx : dx ≠ 0) (hr : 2 ≤ r) (Vedge : ℤ → Fin 2 → ℝ)
    (Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ) (j : ℤ) :
    cellConsNodal dx r Vedge Umom j 0 = primToCons (Vedge (j - 1)) := by
  rw [cellConsNodal_def, cellGLLNode_zero, cellMomentReconstruct_leftEdge hdx j hr]
theorem cellConsNodal_last (hdx : dx ≠ 0) (hr : 2 ≤ r) (Vedge : ℤ → Fin 2 → ℝ)
    (Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ) (j : ℤ) :
    cellConsNodal dx r Vedge Umom j (Fin.last r) = primToCons (Vedge j) := by
  rw [cellConsNodal_def, cellGLLNode_last (by omega : 1 ≤ r),
    cellMomentReconstruct_rightEdge hdx j hr]
theorem cellParamNodal_zero (hdx : dx ≠ 0) (hr : 2 ≤ r) (pedge : ℤ → ℝ)
    (pmom : ℤ → Fin (r - 1) → ℝ) (j : ℤ) :
    cellParamNodal dx r pedge pmom j 0 = pedge (j - 1) := by
  rw [cellParamNodal_def, cellGLLNode_zero, cellMomentReconstruct_leftEdge hdx j hr]
theorem cellParamNodal_last (hdx : dx ≠ 0) (hr : 2 ≤ r) (pedge : ℤ → ℝ)
    (pmom : ℤ → Fin (r - 1) → ℝ) (j : ℤ) :
    cellParamNodal dx r pedge pmom j (Fin.last r) = pedge j := by
  rw [cellParamNodal_def, cellGLLNode_last (by omega : 1 ≤ r),
    cellMomentReconstruct_rightEdge hdx j hr]

/-- Constant parameter data initialized via GLL moments evaluates to `c` at every GLL node. -/
theorem cellParamNodal_const_gll (hdx : dx ≠ 0) (hr : 2 ≤ r) (c : ℝ) (j : ℤ) (k : Fin (r + 1)) :
    cellParamNodal dx r (fun _ ↦ c) (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ c)) j k = c := by
  rw [cellParamNodal_def, cellMomentReconstruct_gllCellMoment_const hdx j hr]
/-- Constant parameter data initialized via parity moments evaluates to `c` at every node. -/
theorem cellParamNodal_const_parity (dx : ℝ) (hr : 2 ≤ r) (c : ℝ) (j : ℤ) (k : Fin (r + 1)) :
    cellParamNodal dx r (fun _ ↦ c) (fun _ ℓ ↦ if Even ℓ.1 then c else 0) j k = c := by
  rw [cellParamNodal_def, cellMomentReconstruct_const dx j hr]
/-- Constant parameter data initialized via GLL moments has vanishing nodal derivative. -/
theorem cellParamDerivNodal_const_gll (hdx : dx ≠ 0) (hr : 2 ≤ r) (c : ℝ) (j : ℤ)
    (k : Fin (r + 1)) :
    cellParamDerivNodal dx r (fun _ ↦ c)
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ c)) j k = 0 := by
  rw [cellParamDerivNodal_def,
    show cellMomentReconstruct dx j r c c (fun ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ c)) =
      fun _ ↦ c from funext fun x ↦ cellMomentReconstruct_gllCellMoment_const hdx j hr c x,
    deriv_const]
/-- Constant parameter data initialized via parity moments has vanishing nodal derivative. -/
theorem cellParamDerivNodal_const_parity (dx : ℝ) (hr : 2 ≤ r) (c : ℝ) (j : ℤ)
    (k : Fin (r + 1)) :
    cellParamDerivNodal dx r (fun _ ↦ c) (fun _ ℓ ↦ if Even ℓ.1 then c else 0) j k = 0 := by
  rw [cellParamDerivNodal_def,
    show cellMomentReconstruct dx j r c c (fun ℓ ↦ if Even ℓ.1 then c else 0) = fun _ ↦ c from
      funext fun x ↦ cellMomentReconstruct_const dx j hr c x, deriv_const]
end CellNodalAPI

section DiscreteSource
variable (tl : TubeLaw) (dx : ℝ) (r ℓ : ℕ) (K A₀ Kx A₀x pExtX : Fin (r + 1) → ℝ)
  (Uvals : Fin (r + 1) → Fin 2 → ℝ)
/-- Discrete Gauss–Lobatto quadrature approximation of $\bm F_j^{(\ell)} + \bm S_j^{(\ell)}$ in
well-balanced (`some Uhat`) or fallback/non-well-balanced (`none`) mode. -/
def discreteMomentSourceRHS (UhatOpt : Option (Fin (r + 1) → Fin 2 → ℝ)) : Fin 2 → ℝ :=
  match UhatOpt with
  | some Uhat =>
    momentNormConst dx ℓ • (monomialBasis ℓ (dx / 2) •
        conservativeFlux tl (K (Fin.last r)) (A₀ (Fin.last r)) (Uhat (Fin.last r)) -
      monomialBasis ℓ (-dx / 2) • conservativeFlux tl (K 0) (A₀ 0) (Uhat 0)) +
    momentNormConst dx ℓ • cellGLLQuad dx r (fun k ↦ monomialBasisDeriv ℓ (dx * symmGLLNode r k) •
      (conservativeFlux tl (K k) (A₀ k) (Uvals k) - conservativeFlux tl (K k) (A₀ k) (Uhat k))) +
    momentNormConst dx ℓ • cellGLLQuad dx r (fun k ↦ monomialBasis ℓ (dx * symmGLLNode r k) •
      (sourceTerm tl (K k) (A₀ k) (Kx k) (A₀x k) (pExtX k) (Uvals k) -
        sourceTerm tl (K k) (A₀ k) (Kx k) (A₀x k) (pExtX k) (Uhat k)))
  | none =>
    momentNormConst dx ℓ • cellGLLQuad dx r (fun k ↦ monomialBasisDeriv ℓ (dx * symmGLLNode r k) •
      conservativeFlux tl (K k) (A₀ k) (Uvals k)) +
    momentNormConst dx ℓ • cellGLLQuad dx r (fun k ↦ monomialBasis ℓ (dx * symmGLLNode r k) •
      sourceTerm tl (K k) (A₀ k) (Kx k) (A₀x k) (pExtX k) (Uvals k))
theorem discreteMomentSourceRHS_some (Uhat : Fin (r + 1) → Fin 2 → ℝ) :
    discreteMomentSourceRHS tl dx r ℓ K A₀ Kx A₀x pExtX Uvals (some Uhat) =
    momentNormConst dx ℓ • (monomialBasis ℓ (dx / 2) •
        conservativeFlux tl (K (Fin.last r)) (A₀ (Fin.last r)) (Uhat (Fin.last r)) -
      monomialBasis ℓ (-dx / 2) • conservativeFlux tl (K 0) (A₀ 0) (Uhat 0)) +
    momentNormConst dx ℓ • cellGLLQuad dx r (fun k ↦ monomialBasisDeriv ℓ (dx * symmGLLNode r k) •
      (conservativeFlux tl (K k) (A₀ k) (Uvals k) - conservativeFlux tl (K k) (A₀ k) (Uhat k))) +
    momentNormConst dx ℓ • cellGLLQuad dx r (fun k ↦ monomialBasis ℓ (dx * symmGLLNode r k) •
      (sourceTerm tl (K k) (A₀ k) (Kx k) (A₀x k) (pExtX k) (Uvals k) -
        sourceTerm tl (K k) (A₀ k) (Kx k) (A₀x k) (pExtX k) (Uhat k))) := by rfl
theorem discreteMomentSourceRHS_none :
    discreteMomentSourceRHS tl dx r ℓ K A₀ Kx A₀x pExtX Uvals none =
    momentNormConst dx ℓ • cellGLLQuad dx r (fun k ↦ monomialBasisDeriv ℓ (dx * symmGLLNode r k) •
      conservativeFlux tl (K k) (A₀ k) (Uvals k)) +
    momentNormConst dx ℓ • cellGLLQuad dx r (fun k ↦ monomialBasis ℓ (dx * symmGLLNode r k) •
      sourceTerm tl (K k) (A₀ k) (Kx k) (A₀x k) (pExtX k) (Uvals k)) := by rfl
/-- When `Uhat = Uvals`, both quadrature difference integrals vanish identically. -/
theorem discreteMomentSourceRHS_some_self :
    discreteMomentSourceRHS tl dx r ℓ K A₀ Kx A₀x pExtX Uvals (some Uvals) =
      momentNormConst dx ℓ • (monomialBasis ℓ (dx / 2) •
          conservativeFlux tl (K (Fin.last r)) (A₀ (Fin.last r)) (Uvals (Fin.last r)) -
        monomialBasis ℓ (-dx / 2) • conservativeFlux tl (K 0) (A₀ 0) (Uvals 0)) := by
  simp [discreteMomentSourceRHS_some, cellGLLQuad_zero]
end DiscreteSource

section CoupledScheme
variable (tl : TubeLaw) (branch : FlowBranch) (dx : ℝ) (r : ℕ)
  (Kedge A0edge pExtEdge : ℤ → ℝ) (Kmom A0mom pExtMom : ℤ → Fin (r - 1) → ℝ)
section NodalCoupled
variable (Vedge : ℤ → Fin 2 → ℝ) (Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ)
/-- Equilibrium-variable nodal evaluation $\bm E_{j, k} = (Q_k, E_k)$ at the $k$-th GLL point. -/
def cellEquilNodal (j : ℤ) (k : Fin (r + 1)) : Fin 2 → ℝ :=
  ![cellConsNodal dx r Vedge Umom j k 1,
    equilibriumVarsOfCons tl (cellParamNodal dx r Kedge Kmom j k)
      (cellParamNodal dx r A0edge A0mom j k) (cellParamNodal dx r pExtEdge pExtMom j k)
      (cellConsNodal dx r Vedge Umom j k) 1]
theorem cellEquilNodal_def (j : ℤ) (k : Fin (r + 1)) :
    cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j k =
      ![cellConsNodal dx r Vedge Umom j k 1,
        equilibriumVarsOfCons tl (cellParamNodal dx r Kedge Kmom j k)
          (cellParamNodal dx r A0edge A0mom j k) (cellParamNodal dx r pExtEdge pExtMom j k)
          (cellConsNodal dx r Vedge Umom j k) 1] := by rfl
@[simp, grind =] theorem cellEquilNodal_zero (j : ℤ) (k : Fin (r + 1)) :
    cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j k 0 =
      cellConsNodal dx r Vedge Umom j k 1 := by rfl
@[simp, grind =] theorem cellEquilNodal_one (j : ℤ) (k : Fin (r + 1)) :
    cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j k 1 =
      equilibriumVarsOfCons tl (cellParamNodal dx r Kedge Kmom j k)
        (cellParamNodal dx r A0edge A0mom j k) (cellParamNodal dx r pExtEdge pExtMom j k)
        (cellConsNodal dx r Vedge Umom j k) 1 := by rfl
/-- For positive nodal area, `cellEquilNodal` coincides with `equilibriumVarsOfCons`. -/
theorem cellEquilNodal_eq_equilibriumVarsOfCons (j : ℤ) (k : Fin (r + 1))
    (hA : 0 < cellConsNodal dx r Vedge Umom j k 0) :
    cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j k =
      equilibriumVarsOfCons tl (cellParamNodal dx r Kedge Kmom j k)
        (cellParamNodal dx r A0edge A0mom j k) (cellParamNodal dx r pExtEdge pExtMom j k)
        (cellConsNodal dx r Vedge Umom j k) := by
  ext i; fin_cases i
  · exact (equilibriumVarsOfCons_zero_of_pos tl _ _ _ hA).symm
  · rfl
/-- Local reference steady-state solution $\widehat{\bm U}$ on cell $K_j$ via Algorithm 1. -/
def cellLocalRefState (j : ℤ) : Option (Fin (r + 1) → Fin 2 → ℝ) :=
  localRefState tl branch
    (fun k ↦ cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j k 0)
    (fun k ↦ cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j k 1)
    (cellParamNodal dx r Kedge Kmom j) (cellParamNodal dx r A0edge A0mom j)
    (cellParamNodal dx r pExtEdge pExtMom j)
theorem cellLocalRefState_def (j : ℤ) :
    cellLocalRefState tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j =
      localRefState tl branch
        (fun k ↦ cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j k 0)
        (fun k ↦ cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j k 1)
        (cellParamNodal dx r Kedge Kmom j) (cellParamNodal dx r A0edge A0mom j)
        (cellParamNodal dx r pExtEdge pExtMom j) := by rfl
/-- Well-balanced semi-discrete right-hand side for the $\ell$-th moment $\bm U_j^{(\ell)}$. -/
def momentRHS (j : ℤ) (ℓ : Fin (r - 1)) : Fin 2 → ℝ :=
  discreteMomentSourceRHS tl dx r ℓ.1
    (cellParamNodal dx r Kedge Kmom j) (cellParamNodal dx r A0edge A0mom j)
    (cellParamDerivNodal dx r Kedge Kmom j) (cellParamDerivNodal dx r A0edge A0mom j)
    (cellParamDerivNodal dx r pExtEdge pExtMom j) (cellConsNodal dx r Vedge Umom j)
    (cellLocalRefState tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j) -
  momentNormConst dx ℓ.1 • (monomialBasis ℓ.1 (dx / 2) •
      conservativeFlux tl (Kedge j) (A0edge j) (primToCons (Vedge j)) -
    monomialBasis ℓ.1 (-dx / 2) •
      conservativeFlux tl (Kedge (j - 1)) (A0edge (j - 1)) (primToCons (Vedge (j - 1))))
theorem momentRHS_def (j : ℤ) (ℓ : Fin (r - 1)) :
    momentRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j ℓ =
    discreteMomentSourceRHS tl dx r ℓ.1
      (cellParamNodal dx r Kedge Kmom j) (cellParamNodal dx r A0edge A0mom j)
      (cellParamDerivNodal dx r Kedge Kmom j) (cellParamDerivNodal dx r A0edge A0mom j)
      (cellParamDerivNodal dx r pExtEdge pExtMom j) (cellConsNodal dx r Vedge Umom j)
      (cellLocalRefState tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j) -
    momentNormConst dx ℓ.1 • (monomialBasis ℓ.1 (dx / 2) •
        conservativeFlux tl (Kedge j) (A0edge j) (primToCons (Vedge j)) -
      monomialBasis ℓ.1 (-dx / 2) • conservativeFlux tl (Kedge (j - 1)) (A0edge (j - 1))
        (primToCons (Vedge (j - 1)))) := by rfl
/-- Non-well-balanced semi-discrete moment right-hand side (`UhatOpt = none`). -/
def momentRHSNonWB (j : ℤ) (ℓ : Fin (r - 1)) : Fin 2 → ℝ :=
  discreteMomentSourceRHS tl dx r ℓ.1
    (cellParamNodal dx r Kedge Kmom j) (cellParamNodal dx r A0edge A0mom j)
    (cellParamDerivNodal dx r Kedge Kmom j) (cellParamDerivNodal dx r A0edge A0mom j)
    (cellParamDerivNodal dx r pExtEdge pExtMom j) (cellConsNodal dx r Vedge Umom j) none -
  momentNormConst dx ℓ.1 • (monomialBasis ℓ.1 (dx / 2) •
      conservativeFlux tl (Kedge j) (A0edge j) (primToCons (Vedge j)) -
    monomialBasis ℓ.1 (-dx / 2) •
      conservativeFlux tl (Kedge (j - 1)) (A0edge (j - 1)) (primToCons (Vedge (j - 1))))
theorem momentRHSNonWB_def (j : ℤ) (ℓ : Fin (r - 1)) :
    momentRHSNonWB tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j ℓ =
    discreteMomentSourceRHS tl dx r ℓ.1
      (cellParamNodal dx r Kedge Kmom j) (cellParamNodal dx r A0edge A0mom j)
      (cellParamDerivNodal dx r Kedge Kmom j) (cellParamDerivNodal dx r A0edge A0mom j)
      (cellParamDerivNodal dx r pExtEdge pExtMom j) (cellConsNodal dx r Vedge Umom j) none -
    momentNormConst dx ℓ.1 • (monomialBasis ℓ.1 (dx / 2) •
        conservativeFlux tl (Kedge j) (A0edge j) (primToCons (Vedge j)) -
      monomialBasis ℓ.1 (-dx / 2) • conservativeFlux tl (Kedge (j - 1)) (A0edge (j - 1))
        (primToCons (Vedge (j - 1)))) := by rfl
/-- Well-balanced semi-discrete point-value right-hand side at interface $x_{j+1/2}$. -/
def interfacePointRHS (j : ℤ) : Fin 2 → ℝ :=
  pointValueRHS tl dx r (Kedge j) (A0edge j) (Vedge j 0) (Vedge j 1)
    (cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j)
    (cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom (j + 1))
theorem interfacePointRHS_def (j : ℤ) :
    interfacePointRHS tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j =
      pointValueRHS tl dx r (Kedge j) (A0edge j) (Vedge j 0) (Vedge j 1)
        (cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j)
        (cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
          Vedge Umom (j + 1)) := by rfl
end NodalCoupled

/-- Coupled semi-discrete ODE right-hand side of Algorithm 2 acting on the canonical product
`(Umom, Vedge) : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)`. -/
def hybridSchemeRHS (state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
    (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) :=
  (momentRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom state.2 state.1,
    interfacePointRHS tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom state.2 state.1)
theorem hybridSchemeRHS_def (state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
    hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom state =
      (momentRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom state.2 state.1,
        interfacePointRHS tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
          state.2 state.1) := by rfl
@[simp] theorem hybridSchemeRHS_fst
    (state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
    (hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom state).1 =
      momentRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
        state.2 state.1 := by rfl
@[simp] theorem hybridSchemeRHS_snd
    (state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
    (hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom state).2 =
      interfacePointRHS tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
        state.2 state.1 := by rfl
/-- One forward Euler time step of the coupled hybrid scheme. -/
def hybridForwardEulerStep (dt : ℝ)
    (state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
    (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) :=
  forwardEulerStep
    (hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom) dt state
theorem hybridForwardEulerStep_def (dt : ℝ)
    (state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
    hybridForwardEulerStep tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom dt state =
      forwardEulerStep (hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge
        Kmom A0mom pExtMom) dt state := by rfl
/-- One three-stage third-order SSP-RK3 step (Shu–Osher form) of the coupled hybrid scheme. -/
def hybridSSPRK3Step (dt : ℝ)
    (state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
    (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
    (hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom) dt state 3
theorem hybridSSPRK3Step_def (dt : ℝ)
    (state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)) :
    hybridSSPRK3Step tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom dt state =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (hybridSchemeRHS tl branch dx r Kedge A0edge
        pExtEdge Kmom A0mom pExtMom) dt state 3 := by rfl
end CoupledScheme

/-! ## 3. Proposition 1: Well-Balanced Property -/

/-- Exact nodal recovery for GLL-quadrature initial data: when moments come from $(r + 1)$-point
GLL quadrature and interface values from continuous positive data `Udata`, `cellConsNodal`
recovers `Udata j k` at every GLL node. -/
theorem cellConsNodal_of_gllInitialData {dx : ℝ} (hdx : dx ≠ 0) {r : ℕ} (hr : 2 ≤ r)
    {Udata : ℤ → Fin (r + 1) → Fin 2 → ℝ}
    {Vedge : ℤ → Fin 2 → ℝ} {Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ} (j : ℤ)
    (hVL : Vedge (j - 1) = ![Udata (j - 1) (Fin.last r) 0,
      Udata (j - 1) (Fin.last r) 1 / Udata (j - 1) (Fin.last r) 0])
    (hVR : Vedge j = ![Udata j (Fin.last r) 0, Udata j (Fin.last r) 1 / Udata j (Fin.last r) 0])
    (hUmom : ∀ ℓ : Fin (r - 1), Umom j ℓ = gllCellMoment dx r ℓ.1 (Udata j))
    (hcont : Udata (j - 1) (Fin.last r) = Udata j 0)
    (hAL : 0 < Udata (j - 1) (Fin.last r) 0) (hAR : 0 < Udata j (Fin.last r) 0)
    (k : Fin (r + 1)) : cellConsNodal dx r Vedge Umom j k = Udata j k := by
  rw [cellConsNodal_def, hVL, hVR, ← consToPrim_def, ← consToPrim_def,
    primToCons_consToPrim hAL, primToCons_consToPrim hAR, hcont,
    show Umom j = fun ℓ ↦ gllCellMoment dx r ℓ.1 (Udata j) from funext hUmom]
  exact cellMomentReconstruct_gllCellMoment_node hdx j hr (Udata j) k

section Proposition1
variable (tl : TubeLaw) {dx : ℝ} {r : ℕ}
  {Kedge A0edge pExtEdge : ℤ → ℝ} {Kmom A0mom pExtMom : ℤ → Fin (r - 1) → ℝ}

section CellSteady
variable (hdx : dx ≠ 0) (hr : 2 ≤ r) {Vedge : ℤ → Fin 2 → ℝ}
  {Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ} (j : ℤ)
include hdx hr

private theorem momentRHS_eq_zero_of_cellLocalRefState_self (branch : FlowBranch)
    (ℓ : Fin (r - 1))
    (href : cellLocalRefState tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
      Vedge Umom j = some (cellConsNodal dx r Vedge Umom j)) :
    momentRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j ℓ = 0 := by
  rw [momentRHS_def, href, discreteMomentSourceRHS_some_self, cellParamNodal_last hdx hr,
    cellParamNodal_last hdx hr, cellParamNodal_zero hdx hr, cellParamNodal_zero hdx hr,
    cellConsNodal_last hdx hr, cellConsNodal_zero hdx hr, sub_self]

variable {Q_s E_s : ℝ}
  (hK : ∀ k, 0 < cellParamNodal dx r Kedge Kmom j k)
  (hA0 : ∀ k, 0 < cellParamNodal dx r A0edge A0mom j k)
  (hA : ∀ k, 0 < cellConsNodal dx r Vedge Umom j k 0)
  (hQ : ∀ k, cellConsNodal dx r Vedge Umom j k 1 = Q_s)
  (hE : ∀ k, equilibriumVarsOfCons tl (cellParamNodal dx r Kedge Kmom j k)
    (cellParamNodal dx r A0edge A0mom j k) (cellParamNodal dx r pExtEdge pExtMom j k)
    (cellConsNodal dx r Vedge Umom j k) 1 = E_s)
include hK hA0 hA hQ hE

/-- On any cell $K_j$ whose nodal states form a subcritical or sonic discrete steady state
($S_h \le 1$, constant discharge $Q_s$ and energy $E_s$), `momentRHS` vanishes. -/
theorem momentRHS_eq_zero_of_subcritical_steadyState
    (hsh : ∀ k, shapiroNumber tl (cellParamNodal dx r Kedge Kmom j k)
      (cellParamNodal dx r A0edge A0mom j k) (cellConsNodal dx r Vedge Umom j k 0)
      (cellConsNodal dx r Vedge Umom j k 1 / cellConsNodal dx r Vedge Umom j k 0) ≤ 1)
    (ℓ : Fin (r - 1)) :
    momentRHS tl .subcritical dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
      Vedge Umom j ℓ = 0 := by
  refine momentRHS_eq_zero_of_cellLocalRefState_self tl hdx hr j .subcritical ℓ ?_
  rw [cellLocalRefState_def]; simp only [cellEquilNodal_zero, cellEquilNodal_one]
  simpa only [fin2_eta] using localRefState_eq_of_subcritical_steadyState tl hK hA0 hA hQ hE
    (fun k ↦ by rw [digamma_eq_zero_iff_equilibriumEnergy, fin2_eta]) hsh

/-- On any cell $K_j$ whose nodal states form a supercritical or sonic steady state ($Q = 0$ or
$S_h \ge 1$, constant discharge $Q_s$ and energy $E_s$), `momentRHS` vanishes. -/
theorem momentRHS_eq_zero_of_supercritical_steadyState
    (hsh : ∀ k, cellConsNodal dx r Vedge Umom j k 1 = 0 ∨
      1 ≤ shapiroNumber tl (cellParamNodal dx r Kedge Kmom j k)
        (cellParamNodal dx r A0edge A0mom j k) (cellConsNodal dx r Vedge Umom j k 0)
        (cellConsNodal dx r Vedge Umom j k 1 / cellConsNodal dx r Vedge Umom j k 0))
    (ℓ : Fin (r - 1)) :
    momentRHS tl .supercritical dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
      Vedge Umom j ℓ = 0 := by
  refine momentRHS_eq_zero_of_cellLocalRefState_self tl hdx hr j .supercritical ℓ ?_
  rw [cellLocalRefState_def]; simp only [cellEquilNodal_zero, cellEquilNodal_one]
  simpa only [fin2_eta] using localRefState_eq_of_supercritical_steadyState tl hK hA0 hA hQ hE
    (fun k ↦ by rw [digamma_eq_zero_iff_equilibriumEnergy, fin2_eta]) hsh
end CellSteady

/-- Vanishing of `interfacePointRHS` whenever equilibrium variables are cellwise constant on $K_j$
and $K_{j+1}$ (covering smooth steady states and stationary contact discontinuities). -/
theorem interfacePointRHS_eq_zero_of_steadyState (dx : ℝ) (r : ℕ)
    {Kedge A0edge pExtEdge : ℤ → ℝ} {Kmom A0mom pExtMom : ℤ → Fin (r - 1) → ℝ}
    {Vedge : ℤ → Fin 2 → ℝ} {Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ} (j : ℤ) {Q_L E_L Q_R E_R : ℝ}
    (hQL : ∀ k, cellConsNodal dx r Vedge Umom j k 1 = Q_L)
    (hEL : ∀ k, equilibriumVarsOfCons tl (cellParamNodal dx r Kedge Kmom j k)
      (cellParamNodal dx r A0edge A0mom j k) (cellParamNodal dx r pExtEdge pExtMom j k)
      (cellConsNodal dx r Vedge Umom j k) 1 = E_L)
    (hQR : ∀ k, cellConsNodal dx r Vedge Umom (j + 1) k 1 = Q_R)
    (hER : ∀ k, equilibriumVarsOfCons tl (cellParamNodal dx r Kedge Kmom (j + 1) k)
      (cellParamNodal dx r A0edge A0mom (j + 1) k)
      (cellParamNodal dx r pExtEdge pExtMom (j + 1) k)
      (cellConsNodal dx r Vedge Umom (j + 1) k) 1 = E_R) :
    interfacePointRHS tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j = 0 := by
  rw [interfacePointRHS_def,
    show cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom j =
      fun _ ↦ ![Q_L, E_L] from funext fun k ↦ by rw [cellEquilNodal_def, hQL k, hEL k],
    show cellEquilNodal tl dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom Vedge Umom (j + 1) =
      fun _ ↦ ![Q_R, E_R] from funext fun k ↦ by rw [cellEquilNodal_def, hQR k, hER k],
    pointValueRHS_const]

section Proposition1GLL
variable (hdx : dx ≠ 0) (hr : 2 ≤ r) {Udata : ℤ → Fin (r + 1) → Fin 2 → ℝ}
  {Umom₀ : ℤ → Fin (r - 1) → Fin 2 → ℝ} {Vedge₀ : ℤ → Fin 2 → ℝ}
  (hK : ∀ j k, 0 < cellParamNodal dx r Kedge Kmom j k)
  (hA0 : ∀ j k, 0 < cellParamNodal dx r A0edge A0mom j k)
  (hUmom : ∀ j ℓ, Umom₀ j ℓ = gllCellMoment dx r ℓ.1 (Udata j))
  (hVedge : ∀ j, Vedge₀ j =
    ![Udata j (Fin.last r) 0, Udata j (Fin.last r) 1 / Udata j (Fin.last r) 0])
  (hcont : ∀ j, Udata (j - 1) (Fin.last r) = Udata j 0)
  (hA : ∀ j k, 0 < Udata j k 0)
include hdx hr hK hA0 hUmom hVedge hcont hA

/-- **Proposition 1 (Well-balanced property, subcritical/sonic branch)**: for $r \ge 2$ and
$\Delta x \ne 0$, any subcritical/sonic ($S_h \le 1$) steady state initialized by GLL moments and
nodal interface values makes `hybridSchemeRHS` vanish. -/
theorem proposition1_wellBalanced_subcritical {Q_s E_s : ℝ} (hQ : ∀ j k, Udata j k 1 = Q_s)
    (hE : ∀ j k, equilibriumVarsOfCons tl (cellParamNodal dx r Kedge Kmom j k)
      (cellParamNodal dx r A0edge A0mom j k) (cellParamNodal dx r pExtEdge pExtMom j k)
      (Udata j k) 1 = E_s)
    (hsh : ∀ j k, shapiroNumber tl (cellParamNodal dx r Kedge Kmom j k)
      (cellParamNodal dx r A0edge A0mom j k) (Udata j k 0) (Udata j k 1 / Udata j k 0) ≤ 1) :
    hybridSchemeRHS tl .subcritical dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
      (Umom₀, Vedge₀) = 0 := by
  have hrec : ∀ j k, cellConsNodal dx r Vedge₀ Umom₀ j k = Udata j k := fun j k ↦
    cellConsNodal_of_gllInitialData hdx hr j (hVedge (j - 1)) (hVedge j) (hUmom j) (hcont j)
      (hA (j - 1) (Fin.last r)) (hA j (Fin.last r)) k
  exact Prod.ext
    (funext fun j ↦ funext fun ℓ ↦ momentRHS_eq_zero_of_subcritical_steadyState tl hdx hr j
      (hK j) (hA0 j) (fun k ↦ hrec j k ▸ hA j k) (fun k ↦ hrec j k ▸ hQ j k)
      (fun k ↦ hrec j k ▸ hE j k) (fun k ↦ hrec j k ▸ hsh j k) ℓ)
    (funext fun j ↦ interfacePointRHS_eq_zero_of_steadyState tl dx r j
      (fun k ↦ hrec j k ▸ hQ j k) (fun k ↦ hrec j k ▸ hE j k)
      (fun k ↦ hrec (j + 1) k ▸ hQ (j + 1) k) (fun k ↦ hrec (j + 1) k ▸ hE (j + 1) k))

/-- **Proposition 1 (Well-balanced property, supercritical/sonic branch)**: for $r \ge 2$ and
$\Delta x \ne 0$, any supercritical/sonic ($Q = 0$ or $S_h \ge 1$) steady state initialized by GLL
moments and nodal interface values makes `hybridSchemeRHS` vanish. -/
theorem proposition1_wellBalanced_supercritical {Q_s E_s : ℝ} (hQ : ∀ j k, Udata j k 1 = Q_s)
    (hE : ∀ j k, equilibriumVarsOfCons tl (cellParamNodal dx r Kedge Kmom j k)
      (cellParamNodal dx r A0edge A0mom j k) (cellParamNodal dx r pExtEdge pExtMom j k)
      (Udata j k) 1 = E_s)
    (hsh : ∀ j k, Udata j k 1 = 0 ∨
      1 ≤ shapiroNumber tl (cellParamNodal dx r Kedge Kmom j k)
        (cellParamNodal dx r A0edge A0mom j k) (Udata j k 0) (Udata j k 1 / Udata j k 0)) :
    hybridSchemeRHS tl .supercritical dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
      (Umom₀, Vedge₀) = 0 := by
  have hrec : ∀ j k, cellConsNodal dx r Vedge₀ Umom₀ j k = Udata j k := fun j k ↦
    cellConsNodal_of_gllInitialData hdx hr j (hVedge (j - 1)) (hVedge j) (hUmom j) (hcont j)
      (hA (j - 1) (Fin.last r)) (hA j (Fin.last r)) k
  exact Prod.ext
    (funext fun j ↦ funext fun ℓ ↦ momentRHS_eq_zero_of_supercritical_steadyState tl hdx hr j
      (hK j) (hA0 j) (fun k ↦ hrec j k ▸ hA j k) (fun k ↦ hrec j k ▸ hQ j k)
      (fun k ↦ hrec j k ▸ hE j k) (fun k ↦ hrec j k ▸ hsh j k) ℓ)
    (funext fun j ↦ interfacePointRHS_eq_zero_of_steadyState tl dx r j
      (fun k ↦ hrec j k ▸ hQ j k) (fun k ↦ hrec j k ▸ hE j k)
      (fun k ↦ hrec (j + 1) k ▸ hQ (j + 1) k) (fun k ↦ hrec (j + 1) k ▸ hE (j + 1) k))

/-- **Corollary (Blood-at-rest well-balancing)**: any discrete resting state ($Q = 0$, constant
internal pressure $p = p_s$) is preserved unconditionally for every branch selection. -/
theorem proposition1_wellBalanced_bloodAtRest (branch : FlowBranch) {p_s : ℝ}
    (hQ : ∀ j k, Udata j k 1 = 0)
    (hp : ∀ j k, internalPressure tl (cellParamNodal dx r Kedge Kmom j k)
      (cellParamNodal dx r A0edge A0mom j k) (cellParamNodal dx r pExtEdge pExtMom j k)
      (Udata j k 0) = p_s) :
    hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
      (Umom₀, Vedge₀) = 0 := by
  have hE : ∀ j k, equilibriumVarsOfCons tl (cellParamNodal dx r Kedge Kmom j k)
      (cellParamNodal dx r A0edge A0mom j k) (cellParamNodal dx r pExtEdge pExtMom j k)
      (Udata j k) 1 = p_s / tl.ρ := fun j k ↦ by
    rw [equilibriumVarsOfCons_one, hQ j k, zero_div, zero_pow two_ne_zero, zero_div, zero_add,
      ← internalPressure_def, hp j k]
  cases branch with
  | subcritical =>
    exact proposition1_wellBalanced_subcritical tl hdx hr hK hA0 hUmom hVedge hcont hA hQ hE
      fun j k ↦ by rw [shapiroNumber_def, hQ j k, zero_div, abs_zero, zero_div]; norm_num
  | supercritical =>
    exact proposition1_wellBalanced_supercritical tl hdx hr hK hA0 hUmom hVedge hcont hA hQ hE
      fun j k ↦ Or.inl (hQ j k)
end Proposition1GLL
end Proposition1

section TimeStepPreservation
variable (tl : TubeLaw) (branch : FlowBranch) (dx : ℝ) (r : ℕ)
  (Kedge A0edge pExtEdge : ℤ → ℝ) (Kmom A0mom pExtMom : ℤ → Fin (r - 1) → ℝ) (dt : ℝ)
  {state : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)}
  (hrhs : hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom state = 0)
include hrhs

/-- Exact steady-state preservation under forward Euler time integration. -/
theorem hybridForwardEulerStep_eq_self_of_rhs_zero :
    hybridForwardEulerStep tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
      dt state = state := by
  rw [hybridForwardEulerStep_def, forwardEulerStep_apply, hrhs, smul_zero, add_zero]

/-- Exact steady-state preservation under one three-stage SSP-RK3 time step. -/
theorem hybridSSPRK3Step_eq_self_of_rhs_zero :
    hybridSSPRK3Step tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
      dt state = state := by
  rw [hybridSSPRK3Step_def]
  set L := hybridSchemeRHS tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom
  obtain ⟨h1, h2, h3⟩ := shuOsherRK3_stages_eq L dt state
  have s1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt state 1 = state := by
    rw [h1, hrhs, smul_zero, add_zero]
  have s2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt state 2 = state := by
    rw [h2, s1, hrhs]; simp
  rw [h3, s1, s2, hrhs]; simp

/-- Exact steady-state preservation across arbitrary iterations of the SSP-RK3 integrator. -/
theorem hybridSSPRK3Step_iterate_eq_self_of_rhs_zero (n : ℕ) :
    (hybridSSPRK3Step tl branch dx r Kedge A0edge pExtEdge Kmom A0mom pExtMom dt)^[n]
      state = state :=
  Function.iterate_fixed (hybridSSPRK3Step_eq_self_of_rhs_zero tl branch dx r Kedge A0edge
    pExtEdge Kmom A0mom pExtMom dt hrhs) n
end TimeStepPreservation

/-! ## 4. Proposition 2: Exact Conservation Property -/

section Proposition2
variable (tl : TubeLaw) (branch : FlowBranch)

/-- For $\ell = 0$ and spatially constant nodal parameters with zero derivatives,
`discreteMomentSourceRHS` vanishes identically for every branch selection. -/
theorem discreteMomentSourceRHS_zero_eq_zero_of_const_params (dx : ℝ) (r : ℕ) {Kc A0c pc : ℝ}
    {Q E K A₀ Kx A₀x pExt pExtX : Fin (r + 1) → ℝ} (Uvals : Fin (r + 1) → Fin 2 → ℝ)
    (hK : ∀ k, K k = Kc) (hA0 : ∀ k, A₀ k = A0c) (hp : ∀ k, pExt k = pc)
    (hKx : ∀ k, Kx k = 0) (hA0x : ∀ k, A₀x k = 0) (hpX : ∀ k, pExtX k = 0) :
    discreteMomentSourceRHS tl dx r 0 K A₀ Kx A₀x pExtX Uvals
      (localRefState tl branch Q E K A₀ pExt) = 0 := by
  cases hopt : localRefState tl branch Q E K A₀ pExt with
  | none => simp [discreteMomentSourceRHS_none, hKx, hA0x, hpX, sourceTerm_zero_of_const_params,
      cellGLLQuad_zero]
  | some Uhat =>
    have hUeq := localRefState_eq_const_of_some tl branch hK hA0 hp hopt (Fin.last r) 0
    simp [discreteMomentSourceRHS_some, hK, hA0, hKx, hA0x, hpX, hUeq,
      sourceTerm_zero_of_const_params, cellGLLQuad_zero]

private theorem momentRHS_zero_eq_flux_diff_of_const_nodal (dx : ℝ) {r : ℕ} (hr : 2 ≤ r)
    {Kc A0c pc : ℝ} {Kmom A0mom pExtMom : ℤ → Fin (r - 1) → ℝ}
    (Vedge : ℤ → Fin 2 → ℝ) (Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ) (j : ℤ)
    (hKn : ∀ k, cellParamNodal dx r (fun _ ↦ Kc) Kmom j k = Kc)
    (hA0n : ∀ k, cellParamNodal dx r (fun _ ↦ A0c) A0mom j k = A0c)
    (hpn : ∀ k, cellParamNodal dx r (fun _ ↦ pc) pExtMom j k = pc)
    (hKd : ∀ k, cellParamDerivNodal dx r (fun _ ↦ Kc) Kmom j k = 0)
    (hA0d : ∀ k, cellParamDerivNodal dx r (fun _ ↦ A0c) A0mom j k = 0)
    (hpd : ∀ k, cellParamDerivNodal dx r (fun _ ↦ pc) pExtMom j k = 0) :
    momentRHS tl branch dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc) Kmom A0mom pExtMom
      Vedge Umom j ⟨0, by omega⟩ = -(dx⁻¹ • (conservativeFlux tl Kc A0c (primToCons (Vedge j)) -
        conservativeFlux tl Kc A0c (primToCons (Vedge (j - 1))))) := by
  rw [momentRHS_def, cellLocalRefState_def]
  change discreteMomentSourceRHS tl dx r 0 _ _ _ _ _ _ (localRefState tl branch _ _ _ _ _) - _ = _
  rw [discreteMomentSourceRHS_zero_eq_zero_of_const_params tl branch dx r _ hKn hA0n hpn hKd
    hA0d hpd]; simp [one_div]

/-- **Proposition 2 (Parity-exact constant moments)**: conservative flux-difference form when
constant parameters use parity moments `if Even ℓ.1 then c else 0`. -/
theorem proposition2_momentRHS_zero_eq_flux_diff_parity (dx : ℝ) {r : ℕ} (hr : 2 ≤ r)
    (Kc A0c pc : ℝ) (Vedge : ℤ → Fin 2 → ℝ) (Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ) (j : ℤ) :
    momentRHS tl branch dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc)
      (fun _ ℓ ↦ if Even ℓ.1 then Kc else 0) (fun _ ℓ ↦ if Even ℓ.1 then A0c else 0)
      (fun _ ℓ ↦ if Even ℓ.1 then pc else 0) Vedge Umom j ⟨0, by omega⟩ =
      -(dx⁻¹ • (conservativeFlux tl Kc A0c (primToCons (Vedge j)) -
        conservativeFlux tl Kc A0c (primToCons (Vedge (j - 1))))) :=
  momentRHS_zero_eq_flux_diff_of_const_nodal tl branch dx hr Vedge Umom j
    (cellParamNodal_const_parity dx hr Kc j) (cellParamNodal_const_parity dx hr A0c j)
    (cellParamNodal_const_parity dx hr pc j) (cellParamDerivNodal_const_parity dx hr Kc j)
    (cellParamDerivNodal_const_parity dx hr A0c j) (cellParamDerivNodal_const_parity dx hr pc j)

section Proposition2GLL
variable {dx : ℝ} (hdx : dx ≠ 0) {r : ℕ} (hr : 2 ≤ r) (Kc A0c pc : ℝ)
include hdx hr

/-- **Proposition 2 (Conservative zeroth-moment semi-discretization, GLL constant moments)**: when
parameters are constant and initialized by GLL moments, the zeroth-moment RHS reduces to
$-\Delta x^{-1}(\bm F_{j+1/2} - \bm F_{j-1/2})$. -/
theorem proposition2_momentRHS_zero_eq_flux_diff (Vedge : ℤ → Fin 2 → ℝ)
    (Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ) (j : ℤ) :
    momentRHS tl branch dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc)
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ Kc))
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ A0c))
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ pc)) Vedge Umom j ⟨0, by omega⟩ =
      -(dx⁻¹ • (conservativeFlux tl Kc A0c (primToCons (Vedge j)) -
        conservativeFlux tl Kc A0c (primToCons (Vedge (j - 1))))) :=
  momentRHS_zero_eq_flux_diff_of_const_nodal tl branch dx hr Vedge Umom j
    (cellParamNodal_const_gll hdx hr Kc j) (cellParamNodal_const_gll hdx hr A0c j)
    (cellParamNodal_const_gll hdx hr pc j) (cellParamDerivNodal_const_gll hdx hr Kc j)
    (cellParamDerivNodal_const_gll hdx hr A0c j) (cellParamDerivNodal_const_gll hdx hr pc j)

/-- Under constant parameters, one forward Euler step of the zeroth moment equals the canonical
finite-volume `conservativeUpdate`. -/
theorem proposition2_forwardEuler_eq_conservativeUpdate (dt : ℝ)
    (Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ) (Vedge : ℤ → Fin 2 → ℝ) (j : ℤ) :
    (hybridForwardEulerStep tl branch dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc)
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ Kc))
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ A0c))
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ pc)) dt (Umom, Vedge)).1 j ⟨0, by omega⟩ =
      conservativeUpdate dt dx (fun i ↦ Umom i ⟨0, by omega⟩)
        (fun k ↦ conservativeFlux tl Kc A0c (primToCons (Vedge k))) j := by
  rw [hybridForwardEulerStep_def, forwardEulerStep_apply, Prod.fst_add, Prod.smul_fst,
    hybridSchemeRHS_fst, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]; dsimp only
  rw [proposition2_momentRHS_zero_eq_flux_diff tl branch hdx hr Kc A0c pc Vedge Umom j,
    conservativeUpdate_def, smul_neg, smul_smul, ← div_eq_mul_inv]; abel

/-- Exact conservation of total zeroth moments over `[jMin, jMax]` under one forward Euler step
whenever boundary interface fluxes match. -/
theorem proposition2_forwardEuler_sum_conserved (dt : ℝ) (Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ)
    (Vedge : ℤ → Fin 2 → ℝ) {jMin jMax : ℤ} (hMinMax : jMin ≤ jMax)
    (hF : conservativeFlux tl Kc A0c (primToCons (Vedge jMax)) =
      conservativeFlux tl Kc A0c (primToCons (Vedge (jMin - 1)))) :
    ∑ j ∈ Finset.Icc jMin jMax,
        (hybridForwardEulerStep tl branch dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc)
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ Kc))
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ A0c))
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ pc)) dt (Umom, Vedge)).1 j ⟨0, by omega⟩ =
      ∑ j ∈ Finset.Icc jMin jMax, Umom j ⟨0, by omega⟩ := by
  rw [Finset.sum_congr rfl fun j _ ↦
    proposition2_forwardEuler_eq_conservativeUpdate tl branch hdx hr Kc A0c pc dt Umom Vedge j]
  exact sum_Icc_conservativeUpdate_eq_of_flux_eq dt dx _ _ hMinMax hF

/-- Spatial $N$-periodicity of `hybridSchemeRHS` under constant parameters. -/
theorem hybridSchemeRHS_periodic_of_const_params {N : ℤ}
    {Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ} {Vedge : ℤ → Fin 2 → ℝ}
    (hUmom : ∀ j, Umom (j + N) = Umom j) (hVedge : ∀ j, Vedge (j + N) = Vedge j) :
    let L := hybridSchemeRHS tl branch dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc)
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ Kc))
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ A0c))
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ pc))
    (∀ j, (L (Umom, Vedge)).1 (j + N) = (L (Umom, Vedge)).1 j) ∧
    (∀ j, (L (Umom, Vedge)).2 (j + N) = (L (Umom, Vedge)).2 j) := by
  let gll : ℝ → ℤ → Fin (r - 1) → ℝ := fun c _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ c)
  have hcons : ∀ j, cellConsNodal dx r Vedge Umom (j + N) = cellConsNodal dx r Vedge Umom j :=
    fun j ↦ funext fun k ↦ by
      rw [cellConsNodal_def, cellConsNodal_def, cellMomentReconstruct_cellGLLNode hdx,
        cellMomentReconstruct_cellGLLNode hdx, show j + N - 1 = (j - 1) + N by ring,
        hVedge (j - 1), hVedge j, hUmom j]
  have hP : ∀ c j, cellParamNodal dx r (fun _ ↦ c) (gll c) j = fun _ ↦ c :=
    fun c j ↦ funext (cellParamNodal_const_gll hdx hr c j)
  have hD : ∀ c j, cellParamDerivNodal dx r (fun _ ↦ c) (gll c) j = fun _ ↦ 0 :=
    fun c j ↦ funext (cellParamDerivNodal_const_gll hdx hr c j)
  have heq : ∀ j, cellEquilNodal tl dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc)
        (gll Kc) (gll A0c) (gll pc) Vedge Umom (j + N) =
      cellEquilNodal tl dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc)
        (gll Kc) (gll A0c) (gll pc) Vedge Umom j := fun j ↦ funext fun k ↦ by
    simp only [cellEquilNodal_def, gll, congrFun (hcons j) k, cellParamNodal_const_gll hdx hr]
  exact ⟨fun j ↦ funext fun ℓ ↦ by
      rw [hybridSchemeRHS_fst]; dsimp only
      rw [momentRHS_def, momentRHS_def, cellLocalRefState_def, cellLocalRefState_def, heq j,
        hP Kc (j + N), hP Kc j, hP A0c (j + N), hP A0c j, hP pc (j + N), hP pc j,
        hD Kc (j + N), hD Kc j, hD A0c (j + N), hD A0c j, hD pc (j + N), hD pc j,
        hcons j, show j + N - 1 = (j - 1) + N by ring, hVedge (j - 1), hVedge j],
    fun j ↦ by
      rw [hybridSchemeRHS_snd]; dsimp only
      rw [interfacePointRHS_def, interfacePointRHS_def, hVedge j, heq j,
        show j + N + 1 = (j + 1) + N by ring, heq (j + 1)]⟩

section Proposition2SSPRK3
variable (dt : ℝ) {N : ℤ} (hN : 1 ≤ N) (jMin : ℤ)
  {Umom : ℤ → Fin (r - 1) → Fin 2 → ℝ} {Vedge : ℤ → Fin 2 → ℝ}
  (hUmom : ∀ j, Umom (j + N) = Umom j) (hVedge : ∀ j, Vedge (j + N) = Vedge j)
include hN hUmom hVedge

/-- Every SSP-RK3 stage `i ≤ 3` preserves $N$-periodicity and conserves total zeroth cell moments
over `[jMin, jMin + N - 1]` under spatially constant parameters. -/
theorem proposition2_ssprk3_stages_conserved :
    ∀ i ≤ 3,
      let st := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (hybridSchemeRHS tl branch dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc)
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ Kc))
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ A0c))
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ pc))) dt (Umom, Vedge) i
      (∀ j, st.1 (j + N) = st.1 j) ∧ (∀ j, st.2 (j + N) = st.2 j) ∧
      ∑ j ∈ Finset.Icc jMin (jMin + N - 1), st.1 j ⟨0, by omega⟩ =
        ∑ j ∈ Finset.Icc jMin (jMin + N - 1), Umom j ⟨0, by omega⟩ := by
  have h := shuOsherRK3_stages_preserve
    (P := fun u : (ℤ → Fin (r - 1) → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) ↦
      (∀ j, u.1 (j + N) = u.1 j) ∧ (∀ j, u.2 (j + N) = u.2 j))
    (M := fun u ↦ ∑ j ∈ Finset.Icc jMin (jMin + N - 1), u.1 j ⟨0, by omega⟩)
    (L := hybridSchemeRHS tl branch dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc)
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ Kc))
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ A0c))
      (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ pc)))
    (fun hu hv ↦ ⟨fun j ↦ by simp [hu.1 j, hv.1 j], fun j ↦ by simp [hu.2 j, hv.2 j]⟩)
    (fun c _ hu ↦ ⟨fun j ↦ by simp [hu.1 j], fun j ↦ by simp [hu.2 j]⟩)
    (fun _ _ ↦ by simp [Finset.sum_add_distrib]) (fun _ _ ↦ by simp [Finset.smul_sum])
    (fun u hu ↦ hybridSchemeRHS_periodic_of_const_params tl branch hdx hr Kc A0c pc hu.1 hu.2)
    (fun u hu ↦ by
      simp only [hybridSchemeRHS_fst]
      rw [Finset.sum_congr rfl fun j _ ↦
          proposition2_momentRHS_zero_eq_flux_diff tl branch hdx hr Kc A0c pc u.2 u.1 j,
        Finset.sum_neg_distrib, ← Finset.smul_sum,
        sum_Icc_sub_pred_int (fun k ↦ conservativeFlux tl Kc A0c (primToCons (u.2 k))) (by omega),
        show jMin + N - 1 = (jMin - 1) + N by ring, hu.2 (jMin - 1), sub_self, smul_zero,
        neg_zero])
    dt (u₀ := (Umom, Vedge)) ⟨hUmom, hVedge⟩
  exact fun i hi ↦ ⟨(h i hi).1.1, (h i hi).1.2, (h i hi).2⟩

/-- **Proposition 2 (Exact conservation under SSP-RK3)**: for $r \ge 2$, $\Delta x \ne 0$,
constant parameters, period $N \ge 1$, cell `jMin`, and $N$-periodic data `(Umom, Vedge)`,
one SSP-RK3 step exactly conserves total zeroth cell moments (mass and discharge). -/
theorem proposition2_ssprk3_exact_conservation :
    ∑ j ∈ Finset.Icc jMin (jMin + N - 1),
        (hybridSSPRK3Step tl branch dx r (fun _ ↦ Kc) (fun _ ↦ A0c) (fun _ ↦ pc)
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ Kc))
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ A0c))
          (fun _ ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ pc)) dt (Umom, Vedge)).1 j ⟨0, by omega⟩ =
      ∑ j ∈ Finset.Icc jMin (jMin + N - 1), Umom j ⟨0, by omega⟩ :=
  (proposition2_ssprk3_stages_conserved tl branch hdx hr Kc A0c pc dt hN jMin
    hUmom hVedge 3 le_rfl).2.2
end Proposition2SSPRK3
end Proposition2GLL
end Proposition2

end Papers.arxiv_2404_18124
end
end
