module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, W. A. Horowitz, Jan
   Nordström, "Exact symmetry conservation and automatic mesh refinement in discrete initial
   boundary value problems", arXiv:2404.18676, https://arxiv.org/abs/2404.18676, DOI:
   https://doi.org/10.1016/j.jcp.2024.113686. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.FiniteDiffSBP
public import PaperLib.NumericalAnalysis.SummationByParts.TensorSAT
public import Papers.arxiv_2404_18676.Wave1p1D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretized `(1+1)`D SBP-SAT Wave Action, Exact Noether Conservation, and Section 4.3 Properties

Formalization of Sections 4.2 and 4.3 (`sec:discr2d` and Numerical results, lines 898–1128 of
`main.tex`, strictly before `\end{document}` at line 1303) of
Rothkopf, Horowitz, and Nordström (`arXiv:2404.18676`):

1. **Discretized `(1+1)`D SBP-SAT action and exact discrete Noether conservation** (`sec:discr2d`,
   `\label{eq:discrEsim}`–`\label{eq:dsicrNoetherl}`): `grid2D`, `projTau`/`projSigma`,
   `discrWave1p1IBVPAction`, `discrWave1p1J0`/`discrWave1p1NoetherCharge`/`discrWave1p1EnergyDrift`,
   directional derivatives, `discrWave1p1NoetherCharge_const_of_stationary` with `SBP121` and
   `SBP242` corollaries, and a non-degenerate `4 × 3` `SBP121` critical-point witness.
2. **Section 4.3 properties**: initial bump `paperInitialPhi`,
   saddle-point to gradient-norm global-minimum equivalence, `discreteL2Error`, and conventional
   energy time-rescaling invariance contrasted with the strict linear scaling of Noether charge.

## Main declarations

- **Discrete `(1+1)`D action & Noether conservation**: `grid2D`, `weights2D`, `idx2D`, `projTau`,
  `projSigma`, `Wave1p1Cauchy`, `Wave1p1Multipliers`, `discrWave1p1BVPAction`,
  `discrWave1p1IBVPAction`, `discrWave1p1J0`, `discrWave1p1J0Reg`, `discrWave1p1J1Reg`,
  `discrWave1p1NoetherCharge`, `discrWave1p1EnergyDrift`, `hasDerivAt_discrWave1p1BVPAction_t`,
  `hasDerivAt_discrWave1p1IBVPAction_t1`, `hasDerivAt_discrWave1p1IBVPAction_t2`,
  `discrWave1p1NoetherCharge_const_of_stationary`, `discrWave1p1NoetherCharge_const_sbp121`,
  `discrWave1p1NoetherCharge_const_sbp242`, `discrWave1p1_sbp121_witness`.
- **Section 4.3 properties**: `paperInitialPhi`, `paperInitialPhi_zero`, `paperInitialPhi_one`,
  `paperInitialPhi_symm`, `paperInitialPhi_pos`, `critical_point_iff_norm_fderiv_eq_zero`,
  `critical_point_iff_isMinOn_norm_fderiv_zero`, `discreteL2Error`, `discreteL2Error_nonneg`,
  `discreteL2Error_symm`, `discreteL2Error_eq_zero_iff`, `conventionalEnergy1p1`,
  `discrConventionalEnergy1p1`, `timeRescale`, `conventionalEnergy1p1_timeRescale_invariant`,
  `wave1p1NoetherCharge_timeRescale_linear`, `conventionalEnergy_vs_noetherCharge_witness`,
  `discrConventionalEnergy1p1_timeRescale_invariant`.

## Source correspondence

- `main.tex` (Sections 4.2–4.3, lines 898–1128, strictly before
  `\end{document}` at line 1303): `\label{eq:discrEsim}` (lines 909–920),
  `\label{eq:dsicrNoetherl}` (lines 926–928), initial bump (line 970), gradient-norm conversion
  (line 989), discrete `L²` errors (lines 1070–1071, 1095), and `\label{eq:convnrg}` (lines
  1101–1104).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_18676

open Matrix MeasureTheory Set Filter Topology ContinuousLinearMap
open NumericalAnalysis.SummationByParts
open scoped Matrix.Norms.Operator

private lemma hasDerivAt_affine (a b : ℝ) : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 :=
  ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id' (0 : ℝ)).mul_const b)).congr_deriv (by ring)

/-! ### 2. Discretized `(1+1)`D Wave Action and Exact Discrete Noether Conservation -/

section DiscreteWave1p1D

/-- Two-dimensional `(τ, σ)` parameter grid shape `![N_τ, N_σ]` (`sec:discr2d`, line 901). -/
abbrev grid2D (N_τ N_σ : ℕ) : Fin 2 → ℕ := fun a ↦ Nat.casesOn a.1 N_τ (fun _ ↦ N_σ)

lemma grid2D_eq_vec (N_τ N_σ : ℕ) : grid2D N_τ N_σ = ![N_τ, N_σ] := by ext a; fin_cases a <;> rfl
lemma totVol_grid2D (N_τ N_σ : ℕ) : totVol (grid2D N_τ N_σ) = N_τ * N_σ := by
  rw [totVol_def, Fin.prod_univ_two]; rfl

/-- Dependent 1D quadrature weight family on `grid2D N_τ N_σ`. -/
abbrev weights2D {N_τ N_σ : ℕ} (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ) :
    ∀ a : Fin 2, Fin (grid2D N_τ N_σ a) → ℝ
  | ⟨0, _⟩ => p_τ
  | ⟨1, _⟩ => p_σ

/-- Row-major linear grid index corresponding to `(k, j) : Fin N_τ × Fin N_σ`. -/
def idx2D {N_τ N_σ : ℕ} (k : Fin N_τ) (j : Fin N_σ) : Fin (totVol (grid2D N_τ N_σ)) :=
  Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ) (fun a ↦ match a with | ⟨0, _⟩ => k | ⟨1, _⟩ => j)

lemma totVol_tauSlice (N_τ N_σ : ℕ) :
    totVol (fun b : Fin 1 ↦ grid2D N_τ N_σ ((0 : Fin 2).succAbove b)) = N_σ := by
  rw [totVol_def, Fin.prod_univ_one]; rfl
lemma totVol_sigmaSlice (N_τ N_σ : ℕ) :
    totVol (fun b : Fin 1 ↦ grid2D N_τ N_σ ((1 : Fin 2).succAbove b)) = N_τ := by
  rw [totVol_def, Fin.prod_univ_one]; rfl

/-- Temporal slice projection `ℙ_τ^k` into `Fin N_σ → ℝ` (line 901). -/
def projTau (N_τ N_σ : ℕ) (k : Fin N_τ) : Matrix (Fin N_σ) (Fin (totVol (grid2D N_τ N_σ))) ℝ :=
  (sliceExtract (grid2D N_τ N_σ) 0 k).submatrix (finCongr (totVol_tauSlice N_τ N_σ).symm) id

/-- Spatial slice projection `ℙ_σ^j` into `Fin N_τ → ℝ` (line 901). -/
def projSigma (N_τ N_σ : ℕ) (j : Fin N_σ) : Matrix (Fin N_τ) (Fin (totVol (grid2D N_τ N_σ))) ℝ :=
  (sliceExtract (grid2D N_τ N_σ) 1 j).submatrix (finCongr (totVol_sigmaSlice N_τ N_σ).symm) id

theorem projTau_mulVec_apply {N_τ N_σ : ℕ} (k : Fin N_τ)
    (u : Fin (totVol (grid2D N_τ N_σ)) → ℝ) (j : Fin N_σ) :
    (projTau N_τ N_σ k *ᵥ u) j = u (idx2D k j) := by
  change (sliceExtract (grid2D N_τ N_σ) 0 k *ᵥ u) (finCongr (totVol_tauSlice N_τ N_σ).symm j) = _
  rw [sliceExtract_mulVec_apply]; congr 1; unfold idx2D; congr 1; ext a; fin_cases a
  · rfl
  · have hv := congrArg Fin.val ((Matrix.lexMultiIndexEquiv
      (fun b : Fin 1 ↦ grid2D N_τ N_σ ((0 : Fin 2).succAbove b))).apply_symm_apply
      (finCongr (totVol_tauSlice N_τ N_σ).symm j))
    rw [Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_one, show (0 : Fin 1) = Fin.last 0 from rfl,
      Matrix.lexStride_last, mul_one, finCongr_apply, Fin.val_cast] at hv
    change (Fin.insertNth (α := fun a : Fin 2 ↦ Fin (grid2D N_τ N_σ a)) 0 k
      ((Matrix.lexMultiIndexEquiv _).symm (finCongr (totVol_tauSlice N_τ N_σ).symm j))
      ((0 : Fin 2).succAbove 0)).1 = j.1
    rw [Fin.insertNth_apply_succAbove]
    exact hv

theorem projSigma_mulVec_apply {N_τ N_σ : ℕ} (j : Fin N_σ)
    (u : Fin (totVol (grid2D N_τ N_σ)) → ℝ) (k : Fin N_τ) :
    (projSigma N_τ N_σ j *ᵥ u) k = u (idx2D k j) := by
  change (sliceExtract (grid2D N_τ N_σ) 1 j *ᵥ u) (finCongr (totVol_sigmaSlice N_τ N_σ).symm k) = _
  rw [sliceExtract_mulVec_apply]; congr 1; unfold idx2D; congr 1; ext a; fin_cases a
  · have hv := congrArg Fin.val ((Matrix.lexMultiIndexEquiv
      (fun b : Fin 1 ↦ grid2D N_τ N_σ ((1 : Fin 2).succAbove b))).apply_symm_apply
      (finCongr (totVol_sigmaSlice N_τ N_σ).symm k))
    rw [Matrix.lexMultiIndexEquiv_val, Fin.sum_univ_one, show (0 : Fin 1) = Fin.last 0 from rfl,
      Matrix.lexStride_last, mul_one, finCongr_apply, Fin.val_cast] at hv
    change (Fin.insertNth (α := fun a : Fin 2 ↦ Fin (grid2D N_τ N_σ a)) 1 j
      ((Matrix.lexMultiIndexEquiv _).symm (finCongr (totVol_sigmaSlice N_τ N_σ).symm k))
      ((1 : Fin 2).succAbove 0)).1 = k.1
    rw [Fin.insertNth_apply_succAbove]
    exact hv
  · rfl

/-- Constant-in-`τ` extension of an initial spatial slice `uIC : Fin N_σ → ℝ` onto `grid2D N_τ N_σ`.
-/
def liftTauInit {N_τ N_σ : ℕ} (uIC : Fin N_σ → ℝ) : Fin (totVol (grid2D N_τ N_σ)) → ℝ :=
  fun idx ↦ uIC ((Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm idx 1)

private lemma idx2D_symm_eq {N_τ N_σ : ℕ} (idx : Fin (totVol (grid2D N_τ N_σ))) :
    @idx2D N_τ N_σ ((Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm idx 0)
      ((Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm idx 1) = idx := by
  unfold idx2D
  rw [show (fun a : Fin 2 ↦ match a with
      | ⟨0, _⟩ => (Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm idx 0
      | ⟨1, _⟩ => (Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm idx 1) =
      (Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm idx from by ext a; fin_cases a <;> rfl,
    Equiv.apply_symm_apply]

private lemma spatialIntegrate_weights2D_apply {N_τ N_σ : ℕ}
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ) (u : Fin (totVol (grid2D N_τ N_σ)) → ℝ) (k : Fin N_τ) :
    spatialIntegrate (weights2D p_τ p_σ) u k = ∑ j : Fin N_σ, p_σ j * u (idx2D k j) := by
  rw [spatialIntegrate_apply]
  let e : (∀ a : Fin 1, Fin (grid2D N_τ N_σ a.succ)) ≃ Fin N_σ :=
    { toFun f := f 0, invFun j a := match a with | ⟨0, _⟩ => j
      left_inv f := by ext a; fin_cases a; rfl, right_inv _ := rfl }
  refine Fintype.sum_equiv e _ _ fun f ↦ ?_
  rw [Fin.prod_univ_one]; congr 1; unfold idx2D; congr 2; ext a; fin_cases a <;> rfl

/-- When `ℙ_τ^0 u = uIC`, the temporal SAT operator reduces to the unregularized SBP derivative. -/
theorem axisSatOp_tau_eq_axisDiffMatrix {N_τ N_σ : ℕ} (hτ : 0 < N_τ) (σ_τ : ℝ)
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ) (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ)
    {uIC : Fin N_σ → ℝ} {u : Fin (totVol (grid2D N_τ N_σ)) → ℝ}
    (hinit : projTau N_τ N_σ ⟨0, hτ⟩ *ᵥ u = uIC) :
    axisSatOp σ_τ (weights2D p_τ p_σ) 0 D_τ (liftTauInit uIC) u =
      axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ *ᵥ u := by
  rw [axisSatOp_eq_add]
  have hpen : axisSatPenalty σ_τ (weights2D p_τ p_σ) 0 *ᵥ (u - liftTauInit uIC) = 0 := by
    ext r; simp only [Matrix.mulVec, dotProduct, axisSatPenalty_apply, Pi.zero_apply]
    rw [Finset.sum_eq_single r (fun c _ hc ↦ by simp [hc.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    split_ifs with h
    · have hk0 : (Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm r 0 = ⟨0, hτ⟩ := Fin.ext h.2
      have hu := congrFun hinit ((Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm r 1)
      rw [projTau_mulVec_apply, ← hk0, idx2D_symm_eq] at hu; simp [liftTauInit, hu]
    · simp
  rw [hpen, add_zero]

/-- When `ℙ_σ^0 u = 0`, the spatial SAT operator with `fBnd = 0` reduces to the SBP derivative. -/
theorem axisSatOp_sigma_eq_axisDiffMatrix {N_τ N_σ : ℕ} (hσ : 0 < N_σ) (σ_σ : ℝ)
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    {u : Fin (totVol (grid2D N_τ N_σ)) → ℝ} (hbnd : projSigma N_τ N_σ ⟨0, hσ⟩ *ᵥ u = 0) :
    axisSatOp σ_σ (weights2D p_τ p_σ) 1 D_σ 0 u =
      axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ *ᵥ u := by
  rw [axisSatOp_eq_add, sub_zero]
  have hpen : axisSatPenalty σ_σ (weights2D p_τ p_σ) 1 *ᵥ u = 0 := by
    ext r; simp only [Matrix.mulVec, dotProduct, axisSatPenalty_apply, Pi.zero_apply]
    rw [Finset.sum_eq_single r (fun c _ hc ↦ by simp [hc.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    split_ifs with h
    · have hj0 : (Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm r 1 = ⟨0, hσ⟩ := Fin.ext h.2
      have hu := congrFun hbnd ((Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm r 0)
      rw [projSigma_mulVec_apply, ← hj0, idx2D_symm_eq] at hu; simp [hu]
    · simp
  rw [hpen, add_zero]

/-- Initial Cauchy arrays `(t_IC, ṫ_IC, φ_IC, φ̇_IC)` on the initial `τ`-slice (line 905). -/
structure Wave1p1Cauchy (N_σ : ℕ) where
  /-- Initial coordinate time profile `t_IC` along the spatial `σ`-grid. -/
  tIC : Fin N_σ → ℝ
  /-- Initial temporal velocity profile `ṫ_IC` along the spatial `σ`-grid. -/
  dtIC : Fin N_σ → ℝ
  /-- Initial scalar field profile `φ_IC` along the spatial `σ`-grid. -/
  φIC : Fin N_σ → ℝ
  /-- Initial scalar field temporal velocity `φ̇_IC` along the spatial `σ`-grid. -/
  dφIC : Fin N_σ → ℝ

/-- All 12 Lagrange multiplier arrays `(λ^t, λ^φ, λ̃^t, λ̃^φ, γ^t, γ^φ, γ̃^t, γ̃^φ, κ^φ, κ̃^φ, ξ^φ,`
`ξ̃^φ)` in `eq:discrEsim` (lines 905, 913–919). -/
structure Wave1p1Multipliers (N_τ N_σ : ℕ) where
  /-- Initial-slice coordinate-time value Lagrange multiplier `λ^t`. -/
  lamT : Fin N_σ → ℝ
  /-- Initial-slice scalar-field value Lagrange multiplier `λ^φ`. -/
  lamPhi : Fin N_σ → ℝ
  /-- Initial-slice coordinate-time derivative Lagrange multiplier `λ̃^t`. -/
  lamTildeT : Fin N_σ → ℝ
  /-- Initial-slice scalar-field derivative Lagrange multiplier `λ̃^φ`. -/
  lamTildePhi : Fin N_σ → ℝ
  /-- Final-slice connecting coordinate-time value Lagrange multiplier `γ^t`. -/
  gamT : Fin N_σ → ℝ
  /-- Final-slice connecting scalar-field value Lagrange multiplier `γ^φ`. -/
  gamPhi : Fin N_σ → ℝ
  /-- Final-slice connecting coordinate-time derivative Lagrange multiplier `γ̃^t`. -/
  gamTildeT : Fin N_σ → ℝ
  /-- Final-slice connecting scalar-field derivative Lagrange multiplier `γ̃^φ`. -/
  gamTildePhi : Fin N_σ → ℝ
  /-- Left spatial Dirichlet boundary Lagrange multiplier `κ^φ` on forward branch `φ₁`. -/
  kapPhi : Fin N_τ → ℝ
  /-- Right spatial Dirichlet boundary Lagrange multiplier `κ̃^φ` on forward branch `φ₁`. -/
  kapTildePhi : Fin N_τ → ℝ
  /-- Left spatial Dirichlet boundary Lagrange multiplier `ξ^φ` on backward branch `φ₂`. -/
  xiPhi : Fin N_τ → ℝ
  /-- Right spatial Dirichlet boundary Lagrange multiplier `ξ̃^φ` on backward branch `φ₂`. -/
  xiTildePhi : Fin N_τ → ℝ

/-- Single-branch discretized `(1+1)`D BVP action functional (`eq:discrEsim`, lines 909–912). -/
noncomputable def discrWave1p1BVPAction {N_τ N_σ : ℕ} (T σ_τ σ_σ : ℝ)
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (tIC φIC : Fin N_σ → ℝ) (t φ : Fin (totVol (grid2D N_τ N_σ)) → ℝ) : ℝ :=
  let p := weights2D p_τ p_σ
  let td := axisSatOp σ_τ p 0 D_τ (liftTauInit tIC) t
  let tp := axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ *ᵥ t
  let pd := axisSatOp σ_τ p 0 D_τ (liftTauInit φIC) φ
  let pp := axisSatOp σ_σ p 1 D_σ 0 φ
  (fun k ↦ wave1p1Lagrangian T (td k) (tp k) (pd k) (pp k)) ⬝ᵥ multiQuadWeights p

/-- Full discretized `(1+1)`D Lagrange-multiplier IBVP action `𝔼_IBVP^L` with forward/backward
branches and all 12 initial, connecting, and spatial Dirichlet multiplier terms
(`eq:discrEsim`, lines 909–920). -/
noncomputable def discrWave1p1IBVPAction {N_τ N_σ : ℕ} (hτ : 0 < N_τ) (hσ : 0 < N_σ)
    (T σ_τ σ_σ : ℝ) (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (ic : Wave1p1Cauchy N_σ) (t₁ t₂ φ₁ φ₂ : Fin (totVol (grid2D N_τ N_σ)) → ℝ)
    (m : Wave1p1Multipliers N_τ N_σ) : ℝ :=
  let Dt := axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ
  let Pτ0 := projTau N_τ N_σ ⟨0, hτ⟩; let Pτf := projTau N_τ N_σ ⟨N_τ - 1, by omega⟩
  let Pσ0 := projSigma N_τ N_σ ⟨0, hσ⟩; let Pσf := projSigma N_τ N_σ ⟨N_σ - 1, by omega⟩
  let hσM := Matrix.diagonal p_σ; let hτM := Matrix.diagonal p_τ
  discrWave1p1BVPAction T σ_τ σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₁ φ₁ -
    discrWave1p1BVPAction T σ_τ σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₂ φ₂ +
    m.lamT ⬝ᵥ (hσM *ᵥ (Pτ0 *ᵥ t₁ - ic.tIC)) + m.lamPhi ⬝ᵥ (hσM *ᵥ (Pτ0 *ᵥ φ₁ - ic.φIC)) +
    m.lamTildeT ⬝ᵥ (hσM *ᵥ (Pτ0 *ᵥ (Dt *ᵥ t₁) - ic.dtIC)) +
    m.lamTildePhi ⬝ᵥ (hσM *ᵥ (Pτ0 *ᵥ (Dt *ᵥ φ₁) - ic.dφIC)) +
    m.gamT ⬝ᵥ (hσM *ᵥ (Pτf *ᵥ t₁ - Pτf *ᵥ t₂)) + m.gamPhi ⬝ᵥ (hσM *ᵥ (Pτf *ᵥ φ₁ - Pτf *ᵥ φ₂)) +
    m.gamTildeT ⬝ᵥ (hσM *ᵥ (Pτf *ᵥ (Dt *ᵥ t₁) - Pτf *ᵥ (Dt *ᵥ t₂))) +
    m.gamTildePhi ⬝ᵥ (hσM *ᵥ (Pτf *ᵥ (Dt *ᵥ φ₁) - Pτf *ᵥ (Dt *ᵥ φ₂))) +
    m.kapPhi ⬝ᵥ (hτM *ᵥ (Pσ0 *ᵥ φ₁)) + m.kapTildePhi ⬝ᵥ (hτM *ᵥ (Pσf *ᵥ φ₁)) +
    m.xiPhi ⬝ᵥ (hτM *ᵥ (Pσ0 *ᵥ φ₂)) + m.xiTildePhi ⬝ᵥ (hτM *ᵥ (Pσf *ᵥ φ₂))

/-- Unregularized discrete Noether current `J^0` (`eq:dsicrNoetherl`, line 926). -/
noncomputable def discrWave1p1J0 {N_τ N_σ : ℕ} (T : ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (t φ : Fin (totVol (grid2D N_τ N_σ)) → ℝ) : Fin (totVol (grid2D N_τ N_σ)) → ℝ :=
  let td := axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ *ᵥ t
  let tp := axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ *ᵥ t
  let pd := axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ *ᵥ φ
  let pp := axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ *ᵥ φ
  fun k ↦ td k + (1 / T) * (pp k ^ 2 * td k - pd k * pp k * tp k)

/-- SAT-regularized temporal canonical momentum `J^0_reg` of `discrWave1p1BVPAction`. -/
noncomputable def discrWave1p1J0Reg {N_τ N_σ : ℕ} (T σ_τ σ_σ : ℝ)
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (tIC φIC : Fin N_σ → ℝ) (t φ : Fin (totVol (grid2D N_τ N_σ)) → ℝ) :
    Fin (totVol (grid2D N_τ N_σ)) → ℝ :=
  let p := weights2D p_τ p_σ
  let td := axisSatOp σ_τ p 0 D_τ (liftTauInit tIC) t
  let tp := axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ *ᵥ t
  let pd := axisSatOp σ_τ p 0 D_τ (liftTauInit φIC) φ
  let pp := axisSatOp σ_σ p 1 D_σ 0 φ
  fun k ↦ td k + (1 / T) * (pp k ^ 2 * td k - pd k * pp k * tp k)

/-- SAT-regularized spatial canonical momentum `J^1_reg` of `discrWave1p1BVPAction`. -/
noncomputable def discrWave1p1J1Reg {N_τ N_σ : ℕ} (T σ_τ σ_σ : ℝ)
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (tIC φIC : Fin N_σ → ℝ) (t φ : Fin (totVol (grid2D N_τ N_σ)) → ℝ) :
    Fin (totVol (grid2D N_τ N_σ)) → ℝ :=
  let p := weights2D p_τ p_σ
  let td := axisSatOp σ_τ p 0 D_τ (liftTauInit tIC) t
  let tp := axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ *ᵥ t
  let pd := axisSatOp σ_τ p 0 D_τ (liftTauInit φIC) φ
  let pp := axisSatOp σ_σ p 1 D_σ 0 φ
  fun k ↦ (1 / T) * (pd k ^ 2 * tp k - pd k * pp k * td k)

/-- Lagrange-multiplier-corrected discrete Noether charge `Q_t^L` (`eq:dsicrNoetherl`,
lines 926–928). -/
noncomputable def discrWave1p1NoetherCharge {N_τ N_σ : ℕ} (hτ : 0 < N_τ) (T : ℝ)
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (t₁ φ₁ : Fin (totVol (grid2D N_τ N_σ)) → ℝ) (lamTildeT gamTildeT : Fin N_σ → ℝ) : Fin N_τ → ℝ :=
  fun k ↦ spatialIntegrate (weights2D p_τ p_σ) (discrWave1p1J0 T D_τ D_σ t₁ φ₁) k +
    (p_σ ⬝ᵥ lamTildeT) * discreteDelta1D p_τ ⟨0, hτ⟩ k +
    (p_σ ⬝ᵥ gamTildeT) * discreteDelta1D p_τ ⟨N_τ - 1, by omega⟩ k

/-- Discrete Noether charge drift `ΔE[k] = Q_t^L[k] - Q_t^L[0]` (line 932). -/
noncomputable def discrWave1p1EnergyDrift {N_τ N_σ : ℕ} (hτ : 0 < N_τ) (T : ℝ)
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (t₁ φ₁ : Fin (totVol (grid2D N_τ N_σ)) → ℝ) (lamTildeT gamTildeT : Fin N_σ → ℝ) : Fin N_τ → ℝ :=
  let Q := discrWave1p1NoetherCharge hτ T p_τ p_σ D_τ D_σ t₁ φ₁ lamTildeT gamTildeT
  fun k ↦ Q k - Q ⟨0, hτ⟩

private lemma hasDerivAt_wave1p1Lagrangian_t (T td tp pd pp dtd dtp : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ wave1p1Lagrangian T (td + ε * dtd) (tp + ε * dtp) pd pp)
      ((td + (1 / T) * (pp ^ 2 * td - pd * pp * tp)) * dtd +
        ((1 / T) * (pd ^ 2 * tp - pd * pp * td)) * dtp) 0 := by
  have h1 := hasDerivAt_affine td dtd; have h2 := hasDerivAt_affine tp dtp
  have htot := ((h1.pow 2).add (((((h2.pow 2).sub_const 1).const_mul (pd ^ 2)).sub
    ((h1.mul h2).const_mul (2 * pd * pp))).add ((h1.pow 2).const_mul (pp ^ 2)) |>.const_mul
      (1 / T))).const_mul (1 / 2)
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ by
    rw [wave1p1Lagrangian_def]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)).congr_deriv ?_
  norm_num; ring

/-- Exact directional derivative of `discrWave1p1BVPAction` with respect to `t` along `δt`. -/
theorem hasDerivAt_discrWave1p1BVPAction_t {N_τ N_σ : ℕ} (T σ_τ σ_σ : ℝ)
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (tIC φIC : Fin N_σ → ℝ) (t δt φ : Fin (totVol (grid2D N_τ N_σ)) → ℝ) :
    let p := weights2D p_τ p_σ
    HasDerivAt (fun ε : ℝ ↦
        discrWave1p1BVPAction T σ_τ σ_σ p_τ p_σ D_τ D_σ tIC φIC (t + ε • δt) φ)
      (δt ⬝ᵥ ((axisSatDiffLinear σ_τ p 0 D_τ)ᵀ *ᵥ
          (multiQuadMatrix p *ᵥ discrWave1p1J0Reg T σ_τ σ_σ p_τ p_σ D_τ D_σ tIC φIC t φ) +
        (axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ)ᵀ *ᵥ
          (multiQuadMatrix p *ᵥ discrWave1p1J1Reg T σ_τ σ_σ p_τ p_σ D_τ D_σ tIC φIC t φ))) 0 := by
  intro p
  let L0 := axisSatDiffLinear σ_τ p 0 D_τ; let L1 := axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ
  let J0 := discrWave1p1J0Reg T σ_τ σ_σ p_τ p_σ D_τ D_σ tIC φIC t φ
  let J1 := discrWave1p1J1Reg T σ_τ σ_σ p_τ p_σ D_τ D_σ tIC φIC t φ
  rw [show (fun ε : ℝ ↦
        discrWave1p1BVPAction T σ_τ σ_σ p_τ p_σ D_τ D_σ tIC φIC (t + ε • δt) φ) =
      fun ε ↦ ∑ k : Fin (totVol (grid2D N_τ N_σ)), wave1p1Lagrangian T
          (axisSatOp σ_τ p 0 D_τ (liftTauInit tIC) t k + ε * (L0 *ᵥ δt) k)
          ((L1 *ᵥ t) k + ε * (L1 *ᵥ δt) k) (axisSatOp σ_τ p 0 D_τ (liftTauInit φIC) φ k)
          (axisSatOp σ_σ p 1 D_σ 0 φ k) * multiQuadWeights p k from funext fun ε ↦ by
    unfold discrWave1p1BVPAction; simp only [dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsat : axisSatOp σ_τ p 0 D_τ (liftTauInit tIC) (t + ε • δt) k =
        axisSatOp σ_τ p 0 D_τ (liftTauInit tIC) t k + ε * (L0 *ᵥ δt) k := by
      rw [axisSatOp_def, axisSatOp_def, Matrix.mulVec_add, Matrix.mulVec_smul]; simp [L0]; ring
    have hsp : (L1 *ᵥ (t + ε • δt)) k = (L1 *ᵥ t) k + ε * (L1 *ᵥ δt) k := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]; simp
    rw [hsat, hsp]]
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hasDerivAt_wave1p1Lagrangian_t T
      (axisSatOp σ_τ p 0 D_τ (liftTauInit tIC) t k) ((L1 *ᵥ t) k)
      (axisSatOp σ_τ p 0 D_τ (liftTauInit φIC) φ k) (axisSatOp σ_σ p 1 D_σ 0 φ k)
      ((L0 *ᵥ δt) k) ((L1 *ᵥ δt) k)).mul_const (multiQuadWeights p k)).congr_deriv ?_
  have hdot : ∀ (M : Matrix (Fin (totVol (grid2D N_τ N_σ))) (Fin (totVol (grid2D N_τ N_σ))) ℝ)
      (w : Fin (totVol (grid2D N_τ N_σ)) → ℝ),
      δt ⬝ᵥ (Mᵀ *ᵥ (multiQuadMatrix p *ᵥ w)) = ∑ k, w k * (M *ᵥ δt) k * multiQuadWeights p k :=
    fun M w ↦ by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct, multiQuadMatrix_def]
      simp_rw [Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [dotProduct_add, hdot L0 J0, hdot L1 J1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp [J0, J1, discrWave1p1J0Reg, discrWave1p1J1Reg]; ring

private lemma hasDerivAt_dot_diag_sub_left {n m : ℕ} (w a : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ) (x δ : Fin m → ℝ) (b : Fin n → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a ⬝ᵥ (Matrix.diagonal w *ᵥ (P *ᵥ (x + ε • δ) - b)))
      (a ⬝ᵥ (Matrix.diagonal w *ᵥ (P *ᵥ δ))) 0 := by
  rw [show (fun ε : ℝ ↦ a ⬝ᵥ (Matrix.diagonal w *ᵥ (P *ᵥ (x + ε • δ) - b))) =
      fun ε ↦ a ⬝ᵥ (Matrix.diagonal w *ᵥ (P *ᵥ x - b)) +
        ε * (a ⬝ᵥ (Matrix.diagonal w *ᵥ (P *ᵥ δ))) from funext fun ε ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_sub_right_comm, Matrix.mulVec_add,
      Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]]
  exact hasDerivAt_affine _ _

private lemma hasDerivAt_dot_diag_sub_right {n m : ℕ} (w a : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ) (x δ : Fin m → ℝ) (b : Fin n → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a ⬝ᵥ (Matrix.diagonal w *ᵥ (b - P *ᵥ (x + ε • δ))))
      (-(a ⬝ᵥ (Matrix.diagonal w *ᵥ (P *ᵥ δ)))) 0 := by
  rw [show (fun ε : ℝ ↦ a ⬝ᵥ (Matrix.diagonal w *ᵥ (b - P *ᵥ (x + ε • δ)))) =
      fun ε ↦ a ⬝ᵥ (Matrix.diagonal w *ᵥ (b - P *ᵥ x)) +
        ε * (-(a ⬝ᵥ (Matrix.diagonal w *ᵥ (P *ᵥ δ)))) from funext fun ε ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, sub_add_eq_sub_sub, Matrix.mulVec_sub,
      Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring]
  exact hasDerivAt_affine _ _

/-- Exact directional derivative of `discrWave1p1IBVPAction` with respect to `t₁` along `δt`. -/
theorem hasDerivAt_discrWave1p1IBVPAction_t1 {N_τ N_σ : ℕ} (hτ : 0 < N_τ) (hσ : 0 < N_σ)
    (T σ_τ σ_σ : ℝ) (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (ic : Wave1p1Cauchy N_σ) (t₁ δt t₂ φ₁ φ₂ : Fin (totVol (grid2D N_τ N_σ)) → ℝ)
    (m : Wave1p1Multipliers N_τ N_σ) :
    let p := weights2D p_τ p_σ; let Dt := axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ
    HasDerivAt (fun ε : ℝ ↦
        discrWave1p1IBVPAction hτ hσ T σ_τ σ_σ p_τ p_σ D_τ D_σ ic (t₁ + ε • δt) t₂ φ₁ φ₂ m)
      (δt ⬝ᵥ ((axisSatDiffLinear σ_τ p 0 D_τ)ᵀ *ᵥ
          (multiQuadMatrix p *ᵥ discrWave1p1J0Reg T σ_τ σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₁ φ₁) +
        (axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ)ᵀ *ᵥ
          (multiQuadMatrix p *ᵥ discrWave1p1J1Reg T σ_τ σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₁ φ₁)) +
        m.lamT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (projTau N_τ N_σ ⟨0, hτ⟩ *ᵥ δt)) +
        m.lamTildeT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (projTau N_τ N_σ ⟨0, hτ⟩ *ᵥ (Dt *ᵥ δt))) +
        m.gamT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (projTau N_τ N_σ ⟨N_τ - 1, by omega⟩ *ᵥ δt)) +
        m.gamTildeT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ
          (projTau N_τ N_σ ⟨N_τ - 1, by omega⟩ *ᵥ (Dt *ᵥ δt)))) 0 := by
  intro p Dt
  let P0 := projTau N_τ N_σ ⟨0, hτ⟩; let Pf := projTau N_τ N_σ ⟨N_τ - 1, by omega⟩
  have h1 := hasDerivAt_discrWave1p1BVPAction_t T σ_τ σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₁ δt φ₁
  have h2 := hasDerivAt_dot_diag_sub_left p_σ m.lamT P0 t₁ δt ic.tIC
  have h3 := hasDerivAt_dot_diag_sub_left p_σ m.lamTildeT (P0 * Dt) t₁ δt ic.dtIC
  have h4 := hasDerivAt_dot_diag_sub_left p_σ m.gamT Pf t₁ δt (Pf *ᵥ t₂)
  have h5 := hasDerivAt_dot_diag_sub_left p_σ m.gamTildeT (Pf * Dt) t₁ δt (Pf *ᵥ (Dt *ᵥ t₂))
  let C : ℝ := discrWave1p1IBVPAction hτ hσ T σ_τ σ_σ p_τ p_σ D_τ D_σ ic t₁ t₂ φ₁ φ₂ m -
    (discrWave1p1BVPAction T σ_τ σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₁ φ₁ +
      m.lamT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (P0 *ᵥ t₁ - ic.tIC)) +
      m.lamTildeT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (P0 *ᵥ (Dt *ᵥ t₁) - ic.dtIC)) +
      m.gamT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (Pf *ᵥ t₁ - Pf *ᵥ t₂)) +
      m.gamTildeT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (Pf *ᵥ (Dt *ᵥ t₁) - Pf *ᵥ (Dt *ᵥ t₂))))
  have htot := (((((h1.add h2).add h3).add h4).add h5).add (hasDerivAt_const (0 : ℝ) C))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · simp only [C, P0, Pf, Dt, discrWave1p1IBVPAction, Pi.add_apply, ← Matrix.mulVec_mulVec]; ring
  · simp only [p, P0, Pf, Dt, ← Matrix.mulVec_mulVec, add_zero]

/-- Exact directional derivative of `discrWave1p1IBVPAction` with respect to `t₂` along `δt`. -/
theorem hasDerivAt_discrWave1p1IBVPAction_t2 {N_τ N_σ : ℕ} (hτ : 0 < N_τ) (hσ : 0 < N_σ)
    (T σ_τ σ_σ : ℝ) (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (ic : Wave1p1Cauchy N_σ) (t₁ t₂ δt φ₁ φ₂ : Fin (totVol (grid2D N_τ N_σ)) → ℝ)
    (m : Wave1p1Multipliers N_τ N_σ) :
    let p := weights2D p_τ p_σ; let Dt := axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ
    HasDerivAt (fun ε : ℝ ↦
        discrWave1p1IBVPAction hτ hσ T σ_τ σ_σ p_τ p_σ D_τ D_σ ic t₁ (t₂ + ε • δt) φ₁ φ₂ m)
      (-(δt ⬝ᵥ ((axisSatDiffLinear σ_τ p 0 D_τ)ᵀ *ᵥ
          (multiQuadMatrix p *ᵥ discrWave1p1J0Reg T σ_τ σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₂ φ₂) +
        (axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ)ᵀ *ᵥ
          (multiQuadMatrix p *ᵥ discrWave1p1J1Reg T σ_τ σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₂ φ₂))) -
        m.gamT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (projTau N_τ N_σ ⟨N_τ - 1, by omega⟩ *ᵥ δt)) -
        m.gamTildeT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ
          (projTau N_τ N_σ ⟨N_τ - 1, by omega⟩ *ᵥ (Dt *ᵥ δt)))) 0 := by
  intro p Dt
  let Pf := projTau N_τ N_σ ⟨N_τ - 1, by omega⟩
  have h1 :=
    (hasDerivAt_discrWave1p1BVPAction_t T σ_τ σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₂ δt φ₂).neg
  have h2 := hasDerivAt_dot_diag_sub_right p_σ m.gamT Pf t₂ δt (Pf *ᵥ t₁)
  have h3 := hasDerivAt_dot_diag_sub_right p_σ m.gamTildeT (Pf * Dt) t₂ δt (Pf *ᵥ (Dt *ᵥ t₁))
  let C : ℝ := discrWave1p1IBVPAction hτ hσ T σ_τ σ_σ p_τ p_σ D_τ D_σ ic t₁ t₂ φ₁ φ₂ m -
    (-discrWave1p1BVPAction T σ_τ σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₂ φ₂ +
      m.gamT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (Pf *ᵥ t₁ - Pf *ᵥ t₂)) +
      m.gamTildeT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (Pf *ᵥ (Dt *ᵥ t₁) - Pf *ᵥ (Dt *ᵥ t₂))))
  have htot := (((h1.add h2).add h3).add (hasDerivAt_const (0 : ℝ) C))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · simp only [C, Pf, Dt, discrWave1p1IBVPAction, Pi.add_apply, Pi.neg_apply,
      ← Matrix.mulVec_mulVec]; ring
  · simp only [p, Pf, Dt, ← Matrix.mulVec_mulVec]; ring

private lemma sat_transpose_mul_multiQuadMatrix_tau {N_τ N_σ : ℕ} (hNτ : 2 ≤ N_τ)
    {p_τ : Fin N_τ → ℝ} (p_σ : Fin N_σ → ℝ) (hp_τ : ∀ k, p_τ k ≠ 0)
    {D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ}
    (hsbp : stiffnessMatrix p_τ D_τ + (stiffnessMatrix p_τ D_τ)ᵀ = sbpBoundaryOp N_τ) :
    let p := weights2D p_τ p_σ
    (axisSatDiffLinear 1 p 0 D_τ)ᵀ * multiQuadMatrix p =
      multiQuadMatrix (Function.update p 0 (fun _ ↦ 1)) *
          axisBoundaryAt (grid2D N_τ N_σ) 0 (⟨N_τ - 1, by omega⟩ : Fin N_τ) -
        multiQuadMatrix p * axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ := by
  intro p
  have h1 : (axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ)ᵀ * multiQuadMatrix p +
      multiQuadMatrix p * axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ =
      multiQuadMatrix (Function.update p 0 (fun _ ↦ 1)) *
        (axisBoundaryAt (grid2D N_τ N_σ) 0 (⟨N_τ - 1, by omega⟩ : Fin N_τ) -
          axisBoundaryAt (grid2D N_τ N_σ) 0 (⟨0, by omega⟩ : Fin N_τ)) :=
    transpose_axisDiffMatrix_mul_multiQuadMatrix_add (p := p) 0 hNτ hsbp
  have hpen : (axisSatPenalty 1 p 0)ᵀ * multiQuadMatrix p =
      multiQuadMatrix (Function.update p 0 (fun _ ↦ 1)) *
        axisBoundaryAt (grid2D N_τ N_σ) 0 (⟨0, by omega⟩ : Fin N_τ) := by
    rw [axisSatPenalty_transpose]; ext r c
    rw [multiQuadMatrix_def, multiQuadMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
      axisSatPenalty_apply, axisBoundaryAt_apply]
    by_cases hrc : r = c
    · subst hrc
      by_cases hr0 : ((Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm r 0).1 = 0
      · have hfin : (Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm r 0 =
            (⟨0, by omega⟩ : Fin N_τ) := Fin.ext hr0
        simp only [hfin, and_self, ↓reduceIte, one_mul, mul_one]
        rw [multiQuadWeights_apply, multiQuadWeights_apply,
          Fin.prod_univ_two (f := fun a ↦ p a ((Matrix.lexMultiIndexEquiv _).symm r a)),
          Fin.prod_univ_two (f := fun a ↦
            Function.update p 0 (fun _ ↦ 1) a ((Matrix.lexMultiIndexEquiv _).symm r a))]
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          one_mul]
        rw [hfin, ← mul_assoc, inv_mul_cancel₀ (hp_τ _), one_mul]
      · have hfin : (Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ)).symm r 0 ≠
            (⟨0, by omega⟩ : Fin N_τ) := fun h ↦ hr0 (congrArg Fin.val h)
        simp [hr0, hfin]
    · simp [hrc]
  rw [axisSatDiffLinear_def, Matrix.transpose_add, Matrix.add_mul, hpen, eq_sub_of_add_eq h1,
    Matrix.mul_sub]; abel

private lemma dotProduct_sliceTimeLift_transpose_sat_tau {N_τ N_σ : ℕ} (hNτ : 2 ≤ N_τ)
    {p_τ : Fin N_τ → ℝ} (p_σ : Fin N_σ → ℝ) (hp_τ : ∀ k, p_τ k ≠ 0)
    {D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ}
    (hsbp : stiffnessMatrix p_τ D_τ + (stiffnessMatrix p_τ D_τ)ᵀ = sbpBoundaryOp N_τ)
    (u : Fin (totVol (grid2D N_τ N_σ)) → ℝ) (k₀ : Fin N_τ) :
    let p := weights2D p_τ p_σ
    sliceTimeLift (grid2D N_τ N_σ) k₀ ⬝ᵥ ((axisSatDiffLinear 1 p 0 D_τ)ᵀ *ᵥ
        (multiQuadMatrix p *ᵥ u)) =
      (if k₀ = ⟨N_τ - 1, by omega⟩ then
        spatialIntegrate p u (⟨N_τ - 1, by omega⟩ : Fin N_τ) else 0) -
        p_τ k₀ * (D_τ *ᵥ spatialIntegrate p u) k₀ := by
  intro p
  rw [Matrix.mulVec_mulVec, sat_transpose_mul_multiQuadMatrix_tau hNτ p_σ hp_τ hsbp,
    Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_sliceTimeLift_multiQuadMatrix p k₀, spatialIntegrate_axisDiffMatrix_zero]; congr 1
  rw [dotProduct_sliceTimeLift_multiQuadMatrix (Function.update p 0 (fun _ ↦ 1)) k₀,
    Function.update_self, one_mul, spatialIntegrate_apply]
  let e : (∀ a : Fin 1, Fin (grid2D N_τ N_σ a.succ)) ≃ Fin N_σ :=
    { toFun f := f 0, invFun j a := match a with | ⟨0, _⟩ => j
      left_inv f := by ext a; fin_cases a; rfl, right_inv _ := rfl }
  have hsum : (∑ idx' : (∀ a : Fin 1, Fin (grid2D N_τ N_σ a.succ)),
        (∏ a : Fin 1, Function.update p 0 (fun _ ↦ 1) a.succ (idx' a)) *
          (axisBoundaryAt (grid2D N_τ N_σ) 0 (⟨N_τ - 1, by omega⟩ : Fin N_τ) *ᵥ u)
            (Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ) (Fin.cons k₀ idx'))) =
      ∑ j : Fin N_σ, p_σ j * (if k₀ = ⟨N_τ - 1, by omega⟩ then u (idx2D k₀ j) else 0) := by
    refine Fintype.sum_equiv e _ _ fun f ↦ ?_
    rw [Fin.prod_univ_one, Function.update_of_ne (by decide : (0 : Fin 1).succ ≠ 0)]; congr 1
    rw [show Matrix.lexMultiIndexEquiv (grid2D N_τ N_σ) (Fin.cons k₀ f) = idx2D k₀ (e f) from by
      unfold idx2D; congr 1; ext a; fin_cases a <;> rfl]
    simp only [Matrix.mulVec, dotProduct, axisBoundaryAt_apply]
    rw [Finset.sum_eq_single (idx2D k₀ (e f))]
    · unfold idx2D; simp only [Equiv.symm_apply_apply, true_and]; split_ifs <;> simp
    · intro c _ hc; simp [hc.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum, spatialIntegrate_weights2D_apply]; split_ifs with hk
  · subst hk; rfl
  · simp

private lemma projTau_sliceTimeLift_dot {N_τ N_σ : ℕ} (p_σ a : Fin N_σ → ℝ) (i k₀ : Fin N_τ) :
    a ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (projTau N_τ N_σ i *ᵥ sliceTimeLift (grid2D N_τ N_σ) k₀)) =
      if k₀ = i then p_σ ⬝ᵥ a else 0 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, projTau_mulVec_apply, sliceTimeLift_apply]
  split_ifs with h
  · subst h; refine Finset.sum_congr rfl fun j _ ↦ ?_; unfold idx2D; simp [mul_comm]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_; unfold idx2D; simp [Ne.symm h]

private lemma projTau_Dt_sliceTimeLift_dot {N_τ N_σ : ℕ} (p_σ a : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (i k₀ : Fin N_τ) :
    a ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (projTau N_τ N_σ i *ᵥ
        (axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ *ᵥ sliceTimeLift (grid2D N_τ N_σ) k₀))) =
      D_τ i k₀ * (p_σ ⬝ᵥ a) := by
  have hDt : ∀ j : Fin N_σ,
      (axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ *ᵥ sliceTimeLift (grid2D N_τ N_σ) k₀) (idx2D i j) =
        D_τ i k₀ := fun j ↦ by
    rw [sliceTimeLift_eq_iteratedSemiTensorVec, axisDiffMatrix_mulVec_iteratedSemiTensorVec,
      Function.update_self, idx2D, Matrix.iteratedSemiTensorVec_lexMultiIndexEquiv,
      Fin.prod_univ_two]
    simp
  simp only [dotProduct, Matrix.mulVec_diagonal, projTau_mulVec_apply, hDt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma eq_zero_of_affine_dot_diag {n : ℕ} {w v : Fin n → ℝ} (hw : ∀ i, w i ≠ 0)
    {F : (Fin n → ℝ) → ℝ → ℝ} (hF : ∀ δ ε, F δ ε = F δ 0 + ε * (δ ⬝ᵥ (Matrix.diagonal w *ᵥ v)))
    (hstat : ∀ δ, HasDerivAt (F δ) 0 0) : v = 0 := by
  ext i
  have hhd : HasDerivAt (F (Pi.single i 1))
      (Pi.single i (1 : ℝ) ⬝ᵥ (Matrix.diagonal w *ᵥ v)) 0 := by
    rw [show F (Pi.single i 1) = fun ε ↦ F (Pi.single i 1) 0 +
      ε * (Pi.single i (1 : ℝ) ⬝ᵥ (Matrix.diagonal w *ᵥ v)) from funext (hF _)]
    exact hasDerivAt_affine _ _
  have hi : Pi.single i (1 : ℝ) ⬝ᵥ (Matrix.diagonal w *ᵥ v) = 0 := hhd.unique (hstat _)
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
  exact (mul_eq_zero.mp hi).resolve_left (hw i)

/-- **Exact discrete Noether charge conservation theorem (`eq:discrEsim`–`eq:dsicrNoetherl`)**:
at any physical-limit critical point (`t₁ = t₂`, `φ₁ = φ₂`, stationary w.r.t. `t₁`, `t₂`, and
`lamT`, `lamPhi`, `kapPhi`) with `σ_τ = 1`, diagonal-norm SBP `D_τ` (`2 ≤ N_τ`, `D_τ 0 1 ≠ 0`,
truncated kernel `⊆ const`), and `D_σ *ᵥ 1 = 0`:
(1) `J0Reg = J0`, (2) `p_σ ⬝ᵥ lamTildeT = 0` and `p_σ ⬝ᵥ lamT = 0`,
(3) `(D_τ *ᵥ Q_t^L) k = 0` for all `k < N_τ - 1`, and
(4) `discrWave1p1EnergyDrift = 0` (`Q_t^L k = Q_t^L 0` for all `k`). -/
theorem discrWave1p1NoetherCharge_const_of_stationary {N_τ N_σ : ℕ}
    (hNτ : 2 ≤ N_τ) (hσ : 0 < N_σ) (T σ_σ : ℝ)
    {p_τ : Fin N_τ → ℝ} {p_σ : Fin N_σ → ℝ} (hp_τ : ∀ k, p_τ k ≠ 0) (hp_σ : ∀ j, p_σ j ≠ 0)
    {D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ} {D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ}
    (hsbp : stiffnessMatrix p_τ D_τ + (stiffnessMatrix p_τ D_τ)ᵀ = sbpBoundaryOp N_τ)
    (hDτ01 : D_τ ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0) (hDσ1 : D_σ *ᵥ (fun _ ↦ 1) = 0)
    (hker : ∀ u : Fin N_τ → ℝ, (∀ k : Fin N_τ, k.1 < N_τ - 1 → (D_τ *ᵥ u) k = 0) →
      ∀ k : Fin N_τ, u k = u ⟨0, by omega⟩)
    (ic : Wave1p1Cauchy N_σ) (t₁ φ₁ : Fin (totVol (grid2D N_τ N_σ)) → ℝ)
    (m : Wave1p1Multipliers N_τ N_σ)
    (hstat_t1 : ∀ δt, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) hσ T 1 σ_σ
      p_τ p_σ D_τ D_σ ic (t₁ + ε • δt) t₁ φ₁ φ₁ m) 0 0)
    (hstat_t2 : ∀ δt, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) hσ T 1 σ_σ
      p_τ p_σ D_τ D_σ ic t₁ (t₁ + ε • δt) φ₁ φ₁ m) 0 0)
    (hstat_lamT : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) hσ T 1 σ_σ
      p_τ p_σ D_τ D_σ ic t₁ t₁ φ₁ φ₁ { m with lamT := m.lamT + ε • δ }) 0 0)
    (hstat_lamPhi : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) hσ T 1 σ_σ
      p_τ p_σ D_τ D_σ ic t₁ t₁ φ₁ φ₁ { m with lamPhi := m.lamPhi + ε • δ }) 0 0)
    (hstat_kapPhi : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) hσ T 1 σ_σ
      p_τ p_σ D_τ D_σ ic t₁ t₁ φ₁ φ₁ { m with kapPhi := m.kapPhi + ε • δ }) 0 0) :
    let hτ : 0 < N_τ := by omega
    let Q := discrWave1p1NoetherCharge hτ T p_τ p_σ D_τ D_σ t₁ φ₁ m.lamTildeT m.gamTildeT
    discrWave1p1J0Reg T 1 σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₁ φ₁ =
        discrWave1p1J0 T D_τ D_σ t₁ φ₁ ∧
      p_σ ⬝ᵥ m.lamTildeT = 0 ∧ p_σ ⬝ᵥ m.lamT = 0 ∧
      (∀ k : Fin N_τ, k.1 < N_τ - 1 → (D_τ *ᵥ Q) k = 0) ∧
      discrWave1p1EnergyDrift hτ T p_τ p_σ D_τ D_σ t₁ φ₁ m.lamTildeT m.gamTildeT = 0 := by
  intro hτ Q
  let N := grid2D N_τ N_σ; let p := weights2D p_τ p_σ
  let J0 := discrWave1p1J0 T D_τ D_σ t₁ φ₁
  let S : Fin N_τ → ℝ := spatialIntegrate p J0; let kf : Fin N_τ := ⟨N_τ - 1, by omega⟩
  have hinit_t : projTau N_τ N_σ ⟨0, hτ⟩ *ᵥ t₁ = ic.tIC :=
    sub_eq_zero.mp <| eq_zero_of_affine_dot_diag hp_σ (fun δ ε ↦ by
      simp only [discrWave1p1IBVPAction, add_dotProduct, smul_dotProduct, smul_eq_mul, zero_smul,
        add_zero]; ring) hstat_lamT
  have hinit_φ : projTau N_τ N_σ ⟨0, hτ⟩ *ᵥ φ₁ = ic.φIC :=
    sub_eq_zero.mp <| eq_zero_of_affine_dot_diag hp_σ (fun δ ε ↦ by
      simp only [discrWave1p1IBVPAction, add_dotProduct, smul_dotProduct, smul_eq_mul, zero_smul,
        add_zero]; ring) hstat_lamPhi
  have hbnd_φ : projSigma N_τ N_σ ⟨0, hσ⟩ *ᵥ φ₁ = 0 :=
    eq_zero_of_affine_dot_diag hp_τ (fun δ ε ↦ by
      simp only [discrWave1p1IBVPAction, add_dotProduct, smul_dotProduct, smul_eq_mul, zero_smul,
        add_zero]; ring) hstat_kapPhi
  have hJ0_eq : discrWave1p1J0Reg T 1 σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₁ φ₁ = J0 := by
    dsimp only [discrWave1p1J0Reg, J0, discrWave1p1J0]
    rw [axisSatOp_tau_eq_axisDiffMatrix hτ 1 p_τ p_σ D_τ hinit_t,
      axisSatOp_tau_eq_axisDiffMatrix hτ 1 p_τ p_σ D_τ hinit_φ,
      axisSatOp_sigma_eq_axisDiffMatrix hσ σ_σ p_τ p_σ D_σ hbnd_φ]
  have hsp : ∀ k₀ : Fin N_τ, sliceTimeLift N k₀ ⬝ᵥ
      ((axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ)ᵀ *ᵥ
        (multiQuadMatrix p *ᵥ discrWave1p1J1Reg T 1 σ_σ p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₁ φ₁)) = 0 :=
    fun k₀ ↦ dotProduct_sliceTimeLift_transpose_axisDiff_spatial N (0 : Fin 1) hDσ1 k₀ _
  have heq_t1 : ∀ k₀ : Fin N_τ,
      (if k₀ = kf then S kf else 0) - p_τ k₀ * (D_τ *ᵥ S) k₀ +
        (if k₀ = ⟨0, hτ⟩ then p_σ ⬝ᵥ m.lamT else 0) + D_τ ⟨0, hτ⟩ k₀ * (p_σ ⬝ᵥ m.lamTildeT) +
        (if k₀ = kf then p_σ ⬝ᵥ m.gamT else 0) + D_τ kf k₀ * (p_σ ⬝ᵥ m.gamTildeT) = 0 := fun k₀ ↦ by
    have h := (hasDerivAt_discrWave1p1IBVPAction_t1 hτ hσ T 1 σ_σ p_τ p_σ D_τ D_σ ic t₁
      (sliceTimeLift N k₀) t₁ φ₁ φ₁ m).unique (hstat_t1 (sliceTimeLift N k₀))
    rw [dotProduct_add, hJ0_eq, hsp k₀, add_zero,
      dotProduct_sliceTimeLift_transpose_sat_tau hNτ p_σ hp_τ hsbp, projTau_sliceTimeLift_dot,
      projTau_Dt_sliceTimeLift_dot, projTau_sliceTimeLift_dot, projTau_Dt_sliceTimeLift_dot] at h
    exact h
  have heq_t2 : ∀ k₀ : Fin N_τ,
      -((if k₀ = kf then S kf else 0) - p_τ k₀ * (D_τ *ᵥ S) k₀) -
        (if k₀ = kf then p_σ ⬝ᵥ m.gamT else 0) - D_τ kf k₀ * (p_σ ⬝ᵥ m.gamTildeT) = 0 := fun k₀ ↦ by
    have h := (hasDerivAt_discrWave1p1IBVPAction_t2 hτ hσ T 1 σ_σ p_τ p_σ D_τ D_σ ic t₁ t₁
      (sliceTimeLift N k₀) φ₁ φ₁ m).unique (hstat_t2 (sliceTimeLift N k₀))
    rw [dotProduct_add, hJ0_eq, hsp k₀, add_zero,
      dotProduct_sliceTimeLift_transpose_sat_tau hNτ p_σ hp_τ hsbp,
      projTau_sliceTimeLift_dot, projTau_Dt_sliceTimeLift_dot] at h; exact h
  have hsum : ∀ k₀ : Fin N_τ,
      (if k₀ = ⟨0, hτ⟩ then p_σ ⬝ᵥ m.lamT else 0) + D_τ ⟨0, hτ⟩ k₀ * (p_σ ⬝ᵥ m.lamTildeT) = 0 :=
    fun k₀ ↦ by linarith [heq_t1 k₀, heq_t2 k₀]
  have hlamTilde : p_σ ⬝ᵥ m.lamTildeT = 0 := by
    have h1 := hsum ⟨1, by omega⟩
    have h10 : (⟨1, by omega⟩ : Fin N_τ) ≠ ⟨0, hτ⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    simp only [h10, ↓reduceIte, zero_add] at h1; exact (mul_eq_zero.mp h1).resolve_left hDτ01
  have hlamT : p_σ ⬝ᵥ m.lamT = 0 := by
    have h0 := hsum ⟨0, hτ⟩; simp only [↓reduceIte, hlamTilde, mul_zero, add_zero] at h0; exact h0
  have hDQ : ∀ k₀ : Fin N_τ, k₀.1 < N_τ - 1 → (D_τ *ᵥ Q) k₀ = 0 := fun k₀ hk₀ ↦ by
    have hne : k₀ ≠ kf := fun h ↦ by have := congrArg Fin.val h; dsimp [kf] at this; omega
    have h1 := heq_t1 k₀; simp only [hne, ↓reduceIte, hlamTilde, hlamT, ite_self] at h1
    have hQ_eq : Q = S + (p_σ ⬝ᵥ m.gamTildeT) • discreteDelta1D p_τ kf := by
      ext k; dsimp [Q, discrWave1p1NoetherCharge, S, J0, p, kf]; simp [hlamTilde]
    have hsbp_e := congrFun (congrFun hsbp k₀) kf
    rw [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply,
      sbpBoundaryOp_apply_of_ne hNτ hne] at hsbp_e
    have hdelta : p_τ k₀ * (D_τ *ᵥ discreteDelta1D p_τ kf) k₀ = -D_τ kf k₀ := by
      have hmv : (D_τ *ᵥ discreteDelta1D p_τ kf) k₀ = D_τ k₀ kf * (p_τ kf)⁻¹ := by
        simp only [Matrix.mulVec, dotProduct, discreteDelta1D_apply]
        rw [Finset.sum_eq_single kf (fun j _ hj ↦ by simp [hj])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
      rw [hmv, ← mul_assoc, show p_τ k₀ * D_τ k₀ kf = -(p_τ kf * D_τ kf k₀) by linarith, neg_mul,
        mul_right_comm, mul_inv_cancel₀ (hp_τ kf), one_mul]
    have hmul : p_τ k₀ * (D_τ *ᵥ Q) k₀ = 0 := by
      rw [hQ_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, mul_left_comm, hdelta]; linarith
    exact (mul_eq_zero.mp hmul).resolve_left (hp_τ k₀)
  refine ⟨hJ0_eq, hlamTilde, hlamT, hDQ, ?_⟩
  ext k; simp only [discrWave1p1EnergyDrift, Pi.zero_apply]; exact sub_eq_zero.mpr (hker Q hDQ k)

/-- **Exact discrete Noether charge conservation for `SBP121`** (`2 ≤ N_τ`, `2 ≤ N_σ`, `0 < Δ_τ`,
`0 < Δ_σ`, `fig:NoetherChargeNt60`). -/
theorem discrWave1p1NoetherCharge_const_sbp121 {N_τ N_σ : ℕ}
    (hNτ : 2 ≤ N_τ) (hNσ : 2 ≤ N_σ) {Δ_τ Δ_σ : ℝ} (hΔτ : 0 < Δ_τ) (hΔσ : 0 < Δ_σ) (T σ_σ : ℝ)
    (ic : Wave1p1Cauchy N_σ) (t₁ φ₁ : Fin (totVol (grid2D N_τ N_σ)) → ℝ)
    (m : Wave1p1Multipliers N_τ N_σ)
    (hstat_t1 : ∀ δt, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) (by omega) T 1 σ_σ
      (sbp121Weights Δ_τ N_τ) (sbp121Weights Δ_σ N_σ) (sbp121Diff Δ_τ N_τ) (sbp121Diff Δ_σ N_σ)
      ic (t₁ + ε • δt) t₁ φ₁ φ₁ m) 0 0)
    (hstat_t2 : ∀ δt, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) (by omega) T 1 σ_σ
      (sbp121Weights Δ_τ N_τ) (sbp121Weights Δ_σ N_σ) (sbp121Diff Δ_τ N_τ) (sbp121Diff Δ_σ N_σ)
      ic t₁ (t₁ + ε • δt) φ₁ φ₁ m) 0 0)
    (hstat_lamT : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) (by omega) T 1 σ_σ
      (sbp121Weights Δ_τ N_τ) (sbp121Weights Δ_σ N_σ) (sbp121Diff Δ_τ N_τ) (sbp121Diff Δ_σ N_σ)
      ic t₁ t₁ φ₁ φ₁ { m with lamT := m.lamT + ε • δ }) 0 0)
    (hstat_lamPhi : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) (by omega) T 1
      σ_σ (sbp121Weights Δ_τ N_τ) (sbp121Weights Δ_σ N_σ) (sbp121Diff Δ_τ N_τ) (sbp121Diff Δ_σ N_σ)
      ic t₁ t₁ φ₁ φ₁ { m with lamPhi := m.lamPhi + ε • δ }) 0 0)
    (hstat_kapPhi : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) (by omega) T 1
      σ_σ (sbp121Weights Δ_τ N_τ) (sbp121Weights Δ_σ N_σ) (sbp121Diff Δ_τ N_τ) (sbp121Diff Δ_σ N_σ)
      ic t₁ t₁ φ₁ φ₁ { m with kapPhi := m.kapPhi + ε • δ }) 0 0) :
    discrWave1p1EnergyDrift (by omega) T (sbp121Weights Δ_τ N_τ) (sbp121Weights Δ_σ N_σ)
      (sbp121Diff Δ_τ N_τ) (sbp121Diff Δ_σ N_σ) t₁ φ₁ m.lamTildeT m.gamTildeT = 0 :=
  (discrWave1p1NoetherCharge_const_of_stationary hNτ (by omega) T σ_σ
    (fun k ↦ (sbp121Weights_pos hΔτ N_τ k).ne') (fun j ↦ (sbp121Weights_pos hΔσ N_σ j).ne')
    (sbp121_sbp_eq Δ_τ hNτ hΔτ.ne') (sbp121Diff_zero_one_ne_zero hΔτ.ne' hNτ)
    (sbp121Diff_mulVec_one Δ_σ hNσ) (fun _ hu ↦ eq_const_of_sbp121Diff_init_zero hΔτ.ne' hNτ hu)
    ic t₁ φ₁ m hstat_t1 hstat_t2 hstat_lamT hstat_lamPhi hstat_kapPhi).2.2.2.2

/-- **Exact discrete Noether charge conservation for `SBP242`** (`8 ≤ N_τ`, `8 ≤ N_σ`, `0 < Δ_τ`,
`0 < Δ_σ`, `fig:Noether42`, lines 1106–1112). -/
theorem discrWave1p1NoetherCharge_const_sbp242 {N_τ N_σ : ℕ}
    (hNτ : 8 ≤ N_τ) (hNσ : 8 ≤ N_σ) {Δ_τ Δ_σ : ℝ} (hΔτ : 0 < Δ_τ) (hΔσ : 0 < Δ_σ) (T σ_σ : ℝ)
    (ic : Wave1p1Cauchy N_σ) (t₁ φ₁ : Fin (totVol (grid2D N_τ N_σ)) → ℝ)
    (m : Wave1p1Multipliers N_τ N_σ)
    (hstat_t1 : ∀ δt, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) (by omega) T 1 σ_σ
      (sbp242Weights Δ_τ N_τ) (sbp242Weights Δ_σ N_σ) (sbp242Diff Δ_τ N_τ) (sbp242Diff Δ_σ N_σ)
      ic (t₁ + ε • δt) t₁ φ₁ φ₁ m) 0 0)
    (hstat_t2 : ∀ δt, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) (by omega) T 1 σ_σ
      (sbp242Weights Δ_τ N_τ) (sbp242Weights Δ_σ N_σ) (sbp242Diff Δ_τ N_τ) (sbp242Diff Δ_σ N_σ)
      ic t₁ (t₁ + ε • δt) φ₁ φ₁ m) 0 0)
    (hstat_lamT : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) (by omega) T 1 σ_σ
      (sbp242Weights Δ_τ N_τ) (sbp242Weights Δ_σ N_σ) (sbp242Diff Δ_τ N_τ) (sbp242Diff Δ_σ N_σ)
      ic t₁ t₁ φ₁ φ₁ { m with lamT := m.lamT + ε • δ }) 0 0)
    (hstat_lamPhi : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) (by omega) T 1
      σ_σ (sbp242Weights Δ_τ N_τ) (sbp242Weights Δ_σ N_σ) (sbp242Diff Δ_τ N_τ) (sbp242Diff Δ_σ N_σ)
      ic t₁ t₁ φ₁ φ₁ { m with lamPhi := m.lamPhi + ε • δ }) 0 0)
    (hstat_kapPhi : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by omega) (by omega) T 1
      σ_σ (sbp242Weights Δ_τ N_τ) (sbp242Weights Δ_σ N_σ) (sbp242Diff Δ_τ N_τ) (sbp242Diff Δ_σ N_σ)
      ic t₁ t₁ φ₁ φ₁ { m with kapPhi := m.kapPhi + ε • δ }) 0 0) :
    discrWave1p1EnergyDrift (by omega) T (sbp242Weights Δ_τ N_τ) (sbp242Weights Δ_σ N_σ)
      (sbp242Diff Δ_τ N_τ) (sbp242Diff Δ_σ N_σ) t₁ φ₁ m.lamTildeT m.gamTildeT = 0 :=
  (discrWave1p1NoetherCharge_const_of_stationary (by omega) (by omega) T σ_σ
    (fun k ↦ (sbp242Weights_pos hΔτ N_τ k).ne') (fun j ↦ (sbp242Weights_pos hΔσ N_σ j).ne')
    (sbp242_sbp_eq Δ_τ hNτ hΔτ.ne') (sbp242Diff_zero_one_ne_zero hΔτ.ne' hNτ)
    (sbp242Diff_mulVec_one Δ_σ hNσ) (fun _ hu ↦ eq_const_of_sbp242Diff_init_zero hΔτ.ne' hNτ hu)
    ic t₁ φ₁ m hstat_t1 hstat_t2 hstat_lamT hstat_lamPhi hstat_kapPhi).2.2.2.2

/-- **Non-degenerate `4 × 3` `SBP121` critical-point witness**: explicit nontrivial solution on
`grid2D 4 3` with non-constant `t(k, j) = (5/2) * k`, nonzero Dirichlet field `φ(k, j) = ![0, 1, 0]`
`j`, and exact boundary multiplier `gamT = ![-5, -5/2, -5]`, jointly satisfying all 5 stationarity
hypotheses of `discrWave1p1NoetherCharge_const_sbp121` with conserved nonzero charge
`Q_t^L k = 15 / 2 ≠ 0`. -/
theorem discrWave1p1_sbp121_witness :
    let p_τ := sbp121Weights 1 4; let p_σ := sbp121Weights 1 3
    let D_τ := sbp121Diff 1 4; let D_σ := sbp121Diff 1 3
    let ic : Wave1p1Cauchy 3 := ⟨0, fun _ ↦ 5 / 2, ![0, 1, 0], 0⟩
    let m : Wave1p1Multipliers 4 3 := ⟨0, 0, 0, 0, ![-5, -5 / 2, -5], 0, 0, 0, 0, 0, 0, 0⟩
    let t₁ : Fin (totVol (grid2D 4 3)) → ℝ := fun idx ↦
      (5 / 2 : ℝ) * (((Matrix.lexMultiIndexEquiv (grid2D 4 3)).symm idx 0).1 : ℝ)
    let φ₁ : Fin (totVol (grid2D 4 3)) → ℝ := fun idx ↦
      (![0, 1, 0] : Fin 3 → ℝ) ((Matrix.lexMultiIndexEquiv (grid2D 4 3)).symm idx 1)
    t₁ (idx2D ⟨0, by decide⟩ ⟨0, by decide⟩) ≠ t₁ (idx2D ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
      φ₁ (idx2D ⟨0, by decide⟩ ⟨1, by decide⟩) ≠ 0 ∧
      discrWave1p1EnergyDrift (by decide) 1 p_τ p_σ D_τ D_σ t₁ φ₁ m.lamTildeT m.gamTildeT = 0 ∧
      (∀ k : Fin 4,
        discrWave1p1NoetherCharge (by decide) 1 p_τ p_σ D_τ D_σ t₁ φ₁ m.lamTildeT m.gamTildeT k =
          15 / 2) ∧
      (∀ δt, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by decide) (by decide) 1 1 1
        p_τ p_σ D_τ D_σ ic (t₁ + ε • δt) t₁ φ₁ φ₁ m) 0 0) ∧
      (∀ δt, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by decide) (by decide) 1 1 1
        p_τ p_σ D_τ D_σ ic t₁ (t₁ + ε • δt) φ₁ φ₁ m) 0 0) := by
  intro p_τ p_σ D_τ D_σ ic m t₁ φ₁
  have hpτ : ∀ k, p_τ k ≠ 0 := fun k ↦ (sbp121Weights_pos one_pos 4 k).ne'
  have ht_tens : t₁ = Matrix.iteratedSemiTensorVec (fun a : Fin 2 ↦ match a with
      | ⟨0, _⟩ => (5 / 2 : ℝ) • uniformGridStep 0 1 4 | ⟨1, _⟩ => fun _ : Fin 3 ↦ (1 : ℝ)) := by
    ext idx; rw [Matrix.iteratedSemiTensorVec_apply, Fin.prod_univ_two]; simp [t₁, mul_comm]
  have hφ_tens : φ₁ = Matrix.iteratedSemiTensorVec (fun a : Fin 2 ↦ match a with
      | ⟨0, _⟩ => fun _ : Fin 4 ↦ (1 : ℝ) | ⟨1, _⟩ => (![0, 1, 0] : Fin 3 → ℝ)) := by
    ext idx; rw [Matrix.iteratedSemiTensorVec_apply, Fin.prod_univ_two]; simp [φ₁]
  have hDt_t : axisDiffMatrix (grid2D 4 3) 0 D_τ *ᵥ t₁ = fun _ ↦ 5 / 2 := by
    rw [ht_tens, axisDiffMatrix_mulVec_iteratedSemiTensorVec]
    have hdu : D_τ *ᵥ ((5 / 2 : ℝ) • uniformGridStep 0 1 4) = fun _ ↦ 5 / 2 := by
      rw [Matrix.mulVec_smul, sbp121Diff_mulVec_uniformGridStep 0 1 (by decide) one_ne_zero]
      ext k; simp
    ext idx; rw [Matrix.iteratedSemiTensorVec_apply, Fin.prod_univ_two]; simp [hdu]
  have hDs_t : axisDiffMatrix (grid2D 4 3) 1 D_σ *ᵥ t₁ = 0 := by
    rw [ht_tens, axisDiffMatrix_mulVec_iteratedSemiTensorVec]
    have hd1 : D_σ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := sbp121Diff_mulVec_one 1 (by decide)
    ext idx; rw [Matrix.iteratedSemiTensorVec_apply, Fin.prod_univ_two]; simp [hd1]
  have hDt_φ : axisDiffMatrix (grid2D 4 3) 0 D_τ *ᵥ φ₁ = 0 := by
    rw [hφ_tens, axisDiffMatrix_mulVec_iteratedSemiTensorVec]
    have hd1 : D_τ *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 := sbp121Diff_mulVec_one 1 (by decide)
    ext idx; rw [Matrix.iteratedSemiTensorVec_apply, Fin.prod_univ_two]; simp [hd1]
  have hDs_φ_1d : D_σ *ᵥ (![0, 1, 0] : Fin 3 → ℝ) = ![1, 0, -1] := by
    ext j; fin_cases j <;>
      simp [D_σ, sbp121Diff_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hDs_φ : axisDiffMatrix (grid2D 4 3) 1 D_σ *ᵥ φ₁ =
      Matrix.iteratedSemiTensorVec (fun a : Fin 2 ↦ match a with
        | ⟨0, _⟩ => fun _ : Fin 4 ↦ (1 : ℝ) | ⟨1, _⟩ => (![1, 0, -1] : Fin 3 → ℝ)) := by
    rw [hφ_tens, axisDiffMatrix_mulVec_iteratedSemiTensorVec]
    congr 1; funext a; fin_cases a <;> simp [hDs_φ_1d]
  have hinit_t : projTau 4 3 ⟨0, by decide⟩ *ᵥ t₁ = ic.tIC := by
    ext j; rw [projTau_mulVec_apply]; unfold idx2D; simp [t₁, ic]
  have hinit_φ : projTau 4 3 ⟨0, by decide⟩ *ᵥ φ₁ = ic.φIC := by
    ext j; rw [projTau_mulVec_apply]; unfold idx2D; simp [φ₁, ic]
  have hbnd_φ : projSigma 4 3 ⟨0, by decide⟩ *ᵥ φ₁ = 0 := by
    ext k; rw [projSigma_mulVec_apply]; unfold idx2D; simp [φ₁]
  have hJ0_reg : discrWave1p1J0Reg 1 1 1 p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₁ φ₁ =
      discrWave1p1J0 1 D_τ D_σ t₁ φ₁ := by
    dsimp only [discrWave1p1J0Reg, discrWave1p1J0]
    rw [axisSatOp_tau_eq_axisDiffMatrix (by decide) 1 p_τ p_σ D_τ hinit_t,
      axisSatOp_tau_eq_axisDiffMatrix (by decide) 1 p_τ p_σ D_τ hinit_φ,
      axisSatOp_sigma_eq_axisDiffMatrix (by decide) 1 p_τ p_σ D_σ hbnd_φ]
  have hJ0_val : discrWave1p1J0 1 D_τ D_σ t₁ φ₁ =
      Matrix.iteratedSemiTensorVec (fun a : Fin 2 ↦ match a with
        | ⟨0, _⟩ => fun _ : Fin 4 ↦ (1 : ℝ) | ⟨1, _⟩ => (![5, 5 / 2, 5] : Fin 3 → ℝ)) := by
    have hj : ∀ j : Fin 3, (5 / 2 : ℝ) + (1 / 1) * ((![1, 0, -1] : Fin 3 → ℝ) j ^ 2 * (5 / 2) -
        0 * (![1, 0, -1] : Fin 3 → ℝ) j * 0) = (![5, 5 / 2, 5] : Fin 3 → ℝ) j := fun j ↦ by
      fin_cases j <;> norm_num
    ext idx; dsimp only [discrWave1p1J0]; rw [hDt_t, hDs_t, hDt_φ, hDs_φ]
    simp only [Matrix.iteratedSemiTensorVec_apply, Pi.zero_apply]
    conv_lhs => rw [Fin.prod_univ_two]
    conv_rhs => rw [Fin.prod_univ_two]
    simpa using hj ((Matrix.lexMultiIndexEquiv (grid2D 4 3)).symm idx 1)
  have hJ1_zero : discrWave1p1J1Reg 1 1 1 p_τ p_σ D_τ D_σ ic.tIC ic.φIC t₁ φ₁ = 0 := by
    ext idx; dsimp only [discrWave1p1J1Reg]
    rw [axisSatOp_tau_eq_axisDiffMatrix (by decide) 1 p_τ p_σ D_τ hinit_φ, hDt_φ]; simp
  have hDt_J0 : axisDiffMatrix (grid2D 4 3) 0 D_τ *ᵥ discrWave1p1J0 1 D_τ D_σ t₁ φ₁ = 0 := by
    rw [hJ0_val, axisDiffMatrix_mulVec_iteratedSemiTensorVec]
    have hd1 : D_τ *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 := sbp121Diff_mulVec_one 1 (by decide)
    ext idx; rw [Matrix.iteratedSemiTensorVec_apply, Fin.prod_univ_two]; simp [hd1]
  have hbulk_eq : ∀ δt : Fin (totVol (grid2D 4 3)) → ℝ,
      δt ⬝ᵥ ((axisSatDiffLinear 1 (weights2D p_τ p_σ) 0 D_τ)ᵀ *ᵥ
          (multiQuadMatrix (weights2D p_τ p_σ) *ᵥ discrWave1p1J0 1 D_τ D_σ t₁ φ₁)) +
        m.gamT ⬝ᵥ (Matrix.diagonal p_σ *ᵥ (projTau 4 3 ⟨4 - 1, by decide⟩ *ᵥ δt)) = 0 := fun δt ↦ by
    rw [Matrix.mulVec_mulVec, sat_transpose_mul_multiQuadMatrix_tau (by decide) p_σ hpτ
      (sbp121_sbp_eq 1 (by decide) one_ne_zero), Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hDt_J0, Matrix.mulVec_zero, sub_zero]
    let e : Fin 4 × Fin 3 ≃ Fin (totVol (grid2D 4 3)) :=
      { toFun q := idx2D q.1 q.2
        invFun r := ((Matrix.lexMultiIndexEquiv (grid2D 4 3)).symm r 0,
          (Matrix.lexMultiIndexEquiv (grid2D 4 3)).symm r 1)
        left_inv q := by unfold idx2D; ext <;> simp
        right_inv r := idx2D_symm_eq r }
    have h1 : δt ⬝ᵥ (multiQuadMatrix (Function.update (weights2D p_τ p_σ) 0 (fun _ ↦ 1)) *ᵥ
          (axisBoundaryAt (grid2D 4 3) 0 (⟨4 - 1, by decide⟩ : Fin 4) *ᵥ
            discrWave1p1J0 1 D_τ D_σ t₁ φ₁)) =
        ∑ j : Fin 3, δt (idx2D ⟨3, by decide⟩ j) * (p_σ j * (![5, 5 / 2, 5] : Fin 3 → ℝ) j) := by
      rw [dotProduct, multiQuadMatrix_def]; simp_rw [Matrix.mulVec_diagonal]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (⟨3, by decide⟩ : Fin 4) _ (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hw : multiQuadWeights (Function.update (weights2D p_τ p_σ) 0 (fun _ ↦ 1))
            (idx2D (3 : Fin 4) j) = p_σ j := by
          rw [multiQuadWeights_apply, Fin.prod_univ_two]
          simp [idx2D]
        have hb : (axisBoundaryAt (grid2D 4 3) 0 (3 : Fin 4) *ᵥ
            discrWave1p1J0 1 D_τ D_σ t₁ φ₁) (idx2D (3 : Fin 4) j) =
            (![5, 5 / 2, 5] : Fin 3 → ℝ) j := by
          simp only [Matrix.mulVec, dotProduct, axisBoundaryAt_apply]
          rw [Finset.sum_eq_single (idx2D (3 : Fin 4) j) (fun c _ hc ↦ by simp [hc.symm])
            (fun hm ↦ absurd (Finset.mem_univ _) hm), hJ0_val, idx2D,
            Matrix.iteratedSemiTensorVec_lexMultiIndexEquiv]
          simp [Fin.prod_univ_two]
        dsimp [e]; rw [hw, hb]
      · intro k _ hk; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hb : (axisBoundaryAt (grid2D 4 3) 0 (3 : Fin 4) *ᵥ
            discrWave1p1J0 1 D_τ D_σ t₁ φ₁) (idx2D k j) = 0 := by
          simp only [Matrix.mulVec, dotProduct, axisBoundaryAt_apply]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          by_cases hck : idx2D k j = c
          · subst hck; unfold idx2D; simp [show k ≠ 3 from hk]
          · simp [hck]
        dsimp [e]; rw [hb, mul_zero, mul_zero]
    rw [h1, dotProduct]; simp_rw [Matrix.mulVec_diagonal, projTau_mulVec_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; fin_cases j <;> simp [m] <;> ring
  have hQ_val : ∀ k : Fin 4,
      discrWave1p1NoetherCharge (by decide) 1 p_τ p_σ D_τ D_σ t₁ φ₁ m.lamTildeT m.gamTildeT k =
        15 / 2 := fun k ↦ by
    unfold discrWave1p1NoetherCharge
    simp only [m, dotProduct_zero, zero_mul, add_zero, spatialIntegrate_weights2D_apply, hJ0_val,
      idx2D, Matrix.iteratedSemiTensorVec_lexMultiIndexEquiv, Fin.prod_univ_two, one_mul,
      Fin.sum_univ_three]
    simp [p_σ, sbp121Weights_apply]; norm_num
  have hstat1 : ∀ δt, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by decide) (by decide) 1 1 1
      p_τ p_σ D_τ D_σ ic (t₁ + ε • δt) t₁ φ₁ φ₁ m) 0 0 := fun δt ↦ by
    refine (hasDerivAt_discrWave1p1IBVPAction_t1 (by decide) (by decide) 1 1 1 p_τ p_σ D_τ D_σ
      ic t₁ δt t₁ φ₁ φ₁ m).congr_deriv ?_
    rw [hJ0_reg, hJ1_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    have hb := hbulk_eq δt; dsimp [m] at hb ⊢; simp only [zero_dotProduct, add_zero]; exact hb
  have hstat2 : ∀ δt, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by decide) (by decide) 1 1 1
      p_τ p_σ D_τ D_σ ic t₁ (t₁ + ε • δt) φ₁ φ₁ m) 0 0 := fun δt ↦ by
    refine (hasDerivAt_discrWave1p1IBVPAction_t2 (by decide) (by decide) 1 1 1 p_τ p_σ D_τ D_σ
      ic t₁ t₁ δt φ₁ φ₁ m).congr_deriv ?_
    rw [hJ0_reg, hJ1_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    have hb := hbulk_eq δt; dsimp [m] at hb ⊢; simp only [zero_dotProduct, sub_zero]; linarith
  have hconst_hd : ∀ f : ℝ → ℝ, (∀ ε, f ε = f 0) → HasDerivAt f 0 0 := fun f hf ↦ by
    rw [show f = fun _ ↦ f 0 from funext hf]; exact hasDerivAt_const 0 _
  have hstat_lamT : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by decide) (by decide)
      1 1 1 p_τ p_σ D_τ D_σ ic t₁ t₁ φ₁ φ₁ { m with lamT := m.lamT + ε • δ }) 0 0 := fun δ ↦
    hconst_hd _ fun ε ↦ by
      simp only [discrWave1p1IBVPAction, hinit_t, sub_self, Matrix.mulVec_zero, dotProduct_zero]
  have hstat_lamPhi : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by decide) (by decide)
      1 1 1 p_τ p_σ D_τ D_σ ic t₁ t₁ φ₁ φ₁ { m with lamPhi := m.lamPhi + ε • δ }) 0 0 := fun δ ↦
    hconst_hd _ fun ε ↦ by
      simp only [discrWave1p1IBVPAction, hinit_φ, sub_self, Matrix.mulVec_zero, dotProduct_zero]
  have hstat_kapPhi : ∀ δ, HasDerivAt (fun ε : ℝ ↦ discrWave1p1IBVPAction (by decide) (by decide)
      1 1 1 p_τ p_σ D_τ D_σ ic t₁ t₁ φ₁ φ₁ { m with kapPhi := m.kapPhi + ε • δ }) 0 0 := fun δ ↦
    hconst_hd _ fun ε ↦ by
      simp only [discrWave1p1IBVPAction, hbnd_φ, Matrix.mulVec_zero, dotProduct_zero]
  exact ⟨by dsimp [t₁, idx2D]; simp [grid2D]; norm_num, by dsimp [φ₁, idx2D]; simp,
    discrWave1p1NoetherCharge_const_sbp121 (by decide) (by decide) one_pos one_pos 1 1 ic t₁ φ₁ m
      hstat1 hstat2 hstat_lamT hstat_lamPhi hstat_kapPhi,
    hQ_val, hstat1, hstat2⟩

end DiscreteWave1p1D

/-! ### 3. Section 4.3 Properties: Initial Bump, Saddle-to-Minimum, Discrete `L²` Error & Energy -/

section Section4p3Properties

/-- Localized initial scalar bump `φ(0, σ) = sin(π σ) * exp(-100 (σ - 1/2)^2)` (line 970). -/
noncomputable def paperInitialPhi (σ : ℝ) : ℝ :=
  Real.sin (Real.pi * σ) * Real.exp (-100 * (σ - 1 / 2) ^ 2)

theorem paperInitialPhi_zero : paperInitialPhi 0 = 0 := by simp [paperInitialPhi]
theorem paperInitialPhi_one : paperInitialPhi 1 = 0 := by simp [paperInitialPhi]

theorem paperInitialPhi_symm (σ : ℝ) : paperInitialPhi (1 - σ) = paperInitialPhi σ := by
  unfold paperInitialPhi
  rw [show Real.pi * (1 - σ) = Real.pi - Real.pi * σ by ring, Real.sin_pi_sub,
    show -100 * (1 - σ - 1 / 2) ^ 2 = -100 * (σ - 1 / 2) ^ 2 by ring]

theorem paperInitialPhi_pos {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : 0 < paperInitialPhi σ :=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos]))
    (Real.exp_pos _)

/-- **Saddle-point to gradient-norm global-minimum conversion (line 989)**: critical points
`fderiv ℝ F x = 0` are precisely zeros of `‖fderiv ℝ F x‖`. -/
theorem critical_point_iff_norm_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (x : E) : fderiv ℝ F x = 0 ↔ ‖fderiv ℝ F x‖ = 0 :=
  norm_eq_zero.symm

/-- **Saddle-point to global minimizer equivalence (line 989)**: every critical point `x` of `F`
achieves the global minimum value `0` of `y ↦ ‖fderiv ℝ F y‖` on `Set.univ`. -/
theorem critical_point_iff_isMinOn_norm_fderiv_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : E → ℝ) (x : E) :
    fderiv ℝ F x = 0 ↔ ‖fderiv ℝ F x‖ = 0 ∧ IsMinOn (fun y ↦ ‖fderiv ℝ F y‖) Set.univ x :=
  ⟨fun hx ↦ ⟨norm_eq_zero.mpr hx, fun y _ ↦ by
      change ‖fderiv ℝ F x‖ ≤ ‖fderiv ℝ F y‖; rw [hx, norm_zero]; exact norm_nonneg _⟩,
    fun h ↦ norm_eq_zero.mp h.1⟩

/-- Global discrete `L²` norm error `√((u - v)ᵀ ℍ (u - v))` (lines 1070–1071, 1095). -/
noncomputable def discreteL2Error {m : ℕ} {N : Fin m → ℕ}
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (u v : Fin (totVol N) → ℝ) : ℝ :=
  Real.sqrt ((u - v) ⬝ᵥ (multiQuadMatrix p *ᵥ (u - v)))

theorem discreteL2Error_nonneg {m : ℕ} {N : Fin m → ℕ}
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (u v : Fin (totVol N) → ℝ) : 0 ≤ discreteL2Error p u v :=
  Real.sqrt_nonneg _

theorem discreteL2Error_symm {m : ℕ} {N : Fin m → ℕ}
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (u v : Fin (totVol N) → ℝ) :
    discreteL2Error p u v = discreteL2Error p v u := by
  unfold discreteL2Error; congr 1
  rw [dotProduct, dotProduct, multiQuadMatrix_def]; simp_rw [Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.sub_apply]; ring

/-- Definiteness of `discreteL2Error`: for strictly positive 1D quadrature weights,
`discreteL2Error p u v = 0 ↔ u = v`. -/
theorem discreteL2Error_eq_zero_iff {m : ℕ} {N : Fin m → ℕ}
    {p : ∀ a : Fin m, Fin (N a) → ℝ} (hp : ∀ a i, 0 < p a i) (u v : Fin (totVol N) → ℝ) :
    discreteL2Error p u v = 0 ↔ u = v := by
  have hq : (u - v) ⬝ᵥ (multiQuadMatrix p *ᵥ (u - v)) =
      ∑ k : Fin (totVol N), multiQuadWeights p k * (u k - v k) ^ 2 := by
    rw [dotProduct, multiQuadMatrix_def]; simp_rw [Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.sub_apply]; ring
  have hnn : ∀ k : Fin (totVol N), 0 ≤ multiQuadWeights p k * (u k - v k) ^ 2 := fun k ↦
    mul_nonneg (multiQuadWeights_pos hp k).le (sq_nonneg _)
  rw [discreteL2Error, hq, Real.sqrt_eq_zero (Finset.sum_nonneg fun k _ ↦ hnn k),
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k]
  exact ⟨fun h ↦ funext fun k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (h k (Finset.mem_univ k))).resolve_left (multiQuadWeights_pos hp k).ne')),
    fun h k _ ↦ by subst h; simp⟩

/-- Continuum conventional scalar-field energy `E_conv(τ)` (`eq:convnrg`, line 1101). -/
noncomputable def conventionalEnergy1p1 (σ_i σ_f : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (τ : ℝ) : ℝ :=
  ∫ σ in Icc σ_i σ_f,
    (1 / 2) * ((partialVec φ ![τ, σ] 0 / partialVec t ![τ, σ] 0) ^ 2 + partialVec φ ![τ, σ] 1 ^ 2)

/-- Discrete conventional scalar-field energy (`eq:convnrg`, line 1102). -/
noncomputable def discrConventionalEnergy1p1 {N_τ N_σ : ℕ}
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (t x φ : Fin (totVol (grid2D N_τ N_σ)) → ℝ) : Fin N_τ → ℝ :=
  let Dt := axisDiffMatrix (grid2D N_τ N_σ) 0 D_τ
  let Ds := axisDiffMatrix (grid2D N_τ N_σ) 1 D_σ
  spatialIntegrate (weights2D p_τ p_σ) fun k ↦
    (1 / 2) * (((Dt *ᵥ φ) k / (Dt *ᵥ t) k) ^ 2 + ((Ds *ᵥ φ) k / (Ds *ᵥ x) k) ^ 2)

/-- Constant temporal-parameter rescaling `(τ, σ) ↦ (α * τ, σ)`. -/
def timeRescale (α : ℝ) (f : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ := fun ξ ↦ f ![α * ξ 0, ξ 1]

private lemma partialVec_timeRescale_zero (α σ : ℝ) {f : (Fin 2 → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f ![0, σ]) :
    partialVec (timeRescale α f) ![0, σ] 0 = α * partialVec f ![0, σ] 0 ∧
      partialVec (timeRescale α f) ![0, σ] 1 = partialVec f ![0, σ] 1 := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
    | 0 => α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hL : ∀ ξ : Fin 2 → ℝ, L ξ = ![α * ξ 0, ξ 1] := fun ξ ↦ by ext i; fin_cases i <;> simp [L]
  have hL0 : L ![0, σ] = ![0, σ] := by rw [hL]; ext i; fin_cases i <;> simp
  have hfL : HasFDerivAt (timeRescale α f) ((fderiv ℝ f ![0, σ]).comp L) ![0, σ] := by
    rw [show timeRescale α f = f ∘ L from funext fun ξ ↦ by simp [timeRescale, hL]]
    exact (by rw [hL0]; exact hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f ![0, σ]) (L ![0, σ])).comp
      ![0, σ] L.hasFDerivAt
  refine ⟨?_, ?_⟩
  · rw [partialVec_apply, partialVec_apply, hfL.fderiv, ContinuousLinearMap.comp_apply,
      show L (Pi.single 0 1) = α • Pi.single 0 1 by rw [hL]; ext i; fin_cases i <;> simp,
      map_smul, smul_eq_mul]
  · rw [partialVec_apply, partialVec_apply, hfL.fderiv, ContinuousLinearMap.comp_apply,
      show L (Pi.single 1 1) = Pi.single 1 1 by rw [hL]; ext i; fin_cases i <;> simp]

/-- **Rescaling invariance of `conventionalEnergy1p1` at `τ = 0` (line 1104)**: under
`(τ, σ) ↦ (α * τ, σ)` (`α ≠ 0`), `conventionalEnergy1p1` is identically invariant. -/
theorem conventionalEnergy1p1_timeRescale_invariant (σ_i σ_f : ℝ) {α : ℝ} (hα : α ≠ 0)
    {t φ : (Fin 2 → ℝ) → ℝ} (ht : ∀ σ ∈ Icc σ_i σ_f, DifferentiableAt ℝ t ![0, σ])
    (hφ : ∀ σ ∈ Icc σ_i σ_f, DifferentiableAt ℝ φ ![0, σ]) :
    conventionalEnergy1p1 σ_i σ_f (timeRescale α t) (timeRescale α φ) 0 =
      conventionalEnergy1p1 σ_i σ_f t φ 0 := by
  unfold conventionalEnergy1p1
  refine setIntegral_congr_fun measurableSet_Icc fun σ hσ ↦ ?_
  have hpt := partialVec_timeRescale_zero α σ (ht σ hσ)
  have hpφ := partialVec_timeRescale_zero α σ (hφ σ hσ)
  rw [hpt.1, hpφ.1, hpφ.2, mul_div_mul_left _ _ hα]

/-- **Linear `α`-scaling of `wave1p1NoetherCharge` at `τ = 0` (lines 1048, 1104)**: under the same
rescaling `(τ, σ) ↦ (α * τ, σ)`, `wave1p1NoetherCharge` scales linearly by `α`. -/
theorem wave1p1NoetherCharge_timeRescale_linear (T σ_i σ_f α : ℝ) {t φ : (Fin 2 → ℝ) → ℝ}
    (ht : ∀ σ ∈ Icc σ_i σ_f, DifferentiableAt ℝ t ![0, σ])
    (hφ : ∀ σ ∈ Icc σ_i σ_f, DifferentiableAt ℝ φ ![0, σ]) :
    wave1p1NoetherCharge T σ_i σ_f (timeRescale α t) (timeRescale α φ) 0 =
      α * wave1p1NoetherCharge T σ_i σ_f t φ 0 := by
  rw [wave1p1NoetherCharge_def, wave1p1NoetherCharge_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun σ hσ ↦ ?_
  have hpt := partialVec_timeRescale_zero α σ (ht σ hσ)
  have hpφ := partialVec_timeRescale_zero α σ (hφ σ hσ)
  rw [wave1p1Jt0_def, wave1p1Jt0_def, hpt.1, hpt.2, hpφ.1, hpφ.2]; ring

/-- Concrete witness contrasting `conventionalEnergy1p1` invariance with strict `α`-dependence of
`wave1p1NoetherCharge` (`t(τ, σ) = τ`, `φ(τ, σ) = σ`, `α = 1` vs `α = 2`, line 1104). -/
theorem conventionalEnergy_vs_noetherCharge_witness :
    let t : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ξ 0; let φ : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ξ 1
    conventionalEnergy1p1 0 1 (timeRescale 1 t) (timeRescale 1 φ) 0 =
        conventionalEnergy1p1 0 1 (timeRescale 2 t) (timeRescale 2 φ) 0 ∧
      wave1p1NoetherCharge 1 0 1 (timeRescale 1 t) (timeRescale 1 φ) 0 ≠
        wave1p1NoetherCharge 1 0 1 (timeRescale 2 t) (timeRescale 2 φ) 0 := by
  intro t φ
  have hproj0 : ∀ ξ : Fin 2 → ℝ,
      HasFDerivAt t (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) ξ :=
    fun ξ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hproj1 : ∀ ξ : Fin 2 → ℝ,
      HasFDerivAt φ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) ξ :=
    fun ξ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have ht : ∀ σ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ t ![0, σ] :=
    fun σ _ ↦ (hproj0 ![0, σ]).differentiableAt
  have hφ : ∀ σ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ φ ![0, σ] :=
    fun σ _ ↦ (hproj1 ![0, σ]).differentiableAt
  refine ⟨by rw [conventionalEnergy1p1_timeRescale_invariant 0 1 one_ne_zero ht hφ,
    conventionalEnergy1p1_timeRescale_invariant 0 1 two_ne_zero ht hφ], ?_⟩
  rw [wave1p1NoetherCharge_timeRescale_linear 1 0 1 1 ht hφ,
    wave1p1NoetherCharge_timeRescale_linear 1 0 1 2 ht hφ, one_mul]
  have hQ : wave1p1NoetherCharge 1 0 1 t φ 0 = 2 := by
    rw [wave1p1NoetherCharge_def, setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (2 : ℝ))
      fun σ _ ↦ by
        rw [wave1p1Jt0_def, partialVec_apply, partialVec_apply, partialVec_apply, partialVec_apply,
          (hproj0 ![0, σ]).fderiv, (hproj1 ![0, σ]).fderiv]
        simp; norm_num,
      setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hQ]; norm_num

/-- **Discrete rescaling invariance vs linear `α`-scaling (`eq:convnrg`, line 1104)**: scaling
`D_τ ↦ α • D_τ` (`α ≠ 0`) leaves `discrConventionalEnergy1p1` invariant while scaling
`discrWave1p1J0` linearly by `α`. -/
theorem discrConventionalEnergy1p1_timeRescale_invariant {N_τ N_σ : ℕ} {α : ℝ} (hα : α ≠ 0) (T : ℝ)
    (p_τ : Fin N_τ → ℝ) (p_σ : Fin N_σ → ℝ)
    (D_τ : Matrix (Fin N_τ) (Fin N_τ) ℝ) (D_σ : Matrix (Fin N_σ) (Fin N_σ) ℝ)
    (t x φ : Fin (totVol (grid2D N_τ N_σ)) → ℝ) :
    discrConventionalEnergy1p1 p_τ p_σ (α • D_τ) D_σ t x φ =
        discrConventionalEnergy1p1 p_τ p_σ D_τ D_σ t x φ ∧
      discrWave1p1J0 T (α • D_τ) D_σ t φ = α • discrWave1p1J0 T D_τ D_σ t φ := by
  refine ⟨?_, ?_⟩
  · unfold discrConventionalEnergy1p1
    refine congrArg (spatialIntegrate (weights2D p_τ p_σ)) (funext fun k ↦ ?_)
    rw [axisDiffMatrix_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hα]
  · ext k; unfold discrWave1p1J0
    rw [axisDiffMatrix_smul, Matrix.smul_mulVec, Matrix.smul_mulVec]; simp; ring

end Section4p3Properties

end Papers.arxiv_2404_18676
