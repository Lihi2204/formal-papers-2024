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
public import Papers.arxiv_2404_18676.SchwingerKeldyshIBVP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(1+1)`D Continuum Wave Propagation with Dynamical Time Map and Noether Conservation

Formalization of Section 4.1 (`sec:1p1dcontform`, lines 778–897 of
`main.tex`, strictly before `\end{document}` at line 1303) of
Rothkopf, Horowitz, and Nordström (`arXiv:2404.18676`):

- Specialized `(1+1)`D squared BVP action `wave1p1Action` (`c = 1`, `V = 0`, `x(τ, σ) = σ`)
  matching `novelSquaredBVPAction`, canonical momenta `wave1p1Jt0`, `wave1p1Jt1`, `wave1p1Jphi0`,
  `wave1p1Jphi1`, exact first variation `hasDerivAt_wave1p1Action` (with repaired `1 / T` terms),
  speed-`c` wave-equation recovery (`wave1p1ElOpPhiC_trivialT`), `T → ∞` decoupling and linear
  sheets, spatial boundary flexibility, continuum Noether charge `wave1p1NoetherCharge` and
  conservation under Dirichlet BC, `wave1p1IBVPLagrangeAction`, and
  `wave1p1ModifiedNoetherChargePairing`.

## Main declarations

- `wave1p1Lagrangian`, `wave1p1Lagrangian_def`, `wave1p1Action`, `wave1p1Action_def`,
  `wave1p1Action_eq_novelSquaredBVPAction`, `wave1p1Jt0`, `wave1p1Jt0_def`, `wave1p1Jt1`,
  `wave1p1Jt1_def`, `wave1p1Jphi0`, `wave1p1Jphi0_def`, `wave1p1Jphi1`, `wave1p1Jphi1_def`,
  `wave1p1Jt0_eq_bvpMomentumX`, `wave1p1Jt1_eq_bvpMomentumX`, `wave1p1Jphi0_eq_bvpMomentumφ`,
  `wave1p1Jphi1_eq_bvpMomentumφ`, `wave1p1ElOpT`, `wave1p1ElOpPhi`, `hasDerivAt_wave1p1Action`,
  `wave1p1ElOpPhiC`, `wave1p1ElOpPhiC_trivialT`, `tendsto_wave1p1Jt0_atTop`,
  `tendsto_wave1p1Jt1_atTop`, `linearSheet_second_tau_deriv_eq_zero`,
  `wave1p1_spatial_boundary_vanish_of_dirichlet_phi`,
  `wave1p1_spatial_boundary_vanish_of_t_grad_zero`,
  `wave1p1_spatial_boundary_vanish_of_dirichlet_t`, `wave1p1NoetherCharge`,
  `wave1p1NoetherCharge_def`, `wave1p1NoetherCharge_eq_noetherCharge`,
  `hasDerivAt_wave1p1NoetherCharge`, `wave1p1NoetherCharge_const_of_dirichlet`,
  `wave1p1IBVPLagrangeAction`, `wave1p1IBVPLagrangeAction_def`,
  `wave1p1IBVPLagrangeAction_eq_novelIBVPLagrangeAction`, `wave1p1ModifiedNoetherChargePairing`,
  `wave1p1ModifiedNoetherChargePairing_eval`, `wave1p1ModifiedNoetherChargePairing_eq`.

## Source correspondence

- `main.tex` (Section 4.1 `sec:1p1dcontform`, lines 788–897,
  strictly before `\end{document}` at line 1303): `\label{eq:novelactionE1p1}` (line 813),
  `\label{eq:1p1dvareomt}`–`\label{eq:1p1deomphi}` (lines 824–833), `\label{eq:bndcnd1p1}`
  (line 847), `\label{eq:1p1dnoethcont}` (line 863), `\label{eq:1p1dEIBVPc}` (lines 879–889), and
  `\label{eq:1p1dnoethcontl}` (line 893).

## Formalization Notes

In `hasDerivAt_wave1p1Action`, the repaired `1 / T` factor is retained in the field bulk residual
and in all temporal and spatial boundary terms, correcting the omitted `1 / T` factor in lines
825–827 and `\label{eq:bndcnd1p1}` (line 847); see `Papers/arxiv_2404_18676/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18676

open Matrix MeasureTheory Set Filter Topology ContinuousLinearMap
open NumericalAnalysis.SummationByParts
open scoped Matrix.Norms.Operator

/-! ### 1. Continuum `(1+1)`D Wave Formulation -/

section ContinuumWave1p1D

/-- Pointwise `(1+1)`D squared BVP Lagrangian (`c = 1`, `V = 0`, `x(τ, σ) = σ`,
`eq:novelactionE1p1`). -/
noncomputable def wave1p1Lagrangian (T td tp pd pp : ℝ) : ℝ :=
  (1 / 2) * (td ^ 2 + (1 / T) * (pd ^ 2 * (tp ^ 2 - 1) - 2 * pd * pp * td * tp + pp ^ 2 * td ^ 2))

/-- Definitional unfolding lemma for `wave1p1Lagrangian`. -/
lemma wave1p1Lagrangian_def (T td tp pd pp : ℝ) :
    wave1p1Lagrangian T td tp pd pp =
      (1 / 2) * (td ^ 2 + (1 / T) *
        (pd ^ 2 * (tp ^ 2 - 1) - 2 * pd * pp * td * tp + pp ^ 2 * td ^ 2)) := rfl

/-- Continuum `(1+1)`D squared BVP action functional on `Icc a b` (`eq:novelactionE1p1`). -/
noncomputable def wave1p1Action (T : ℝ) (a b : Fin 2 → ℝ) (t φ : (Fin 2 → ℝ) → ℝ) : ℝ :=
  ∫ ξ in Icc a b, wave1p1Lagrangian T (partialVec t ξ 0) (partialVec t ξ 1)
    (partialVec φ ξ 0) (partialVec φ ξ 1)

/-- Definitional unfolding lemma for `wave1p1Action`. -/
lemma wave1p1Action_def (T : ℝ) (a b : Fin 2 → ℝ) (t φ : (Fin 2 → ℝ) → ℝ) :
    wave1p1Action T a b t φ =
      ∫ ξ in Icc a b, wave1p1Lagrangian T (partialVec t ξ 0) (partialVec t ξ 1)
        (partialVec φ ξ 0) (partialVec φ ξ 1) := rfl

private lemma fin2_vec_eq (v : Fin 2 → ℝ) : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
private lemma hasFDerivAt_fin2_proj (i : Fin 2) (ξ : Fin 2 → ℝ) :
    HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ ζ i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) ξ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt
private lemma hasDerivAt_pair_fst (τ σ₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (![s, σ₀] : Fin 2 → ℝ)) (Pi.single 0 1) τ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa using hasDerivAt_id' τ
  · simpa using hasDerivAt_const τ σ₀
private lemma hasDerivAt_pair_snd (τ₀ σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (![τ₀, s] : Fin 2 → ℝ)) (Pi.single 1 1) σ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa using hasDerivAt_const σ τ₀
  · simpa using hasDerivAt_id' σ
private lemma hasDerivAt_affine (a b : ℝ) : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 :=
  ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id' (0 : ℝ)).mul_const b)).congr_deriv (by ring)

private lemma jacobianMatrix_trivialXMap {t : (Fin 2 → ℝ) → ℝ} {ξ : Fin 2 → ℝ}
    (ht : DifferentiableAt ℝ t ξ) :
    jacobianMatrix (fun ζ : Fin 2 → ℝ ↦ ![t ζ, ζ 1]) ξ =
      mat2 (partialVec t ξ 0) (partialVec t ξ 1) 0 1 := by
  have hf : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ ![t ζ, ζ 1])
      (ContinuousLinearMap.pi fun μ : Fin 2 ↦ match μ with
        | 0 => fderiv ℝ t ξ
        | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) ξ := by
    rw [hasFDerivAt_pi]; intro μ; fin_cases μ
    · simpa using ht.hasFDerivAt
    · simpa using hasFDerivAt_fin2_proj 1 ξ
  ext μ a; rw [jacobianMatrix_apply, hf.fderiv]
  fin_cases μ <;> fin_cases a <;> simp [partialVec_apply, ContinuousLinearMap.pi_apply]

/-- Specialization of `novelSquaredBVPAction` to `d = 1`, `G = minkowskiMetric 1 1`, `V = 0`, and
`X(τ, σ) = (t(τ, σ), σ)` recovers `wave1p1Action` verbatim (`eq:novelactionE1p1`). -/
theorem wave1p1Action_eq_novelSquaredBVPAction (T : ℝ) (a b : Fin 2 → ℝ)
    {t : (Fin 2 → ℝ) → ℝ} (ht : ∀ ξ ∈ Icc a b, DifferentiableAt ℝ t ξ) (φ : (Fin 2 → ℝ) → ℝ) :
    wave1p1Action T a b t φ =
      novelSquaredBVPAction (minkowskiMetric 1 1) T (fun _ ↦ 0) a b (fun ξ ↦ ![t ξ, ξ 1]) φ := by
  rw [wave1p1Action, novelSquaredBVPAction_def]
  refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ ?_
  rw [jacobianMatrix_trivialXMap (ht ξ hξ), fin2_vec_eq (partialVec φ ξ),
    novelSquaredBVPLagrangian_1p1_wave_trivialX, wave1p1Lagrangian]; simp

/-- Temporal canonical momentum `J_t^0` of `t` in `(1+1)`D (`eq:1p1dnoethcont`, line 858). -/
noncomputable def wave1p1Jt0 (T : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  partialVec t ξ 0 + (1 / T) * (partialVec φ ξ 1 ^ 2 * partialVec t ξ 0 -
    partialVec φ ξ 0 * partialVec φ ξ 1 * partialVec t ξ 1)

/-- Definitional unfolding lemma for `wave1p1Jt0`. -/
lemma wave1p1Jt0_def (T : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) :
    wave1p1Jt0 T t φ ξ =
      partialVec t ξ 0 + (1 / T) * (partialVec φ ξ 1 ^ 2 * partialVec t ξ 0 -
        partialVec φ ξ 0 * partialVec φ ξ 1 * partialVec t ξ 1) := rfl

/-- Spatial canonical momentum `J_t^1` of `t` in `(1+1)`D (line 859). -/
noncomputable def wave1p1Jt1 (T : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  (1 / T) * (partialVec φ ξ 0 ^ 2 * partialVec t ξ 1 -
    partialVec φ ξ 0 * partialVec φ ξ 1 * partialVec t ξ 0)

/-- Definitional unfolding lemma for `wave1p1Jt1`. -/
lemma wave1p1Jt1_def (T : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) :
    wave1p1Jt1 T t φ ξ =
      (1 / T) * (partialVec φ ξ 0 ^ 2 * partialVec t ξ 1 -
        partialVec φ ξ 0 * partialVec φ ξ 1 * partialVec t ξ 0) := rfl

/-- Temporal canonical momentum `∂E_BVP / ∂(∂₀ φ)` of `φ` in `(1+1)`D (repaired `1 / T`). -/
noncomputable def wave1p1Jphi0 (T : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  (1 / T) * (partialVec φ ξ 0 * (partialVec t ξ 1 ^ 2 - 1) -
    partialVec φ ξ 1 * partialVec t ξ 0 * partialVec t ξ 1)

/-- Definitional unfolding lemma for `wave1p1Jphi0`. -/
lemma wave1p1Jphi0_def (T : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) :
    wave1p1Jphi0 T t φ ξ =
      (1 / T) * (partialVec φ ξ 0 * (partialVec t ξ 1 ^ 2 - 1) -
        partialVec φ ξ 1 * partialVec t ξ 0 * partialVec t ξ 1) := rfl

/-- Spatial canonical momentum `∂E_BVP / ∂(∂₁ φ)` of `φ` in `(1+1)`D (repaired `1 / T`). -/
noncomputable def wave1p1Jphi1 (T : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  (1 / T) * (partialVec φ ξ 1 * partialVec t ξ 0 ^ 2 -
    partialVec φ ξ 0 * partialVec t ξ 0 * partialVec t ξ 1)

/-- Definitional unfolding lemma for `wave1p1Jphi1`. -/
lemma wave1p1Jphi1_def (T : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) :
    wave1p1Jphi1 T t φ ξ =
      (1 / T) * (partialVec φ ξ 1 * partialVec t ξ 0 ^ 2 -
        partialVec φ ξ 0 * partialVec t ξ 0 * partialVec t ξ 1) := rfl

private lemma hasFDerivAt_mat2_00 (td tp : ℝ) :
    HasFDerivAt (fun s : ℝ ↦ mat2 s tp 0 1)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single (0 : Fin 2) 0 (1 : ℝ))) td := by
  rw [show (fun s : ℝ ↦ mat2 s tp 0 1) =
    fun s ↦ mat2 0 tp 0 1 + s • Matrix.single (0 : Fin 2) 0 (1 : ℝ) from by
      ext s i j; fin_cases i <;> fin_cases j <;> simp]
  exact ((hasFDerivAt_const (𝕜 := ℝ) (mat2 0 tp 0 1) td).add
    ((hasFDerivAt_id (𝕜 := ℝ) td).smul_const _)).congr_fderiv (zero_add _)

private lemma hasFDerivAt_mat2_01 (td tp : ℝ) :
    HasFDerivAt (fun s : ℝ ↦ mat2 td s 0 1)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single (0 : Fin 2) 1 (1 : ℝ))) tp := by
  rw [show (fun s : ℝ ↦ mat2 td s 0 1) =
    fun s ↦ mat2 td 0 0 1 + s • Matrix.single (0 : Fin 2) 1 (1 : ℝ) from by
      ext s i j; fin_cases i <;> fin_cases j <;> simp]
  exact ((hasFDerivAt_const (𝕜 := ℝ) (mat2 td 0 0 1) tp).add
    ((hasFDerivAt_id (𝕜 := ℝ) tp).smul_const _)).congr_fderiv (zero_add _)

/-- Exact agreement of `wave1p1Jt0` with component `(0, 0)` of `bvpMomentumX`. -/
theorem wave1p1Jt0_eq_bvpMomentumX (T : ℝ) {t : (Fin 2 → ℝ) → ℝ} (φ : (Fin 2 → ℝ) → ℝ)
    {ξ : Fin 2 → ℝ} (ht : DifferentiableAt ℝ t ξ) :
    wave1p1Jt0 T t φ ξ =
      bvpMomentumX (minkowskiMetric 1 1) T (fun _ ↦ 0) (fun ζ ↦ ![t ζ, ζ 1]) φ ξ 0 0 := by
  rw [bvpMomentumX_apply, jacobianMatrix_trivialXMap ht, fin2_vec_eq (partialVec φ ξ)]
  have h1 := ((hasFDerivAt_novelSquaredBVPLagrangian_J (minkowskiMetric 1 1) T (fun _ ↦ 0)
    (mat2 (partialVec t ξ 0) (partialVec t ξ 1) 0 1) (φ ξ) ![partialVec φ ξ 0, partialVec φ ξ 1])
    |>.comp (partialVec t ξ 0) (hasFDerivAt_mat2_00 _ _)).hasDerivAt
  have hu := (hasDerivAt_novelSquaredBVPLagrangian_1p1_wave_trivialX_td T (φ ξ)
    (partialVec t ξ 0) (partialVec t ξ 1) (partialVec φ ξ 0) (partialVec φ ξ 1)).unique h1
  change wave1p1Jt0 T t φ ξ = novelSquaredBVPJDeriv (minkowskiMetric 1 1) T (fun _ ↦ 0)
    (mat2 (partialVec t ξ 0) (partialVec t ξ 1) 0 1) (φ ξ) ![partialVec φ ξ 0, partialVec φ ξ 1]
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single 0 0 (1 : ℝ)) 1) at hu
  simpa using hu

/-- Exact agreement of `wave1p1Jt1` with component `(0, 1)` of `bvpMomentumX`. -/
theorem wave1p1Jt1_eq_bvpMomentumX (T : ℝ) {t : (Fin 2 → ℝ) → ℝ} (φ : (Fin 2 → ℝ) → ℝ)
    {ξ : Fin 2 → ℝ} (ht : DifferentiableAt ℝ t ξ) :
    wave1p1Jt1 T t φ ξ =
      bvpMomentumX (minkowskiMetric 1 1) T (fun _ ↦ 0) (fun ζ ↦ ![t ζ, ζ 1]) φ ξ 0 1 := by
  rw [bvpMomentumX_apply, jacobianMatrix_trivialXMap ht, fin2_vec_eq (partialVec φ ξ)]
  have h1 := ((hasFDerivAt_novelSquaredBVPLagrangian_J (minkowskiMetric 1 1) T (fun _ ↦ 0)
    (mat2 (partialVec t ξ 0) (partialVec t ξ 1) 0 1) (φ ξ) ![partialVec φ ξ 0, partialVec φ ξ 1])
    |>.comp (partialVec t ξ 1) (hasFDerivAt_mat2_01 _ _)).hasDerivAt
  have hu := (hasDerivAt_novelSquaredBVPLagrangian_1p1_wave_trivialX_tp T (φ ξ)
    (partialVec t ξ 0) (partialVec t ξ 1) (partialVec φ ξ 0) (partialVec φ ξ 1)).unique h1
  change wave1p1Jt1 T t φ ξ = novelSquaredBVPJDeriv (minkowskiMetric 1 1) T (fun _ ↦ 0)
    (mat2 (partialVec t ξ 0) (partialVec t ξ 1) 0 1) (φ ξ) ![partialVec φ ξ 0, partialVec φ ξ 1]
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single 0 1 (1 : ℝ)) 1) at hu
  simpa using hu

/-- Exact agreement of `wave1p1Jphi0` with component `0` of `bvpMomentumφ`. -/
theorem wave1p1Jphi0_eq_bvpMomentumφ (T : ℝ) {t : (Fin 2 → ℝ) → ℝ} (φ : (Fin 2 → ℝ) → ℝ)
    {ξ : Fin 2 → ℝ} (ht : DifferentiableAt ℝ t ξ) :
    wave1p1Jphi0 T t φ ξ =
      bvpMomentumφ (minkowskiMetric 1 1) T (fun ζ ↦ ![t ζ, ζ 1]) φ ξ 0 := by
  rw [bvpMomentumφ_apply, jacobianMatrix_trivialXMap ht, fin2_vec_eq (partialVec φ ξ)]
  have h1 := (hasFDerivAt_novelSquaredBVPLagrangian_dφ (minkowskiMetric 1 1) T (fun _ ↦ 0)
    (mat2 (partialVec t ξ 0) (partialVec t ξ 1) 0 1) (φ ξ) ![partialVec φ ξ 0, partialVec φ ξ 1]
    ).comp_hasDerivAt (partialVec φ ξ 0) (hasDerivAt_pair_fst (partialVec φ ξ 0) (partialVec φ ξ 1))
  exact (hasDerivAt_novelSquaredBVPLagrangian_1p1_wave_trivialX_pd T (φ ξ)
    (partialVec t ξ 0) (partialVec t ξ 1) (partialVec φ ξ 0) (partialVec φ ξ 1)).unique h1

/-- Exact agreement of `wave1p1Jphi1` with component `1` of `bvpMomentumφ`. -/
theorem wave1p1Jphi1_eq_bvpMomentumφ (T : ℝ) {t : (Fin 2 → ℝ) → ℝ} (φ : (Fin 2 → ℝ) → ℝ)
    {ξ : Fin 2 → ℝ} (ht : DifferentiableAt ℝ t ξ) :
    wave1p1Jphi1 T t φ ξ =
      bvpMomentumφ (minkowskiMetric 1 1) T (fun ζ ↦ ![t ζ, ζ 1]) φ ξ 1 := by
  rw [bvpMomentumφ_apply, jacobianMatrix_trivialXMap ht, fin2_vec_eq (partialVec φ ξ)]
  have h1 := (hasFDerivAt_novelSquaredBVPLagrangian_dφ (minkowskiMetric 1 1) T (fun _ ↦ 0)
    (mat2 (partialVec t ξ 0) (partialVec t ξ 1) 0 1) (φ ξ) ![partialVec φ ξ 0, partialVec φ ξ 1]
    ).comp_hasDerivAt (partialVec φ ξ 1) (hasDerivAt_pair_snd (partialVec φ ξ 0) (partialVec φ ξ 1))
  exact (hasDerivAt_novelSquaredBVPLagrangian_1p1_wave_trivialX_pp T (φ ξ)
    (partialVec t ξ 0) (partialVec t ξ 1) (partialVec φ ξ 0) (partialVec φ ξ 1)).unique h1

/-- Euler–Lagrange residual `-(∂₀ J_t^0 + ∂₁ J_t^1)` for `t` (`eq:1p1dvareomt`, `eq:1p1deomt`). -/
noncomputable def wave1p1ElOpT (T : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  -(fderiv ℝ (fun ξ' ↦ wave1p1Jt0 T t φ ξ') ξ (Pi.single 0 1) +
    fderiv ℝ (fun ξ' ↦ wave1p1Jt1 T t φ ξ') ξ (Pi.single 1 1))

/-- Euler–Lagrange residual `-(∂₀ J_φ^0 + ∂₁ J_φ^1)` for `φ` (`eq:1p1deomphi`, repaired `1 / T`). -/
noncomputable def wave1p1ElOpPhi (T : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  -(fderiv ℝ (fun ξ' ↦ wave1p1Jphi0 T t φ ξ') ξ (Pi.single 0 1) +
    fderiv ℝ (fun ξ' ↦ wave1p1Jphi1 T t φ ξ') ξ (Pi.single 1 1))

private lemma setIntegral_fin1_eq_real (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x in Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), f (x 0)) = ∫ s in Icc a b, f s := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Icc a b = Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
    ext x; simp only [mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_one]; rfl
  rw [← hpre, ← (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    e.measurableEmbedding f (Icc a b)]; rfl

private lemma boxBoundarySum_fin2_congr {a b : Fin 2 → ℝ} (hle : a ≤ b)
    {F G : Fin 2 → (Fin 2 → ℝ) → ℝ} (h0 : ∀ ξ ∈ Icc a b, F 0 ξ = G 0 ξ)
    (h1 : ∀ ξ ∈ Icc a b, F 1 ξ = G 1 ξ) :
    TauCeti.boxBoundarySum a b F =
      ((∫ σ in Icc (a 1) (b 1), G 0 ![b 0, σ]) - (∫ σ in Icc (a 1) (b 1), G 0 ![a 0, σ])) +
      ((∫ τ in Icc (a 0) (b 0), G 1 ![τ, b 1]) - (∫ τ in Icc (a 0) (b 0), G 1 ![τ, a 1])) := by
  rw [TauCeti.boxBoundarySum_def, Fin.sum_univ_two]
  have ht : ∀ v, v = a 0 ∨ v = b 0 →
      (∫ x in Icc (a ∘ (0 : Fin 2).succAbove) (b ∘ (0 : Fin 2).succAbove),
        F 0 ((0 : Fin 2).insertNth v x)) = ∫ σ in Icc (a 1) (b 1), G 0 ![v, σ] := fun v hv ↦ by
    rw [show a ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 ↦ a 1 from by ext i; fin_cases i; rfl,
      show b ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 ↦ b 1 from by ext i; fin_cases i; rfl]
    simp_rw [show ∀ x : Fin 1 → ℝ, (0 : Fin 2).insertNth (α := fun _ ↦ ℝ) v x = ![v, x 0] from
      fun x ↦ by ext k; fin_cases k <;> rfl]
    rw [setIntegral_fin1_eq_real (a 1) (b 1) (fun σ ↦ F 0 ![v, σ])]
    refine setIntegral_congr_fun measurableSet_Icc fun σ hσ ↦ h0 ![v, σ] ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · rcases hv with rfl | rfl
        · exact le_rfl
        · exact hle 0
      · exact hσ.1
    · fin_cases i
      · rcases hv with rfl | rfl
        · exact hle 0
        · exact le_rfl
      · exact hσ.2
  have hs : ∀ v, v = a 1 ∨ v = b 1 →
      (∫ x in Icc (a ∘ (1 : Fin 2).succAbove) (b ∘ (1 : Fin 2).succAbove),
        F 1 ((1 : Fin 2).insertNth v x)) = ∫ τ in Icc (a 0) (b 0), G 1 ![τ, v] := fun v hv ↦ by
    rw [show a ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 ↦ a 0 from by ext i; fin_cases i; rfl,
      show b ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 ↦ b 0 from by ext i; fin_cases i; rfl]
    simp_rw [show ∀ x : Fin 1 → ℝ, (1 : Fin 2).insertNth (α := fun _ ↦ ℝ) v x = ![x 0, v] from
      fun x ↦ by ext k; fin_cases k <;> rfl]
    rw [setIntegral_fin1_eq_real (a 0) (b 0) (fun τ ↦ F 1 ![τ, v])]
    refine setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ h1 ![τ, v] ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact hτ.1
      · rcases hv with rfl | rfl
        · exact le_rfl
        · exact hle 1
    · fin_cases i
      · exact hτ.2
      · rcases hv with rfl | rfl
        · exact hle 1
        · exact le_rfl
  rw [ht _ (Or.inr rfl), ht _ (Or.inl rfl), hs _ (Or.inr rfl), hs _ (Or.inl rfl)]

/-- **Exact `(1+1)`D first variation (`eq:1p1dvareomt`–`eq:bndcnd1p1`)**: directional derivative of
`wave1p1Action` at `(t, φ)` along `(δt, δφ)`, decomposing into `wave1p1ElOpT`, `wave1p1ElOpPhi`,
and the four repaired `1 / T` temporal and spatial boundary integrals. -/
theorem hasDerivAt_wave1p1Action (T : ℝ) {a b : Fin 2 → ℝ} (hle : a ≤ b)
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    {t δt φ δφ : (Fin 2 → ℝ) → ℝ} (ht : ContDiffOn ℝ 2 t U) (hφ : ContDiffOn ℝ 2 φ U)
    (hδt : ContDiffOn ℝ 1 δt U) (hδφ : ContDiffOn ℝ 1 δφ U) :
    HasDerivAt
      (fun ε : ℝ ↦ wave1p1Action T a b (fun ξ ↦ t ξ + ε * δt ξ) (fun ξ ↦ φ ξ + ε * δφ ξ))
      ((∫ ξ in Icc a b, (wave1p1ElOpT T t φ ξ * δt ξ + wave1p1ElOpPhi T t φ ξ * δφ ξ)) +
        ((∫ σ in Icc (a 1) (b 1), wave1p1Jt0 T t φ ![b 0, σ] * δt ![b 0, σ]) -
          (∫ σ in Icc (a 1) (b 1), wave1p1Jt0 T t φ ![a 0, σ] * δt ![a 0, σ])) +
        ((∫ τ in Icc (a 0) (b 0), wave1p1Jt1 T t φ ![τ, b 1] * δt ![τ, b 1]) -
          (∫ τ in Icc (a 0) (b 0), wave1p1Jt1 T t φ ![τ, a 1] * δt ![τ, a 1])) +
        ((∫ σ in Icc (a 1) (b 1), wave1p1Jphi0 T t φ ![b 0, σ] * δφ ![b 0, σ]) -
          (∫ σ in Icc (a 1) (b 1), wave1p1Jphi0 T t φ ![a 0, σ] * δφ ![a 0, σ])) +
        ((∫ τ in Icc (a 0) (b 0), wave1p1Jphi1 T t φ ![τ, b 1] * δφ ![τ, b 1]) -
          (∫ τ in Icc (a 0) (b 0), wave1p1Jphi1 T t φ ![τ, a 1] * δφ ![τ, a 1]))) 0 := by
  let X : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ζ ↦ ![t ζ, ζ 1]
  let δX : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ζ ↦ ![δt ζ, 0]
  have hX : ContDiffOn ℝ 2 X U := contDiffOn_pi.mpr fun μ ↦ by
    fin_cases μ
    · simpa [X] using ht
    · simpa [X] using (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn
  have hδX : ContDiffOn ℝ 1 δX U := contDiffOn_pi.mpr fun μ ↦ by
    fin_cases μ
    · simpa [δX] using hδt
    · simpa [δX] using contDiffOn_const
  have ht_d : ∀ ξ ∈ U, DifferentiableAt ℝ t ξ := fun ξ hξ ↦
    ((ht.of_le (by decide)).differentiableOn one_ne_zero ξ hξ).differentiableAt (hU.mem_nhds hξ)
  have hδt_d : ∀ ξ ∈ U, DifferentiableAt ℝ δt ξ := fun ξ hξ ↦
    (hδt.differentiableOn one_ne_zero ξ hξ).differentiableAt (hU.mem_nhds hξ)
  have hd := hasDerivAt_novelSquaredBVPAction (minkowskiMetric 1 1) T
    (V := fun _ ↦ 0) (V' := fun _ ↦ 0) contDiff_const (fun y ↦ hasDerivAt_const y (0 : ℝ))
    hle hU hsub hX hφ hδX hδφ
  rw [show (fun ε : ℝ ↦ wave1p1Action T a b (fun ξ ↦ t ξ + ε * δt ξ) (fun ξ ↦ φ ξ + ε * δφ ξ)) =
      fun ε : ℝ ↦ novelSquaredBVPAction (minkowskiMetric 1 1) T (fun _ ↦ 0) a b
        (fun ξ ↦ X ξ + ε • δX ξ) (fun ξ ↦ φ ξ + ε • δφ ξ) from funext fun ε ↦ by
    have hdiff : ∀ ξ ∈ Icc a b, DifferentiableAt ℝ (fun ζ ↦ t ζ + ε * δt ζ) ξ := fun ξ hξ ↦
      (ht_d ξ (hsub hξ)).add ((hδt_d ξ (hsub hξ)).const_mul ε)
    rw [wave1p1Action_eq_novelSquaredBVPAction T a b hdiff]
    congr 1; ext ξ μ; fin_cases μ <;> simp [X, δX]]
  refine hd.congr_deriv ?_
  have helT : ∀ ξ ∈ Icc a b,
      elOperatorX (minkowskiMetric 1 1) T (fun _ ↦ 0) X φ ξ 0 = wave1p1ElOpT T t φ ξ :=
    fun ξ hξ ↦ by
    have hn := hU.mem_nhds (hsub hξ)
    have h0 : (fun ζ ↦ bvpMomentumX (minkowskiMetric 1 1) T (fun _ ↦ 0) X φ ζ 0 0) =ᶠ[𝓝 ξ]
        wave1p1Jt0 T t φ :=
      eventually_of_mem hn fun ζ hζ ↦ (wave1p1Jt0_eq_bvpMomentumX T φ (ht_d ζ hζ)).symm
    have h1 : (fun ζ ↦ bvpMomentumX (minkowskiMetric 1 1) T (fun _ ↦ 0) X φ ζ 0 1) =ᶠ[𝓝 ξ]
        wave1p1Jt1 T t φ :=
      eventually_of_mem hn fun ζ hζ ↦ (wave1p1Jt1_eq_bvpMomentumX T φ (ht_d ζ hζ)).symm
    rw [elOperatorX_def, wave1p1ElOpT, Fin.sum_univ_two, h0.fderiv_eq, h1.fderiv_eq]
  have helφ : ∀ ξ ∈ Icc a b,
      elOperatorφ (minkowskiMetric 1 1) T (fun _ ↦ 0) X φ ξ = wave1p1ElOpPhi T t φ ξ :=
    fun ξ hξ ↦ by
    have hn := hU.mem_nhds (hsub hξ)
    have h0 : (fun ζ ↦ bvpMomentumφ (minkowskiMetric 1 1) T X φ ζ 0) =ᶠ[𝓝 ξ]
        wave1p1Jphi0 T t φ :=
      eventually_of_mem hn fun ζ hζ ↦ (wave1p1Jphi0_eq_bvpMomentumφ T φ (ht_d ζ hζ)).symm
    have h1 : (fun ζ ↦ bvpMomentumφ (minkowskiMetric 1 1) T X φ ζ 1) =ᶠ[𝓝 ξ]
        wave1p1Jphi1 T t φ :=
      eventually_of_mem hn fun ζ hζ ↦ (wave1p1Jphi1_eq_bvpMomentumφ T φ (ht_d ζ hζ)).symm
    rw [elOperatorφ_def, bvpForceφ_apply, zero_div, zero_mul, mul_zero, zero_sub,
      wave1p1ElOpPhi, Fin.sum_univ_two, h0.fderiv_eq, h1.fderiv_eq]
  have hbulk : (∫ ξ in Icc a b,
        (∑ μ : Fin 2, elOperatorX (minkowskiMetric 1 1) T (fun _ ↦ 0) X φ ξ μ * δX ξ μ +
          elOperatorφ (minkowskiMetric 1 1) T (fun _ ↦ 0) X φ ξ * δφ ξ)) =
      ∫ ξ in Icc a b, (wave1p1ElOpT T t φ ξ * δt ξ + wave1p1ElOpPhi T t φ ξ * δφ ξ) :=
    setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ by
      rw [Fin.sum_univ_two, helT ξ hξ, helφ ξ hξ]; simp [δX]
  have hbndX := boxBoundarySum_fin2_congr hle
    (F := fun n ξ ↦ ∑ μ : Fin 2,
      bvpMomentumX (minkowskiMetric 1 1) T (fun _ ↦ 0) X φ ξ μ n * δX ξ μ)
    (G := fun n ξ ↦ (match n with | 0 => wave1p1Jt0 T t φ ξ | 1 => wave1p1Jt1 T t φ ξ) * δt ξ)
    (fun ξ hξ ↦ by
      rw [Fin.sum_univ_two, ← wave1p1Jt0_eq_bvpMomentumX T φ (ht_d ξ (hsub hξ))]; simp [δX])
    (fun ξ hξ ↦ by
      rw [Fin.sum_univ_two, ← wave1p1Jt1_eq_bvpMomentumX T φ (ht_d ξ (hsub hξ))]; simp [δX])
  have hbndφ := boxBoundarySum_fin2_congr hle
    (F := fun n ξ ↦ bvpMomentumφ (minkowskiMetric 1 1) T X φ ξ n * δφ ξ)
    (G := fun n ξ ↦ (match n with | 0 => wave1p1Jphi0 T t φ ξ | 1 => wave1p1Jphi1 T t φ ξ) * δφ ξ)
    (fun ξ hξ ↦ by rw [← wave1p1Jphi0_eq_bvpMomentumφ T φ (ht_d ξ (hsub hξ))])
    (fun ξ hξ ↦ by rw [← wave1p1Jphi1_eq_bvpMomentumφ T φ (ht_d ξ (hsub hξ))])
  rw [hbulk, hbndX, hbndφ]; ring

/-- Speed-`c` `(1+1)`D field Euler–Lagrange operator from lines 836–837 (`eq:1p1deomphi`). -/
noncomputable def wave1p1ElOpPhiC (c : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ (fun ξ' ↦ partialVec φ ξ' 0 * (c ^ 2 * partialVec t ξ' 1 ^ 2 - 1) -
      c ^ 2 * partialVec φ ξ' 1 * partialVec t ξ' 0 * partialVec t ξ' 1) ξ (Pi.single 0 1) +
    fderiv ℝ (fun ξ' ↦ c ^ 2 * partialVec φ ξ' 1 * partialVec t ξ' 0 ^ 2 -
      c ^ 2 * partialVec φ ξ' 0 * partialVec t ξ' 0 * partialVec t ξ' 1) ξ (Pi.single 1 1)

private lemma fderiv_const_mul_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (f : E → ℝ) (x v : E) : fderiv ℝ (fun y ↦ k * f y) x v = k * fderiv ℝ f x v := by
  by_cases hk : k = 0; · simp [hk]
  by_cases hd : DifferentiableAt ℝ f x
  · exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_const_mul hd k)
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ k * f y) x := fun h ↦ hd <| by
      rw [show f = fun y ↦ k⁻¹ * (k * f y) from funext fun y ↦ by simp [hk]]; exact h.const_mul k⁻¹
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]; simp

/-- Recovery of the conventional `(1+1)`D scalar wave operator `-∂²_τ φ + c² ∂²_σ φ` when
`t(τ, σ) = τ` and `x(τ, σ) = σ` (lines 834–838). -/
theorem wave1p1ElOpPhiC_trivialT (c : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) :
    wave1p1ElOpPhiC c (fun ζ ↦ ζ 0) φ ξ =
      -(fderiv ℝ (fun ξ' ↦ partialVec φ ξ' 0) ξ (Pi.single 0 1)) +
        c ^ 2 * fderiv ℝ (fun ξ' ↦ partialVec φ ξ' 1) ξ (Pi.single 1 1) := by
  have ht0 : ∀ ζ : Fin 2 → ℝ, partialVec (fun z : Fin 2 → ℝ ↦ z 0) ζ 0 = 1 := fun ζ ↦ by
    rw [partialVec_apply, (hasFDerivAt_fin2_proj 0 ζ).fderiv]; simp
  have ht1 : ∀ ζ : Fin 2 → ℝ, partialVec (fun z : Fin 2 → ℝ ↦ z 0) ζ 1 = 0 := fun ζ ↦ by
    rw [partialVec_apply, (hasFDerivAt_fin2_proj 0 ζ).fderiv]; simp
  unfold wave1p1ElOpPhiC; simp_rw [ht0, ht1]
  rw [show (fun ξ' ↦ partialVec φ ξ' 0 * (c ^ 2 * 0 ^ 2 - 1) -
        c ^ 2 * partialVec φ ξ' 1 * 1 * 0) = fun ξ' ↦ (-1 : ℝ) * partialVec φ ξ' 0 from
      funext fun _ ↦ by ring,
    show (fun ξ' ↦ c ^ 2 * partialVec φ ξ' 1 * 1 ^ 2 -
        c ^ 2 * partialVec φ ξ' 0 * 1 * 0) = fun ξ' ↦ c ^ 2 * partialVec φ ξ' 1 from
      funext fun _ ↦ by ring, fderiv_const_mul_eval, fderiv_const_mul_eval]; ring

/-- In the large-tension limit `T → ∞`, `wave1p1Jt0 T t φ ξ` converges to `∂₀ t(ξ)` (line 840). -/
theorem tendsto_wave1p1Jt0_atTop (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) :
    Tendsto (fun T : ℝ ↦ wave1p1Jt0 T t φ ξ) atTop (𝓝 (partialVec t ξ 0)) := by
  simpa [wave1p1Jt0] using (tendsto_const_nhds (x := partialVec t ξ 0)).add
    (tendsto_inv_atTop_zero.mul (tendsto_const_nhds (x :=
      partialVec φ ξ 1 ^ 2 * partialVec t ξ 0 -
        partialVec φ ξ 0 * partialVec φ ξ 1 * partialVec t ξ 1)))

/-- In the large-tension limit `T → ∞`, `wave1p1Jt1 T t φ ξ` converges to `0` (line 840). -/
theorem tendsto_wave1p1Jt1_atTop (t φ : (Fin 2 → ℝ) → ℝ) (ξ : Fin 2 → ℝ) :
    Tendsto (fun T : ℝ ↦ wave1p1Jt1 T t φ ξ) atTop (𝓝 0) := by
  simpa [wave1p1Jt1] using tendsto_inv_atTop_zero.mul (tendsto_const_nhds (x :=
    partialVec φ ξ 0 ^ 2 * partialVec t ξ 1 -
      partialVec φ ξ 0 * partialVec φ ξ 1 * partialVec t ξ 0))

/-- For any linear time sheet `t(τ, σ) = t_IC(σ) + td_IC(σ) * τ`, `∂₀ t = td_IC(σ)` and
`∂₀² t = 0` identically (line 840). -/
theorem linearSheet_second_tau_deriv_eq_zero {tIC tdIC : ℝ → ℝ}
    (htIC : Differentiable ℝ tIC) (htdIC : Differentiable ℝ tdIC) (ξ : Fin 2 → ℝ) :
    let sheet : (Fin 2 → ℝ) → ℝ := fun ζ ↦ tIC (ζ 1) + tdIC (ζ 1) * ζ 0
    partialVec sheet ξ 0 = tdIC (ξ 1) ∧
      fderiv ℝ (fun ζ ↦ partialVec sheet ζ 0) ξ (Pi.single 0 1) = 0 := by
  intro sheet
  have hpart : ∀ ζ : Fin 2 → ℝ, partialVec sheet ζ 0 = tdIC (ζ 1) := fun ζ ↦ by
    have hsum : HasFDerivAt sheet _ ζ :=
      ((htIC (ζ 1)).hasDerivAt.comp_hasFDerivAt ζ (hasFDerivAt_fin2_proj 1 ζ)).add
        (((htdIC (ζ 1)).hasDerivAt.comp_hasFDerivAt ζ (hasFDerivAt_fin2_proj 1 ζ)).mul
          (hasFDerivAt_fin2_proj 0 ζ))
    rw [partialVec_apply, hsum.fderiv]; simp
  refine ⟨hpart ξ, ?_⟩; simp_rw [hpart]
  have hd : HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ tdIC (ζ 1)) _ ξ :=
    (htdIC (ξ 1)).hasDerivAt.comp_hasFDerivAt ξ (hasFDerivAt_fin2_proj 1 ξ)
  rw [hd.fderiv]; simp

/-- **Spatial boundary flexibility (Dirichlet BC on `φ`, `eq:bndcnd1p1`, line 851)**: vanishing `φ`
and `δφ` along `σ = σ₀` imply `∂₀ φ = 0`, making both spatial boundary integrands vanish with no
boundary condition on `t` or `δt`. -/
theorem wave1p1_spatial_boundary_vanish_of_dirichlet_phi (T σ₀ τ : ℝ)
    (t δt φ δφ : (Fin 2 → ℝ) → ℝ) (hφ_diff : DifferentiableAt ℝ φ ![τ, σ₀])
    (hφ_zero : ∀ s : ℝ, φ ![s, σ₀] = 0) (hδφ_zero : δφ ![τ, σ₀] = 0) :
    partialVec φ ![τ, σ₀] 0 = 0 ∧
      wave1p1Jt1 T t φ ![τ, σ₀] * δt ![τ, σ₀] = 0 ∧
      wave1p1Jphi1 T t φ ![τ, σ₀] * δφ ![τ, σ₀] = 0 := by
  have hd2 : HasDerivAt (fun s : ℝ ↦ φ ![s, σ₀]) 0 τ := by
    rw [show (fun s : ℝ ↦ φ ![s, σ₀]) = fun _ ↦ 0 from funext hφ_zero]; exact hasDerivAt_const τ 0
  have hpd0 : partialVec φ ![τ, σ₀] 0 = 0 :=
    (hφ_diff.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_pair_fst τ σ₀)).unique hd2
  exact ⟨hpd0, by rw [wave1p1Jt1, hpd0]; ring, by rw [hδφ_zero, mul_zero]⟩

/-- **Spatial boundary flexibility (gradient BC on `t`, `eq:bndcnd1p1`, line 851)**: vanishing
`∂₀ t` and `∂₁ t` at `(τ, σ₀)` make both spatial boundary integrands vanish for any `φ, δφ, δt`. -/
theorem wave1p1_spatial_boundary_vanish_of_t_grad_zero (T σ₀ τ : ℝ) (t δt φ δφ : (Fin 2 → ℝ) → ℝ)
    (ht0 : partialVec t ![τ, σ₀] 0 = 0) (ht1 : partialVec t ![τ, σ₀] 1 = 0) :
    wave1p1Jt1 T t φ ![τ, σ₀] * δt ![τ, σ₀] = 0 ∧
      wave1p1Jphi1 T t φ ![τ, σ₀] * δφ ![τ, σ₀] = 0 := by
  rw [wave1p1Jt1, wave1p1Jphi1, ht0, ht1]; exact ⟨by ring, by ring⟩

/-- **Spatial boundary flexibility (Dirichlet BC on `t`, `eq:bndcnd1p1`, line 851)**: constant `t`
along `σ = σ₀` and `δt(τ, σ₀) = 0` make both spatial boundary integrands vanish for any `φ, δφ`. -/
theorem wave1p1_spatial_boundary_vanish_of_dirichlet_t (T σ₀ τ c : ℝ)
    (t δt φ δφ : (Fin 2 → ℝ) → ℝ) (ht_diff : DifferentiableAt ℝ t ![τ, σ₀])
    (ht_const : ∀ s : ℝ, t ![s, σ₀] = c) (hδt_zero : δt ![τ, σ₀] = 0) :
    partialVec t ![τ, σ₀] 0 = 0 ∧
      wave1p1Jt1 T t φ ![τ, σ₀] * δt ![τ, σ₀] = 0 ∧
      wave1p1Jphi1 T t φ ![τ, σ₀] * δφ ![τ, σ₀] = 0 := by
  have hd2 : HasDerivAt (fun s : ℝ ↦ t ![s, σ₀]) 0 τ := by
    rw [show (fun s : ℝ ↦ t ![s, σ₀]) = fun _ ↦ c from funext ht_const]; exact hasDerivAt_const τ c
  have htd0 : partialVec t ![τ, σ₀] 0 = 0 :=
    (ht_diff.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_pair_fst τ σ₀)).unique hd2
  exact ⟨htd0, by rw [hδt_zero, mul_zero], by rw [wave1p1Jphi1, htd0]; ring⟩

/-- Continuum `(1+1)`D time-translation Noether charge `Q_t(τ) = ∫ σ ∈ [σ_i, σ_f], J_t^0(τ, σ)`
(`eq:1p1dnoethcont`, line 863). -/
noncomputable def wave1p1NoetherCharge (T σ_i σ_f : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (τ : ℝ) : ℝ :=
  ∫ σ in Icc σ_i σ_f, wave1p1Jt0 T t φ ![τ, σ]

/-- Definitional unfolding lemma for `wave1p1NoetherCharge`. -/
lemma wave1p1NoetherCharge_def (T σ_i σ_f : ℝ) (t φ : (Fin 2 → ℝ) → ℝ) (τ : ℝ) :
    wave1p1NoetherCharge T σ_i σ_f t φ τ =
      ∫ σ in Icc σ_i σ_f, wave1p1Jt0 T t φ ![τ, σ] := rfl

/-- Exact agreement between `wave1p1NoetherCharge` and `noetherCharge` from `ContinuumNoether`. -/
theorem wave1p1NoetherCharge_eq_noetherCharge (T σ_i σ_f : ℝ) {t : (Fin 2 → ℝ) → ℝ}
    (φ : (Fin 2 → ℝ) → ℝ) (τ : ℝ) (ht : ∀ σ ∈ Icc σ_i σ_f, DifferentiableAt ℝ t ![τ, σ]) :
    wave1p1NoetherCharge T σ_i σ_f t φ τ =
      noetherCharge (minkowskiMetric 1 1) T (fun _ ↦ 0)
        (fun _ : Fin 1 ↦ σ_i) (fun _ : Fin 1 ↦ σ_f)
        (fun ζ ↦ ![t ζ, ζ 1]) (fun _ ↦ ![1, 0]) φ τ := by
  rw [wave1p1NoetherCharge, noetherCharge_def, ← setIntegral_fin1_eq_real]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  rw [show Fin.cons τ x = ![τ, x 0] from by ext i; fin_cases i <;> rfl, noetherCurrent_def,
    Fin.sum_univ_two, ← wave1p1Jt0_eq_bvpMomentumX T φ (ht (x 0) ⟨hx.1 0, hx.2 0⟩)]; simp

private lemma contDiffOn_wave1p1Jt0 (T : ℝ) {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {t φ : (Fin 2 → ℝ) → ℝ} (ht : ContDiffOn ℝ 2 t U) (hφ : ContDiffOn ℝ 2 φ U) :
    ContDiffOn ℝ 1 (wave1p1Jt0 T t φ) U := by
  have hdt := contDiffOn_partialVec hU (m := 1) (by norm_num) ht
  have hdφ := contDiffOn_partialVec hU (m := 1) (by norm_num) hφ
  exact (contDiffOn_pi.mp hdt 0).add (contDiffOn_const.mul
    ((((contDiffOn_pi.mp hdφ 1).pow 2).mul (contDiffOn_pi.mp hdt 0)).sub
      (((contDiffOn_pi.mp hdφ 0).mul (contDiffOn_pi.mp hdφ 1)).mul (contDiffOn_pi.mp hdt 1))))

private lemma contDiffOn_wave1p1Jt1 (T : ℝ) {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {t φ : (Fin 2 → ℝ) → ℝ} (ht : ContDiffOn ℝ 2 t U) (hφ : ContDiffOn ℝ 2 φ U) :
    ContDiffOn ℝ 1 (wave1p1Jt1 T t φ) U := by
  have hdt := contDiffOn_partialVec hU (m := 1) (by norm_num) ht
  have hdφ := contDiffOn_partialVec hU (m := 1) (by norm_num) hφ
  exact contDiffOn_const.mul
    ((((contDiffOn_pi.mp hdφ 0).pow 2).mul (contDiffOn_pi.mp hdt 1)).sub
      (((contDiffOn_pi.mp hdφ 0).mul (contDiffOn_pi.mp hdφ 1)).mul (contDiffOn_pi.mp hdt 0)))

/-- **Time derivative of the `(1+1)`D continuum Noether charge (lines 868–871)**: on any `C^2`
solution of `eq:1p1deomt` (`wave1p1ElOpT = 0`), `dQ_t / dτ = -(J_t^1(τ, σ_f) - J_t^1(τ, σ_i))`. -/
theorem hasDerivAt_wave1p1NoetherCharge (T : ℝ) {σ_i σ_f : ℝ} (hσ : σ_i ≤ σ_f)
    {u : Set ℝ} (hu : IsOpen u) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ u) {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hsub : ∀ τ ∈ u, ∀ σ ∈ Icc σ_i σ_f, (![τ, σ] : Fin 2 → ℝ) ∈ U)
    {t φ : (Fin 2 → ℝ) → ℝ} (ht : ContDiffOn ℝ 2 t U) (hφ : ContDiffOn ℝ 2 φ U)
    (heom : ∀ ξ ∈ U, wave1p1ElOpT T t φ ξ = 0) :
    HasDerivAt (wave1p1NoetherCharge T σ_i σ_f t φ)
      (-(wave1p1Jt1 T t φ ![τ₀, σ_f] - wave1p1Jt1 T t φ ![τ₀, σ_i])) τ₀ := by
  have hJ0 := contDiffOn_wave1p1Jt0 T hU ht hφ; have hJ1 := contDiffOn_wave1p1Jt1 T hU ht hφ
  have hmk : Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦ (![p.1, p.2 0] : Fin 2 → ℝ)) :=
    continuous_pi fun k ↦ by
      fin_cases k
      · exact continuous_fst
      · exact (continuous_apply 0).comp continuous_snd
  have hmaps : MapsTo (fun p : ℝ × (Fin 1 → ℝ) ↦ (![p.1, p.2 0] : Fin 2 → ℝ))
      (u ×ˢ Icc (fun _ : Fin 1 ↦ σ_i) (fun _ : Fin 1 ↦ σ_f)) U :=
    fun p hp ↦ hsub p.1 hp.1 (p.2 0) ⟨hp.2.1 0, hp.2.2 0⟩
  let F : ℝ → (Fin 1 → ℝ) → ℝ := fun τ x ↦ wave1p1Jt0 T t φ ![τ, x 0]
  let F' : ℝ → (Fin 1 → ℝ) → ℝ := fun τ x ↦ fderiv ℝ (wave1p1Jt0 T t φ) ![τ, x 0] (Pi.single 0 1)
  have hFc : ContinuousOn F.uncurry (u ×ˢ Icc (fun _ : Fin 1 ↦ σ_i) (fun _ : Fin 1 ↦ σ_f)) :=
    hJ0.continuousOn.comp hmk.continuousOn hmaps
  have hd0 : ContDiffOn ℝ 0 (fun ξ ↦ fderiv ℝ (wave1p1Jt0 T t φ) ξ (Pi.single 0 1)) U :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).contDiff.comp_contDiffOn
      (hJ0.fderiv_of_isOpen hU (by norm_num))
  have hF'c : ContinuousOn F'.uncurry (u ×ˢ Icc (fun _ : Fin 1 ↦ σ_i) (fun _ : Fin 1 ↦ σ_f)) :=
    hd0.continuousOn.comp hmk.continuousOn hmaps
  have hderiv : ∀ τ ∈ u, ∀ x ∈ Icc (fun _ : Fin 1 ↦ σ_i) (fun _ : Fin 1 ↦ σ_f),
      HasDerivAt (F · x) (F' τ x) τ := fun τ hτ x hx ↦ by
    have hmem : (![τ, x 0] : Fin 2 → ℝ) ∈ U := hsub τ hτ (x 0) ⟨hx.1 0, hx.2 0⟩
    exact ((hJ0.differentiableOn one_ne_zero ![τ, x 0] hmem).differentiableAt
      (hU.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_pair_fst τ (x 0))
  rw [show wave1p1NoetherCharge T σ_i σ_f t φ =
      fun τ ↦ ∫ x in Icc (fun _ : Fin 1 ↦ σ_i) (fun _ : Fin 1 ↦ σ_f), F τ x from
    funext fun τ ↦ (setIntegral_fin1_eq_real σ_i σ_f (fun σ ↦ wave1p1Jt0 T t φ ![τ, σ])).symm]
  refine (hasDerivAt_setIntegral_Icc_of_continuousOn hu hτ₀ hFc hF'c hderiv).congr_deriv ?_
  rw [setIntegral_fin1_eq_real σ_i σ_f
    (fun σ ↦ fderiv ℝ (wave1p1Jt0 T t φ) ![τ₀, σ] (Pi.single 0 1))]
  have hpt : ∀ σ ∈ Icc σ_i σ_f, fderiv ℝ (wave1p1Jt0 T t φ) ![τ₀, σ] (Pi.single 0 1) =
      -(fderiv ℝ (wave1p1Jt1 T t φ) ![τ₀, σ] (Pi.single 1 1)) := fun σ hσm ↦ by
    have h0 := heom ![τ₀, σ] (hsub τ₀ hτ₀ σ hσm); rw [wave1p1ElOpT, neg_eq_zero] at h0; linarith
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_neg,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hσ]; congr 1
  have hftc_d : ∀ σ ∈ uIcc σ_i σ_f, HasDerivAt (fun s : ℝ ↦ wave1p1Jt1 T t φ ![τ₀, s])
      (fderiv ℝ (wave1p1Jt1 T t φ) ![τ₀, σ] (Pi.single 1 1)) σ := fun σ hσm ↦ by
    rw [Set.uIcc_of_le hσ] at hσm; have hmem := hsub τ₀ hτ₀ σ hσm
    exact ((hJ1.differentiableOn one_ne_zero ![τ₀, σ] hmem).differentiableAt
      (hU.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt σ (hasDerivAt_pair_snd τ₀ σ)
  have hftc_c : ContinuousOn (fun σ ↦ fderiv ℝ (wave1p1Jt1 T t φ) ![τ₀, σ] (Pi.single 1 1))
      (uIcc σ_i σ_f) := by
    rw [Set.uIcc_of_le hσ]
    have hd1 : ContDiffOn ℝ 0 (fun ξ ↦ fderiv ℝ (wave1p1Jt1 T t φ) ξ (Pi.single 1 1)) U :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1)).contDiff.comp_contDiffOn
        (hJ1.fderiv_of_isOpen hU (by norm_num))
    exact hd1.continuousOn.comp
      (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact continuous_id).continuousOn
      (fun σ hσm ↦ hsub τ₀ hτ₀ σ hσm)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_d hftc_c.intervalIntegrable

/-- **Exact conservation of the `(1+1)`D continuum Noether charge under homogeneous Dirichlet BC on
`φ` (lines 868–872)**: on solutions of `eq:1p1deomt` with `φ(τ, σ_i) = φ(τ, σ_f) = 0`,
`wave1p1NoetherCharge` is constant across `[τ_i, τ_f]`. -/
theorem wave1p1NoetherCharge_const_of_dirichlet (T : ℝ)
    {τ_i τ_f σ_i σ_f : ℝ} (hτ : τ_i ≤ τ_f) (hσ : σ_i ≤ σ_f) {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hsub : ∀ τ ∈ Icc τ_i τ_f, ∀ σ ∈ Icc σ_i σ_f, (![τ, σ] : Fin 2 → ℝ) ∈ U)
    {t φ : (Fin 2 → ℝ) → ℝ} (ht : ContDiffOn ℝ 2 t U) (hφ : ContDiffOn ℝ 2 φ U)
    (heom : ∀ ξ ∈ U, wave1p1ElOpT T t φ ξ = 0) (hdir_l : ∀ τ ∈ Ioo τ_i τ_f, φ ![τ, σ_i] = 0)
    (hdir_r : ∀ τ ∈ Ioo τ_i τ_f, φ ![τ, σ_f] = 0) :
    ∀ τ₁ ∈ Icc τ_i τ_f, ∀ τ₂ ∈ Icc τ_i τ_f,
      wave1p1NoetherCharge T σ_i σ_f t φ τ₁ = wave1p1NoetherCharge T σ_i σ_f t φ τ₂ := by
  rcases eq_or_lt_of_le hτ with rfl | hlt_τ
  · intro τ₁ h₁ τ₂ h₂; rw [Set.mem_Icc, ← le_antisymm_iff] at h₁ h₂; rw [h₁.symm, h₂.symm]
  · let Q := wave1p1NoetherCharge T σ_i σ_f t φ
    let G : ℝ → ℝ → ℝ := fun τ σ ↦ wave1p1Jt0 T t φ ![τ, σ]
    have hGc : ContinuousOn G.uncurry (Icc τ_i τ_f ×ˢ Icc σ_i σ_f) :=
      (contDiffOn_wave1p1Jt0 T hU ht hφ).continuousOn.comp
        (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_fst
          · exact continuous_snd).continuousOn
        (fun p hp ↦ hsub p.1 hp.1 p.2 hp.2)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hGc.norm
    have hQ_cont : ContinuousOn Q (Icc τ_i τ_f) := MeasureTheory.continuousOn_of_dominated
      (F := G) (bound := fun _ ↦ B)
      (fun τ hτm ↦ (hGc.uncurry_left τ hτm).aestronglyMeasurable_of_subset_isCompact
        isCompact_Icc measurableSet_Icc Subset.rfl)
      (fun τ hτm ↦ ae_restrict_of_forall_mem measurableSet_Icc fun σ hσm ↦
        hB ⟨(τ, σ), ⟨hτm, hσm⟩, rfl⟩) (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      (ae_restrict_of_forall_mem measurableSet_Icc fun σ hσm ↦ hGc.comp (f := fun τ : ℝ ↦ (τ, σ))
        (continuous_id.prodMk continuous_const).continuousOn (fun τ hτm ↦ ⟨hτm, hσm⟩))
    have hpd0 : ∀ σ₀ ∈ Icc σ_i σ_f, (∀ s ∈ Ioo τ_i τ_f, φ ![s, σ₀] = 0) →
        ∀ τ ∈ Ioo τ_i τ_f, partialVec φ ![τ, σ₀] 0 = 0 := fun σ₀ hσ₀ hdir τ hτm ↦ by
      have hm := hsub τ (Ioo_subset_Icc_self hτm) σ₀ hσ₀
      exact ((((hφ.of_le (by decide)).differentiableOn one_ne_zero ![τ, σ₀] hm).differentiableAt
        (hU.mem_nhds hm)).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_pair_fst τ σ₀)).unique
        ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
          (eventually_of_mem (isOpen_Ioo.mem_nhds hτm) hdir))
    have hQd : ∀ τ ∈ Ioo τ_i τ_f, HasDerivAt Q 0 τ := fun τ hτm ↦ by
      have hd := hasDerivAt_wave1p1NoetherCharge T hσ isOpen_Ioo hτm hU
        (fun s hs σ hσm ↦ hsub s (Ioo_subset_Icc_self hs) σ hσm) ht hφ heom
      have hl : wave1p1Jt1 T t φ ![τ, σ_i] = 0 := by
        rw [wave1p1Jt1, hpd0 σ_i ⟨le_rfl, hσ⟩ hdir_l τ hτm]; ring
      have hr : wave1p1Jt1 T t φ ![τ, σ_f] = 0 := by
        rw [wave1p1Jt1, hpd0 σ_f ⟨hσ, le_rfl⟩ hdir_r τ hτm]; ring
      simpa [hl, hr] using hd
    have hcIoo : ∀ x ∈ Ioo τ_i τ_f, ∀ y ∈ Ioo τ_i τ_f, Q x = Q y := fun x hx y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hQd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hQd s hs).deriv) hx hy
    let mid : ℝ := (τ_i + τ_f) / 2
    have hmid : mid ∈ Ioo τ_i τ_f := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hval : ∀ τ ∈ Icc τ_i τ_f, Q τ = Q mid := fun τ hτm ↦ by
      obtain ⟨seq, hsm, hsl⟩ :=
        mem_closure_iff_seq_limit.mp (by rw [closure_Ioo hlt_τ.ne]; exact hτm)
      have hlim : Tendsto (Q ∘ seq) atTop (𝓝 (Q τ)) := (hQ_cont τ hτm).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hsl
          (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hsm n)))
      rw [show Q ∘ seq = fun _ ↦ Q mid from funext fun n ↦ hcIoo (seq n) (hsm n) mid hmid] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    exact fun τ₁ h₁ τ₂ h₂ ↦ (hval τ₁ h₁).trans (hval τ₂ h₂).symm

/-- Continuum `(1+1)`D Lagrange-multiplier IBVP action `ℰ_IBVP^L` (`eq:1p1dEIBVPc`,
lines 879–889). -/
noncomputable def wave1p1IBVPLagrangeAction (T : ℝ) (a b : Fin 2 → ℝ)
    (tIC dtIC φIC dφIC tsBCL tsBCR φsBCL φsBCR : ℝ → ℝ) (t₁ t₂ φ₁ φ₂ : (Fin 2 → ℝ) → ℝ)
    (lamT lamPhi lamTildeT lamTildePhi gamT gamPhi gamTildeT gamTildePhi : ℝ → ℝ)
    (kapT kapPhi kapTildeT kapTildePhi xiT xiPhi xiTildeT xiTildePhi : ℝ → ℝ) : ℝ :=
  wave1p1Action T a b t₁ φ₁ - wave1p1Action T a b t₂ φ₂ +
    (∫ σ in Icc (a 1) (b 1),
      (lamT σ * (t₁ ![a 0, σ] - tIC σ) + lamPhi σ * (φ₁ ![a 0, σ] - φIC σ) +
        lamTildeT σ * (partialVec t₁ ![a 0, σ] 0 - dtIC σ) +
        lamTildePhi σ * (partialVec φ₁ ![a 0, σ] 0 - dφIC σ) +
        gamT σ * (t₁ ![b 0, σ] - t₂ ![b 0, σ]) + gamPhi σ * (φ₁ ![b 0, σ] - φ₂ ![b 0, σ]) +
        gamTildeT σ * (partialVec t₁ ![b 0, σ] 0 - partialVec t₂ ![b 0, σ] 0) +
        gamTildePhi σ * (partialVec φ₁ ![b 0, σ] 0 - partialVec φ₂ ![b 0, σ] 0))) +
    (∫ τ in Icc (a 0) (b 0),
      (kapT τ * (t₁ ![τ, a 1] - tsBCL τ) + kapPhi τ * (φ₁ ![τ, a 1] - φsBCL τ) +
        kapTildeT τ * (t₁ ![τ, b 1] - tsBCR τ) + kapTildePhi τ * (φ₁ ![τ, b 1] - φsBCR τ) +
        xiT τ * (t₂ ![τ, a 1] - tsBCL τ) + xiPhi τ * (φ₂ ![τ, a 1] - φsBCL τ) +
        xiTildeT τ * (t₂ ![τ, b 1] - tsBCR τ) + xiTildePhi τ * (φ₂ ![τ, b 1] - φsBCR τ)))

/-- Definitional unfolding lemma for `wave1p1IBVPLagrangeAction`. -/
lemma wave1p1IBVPLagrangeAction_def (T : ℝ) (a b : Fin 2 → ℝ)
    (tIC dtIC φIC dφIC tsBCL tsBCR φsBCL φsBCR : ℝ → ℝ) (t₁ t₂ φ₁ φ₂ : (Fin 2 → ℝ) → ℝ)
    (lamT lamPhi lamTildeT lamTildePhi gamT gamPhi gamTildeT gamTildePhi : ℝ → ℝ)
    (kapT kapPhi kapTildeT kapTildePhi xiT xiPhi xiTildeT xiTildePhi : ℝ → ℝ) :
    wave1p1IBVPLagrangeAction T a b tIC dtIC φIC dφIC tsBCL tsBCR φsBCL φsBCR t₁ t₂ φ₁ φ₂
      lamT lamPhi lamTildeT lamTildePhi gamT gamPhi gamTildeT gamTildePhi
      kapT kapPhi kapTildeT kapTildePhi xiT xiPhi xiTildeT xiTildePhi =
      wave1p1Action T a b t₁ φ₁ - wave1p1Action T a b t₂ φ₂ +
        (∫ σ in Icc (a 1) (b 1),
          (lamT σ * (t₁ ![a 0, σ] - tIC σ) + lamPhi σ * (φ₁ ![a 0, σ] - φIC σ) +
            lamTildeT σ * (partialVec t₁ ![a 0, σ] 0 - dtIC σ) +
            lamTildePhi σ * (partialVec φ₁ ![a 0, σ] 0 - dφIC σ) +
            gamT σ * (t₁ ![b 0, σ] - t₂ ![b 0, σ]) + gamPhi σ * (φ₁ ![b 0, σ] - φ₂ ![b 0, σ]) +
            gamTildeT σ * (partialVec t₁ ![b 0, σ] 0 - partialVec t₂ ![b 0, σ] 0) +
            gamTildePhi σ * (partialVec φ₁ ![b 0, σ] 0 - partialVec φ₂ ![b 0, σ] 0))) +
        (∫ τ in Icc (a 0) (b 0),
          (kapT τ * (t₁ ![τ, a 1] - tsBCL τ) + kapPhi τ * (φ₁ ![τ, a 1] - φsBCL τ) +
            kapTildeT τ * (t₁ ![τ, b 1] - tsBCR τ) + kapTildePhi τ * (φ₁ ![τ, b 1] - φsBCR τ) +
            xiT τ * (t₂ ![τ, a 1] - tsBCL τ) + xiPhi τ * (φ₂ ![τ, a 1] - φsBCL τ) +
            xiTildeT τ * (t₂ ![τ, b 1] - tsBCR τ) + xiTildePhi τ * (φ₂ ![τ, b 1] - φsBCR τ))) := rfl

/-- Exact agreement between `wave1p1IBVPLagrangeAction` and `novelIBVPLagrangeAction` from
`SchwingerKeldyshIBVP` under `d = 1`, `G = minkowskiMetric 1 1`, `V = 0`, and `x(τ, σ) = σ`. -/
theorem wave1p1IBVPLagrangeAction_eq_novelIBVPLagrangeAction (T : ℝ) {a b : Fin 2 → ℝ}
    (hle : a ≤ b) (tIC dtIC φIC dφIC tsBCL tsBCR φsBCL φsBCR : ℝ → ℝ)
    {t₁ t₂ : (Fin 2 → ℝ) → ℝ} (φ₁ φ₂ : (Fin 2 → ℝ) → ℝ)
    (ht₁ : ∀ ξ ∈ Icc a b, DifferentiableAt ℝ t₁ ξ)
    (ht₂ : ∀ ξ ∈ Icc a b, DifferentiableAt ℝ t₂ ξ)
    (lamT lamPhi lamTildeT lamTildePhi gamT gamPhi gamTildeT gamTildePhi : ℝ → ℝ)
    (kapT kapPhi kapTildeT kapTildePhi xiT xiPhi xiTildeT xiTildePhi : ℝ → ℝ) :
    wave1p1IBVPLagrangeAction T a b tIC dtIC φIC dφIC tsBCL tsBCR φsBCL φsBCR t₁ t₂ φ₁ φ₂
      lamT lamPhi lamTildeT lamTildePhi gamT gamPhi gamTildeT gamTildePhi
      kapT kapPhi kapTildeT kapTildePhi xiT xiPhi xiTildeT xiTildePhi =
      novelIBVPLagrangeAction (minkowskiMetric 1 1) T (fun _ ↦ 0) a b
        (fun σ ↦ ![tIC (σ 0), σ 0]) (fun σ ↦ ![dtIC (σ 0), 0])
        (fun σ ↦ φIC (σ 0)) (fun σ ↦ dφIC (σ 0))
        (fun _ ζ ↦ ![tsBCL (ζ 0), a 1]) (fun _ ζ ↦ ![tsBCR (ζ 0), b 1])
        (fun _ ζ ↦ φsBCL (ζ 0)) (fun _ ζ ↦ φsBCR (ζ 0))
        (fun ζ ↦ ![t₁ ζ, ζ 1]) (fun ζ ↦ ![t₂ ζ, ζ 1]) φ₁ φ₂
        (fun σ ↦ ![lamT (σ 0), 0]) (fun σ ↦ ![lamTildeT (σ 0), 0])
        (fun σ ↦ ![gamT (σ 0), 0]) (fun σ ↦ ![gamTildeT (σ 0), 0])
        (fun σ ↦ lamPhi (σ 0)) (fun σ ↦ lamTildePhi (σ 0))
        (fun σ ↦ gamPhi (σ 0)) (fun σ ↦ gamTildePhi (σ 0))
        (fun _ ζ ↦ ![kapT (ζ 0), 0]) (fun _ ζ ↦ ![kapTildeT (ζ 0), 0])
        (fun _ ζ ↦ ![xiT (ζ 0), 0]) (fun _ ζ ↦ ![xiTildeT (ζ 0), 0])
        (fun _ ζ ↦ kapPhi (ζ 0)) (fun _ ζ ↦ kapTildePhi (ζ 0))
        (fun _ ζ ↦ xiPhi (ζ 0)) (fun _ ζ ↦ xiTildePhi (ζ 0)) := by
  rw [wave1p1IBVPLagrangeAction_def, novelIBVPLagrangeAction_def, novelIBVPAction_def,
    wave1p1Action_eq_novelSquaredBVPAction T a b ht₁ φ₁,
    wave1p1Action_eq_novelSquaredBVPAction T a b ht₂ φ₂]
  have htemp : (∫ σ in Icc (a 1) (b 1),
      (lamT σ * (t₁ ![a 0, σ] - tIC σ) + lamPhi σ * (φ₁ ![a 0, σ] - φIC σ) +
        lamTildeT σ * (partialVec t₁ ![a 0, σ] 0 - dtIC σ) +
        lamTildePhi σ * (partialVec φ₁ ![a 0, σ] 0 - dφIC σ) +
        gamT σ * (t₁ ![b 0, σ] - t₂ ![b 0, σ]) + gamPhi σ * (φ₁ ![b 0, σ] - φ₂ ![b 0, σ]) +
        gamTildeT σ * (partialVec t₁ ![b 0, σ] 0 - partialVec t₂ ![b 0, σ] 0) +
        gamTildePhi σ * (partialVec φ₁ ![b 0, σ] 0 - partialVec φ₂ ![b 0, σ] 0))) =
      ∫ σ in Icc (fun i : Fin 1 ↦ a i.succ) (fun i : Fin 1 ↦ b i.succ),
        (∑ μ : Fin 2, (![lamT (σ 0), 0] : Fin 2 → ℝ) μ *
            (![t₁ (Fin.cons (a 0) σ), (Fin.cons (a 0) σ : Fin 2 → ℝ) 1] μ -
              ![tIC (σ 0), σ 0] μ) +
          lamPhi (σ 0) * (φ₁ (Fin.cons (a 0) σ) - φIC (σ 0)) +
          ∑ μ : Fin 2, (![lamTildeT (σ 0), 0] : Fin 2 → ℝ) μ *
            (jacobianMatrix (fun ζ ↦ ![t₁ ζ, ζ 1]) (Fin.cons (a 0) σ) μ 0 -
              ![dtIC (σ 0), 0] μ) +
          lamTildePhi (σ 0) * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC (σ 0)) +
          ∑ μ : Fin 2, (![gamT (σ 0), 0] : Fin 2 → ℝ) μ *
            (![t₁ (Fin.cons (b 0) σ), (Fin.cons (b 0) σ : Fin 2 → ℝ) 1] μ -
              ![t₂ (Fin.cons (b 0) σ), (Fin.cons (b 0) σ : Fin 2 → ℝ) 1] μ) +
          gamPhi (σ 0) * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
          ∑ μ : Fin 2, (![gamTildeT (σ 0), 0] : Fin 2 → ℝ) μ *
            (jacobianMatrix (fun ζ ↦ ![t₁ ζ, ζ 1]) (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix (fun ζ ↦ ![t₂ ζ, ζ 1]) (Fin.cons (b 0) σ) μ 0) +
          gamTildePhi (σ 0) *
            (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0)) := by
    rw [show (fun i : Fin 1 ↦ a i.succ) = fun _ : Fin 1 ↦ a 1 from by ext i; fin_cases i; rfl,
      show (fun i : Fin 1 ↦ b i.succ) = fun _ : Fin 1 ↦ b 1 from by ext i; fin_cases i; rfl,
      ← setIntegral_fin1_eq_real]
    refine setIntegral_congr_fun measurableSet_Icc fun σ hσ ↦ ?_
    have hcons_a : (Fin.cons (a 0) σ : Fin 2 → ℝ) = ![a 0, σ 0] := by
      ext k; fin_cases k <;> rfl
    have hcons_b : (Fin.cons (b 0) σ : Fin 2 → ℝ) = ![b 0, σ 0] := by
      ext k; fin_cases k <;> rfl
    have ha_mem : ![a 0, σ 0] ∈ Icc a b := ⟨fun i ↦ by
      fin_cases i; exacts [le_rfl, hσ.1 0], fun i ↦ by fin_cases i; exacts [hle 0, hσ.2 0]⟩
    have hb_mem : ![b 0, σ 0] ∈ Icc a b := ⟨fun i ↦ by
      fin_cases i; exacts [hle 0, hσ.1 0], fun i ↦ by fin_cases i; exacts [le_rfl, hσ.2 0]⟩
    have hJ1a := jacobianMatrix_trivialXMap (ht₁ _ ha_mem)
    have hJ1b := jacobianMatrix_trivialXMap (ht₁ _ hb_mem)
    have hJ2b := jacobianMatrix_trivialXMap (ht₂ _ hb_mem)
    rw [hcons_a, hcons_b, hJ1a, hJ1b, hJ2b]
    simp [Fin.sum_univ_two]
  have hspat : (∫ τ in Icc (a 0) (b 0),
      (kapT τ * (t₁ ![τ, a 1] - tsBCL τ) + kapPhi τ * (φ₁ ![τ, a 1] - φsBCL τ) +
        kapTildeT τ * (t₁ ![τ, b 1] - tsBCR τ) + kapTildePhi τ * (φ₁ ![τ, b 1] - φsBCR τ) +
        xiT τ * (t₂ ![τ, a 1] - tsBCL τ) + xiPhi τ * (φ₂ ![τ, a 1] - φsBCL τ) +
        xiTildeT τ * (t₂ ![τ, b 1] - tsBCR τ) + xiTildePhi τ * (φ₂ ![τ, b 1] - φsBCR τ))) =
      ∑ j : Fin 1, ∫ ζ in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
        (∑ μ : Fin 2, (![kapT (ζ 0), 0] : Fin 2 → ℝ) μ *
            (![t₁ (j.succ.insertNth (a j.succ) ζ),
                (j.succ.insertNth (a j.succ) ζ : Fin 2 → ℝ) 1] μ -
              ![tsBCL (ζ 0), a 1] μ) +
          ∑ μ : Fin 2, (![xiT (ζ 0), 0] : Fin 2 → ℝ) μ *
            (![t₂ (j.succ.insertNth (a j.succ) ζ),
                (j.succ.insertNth (a j.succ) ζ : Fin 2 → ℝ) 1] μ -
              ![tsBCL (ζ 0), a 1] μ) +
          ∑ μ : Fin 2, (![kapTildeT (ζ 0), 0] : Fin 2 → ℝ) μ *
            (![t₁ (j.succ.insertNth (b j.succ) ζ),
                (j.succ.insertNth (b j.succ) ζ : Fin 2 → ℝ) 1] μ -
              ![tsBCR (ζ 0), b 1] μ) +
          ∑ μ : Fin 2, (![xiTildeT (ζ 0), 0] : Fin 2 → ℝ) μ *
            (![t₂ (j.succ.insertNth (b j.succ) ζ),
                (j.succ.insertNth (b j.succ) ζ : Fin 2 → ℝ) 1] μ -
              ![tsBCR (ζ 0), b 1] μ) +
          kapPhi (ζ 0) * (φ₁ (j.succ.insertNth (a j.succ) ζ) - φsBCL (ζ 0)) +
          xiPhi (ζ 0) * (φ₂ (j.succ.insertNth (a j.succ) ζ) - φsBCL (ζ 0)) +
          kapTildePhi (ζ 0) * (φ₁ (j.succ.insertNth (b j.succ) ζ) - φsBCR (ζ 0)) +
          xiTildePhi (ζ 0) * (φ₂ (j.succ.insertNth (b j.succ) ζ) - φsBCR (ζ 0))) := by
    rw [Fin.sum_univ_one, Fin.succ_zero_eq_one,
      show a ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 ↦ a 0 from by ext i; fin_cases i; rfl,
      show b ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 ↦ b 0 from by ext i; fin_cases i; rfl,
      ← setIntegral_fin1_eq_real]
    refine setIntegral_congr_fun measurableSet_Icc fun ζ _ ↦ ?_
    have hins_a : ((1 : Fin 2).insertNth (a 1) ζ : Fin 2 → ℝ) = ![ζ 0, a 1] := by
      ext k; fin_cases k <;> rfl
    have hins_b : ((1 : Fin 2).insertNth (b 1) ζ : Fin 2 → ℝ) = ![ζ 0, b 1] := by
      ext k; fin_cases k <;> rfl
    rw [hins_a, hins_b]
    simp [Fin.sum_univ_two]; ring
  rw [htemp, hspat]

/-- Distributional pairing of `Q_t^L(τ)` with a test function `ψ` using `Measure.dirac`
(`eq:1p1dnoethcontl`, line 893). -/
noncomputable def wave1p1ModifiedNoetherChargePairing (T τ_i τ_f σ_i σ_f : ℝ)
    (t₁ φ₁ : (Fin 2 → ℝ) → ℝ) (lamTildeT gamTildeT ψ : ℝ → ℝ) : ℝ :=
  (∫ τ in Icc τ_i τ_f, ψ τ * wave1p1NoetherCharge T σ_i σ_f t₁ φ₁ τ) +
    (∫ τ, ψ τ * (∫ σ in Icc σ_i σ_f, lamTildeT σ) ∂Measure.dirac τ_i) +
    (∫ τ, ψ τ * (∫ σ in Icc σ_i σ_f, gamTildeT σ) ∂Measure.dirac τ_f)

/-- Evaluation of the Dirac-delta temporal boundary terms (`eq:1p1dnoethcontl`). -/
theorem wave1p1ModifiedNoetherChargePairing_eval (T τ_i τ_f σ_i σ_f : ℝ)
    (t₁ φ₁ : (Fin 2 → ℝ) → ℝ) (lamTildeT gamTildeT ψ : ℝ → ℝ) :
    wave1p1ModifiedNoetherChargePairing T τ_i τ_f σ_i σ_f t₁ φ₁ lamTildeT gamTildeT ψ =
      (∫ τ in Icc τ_i τ_f, ψ τ * wave1p1NoetherCharge T σ_i σ_f t₁ φ₁ τ) +
        ψ τ_i * (∫ σ in Icc σ_i σ_f, lamTildeT σ) + ψ τ_f * (∫ σ in Icc σ_i σ_f, gamTildeT σ) := by
  unfold wave1p1ModifiedNoetherChargePairing
  rw [MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]

/-- Exact agreement with `modifiedNoetherChargePairing` from `SchwingerKeldyshIBVP`. -/
theorem wave1p1ModifiedNoetherChargePairing_eq (T τ_i τ_f σ_i σ_f : ℝ)
    {t₁ : (Fin 2 → ℝ) → ℝ} (φ₁ : (Fin 2 → ℝ) → ℝ) (lamTildeT gamTildeT ψ : ℝ → ℝ)
    (ht₁ : ∀ τ ∈ Icc τ_i τ_f, ∀ σ ∈ Icc σ_i σ_f, DifferentiableAt ℝ t₁ ![τ, σ]) :
    wave1p1ModifiedNoetherChargePairing T τ_i τ_f σ_i σ_f t₁ φ₁ lamTildeT gamTildeT ψ =
      modifiedNoetherChargePairing (minkowskiMetric 1 1) T (fun _ ↦ 0) τ_i τ_f
        (fun _ : Fin 1 ↦ σ_i) (fun _ : Fin 1 ↦ σ_f) (fun ζ ↦ ![t₁ ζ, ζ 1]) (fun _ ↦ ![1, 0]) φ₁
        (fun x ↦ ![lamTildeT (x 0), 0]) (fun x ↦ ![gamTildeT (x 0), 0]) ψ := by
  rw [wave1p1ModifiedNoetherChargePairing_eval, modifiedNoetherChargePairing_eval]
  have hbulk : (∫ τ in Icc τ_i τ_f, ψ τ * wave1p1NoetherCharge T σ_i σ_f t₁ φ₁ τ) =
      ∫ τ in Icc τ_i τ_f, ψ τ * noetherCharge (minkowskiMetric 1 1) T (fun _ ↦ 0)
        (fun _ : Fin 1 ↦ σ_i) (fun _ : Fin 1 ↦ σ_f) (fun ζ ↦ ![t₁ ζ, ζ 1]) (fun _ ↦ ![1, 0]) φ₁ τ :=
    setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ by
      rw [wave1p1NoetherCharge_eq_noetherCharge T σ_i σ_f φ₁ τ (ht₁ τ hτ)]
  have h1d : ∀ f : ℝ → ℝ, (∫ σ in Icc σ_i σ_f, f σ) =
      ∫ x in Icc (fun _ : Fin 1 ↦ σ_i) (fun _ : Fin 1 ↦ σ_f),
        ∑ μ : Fin 2, (![f (x 0), 0] : Fin 2 → ℝ) μ * (![1, 0] : Fin 2 → ℝ) μ := fun f ↦ by
    rw [← setIntegral_fin1_eq_real]
    exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by rw [Fin.sum_univ_two]; simp
  rw [hbulk, h1d lamTildeT, h1d gamTildeT]

end ContinuumWave1p1D


end Papers.arxiv_2404_18676
