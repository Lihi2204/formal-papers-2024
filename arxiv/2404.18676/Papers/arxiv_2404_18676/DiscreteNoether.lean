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

public import Papers.arxiv_2404_18676.DiscreteIBVP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `(d + 1)`D Discrete First Variation, Lagrange-Multiplier IBVP, and Noether Conservation

Discrete variational calculus, Lagrange-multiplier initial/connecting/boundary action, and exact
discrete Noether charge conservation for Rothkopf, Horowitz, and Nordström (`arXiv:2404.18676`,
Section 3 `sec:discrIBVP`, lines 742–777).

## Main declarations

- **Discrete momenta, current & first variation**: `discreteBVPMomentumX`, `discreteNoetherCurrent`,
  `hasDerivAt_discreteBVPAction_X`, `hasDerivAt_discreteBVPAction_X_comp`, `timeSliceExtract`,
  `timeSliceExtract_sliceTimeLift`, `timeSliceExtract_axisDiffMatrix_sliceTimeLift`.
- **Discrete Lagrange-multiplier IBVP & modified Noether charge**: `DiscreteIBVPConstraints`,
  `discreteIBVPTimeConstraints`, `discreteIBVPSpatialConstraints`, `discreteIBVPLagrangeAction`,
  `discreteModifiedNoetherChargeDensity`, `discreteModifiedNoetherChargeComp`,
  `discreteModifiedNoetherCharge`, `spatialIntegrate_discreteModifiedNoetherChargeDensity`,
  `hasDerivAt_discreteIBVPLagrangeAction_X₁_slice`,
  `hasDerivAt_discreteIBVPLagrangeAction_X₂_slice`,
  `discreteIBVPLagrange_initial_multipliers_zero`.

## Source correspondence

- `main.tex` (Section 3 `sec:discrIBVP`, lines 742–777, strictly
  before `\end{document}` at line 1303): `\label{eq:NoetherCurDiscr}` (line 744),
  `\label{eq:NoetherCurDiscrLagr}` (line 766), and `\label{eq:NoetherChargeDiscrLagr}` (line 770).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_18676

open Matrix NumericalAnalysis.SummationByParts
open scoped Matrix.Norms.Operator

/-! ### 4. Discrete First Variation, Lagrange-Multiplier IBVP, and Exact Noether Conservation -/

section DiscreteVariationAndNoether

/-- Pointwise canonical coordinate momentum
$\frac{\partial \mathds{E}_{\rm BVP}}{\partial (\bar{\mathds{D}}_a^\mu \bm{X}^\mu)}[k]$
(`eq:NoetherCurDiscr`, line 744) evaluated via the Fréchet derivative `novelSquaredBVPJDeriv`
on the `(μ, a)` basis matrix `Matrix.single μ a 1`. -/
noncomputable def discreteBVPMomentumX {d : ℕ} {N : Fin (d + 1) → ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (a μ : Fin (d + 1)) (k : Fin (totVol N)) : ℝ :=
  novelSquaredBVPJDeriv G T V (discreteJacobian σX p D X_bnd X k) (φ k)
    (fun b ↦ discreteFieldDeriv σφ p D φ_bnd φ b k) (Matrix.single μ a 1)

/-- Definitional unfolding lemma for `discreteBVPMomentumX`. -/
theorem discreteBVPMomentumX_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (a μ : Fin (d + 1)) (k : Fin (totVol N)) :
    discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ k =
      novelSquaredBVPJDeriv G T V (discreteJacobian σX p D X_bnd X k) (φ k)
        (fun b ↦ discreteFieldDeriv σφ p D φ_bnd φ b k) (Matrix.single μ a 1) := by rfl

/-- Discrete Noether current $\bm{J}^a = \sum_\mu \Pi_a^\mu \delta X^\mu$ for a constant
spacetime translation $\delta X : \mathrm{Fin}(d + 1) \to \mathbb{R}$ (`eq:NoetherCurDiscr`,
line 744). -/
noncomputable def discreteNoetherCurrent {d : ℕ} {N : Fin (d + 1) → ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (δX : Fin (d + 1) → ℝ) (a : Fin (d + 1)) (k : Fin (totVol N)) : ℝ :=
  ∑ μ : Fin (d + 1), discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ k * δX μ

/-- Definitional unfolding lemma for `discreteNoetherCurrent`. -/
theorem discreteNoetherCurrent_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (δX : Fin (d + 1) → ℝ) (a : Fin (d + 1)) (k : Fin (totVol N)) :
    discreteNoetherCurrent G T V σX σφ p D X_bnd φ_bnd X φ δX a k =
      ∑ μ : Fin (d + 1),
        discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ k * δX μ := by rfl

private lemma matrix_eq_sum_single {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    H = ∑ μ : Fin m, ∑ a : Fin m, H μ a • Matrix.single μ a (1 : ℝ) := by
  ext ν b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single ν]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro μ _ hμν
    exact Finset.sum_eq_zero fun a _ ↦ by simp [hμν]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Exact discrete first variation of `discreteBVPAction` with respect to `X`**: perturbing
`X ↦ X + s • δX` at `s = 0` differentiates to the `H`-inner product sum of `discreteBVPMomentumX`
against the linearized SAT derivative `axisSatDiffLinear (σX a) p a (D a) *ᵥ δX μ`. -/
theorem hasDerivAt_discreteBVPAction_X {d : ℕ} {N : Fin (d + 1) → ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ)
    (X δX : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ) :
    HasDerivAt
      (fun s ↦ discreteBVPAction G T V σX σφ p D X_bnd φ_bnd
        (fun μ k ↦ X μ k + s * δX μ k) φ)
      (∑ μ : Fin (d + 1), ∑ a : Fin (d + 1),
        discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ ⬝ᵥ
          (multiQuadMatrix p *ᵥ (axisSatDiffLinear (σX a) p a (D a) *ᵥ δX μ))) 0 := by
  let δJ (k : Fin (totVol N)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun μ a ↦ (axisSatDiffLinear (σX a) p a (D a) *ᵥ δX μ) k
  have hJeq : ∀ (k : Fin (totVol N)) (s : ℝ),
      discreteJacobian σX p D X_bnd (fun μ j ↦ X μ j + s * δX μ j) k =
        discreteJacobian σX p D X_bnd X k + s • δJ k := fun k s ↦ by
    ext μ a
    rw [discreteJacobian_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      discreteJacobian_apply, discreteCoordDeriv_apply, discreteCoordDeriv_apply,
      axisSatOp_def, axisSatOp_def]
    have hvec : (fun j ↦ X μ j + s * δX μ j) = X μ + s • δX μ := by
      ext j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δJ, Matrix.of_apply]
    ring
  have hzero : (fun μ j ↦ X μ j + (0 : ℝ) * δX μ j) = X := by ext μ j; simp
  have hterm : ∀ k : Fin (totVol N),
      HasDerivAt
        (fun s ↦ novelSquaredBVPLagrangian G T V
            (discreteJacobian σX p D X_bnd (fun μ j ↦ X μ j + s * δX μ j) k) (φ k)
            (fun b ↦ discreteFieldDeriv σφ p D φ_bnd φ b k) * multiQuadWeights p k)
        (novelSquaredBVPJDeriv G T V (discreteJacobian σX p D X_bnd X k) (φ k)
            (fun b ↦ discreteFieldDeriv σφ p D φ_bnd φ b k) (δJ k) * multiQuadWeights p k) 0 := by
    intro k
    let h1 : HasDerivAt (fun s : ℝ ↦ discreteJacobian σX p D X_bnd X k + s • δJ k)
        ((1 : ℝ) • δJ k) 0 := ((hasDerivAt_id (0 : ℝ)).smul_const (δJ k)).const_add _
    let hlin := (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (hJeq k))).congr_deriv
      (one_smul ℝ (δJ k))
    have hF : HasFDerivAt
        (fun J' ↦ novelSquaredBVPLagrangian G T V J' (φ k)
          (fun b ↦ discreteFieldDeriv σφ p D φ_bnd φ b k))
        (novelSquaredBVPJDeriv G T V (discreteJacobian σX p D X_bnd X k) (φ k)
          (fun b ↦ discreteFieldDeriv σφ p D φ_bnd φ b k))
        (discreteJacobian σX p D X_bnd (fun μ j ↦ X μ j + (0 : ℝ) * δX μ j) k) := by
      rw [hzero]; exact hasFDerivAt_novelSquaredBVPLagrangian_J G T V _ _ _
    exact (hF.comp_hasDerivAt 0 hlin).mul_const (multiQuadWeights p k)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · dsimp only; rw [discreteBVPAction_def, dotProduct]
  · have hexp : ∀ k : Fin (totVol N),
        novelSquaredBVPJDeriv G T V (discreteJacobian σX p D X_bnd X k) (φ k)
            (fun b ↦ discreteFieldDeriv σφ p D φ_bnd φ b k) (δJ k) =
          ∑ μ : Fin (d + 1), ∑ a : Fin (d + 1),
            δJ k μ a * discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ k := by
      intro k
      conv_lhs => rw [matrix_eq_sum_single (δJ k)]
      simp only [map_sum, map_smul, smul_eq_mul, discreteBVPMomentumX_def]
    simp_rw [hexp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [dotProduct, multiQuadMatrix_def]
    simp_rw [Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [δJ, Matrix.of_apply]; ring

/-- Single-component discrete first variation of `discreteBVPAction` with respect to `X μ₀`. -/
theorem hasDerivAt_discreteBVPAction_X_comp {d : ℕ} {N : Fin (d + 1) → ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (μ₀ : Fin (d + 1)) (δ : Fin (totVol N) → ℝ) :
    HasDerivAt
      (fun s ↦ discreteBVPAction G T V σX σφ p D X_bnd φ_bnd
        (Function.update X μ₀ (fun k ↦ X μ₀ k + s * δ k)) φ)
      (∑ a : Fin (d + 1),
        discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ₀ ⬝ᵥ
          (multiQuadMatrix p *ᵥ (axisSatDiffLinear (σX a) p a (D a) *ᵥ δ))) 0 := by
  let δX : Fin (d + 1) → Fin (totVol N) → ℝ := fun μ k ↦ if μ = μ₀ then δ k else 0
  have h := hasDerivAt_discreteBVPAction_X G T V σX σφ p D X_bnd φ_bnd X δX φ
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · congr 1; funext μ k
    by_cases hμ : μ = μ₀
    · subst hμ; simp [δX]
    · simp [δX, hμ]
  · rw [Finset.sum_eq_single μ₀]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hδ : δX μ₀ = δ := by ext k; simp [δX]
      rw [hδ]
    · intro μ _ hμ
      have hδ : δX μ = 0 := by ext k; simp [δX, hμ]
      simp [hδ]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Spatial-slice extraction at time index `j : Fin (N 0)`, reindexed to match `spatialWeights p`.
-/
def timeSliceExtract {d : ℕ} (N : Fin (d + 1) → ℕ) (j : Fin (N 0))
    (u : Fin (totVol N) → ℝ) : Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ :=
  (sliceExtract N 0 j *ᵥ u) ∘ finCongr (totVol_succAbove_zero N).symm

/-- Definitional unfolding lemma for `timeSliceExtract`. -/
theorem timeSliceExtract_def {d : ℕ} (N : Fin (d + 1) → ℕ) (j : Fin (N 0))
    (u : Fin (totVol N) → ℝ) :
    timeSliceExtract N j u =
      (sliceExtract N 0 j *ᵥ u) ∘ finCongr (totVol_succAbove_zero N).symm := by rfl

/-- Evaluation of `timeSliceExtract N j` on `sliceTimeLift N t`: equals `1` if `t = j` and `0`
otherwise. -/
theorem timeSliceExtract_sliceTimeLift {d : ℕ} (N : Fin (d + 1) → ℕ) (j t : Fin (N 0)) :
    timeSliceExtract N j (sliceTimeLift N t) = fun _ ↦ if j = t then 1 else 0 := by
  ext s
  rw [timeSliceExtract_def, Function.comp_apply, sliceExtract_mulVec_apply, sliceTimeLift_apply,
    Equiv.symm_apply_apply, Fin.insertNth_apply_same]

/-- Evaluation of `timeSliceExtract N j` on `axisDiffMatrix N 0 D₀ *ᵥ sliceTimeLift N t`: constant
across space with value `D₀ j t`. -/
theorem timeSliceExtract_axisDiffMatrix_sliceTimeLift {d : ℕ} (N : Fin (d + 1) → ℕ)
    (D₀ : Matrix (Fin (N 0)) (Fin (N 0)) ℝ) (j t : Fin (N 0)) :
    timeSliceExtract N j (axisDiffMatrix N 0 D₀ *ᵥ sliceTimeLift N t) = fun _ ↦ D₀ j t := by
  ext s
  let idx' := (Matrix.lexMultiIndexEquiv (fun b : Fin d ↦ N ((0 : Fin (d + 1)).succAbove b))).symm
    (finCongr (totVol_succAbove_zero N).symm s)
  rw [timeSliceExtract_def, Function.comp_apply, sliceExtract_mulVec_apply,
    sliceTimeLift_eq_iteratedSemiTensorVec, axisDiffMatrix_mulVec_iteratedSemiTensorVec,
    Matrix.iteratedSemiTensorVec_apply, Equiv.symm_apply_apply]
  conv_lhs => rw [Fin.prod_univ_succ]
  rw [Function.update_self, Function.update_self, Fin.insertNth_apply_same]
  have hprod : (∏ a : Fin d,
      Function.update (β := fun b : Fin (d + 1) ↦ Fin (N b) → ℝ)
        (Function.update (β := fun b : Fin (d + 1) ↦ Fin (N b) → ℝ) (fun _ _ ↦ 1) 0
          (Pi.single t 1))
        0 (D₀ *ᵥ Pi.single t 1) a.succ
        ((0 : Fin (d + 1)).insertNth (α := fun x ↦ Fin (N x)) j idx' a.succ)) = 1 :=
    Finset.prod_eq_one fun a _ ↦ by
      rw [Function.update_of_ne (Fin.succ_ne_zero a), Function.update_of_ne (Fin.succ_ne_zero a)]
  rw [hprod, mul_one, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single t]
  · simp
  · intro r _ hr; simp [hr]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Boundary data and Lagrange multipliers (`λ, λ̃, γ, γ̃, κ, κ̃, ξ, ξ̃`) for the discrete causal
IBVP action `discreteIBVPLagrangeAction` (`eq:novelactionEIVPl1`, Section 2.3 & Section 3). -/
@[ext]
structure DiscreteIBVPConstraints {d : ℕ} (N : Fin (d + 1) → ℕ) where
  /-- Initial coordinate values `X^μ_IC` on the spatial slice `t = 0`. -/
  X_IC : Fin (d + 1) → Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Initial coordinate temporal derivatives `Ẋ^μ_IC` on the spatial slice `t = 0`. -/
  X_dot_IC : Fin (d + 1) → Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Initial field values `φ_IC` on the spatial slice `t = 0`. -/
  φ_IC : Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Initial field temporal derivatives `φ̇_IC` on the spatial slice `t = 0`. -/
  φ_dot_IC : Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Initial-value Lagrange multipliers `λ_μ` for `X_1^μ(0)`. -/
  lamX : Fin (d + 1) → Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Initial-derivative Lagrange multipliers `λ̃_μ` for `(D_0 X_1^μ)(0)`. -/
  lamTildeX : Fin (d + 1) → Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Initial-value Lagrange multiplier `λ_φ` for `φ_1(0)`. -/
  lamPhi : Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Initial-derivative Lagrange multiplier `λ̃_φ` for `(D_0 φ_1)(0)`. -/
  lamTildePhi : Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Final-slice connecting value multipliers `γ_μ` for `X_1^μ - X_2^μ` at `t = N 0 - 1`. -/
  gamX : Fin (d + 1) → Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Final-slice connecting derivative multipliers `γ̃_μ` for `D_0 X_1^μ - D_0 X_2^μ`. -/
  gamTildeX : Fin (d + 1) → Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Final-slice connecting value multiplier `γ_φ` for `φ_1 - φ_2`. -/
  gamPhi : Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Final-slice connecting derivative multiplier `γ̃_φ` for `D_0 φ_1 - D_0 φ_2`. -/
  gamTildePhi : Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ
  /-- Left spatial Dirichlet boundary data `X^μ_sBCL` on face `0` of spatial axis `j.succ`. -/
  X_sBCL : (j : Fin d) → Fin (d + 1) →
    Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Right spatial Dirichlet boundary data `X^μ_sBCR` on face `N j.succ - 1`. -/
  X_sBCR : (j : Fin d) → Fin (d + 1) →
    Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Left spatial Dirichlet boundary data `φ_sBCL`. -/
  φ_sBCL : (j : Fin d) → Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Right spatial Dirichlet boundary data `φ_sBCR`. -/
  φ_sBCR : (j : Fin d) → Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Left spatial boundary multipliers `κ^j_μ` on forward branch `X_1^μ`. -/
  kapX : (j : Fin d) → Fin (d + 1) →
    Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Right spatial boundary multipliers `κ̃^j_μ` on forward branch `X_1^μ`. -/
  kapTildeX : (j : Fin d) → Fin (d + 1) →
    Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Left spatial boundary multipliers `ξ^j_μ` on backward branch `X_2^μ`. -/
  xiX : (j : Fin d) → Fin (d + 1) →
    Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Right spatial boundary multipliers `ξ̃^j_μ` on backward branch `X_2^μ`. -/
  xiTildeX : (j : Fin d) → Fin (d + 1) →
    Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Left spatial boundary multipliers `κ^j_φ` on forward branch `φ_1`. -/
  kapPhi : (j : Fin d) → Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Right spatial boundary multipliers `κ̃^j_φ` on forward branch `φ_1`. -/
  kapTildePhi : (j : Fin d) → Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Left spatial boundary multipliers `ξ^j_φ` on backward branch `φ_2`. -/
  xiPhi : (j : Fin d) → Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ
  /-- Right spatial boundary multipliers `ξ̃^j_φ` on backward branch `φ_2`. -/
  xiTildePhi : (j : Fin d) → Fin (totVol (fun b : Fin d ↦ N (j.succ.succAbove b))) → ℝ

/-- Initial (`t = 0`) and connecting (`t = N 0 - 1`) Lagrange-multiplier constraint terms
(`eq:novelactionEIVPl1`, lines 584–587) integrated against `spatialWeights p`. -/
def discreteIBVPTimeConstraints {d : ℕ} {N : Fin (d + 1) → ℕ} (hN0 : 1 ≤ N 0)
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (c : DiscreteIBVPConstraints N)
    (X₁ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₁ : Fin (totVol N) → ℝ)
    (X₂ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₂ : Fin (totVol N) → ℝ) : ℝ :=
  let t0 : Fin (N 0) := ⟨0, by omega⟩
  let tf : Fin (N 0) := ⟨N 0 - 1, by omega⟩
  (∑ μ : Fin (d + 1),
    ((fun s ↦ c.lamX μ s * (timeSliceExtract N t0 (X₁ μ) s - c.X_IC μ s)) ⬝ᵥ spatialWeights p +
     (fun s ↦ c.lamTildeX μ s *
       (timeSliceExtract N t0 (axisDiffMatrix N 0 (D 0) *ᵥ X₁ μ) s - c.X_dot_IC μ s)) ⬝ᵥ
       spatialWeights p +
     (fun s ↦ c.gamX μ s * (timeSliceExtract N tf (X₁ μ) s - timeSliceExtract N tf (X₂ μ) s)) ⬝ᵥ
       spatialWeights p +
     (fun s ↦ c.gamTildeX μ s *
       (timeSliceExtract N tf (axisDiffMatrix N 0 (D 0) *ᵥ X₁ μ) s -
         timeSliceExtract N tf (axisDiffMatrix N 0 (D 0) *ᵥ X₂ μ) s)) ⬝ᵥ spatialWeights p)) +
  (fun s ↦ c.lamPhi s * (timeSliceExtract N t0 φ₁ s - c.φ_IC s)) ⬝ᵥ spatialWeights p +
  (fun s ↦ c.lamTildePhi s *
    (timeSliceExtract N t0 (axisDiffMatrix N 0 (D 0) *ᵥ φ₁) s - c.φ_dot_IC s)) ⬝ᵥ
    spatialWeights p +
  (fun s ↦ c.gamPhi s * (timeSliceExtract N tf φ₁ s - timeSliceExtract N tf φ₂ s)) ⬝ᵥ
    spatialWeights p +
  (fun s ↦ c.gamTildePhi s *
    (timeSliceExtract N tf (axisDiffMatrix N 0 (D 0) *ᵥ φ₁) s -
      timeSliceExtract N tf (axisDiffMatrix N 0 (D 0) *ᵥ φ₂) s)) ⬝ᵥ spatialWeights p

/-- Definitional unfolding lemma for `discreteIBVPTimeConstraints`. -/
theorem discreteIBVPTimeConstraints_def {d : ℕ} {N : Fin (d + 1) → ℕ} (hN0 : 1 ≤ N 0)
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (c : DiscreteIBVPConstraints N)
    (X₁ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₁ : Fin (totVol N) → ℝ)
    (X₂ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₂ : Fin (totVol N) → ℝ) :
    discreteIBVPTimeConstraints hN0 p D c X₁ φ₁ X₂ φ₂ =
      (∑ μ : Fin (d + 1),
        ((fun s ↦ c.lamX μ s *
            (timeSliceExtract N ⟨0, by omega⟩ (X₁ μ) s - c.X_IC μ s)) ⬝ᵥ spatialWeights p +
         (fun s ↦ c.lamTildeX μ s *
           (timeSliceExtract N ⟨0, by omega⟩ (axisDiffMatrix N 0 (D 0) *ᵥ X₁ μ) s -
             c.X_dot_IC μ s)) ⬝ᵥ spatialWeights p +
         (fun s ↦ c.gamX μ s *
           (timeSliceExtract N ⟨N 0 - 1, by omega⟩ (X₁ μ) s -
             timeSliceExtract N ⟨N 0 - 1, by omega⟩ (X₂ μ) s)) ⬝ᵥ spatialWeights p +
         (fun s ↦ c.gamTildeX μ s *
           (timeSliceExtract N ⟨N 0 - 1, by omega⟩ (axisDiffMatrix N 0 (D 0) *ᵥ X₁ μ) s -
             timeSliceExtract N ⟨N 0 - 1, by omega⟩ (axisDiffMatrix N 0 (D 0) *ᵥ X₂ μ) s)) ⬝ᵥ
           spatialWeights p)) +
      (fun s ↦ c.lamPhi s * (timeSliceExtract N ⟨0, by omega⟩ φ₁ s - c.φ_IC s)) ⬝ᵥ
        spatialWeights p +
      (fun s ↦ c.lamTildePhi s *
        (timeSliceExtract N ⟨0, by omega⟩ (axisDiffMatrix N 0 (D 0) *ᵥ φ₁) s - c.φ_dot_IC s)) ⬝ᵥ
        spatialWeights p +
      (fun s ↦ c.gamPhi s *
        (timeSliceExtract N ⟨N 0 - 1, by omega⟩ φ₁ s -
          timeSliceExtract N ⟨N 0 - 1, by omega⟩ φ₂ s)) ⬝ᵥ spatialWeights p +
      (fun s ↦ c.gamTildePhi s *
        (timeSliceExtract N ⟨N 0 - 1, by omega⟩ (axisDiffMatrix N 0 (D 0) *ᵥ φ₁) s -
          timeSliceExtract N ⟨N 0 - 1, by omega⟩ (axisDiffMatrix N 0 (D 0) *ᵥ φ₂) s)) ⬝ᵥ
        spatialWeights p := by rfl

/-- Spatial Dirichlet boundary Lagrange-multiplier constraint terms (`eq:novelactionEIVPl1`,
lines 588–595) integrated over transverse faces against `multiQuadWeights`. -/
def discreteIBVPSpatialConstraints {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hNs : ∀ j : Fin d, 1 ≤ N j.succ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (c : DiscreteIBVPConstraints N)
    (X₁ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₁ : Fin (totVol N) → ℝ)
    (X₂ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₂ : Fin (totVol N) → ℝ) : ℝ :=
  ∑ j : Fin d,
    let w := multiQuadWeights (fun b : Fin d ↦ p (j.succ.succAbove b))
    let fL : Fin (N j.succ) := ⟨0, by have := hNs j; omega⟩
    let fR : Fin (N j.succ) := ⟨N j.succ - 1, by have := hNs j; omega⟩
    (∑ μ : Fin (d + 1),
      ((fun s ↦ c.kapX j μ s * ((sliceExtract N j.succ fL *ᵥ X₁ μ) s - c.X_sBCL j μ s)) ⬝ᵥ w +
       (fun s ↦ c.xiX j μ s * ((sliceExtract N j.succ fL *ᵥ X₂ μ) s - c.X_sBCL j μ s)) ⬝ᵥ w +
       (fun s ↦ c.kapTildeX j μ s * ((sliceExtract N j.succ fR *ᵥ X₁ μ) s - c.X_sBCR j μ s)) ⬝ᵥ w +
       (fun s ↦ c.xiTildeX j μ s *
         ((sliceExtract N j.succ fR *ᵥ X₂ μ) s - c.X_sBCR j μ s)) ⬝ᵥ w)) +
    (fun s ↦ c.kapPhi j s * ((sliceExtract N j.succ fL *ᵥ φ₁) s - c.φ_sBCL j s)) ⬝ᵥ w +
    (fun s ↦ c.xiPhi j s * ((sliceExtract N j.succ fL *ᵥ φ₂) s - c.φ_sBCL j s)) ⬝ᵥ w +
    (fun s ↦ c.kapTildePhi j s * ((sliceExtract N j.succ fR *ᵥ φ₁) s - c.φ_sBCR j s)) ⬝ᵥ w +
    (fun s ↦ c.xiTildePhi j s * ((sliceExtract N j.succ fR *ᵥ φ₂) s - c.φ_sBCR j s)) ⬝ᵥ w

/-- Definitional unfolding lemma for `discreteIBVPSpatialConstraints`. -/
theorem discreteIBVPSpatialConstraints_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hNs : ∀ j : Fin d, 1 ≤ N j.succ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (c : DiscreteIBVPConstraints N)
    (X₁ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₁ : Fin (totVol N) → ℝ)
    (X₂ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₂ : Fin (totVol N) → ℝ) :
    discreteIBVPSpatialConstraints hNs p c X₁ φ₁ X₂ φ₂ =
      ∑ j : Fin d,
        let w := multiQuadWeights (fun b : Fin d ↦ p (j.succ.succAbove b))
        let fL : Fin (N j.succ) := ⟨0, by have := hNs j; omega⟩
        let fR : Fin (N j.succ) := ⟨N j.succ - 1, by have := hNs j; omega⟩
        (∑ μ : Fin (d + 1),
          ((fun s ↦ c.kapX j μ s * ((sliceExtract N j.succ fL *ᵥ X₁ μ) s - c.X_sBCL j μ s)) ⬝ᵥ w +
           (fun s ↦ c.xiX j μ s * ((sliceExtract N j.succ fL *ᵥ X₂ μ) s - c.X_sBCL j μ s)) ⬝ᵥ w +
           (fun s ↦ c.kapTildeX j μ s *
             ((sliceExtract N j.succ fR *ᵥ X₁ μ) s - c.X_sBCR j μ s)) ⬝ᵥ w +
           (fun s ↦ c.xiTildeX j μ s *
             ((sliceExtract N j.succ fR *ᵥ X₂ μ) s - c.X_sBCR j μ s)) ⬝ᵥ w)) +
        (fun s ↦ c.kapPhi j s * ((sliceExtract N j.succ fL *ᵥ φ₁) s - c.φ_sBCL j s)) ⬝ᵥ w +
        (fun s ↦ c.xiPhi j s * ((sliceExtract N j.succ fL *ᵥ φ₂) s - c.φ_sBCL j s)) ⬝ᵥ w +
        (fun s ↦ c.kapTildePhi j s * ((sliceExtract N j.succ fR *ᵥ φ₁) s - c.φ_sBCR j s)) ⬝ᵥ w +
        (fun s ↦ c.xiTildePhi j s * ((sliceExtract N j.succ fR *ᵥ φ₂) s - c.φ_sBCR j s)) ⬝ᵥ w := by
  rfl

/-- **Full `(d + 1)`-dimensional discrete Lagrange-multiplier IBVP action** $\mathds{E}^{\rm L}_{\rm
IBVP}$ (`eq:novelactionEIVPl1`, Section 2.3 & Section 3, line 764): forward minus backward
`discreteBVPAction`, augmented by initial, final connecting, and spatial Dirichlet constraints. -/
noncomputable def discreteIBVPLagrangeAction {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN : ∀ a, 1 ≤ N a) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X₁ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₁ : Fin (totVol N) → ℝ)
    (X₂ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₂ : Fin (totVol N) → ℝ) : ℝ :=
  discreteBVPAction G T V σX σφ p D X_bnd φ_bnd X₁ φ₁ -
    discreteBVPAction G T V σX σφ p D X_bnd φ_bnd X₂ φ₂ +
    discreteIBVPTimeConstraints (hN 0) p D c X₁ φ₁ X₂ φ₂ +
    discreteIBVPSpatialConstraints (fun j ↦ hN j.succ) p c X₁ φ₁ X₂ φ₂

/-- Definitional unfolding lemma for `discreteIBVPLagrangeAction`. -/
theorem discreteIBVPLagrangeAction_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN : ∀ a, 1 ≤ N a) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X₁ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₁ : Fin (totVol N) → ℝ)
    (X₂ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₂ : Fin (totVol N) → ℝ) :
    discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁ X₂ φ₂ =
      discreteBVPAction G T V σX σφ p D X_bnd φ_bnd X₁ φ₁ -
        discreteBVPAction G T V σX σφ p D X_bnd φ_bnd X₂ φ₂ +
        discreteIBVPTimeConstraints (hN 0) p D c X₁ φ₁ X₂ φ₂ +
        discreteIBVPSpatialConstraints (fun j ↦ hN j.succ) p c X₁ φ₁ X₂ φ₂ := by rfl

/-- **Discrete modified Noether charge density** $\bm{q}^{\rm L}$ (`eq:NoetherCurDiscrLagr`,
line 766): temporal coordinate momentum augmented by initial and final derivative multipliers
weighted by 1D temporal discrete Dirac deltas $\mathfrak{d}^0[0]$ and $\mathfrak{d}^0[N_0 - 1]$. -/
noncomputable def discreteModifiedNoetherChargeDensity {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN0 : 1 ≤ N 0) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (δX : Fin (d + 1) → ℝ) (k : Fin (totVol N)) : ℝ :=
  let idx := (Matrix.lexMultiIndexEquiv N).symm k
  let s := Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ) (fun a ↦ idx a.succ)
  ∑ μ : Fin (d + 1),
    (discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ 0 μ k +
      c.lamTildeX μ s * discreteDelta1D (p 0) ⟨0, by omega⟩ (idx 0) +
      c.gamTildeX μ s * discreteDelta1D (p 0) ⟨N 0 - 1, by omega⟩ (idx 0)) * δX μ

/-- Definitional unfolding lemma for `discreteModifiedNoetherChargeDensity`. -/
theorem discreteModifiedNoetherChargeDensity_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN0 : 1 ≤ N 0) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (δX : Fin (d + 1) → ℝ) (k : Fin (totVol N)) :
    discreteModifiedNoetherChargeDensity hN0 G T V σX σφ p D X_bnd φ_bnd c X φ δX k =
      let idx := (Matrix.lexMultiIndexEquiv N).symm k
      let s := Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ) (fun a ↦ idx a.succ)
      ∑ μ : Fin (d + 1),
        (discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ 0 μ k +
          c.lamTildeX μ s * discreteDelta1D (p 0) ⟨0, by omega⟩ (idx 0) +
          c.gamTildeX μ s * discreteDelta1D (p 0) ⟨N 0 - 1, by omega⟩ (idx 0)) * δX μ := by rfl

/-- Per-component spatially integrated modified Noether charge $Q_\mu^{\rm L} \in \mathbb{R}^{N_0}$
associated with translation along spacetime coordinate `μ`. -/
noncomputable def discreteModifiedNoetherChargeComp {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN0 : 1 ≤ N 0) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (μ : Fin (d + 1)) : Fin (N 0) → ℝ :=
  spatialIntegrate p (discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ 0 μ) +
    (spatialWeights p ⬝ᵥ c.lamTildeX μ) • discreteDelta1D (p 0) ⟨0, by omega⟩ +
    (spatialWeights p ⬝ᵥ c.gamTildeX μ) • discreteDelta1D (p 0) ⟨N 0 - 1, by omega⟩

/-- Definitional unfolding lemma for `discreteModifiedNoetherChargeComp`. -/
theorem discreteModifiedNoetherChargeComp_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN0 : 1 ≤ N 0) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (μ : Fin (d + 1)) :
    discreteModifiedNoetherChargeComp hN0 G T V σX σφ p D X_bnd φ_bnd c X φ μ =
      spatialIntegrate p (discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ 0 μ) +
        (spatialWeights p ⬝ᵥ c.lamTildeX μ) • discreteDelta1D (p 0) ⟨0, by omega⟩ +
        (spatialWeights p ⬝ᵥ c.gamTildeX μ) • discreteDelta1D (p 0) ⟨N 0 - 1, by omega⟩ := by rfl

/-- **Spatially integrated discrete modified Noether charge** $\bm{Q}^{\rm L}(\delta X)$
(`eq:NoetherChargeDiscrLagr`, line 770). -/
noncomputable def discreteModifiedNoetherCharge {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN0 : 1 ≤ N 0) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (δX : Fin (d + 1) → ℝ) : Fin (N 0) → ℝ :=
  ∑ μ : Fin (d + 1),
    δX μ • discreteModifiedNoetherChargeComp hN0 G T V σX σφ p D X_bnd φ_bnd c X φ μ

/-- Definitional unfolding lemma for `discreteModifiedNoetherCharge`. -/
theorem discreteModifiedNoetherCharge_def {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN0 : 1 ≤ N 0) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (δX : Fin (d + 1) → ℝ) :
    discreteModifiedNoetherCharge hN0 G T V σX σφ p D X_bnd φ_bnd c X φ δX =
      ∑ μ : Fin (d + 1),
        δX μ • discreteModifiedNoetherChargeComp hN0 G T V σX σφ p D X_bnd φ_bnd c X φ μ := by
  rfl

/-- Applying the spatial integration matrix $\mathds{H}_\sigma$ to
`discreteModifiedNoetherChargeDensity` (`eq:NoetherCurDiscrLagr`) produces
`discreteModifiedNoetherCharge` (`eq:NoetherChargeDiscrLagr`). -/
theorem spatialIntegrate_discreteModifiedNoetherChargeDensity {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN0 : 1 ≤ N 0) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (δX : Fin (d + 1) → ℝ) :
    spatialIntegrate p
        (discreteModifiedNoetherChargeDensity hN0 G T V σX σφ p D X_bnd φ_bnd c X φ δX) =
      discreteModifiedNoetherCharge hN0 G T V σX σφ p D X_bnd φ_bnd c X φ δX := by
  ext t
  rw [spatialIntegrate_apply, discreteModifiedNoetherCharge_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, discreteModifiedNoetherChargeComp_def,
    Pi.add_apply, discreteModifiedNoetherChargeDensity_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hspat : ∀ v : Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ,
      spatialWeights p ⬝ᵥ v =
        ∑ idx' : (∀ a : Fin d, Fin (N a.succ)),
          (∏ a : Fin d, p a.succ (idx' a)) *
            v (Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ) idx') := fun v ↦ by
    rw [dotProduct, ← (Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ)).sum_comp]
    refine Finset.sum_congr rfl fun idx' _ ↦ ?_
    rw [spatialWeights_def, multiQuadWeights_lex]
  rw [spatialIntegrate_apply, hspat (c.lamTildeX μ), hspat (c.gamTildeX μ)]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx' _ ↦ ?_
  have hsymm : (Matrix.lexMultiIndexEquiv N).symm
      (Matrix.lexMultiIndexEquiv N (Fin.cons t idx')) = Fin.cons t idx' :=
    Equiv.symm_apply_apply _ _
  simp only [hsymm, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma hasDerivAt_dot_affine {ι : Type*} [Fintype ι] (w a b : ι → ℝ) :
    HasDerivAt (fun s : ℝ ↦ (fun i ↦ a i + s * b i) ⬝ᵥ w) (b ⬝ᵥ w) 0 := by
  have hfun : ∀ s : ℝ, (fun i ↦ a i + s * b i) ⬝ᵥ w = a ⬝ᵥ w + s * (b ⬝ᵥ w) := fun s ↦ by
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simpa only [one_mul] using
    (((hasDerivAt_id (0 : ℝ)).mul_const (b ⬝ᵥ w)).const_add (a ⬝ᵥ w)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hfun)

private lemma dot_mul_const_left {ι : Type*} [Fintype ι] (u w : ι → ℝ) (r : ℝ) :
    (fun i ↦ u i * r) ⬝ᵥ w = (w ⬝ᵥ u) * r := by
  simp only [dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma timeSliceExtract_add_smul_lift {d : ℕ} (N : Fin (d + 1) → ℕ)
    (j t : Fin (N 0)) (u : Fin (totVol N) → ℝ) (s : ℝ)
    (i : Fin (totVol (fun a : Fin d ↦ N a.succ))) :
    timeSliceExtract N j (u + s • sliceTimeLift N t) i =
      timeSliceExtract N j u i + s * (if j = t then 1 else 0) := by
  rw [timeSliceExtract_def, Function.comp_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := congrFun (timeSliceExtract_sliceTimeLift N j t) i
  rw [timeSliceExtract_def, Function.comp_apply] at h1
  rw [h1]; rfl

private lemma timeSliceExtract_axisDiff_add_smul_lift {d : ℕ} (N : Fin (d + 1) → ℕ)
    (D₀ : Matrix (Fin (N 0)) (Fin (N 0)) ℝ) (j t : Fin (N 0))
    (u : Fin (totVol N) → ℝ) (s : ℝ) (i : Fin (totVol (fun a : Fin d ↦ N a.succ))) :
    timeSliceExtract N j (axisDiffMatrix N 0 D₀ *ᵥ (u + s • sliceTimeLift N t)) i =
      timeSliceExtract N j (axisDiffMatrix N 0 D₀ *ᵥ u) i + s * D₀ j t := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, timeSliceExtract_def, Function.comp_apply,
    Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := congrFun (timeSliceExtract_axisDiffMatrix_sliceTimeLift N D₀ j t) i
  rw [timeSliceExtract_def, Function.comp_apply] at h1
  rw [h1]; rfl

private lemma hasDerivAt_dot_timeSlice {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (w ref : Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ)
    (j t : Fin (N 0)) (u : Fin (totVol N) → ℝ) (sgn : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (fun i ↦
        w i * (ref i + sgn * timeSliceExtract N j (u + s • sliceTimeLift N t) i)) ⬝ᵥ
        spatialWeights p)
      (sgn * (if t = j then spatialWeights p ⬝ᵥ w else 0)) 0 := by
  refine ((hasDerivAt_dot_affine (spatialWeights p)
    (fun i ↦ w i * (ref i + sgn * timeSliceExtract N j u i))
    (fun i ↦ w i * (sgn * (if j = t then 1 else 0)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; congr 1; funext i; rw [timeSliceExtract_add_smul_lift]; ring)).congr_deriv ?_
  rw [dot_mul_const_left]
  by_cases hj : t = j
  · subst hj; simp [mul_comm]
  · simp [hj, Ne.symm hj]

private lemma hasDerivAt_dot_timeSlice_diff {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (D₀ : Matrix (Fin (N 0)) (Fin (N 0)) ℝ)
    (w ref : Fin (totVol (fun a : Fin d ↦ N a.succ)) → ℝ)
    (j t : Fin (N 0)) (u : Fin (totVol N) → ℝ) (sgn : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (fun i ↦
        w i * (ref i + sgn *
          timeSliceExtract N j (axisDiffMatrix N 0 D₀ *ᵥ (u + s • sliceTimeLift N t)) i)) ⬝ᵥ
        spatialWeights p)
      (sgn * (spatialWeights p ⬝ᵥ w) * D₀ j t) 0 := by
  refine ((hasDerivAt_dot_affine (spatialWeights p)
    (fun i ↦ w i * (ref i + sgn * timeSliceExtract N j (axisDiffMatrix N 0 D₀ *ᵥ u) i))
    (fun i ↦ w i * (sgn * D₀ j t))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; congr 1; funext i
      rw [timeSliceExtract_axisDiff_add_smul_lift]; ring)).congr_deriv ?_
  rw [dot_mul_const_left]; ring

private def timeConstraintXTerm {d : ℕ} {N : Fin (d + 1) → ℕ} (hN0 : 1 ≤ N 0)
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (c : DiscreteIBVPConstraints N)
    (X₁ X₂ : Fin (d + 1) → Fin (totVol N) → ℝ) (ν : Fin (d + 1)) : ℝ :=
  let t0 : Fin (N 0) := ⟨0, by omega⟩
  let tf : Fin (N 0) := ⟨N 0 - 1, by omega⟩
  (fun i ↦ c.lamX ν i * (timeSliceExtract N t0 (X₁ ν) i - c.X_IC ν i)) ⬝ᵥ spatialWeights p +
    (fun i ↦ c.lamTildeX ν i *
      (timeSliceExtract N t0 (axisDiffMatrix N 0 (D 0) *ᵥ X₁ ν) i - c.X_dot_IC ν i)) ⬝ᵥ
      spatialWeights p +
    (fun i ↦ c.gamX ν i * (timeSliceExtract N tf (X₁ ν) i - timeSliceExtract N tf (X₂ ν) i)) ⬝ᵥ
      spatialWeights p +
    (fun i ↦ c.gamTildeX ν i *
      (timeSliceExtract N tf (axisDiffMatrix N 0 (D 0) *ᵥ X₁ ν) i -
        timeSliceExtract N tf (axisDiffMatrix N 0 (D 0) *ᵥ X₂ ν) i)) ⬝ᵥ
      spatialWeights p

private def timeConstraintPhi {d : ℕ} {N : Fin (d + 1) → ℕ} (hN0 : 1 ≤ N 0)
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (c : DiscreteIBVPConstraints N) (φ₁ φ₂ : Fin (totVol N) → ℝ) : ℝ :=
  (fun s ↦ c.lamPhi s * (timeSliceExtract N ⟨0, by omega⟩ φ₁ s - c.φ_IC s)) ⬝ᵥ
      spatialWeights p +
    (fun s ↦ c.lamTildePhi s *
      (timeSliceExtract N ⟨0, by omega⟩ (axisDiffMatrix N 0 (D 0) *ᵥ φ₁) s - c.φ_dot_IC s)) ⬝ᵥ
      spatialWeights p +
    (fun s ↦ c.gamPhi s *
      (timeSliceExtract N ⟨N 0 - 1, by omega⟩ φ₁ s -
        timeSliceExtract N ⟨N 0 - 1, by omega⟩ φ₂ s)) ⬝ᵥ spatialWeights p +
    (fun s ↦ c.gamTildePhi s *
      (timeSliceExtract N ⟨N 0 - 1, by omega⟩ (axisDiffMatrix N 0 (D 0) *ᵥ φ₁) s -
        timeSliceExtract N ⟨N 0 - 1, by omega⟩ (axisDiffMatrix N 0 (D 0) *ᵥ φ₂) s)) ⬝ᵥ
      spatialWeights p

private lemma discreteIBVPTimeConstraints_eq_sum {d : ℕ} {N : Fin (d + 1) → ℕ} (hN0 : 1 ≤ N 0)
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (c : DiscreteIBVPConstraints N)
    (X₁ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₁ : Fin (totVol N) → ℝ)
    (X₂ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₂ : Fin (totVol N) → ℝ) :
    discreteIBVPTimeConstraints hN0 p D c X₁ φ₁ X₂ φ₂ =
      (∑ ν : Fin (d + 1), timeConstraintXTerm hN0 p D c X₁ X₂ ν) +
        timeConstraintPhi hN0 p D c φ₁ φ₂ := by
  dsimp only [discreteIBVPTimeConstraints, timeConstraintXTerm, timeConstraintPhi]; ring

/-- Exact forward directional derivative of `discreteIBVPLagrangeAction` with respect to `X₁ μ`
along the time-slice indicator `sliceTimeLift N t` when spatial multipliers on `X₁ μ` vanish. -/
theorem hasDerivAt_discreteIBVPLagrangeAction_X₁_slice {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN : ∀ a, 1 ≤ N a) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X₁ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₁ : Fin (totVol N) → ℝ)
    (X₂ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₂ : Fin (totVol N) → ℝ)
    (μ : Fin (d + 1)) (t : Fin (N 0))
    (hkap : ∀ j : Fin d, c.kapX j μ = 0 ∧ c.kapTildeX j μ = 0) :
    HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c
        (Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)) φ₁ X₂ φ₂)
      ((∑ a : Fin (d + 1),
          discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X₁ φ₁ a μ ⬝ᵥ
            (multiQuadMatrix p *ᵥ (axisSatDiffLinear (σX a) p a (D a) *ᵥ sliceTimeLift N t))) +
        (if t = ⟨0, by have := hN 0; omega⟩ then spatialWeights p ⬝ᵥ c.lamX μ else 0) +
        (spatialWeights p ⬝ᵥ c.lamTildeX μ) * D 0 ⟨0, by have := hN 0; omega⟩ t +
        (if t = ⟨N 0 - 1, by have := hN 0; omega⟩ then spatialWeights p ⬝ᵥ c.gamX μ else 0) +
        (spatialWeights p ⬝ᵥ c.gamTildeX μ) * D 0 ⟨N 0 - 1, by have := hN 0; omega⟩ t) 0 := by
  let t0 : Fin (N 0) := ⟨0, by have := hN 0; omega⟩
  let tf : Fin (N 0) := ⟨N 0 - 1, by have := hN 0; omega⟩
  let X₁s : ℝ → Fin (d + 1) → Fin (totVol N) → ℝ :=
    fun s ↦ Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)
  have hX₁s_eq : ∀ s : ℝ, X₁s s μ = X₁ μ + s • sliceTimeLift N t := fun s ↦ by
    ext k; simp [X₁s]
  have hbvp := hasDerivAt_discreteBVPAction_X_comp G T V σX σφ p D X_bnd φ_bnd X₁ φ₁ μ
    (sliceTimeLift N t)
  have hconst2 := hasDerivAt_const (0 : ℝ) (discreteBVPAction G T V σX σφ p D X_bnd φ_bnd X₂ φ₂)
  have htc : HasDerivAt (fun s ↦ discreteIBVPTimeConstraints (hN 0) p D c (X₁s s) φ₁ X₂ φ₂)
      ((if t = t0 then spatialWeights p ⬝ᵥ c.lamX μ else 0) +
        (spatialWeights p ⬝ᵥ c.lamTildeX μ) * D 0 t0 t +
        (if t = tf then spatialWeights p ⬝ᵥ c.gamX μ else 0) +
        (spatialWeights p ⬝ᵥ c.gamTildeX μ) * D 0 tf t) 0 := by
    let d_μ : ℝ :=
      (if t = t0 then spatialWeights p ⬝ᵥ c.lamX μ else 0) +
        (spatialWeights p ⬝ᵥ c.lamTildeX μ) * D 0 t0 t +
        (if t = tf then spatialWeights p ⬝ᵥ c.gamX μ else 0) +
        (spatialWeights p ⬝ᵥ c.gamTildeX μ) * D 0 tf t
    have hterm_μ : HasDerivAt (fun s ↦ timeConstraintXTerm (hN 0) p D c (X₁s s) X₂ μ) d_μ 0 := by
      have h1 := hasDerivAt_dot_timeSlice p (c.lamX μ) (fun i ↦ -c.X_IC μ i) t0 t (X₁ μ) 1
      have h2 := hasDerivAt_dot_timeSlice_diff p (D 0) (c.lamTildeX μ) (fun i ↦ -c.X_dot_IC μ i)
        t0 t (X₁ μ) 1
      have h3 := hasDerivAt_dot_timeSlice p (c.gamX μ)
        (fun i ↦ -timeSliceExtract N tf (X₂ μ) i) tf t (X₁ μ) 1
      have h4 := hasDerivAt_dot_timeSlice_diff p (D 0) (c.gamTildeX μ)
        (fun i ↦ -timeSliceExtract N tf (axisDiffMatrix N 0 (D 0) *ᵥ X₂ μ) i) tf t (X₁ μ) 1
      refine ((((h1.add h2).add h3).add h4).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv (by simp only [one_mul]; rfl)
      dsimp only [timeConstraintXTerm, Pi.add_apply]; rw [hX₁s_eq s]
      congr 1
      · congr 1
        · congr 1
          · congr 1; funext i; ring
          · congr 1; funext i; ring
        · congr 1; funext i; ring
      · congr 1; funext i; ring
    have hsum_raw : HasDerivAt
        (fun s ↦ ∑ ν : Fin (d + 1), timeConstraintXTerm (hN 0) p D c (X₁s s) X₂ ν)
        (∑ ν : Fin (d + 1), if ν = μ then d_μ else 0) 0 :=
      HasDerivAt.fun_sum (u := Finset.univ) fun ν _ ↦ by
        by_cases hν : ν = μ
        · subst hν; simpa using hterm_μ
        · simp only [hν, ↓reduceIte]
          exact (hasDerivAt_const (0 : ℝ) (timeConstraintXTerm (hN 0) p D c X₁ X₂ ν)
            ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
              dsimp only [timeConstraintXTerm, X₁s]; rw [Function.update_of_ne hν])
    have hsum : HasDerivAt
        (fun s ↦ ∑ ν : Fin (d + 1), timeConstraintXTerm (hN 0) p D c (X₁s s) X₂ ν) d_μ 0 :=
      hsum_raw.congr_deriv (by
        rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp)
    exact (hsum.add_const (timeConstraintPhi (hN 0) p D c φ₁ φ₂)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [discreteIBVPTimeConstraints_eq_sum])
  have hsc : HasDerivAt
      (fun s ↦ discreteIBVPSpatialConstraints (fun j ↦ hN j.succ) p c (X₁s s) φ₁ X₂ φ₂) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ)
      (discreteIBVPSpatialConstraints (fun j ↦ hN j.succ) p c X₁ φ₁ X₂ φ₂)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [discreteIBVPSpatialConstraints]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 4; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases hν : ν = μ
    · subst hν; simp [(hkap j).1, (hkap j).2]
    · simp [X₁s, Function.update_of_ne hν]
  refine (((hbvp.sub hconst2).add htc).add hsc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, X₁s]; rw [discreteIBVPLagrangeAction_def])
    |>.congr_deriv ?_
  ring

/-- Exact backward directional derivative of `discreteIBVPLagrangeAction` with respect to `X₂ μ`
along the time-slice indicator `sliceTimeLift N t` when spatial multipliers on `X₂ μ` vanish. -/
theorem hasDerivAt_discreteIBVPLagrangeAction_X₂_slice {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN : ∀ a, 1 ≤ N a) (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    (X₁ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₁ : Fin (totVol N) → ℝ)
    (X₂ : Fin (d + 1) → Fin (totVol N) → ℝ) (φ₂ : Fin (totVol N) → ℝ)
    (μ : Fin (d + 1)) (t : Fin (N 0))
    (hxi : ∀ j : Fin d, c.xiX j μ = 0 ∧ c.xiTildeX j μ = 0) :
    HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁
        (Function.update X₂ μ (fun k ↦ X₂ μ k + s * sliceTimeLift N t k)) φ₂)
      (-(∑ a : Fin (d + 1),
          discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X₂ φ₂ a μ ⬝ᵥ
            (multiQuadMatrix p *ᵥ (axisSatDiffLinear (σX a) p a (D a) *ᵥ sliceTimeLift N t))) -
        (if t = ⟨N 0 - 1, by have := hN 0; omega⟩ then spatialWeights p ⬝ᵥ c.gamX μ else 0) -
        (spatialWeights p ⬝ᵥ c.gamTildeX μ) * D 0 ⟨N 0 - 1, by have := hN 0; omega⟩ t) 0 := by
  let t0 : Fin (N 0) := ⟨0, by have := hN 0; omega⟩
  let tf : Fin (N 0) := ⟨N 0 - 1, by have := hN 0; omega⟩
  let X₂s : ℝ → Fin (d + 1) → Fin (totVol N) → ℝ :=
    fun s ↦ Function.update X₂ μ (fun k ↦ X₂ μ k + s * sliceTimeLift N t k)
  have hX₂s_eq : ∀ s : ℝ, X₂s s μ = X₂ μ + s • sliceTimeLift N t := fun s ↦ by
    ext k; simp [X₂s]
  have hconst1 := hasDerivAt_const (0 : ℝ) (discreteBVPAction G T V σX σφ p D X_bnd φ_bnd X₁ φ₁)
  have hbvp2 := hasDerivAt_discreteBVPAction_X_comp G T V σX σφ p D X_bnd φ_bnd X₂ φ₂ μ
    (sliceTimeLift N t)
  have htc : HasDerivAt (fun s ↦ discreteIBVPTimeConstraints (hN 0) p D c X₁ φ₁ (X₂s s) φ₂)
      (-(if t = tf then spatialWeights p ⬝ᵥ c.gamX μ else 0) -
        (spatialWeights p ⬝ᵥ c.gamTildeX μ) * D 0 tf t) 0 := by
    let d_μ : ℝ :=
      -(if t = tf then spatialWeights p ⬝ᵥ c.gamX μ else 0) -
        (spatialWeights p ⬝ᵥ c.gamTildeX μ) * D 0 tf t
    have hterm_μ : HasDerivAt (fun s ↦ timeConstraintXTerm (hN 0) p D c X₁ (X₂s s) μ) d_μ 0 := by
      have h1 := hasDerivAt_const (0 : ℝ)
        ((fun i ↦ c.lamX μ i * (timeSliceExtract N t0 (X₁ μ) i - c.X_IC μ i)) ⬝ᵥ spatialWeights p)
      have h2 := hasDerivAt_const (0 : ℝ)
        ((fun i ↦ c.lamTildeX μ i *
          (timeSliceExtract N t0 (axisDiffMatrix N 0 (D 0) *ᵥ X₁ μ) i - c.X_dot_IC μ i)) ⬝ᵥ
          spatialWeights p)
      have h3 := hasDerivAt_dot_timeSlice p (c.gamX μ) (timeSliceExtract N tf (X₁ μ)) tf t (X₂ μ)
        (-1)
      have h4 := hasDerivAt_dot_timeSlice_diff p (D 0) (c.gamTildeX μ)
        (timeSliceExtract N tf (axisDiffMatrix N 0 (D 0) *ᵥ X₁ μ)) tf t (X₂ μ) (-1)
      refine ((((h1.add h2).add h3).add h4).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv (by ring)
      dsimp only [timeConstraintXTerm, Pi.add_apply]; rw [hX₂s_eq s]
      congr 1
      · congr 1
        · congr 1; funext i; ring
      · congr 1; funext i; ring
    have hsum_raw : HasDerivAt
        (fun s ↦ ∑ ν : Fin (d + 1), timeConstraintXTerm (hN 0) p D c X₁ (X₂s s) ν)
        (∑ ν : Fin (d + 1), if ν = μ then d_μ else 0) 0 :=
      HasDerivAt.fun_sum (u := Finset.univ) fun ν _ ↦ by
        by_cases hν : ν = μ
        · subst hν; simpa using hterm_μ
        · simp only [hν, ↓reduceIte]
          exact (hasDerivAt_const (0 : ℝ) (timeConstraintXTerm (hN 0) p D c X₁ X₂ ν)
            ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
              dsimp only [timeConstraintXTerm, X₂s]; rw [Function.update_of_ne hν])
    have hsum : HasDerivAt
        (fun s ↦ ∑ ν : Fin (d + 1), timeConstraintXTerm (hN 0) p D c X₁ (X₂s s) ν) d_μ 0 :=
      hsum_raw.congr_deriv (by
        rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp)
    exact (hsum.add_const (timeConstraintPhi (hN 0) p D c φ₁ φ₂)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [discreteIBVPTimeConstraints_eq_sum])
  have hsc : HasDerivAt
      (fun s ↦ discreteIBVPSpatialConstraints (fun j ↦ hN j.succ) p c X₁ φ₁ (X₂s s) φ₂) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ)
      (discreteIBVPSpatialConstraints (fun j ↦ hN j.succ) p c X₁ φ₁ X₂ φ₂)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [discreteIBVPSpatialConstraints]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 4; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases hν : ν = μ
    · subst hν; simp [(hxi j).1, (hxi j).2]
    · simp [X₂s, Function.update_of_ne hν]
  refine (((hconst1.sub hbvp2).add htc).add hsc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, X₂s]; rw [discreteIBVPLagrangeAction_def])
    |>.congr_deriv ?_
  ring

/-- **Vanishing of initial-slice Lagrange multipliers in the physical limit**: adding forward and
backward stationarity of `discreteIBVPLagrangeAction` along `sliceTimeLift N t` when `X₁ = X₂`
and `φ₁ = φ₂` cancels all bulk and connecting terms, yielding
`(spatialWeights p ⬝ᵥ c.lamX μ) * [t = 0] + (spatialWeights p ⬝ᵥ c.lamTildeX μ) * D 0 0 t = 0`,
which forces both `spatialWeights p ⬝ᵥ c.lamTildeX μ = 0` and `spatialWeights p ⬝ᵥ c.lamX μ = 0`
whenever `D 0 ⟨0, _⟩ ⟨1, _⟩ ≠ 0`. -/
theorem discreteIBVPLagrange_initial_multipliers_zero {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN : ∀ a, 1 ≤ N a) (hN0 : 2 ≤ N 0)
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (hD0_01 : D 0 ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    {X₁ X₂ : Fin (d + 1) → Fin (totVol N) → ℝ} {φ₁ φ₂ : Fin (totVol N) → ℝ}
    (hphysX : X₁ = X₂) (hphysφ : φ₁ = φ₂) (μ : Fin (d + 1))
    (hkap : ∀ j : Fin d, c.kapX j μ = 0 ∧ c.kapTildeX j μ = 0)
    (hxi : ∀ j : Fin d, c.xiX j μ = 0 ∧ c.xiTildeX j μ = 0)
    (hstat₁ : ∀ t : Fin (N 0), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c
        (Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)) φ₁ X₂ φ₂) 0 0)
    (hstat₂ : ∀ t : Fin (N 0), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁
        (Function.update X₂ μ (fun k ↦ X₂ μ k + s * sliceTimeLift N t k)) φ₂) 0 0) :
    spatialWeights p ⬝ᵥ c.lamX μ = 0 ∧ spatialWeights p ⬝ᵥ c.lamTildeX μ = 0 := by
  subst hphysX hphysφ
  have hsum : ∀ t : Fin (N 0),
      (if t = ⟨0, by omega⟩ then spatialWeights p ⬝ᵥ c.lamX μ else 0) +
        (spatialWeights p ⬝ᵥ c.lamTildeX μ) * D 0 ⟨0, by omega⟩ t = 0 := by
    intro t
    have h1 := (hasDerivAt_discreteIBVPLagrangeAction_X₁_slice hN G T V σX σφ p D X_bnd φ_bnd c
      X₁ φ₁ X₁ φ₁ μ t hkap).unique (hstat₁ t)
    have h2 := (hasDerivAt_discreteIBVPLagrangeAction_X₂_slice hN G T V σX σφ p D X_bnd φ_bnd c
      X₁ φ₁ X₁ φ₁ μ t hxi).unique (hstat₂ t)
    linarith
  have h1 := hsum ⟨1, by omega⟩
  have h10 : (⟨1, by omega⟩ : Fin (N 0)) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [h10, ↓reduceIte, zero_add] at h1
  have hlamT : spatialWeights p ⬝ᵥ c.lamTildeX μ = 0 :=
    (mul_eq_zero.mp h1).resolve_right hD0_01
  have h0 := hsum ⟨0, by omega⟩
  simp only [↓reduceIte, hlamT, zero_mul, add_zero] at h0
  exact ⟨h0, hlamT⟩

end DiscreteVariationAndNoether

end Papers.arxiv_2404_18676
