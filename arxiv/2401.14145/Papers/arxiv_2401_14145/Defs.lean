module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navin Patel, Henri Huijberts, Kaspar
   Althoefer, Ketao Zhang, "Mathematical Tri-State Model for Bee Shimmering Propagation
   Dynamics", arXiv:2401.14145 (v1), https://arxiv.org/abs/2401.14145. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Definitions and Model Formulations for the Tri-State IAR Bee Shimmering Model

Core definitions, mass-action reaction network formulations, ODE vector fields, invariant state
domains, equilibria, and wave-strength/transmissibility functions for
`arXiv:2401.14145v1` (*Mathematical Tri-State Model for Bee Shimmering Propagation Dynamics*).

## Main declarations

* `Papers.«arxiv-2401.14145».shimmeringMassActionNetwork`,
  `Papers.«arxiv-2401.14145».stoichiometryMatrix`,
  `Papers.«arxiv-2401.14145».chemicalSpeedVec`,
  `Papers.«arxiv-2401.14145».stateInteractionField`,
  `Papers.«arxiv-2401.14145».basicShimmeringThreshold`: mass-action chemical reaction network,
  stoichiometric ODE system, conservation law, and basic shimmering threshold $R_0$.
* `Papers.«arxiv-2401.14145».bucketBridgerRate`, `Papers.«arxiv-2401.14145».generatorRate`,
  `Papers.«arxiv-2401.14145».triStateIARField`, `Papers.«arxiv-2401.14145».gammaParam`,
  `Papers.«arxiv-2401.14145».deltaParam`, `Papers.«arxiv-2401.14145».iarVectorField`:
  tri-state IAR ODE model and its exponential parameter reparametrization.
* `Papers.«arxiv-2401.14145».unitSquare`, `Papers.«arxiv-2401.14145».unitSquareStar`,
  `Papers.«arxiv-2401.14145».minorShimmeringEquilibrium`,
  `Papers.«arxiv-2401.14145».iarLinearizationMatrix`: state domains $\mathcal{S}$ and
  $\mathcal{S}^*$, minor shimmering steady state $(1, 0)$, and Jacobian matrix at $(1, 0)$.
* `Papers.«arxiv-2401.14145».waveStrength`, `Papers.«arxiv-2401.14145».directionalProbability`,
  `Papers.«arxiv-2401.14145».transmissibilityOfProb`,
  `Papers.«arxiv-2401.14145».directionalWaveStrength`: wave strength function $M(t)$, angular
  neighbour probability $P(\theta)$, and transmissibility $\lambda$.

## Source correspondence

- `Manuscript.tex` Section 2.3 (`\label{q}`, `\label{t}`, `\label{1}`): chemical reactions,
  stoichiometric matrix $\Gamma$, chemical speed vector $\omega$, state interaction ODEs, and
  threshold $R_0 = (r_1 + r_4) / (r_2 + r_5)$.
- `Manuscript.tex` Section 2.4 (`\label{14}`, `\label{15}`, `\label{2}`, `\label{3}`): rates
  $r_1(t), r_4(t)$ and the tri-state IAR system.
- `Manuscript.tex` Section 2.5 & Appendix (`\label{4}`, `\label{16}`, `\label{17}`):
  reparametrized system $\dot{x} = f(x_1, x_2)$, domains $\mathcal{S} = [0,1]^2$ and
  $\mathcal{S}^* = [0,1] \times (0,1]$, steady state $(1, 0)$, and linearization matrix.
- `Manuscript.tex` Sections 2.6–2.7 & Appendix (`\label{5}`, `\label{6}`, `\label{7}`,
  `\label{22}`–`\label{29}`): wave strength $M(t)$, $P(\theta) = N_{\mathrm{rel}} \sin^2\theta$,
  and $\lambda = (P(\theta)/r_2) / (1 + P(\theta)/r_2)$.

## Formalization notes

None.
-/

public section

open Filter Matrix Set Topology
open scoped NNReal

namespace Papers.arxiv_2401_14145

/-! ### 1. State Interaction Mass-Action Model -/

section StateInteractionModel

/-- Stoichiometric complex matrix (`3` species `I, A, R` by `6` complexes `I, A, R, I+A, R+A, 2I`)
for the bee shimmering reaction network `\label{q}`. -/
def shimmeringComplexMatrix : Matrix (Fin 3) (Fin 6) ℕ :=
  Matrix.of fun i u ↦ match i, u with
    | 0, 0 => 1 | 0, 3 => 1 | 0, 5 => 2 | 0, _ => 0
    | 1, 1 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, _ => 0
    | 2, 2 => 1 | 2, 4 => 1 | 2, _ => 0

/-- Mass-action chemical reaction network `\label{q}` on species `(I, A, R)` (`Fin 3`) with the
five reactions `A + I → R + A`, `A → R`, `R → I`, `I → A`, and `I + A → 2I` at rates
`r₁, r₂, r₃, r₄, r₅`. -/
def shimmeringMassActionNetwork (r₁ r₂ r₃ r₄ r₅ : ℝ) :
    ODE.MassActionNetwork (Fin 3) (Fin 6) (Fin 5) ℝ where
  complexMatrix := shimmeringComplexMatrix
  sourceComplex := fun j ↦ match j with
    | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 3
  targetComplex := fun j ↦ match j with
    | 0 => 4 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 5
  rate := fun j ↦ match j with
    | 0 => r₁ | 1 => r₂ | 2 => r₃ | 3 => r₄ | 4 => r₅

/-- The `3 × 5` stoichiometry matrix `Γ` in `\label{t}` for the state interaction model. -/
def stoichiometryMatrix : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => -1 | 0, 4 => 1
    | 1, 0 => 0  | 1, 1 => -1 | 1, 2 => 0  | 1, 3 => 1  | 1, 4 => -1
    | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => 0  | 2, 4 => 0

/-- The chemical reaction speed vector `ω = (A*I*r₁, A*r₂, R*r₃, I*r₄, A*I*r₅)` in `\label{t}`. -/
def chemicalSpeedVec (r₁ r₂ r₃ r₄ r₅ I A R : ℝ) : Fin 5 → ℝ := fun j ↦
  match j with
  | 0 => A * I * r₁
  | 1 => A * r₂
  | 2 => R * r₃
  | 3 => I * r₄
  | 4 => A * I * r₅

/-- Right-hand side vector field of the state interaction ODE system `\label{1}` on
`(I, A, R) : Fin 3 → ℝ`. -/
def stateInteractionField (r₁ r₂ r₃ r₄ r₅ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i ↦
  match i with
  | 0 => -x 1 * x 0 * r₁ + x 2 * r₃ - x 0 * r₄ + x 1 * x 0 * r₅
  | 1 => -x 1 * r₂ + x 0 * r₄ - x 1 * x 0 * r₅
  | 2 => x 1 * x 0 * r₁ + x 1 * r₂ - x 2 * r₃

/-- Basic shimmering threshold `R₀ = (r₁ + r₄) / (r₂ + r₅)` (`Manuscript.tex` Section 2.3). -/
noncomputable def basicShimmeringThreshold (r₁ r₂ r₄ r₅ : ℝ) : ℝ :=
  (r₁ + r₄) / (r₂ + r₅)

@[simp]
theorem stateInteractionField_apply_zero (r₁ r₂ r₃ r₄ r₅ : ℝ) (x : Fin 3 → ℝ) :
    stateInteractionField r₁ r₂ r₃ r₄ r₅ x 0 =
      -x 1 * x 0 * r₁ + x 2 * r₃ - x 0 * r₄ + x 1 * x 0 * r₅ := by
  simp [stateInteractionField]

@[simp]
theorem stateInteractionField_apply_one (r₁ r₂ r₃ r₄ r₅ : ℝ) (x : Fin 3 → ℝ) :
    stateInteractionField r₁ r₂ r₃ r₄ r₅ x 1 =
      -x 1 * r₂ + x 0 * r₄ - x 1 * x 0 * r₅ := by
  simp [stateInteractionField]

@[simp]
theorem stateInteractionField_apply_two (r₁ r₂ r₃ r₄ r₅ : ℝ) (x : Fin 3 → ℝ) :
    stateInteractionField r₁ r₂ r₃ r₄ r₅ x 2 =
      x 1 * x 0 * r₁ + x 1 * r₂ - x 2 * r₃ := by
  simp [stateInteractionField]

theorem basicShimmeringThreshold_def (r₁ r₂ r₄ r₅ : ℝ) :
    basicShimmeringThreshold r₁ r₂ r₄ r₅ = (r₁ + r₄) / (r₂ + r₅) := by
  simp [basicShimmeringThreshold]

/-- When there are no chain tail agents (`r₅ = 0`), `R₀` reduces to `(r₁ + r₄) / r₂`. -/
@[simp]
theorem basicShimmeringThreshold_of_r5_zero (r₁ r₂ r₄ : ℝ) :
    basicShimmeringThreshold r₁ r₂ r₄ 0 = (r₁ + r₄) / r₂ := by
  simp [basicShimmeringThreshold]

/-- The `stoichiometricMatrixRing ℝ` of `shimmeringMassActionNetwork` equals
`stoichiometryMatrix` (`\label{t}`). -/
theorem stoichiometricMatrixRing_shimmeringMassActionNetwork_eq (r₁ r₂ r₃ r₄ r₅ : ℝ) :
    (shimmeringMassActionNetwork r₁ r₂ r₃ r₄ r₅).stoichiometricMatrixRing ℝ =
      stoichiometryMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ODE.MassActionNetwork.stoichiometricMatrixRing_apply, shimmeringMassActionNetwork,
      shimmeringComplexMatrix, stoichiometryMatrix];
    norm_num

/-- The `massActionFlux` of `shimmeringMassActionNetwork` equals `chemicalSpeedVec`
(`\label{t}`). -/
theorem massActionFlux_shimmeringMassActionNetwork_eq (r₁ r₂ r₃ r₄ r₅ : ℝ) (x : Fin 3 → ℝ) :
    (shimmeringMassActionNetwork r₁ r₂ r₃ r₄ r₅).massActionFlux x =
      chemicalSpeedVec r₁ r₂ r₃ r₄ r₅ (x 0) (x 1) (x 2) := by
  ext j
  fin_cases j <;>
    simp [ODE.MassActionNetwork.massActionFlux_def, ODE.MassActionNetwork.complexMonomial_def,
      shimmeringMassActionNetwork, shimmeringComplexMatrix, chemicalSpeedVec,
      Fin.prod_univ_three] <;>
    ring

/-- Matrix multiplication `Γ *ᵥ ω` in `\label{t}` reproduces `stateInteractionField` `\label{1}`. -/
theorem stoichiometryMatrix_mulVec_chemicalSpeedVec (r₁ r₂ r₃ r₄ r₅ : ℝ) (x : Fin 3 → ℝ) :
    stoichiometryMatrix *ᵥ chemicalSpeedVec r₁ r₂ r₃ r₄ r₅ (x 0) (x 1) (x 2) =
      stateInteractionField r₁ r₂ r₃ r₄ r₅ x := by
  ext i
  fin_cases i <;>
    simp [stoichiometryMatrix, chemicalSpeedVec, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
    ring

/-- The mass-action drift of `shimmeringMassActionNetwork` coincides with
`stateInteractionField`. -/
theorem massActionDrift_shimmeringMassActionNetwork_eq (r₁ r₂ r₃ r₄ r₅ : ℝ) (x : Fin 3 → ℝ) :
    (shimmeringMassActionNetwork r₁ r₂ r₃ r₄ r₅).massActionDrift x =
      stateInteractionField r₁ r₂ r₃ r₄ r₅ x := by
  rw [ODE.MassActionNetwork.massActionDrift_eq_mulVec,
    stoichiometricMatrixRing_shimmeringMassActionNetwork_eq,
    massActionFlux_shimmeringMassActionNetwork_eq,
    stoichiometryMatrix_mulVec_chemicalSpeedVec]

/-- The three components of `stateInteractionField` sum to zero (`İ + Ȧ + Ṙ = 0`). -/
theorem stateInteractionField_sum_eq_zero (r₁ r₂ r₃ r₄ r₅ : ℝ) (x : Fin 3 → ℝ) :
    ∑ i : Fin 3, stateInteractionField r₁ r₂ r₃ r₄ r₅ x i = 0 := by
  simp [Fin.sum_univ_three]
  ring

/-- Total agent population `I(t) + A(t) + R(t)` is conserved along any solution of the state
interaction ODE `\label{1}` on `[a, b]`. -/
theorem sum_eq_const_of_stateInteractionField {r₁ r₂ r₃ r₄ r₅ a b : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt x (WithLp.toLp 2 (stateInteractionField r₁ r₂ r₃ r₄ r₅ (x t))) t) :
    ∀ t ∈ Icc a b, ∑ i : Fin 3, x t i = ∑ i : Fin 3, x a i :=
  ODE.sum_eq_const_of_sum_deriv_eq_zero hx_cont hx_deriv fun t _ ↦ by
    simpa using stateInteractionField_sum_eq_zero r₁ r₂ r₃ r₄ r₅ (x t)

end StateInteractionModel

/-! ### 2. Tri-State IAR Model and Exponential Reparametrization -/

section TriStateIARModel

/-- Bucket bridger activation rate `r₁(a) = 1 - (1 - λ) ^ (α * k_B * a)` in `\label{14}`. -/
noncomputable def bucketBridgerRate (lam α kB a : ℝ) : ℝ :=
  1 - (1 - lam) ^ (α * kB * a)

/-- Generator activation rate `r₄(a) = 1 - (1 - λ) ^ (β * k_G * a)` in `\label{15}`. -/
noncomputable def generatorRate (lam β kG a : ℝ) : ℝ :=
  1 - (1 - lam) ^ (β * kG * a)

/-- Two-dimensional tri-state IAR vector field `\label{2}`–`\label{3}` for `(i, a) : ℝ × ℝ`,
obtained by setting `r = 1 - i - a`, `r₅ = 0`, `r₁ = bucketBridgerRate`, and
`r₄ = generatorRate` in `stateInteractionField`. -/
noncomputable def triStateIARField (r₂ r₃ lam α β kB kG : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-x.2 * x.1 * bucketBridgerRate lam α kB x.2 + (1 - x.1 - x.2) * r₃ -
      x.1 * generatorRate lam β kG x.2,
    -x.2 * r₂ + x.1 * generatorRate lam β kG x.2)

/-- Effective bucket bridger transmission parameter `γ = α * k_B * log ((1 - λ)⁻¹)`
(`Manuscript.tex` Section 2.5). -/
noncomputable def gammaParam (lam α kB : ℝ) : ℝ :=
  α * kB * Real.log (1 - lam)⁻¹

/-- Effective generator transmission parameter `δ = β * k_G * log ((1 - λ)⁻¹)`
(`Manuscript.tex` Section 2.5). -/
noncomputable def deltaParam (lam β kG : ℝ) : ℝ :=
  β * kG * Real.log (1 - lam)⁻¹

/-- Reparametrized planar tri-state IAR vector field `f(x₁, x₂)` in `\label{4}` / `\label{16}`. -/
noncomputable def iarVectorField (r₂ r₃ γ δ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-x.1 * x.2 * (1 - Real.exp (-γ * x.2)) + r₃ * (1 - x.1 - x.2) -
      x.1 * (1 - Real.exp (-δ * x.2)),
    -r₂ * x.2 + x.1 * (1 - Real.exp (-δ * x.2)))

theorem bucketBridgerRate_def (lam α kB a : ℝ) :
    bucketBridgerRate lam α kB a = 1 - (1 - lam) ^ (α * kB * a) := by
  simp [bucketBridgerRate]

theorem generatorRate_def (lam β kG a : ℝ) :
    generatorRate lam β kG a = 1 - (1 - lam) ^ (β * kG * a) := by
  simp [generatorRate]

theorem gammaParam_def (lam α kB : ℝ) :
    gammaParam lam α kB = α * kB * Real.log (1 - lam)⁻¹ := by
  simp [gammaParam]

theorem deltaParam_def (lam β kG : ℝ) :
    deltaParam lam β kG = β * kG * Real.log (1 - lam)⁻¹ := by
  simp [deltaParam]

theorem iarVectorField_def (r₂ r₃ γ δ : ℝ) (x : ℝ × ℝ) :
    iarVectorField r₂ r₃ γ δ x =
      (-x.1 * x.2 * (1 - Real.exp (-γ * x.2)) + r₃ * (1 - x.1 - x.2) -
          x.1 * (1 - Real.exp (-δ * x.2)),
        -r₂ * x.2 + x.1 * (1 - Real.exp (-δ * x.2))) := by
  simp [iarVectorField]

@[simp]
theorem iarVectorField_fst (r₂ r₃ γ δ x₁ x₂ : ℝ) :
    (iarVectorField r₂ r₃ γ δ (x₁, x₂)).1 =
      -x₁ * x₂ * (1 - Real.exp (-γ * x₂)) + r₃ * (1 - x₁ - x₂) -
        x₁ * (1 - Real.exp (-δ * x₂)) := by
  simp [iarVectorField]

@[simp]
theorem iarVectorField_snd (r₂ r₃ γ δ x₁ x₂ : ℝ) :
    (iarVectorField r₂ r₃ γ δ (x₁, x₂)).2 =
      -r₂ * x₂ + x₁ * (1 - Real.exp (-δ * x₂)) := by
  simp [iarVectorField]

/-- Substituting `r = 1 - i - a`, `r₅ = 0`, `r₁ = r₁(a)`, and `r₄ = r₄(a)` into the 3-state
`stateInteractionField` reproduces `triStateIARField` in its first two components. -/
theorem stateInteractionField_reduction_eq_triStateIARField
    (r₂ r₃ lam α β kB kG i a : ℝ) :
    let x : Fin 3 → ℝ := ![i, a, 1 - i - a]
    let f3 := stateInteractionField (bucketBridgerRate lam α kB a) r₂ r₃
      (generatorRate lam β kG a) 0 x
    (f3 0, f3 1) = triStateIARField r₂ r₃ lam α β kB kG (i, a) := by
  simp [triStateIARField]

/-- In the reduced 3-state IAR model (`r = 1 - i - a`, `r₅ = 0`), the third component `ṙ` is the
negative sum of the first two components (`\label{2}`–`\label{3}`). -/
theorem stateInteractionField_reduction_apply_two
    (r₂ r₃ lam α β kB kG i a : ℝ) :
    let x : Fin 3 → ℝ := ![i, a, 1 - i - a]
    let f3 := stateInteractionField (bucketBridgerRate lam α kB a) r₂ r₃
      (generatorRate lam β kG a) 0 x
    f3 2 = -((triStateIARField r₂ r₃ lam α β kB kG (i, a)).1 +
      (triStateIARField r₂ r₃ lam α β kB kG (i, a)).2) := by
  dsimp only
  have hsum := stateInteractionField_sum_eq_zero (bucketBridgerRate lam α kB a) r₂ r₃
    (generatorRate lam β kG a) 0 ![i, a, 1 - i - a]
  rw [Fin.sum_univ_three] at hsum
  have h01 := stateInteractionField_reduction_eq_triStateIARField r₂ r₃ lam α β kB kG i a
  dsimp only at h01
  have h0 : stateInteractionField (bucketBridgerRate lam α kB a) r₂ r₃
      (generatorRate lam β kG a) 0 ![i, a, 1 - i - a] 0 =
      (triStateIARField r₂ r₃ lam α β kB kG (i, a)).1 := congrArg Prod.fst h01
  have h1 : stateInteractionField (bucketBridgerRate lam α kB a) r₂ r₃
      (generatorRate lam β kG a) 0 ![i, a, 1 - i - a] 1 =
      (triStateIARField r₂ r₃ lam α β kB kG (i, a)).2 := congrArg Prod.snd h01
  linarith

private lemma rpow_one_sub_eq_exp_neg (lam c a : ℝ) (hlam : lam < 1) :
    (1 - lam) ^ (c * a) = Real.exp (-(c * Real.log (1 - lam)⁻¹) * a) := by
  have hpos : 0 < 1 - lam := sub_pos.mpr hlam
  rw [Real.rpow_def_of_pos hpos, Real.log_inv]
  ring_nf

/-- For `λ < 1`, `1 - exp (-δ) = 1 - (1 - λ)^(β k_G)`, linking the Proposition 1 threshold to the
original transmissibility parameters. -/
theorem one_sub_exp_neg_deltaParam {lam : ℝ} (hlam : lam < 1) (β kG : ℝ) :
    1 - Real.exp (-deltaParam lam β kG) = 1 - (1 - lam) ^ (β * kG) := by
  rw [deltaParam_def]
  have h := rpow_one_sub_eq_exp_neg lam (β * kG) 1 hlam
  simp only [mul_one] at h
  rw [h]

/-- For `λ < 1`, `triStateIARField` (`\label{2}`–`\label{3}`) equals the exponential planar
vector field `iarVectorField` (`\label{4}` / `\label{16}`) with `γ = gammaParam lam α kB` and
`δ = deltaParam lam β kG`. -/
theorem triStateIARField_eq_iarVectorField {lam : ℝ} (hlam : lam < 1)
    (r₂ r₃ α β kB kG : ℝ) (x : ℝ × ℝ) :
    triStateIARField r₂ r₃ lam α β kB kG x =
      iarVectorField r₂ r₃ (gammaParam lam α kB) (deltaParam lam β kG) x := by
  rcases x with ⟨x₁, x₂⟩
  have hr1 : bucketBridgerRate lam α kB x₂ = 1 - Real.exp (-gammaParam lam α kB * x₂) := by
    rw [bucketBridgerRate_def, gammaParam_def, rpow_one_sub_eq_exp_neg lam (α * kB) x₂ hlam]
  have hr4 : generatorRate lam β kG x₂ = 1 - Real.exp (-deltaParam lam β kG * x₂) := by
    rw [generatorRate_def, deltaParam_def, rpow_one_sub_eq_exp_neg lam (β * kG) x₂ hlam]
  ext <;> simp only [triStateIARField, iarVectorField_fst, iarVectorField_snd, hr1, hr4] <;> ring

/-- Nonnegativity of `γ` when `α, k_B ≥ 0` and `0 ≤ λ < 1`. -/
theorem gammaParam_nonneg {lam α kB : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hα : 0 ≤ α) (hkB : 0 ≤ kB) : 0 ≤ gammaParam lam α kB := by
  have hpos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hge1 : 1 ≤ (1 - lam)⁻¹ := one_le_inv₀ hpos |>.mpr (by linarith)
  exact mul_nonneg (mul_nonneg hα hkB) (Real.log_nonneg hge1)

/-- Positivity of `δ` when `β > 0`, `k_G > 0`, and `0 < λ < 1`. -/
theorem deltaParam_pos {lam β kG : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hβ : 0 < β) (hkG : 0 < kG) : 0 < deltaParam lam β kG := by
  have hpos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hgt1 : 1 < (1 - lam)⁻¹ := one_lt_inv₀ hpos |>.mpr (by linarith)
  exact mul_pos (mul_pos hβ hkG) (Real.log_pos hgt1)

end TriStateIARModel

/-! ### 3. State Domains, Equilibria, and Smoothness of `iarVectorField` -/

section DomainsAndLinearization

/-- Unit square state space `𝒮 = [0, 1] × [0, 1]` (`Manuscript.tex` Section 2.5). -/
def unitSquare : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- Punctured unit square `𝒮* = [0, 1] × (0, 1]` excluding the active-free line `x₂ = 0`
(`Manuscript.tex` Section 2.5, Proposition 3). -/
def unitSquareStar : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1

/-- Minor shimmering equilibrium `(1, 0)` (`Manuscript.tex` Section 2.5, Proposition 2). -/
def minorShimmeringEquilibrium : ℝ × ℝ := (1, 0)

/-- Linearization Jacobian matrix `[[-r₃, -δ - r₃], [0, δ - r₂]]` of `iarVectorField` at
`(1, 0)` (`\label{17}`). -/
def iarLinearizationMatrix (r₂ r₃ δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -r₃
    | 0, 1 => -δ - r₃
    | 1, 0 => 0
    | 1, 1 => δ - r₂

theorem unitSquare_def : unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  simp [unitSquare]

theorem unitSquareStar_def : unitSquareStar = Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
  simp [unitSquareStar]

theorem minorShimmeringEquilibrium_def : minorShimmeringEquilibrium = (1, 0) := by
  simp [minorShimmeringEquilibrium]

@[simp]
theorem mem_unitSquare_iff {p : ℝ × ℝ} :
    p ∈ unitSquare ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := by
  simp only [unitSquare, mem_prod, mem_Icc]

@[simp]
theorem mem_unitSquareStar_iff {p : ℝ × ℝ} :
    p ∈ unitSquareStar ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 < p.2 ∧ p.2 ≤ 1) := by
  simp [unitSquareStar]

theorem unitSquareStar_subset_unitSquare : unitSquareStar ⊆ unitSquare :=
  fun _ hp ↦ ⟨hp.1, ⟨hp.2.1.le, hp.2.2⟩⟩

theorem minorShimmeringEquilibrium_mem_unitSquare : minorShimmeringEquilibrium ∈ unitSquare := by
  simp [minorShimmeringEquilibrium]

/-- `(1, 0)` is always a steady state of `iarVectorField` (`Manuscript.tex` line 583). -/
@[simp]
theorem iarVectorField_minorShimmeringEquilibrium (r₂ r₃ γ δ : ℝ) :
    iarVectorField r₂ r₃ γ δ minorShimmeringEquilibrium = 0 := by
  ext <;> simp [minorShimmeringEquilibrium]

/-- `iarVectorField` is smooth (`C^∞`) on `ℝ × ℝ`. -/
theorem contDiff_iarVectorField (r₂ r₃ γ δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (iarVectorField r₂ r₃ γ δ) := by
  unfold iarVectorField
  fun_prop

/-- `iarVectorField` is continuous on `ℝ × ℝ`. -/
theorem continuous_iarVectorField (r₂ r₃ γ δ : ℝ) :
    Continuous (iarVectorField r₂ r₃ γ δ) :=
  (contDiff_iarVectorField r₂ r₃ γ δ).continuous

private lemma hasFDerivAt_one_sub_exp_snd (c : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - Real.exp (-c * p.2))
      (c • ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) := by
  let p₀ : ℝ × ℝ := ((1 : ℝ), (0 : ℝ))
  have h0 := ((Real.hasDerivAt_exp (-c * (0 : ℝ))).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_mul (-c))).const_sub (1 : ℝ)
  have h1 : HasDerivAt (fun x₂ : ℝ ↦ 1 - Real.exp (-c * x₂)) c 0 :=
    h0.congr_deriv (by simp)
  have h2 := h1.hasFDerivAt.comp p₀
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p₀))
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ c ∘SL ContinuousLinearMap.snd ℝ ℝ ℝ =
      c • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
  exact hclm ▸ h2

/-- Fréchet derivative of `iarVectorField` at `(1, 0)` equals `ODE.prodMatrixCLM` of
`iarLinearizationMatrix r₂ r₃ δ` (`\label{17}`). -/
theorem hasFDerivAt_iarVectorField_minorShimmeringEquilibrium (r₂ r₃ γ δ : ℝ) :
    HasFDerivAt (iarVectorField r₂ r₃ γ δ)
      (ODE.prodMatrixCLM (iarLinearizationMatrix r₂ r₃ δ))
      minorShimmeringEquilibrium := by
  let p₀ : ℝ × ℝ := ((1 : ℝ), (0 : ℝ))
  have hx₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ :=
    hasFDerivAt_fst
  have hx₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
    hasFDerivAt_snd
  have hexpγ := hasFDerivAt_one_sub_exp_snd γ
  have hexpδ := hasFDerivAt_one_sub_exp_snd δ
  have ht1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 * p.2 * (1 - Real.exp (-γ * p.2)))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) p₀ :=
    ((((hx₁.mul hx₂).mul hexpγ).const_mul (-1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by dsimp; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [p₀])
  have ht2 : HasFDerivAt (fun p : ℝ × ℝ ↦ r₃ * (1 - p.1 - p.2))
      ((-r₃) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-r₃) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
    have h12 := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p₀).sub hx₁).sub hx₂
    exact (h12.const_mul r₃).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have ht3 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * (1 - Real.exp (-δ * p.2)))
      (δ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
    (hx₁.mul hexpδ).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [p₀])
  have hf₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ (iarVectorField r₂ r₃ γ δ p).1)
      ((-r₃) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-δ - r₃) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 : ℝ), (0 : ℝ)) :=
    ((ht1.add ht2).sub ht3).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have hf₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ (iarVectorField r₂ r₃ γ δ p).2)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (δ - r₂) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 : ℝ), (0 : ℝ)) :=
    ((hx₂.const_mul (-r₂)).add ht3).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  rw [minorShimmeringEquilibrium_def]
  exact (hf₁.prodMk hf₂).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [ODE.prodMatrixCLM_apply, iarLinearizationMatrix])

theorem iarLinearizationMatrix_trace (r₂ r₃ δ : ℝ) :
    (iarLinearizationMatrix r₂ r₃ δ).trace = -r₃ + (δ - r₂) := by
  simp [Matrix.trace, Fin.sum_univ_two, iarLinearizationMatrix]

theorem iarLinearizationMatrix_det (r₂ r₃ δ : ℝ) :
    (iarLinearizationMatrix r₂ r₃ δ).det = -r₃ * (δ - r₂) := by
  simp [Matrix.det_fin_two, iarLinearizationMatrix]

end DomainsAndLinearization

/-! ### 4. Wave Strength Function and Directional Transmissibility -/

section WaveStrengthAndDirection

/-- Wave strength function `M(a) = r₁(a) + r₄(a)` in `\label{5}` (`Manuscript.tex` Section 2.6). -/
noncomputable def waveStrength (lam α β kB kG a : ℝ) : ℝ :=
  bucketBridgerRate lam α kB a + generatorRate lam β kG a

/-- Angular probability `P(θ) = N_rel * sin²(θ)` with `N_rel = (k_B + k_G) * a` in `\label{6}` /
`\label{22}` (`Manuscript.tex` Section 2.7). -/
noncomputable def directionalProbability (kB kG a θ : ℝ) : ℝ :=
  ((kB + kG) * a) * Real.sin θ ^ 2

/-- Transmissibility `λ(P) = (P / r₂) / (1 + P / r₂)` as a function of `P = P(θ)` and `r₂`
in `\label{7}` / `\label{29}` (`Manuscript.tex` Section 2.7 & Appendix). -/
noncomputable def transmissibilityOfProb (r₂ P : ℝ) : ℝ :=
  (P / r₂) / (1 + P / r₂)

/-- Directional wave strength obtained by substituting `λ = transmissibilityOfProb r₂ (P(θ + ε))`
into `waveStrength` (`Manuscript.tex` Section 2.7, line 350). -/
noncomputable def directionalWaveStrength (r₂ α β kB kG a θ eps : ℝ) : ℝ :=
  waveStrength (transmissibilityOfProb r₂ (directionalProbability kB kG a (θ + eps)))
    α β kB kG a

theorem waveStrength_def (lam α β kB kG a : ℝ) :
    waveStrength lam α β kB kG a =
      bucketBridgerRate lam α kB a + generatorRate lam β kG a := by
  simp [waveStrength]

/-- Explicit power formula `M(a) = 2 - [(1 - λ)^(α k_B a) + (1 - λ)^(β k_G a)]` (`\label{5}`). -/
theorem waveStrength_eq_two_sub (lam α β kB kG a : ℝ) :
    waveStrength lam α β kB kG a =
      2 - ((1 - lam) ^ (α * kB * a) + (1 - lam) ^ (β * kG * a)) := by
  simp only [waveStrength, bucketBridgerRate, generatorRate]
  ring

theorem directionalProbability_def (kB kG a θ : ℝ) :
    directionalProbability kB kG a θ = ((kB + kG) * a) * Real.sin θ ^ 2 := by
  simp [directionalProbability]

theorem transmissibilityOfProb_def (r₂ P : ℝ) :
    transmissibilityOfProb r₂ P = (P / r₂) / (1 + P / r₂) := by
  simp [transmissibilityOfProb]

theorem directionalWaveStrength_def (r₂ α β kB kG a θ eps : ℝ) :
    directionalWaveStrength r₂ α β kB kG a θ eps =
      waveStrength (transmissibilityOfProb r₂ (directionalProbability kB kG a (θ + eps)))
        α β kB kG a := by
  simp [directionalWaveStrength]

end WaveStrengthAndDirection

end Papers.arxiv_2401_14145
