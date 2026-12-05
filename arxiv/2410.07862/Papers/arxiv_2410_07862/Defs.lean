module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne,
"Dynamical and invariance algebras of the d-dimensional Dunkl-Coulomb problem",
arXiv:2410.07862 (v2; Rep. Math. Phys. 96 (2025) 147-158), https://arxiv.org/abs/2410.07862v2.
Original paper copyright (c) 2024-2025 Christiane Quesne, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2410_07862/README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.DunklCalculus.AngularMomentum

/-!
# Operators of the `d`-Dimensional Dunkl-Coulomb Problem

Operator definitions and structural algebraic links for the `d`-dimensional coordinate-reflection
Dunkl-Coulomb problem in `Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` proved under
standard Lean axioms: the Schrödinger Dunkl-Coulomb Hamiltonian `H`, the fixed-energy Sturm
operator `K`, the equivalence between their eigenvalue equations, the radial `𝔰𝔬(2, 1)` generators
`Γ_0`, `Γ_{d+1}`, `T_μ` and Casimir `Q²`, the dynamical algebra vector generators `A_i`, `M_i`,
`Γ_i`, the reflection-deformed `(d + 3) × (d + 3)` metric tensor `g_{ab}` and unified
`𝔰𝔬(d + 1, 2)` generator matrix `L_{ab}`, the Sturm invariance vector `B_i` and its square `B²`,
and the deformed Laplace-Runge-Lenz (LRL) vector `Ã_i` and its square `ò`.

## Main declarations

- `Papers.arxiv_2410_07862.coulombHamiltonian`, `Papers.arxiv_2410_07862.sturmOperator`,
  `Papers.arxiv_2410_07862.coulombHamiltonian_eq_from_sturmOperator`,
  `Papers.arxiv_2410_07862.sturmOperator_sub_eq_radialOp_mul`,
  `Papers.arxiv_2410_07862.coulombHamiltonian_apply_eq_iff_sturmOperator_apply_eq`.
- `Papers.arxiv_2410_07862.radialDilation`, `Papers.arxiv_2410_07862.radialGammaZero`,
  `Papers.arxiv_2410_07862.radialGammaLast`, `Papers.arxiv_2410_07862.radialCasimir`,
  `Papers.arxiv_2410_07862.dynA`, `Papers.arxiv_2410_07862.dynM`,
  `Papers.arxiv_2410_07862.dynGamma`, `Papers.arxiv_2410_07862.deformedMetricDiag`,
  `Papers.arxiv_2410_07862.deformedMetric`, `Papers.arxiv_2410_07862.dynGen`.
- `Papers.arxiv_2410_07862.sturmOperator_eq_linear_comb`, `Papers.arxiv_2410_07862.sturmB`,
  `Papers.arxiv_2410_07862.sturmB_eq_left_dunklOp`,
  `Papers.arxiv_2410_07862.sturmB_eq_right_dunklOp`, `Papers.arxiv_2410_07862.sturmBSq`.
- `Papers.arxiv_2410_07862.lrlVector`, `Papers.arxiv_2410_07862.lrlVector_eq_right_dunklOp`,
  `Papers.arxiv_2410_07862.lrlVector_eq_sturmB_add`, `Papers.arxiv_2410_07862.lrlVectorSq`.

## Source correspondence

- `arXiv:2410.07862v2` (`Dunkl-Coulomb-d-2---copie.tex`):
  - Section 2 (`\label{eq:H}`, and Section 5
    `\label{eq:H-K}`): `Papers.arxiv_2410_07862.coulombHamiltonian`,
    `Papers.arxiv_2410_07862.sturmOperator`,
    `Papers.arxiv_2410_07862.coulombHamiltonian_eq_from_sturmOperator`,
    `Papers.arxiv_2410_07862.sturmOperator_sub_eq_radialOp_mul`,
    `Papers.arxiv_2410_07862.coulombHamiltonian_apply_eq_iff_sturmOperator_apply_eq`.
  - Section 3:
    `Papers.arxiv_2410_07862.radialDilation`, `Papers.arxiv_2410_07862.radialGammaZero`,
    `Papers.arxiv_2410_07862.radialGammaLast`, `Papers.arxiv_2410_07862.radialCasimir`,
    `Papers.arxiv_2410_07862.dynA`, `Papers.arxiv_2410_07862.dynM`,
    `Papers.arxiv_2410_07862.dynGamma`, `Papers.arxiv_2410_07862.deformedMetricDiag`,
    `Papers.arxiv_2410_07862.deformedMetric`, `Papers.arxiv_2410_07862.dynGen`.
  - Section 4:
    `Papers.arxiv_2410_07862.sturmOperator_eq_linear_comb`, `Papers.arxiv_2410_07862.sturmB`,
    `Papers.arxiv_2410_07862.sturmB_eq_left_dunklOp`,
    `Papers.arxiv_2410_07862.sturmB_eq_right_dunklOp`, `Papers.arxiv_2410_07862.sturmBSq`.
  - Section 5: `Papers.arxiv_2410_07862.lrlVector`,
    `Papers.arxiv_2410_07862.lrlVector_eq_right_dunklOp`,
    `Papers.arxiv_2410_07862.lrlVector_eq_sturmB_add`, `Papers.arxiv_2410_07862.lrlVectorSq`.

## Formalization notes

- In `\label{eq:B}` (Section 4), the coordinate-Dunkl expansions of `B_i` print `\sum_j \mu_j D_j`
  in place of the weighted reflection sum `\sum_j \mu_j R_j` (`DunklCalculus.reflSum μ`); the
  defining linear combination `\label{eq:B-A-M}` (`B_i = ((1 - 2 E) A_i + (1 + 2 E) M_i) / 2`)
  together with `\label{eq:gen}` yields `reflSum μ`, as formalized in
  `Papers.arxiv_2410_07862.sturmB_eq_left_dunklOp` and
  `Papers.arxiv_2410_07862.sturmB_eq_right_dunklOp` (matching the subsequent formulas in
  Sections 4 and 5, which consistently write `\sum_j \mu_j R_j`; see `## Formalization Notes` in
  `Papers/arxiv_2410_07862/README.md`).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_07862

open DunklCalculus

/-! ### Section 2: Dunkl-Coulomb Hamiltonian and Sturm Operator -/

section HamiltonianAndSturm

variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ)

/-- The `d`-dimensional Dunkl-Coulomb Hamiltonian `H = -(1 / 2) Δ_μ - α r⁻¹` acting in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` (`d ≥ 1`). -/
def coulombHamiltonian (α : ℝ) : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  -((2 : ℂ)⁻¹) • dunklLaplacian μ - (α : ℂ) • radialInvOp d

/-- Definitional expansion `H = -(1 / 2) Δ_μ - α r⁻¹` of `coulombHamiltonian`. -/
theorem coulombHamiltonian_def (α : ℝ) :
    coulombHamiltonian μ α = -((2 : ℂ)⁻¹) • dunklLaplacian μ - (α : ℂ) • radialInvOp d := by
  rfl

/-- The Dunkl-Coulomb Sturm operator `K = -(1 / 2) r Δ_μ - E r` at fixed energy parameter `E : ℝ`
acting in `Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` (`d ≥ 1`). -/
def sturmOperator (E : ℝ) : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  -((2 : ℂ)⁻¹) • (radialOp d * dunklLaplacian μ) - (E : ℂ) • radialOp d

/-- Definitional expansion `K = -(1 / 2) r Δ_μ - E r` of `sturmOperator`. -/
theorem sturmOperator_def (E : ℝ) :
    sturmOperator μ E = -((2 : ℂ)⁻¹) • (radialOp d * dunklLaplacian μ) - (E : ℂ) • radialOp d :=
  by rfl

/-- Operator identity `H = r⁻¹ (K - α · 1) + E · 1` relating the Schrödinger Hamiltonian and the
Sturm operator for arbitrary `α, E : ℝ` (`d ≥ 1`). -/
theorem coulombHamiltonian_eq_from_sturmOperator (α E : ℝ) :
    coulombHamiltonian μ α =
      radialInvOp d * (sturmOperator μ E - (α : ℂ) • 1) + (E : ℂ) • 1 := by
  rw [coulombHamiltonian_def, sturmOperator_def, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, ← mul_assoc (radialInvOp d) (radialOp d), radialInvOp_mul_radialOp, one_mul,
    mul_one]
  abel

/-- Operator identity `K - α · 1 = r (H - E · 1)` relating the shifted Sturm operator and the
shifted Schrödinger Hamiltonian for arbitrary `α, E : ℝ` (`d ≥ 1`). -/
theorem sturmOperator_sub_eq_radialOp_mul (α E : ℝ) :
    sturmOperator μ E - (α : ℂ) • 1 =
      radialOp d * (coulombHamiltonian μ α - (E : ℂ) • 1) := by
  rw [sturmOperator_def, coulombHamiltonian_def, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, radialOp_mul_radialInvOp, mul_one]
  abel

/-- Equivalence between the Schrödinger eigenvalue equation `H Ψ = E Ψ` and the Sturm eigenvalue
equation `K Ψ = α Ψ` on `SmoothMap (regularLocusOpens d) ℂ` (`d ≥ 1`). -/
theorem coulombHamiltonian_apply_eq_iff_sturmOperator_apply_eq (α E : ℝ)
    (Ψ : SmoothMap (regularLocusOpens d) ℂ) :
    coulombHamiltonian μ α Ψ = (E : ℂ) • Ψ ↔ sturmOperator μ E Ψ = (α : ℂ) • Ψ := by
  have hH : coulombHamiltonian μ α Ψ = (E : ℂ) • Ψ ↔
      (coulombHamiltonian μ α - (E : ℂ) • 1) Ψ = 0 := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]
  have hK : sturmOperator μ E Ψ = (α : ℂ) • Ψ ↔
      (sturmOperator μ E - (α : ℂ) • 1) Ψ = 0 := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]
  rw [hH, hK]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [sturmOperator_sub_eq_radialOp_mul μ α E, mul_apply_eq_comp, h, map_zero]
  · have hinv : coulombHamiltonian μ α - (E : ℂ) • 1 =
        radialInvOp d * (sturmOperator μ E - (α : ℂ) • 1) := by
      rw [coulombHamiltonian_eq_from_sturmOperator μ α E, add_sub_cancel_right]
    rw [hinv, mul_apply_eq_comp, h, map_zero]

end HamiltonianAndSturm

/-- Classical `μ = 0` specialization of `coulombHamiltonian`, recovering the standard
`d`-dimensional Coulomb Hamiltonian `-(1 / 2) ∑ i, ∂_i² - α r⁻¹` (`d ≥ 1`). -/
theorem coulombHamiltonian_zero_param {d : ℕ} [NeZero d] (α : ℝ) :
    coulombHamiltonian (0 : Fin d → ℝ) α =
      -((2 : ℂ)⁻¹) • ∑ i : Fin d, partialOp d i ^ 2 - (α : ℂ) • radialInvOp d := by
  simp [coulombHamiltonian_def]

/-! ### Section 3: Radial `𝔰𝔬(2, 1)` Generators, Vector Generators, Metric, and `(d + 3)` Matrix
-/

section RadialSO21Defs

/-- Radial `𝔰𝔬(2, 1)` dilation generator `T = -i (E_μ + ((d - 1) / 2) · 1 + S_μ)`. -/
def radialDilation {d : ℕ} (μ : Fin d → ℝ) :
    Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  (-Complex.I) • (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ)

/-- Definitional expansion `T = -i (E_μ + ((d - 1) / 2) · 1 + S_μ)` of `radialDilation`. -/
theorem radialDilation_def {d : ℕ} (μ : Fin d → ℝ) :
    radialDilation μ = (-Complex.I) • (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) := by
  rfl

variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ)

/-- Compact radial `𝔰𝔬(2, 1)` generator `Γ_0 = (1 / 2) r (-Δ_μ + 1)` (`d ≥ 1`). -/
def radialGammaZero : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ((2 : ℂ)⁻¹) • (radialOp d * (-dunklLaplacian μ + 1))

/-- Definitional expansion `Γ_0 = (1 / 2) r (-Δ_μ + 1)` of `radialGammaZero`. -/
theorem radialGammaZero_def :
    radialGammaZero μ = ((2 : ℂ)⁻¹) • (radialOp d * (-dunklLaplacian μ + 1)) := by rfl

/-- Noncompact radial `𝔰𝔬(2, 1)` boost generator `Γ_{d+1} = (1 / 2) r (-Δ_μ - 1)` (`d ≥ 1`). -/
def radialGammaLast : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ((2 : ℂ)⁻¹) • (radialOp d * (-dunklLaplacian μ - 1))

/-- Definitional expansion `Γ_{d+1} = (1 / 2) r (-Δ_μ - 1)` of `radialGammaLast`. -/
theorem radialGammaLast_def :
    radialGammaLast μ = ((2 : ℂ)⁻¹) • (radialOp d * (-dunklLaplacian μ - 1)) := by rfl

/-- Radial `𝔰𝔬(2, 1)` Casimir operator `Q² = Γ_0² - Γ_{d+1}² - T²` (`d ≥ 1`). -/
def radialCasimir : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  radialGammaZero μ ^ 2 - radialGammaLast μ ^ 2 - radialDilation μ ^ 2

/-- Definitional expansion `Q² = Γ_0² - Γ_{d+1}² - T²` of `radialCasimir`. -/
theorem radialCasimir_def :
    radialCasimir μ = radialGammaZero μ ^ 2 - radialGammaLast μ ^ 2 - radialDilation μ ^ 2 := by
  rfl

end RadialSO21Defs

section DynamicalVectorDefs

variable {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)

/-- Compact-like dynamical vector generator
`A_i = -(1 / 2) X_i Δ_μ + D_i (E_μ + ((d - 3) / 2) · 1 + S_μ) - (1 / 2) X_i`. -/
def dynA : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ) +
    dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) -
    ((2 : ℂ)⁻¹) • coordOp d i

/-- Definitional expansion of `dynA`. -/
theorem dynA_def : dynA μ i =
    -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ) +
      dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) -
      ((2 : ℂ)⁻¹) • coordOp d i := by rfl

/-- Right-Dunkl-ordered form
`A_i = -(1 / 2) X_i Δ_μ + (E_μ + ((d - 1) / 2) · 1 + S_μ) D_i - (1 / 2) X_i`. -/
theorem dynA_eq_right_dunklOp : dynA μ i =
    -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ) +
      (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * dunklOp μ i -
      ((2 : ℂ)⁻¹) • coordOp d i := by
  have hd : ((d : ℂ) - 3) / 2 + 1 = ((d : ℂ) - 1) / 2 := by ring
  rw [dynA_def, dunklOp_mul_dunklEuler_add_reflSum, hd]

/-- Noncompact dynamical boost vector generator
`M_i = -(1 / 2) X_i Δ_μ + D_i (E_μ + ((d - 3) / 2) · 1 + S_μ) + (1 / 2) X_i`. -/
def dynM : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ) +
    dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) +
    ((2 : ℂ)⁻¹) • coordOp d i

/-- Definitional expansion of `dynM`. -/
theorem dynM_def : dynM μ i =
    -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ) +
      dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) +
      ((2 : ℂ)⁻¹) • coordOp d i := by rfl

/-- Right-Dunkl-ordered form
`M_i = -(1 / 2) X_i Δ_μ + (E_μ + ((d - 1) / 2) · 1 + S_μ) D_i + (1 / 2) X_i`. -/
theorem dynM_eq_right_dunklOp : dynM μ i =
    -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ) +
      (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * dunklOp μ i +
      ((2 : ℂ)⁻¹) • coordOp d i := by
  have hd : ((d : ℂ) - 3) / 2 + 1 = ((d : ℂ) - 1) / 2 := by ring
  rw [dynM_def, dunklOp_mul_dunklEuler_add_reflSum, hd]

/-- Difference identity `M_i - A_i = X_i` recovering the coordinate multiplier. -/
theorem dynM_sub_dynA : dynM μ i - dynA μ i = coordOp d i := by
  have h1 : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  have hlin : ∀ P Q : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
      (P + Q) - (P - Q) = Q + Q := by
    intro P Q; abel
  rw [dynM_def, dynA_def, hlin, ← add_smul, h1, one_smul]

/-- Sum identity `A_i + M_i = -X_i Δ_μ + 2 D_i (E_μ + ((d - 3) / 2) · 1 + S_μ)`. -/
theorem dynA_add_dynM : dynA μ i + dynM μ i =
    -(coordOp d i * dunklLaplacian μ) +
      (2 : ℂ) • (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)) := by
  have h1 : -((2 : ℂ)⁻¹) + -((2 : ℂ)⁻¹) = -1 := by norm_num
  have hlin : ∀ A B C : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
      (A + B - C) + (A + B + C) = (A + A) + (B + B) := by intro A B C; abel
  rw [dynA_def, dynM_def, hlin, ← add_smul, h1, neg_one_smul, ← two_smul ℂ]

end DynamicalVectorDefs

section DynGamma

variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (i : Fin d)

/-- Momentum-radial dynamical vector generator `Γ_i = -i r D_i` (`d ≥ 1`). -/
def dynGamma : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  (-Complex.I) • (radialOp d * dunklOp μ i)

/-- Definitional expansion `Γ_i = -i r D_i` of `dynGamma`. -/
theorem dynGamma_def : dynGamma μ i = (-Complex.I) • (radialOp d * dunklOp μ i) := by rfl

end DynGamma

section DeformedMetric

variable {d : ℕ} (μ : Fin d → ℝ)

/-- Diagonal entries `g_{aa}` of the reflection-deformed `𝔰𝔬(d + 1, 2)` metric tensor in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)`: `1 + 2 μ_a R_a` for `a < d`, `1` for `a = d`,
and `-1` for `a ∈ {d + 1, d + 2}`. -/
def deformedMetricDiag (a : Fin (d + 3)) : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  if ha : a.1 < d then 1 + (2 * (μ ⟨a.1, ha⟩ : ℂ)) • reflOp d ⟨a.1, ha⟩
  else if a.1 = d then 1
  else -1

/-- Definitional expansion of `deformedMetricDiag`. -/
theorem deformedMetricDiag_def (a : Fin (d + 3)) :
    deformedMetricDiag μ a =
      if ha : a.1 < d then 1 + (2 * (μ ⟨a.1, ha⟩ : ℂ)) • reflOp d ⟨a.1, ha⟩
      else if a.1 = d then 1
      else -1 := by rfl

/-- Spatial diagonal entry `g_{aa} = 1 + 2 μ_a R_a` when `a.1 < d`. -/
theorem deformedMetricDiag_of_lt (a : Fin (d + 3)) (ha : a.1 < d) :
    deformedMetricDiag μ a = 1 + (2 * (μ ⟨a.1, ha⟩ : ℂ)) • reflOp d ⟨a.1, ha⟩ := by
  simp [deformedMetricDiag_def, ha]

@[simp]
theorem deformedMetricDiag_castAdd (i : Fin d) :
    deformedMetricDiag μ (Fin.castAdd 3 i) = 1 + (2 * (μ i : ℂ)) • reflOp d i := by
  simp [deformedMetricDiag_def]

/-- Compact extra-coordinate diagonal entry `g_{d, d} = 1` (paper index `d + 1`). -/
@[simp]
theorem deformedMetricDiag_d : deformedMetricDiag μ (Fin.natAdd d 0) = 1 := by
  simp [deformedMetricDiag_def]

/-- First timelike diagonal entry `g_{d+1, d+1} = -1` (paper index `d + 2`). -/
@[simp]
theorem deformedMetricDiag_dAddOne : deformedMetricDiag μ (Fin.natAdd d 1) = -1 := by
  simp [deformedMetricDiag_def]

/-- Second timelike diagonal entry `g_{d+2, d+2} = -1` (paper index `d + 3`). -/
@[simp]
theorem deformedMetricDiag_dAddTwo : deformedMetricDiag μ (Fin.natAdd d 2) = -1 := by
  simp [deformedMetricDiag_def]

@[simp]
theorem deformedMetricDiag_zero_param (a : Fin (d + 3)) :
    deformedMetricDiag (0 : Fin d → ℝ) a = if a.1 < d + 1 then 1 else -1 := by
  rw [deformedMetricDiag_def]
  split_ifs with ha h1 h2 h3
  · simp
  · omega
  · rfl
  · omega
  · omega
  · rfl

/-- Reflection-deformed `(d + 3) × (d + 3)` diagonal metric tensor
`g_{ab} = diag(1 + 2 μ_1 R_1, …, 1 + 2 μ_d R_d, 1, -1, -1)` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)`. -/
def deformedMetric (a b : Fin (d + 3)) : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  if a = b then deformedMetricDiag μ a else 0

/-- Definitional expansion of `deformedMetric`. -/
theorem deformedMetric_def (a b : Fin (d + 3)) :
    deformedMetric μ a b = if a = b then deformedMetricDiag μ a else 0 := by rfl

@[simp]
theorem deformedMetric_self (a : Fin (d + 3)) :
    deformedMetric μ a a = deformedMetricDiag μ a := by
  simp [deformedMetric_def]

/-- Off-diagonal entries `g_{ab}` (`a ≠ b`) vanish. -/
theorem deformedMetric_of_ne {a b : Fin (d + 3)} (h : a ≠ b) :
    deformedMetric μ a b = 0 := by
  simp [deformedMetric_def, h]

/-- Symmetry `g_{ab} = g_{ba}` of `deformedMetric`. -/
theorem deformedMetric_comm (a b : Fin (d + 3)) :
    deformedMetric μ a b = deformedMetric μ b a := by
  by_cases h : a = b
  · subst h; rfl
  · rw [deformedMetric_of_ne μ h, deformedMetric_of_ne μ (Ne.symm h)]

/-- At `μ = 0`, `deformedMetric` reduces to the flat `𝔰𝔬(d + 1, 2)` metric
`diag(1, …, 1, -1, -1)`. -/
theorem deformedMetric_zero_param (a b : Fin (d + 3)) :
    deformedMetric (0 : Fin d → ℝ) a b =
      if a = b then (if a.1 < d + 1 then 1 else -1) else 0 := by
  rw [deformedMetric_def, deformedMetricDiag_zero_param]

end DeformedMetric

section DynGen

/-- Four-way case split on `Fin (d + 3)` into spatial indices `Fin.castAdd 3 i` (`i : Fin d`) and
the three auxiliary indices `Fin.natAdd d 0`, `Fin.natAdd d 1`, `Fin.natAdd d 2`. -/
theorem fin_add_three_cases {d : ℕ} {P : Fin (d + 3) → Prop}
    (h_spatial : ∀ i : Fin d, P (Fin.castAdd 3 i))
    (h0 : P (Fin.natAdd d 0)) (h1 : P (Fin.natAdd d 1)) (h2 : P (Fin.natAdd d 2))
    (a : Fin (d + 3)) : P a := by
  by_cases ha : a.1 < d
  · convert h_spatial ⟨a.1, ha⟩; rfl
  · by_cases hd0 : a.1 = d
    · convert h0; ext; simpa using hd0
    · by_cases hd1 : a.1 = d + 1
      · convert h1; ext; simpa using hd1
      · convert h2; ext; simp; omega

variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ)

/-- Unified `(d + 3) × (d + 3)` skew-symmetric generator matrix `L_{ab}` of the reflection-deformed
`𝔰𝔬(d + 1, 2)` dynamical algebra in `Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` (`d ≥ 1`),
assembling `J_{ij}`, `A_i`, `M_i`, `Γ_i`, `T_μ`, `Γ_{d+1}`, and `Γ_0`. -/
def dynGen (a b : Fin (d + 3)) : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  if ha : a.1 < d then
    if hb : b.1 < d then dunklAngular μ ⟨a.1, ha⟩ ⟨b.1, hb⟩
    else if b.1 = d then dynA μ ⟨a.1, ha⟩
    else if b.1 = d + 1 then dynM μ ⟨a.1, ha⟩
    else dynGamma μ ⟨a.1, ha⟩
  else if a.1 = d then
    if hb : b.1 < d then -dynA μ ⟨b.1, hb⟩
    else if b.1 = d then 0
    else if b.1 = d + 1 then radialDilation μ
    else radialGammaLast μ
  else if a.1 = d + 1 then
    if hb : b.1 < d then -dynM μ ⟨b.1, hb⟩
    else if b.1 = d then -radialDilation μ
    else if b.1 = d + 1 then 0
    else radialGammaZero μ
  else
    if hb : b.1 < d then -dynGamma μ ⟨b.1, hb⟩
    else if b.1 = d then -radialGammaLast μ
    else if b.1 = d + 1 then -radialGammaZero μ
    else 0

/-- Definitional expansion of `dynGen`. -/
theorem dynGen_def (a b : Fin (d + 3)) :
    dynGen μ a b =
      if ha : a.1 < d then
        if hb : b.1 < d then dunklAngular μ ⟨a.1, ha⟩ ⟨b.1, hb⟩
        else if b.1 = d then dynA μ ⟨a.1, ha⟩
        else if b.1 = d + 1 then dynM μ ⟨a.1, ha⟩
        else dynGamma μ ⟨a.1, ha⟩
      else if a.1 = d then
        if hb : b.1 < d then -dynA μ ⟨b.1, hb⟩
        else if b.1 = d then 0
        else if b.1 = d + 1 then radialDilation μ
        else radialGammaLast μ
      else if a.1 = d + 1 then
        if hb : b.1 < d then -dynM μ ⟨b.1, hb⟩
        else if b.1 = d then -radialDilation μ
        else if b.1 = d + 1 then 0
        else radialGammaZero μ
      else
        if hb : b.1 < d then -dynGamma μ ⟨b.1, hb⟩
        else if b.1 = d then -radialGammaLast μ
        else if b.1 = d + 1 then -radialGammaZero μ
        else 0 := by rfl

@[simp]
theorem dynGen_castAdd_castAdd (i j : Fin d) :
    dynGen μ (Fin.castAdd 3 i) (Fin.castAdd 3 j) = dunklAngular μ i j := by
  simp [dynGen_def]

@[simp]
theorem dynGen_castAdd_natAdd_zero (i : Fin d) :
    dynGen μ (Fin.castAdd 3 i) (Fin.natAdd d 0) = dynA μ i := by
  simp [dynGen_def]

@[simp]
theorem dynGen_castAdd_natAdd_one (i : Fin d) :
    dynGen μ (Fin.castAdd 3 i) (Fin.natAdd d 1) = dynM μ i := by
  simp [dynGen_def]

@[simp]
theorem dynGen_castAdd_natAdd_two (i : Fin d) :
    dynGen μ (Fin.castAdd 3 i) (Fin.natAdd d 2) = dynGamma μ i := by
  simp [dynGen_def]

@[simp]
theorem dynGen_natAdd_zero_castAdd (j : Fin d) :
    dynGen μ (Fin.natAdd d 0) (Fin.castAdd 3 j) = -dynA μ j := by
  simp [dynGen_def]

@[simp]
theorem dynGen_natAdd_one_castAdd (j : Fin d) :
    dynGen μ (Fin.natAdd d 1) (Fin.castAdd 3 j) = -dynM μ j := by
  simp [dynGen_def]

@[simp]
theorem dynGen_natAdd_two_castAdd (j : Fin d) :
    dynGen μ (Fin.natAdd d 2) (Fin.castAdd 3 j) = -dynGamma μ j := by
  simp [dynGen_def]

@[simp]
theorem dynGen_natAdd_zero_one :
    dynGen μ (Fin.natAdd d 0) (Fin.natAdd d 1) = radialDilation μ := by
  simp [dynGen_def]

@[simp]
theorem dynGen_natAdd_zero_two :
    dynGen μ (Fin.natAdd d 0) (Fin.natAdd d 2) = radialGammaLast μ := by
  simp [dynGen_def]

@[simp]
theorem dynGen_natAdd_one_two :
    dynGen μ (Fin.natAdd d 1) (Fin.natAdd d 2) = radialGammaZero μ := by
  simp [dynGen_def]

@[simp]
theorem dynGen_natAdd_one_zero :
    dynGen μ (Fin.natAdd d 1) (Fin.natAdd d 0) = -radialDilation μ := by
  simp [dynGen_def]

@[simp]
theorem dynGen_natAdd_two_zero :
    dynGen μ (Fin.natAdd d 2) (Fin.natAdd d 0) = -radialGammaLast μ := by
  simp [dynGen_def]

@[simp]
theorem dynGen_natAdd_two_one :
    dynGen μ (Fin.natAdd d 2) (Fin.natAdd d 1) = -radialGammaZero μ := by
  simp [dynGen_def]

@[simp]
theorem dynGen_self (a : Fin (d + 3)) : dynGen μ a a = 0 := by
  refine fin_add_three_cases (P := fun x ↦ dynGen μ x x = 0)
    (fun i ↦ ?_) (by simp [dynGen_def]) (by simp [dynGen_def]) (by simp [dynGen_def]) a
  rw [dynGen_castAdd_castAdd, dunklAngular_self]

/-- Skew-symmetry `L_{ab} = -L_{ba}` of `dynGen`. -/
theorem dynGen_swap (a b : Fin (d + 3)) : dynGen μ a b = -dynGen μ b a := by
  refine fin_add_three_cases (P := fun x ↦ dynGen μ x b = -dynGen μ b x)
    (fun i ↦ ?_) ?_ ?_ ?_ a
  · refine fin_add_three_cases (P := fun y ↦
        dynGen μ (Fin.castAdd 3 i) y = -dynGen μ y (Fin.castAdd 3 i))
      (fun j ↦ ?_) (by simp) (by simp) (by simp) b
    rw [dynGen_castAdd_castAdd, dynGen_castAdd_castAdd, dunklAngular_swap]
  · refine fin_add_three_cases (P := fun y ↦
        dynGen μ (Fin.natAdd d 0) y = -dynGen μ y (Fin.natAdd d 0))
      (fun _ ↦ by simp) (by simp) (by simp) (by simp) b
  · refine fin_add_three_cases (P := fun y ↦
        dynGen μ (Fin.natAdd d 1) y = -dynGen μ y (Fin.natAdd d 1))
      (fun _ ↦ by simp) (by simp) (by simp) (by simp) b
  · refine fin_add_three_cases (P := fun y ↦
        dynGen μ (Fin.natAdd d 2) y = -dynGen μ y (Fin.natAdd d 2))
      (fun _ ↦ by simp) (by simp) (by simp) (by simp) b

end DynGen

/-! ### Section 4: Sturm Representation Operators -/

section SturmInvarianceDefs

/-- Decomposition `K = ((1 - 2 E) / 2) Γ_0 + ((1 + 2 E) / 2) Γ_{d+1}` of the Sturm operator as a
linear combination of the radial `𝔰𝔬(2, 1)` generators (`d ≥ 1`). -/
theorem sturmOperator_eq_linear_comb {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (E : ℝ) :
    sturmOperator μ E =
      ((2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ)) • radialGammaZero μ +
        ((2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ)) • radialGammaLast μ := by
  have hlin : ∀ X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
      ((2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ)) • (((2 : ℂ)⁻¹) • (-X + Y)) +
        ((2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ)) • (((2 : ℂ)⁻¹) • (-X - Y)) =
      -((2 : ℂ)⁻¹) • X - (E : ℂ) • Y := fun X Y ↦ by
    have hc1 : (2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹ +
        (2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by push_cast; ring
    have hc2 : (2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹ -
        (2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹ = -(E : ℂ) := by push_cast; ring
    rw [smul_smul, smul_smul, smul_add, smul_sub, smul_neg, smul_neg]
    calc -(((2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹) • X) +
          ((2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹) • Y +
          (-(((2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹) • X) -
            ((2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹) • Y)
        = -((((2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹) +
              ((2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹)) • X) +
            ((((2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹) -
              ((2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ) * (2 : ℂ)⁻¹)) • Y) := by
          rw [add_smul, sub_smul]; abel
      _ = -((2 : ℂ)⁻¹) • X - (E : ℂ) • Y := by
          rw [hc1, hc2, neg_smul, neg_smul, sub_eq_add_neg]
  rw [sturmOperator_def, radialGammaZero_def, radialGammaLast_def, mul_add, mul_sub, mul_neg,
    mul_one, hlin]

variable {d : ℕ} (μ : Fin d → ℝ) (E : ℝ)

/-- Sturm-representation invariance vector component
`B_i = (1 / 2) ((1 - 2 E) A_i + (1 + 2 E) M_i)`. -/
def sturmB (i : Fin d) : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ((2 : ℂ)⁻¹) • (((1 - 2 * E : ℝ) : ℂ) • dynA μ i + ((1 + 2 * E : ℝ) : ℂ) • dynM μ i)

/-- Definitional expansion of `sturmB`. -/
theorem sturmB_def (i : Fin d) : sturmB μ E i =
    ((2 : ℂ)⁻¹) • (((1 - 2 * E : ℝ) : ℂ) • dynA μ i + ((1 + 2 * E : ℝ) : ℂ) • dynM μ i) := by
  rfl

/-- Repaired left-Dunkl coordinate expansion
`B_i = (1 / 2) (-X_i Δ_μ + 2 D_i (E_μ + ((d - 3) / 2) · 1 + S_μ) + 2 E X_i)`. -/
theorem sturmB_eq_left_dunklOp (i : Fin d) : sturmB μ E i =
    ((2 : ℂ)⁻¹) • (-(coordOp d i * dunklLaplacian μ) +
      (2 : ℂ) • (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)) +
      (2 * (E : ℂ)) • coordOp d i) := by
  have hcomb : ∀ P Q : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
      ((1 - 2 * E : ℝ) : ℂ) • (P - Q) + ((1 + 2 * E : ℝ) : ℂ) • (P + Q) =
        (2 : ℂ) • P + (4 * (E : ℂ)) • Q := fun P Q ↦ by
    have hp : ((1 - 2 * E : ℝ) : ℂ) + ((1 + 2 * E : ℝ) : ℂ) = 2 := by push_cast; ring
    have hq : ((1 + 2 * E : ℝ) : ℂ) - ((1 - 2 * E : ℝ) : ℂ) = 4 * (E : ℂ) := by push_cast; ring
    rw [smul_sub, smul_add]
    calc ((1 - 2 * E : ℝ) : ℂ) • P - ((1 - 2 * E : ℝ) : ℂ) • Q +
          (((1 + 2 * E : ℝ) : ℂ) • P + ((1 + 2 * E : ℝ) : ℂ) • Q)
        = ((((1 - 2 * E : ℝ) : ℂ) + ((1 + 2 * E : ℝ) : ℂ)) • P) +
            ((((1 + 2 * E : ℝ) : ℂ) - ((1 - 2 * E : ℝ) : ℂ)) • Q) := by
          rw [add_smul, sub_smul]; abel
      _ = (2 : ℂ) • P + (4 * (E : ℂ)) • Q := by rw [hp, hq]
  set P : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ) +
      dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)
  set Q : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := ((2 : ℂ)⁻¹) • coordOp d i
  have h2P : (2 : ℂ) • P = -(coordOp d i * dunklLaplacian μ) +
      (2 : ℂ) • (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)) := by
    dsimp only [P]
    have hc : (2 : ℂ) * -((2 : ℂ)⁻¹) = -1 := by norm_num
    rw [smul_add, smul_smul, hc, neg_one_smul]
  have h4Q : (4 * (E : ℂ)) • Q = (2 * (E : ℂ)) • coordOp d i := by
    dsimp only [Q]
    have hc : 4 * (E : ℂ) * (2 : ℂ)⁻¹ = 2 * (E : ℂ) := by ring
    rw [smul_smul, hc]
  rw [sturmB_def, show dynA μ i = P - Q from rfl, show dynM μ i = P + Q from rfl, hcomb, h2P, h4Q]

/-- Repaired right-Dunkl coordinate expansion
`B_i = (1 / 2) (-X_i Δ_μ + 2 (E_μ + ((d - 1) / 2) · 1 + S_μ) D_i + 2 E X_i)`. -/
theorem sturmB_eq_right_dunklOp (i : Fin d) : sturmB μ E i =
    ((2 : ℂ)⁻¹) • (-(coordOp d i * dunklLaplacian μ) +
      (2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * dunklOp μ i) +
      (2 * (E : ℂ)) • coordOp d i) := by
  have hd : ((d : ℂ) - 3) / 2 + 1 = ((d : ℂ) - 1) / 2 := by ring
  rw [sturmB_eq_left_dunklOp, dunklOp_mul_dunklEuler_add_reflSum, hd]

/-- Squared Sturm invariance vector `B² = ∑ i, B_i²` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)`. -/
def sturmBSq : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := ∑ i : Fin d, sturmB μ E i ^ 2

/-- Definitional expansion `B² = ∑ i, B_i²` of `sturmBSq`. -/
theorem sturmBSq_def : sturmBSq μ E = ∑ i : Fin d, sturmB μ E i ^ 2 := by rfl

end SturmInvarianceDefs

/-! ### Section 5: Deformed Laplace-Runge-Lenz Vector Operators -/

section LRLDefs

variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)

/-- Deformed Laplace-Runge-Lenz (LRL) vector component
`Ã_i = -X_i Δ_μ + D_i (E_μ + ((d - 3) / 2) · 1 + S_μ) - α X_i r⁻¹` (`d ≥ 1`). -/
def lrlVector (i : Fin d) : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  -(coordOp d i * dunklLaplacian μ) +
    dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) -
    (α : ℂ) • (coordOp d i * radialInvOp d)

/-- Definitional expansion of `lrlVector`. -/
theorem lrlVector_def (i : Fin d) : lrlVector μ α i =
    -(coordOp d i * dunklLaplacian μ) +
      dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) -
      (α : ℂ) • (coordOp d i * radialInvOp d) := by rfl

/-- Right-Dunkl-ordered form
`Ã_i = -X_i Δ_μ + (E_μ + ((d - 1) / 2) · 1 + S_μ) D_i - α X_i r⁻¹` (`d ≥ 1`). -/
theorem lrlVector_eq_right_dunklOp (i : Fin d) : lrlVector μ α i =
    -(coordOp d i * dunklLaplacian μ) +
      (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) * dunklOp μ i -
      (α : ℂ) • (coordOp d i * radialInvOp d) := by
  have hd : ((d : ℂ) - 3) / 2 + 1 = ((d : ℂ) - 1) / 2 := by ring
  rw [lrlVector_def, dunklOp_mul_dunklEuler_add_reflSum, hd]

/-- Operator link `B_i + X_i (H - E · 1) = Ã_i` connecting the Sturm invariance vector `B_i` and
the deformed LRL vector `Ã_i` unconditionally for every energy parameter `E : ℝ` (`d ≥ 1`). -/
theorem lrlVector_eq_sturmB_add (E : ℝ) (i : Fin d) :
    sturmB μ E i + coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1) = lrlVector μ α i := by
  have hB : sturmB μ E i = -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ) +
      dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ) +
      (E : ℂ) • coordOp d i := by
    have hc : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
    have he : (2 : ℂ)⁻¹ * (2 * (E : ℂ)) = (E : ℂ) := by ring
    rw [sturmB_eq_left_dunklOp, smul_add, smul_add, smul_neg, ← neg_smul, smul_smul, hc, one_smul,
      smul_smul, he]
  have hH : coordOp d i * (coulombHamiltonian μ α - (E : ℂ) • 1) =
      -((2 : ℂ)⁻¹) • (coordOp d i * dunklLaplacian μ) -
        (α : ℂ) • (coordOp d i * radialInvOp d) - (E : ℂ) • coordOp d i := by
    rw [coulombHamiltonian_def, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      mul_one]
  have h1 : -((2 : ℂ)⁻¹) + -((2 : ℂ)⁻¹) = -1 := by norm_num
  rw [hB, hH, lrlVector_def]
  set X : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := coordOp d i * dunklLaplacian μ
  set Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ)
  set Z : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    (α : ℂ) • (coordOp d i * radialInvOp d)
  set W : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := (E : ℂ) • coordOp d i
  calc (-((2 : ℂ)⁻¹) • X + Y + W) + (-((2 : ℂ)⁻¹) • X - Z - W)
      = (-((2 : ℂ)⁻¹) • X + -((2 : ℂ)⁻¹) • X) + Y - Z := by abel
    _ = -X + Y - Z := by rw [← add_smul, h1, neg_one_smul]

/-- Squared deformed LRL vector `ò = ∑ i, Ã_i²` in
`Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` (`d ≥ 1`). -/
def lrlVectorSq : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ∑ i : Fin d, lrlVector μ α i ^ 2

/-- Definitional expansion `ò = ∑ i, Ã_i²` of `lrlVectorSq`. -/
theorem lrlVectorSq_def : lrlVectorSq μ α = ∑ i : Fin d, lrlVector μ α i ^ 2 := by rfl

end LRLDefs

end Papers.arxiv_2410_07862
