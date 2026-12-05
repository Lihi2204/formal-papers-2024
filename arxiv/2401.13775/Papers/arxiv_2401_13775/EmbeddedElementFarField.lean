module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl F. Warnick, Frederic Broyde, Lukas
   Jelinek, Miloslav Capek, Evelyne Clavelier, "Generalized Friis Transmission Formula Using
   Active Antenna Available Power and Unnamed Power Gain", arXiv:2401.13775 (v1),
   https://arxiv.org/abs/2401.13775, DOI: https://doi.org/10.1109/TAP.2024.3427400. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.13775/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2401_13775.MatrixRayleigh

/-!
# Embedded Element Patterns and Reduction to the Classical Friis Equation

Far-field embedded element pattern (EEP) formulation for multiport antenna arrays and reduction
of the active antenna unnamed power gain to the classical Friis transmission formula, formalized
under standard Lean axioms:

1. **Far-field transfer impedance (`farFieldImpedance`)**: EEP representation of the mutual
   transfer matrix `Z₂₁` between two arrays with 3D complex electric field phasors (`Fin 3 → ℂ`),
   transpose reciprocity `farFieldImpedance_transpose`, and its scalar prefactor norm identity.
2. **Radiated array field (`radiatedArrayField`)**: total radiated electric field of an array
   excited by port currents `i`, and the bilinear pairing identity
   `dotProduct_farFieldImpedance_mulVec`.
3. **Polarization efficiency (`polarizationEfficiency`)**: normalization
   `|E₁ · E₂|² / (‖E₁‖² ‖E₂‖²)`, symmetry, bounds `[0, 1]`, and attainment of `1` under
   conjugate-proportional polarization matching `E₁ = c • star E₂`.
4. **Power density, antenna gain, and Friis reduction (`farFieldPowerDensity`, `antennaGain`,
   `farFieldActiveUnnamedPowerGain`)**: factorization of the active antenna unnamed power gain
   into the product of transmitting and receiving array gains, polarization efficiency, and
   inverse free-space path loss `(λ / (4 π r))²`, plus link-direction array gain invariance.

## Main declarations

- `Papers.«arxiv-2401.13775».farFieldImpedance`,
  `Papers.«arxiv-2401.13775».farFieldImpedance_transpose`
- `Papers.«arxiv-2401.13775».radiatedArrayField`,
  `Papers.«arxiv-2401.13775».dotProduct_farFieldImpedance_mulVec`
- `Papers.«arxiv-2401.13775».polarizationEfficiency`,
  `Papers.«arxiv-2401.13775».polarizationEfficiency_le_one`,
  `Papers.«arxiv-2401.13775».polarizationEfficiency_eq_one_of_smul_star`
- `Papers.«arxiv-2401.13775».farFieldPowerDensity`, `Papers.«arxiv-2401.13775».antennaGain`,
  `Papers.«arxiv-2401.13775».farFieldActiveUnnamedPowerGain`
- `Papers.«arxiv-2401.13775».farFieldActiveUnnamedPowerGain_eq_fieldDotSq`,
  `Papers.«arxiv-2401.13775».farFieldActiveUnnamedPowerGain_eq_pol`,
  `Papers.«arxiv-2401.13775».farFieldActiveUnnamedPowerGain_eq_friis`,
  `Papers.«arxiv-2401.13775».antennaGain_eq_of_smul_star`
-/

public section

namespace Papers.arxiv_2401_13775

open scoped Matrix ComplexOrder

section FarFieldImpedance

variable {n₁ n₂ : Type*}

/-- Far-field approximation of the transfer impedance matrix `Z₂₁` in terms of the embedded
element patterns `E₁ : n₁ → Fin 3 → ℂ` and `E₂ : n₂ → Fin 3 → ℂ`, wavelength `wavelength`,
separation `r`, wavenumber `k`, free-space wave impedance `η`, and reference excitation `I₀`. -/
noncomputable def farFieldImpedance (wavelength r k η : ℝ) (I₀ : ℂ)
    (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) : Matrix n₂ n₁ ℂ :=
  Matrix.of fun m n ↦
    ((2 : ℂ) * Complex.I * (wavelength : ℂ) * (r : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
      ((η : ℂ) * (Complex.normSq I₀ : ℂ))) * (E₂ m ⬝ᵥ E₁ n)

/-- Unfolding lemma for `farFieldImpedance`. -/
theorem farFieldImpedance_def (wavelength r k η : ℝ) (I₀ : ℂ)
    (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) :
    farFieldImpedance wavelength r k η I₀ E₁ E₂ =
      Matrix.of fun m n ↦
        ((2 : ℂ) * Complex.I * (wavelength : ℂ) * (r : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
          ((η : ℂ) * (Complex.normSq I₀ : ℂ))) * (E₂ m ⬝ᵥ E₁ n) := by rfl

@[simp]
theorem farFieldImpedance_apply (wavelength r k η : ℝ) (I₀ : ℂ)
    (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) (m : n₂) (n : n₁) :
    farFieldImpedance wavelength r k η I₀ E₁ E₂ m n =
      ((2 : ℂ) * Complex.I * (wavelength : ℂ) * (r : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
        ((η : ℂ) * (Complex.normSq I₀ : ℂ))) * (E₂ m ⬝ᵥ E₁ n) := by rfl

/-- Reciprocity of the far-field transfer impedance matrix: `(Z₂₁)ᵀ = Z₁₂`. -/
theorem farFieldImpedance_transpose (wavelength r k η : ℝ) (I₀ : ℂ)
    (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) :
    (farFieldImpedance wavelength r k η I₀ E₁ E₂)ᵀ =
      farFieldImpedance wavelength r k η I₀ E₂ E₁ := by
  ext m n
  simp [Matrix.transpose_apply, dotProduct_comm]

/-- Self-transfer far-field impedance matrix for a single array is complex symmetric. -/
theorem isSymm_farFieldImpedance_self {n : Type*} (wavelength r k η : ℝ) (I₀ : ℂ)
    (E : n → Fin 3 → ℂ) :
    (farFieldImpedance wavelength r k η I₀ E E).IsSymm :=
  farFieldImpedance_transpose wavelength r k η I₀ E E

/-- Squared modulus of the far-field transfer impedance scalar prefactor. -/
theorem normSq_farFieldPrefactor (wavelength r k η : ℝ) (I₀ : ℂ) :
    Complex.normSq ((2 : ℂ) * Complex.I * (wavelength : ℂ) * (r : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
      ((η : ℂ) * (Complex.normSq I₀ : ℂ))) =
      4 * wavelength ^ 2 * r ^ 2 / (η ^ 2 * (Complex.normSq I₀) ^ 2) := by
  have hexp_arg : Complex.I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hexp_norm : Complex.normSq (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))) = 1 := by
    rw [hexp_arg, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_mul, hexp_norm, Complex.normSq_mul]
  simp only [Complex.normSq_ofNat, Complex.normSq_I, Complex.normSq_ofReal]
  ring

/-- Simplified prefactor squared modulus under unit reference excitation `|I₀|² = 1`. -/
theorem normSq_farFieldPrefactor_of_normSq_eq_one (wavelength r k η : ℝ) {I₀ : ℂ}
    (hI₀ : Complex.normSq I₀ = 1) :
    Complex.normSq ((2 : ℂ) * Complex.I * (wavelength : ℂ) * (r : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
      ((η : ℂ) * (Complex.normSq I₀ : ℂ))) =
      4 * wavelength ^ 2 * r ^ 2 / η ^ 2 := by
  rw [normSq_farFieldPrefactor, hI₀]
  ring

end FarFieldImpedance

section RadiatedArrayField

variable {n n₁ n₂ : Type*} [Fintype n] [Fintype n₁] [Fintype n₂]

/-- Total far-field electric field vector radiated by an array with embedded element patterns
`E : n → Fin 3 → ℂ` and port excitation currents `i : n → ℂ`. -/
def radiatedArrayField (E : n → Fin 3 → ℂ) (i : n → ℂ) : Fin 3 → ℂ :=
  fun c ↦ ∑ idx, i idx * E idx c

/-- Unfolding lemma for `radiatedArrayField`. -/
theorem radiatedArrayField_def (E : n → Fin 3 → ℂ) (i : n → ℂ) :
    radiatedArrayField E i = fun c ↦ ∑ idx, i idx * E idx c := by rfl

@[simp]
theorem radiatedArrayField_apply (E : n → Fin 3 → ℂ) (i : n → ℂ) (c : Fin 3) :
    radiatedArrayField E i c = ∑ idx, i idx * E idx c := by rfl

@[simp]
theorem radiatedArrayField_zero (E : n → Fin 3 → ℂ) :
    radiatedArrayField E 0 = 0 := by
  ext c
  simp [radiatedArrayField_apply]

@[simp]
theorem radiatedArrayField_smul (E : n → Fin 3 → ℂ) (c : ℂ) (i : n → ℂ) :
    radiatedArrayField E (c • i) = c • radiatedArrayField E i := by
  ext comp
  simp [radiatedArrayField_apply, mul_assoc, Finset.mul_sum]

/-- Linearity of `radiatedArrayField` under addition of port excitation currents. -/
theorem radiatedArrayField_add (E : n → Fin 3 → ℂ) (i j : n → ℂ) :
    radiatedArrayField E (i + j) = radiatedArrayField E i + radiatedArrayField E j := by
  ext comp
  simp [radiatedArrayField_apply, add_mul, Finset.sum_add_distrib]

/-- Negation of port currents negates the radiated array field. -/
theorem radiatedArrayField_neg (E : n → Fin 3 → ℂ) (i : n → ℂ) :
    radiatedArrayField E (-i) = -radiatedArrayField E i := by
  ext comp
  simp [radiatedArrayField_apply, Finset.sum_neg_distrib]

/-- Bilinear pairing identity relating `i₂ᵀ Z₂₁ i₁` to the unconjugated dot product
`E₁ · E₂` of the total radiated array fields. -/
theorem dotProduct_farFieldImpedance_mulVec (wavelength r k η : ℝ) (I₀ : ℂ)
    (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) (i₁ : n₁ → ℂ) (i₂ : n₂ → ℂ) :
    i₂ ⬝ᵥ (farFieldImpedance wavelength r k η I₀ E₁ E₂ *ᵥ i₁) =
      ((2 : ℂ) * Complex.I * (wavelength : ℂ) * (r : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
        ((η : ℂ) * (Complex.normSq I₀ : ℂ))) *
        (radiatedArrayField E₁ i₁ ⬝ᵥ radiatedArrayField E₂ i₂) := by
  set p : ℂ :=
    (2 : ℂ) * Complex.I * (wavelength : ℂ) * (r : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) /
      ((η : ℂ) * (Complex.normSq I₀ : ℂ))
  have hlhs :
      i₂ ⬝ᵥ (farFieldImpedance wavelength r k η I₀ E₁ E₂ *ᵥ i₁) =
        ∑ m : n₂, ∑ l : n₁, ∑ c : Fin 3,
          p * (i₁ l * E₁ l c * (i₂ m * E₂ m c)) := by
    simp only [dotProduct, Matrix.mulVec, farFieldImpedance_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    change i₂ m * (p * (E₂ m c * E₁ l c) * i₁ l) = p * (i₁ l * E₁ l c * (i₂ m * E₂ m c))
    ring
  have hrhs :
      p * (radiatedArrayField E₁ i₁ ⬝ᵥ radiatedArrayField E₂ i₂) =
        ∑ c : Fin 3, ∑ m : n₂, ∑ l : n₁,
          p * (i₁ l * E₁ l c * (i₂ m * E₂ m c)) := by
    simp only [dotProduct, radiatedArrayField_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hlhs, hrhs]
  have hswap :
      (∑ m : n₂, ∑ l : n₁, ∑ c : Fin 3, p * (i₁ l * E₁ l c * (i₂ m * E₂ m c))) =
        ∑ m : n₂, ∑ c : Fin 3, ∑ l : n₁, p * (i₁ l * E₁ l c * (i₂ m * E₂ m c)) :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  rw [hswap, Finset.sum_comm]

end RadiatedArrayField

section PolarizationEfficiency

/-- Polarization efficiency `|E₁ · E₂|² / (‖E₁‖² ‖E₂‖²)` of two complex 3D field vectors. -/
noncomputable def polarizationEfficiency (E₁ E₂ : Fin 3 → ℂ) : ℝ :=
  Complex.normSq (E₁ ⬝ᵥ E₂) / (normSqVec E₁ * normSqVec E₂)

/-- Unfolding lemma for `polarizationEfficiency`. -/
theorem polarizationEfficiency_def (E₁ E₂ : Fin 3 → ℂ) :
    polarizationEfficiency E₁ E₂ =
      Complex.normSq (E₁ ⬝ᵥ E₂) / (normSqVec E₁ * normSqVec E₂) := by rfl

/-- Polarization efficiency is symmetric in its two field arguments. -/
theorem polarizationEfficiency_symm (E₁ E₂ : Fin 3 → ℂ) :
    polarizationEfficiency E₁ E₂ = polarizationEfficiency E₂ E₁ := by
  rw [polarizationEfficiency_def, polarizationEfficiency_def, dotProduct_comm,
    mul_comm (normSqVec E₁)]

/-- Polarization efficiency is nonnegative. -/
theorem polarizationEfficiency_nonneg (E₁ E₂ : Fin 3 → ℂ) :
    0 ≤ polarizationEfficiency E₁ E₂ :=
  div_nonneg (Complex.normSq_nonneg _) (mul_nonneg (normSqVec_nonneg _) (normSqVec_nonneg _))

/-- Polarization efficiency is bounded above by `1` via Cauchy–Schwarz. -/
theorem polarizationEfficiency_le_one (E₁ E₂ : Fin 3 → ℂ) :
    polarizationEfficiency E₁ E₂ ≤ 1 := by
  rw [polarizationEfficiency_def]
  exact div_le_one_of_le₀ (normSq_dotProduct_le_mul_normSqVec E₁ E₂)
    (mul_nonneg (normSqVec_nonneg E₁) (normSqVec_nonneg E₂))

@[simp]
theorem polarizationEfficiency_zero_left (E₂ : Fin 3 → ℂ) :
    polarizationEfficiency 0 E₂ = 0 := by
  simp [polarizationEfficiency_def]

@[simp]
theorem polarizationEfficiency_zero_right (E₁ : Fin 3 → ℂ) :
    polarizationEfficiency E₁ 0 = 0 := by
  simp [polarizationEfficiency_def]

/-- Scaling a nonzero field vector leaves `polarizationEfficiency` invariant. -/
theorem polarizationEfficiency_smul_left {c : ℂ} (hc : c ≠ 0) (E₁ E₂ : Fin 3 → ℂ) :
    polarizationEfficiency (c • E₁) E₂ = polarizationEfficiency E₁ E₂ := by
  have hc2 : Complex.normSq c ≠ 0 := Complex.normSq_eq_zero.not.mpr hc
  rw [polarizationEfficiency_def, polarizationEfficiency_def, smul_dotProduct, smul_eq_mul,
    Complex.normSq_mul, normSqVec_smul, mul_assoc (Complex.normSq c), mul_div_mul_left _ _ hc2]

/-- Scaling the second field vector by a nonzero scalar preserves `polarizationEfficiency`. -/
theorem polarizationEfficiency_smul_right {c : ℂ} (hc : c ≠ 0) (E₁ E₂ : Fin 3 → ℂ) :
    polarizationEfficiency E₁ (c • E₂) = polarizationEfficiency E₁ E₂ := by
  rw [polarizationEfficiency_symm, polarizationEfficiency_smul_left hc,
    polarizationEfficiency_symm]

/-- Unit polarization efficiency holds when the fields are conjugate-proportional
`E₁ = c • star E₂` with `c ≠ 0` and `E₂ ≠ 0`. -/
theorem polarizationEfficiency_eq_one_of_smul_star {c : ℂ} {E₁ E₂ : Fin 3 → ℂ}
    (hc : c ≠ 0) (hE₂ : E₂ ≠ 0) (hE₁ : E₁ = c • star E₂) :
    polarizationEfficiency E₁ E₂ = 1 := by
  rw [hE₁, polarizationEfficiency_smul_left hc, polarizationEfficiency_def,
    normSq_star_dotProduct_self_eq E₂]
  have hnorm : normSqVec E₂ ≠ 0 := (normSqVec_eq_zero_iff E₂).not.mpr hE₂
  have hden : normSqVec (star E₂) * normSqVec E₂ ≠ 0 := by
    rw [normSqVec_star]
    exact mul_ne_zero hnorm hnorm
  exact div_self hden

/-- Unit polarization efficiency for exact conjugate matching `E₁ = star E₂` (`E₂ ≠ 0`). -/
theorem polarizationEfficiency_star_self {E : Fin 3 → ℂ} (hE : E ≠ 0) :
    polarizationEfficiency (star E) E = 1 :=
  polarizationEfficiency_eq_one_of_smul_star one_ne_zero hE (one_smul ℂ (star E)).symm

/-- Factorization of `|E₁ · E₂|²` in terms of `polarizationEfficiency`. -/
theorem normSq_dotProduct_eq_mul_polarizationEfficiency (E₁ E₂ : Fin 3 → ℂ) :
    Complex.normSq (E₁ ⬝ᵥ E₂) =
      normSqVec E₁ * normSqVec E₂ * polarizationEfficiency E₁ E₂ := by
  by_cases hE₁ : E₁ = 0
  · simp [hE₁]
  · by_cases hE₂ : E₂ = 0
    · simp [hE₂]
    · have hden : normSqVec E₁ * normSqVec E₂ ≠ 0 :=
        mul_ne_zero ((normSqVec_eq_zero_iff E₁).not.mpr hE₁)
          ((normSqVec_eq_zero_iff E₂).not.mpr hE₂)
      rw [polarizationEfficiency_def, mul_div_cancel₀ _ hden]

end PolarizationEfficiency

section PowerDensityAndGain

/-- Far-field radiated power density `S = ‖E‖² / (2 η)` for wave impedance `η`. -/
noncomputable def farFieldPowerDensity (η : ℝ) (E : Fin 3 → ℂ) : ℝ :=
  normSqVec E / (2 * η)

/-- Unfolding lemma for `farFieldPowerDensity`. -/
theorem farFieldPowerDensity_def (η : ℝ) (E : Fin 3 → ℂ) :
    farFieldPowerDensity η E = normSqVec E / (2 * η) := by rfl

/-- Nonnegativity of `farFieldPowerDensity` for `0 ≤ η`. -/
theorem farFieldPowerDensity_nonneg {η : ℝ} (hη : 0 ≤ η) (E : Fin 3 → ℂ) :
    0 ≤ farFieldPowerDensity η E :=
  div_nonneg (normSqVec_nonneg E) (mul_nonneg zero_le_two hη)

@[simp]
theorem farFieldPowerDensity_smul (η : ℝ) (c : ℂ) (E : Fin 3 → ℂ) :
    farFieldPowerDensity η (c • E) = Complex.normSq c * farFieldPowerDensity η E := by
  rw [farFieldPowerDensity_def, farFieldPowerDensity_def, normSqVec_smul, mul_div_assoc']

/-- Antenna gain `G = 4 π r² S / P_in` at distance `r` for power density `S` and accepted
input power `P_in`. -/
noncomputable def antennaGain (r S P_in : ℝ) : ℝ :=
  4 * Real.pi * r ^ 2 * S / P_in

/-- Unfolding lemma for `antennaGain`. -/
theorem antennaGain_def (r S P_in : ℝ) :
    antennaGain r S P_in = 4 * Real.pi * r ^ 2 * S / P_in := by rfl

/-- Antenna gain expressed directly in terms of the far-field electric field vector. -/
theorem antennaGain_farFieldPowerDensity {η : ℝ} (hη : η ≠ 0) (r : ℝ) (E : Fin 3 → ℂ)
    (P_in : ℝ) :
    antennaGain r (farFieldPowerDensity η E) P_in =
      4 * Real.pi * r ^ 2 * normSqVec E / (2 * η * P_in) := by
  rw [antennaGain_def, farFieldPowerDensity_def]
  by_cases hP : P_in = 0
  · simp [hP]
  · field_simp [hη, hP]

/-- Nonnegativity of antenna gain when `0 ≤ η` and `0 ≤ P_in`. -/
theorem antennaGain_farFieldPowerDensity_nonneg {η P_in : ℝ} (hη : 0 ≤ η) (hP : 0 ≤ P_in)
    (r : ℝ) (E : Fin 3 → ℂ) :
    0 ≤ antennaGain r (farFieldPowerDensity η E) P_in :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) (sq_nonneg r))
    (farFieldPowerDensity_nonneg hη E)) hP

/-- Scaling port excitation currents by a nonzero complex scalar preserves the normalized
antenna gain. -/
theorem antennaGain_farFieldPowerDensity_smul {n : Type*} [Fintype n] (R : Matrix n n ℂ)
    (r η : ℝ) (E : n → Fin 3 → ℂ) {c : ℂ} (hc : c ≠ 0) (i : n → ℂ) :
    antennaGain r (farFieldPowerDensity η (radiatedArrayField E (c • i)))
        ((1 / 2 : ℝ) * weightedQuadForm R (c • i)) =
      antennaGain r (farFieldPowerDensity η (radiatedArrayField E i))
        ((1 / 2 : ℝ) * weightedQuadForm R i) := by
  have hc2 : Complex.normSq c ≠ 0 := Complex.normSq_eq_zero.not.mpr hc
  rw [radiatedArrayField_smul, farFieldPowerDensity_smul, weightedQuadForm_smul,
    antennaGain_def, antennaGain_def]
  have hnum :
      4 * Real.pi * r ^ 2 *
          (Complex.normSq c * farFieldPowerDensity η (radiatedArrayField E i)) =
        Complex.normSq c *
          (4 * Real.pi * r ^ 2 * farFieldPowerDensity η (radiatedArrayField E i)) := by
    ring
  have hden :
      (1 / 2 : ℝ) * (Complex.normSq c * weightedQuadForm R i) =
        Complex.normSq c * ((1 / 2 : ℝ) * weightedQuadForm R i) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hc2]

end PowerDensityAndGain

section FriisReduction

variable {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Far-field active antenna unnamed power gain `|i₂ᵀ Z₂₁ i₁|² / (4 (i₁ᴴ R₁ i₁) (i₂ᴴ R₂ i₂))`,
where `R₁` and `R₂` represent the real/Hermitian parts of the array input impedances. -/
noncomputable def farFieldActiveUnnamedPowerGain (R₁ : Matrix n₁ n₁ ℂ) (R₂ : Matrix n₂ n₂ ℂ)
    (wavelength r k η : ℝ) (I₀ : ℂ) (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ)
    (i₁ : n₁ → ℂ) (i₂ : n₂ → ℂ) : ℝ :=
  Complex.normSq (i₂ ⬝ᵥ (farFieldImpedance wavelength r k η I₀ E₁ E₂ *ᵥ i₁)) /
    (4 * weightedQuadForm R₁ i₁ * weightedQuadForm R₂ i₂)

/-- Unfolding lemma for `farFieldActiveUnnamedPowerGain`. -/
theorem farFieldActiveUnnamedPowerGain_def (R₁ : Matrix n₁ n₁ ℂ) (R₂ : Matrix n₂ n₂ ℂ)
    (wavelength r k η : ℝ) (I₀ : ℂ) (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ)
    (i₁ : n₁ → ℂ) (i₂ : n₂ → ℂ) :
    farFieldActiveUnnamedPowerGain R₁ R₂ wavelength r k η I₀ E₁ E₂ i₁ i₂ =
      Complex.normSq (i₂ ⬝ᵥ (farFieldImpedance wavelength r k η I₀ E₁ E₂ *ᵥ i₁)) /
        (4 * weightedQuadForm R₁ i₁ * weightedQuadForm R₂ i₂) := by rfl

/-- Nonnegativity of `farFieldActiveUnnamedPowerGain` for positive-definite `R₁`, `R₂`. -/
theorem farFieldActiveUnnamedPowerGain_nonneg {R₁ : Matrix n₁ n₁ ℂ} {R₂ : Matrix n₂ n₂ ℂ}
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (wavelength r k η : ℝ) (I₀ : ℂ)
    (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) (i₁ : n₁ → ℂ) (i₂ : n₂ → ℂ) :
    0 ≤ farFieldActiveUnnamedPowerGain R₁ R₂ wavelength r k η I₀ E₁ E₂ i₁ i₂ :=
  div_nonneg (Complex.normSq_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) (weightedQuadForm_nonneg hR₁ i₁))
      (weightedQuadForm_nonneg hR₂ i₂))

/-- Link-direction symmetry of `farFieldActiveUnnamedPowerGain` under swapping arrays 1 and 2. -/
theorem farFieldActiveUnnamedPowerGain_symm (R₁ : Matrix n₁ n₁ ℂ) (R₂ : Matrix n₂ n₂ ℂ)
    (wavelength r k η : ℝ) (I₀ : ℂ) (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ)
    (i₁ : n₁ → ℂ) (i₂ : n₂ → ℂ) :
    farFieldActiveUnnamedPowerGain R₂ R₁ wavelength r k η I₀ E₂ E₁ i₂ i₁ =
      farFieldActiveUnnamedPowerGain R₁ R₂ wavelength r k η I₀ E₁ E₂ i₁ i₂ := by
  rw [farFieldActiveUnnamedPowerGain_def, farFieldActiveUnnamedPowerGain_def,
    dotProduct_farFieldImpedance_mulVec, dotProduct_farFieldImpedance_mulVec,
    dotProduct_comm (radiatedArrayField E₂ i₂)]
  ring_nf

/-- Far-field active antenna unnamed power gain in terms of the squared dot product of the
total radiated array fields `|E₁ · E₂|²` under unit reference current `|I₀|² = 1`. -/
theorem farFieldActiveUnnamedPowerGain_eq_fieldDotSq (R₁ : Matrix n₁ n₁ ℂ) (R₂ : Matrix n₂ n₂ ℂ)
    {wavelength r k η : ℝ} (hη : η ≠ 0) {I₀ : ℂ} (hI₀ : Complex.normSq I₀ = 1)
    (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) {i₁ : n₁ → ℂ} {i₂ : n₂ → ℂ}
    (hR₁ : weightedQuadForm R₁ i₁ ≠ 0) (hR₂ : weightedQuadForm R₂ i₂ ≠ 0) :
    farFieldActiveUnnamedPowerGain R₁ R₂ wavelength r k η I₀ E₁ E₂ i₁ i₂ =
      wavelength ^ 2 * r ^ 2 *
        Complex.normSq (radiatedArrayField E₁ i₁ ⬝ᵥ radiatedArrayField E₂ i₂) /
        (η ^ 2 * weightedQuadForm R₂ i₂ * weightedQuadForm R₁ i₁) := by
  rw [farFieldActiveUnnamedPowerGain_def, dotProduct_farFieldImpedance_mulVec,
    Complex.normSq_mul, normSq_farFieldPrefactor_of_normSq_eq_one wavelength r k η hI₀]
  field_simp [hη, hR₁, hR₂]

/-- Factorization of `farFieldActiveUnnamedPowerGain` with polarization efficiency separated. -/
theorem farFieldActiveUnnamedPowerGain_eq_pol (R₁ : Matrix n₁ n₁ ℂ) (R₂ : Matrix n₂ n₂ ℂ)
    {wavelength r k η : ℝ} (hη : η ≠ 0) {I₀ : ℂ} (hI₀ : Complex.normSq I₀ = 1)
    (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) {i₁ : n₁ → ℂ} {i₂ : n₂ → ℂ}
    (hR₁ : weightedQuadForm R₁ i₁ ≠ 0) (hR₂ : weightedQuadForm R₂ i₂ ≠ 0)
    (hE₁ : radiatedArrayField E₁ i₁ ≠ 0) (hE₂ : radiatedArrayField E₂ i₂ ≠ 0) :
    farFieldActiveUnnamedPowerGain R₁ R₂ wavelength r k η I₀ E₁ E₂ i₁ i₂ =
      wavelength ^ 2 * r ^ 2 * normSqVec (radiatedArrayField E₁ i₁) *
        normSqVec (radiatedArrayField E₂ i₂) *
        polarizationEfficiency (radiatedArrayField E₁ i₁) (radiatedArrayField E₂ i₂) /
        (η ^ 2 * weightedQuadForm R₂ i₂ * weightedQuadForm R₁ i₁) := by
  have _ := hE₁
  have _ := hE₂
  rw [farFieldActiveUnnamedPowerGain_eq_fieldDotSq R₁ R₂ hη hI₀ E₁ E₂ hR₁ hR₂,
    normSq_dotProduct_eq_mul_polarizationEfficiency]
  ring_nf

/-- Intermediate form of the far-field active antenna unnamed power gain in terms of the
radiated power densities `S₁`, `S₂` and input powers `P_in1`, `P_in2`. -/
theorem farFieldActiveUnnamedPowerGain_eq_powerDensity (R₁ : Matrix n₁ n₁ ℂ)
    (R₂ : Matrix n₂ n₂ ℂ) {wavelength r k η : ℝ} (hη : η ≠ 0) {I₀ : ℂ}
    (hI₀ : Complex.normSq I₀ = 1) (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ)
    {i₁ : n₁ → ℂ} {i₂ : n₂ → ℂ} (hR₁ : weightedQuadForm R₁ i₁ ≠ 0)
    (hR₂ : weightedQuadForm R₂ i₂ ≠ 0) (hE₁ : radiatedArrayField E₁ i₁ ≠ 0)
    (hE₂ : radiatedArrayField E₂ i₂ ≠ 0) :
    farFieldActiveUnnamedPowerGain R₁ R₂ wavelength r k η I₀ E₁ E₂ i₁ i₂ =
      wavelength ^ 2 * r ^ 2 *
        (farFieldPowerDensity η (radiatedArrayField E₁ i₁) /
          ((1 / 2 : ℝ) * weightedQuadForm R₁ i₁)) *
        (farFieldPowerDensity η (radiatedArrayField E₂ i₂) /
          ((1 / 2 : ℝ) * weightedQuadForm R₂ i₂)) *
        polarizationEfficiency (radiatedArrayField E₁ i₁) (radiatedArrayField E₂ i₂) := by
  rw [farFieldActiveUnnamedPowerGain_eq_pol R₁ R₂ hη hI₀ E₁ E₂ hR₁ hR₂ hE₁ hE₂,
    farFieldPowerDensity_def, farFieldPowerDensity_def]
  field_simp [hη, hR₁, hR₂]

/-- Reduction of the far-field active antenna unnamed power gain to the classical Friis
transmission formula `G₁ * G₂ * η_pol * (λ / (4 π r))²`. -/
theorem farFieldActiveUnnamedPowerGain_eq_friis (R₁ : Matrix n₁ n₁ ℂ) (R₂ : Matrix n₂ n₂ ℂ)
    {wavelength r k η : ℝ} (hη : η ≠ 0) (hr : r ≠ 0) {I₀ : ℂ} (hI₀ : Complex.normSq I₀ = 1)
    (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) {i₁ : n₁ → ℂ} {i₂ : n₂ → ℂ}
    (hR₁ : weightedQuadForm R₁ i₁ ≠ 0) (hR₂ : weightedQuadForm R₂ i₂ ≠ 0)
    (hE₁ : radiatedArrayField E₁ i₁ ≠ 0) (hE₂ : radiatedArrayField E₂ i₂ ≠ 0) :
    farFieldActiveUnnamedPowerGain R₁ R₂ wavelength r k η I₀ E₁ E₂ i₁ i₂ =
      antennaGain r (farFieldPowerDensity η (radiatedArrayField E₁ i₁))
          ((1 / 2 : ℝ) * weightedQuadForm R₁ i₁) *
        antennaGain r (farFieldPowerDensity η (radiatedArrayField E₂ i₂))
          ((1 / 2 : ℝ) * weightedQuadForm R₂ i₂) *
        polarizationEfficiency (radiatedArrayField E₁ i₁) (radiatedArrayField E₂ i₂) *
        (wavelength / (4 * Real.pi * r)) ^ 2 := by
  rw [farFieldActiveUnnamedPowerGain_eq_pol R₁ R₂ hη hI₀ E₁ E₂ hR₁ hR₂ hE₁ hE₂,
    antennaGain_farFieldPowerDensity hη, antennaGain_farFieldPowerDensity hη]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hη, hr, hpi, hR₁, hR₂]

/-- Classical Friis formula `G₁ * G₂ * (λ / (4 π r))²` in the unit-polarization-efficiency
case `η_pol = 1`. -/
theorem farFieldActiveUnnamedPowerGain_eq_friis_of_pol_eq_one (R₁ : Matrix n₁ n₁ ℂ)
    (R₂ : Matrix n₂ n₂ ℂ) {wavelength r k η : ℝ} (hη : η ≠ 0) (hr : r ≠ 0) {I₀ : ℂ}
    (hI₀ : Complex.normSq I₀ = 1) (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ)
    {i₁ : n₁ → ℂ} {i₂ : n₂ → ℂ} (hR₁ : weightedQuadForm R₁ i₁ ≠ 0)
    (hR₂ : weightedQuadForm R₂ i₂ ≠ 0) (hE₁ : radiatedArrayField E₁ i₁ ≠ 0)
    (hE₂ : radiatedArrayField E₂ i₂ ≠ 0)
    (hpol : polarizationEfficiency (radiatedArrayField E₁ i₁) (radiatedArrayField E₂ i₂) = 1) :
    farFieldActiveUnnamedPowerGain R₁ R₂ wavelength r k η I₀ E₁ E₂ i₁ i₂ =
      antennaGain r (farFieldPowerDensity η (radiatedArrayField E₁ i₁))
          ((1 / 2 : ℝ) * weightedQuadForm R₁ i₁) *
        antennaGain r (farFieldPowerDensity η (radiatedArrayField E₂ i₂))
          ((1 / 2 : ℝ) * weightedQuadForm R₂ i₂) *
        (wavelength / (4 * Real.pi * r)) ^ 2 := by
  rw [farFieldActiveUnnamedPowerGain_eq_friis R₁ R₂ hη hr hI₀ E₁ E₂ hR₁ hR₂ hE₁ hE₂, hpol,
    mul_one]

/-- Classical Friis formula when the radiated fields are polarization matched via
`E_tot,1 = c • star E_tot,2` (`c ≠ 0`). -/
theorem farFieldActiveUnnamedPowerGain_eq_friis_of_smul_star (R₁ : Matrix n₁ n₁ ℂ)
    (R₂ : Matrix n₂ n₂ ℂ) {wavelength r k η : ℝ} (hη : η ≠ 0) (hr : r ≠ 0) {I₀ : ℂ}
    (hI₀ : Complex.normSq I₀ = 1) (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ)
    {i₁ : n₁ → ℂ} {i₂ : n₂ → ℂ} (hR₁ : weightedQuadForm R₁ i₁ ≠ 0)
    (hR₂ : weightedQuadForm R₂ i₂ ≠ 0) (hE₂ : radiatedArrayField E₂ i₂ ≠ 0) {c : ℂ}
    (hc : c ≠ 0) (hmatch : radiatedArrayField E₁ i₁ = c • star (radiatedArrayField E₂ i₂)) :
    farFieldActiveUnnamedPowerGain R₁ R₂ wavelength r k η I₀ E₁ E₂ i₁ i₂ =
      antennaGain r (farFieldPowerDensity η (radiatedArrayField E₁ i₁))
          ((1 / 2 : ℝ) * weightedQuadForm R₁ i₁) *
        antennaGain r (farFieldPowerDensity η (radiatedArrayField E₂ i₂))
          ((1 / 2 : ℝ) * weightedQuadForm R₂ i₂) *
        (wavelength / (4 * Real.pi * r)) ^ 2 := by
  have hE₁ : radiatedArrayField E₁ i₁ ≠ 0 := by
    rw [hmatch]
    intro h0
    apply hE₂
    have hstar0 : star (radiatedArrayField E₂ i₂) = 0 := by
      have := congrArg (fun v ↦ c⁻¹ • v) h0
      simpa [smul_smul, hc] using this
    simpa using congrArg star hstar0
  exact farFieldActiveUnnamedPowerGain_eq_friis_of_pol_eq_one R₁ R₂ hη hr hI₀ E₁ E₂ hR₁ hR₂
    hE₁ hE₂ (polarizationEfficiency_eq_one_of_smul_star hc hE₂ hmatch)

/-- Upper bound `farFieldActiveUnnamedPowerGain ≤ G₁ * G₂ * (λ / (4 π r))²` due to
polarization mismatch (`η_pol ≤ 1`). -/
theorem farFieldActiveUnnamedPowerGain_le_friis (R₁ : Matrix n₁ n₁ ℂ) (R₂ : Matrix n₂ n₂ ℂ)
    {wavelength r k η : ℝ} (hη : 0 < η) (hr : r ≠ 0) {I₀ : ℂ} (hI₀ : Complex.normSq I₀ = 1)
    (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) {i₁ : n₁ → ℂ} {i₂ : n₂ → ℂ}
    (hR₁ : 0 < weightedQuadForm R₁ i₁) (hR₂ : 0 < weightedQuadForm R₂ i₂)
    (hE₁ : radiatedArrayField E₁ i₁ ≠ 0) (hE₂ : radiatedArrayField E₂ i₂ ≠ 0) :
    farFieldActiveUnnamedPowerGain R₁ R₂ wavelength r k η I₀ E₁ E₂ i₁ i₂ ≤
      antennaGain r (farFieldPowerDensity η (radiatedArrayField E₁ i₁))
          ((1 / 2 : ℝ) * weightedQuadForm R₁ i₁) *
        antennaGain r (farFieldPowerDensity η (radiatedArrayField E₂ i₂))
          ((1 / 2 : ℝ) * weightedQuadForm R₂ i₂) *
        (wavelength / (4 * Real.pi * r)) ^ 2 := by
  rw [farFieldActiveUnnamedPowerGain_eq_friis R₁ R₂ hη.ne' hr hI₀ E₁ E₂ hR₁.ne' hR₂.ne' hE₁ hE₂]
  have hG₁ :
      0 ≤ antennaGain r (farFieldPowerDensity η (radiatedArrayField E₁ i₁))
        ((1 / 2 : ℝ) * weightedQuadForm R₁ i₁) :=
    antennaGain_farFieldPowerDensity_nonneg hη.le (by linarith) r _
  have hG₂ :
      0 ≤ antennaGain r (farFieldPowerDensity η (radiatedArrayField E₂ i₂))
        ((1 / 2 : ℝ) * weightedQuadForm R₂ i₂) :=
    antennaGain_farFieldPowerDensity_nonneg hη.le (by linarith) r _
  have hG12 : 0 ≤
      antennaGain r (farFieldPowerDensity η (radiatedArrayField E₁ i₁))
          ((1 / 2 : ℝ) * weightedQuadForm R₁ i₁) *
        antennaGain r (farFieldPowerDensity η (radiatedArrayField E₂ i₂))
          ((1 / 2 : ℝ) * weightedQuadForm R₂ i₂) := mul_nonneg hG₁ hG₂
  have hpol : polarizationEfficiency (radiatedArrayField E₁ i₁) (radiatedArrayField E₂ i₂) ≤ 1 :=
    polarizationEfficiency_le_one _ _
  have hpol_mul :
      antennaGain r (farFieldPowerDensity η (radiatedArrayField E₁ i₁))
          ((1 / 2 : ℝ) * weightedQuadForm R₁ i₁) *
        antennaGain r (farFieldPowerDensity η (radiatedArrayField E₂ i₂))
          ((1 / 2 : ℝ) * weightedQuadForm R₂ i₂) *
        polarizationEfficiency (radiatedArrayField E₁ i₁) (radiatedArrayField E₂ i₂) ≤
      antennaGain r (farFieldPowerDensity η (radiatedArrayField E₁ i₁))
          ((1 / 2 : ℝ) * weightedQuadForm R₁ i₁) *
        antennaGain r (farFieldPowerDensity η (radiatedArrayField E₂ i₂))
          ((1 / 2 : ℝ) * weightedQuadForm R₂ i₂) * 1 :=
    mul_le_mul_of_nonneg_left hpol hG12
  rw [mul_one] at hpol_mul
  exact mul_le_mul_of_nonneg_right hpol_mul (sq_nonneg _)

/-- The real-part quadratic form `weightedQuadForm (ofRealPart Z)` is invariant under complex
conjugation of the argument vector: `(x*)ᴴ Re{Z} x* = xᴴ Re{Z} x`. -/
private theorem weightedQuadForm_ofRealPart_star {n : Type*} [Fintype n] (Z : Matrix n n ℂ)
    (x : n → ℂ) :
    weightedQuadForm (ofRealPart Z) (star x) = weightedQuadForm (ofRealPart Z) x := by
  rw [weightedQuadForm_def, weightedQuadForm_def]
  have hconj : star (star (star x) ⬝ᵥ (ofRealPart Z *ᵥ star x)) =
      star x ⬝ᵥ (ofRealPart Z *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, ofRealPart_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum]
    simp only [Complex.star_def, Complex.conj_ofReal]
  rw [← hconj, Complex.star_def, Complex.conj_re]

/-- For a complex symmetric matrix `Z`, the Hermitian-part quadratic form
`weightedQuadForm (hermitianPart Z)` is invariant under complex conjugation of `x`. -/
theorem weightedQuadForm_hermitianPart_star {n : Type*} [Fintype n] {Z : Matrix n n ℂ}
    (hZ : Z.IsSymm) (x : n → ℂ) :
    weightedQuadForm (hermitianPart Z) (star x) = weightedQuadForm (hermitianPart Z) x := by
  rw [hermitianPart_eq_ofRealPart_of_isSymm hZ]
  exact weightedQuadForm_ofRealPart_star Z x

/-- Array-gain invariance under link direction reversal: when the receive open-circuit beamformer
weights satisfy `w_oc = c • star i` with `c ≠ 0`, the normalized radiation pattern gain formed
from `star (c⁻¹ • w_oc)` equals the transmit array gain for excitation `i`. -/
theorem antennaGain_eq_of_smul_star {n : Type*} [Fintype n] (R : Matrix n n ℂ)
    (r η : ℝ) (E : n → Fin 3 → ℂ) {c : ℂ} (hc : c ≠ 0) (i w_oc : n → ℂ)
    (hw : w_oc = c • star i) :
    antennaGain r (farFieldPowerDensity η (radiatedArrayField E (star (c⁻¹ • w_oc))))
        ((1 / 2 : ℝ) * weightedQuadForm R (star (c⁻¹ • w_oc))) =
      antennaGain r (farFieldPowerDensity η (radiatedArrayField E i))
        ((1 / 2 : ℝ) * weightedQuadForm R i) := by
  have hcur : star (c⁻¹ • w_oc) = i := by
    rw [hw, smul_smul, inv_mul_cancel₀ hc, one_smul, star_star]
  rw [hcur]

/-- Array-gain invariance directly for `star w_oc` when `w_oc = c • star i` (`c ≠ 0`). -/
theorem antennaGain_star_eq_of_smul_star {n : Type*} [Fintype n] (R : Matrix n n ℂ)
    (r η : ℝ) (E : n → Fin 3 → ℂ) {c : ℂ} (hc : c ≠ 0) (i w_oc : n → ℂ)
    (hw : w_oc = c • star i) :
    antennaGain r (farFieldPowerDensity η (radiatedArrayField E (star w_oc)))
        ((1 / 2 : ℝ) * weightedQuadForm R (star w_oc)) =
      antennaGain r (farFieldPowerDensity η (radiatedArrayField E i))
        ((1 / 2 : ℝ) * weightedQuadForm R i) := by
  have hstar : star w_oc = star c • i := by
    rw [hw, star_smul, star_star]
  rw [hstar]
  exact antennaGain_farFieldPowerDensity_smul R r η E (star_ne_zero.mpr hc) i

/-- Equivalence between the receive-beamformed far-field active antenna unnamed power gain (using
`w_oc` in the Hermitian quadratic form `ofRealPart Z₂`) and `farFieldActiveUnnamedPowerGain`
when `w_oc = c • star i₂` with `c ≠ 0`. -/
theorem farFieldActiveUnnamedPowerGain_beamformer_eq (Z₁ : Matrix n₁ n₁ ℂ) (Z₂ : Matrix n₂ n₂ ℂ)
    (wavelength r k η : ℝ) (I₀ : ℂ) (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ)
    (i₁ : n₁ → ℂ) {i₂ w_oc : n₂ → ℂ} {c : ℂ} (hc : c ≠ 0) (hw : w_oc = c • star i₂) :
    Complex.normSq (star w_oc ⬝ᵥ (farFieldImpedance wavelength r k η I₀ E₁ E₂ *ᵥ i₁)) /
        (4 * weightedQuadForm (ofRealPart Z₁) i₁ * weightedQuadForm (ofRealPart Z₂) w_oc) =
      farFieldActiveUnnamedPowerGain (ofRealPart Z₁) (ofRealPart Z₂) wavelength r k η I₀
        E₁ E₂ i₁ i₂ := by
  have hstar : star w_oc = star c • i₂ := by rw [hw, star_smul, star_star]
  have hnum :
      Complex.normSq (star w_oc ⬝ᵥ (farFieldImpedance wavelength r k η I₀ E₁ E₂ *ᵥ i₁)) =
        Complex.normSq c *
          Complex.normSq (i₂ ⬝ᵥ (farFieldImpedance wavelength r k η I₀ E₁ E₂ *ᵥ i₁)) := by
    rw [hstar, smul_dotProduct, smul_eq_mul, Complex.normSq_mul, Complex.star_def,
      Complex.normSq_conj]
  have hden :
      4 * weightedQuadForm (ofRealPart Z₁) i₁ * weightedQuadForm (ofRealPart Z₂) w_oc =
        Complex.normSq c *
          (4 * weightedQuadForm (ofRealPart Z₁) i₁ * weightedQuadForm (ofRealPart Z₂) i₂) := by
    rw [hw, weightedQuadForm_smul, weightedQuadForm_ofRealPart_star Z₂ i₂]
    ring
  have hc2 : Complex.normSq c ≠ 0 := Complex.normSq_eq_zero.not.mpr hc
  rw [farFieldActiveUnnamedPowerGain_def, hnum, hden, mul_div_mul_left _ _ hc2]

/-- Reciprocal Hermitian-part version of `farFieldActiveUnnamedPowerGain_beamformer_eq` when
`Z₁` and `Z₂` are complex symmetric impedance matrices. -/
theorem farFieldActiveUnnamedPowerGain_hermitianPart_beamformer_eq {Z₁ : Matrix n₁ n₁ ℂ}
    {Z₂ : Matrix n₂ n₂ ℂ} (hZ₁ : Z₁.IsSymm) (hZ₂ : Z₂.IsSymm) (wavelength r k η : ℝ)
    (I₀ : ℂ) (E₁ : n₁ → Fin 3 → ℂ) (E₂ : n₂ → Fin 3 → ℂ) (i₁ : n₁ → ℂ)
    {i₂ w_oc : n₂ → ℂ} {c : ℂ} (hc : c ≠ 0) (hw : w_oc = c • star i₂) :
    Complex.normSq (star w_oc ⬝ᵥ (farFieldImpedance wavelength r k η I₀ E₁ E₂ *ᵥ i₁)) /
        (4 * weightedQuadForm (hermitianPart Z₁) i₁ *
          weightedQuadForm (hermitianPart Z₂) w_oc) =
      farFieldActiveUnnamedPowerGain (hermitianPart Z₁) (hermitianPart Z₂) wavelength r k η I₀
        E₁ E₂ i₁ i₂ := by
  rw [hermitianPart_eq_ofRealPart_of_isSymm hZ₁, hermitianPart_eq_ofRealPart_of_isSymm hZ₂]
  exact farFieldActiveUnnamedPowerGain_beamformer_eq Z₁ Z₂ wavelength r k η I₀ E₁ E₂ i₁ hc hw

end FriisReduction

section NonVacuityWitness

/-- Joint satisfiability witness verifying that all hypotheses of
`farFieldActiveUnnamedPowerGain_eq_friis` and `polarizationEfficiency_eq_one_of_smul_star` hold
simultaneously on a concrete 2-port reciprocal array pair. -/
theorem farFieldActiveUnnamedPowerGain_friis_witness :
    let R : Matrix (Fin 2) (Fin 2) ℂ := 1
    let E₁ : Fin 2 → Fin 3 → ℂ := fun m ↦ if m = 0 then ![1, Complex.I, 0] else 0
    let E₂ : Fin 2 → Fin 3 → ℂ := fun m ↦ if m = 0 then ![1, -Complex.I, 0] else 0
    let i₁ : Fin 2 → ℂ := ![1, 0]
    let i₂ : Fin 2 → ℂ := ![1, 0]
    (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ Complex.normSq (1 : ℂ) = 1 ∧
      weightedQuadForm R i₁ ≠ 0 ∧ weightedQuadForm R i₂ ≠ 0 ∧
      radiatedArrayField E₁ i₁ ≠ 0 ∧ radiatedArrayField E₂ i₂ ≠ 0 ∧
      polarizationEfficiency (radiatedArrayField E₁ i₁) (radiatedArrayField E₂ i₂) = 1 ∧
      farFieldActiveUnnamedPowerGain R R 1 1 (2 * Real.pi) 1 (1 : ℂ) E₁ E₂ i₁ i₂ =
        antennaGain 1 (farFieldPowerDensity 1 (radiatedArrayField E₁ i₁))
            ((1 / 2 : ℝ) * weightedQuadForm R i₁) *
          antennaGain 1 (farFieldPowerDensity 1 (radiatedArrayField E₂ i₂))
            ((1 / 2 : ℝ) * weightedQuadForm R i₂) *
          polarizationEfficiency (radiatedArrayField E₁ i₁) (radiatedArrayField E₂ i₂) *
          (1 / (4 * Real.pi * 1)) ^ 2 := by
  dsimp only
  have hQ₁ : weightedQuadForm (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] = 1 := by
    simp [weightedQuadForm_def, dotProduct, Fin.sum_univ_two]
  have hE₁_eq :
      radiatedArrayField (fun m : Fin 2 ↦ if m = 0 then ![1, Complex.I, 0] else 0) ![1, 0] =
        ![1, Complex.I, 0] := by
    ext c
    fin_cases c <;> simp [radiatedArrayField_apply, Fin.sum_univ_two]
  have hE₂_eq :
      radiatedArrayField (fun m : Fin 2 ↦ if m = 0 then ![1, -Complex.I, 0] else 0) ![1, 0] =
        ![1, -Complex.I, 0] := by
    ext c
    fin_cases c <;> simp [radiatedArrayField_apply, Fin.sum_univ_two]
  have hE₁ :
      radiatedArrayField
        (fun m : Fin 2 ↦ if m = 0 then ![1, Complex.I, 0] else 0) ![1, 0] ≠ 0 := by
    rw [hE₁_eq]
    intro h0
    simpa using congrFun h0 0
  have hE₂ :
      radiatedArrayField
        (fun m : Fin 2 ↦ if m = 0 then ![1, -Complex.I, 0] else 0) ![1, 0] ≠ 0 := by
    rw [hE₂_eq]
    intro h0
    simpa using congrFun h0 0
  have hmatch :
      radiatedArrayField (fun m : Fin 2 ↦ if m = 0 then ![1, Complex.I, 0] else 0) ![1, 0] =
        (1 : ℂ) •
          star (radiatedArrayField (fun m : Fin 2 ↦ if m = 0 then ![1, -Complex.I, 0] else 0)
            ![1, 0]) := by
    rw [hE₁_eq, hE₂_eq, one_smul]
    ext c
    fin_cases c <;> simp
  refine ⟨one_ne_zero, one_ne_zero, by simp, ?_, ?_, hE₁, hE₂, ?_, ?_⟩
  · simp [hQ₁]
  · simp [hQ₁]
  · exact polarizationEfficiency_eq_one_of_smul_star one_ne_zero hE₂ hmatch
  · exact farFieldActiveUnnamedPowerGain_eq_friis 1 1 one_ne_zero one_ne_zero (by simp)
      _ _ (by simp [hQ₁]) (by simp [hQ₁]) hE₁ hE₂

end NonVacuityWitness

end Papers.arxiv_2401_13775
