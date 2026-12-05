module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Physically
   Consistent Modeling of Stacked Intelligent Metasurfaces Implemented with Beyond Diagonal
   RIS", arXiv:2402.12602 (v2), https://arxiv.org/abs/2402.12602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.LinearAlgebra.Matrix.RedhefferStar

/-!
# Multiport Network Model for SIM-Aided Communication Systems

This module formalizes Section II and Proposition 1 of Nerini and Clerckx
(`arXiv:2402.12602v2`), modeling a stacked intelligent metasurface (SIM)-aided wireless system
using multiport scattering-parameter network theory.

## Main declarations

- `Papers.arxiv_2402_12602.reflectionCoeffMatrix`: diagonal impedance reflection coefficient
  matrix $\mathbf{\Gamma} = (\mathbf{Z} + Z_0\mathbf{I})^{-1}(\mathbf{Z} - Z_0\mathbf{I})$.
- `Papers.arxiv_2402_12602.sourceWaveVector`: transmitter source wave vector
  $\mathbf{b}_{s,T} = \frac{1}{2}(\mathbf{I} - \mathbf{\Gamma}_T)\mathbf{v}_{s,T}$.
- `Papers.arxiv_2402_12602.IsReciprocalRis`, `Papers.arxiv_2402_12602.IsLosslessBdRis`,
  `Papers.arxiv_2402_12602.IsReciprocalBdRis`: reciprocity and unitarity predicates for
  beyond diagonal RIS (BD-RIS) scattering matrices.
- `Papers.arxiv_2402_12602.diagonalRisScattering`: transmissive lossless diagonal RIS
  (D-RIS) scattering matrix and proofs that it is reciprocal and lossless unitary.
- `Papers.arxiv_2402_12602.SimSystem`: multiport scattering-matrix architecture of an
  $L$-layer $N$-element SIM connecting an $M$-antenna transmitter to a $K$-antenna receiver.
- `Papers.arxiv_2402_12602.cascade_scattering_proposition`: formalization of Proposition 1
  and Appendix wave-elimination equations for cascading two multiport networks.

## Source correspondence

- Section II (equations `(1)`–`(8)`): multiport transmitter, SIM block, and receiver
  scattering equations.
- Section III (equation `(9)` and Proposition 1, equations `(10)`–`(16)`) and Appendix
  (equations `(45)`–`(50)`).
-/

public section

namespace Papers.arxiv_2402_12602

open scoped Matrix

section Terminations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Diagonal reflection coefficient matrix
`Γ = (diag(Z) + Z₀ • 1)⁻¹ * (diag(Z) - Z₀ • 1)` for port impedances `Z` with respect to
reference impedance `Z₀` (equations `(2)` and `(8)`). -/
@[expose] noncomputable def reflectionCoeffMatrix (Z : n → ℂ) (Z₀ : ℂ) : Matrix n n ℂ :=
  (Matrix.diagonal Z + Z₀ • (1 : Matrix n n ℂ))⁻¹ *
    (Matrix.diagonal Z - Z₀ • (1 : Matrix n n ℂ))

/-- Definitional unfolding lemma for `reflectionCoeffMatrix`. -/
theorem reflectionCoeffMatrix_def (Z : n → ℂ) (Z₀ : ℂ) :
    reflectionCoeffMatrix Z Z₀ =
      (Matrix.diagonal Z + Z₀ • (1 : Matrix n n ℂ))⁻¹ *
        (Matrix.diagonal Z - Z₀ • (1 : Matrix n n ℂ)) :=
  rfl

/-- Under non-vanishing `Z i + Z₀ ≠ 0`, `reflectionCoeffMatrix Z Z₀` simplifies to the diagonal
matrix with entries `(Z i - Z₀) / (Z i + Z₀)`. -/
theorem reflectionCoeffMatrix_eq_diagonal {Z : n → ℂ} {Z₀ : ℂ}
    (hZ : ∀ i, Z i + Z₀ ≠ 0) :
    reflectionCoeffMatrix Z Z₀ = Matrix.diagonal (fun i ↦ (Z i - Z₀) / (Z i + Z₀)) := by
  have hsum : Matrix.diagonal Z + Z₀ • (1 : Matrix n n ℂ) =
      Matrix.diagonal (fun i ↦ Z i + Z₀) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hdiff : Matrix.diagonal Z - Z₀ • (1 : Matrix n n ℂ) =
      Matrix.diagonal (fun i ↦ Z i - Z₀) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hunit : IsUnit (Matrix.diagonal (fun i ↦ Z i + Z₀)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hZ i)
  have hdet : IsUnit (Matrix.diagonal (fun i ↦ Z i + Z₀)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [reflectionCoeffMatrix_def, hsum, hdiff]
  apply hunit.mul_left_cancel
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_div_cancel₀ _ (hZ i)]
  · simp [hij]

/-- When every port impedance matches the reference impedance `Z₀` (`2 * Z₀ ≠ 0`), the
reflection coefficient matrix vanishes identically. -/
theorem reflectionCoeffMatrix_eq_zero_of_matched {Z₀ : ℂ} (hZ₀ : 2 * Z₀ ≠ 0) :
    reflectionCoeffMatrix (fun _ : n ↦ Z₀) Z₀ = 0 := by
  have h : ∀ _ : n, Z₀ + Z₀ ≠ 0 := fun _ ↦ by
    have h2 : Z₀ + Z₀ = 2 * Z₀ := by ring
    rwa [h2]
  rw [reflectionCoeffMatrix_eq_diagonal h]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Transmitter source wave vector `b_{s,T} = (1 / 2) • ((1 - Γ_T) *ᵥ v_{s,T})`
(following equation `(2)`). -/
@[expose] noncomputable def sourceWaveVector (ΓT : Matrix n n ℂ) (vsT : n → ℂ) : n → ℂ :=
  ((1 / 2 : ℂ) • (1 - ΓT)) *ᵥ vsT

/-- Definitional unfolding lemma for `sourceWaveVector`. -/
theorem sourceWaveVector_def (ΓT : Matrix n n ℂ) (vsT : n → ℂ) :
    sourceWaveVector ΓT vsT = ((1 / 2 : ℂ) • (1 - ΓT)) *ᵥ vsT :=
  rfl

/-- Under matched source impedance (`Γ_T = 0`), `b_{s,T} = (1 / 2) • v_{s,T}`. -/
@[simp]
theorem sourceWaveVector_zero (vsT : n → ℂ) :
    sourceWaveVector 0 vsT = (1 / 2 : ℂ) • vsT := by
  rw [sourceWaveVector_def, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Transmitter boundary wave relation `a_T = b_{s,T} + Γ_T *ᵥ b_T` (equation `(1)`). -/
def TxBoundaryRelation (ΓT : Matrix n n ℂ) (vsT aT bT : n → ℂ) : Prop :=
  aT = sourceWaveVector ΓT vsT + ΓT *ᵥ bT

@[simp]
theorem txBoundaryRelation_iff (ΓT : Matrix n n ℂ) (vsT aT bT : n → ℂ) :
    TxBoundaryRelation ΓT vsT aT bT ↔ aT = sourceWaveVector ΓT vsT + ΓT *ᵥ bT :=
  Iff.rfl

/-- Receiver boundary wave relation `a_R = Γ_R *ᵥ b_R` (equation `(7)`). -/
def RxBoundaryRelation (ΓR : Matrix n n ℂ) (aR bR : n → ℂ) : Prop :=
  aR = ΓR *ᵥ bR

omit [DecidableEq n] in
@[simp]
theorem rxBoundaryRelation_iff (ΓR : Matrix n n ℂ) (aR bR : n → ℂ) :
    RxBoundaryRelation ΓR aR bR ↔ aR = ΓR *ᵥ bR :=
  Iff.rfl

omit [Fintype n] [DecidableEq n] in
/-- Port voltage vector `v = a + b` formed by incident and reflected waves (equation `(9)`). -/
@[expose] def portVoltage (a b : n → ℂ) : n → ℂ :=
  a + b

omit [Fintype n] [DecidableEq n] in
/-- Definitional unfolding lemma for `portVoltage`. -/
theorem portVoltage_def (a b : n → ℂ) :
    portVoltage a b = a + b :=
  rfl

omit [Fintype n] [DecidableEq n] in
@[simp]
theorem portVoltage_apply (a b : n → ℂ) (i : n) :
    portVoltage a b i = a i + b i :=
  rfl

end Terminations

section RisArchitectures

variable {n : Type*}

/-- Reciprocity condition `Θᵀ = Θ` for a $2N$-port RIS scattering matrix (Section II). -/
def IsReciprocalRis (Θ : Matrix (n ⊕ n) (n ⊕ n) ℂ) : Prop :=
  Θ.IsSymm

@[simp]
theorem isReciprocalRis_iff (Θ : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    IsReciprocalRis Θ ↔ Θ.IsSymm :=
  Iff.rfl

/-- Lossless BD-RIS constraint `Θ ∈ Matrix.unitaryGroup (n ⊕ n) ℂ`, i.e., `Θᴴ * Θ = 1` and
`Θ * Θᴴ = 1` (Section II). -/
def IsLosslessBdRis [Fintype n] [DecidableEq n] (Θ : Matrix (n ⊕ n) (n ⊕ n) ℂ) : Prop :=
  Θ ∈ Matrix.unitaryGroup (n ⊕ n) ℂ

@[simp]
theorem isLosslessBdRis_iff [Fintype n] [DecidableEq n] (Θ : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    IsLosslessBdRis Θ ↔ Θ ∈ Matrix.unitaryGroup (n ⊕ n) ℂ :=
  Iff.rfl

/-- Reciprocal lossless BD-RIS constraint `Θᵀ = Θ` and `Θ ∈ Matrix.unitaryGroup (n ⊕ n) ℂ`
(Section II and Section V). -/
def IsReciprocalBdRis [Fintype n] [DecidableEq n] (Θ : Matrix (n ⊕ n) (n ⊕ n) ℂ) : Prop :=
  IsReciprocalRis Θ ∧ IsLosslessBdRis Θ

@[simp]
theorem isReciprocalBdRis_iff [Fintype n] [DecidableEq n] (Θ : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    IsReciprocalBdRis Θ ↔ IsReciprocalRis Θ ∧ IsLosslessBdRis Θ :=
  Iff.rfl

/-- Equivalence characterizing lossless BD-RIS via `Θᴴ * Θ = 1` in finite dimensions. -/
theorem isLosslessBdRis_iff_conjTranspose_mul_self [Fintype n] [DecidableEq n]
    (Θ : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    IsLosslessBdRis Θ ↔ Θᴴ * Θ = 1 :=
  Matrix.mem_unitaryGroup_iff'

/-- Diagonal phase-shift matrix `diag(exp(j θ₁), ..., exp(j θ_N))` of a transmissive D-RIS layer
(equation `(5)`). -/
@[expose] noncomputable def diagonalPhaseMatrix [DecidableEq n] (θ : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)))

/-- Definitional unfolding lemma for `diagonalPhaseMatrix`. -/
theorem diagonalPhaseMatrix_def [DecidableEq n] (θ : n → ℝ) :
    diagonalPhaseMatrix θ = Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) :=
  rfl

@[simp]
theorem diagonalPhaseMatrix_apply_same [DecidableEq n] (θ : n → ℝ) (i : n) :
    diagonalPhaseMatrix θ i i = Complex.exp (Complex.I * (θ i : ℂ)) := by
  simp [diagonalPhaseMatrix_def]

@[simp]
theorem diagonalPhaseMatrix_apply_ne [DecidableEq n] (θ : n → ℝ) {i j : n} (h : i ≠ j) :
    diagonalPhaseMatrix θ i j = 0 := by
  simp [diagonalPhaseMatrix_def, h]

/-- Full $2N \times 2N$ scattering matrix of a lossless transmissive diagonal RIS (D-RIS):
`Θ₁₁ = 0`, `Θ₂₂ = 0`, and `Θ₁₂ = Θ₂₁ = diag(exp(j θ_n))` (equations `(4)`–`(5)`). -/
@[expose] noncomputable def diagonalRisScattering [DecidableEq n] (θ : n → ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks 0 (diagonalPhaseMatrix θ) (diagonalPhaseMatrix θ) 0

/-- Definitional unfolding lemma for `diagonalRisScattering`. -/
theorem diagonalRisScattering_def [DecidableEq n] (θ : n → ℝ) :
    diagonalRisScattering θ =
      Matrix.fromBlocks 0 (diagonalPhaseMatrix θ) (diagonalPhaseMatrix θ) 0 :=
  rfl

@[simp]
theorem diagonalRisScattering_toBlocks₁₁ [DecidableEq n] (θ : n → ℝ) :
    (diagonalRisScattering θ).toBlocks₁₁ = 0 :=
  rfl

@[simp]
theorem diagonalRisScattering_toBlocks₁₂ [DecidableEq n] (θ : n → ℝ) :
    (diagonalRisScattering θ).toBlocks₁₂ = diagonalPhaseMatrix θ :=
  rfl

@[simp]
theorem diagonalRisScattering_toBlocks₂₁ [DecidableEq n] (θ : n → ℝ) :
    (diagonalRisScattering θ).toBlocks₂₁ = diagonalPhaseMatrix θ :=
  rfl

@[simp]
theorem diagonalRisScattering_toBlocks₂₂ [DecidableEq n] (θ : n → ℝ) :
    (diagonalRisScattering θ).toBlocks₂₂ = 0 :=
  rfl

/-- Every transmissive D-RIS scattering matrix is reciprocal (`Θᵀ = Θ`). -/
theorem diagonalRisScattering_isReciprocal [DecidableEq n] (θ : n → ℝ) :
    IsReciprocalRis (diagonalRisScattering θ) := by
  rw [isReciprocalRis_iff, Matrix.IsSymm, diagonalRisScattering_def,
    Matrix.fromBlocks_transpose]
  simp [diagonalPhaseMatrix_def]

private lemma diagonalPhaseMatrix_conjTranspose_mul_self [Fintype n] [DecidableEq n]
    (θ : n → ℝ) :
    (diagonalPhaseMatrix θ)ᴴ * diagonalPhaseMatrix θ = 1 := by
  rw [diagonalPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hconj : star (Complex.exp (Complex.I * (θ i : ℂ))) =
        Complex.exp (-Complex.I * (θ i : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [mul_comm]
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, hconj, ← Complex.exp_add]
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Every transmissive D-RIS scattering matrix with real phase shifts is lossless unitary. -/
theorem diagonalRisScattering_mem_unitaryGroup [Fintype n] [DecidableEq n] (θ : n → ℝ) :
    IsLosslessBdRis (diagonalRisScattering θ) := by
  rw [isLosslessBdRis_iff_conjTranspose_mul_self, diagonalRisScattering_def,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp [diagonalPhaseMatrix_conjTranspose_mul_self θ]

/-- Every transmissive lossless D-RIS is a special case of a reciprocal lossless BD-RIS. -/
theorem diagonalRisScattering_isReciprocalBdRis [Fintype n] [DecidableEq n] (θ : n → ℝ) :
    IsReciprocalBdRis (diagonalRisScattering θ) :=
  ⟨diagonalRisScattering_isReciprocal θ, diagonalRisScattering_mem_unitaryGroup θ⟩

end RisArchitectures

section CascadeProposition

variable {N₁ N₂ N₃ : Type*} [Fintype N₁] [Fintype N₂] [Fintype N₃] [DecidableEq N₂]

/-- Formalization of Proposition 1 (equations `(10)`–`(16)`) and Appendix equations
`(45)`–`(50)`: when an `N₁ + N₂`-port network with block scattering matrix
`P = fromBlocks P₁₁ P₁₂ P₂₁ P₂₂` is cascaded with an `N₂ + N₃`-port network with block
scattering matrix `Q = fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂` along their shared `N₂` internal ports, and
`1 - Q₁₁ * P₂₂` is invertible, the internal waves `(a₂, b₂)` are eliminated and the
exterior waves satisfy `fromBlocks R₁₁ R₁₂ R₂₁ R₂₂ *ᵥ Sum.elim a₁ b₃ = Sum.elim b₁ a₃`. -/
theorem cascade_scattering_proposition
    (P₁₁ : Matrix N₁ N₁ ℂ) (P₁₂ : Matrix N₁ N₂ ℂ)
    (P₂₁ : Matrix N₂ N₁ ℂ) (P₂₂ : Matrix N₂ N₂ ℂ)
    (Q₁₁ : Matrix N₂ N₂ ℂ) (Q₁₂ : Matrix N₂ N₃ ℂ)
    (Q₂₁ : Matrix N₃ N₂ ℂ) (Q₂₂ : Matrix N₃ N₃ ℂ)
    (hLoop : IsUnit (1 - Q₁₁ * P₂₂))
    {a₁ b₁ : N₁ → ℂ} {a₂ b₂ : N₂ → ℂ} {a₃ b₃ : N₃ → ℂ}
    (hP : Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ *ᵥ Sum.elim a₁ a₂ = Sum.elim b₁ b₂)
    (hQ : Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ *ᵥ Sum.elim b₂ b₃ = Sum.elim a₂ a₃) :
    let R₁₁ := P₁₁ + P₁₂ * (1 - Q₁₁ * P₂₂)⁻¹ * Q₁₁ * P₂₁
    let R₁₂ := P₁₂ * (1 - Q₁₁ * P₂₂)⁻¹ * Q₁₂
    let R₂₁ := Q₂₁ * (1 - P₂₂ * Q₁₁)⁻¹ * P₂₁
    let R₂₂ := Q₂₂ + Q₂₁ * (1 - P₂₂ * Q₁₁)⁻¹ * P₂₂ * Q₁₂
    (a₂ = ((1 - Q₁₁ * P₂₂)⁻¹ * Q₁₁ * P₂₁) *ᵥ a₁ + ((1 - Q₁₁ * P₂₂)⁻¹ * Q₁₂) *ᵥ b₃ ∧
      b₂ = ((1 - P₂₂ * Q₁₁)⁻¹ * P₂₁) *ᵥ a₁ + ((1 - P₂₂ * Q₁₁)⁻¹ * P₂₂ * Q₁₂) *ᵥ b₃) ∧
    Matrix.fromBlocks R₁₁ R₁₂ R₂₁ R₂₂ *ᵥ Sum.elim a₁ b₃ = Sum.elim b₁ a₃ := by
  dsimp only
  have hw := Matrix.redhefferStar_internal_waves (P := Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)
    (Q := Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂) hLoop hP hQ
  have hm := Matrix.redhefferStar_mulVec (P := Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)
    (Q := Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂) hLoop hP hQ
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.redhefferStar_def] at hw hm
  exact ⟨hw, hm⟩

end CascadeProposition

section SimArchitecture

/-- Multiport scattering-parameter model of an `L`-layer `N`-element SIM deployed between an
`M`-antenna transmitter and a `K`-antenna receiver (Section II).
- `firstChannel`: `(M + N) × (M + N)` scattering matrix `H^{(1)}` of the TX-to-layer-1 channel.
- `interChannel`: `2N × 2N` scattering matrices `H^{(2)}, ..., H^{(L)}` between consecutive
  SIM layers (indexed `0 .. L - 2` corresponding to `ℓ = 2 .. L`).
- `risScattering`: `2N × 2N` scattering matrices `Θ^{(1)}, ..., Θ^{(L)}` of the `L` SIM layers.
- `rxChannel`: `(N + K) × (N + K)` scattering matrix `H^R` of the layer-`L`-to-RX channel. -/
@[ext]
structure SimSystem (M K N L : ℕ) where
  /-- Scattering matrix `H^{(1)}` between the `M` transmit antennas and the first SIM layer. -/
  firstChannel : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ
  /-- Inter-layer channel scattering matrices `H^{(ℓ)}` for `ℓ = 2, ..., L`. -/
  interChannel : Fin (L - 1) → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ
  /-- RIS scattering matrices `Θ^{(ℓ)}` for `ℓ = 1, ..., L`. -/
  risScattering : Fin L → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ
  /-- Scattering matrix `H^R` between the `L`th SIM layer and the `K` receive antennas. -/
  rxChannel : Matrix (Fin N ⊕ Fin K) (Fin N ⊕ Fin K) ℂ

/-- Non-degenerate 2-layer, 2-element SISO SIM instance with nonzero transmission matrices and
transmissive D-RIS phase shifts, witnessing joint satisfiability of the multiport model. -/
noncomputable def sampleTwoLayerSim : SimSystem 1 1 2 2 where
  firstChannel := Matrix.fromBlocks 0 0 (Matrix.of fun _ _ ↦ (1 / 2 : ℂ)) 0
  interChannel _ := Matrix.fromBlocks 0 0 ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0
  risScattering ℓ := diagonalRisScattering (fun i ↦ (ℓ.val + i.val : ℝ))
  rxChannel := Matrix.fromBlocks 0 0 (Matrix.of fun _ _ ↦ (1 / 2 : ℂ)) 0

end SimArchitecture

end Papers.arxiv_2402_12602
