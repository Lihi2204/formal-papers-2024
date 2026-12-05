module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Hajji, Antti Lehikoinen, Anouar
   Belahcen, "Circulating Currents in Electric Machines: Positive Impact of The End Windings
   Length on Losses", arXiv:2411.07235 (v1), https://arxiv.org/abs/2411.07235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2411_07235.Defs

import Mathlib.Topology.Algebra.Order.Field

/-!
# Diagonal Impedance Specialization and Closed-Form Strand Currents

Diagonal phase-impedance specialization, explicit block-bordered system inversion, closed-form
strand and circulating current decomposition, and the large end-winding uniform-sharing limit,
formalized under standard Lean axioms from Section 4 (Eqs. 29–42) of El Hajji, Lehikoinen, and
Belahcen (*Circulating Currents in Electric Machines: Positive Impact of The End Windings Length
on Losses*, `arXiv:2411.07235v1`).

## Main declarations

* **Diagonal impedance matrix**: `diagImpedanceMatrix`, `diagImpedanceMatrix_def`,
  `diagImpedanceMatrix_apply`, `diagImpedanceMatrix_isSymm`, `diagImpedanceMatrix_smul`,
  `diagImpedanceMatrix_mulVec`, `det_diagImpedanceMatrix`, `isUnit_diagImpedanceMatrix_det`,
  `inv_diagImpedanceMatrix`, `diagImpedanceMatrix_strand_eq_active`.
* **Centering projection and single-harmonic bordered inverse**: `centeringProjectionMatrix`,
  `centeringProjectionMatrix_def`, `centeringProjectionMatrix_apply`,
  `centeringProjectionMatrix_isSymm`, `centeringProjectionMatrix_mulVec_apply`,
  `centeringProjectionMatrix_mulVec_const`, `diagHarmonicSystemInv`,
  `diagHarmonicSystemInv_def`, `diagHarmonicSystemInv_isSymm`,
  `harmonicSystemMatrix_mul_diagHarmonicSystemInv`,
  `diagHarmonicSystemInv_mul_harmonicSystemMatrix`, `isUnit_diagHarmonicSystemMatrix_det`,
  `isUnit_diagHarmonicSystemMatrix`, `inv_diagHarmonicSystemMatrix`.
* **Multi-harmonic block-diagonal inverse**: `inv_blockDiagonal_of_isUnit_det`,
  `hybridSystemMatrix_diag_mul_inv`, `inv_mul_hybridSystemMatrix_diag`,
  `isUnit_hybridSystemMatrix_diag`, `inv_hybridSystemMatrix_diag`.
* **Closed-form strand currents, zero-mean circulating component, and uniform-sharing limit**:
  `circulatingCurrentPhasor`, `circulatingCurrentPhasor_def`, `strandCurrentPhasor`,
  `strandCurrentPhasor_def`, `potentialDiffPhasor`, `potentialDiffPhasor_def`,
  `diagHarmonicSystemInv_mulVec_rhs`, `harmonicSystem_diag_mulVec_eq_iff`,
  `harmonicSystem_diag_strand_mulVec_eq_iff`, `hybridSystem_diag_mulVec_eq_iff`,
  `sum_circulatingCurrentPhasor_eq_zero`, `sum_strandCurrentPhasor_eq`,
  `tendsto_strandCurrentPhasor_atTop`, `tendsto_strandCurrentPhasor_vec_atTop`.

## Source correspondence

Corresponds to `Doc_CC_EW.tex` (`arXiv:2411.07235v1`), Section 4,
Equations (29)–(42):

* Eqs. (29)–(30), diagonal impedance specialization $\mathbf{Z}_{A,k} = Z_{strd,k} \mathbf{I}_{Nsh}
  = \alpha_w Z_{strd,act,k} \mathbf{I}_{Nsh}$: `diagImpedanceMatrix`,
  `diagImpedanceMatrix_strand_eq_active`.
* Eqs. (31)–(33), bordered harmonic matrix $\mathbf{A}_k$, centering projection $\mathbf{P}_k$,
  and explicit inverse $\mathbf{A}_k^{-1}$: `centeringProjectionMatrix`, `diagHarmonicSystemInv`,
  `harmonicSystemMatrix_mul_diagHarmonicSystemInv`,
  `diagHarmonicSystemInv_mul_harmonicSystemMatrix`, `isUnit_diagHarmonicSystemMatrix`,
  `inv_diagHarmonicSystemMatrix`.
* Eq. (34), block-diagonal multi-harmonic inverse
  $\mathbf{A}^{-1} = \mathrm{diag}(\mathbf{A}_1^{-1}, \dots, \mathbf{A}_{N_h}^{-1})$:
  `inv_blockDiagonal_of_isUnit_det`, `inv_hybridSystemMatrix_diag`.
* Eqs. (35)–(41), closed-form strand current
  phasors $I_{j,k} = I_{bundle,k} / N_{sh} + \alpha_w^{-1} I_{\delta,j,k}$, circulating-current
  component $I_{\delta,j,k}$, and terminal potential difference $\Delta\varphi_k$:
  `circulatingCurrentPhasor`, `strandCurrentPhasor`, `potentialDiffPhasor`,
  `diagHarmonicSystemInv_mulVec_rhs`, `harmonicSystem_diag_mulVec_eq_iff`,
  `harmonicSystem_diag_strand_mulVec_eq_iff`, `hybridSystem_diag_mulVec_eq_iff`,
  `sum_circulatingCurrentPhasor_eq_zero`, `sum_strandCurrentPhasor_eq`.
* Eq. (42), uniform current-sharing limit $I_{j,k} \to I_{bundle,k} / N_{sh}$ as
  $\alpha_w \to \infty$: `tendsto_strandCurrentPhasor_atTop`,
  `tendsto_strandCurrentPhasor_vec_atTop`.

## Formalization Notes

In `arXiv:2411.07235v1`, Section 4 (Eq. 33, line 462) writes
$\mathbf{P}_k \in \mathbb{R}^{Nsh \times Nsh}$ for the centering projection matrix even though the
active strand self-impedance $Z_{strd,act,k}$ is complex for $k \omega L_{strd,act} \neq 0$. Here
`centeringProjectionMatrix` and the resulting harmonic system inverse `diagHarmonicSystemInv`
take entries in `ℂ`, consistent with `harmonicSystemMatrix` and `harmonicRhsVec`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2411_07235

/-! ### 1. Diagonal Phase Impedance Specialization -/

section DiagImpedance

/-- Diagonal phase impedance matrix `Z_{A,k} = z • I_{Nsh}` when mutual coupling between parallel
strands is negligible or strand self-impedances are identical. -/
def diagImpedanceMatrix (Nsh : ℕ) (z : ℂ) : Matrix (Fin Nsh) (Fin Nsh) ℂ :=
  z • (1 : Matrix (Fin Nsh) (Fin Nsh) ℂ)

/-- Definitional equation for `diagImpedanceMatrix`. -/
theorem diagImpedanceMatrix_def (Nsh : ℕ) (z : ℂ) :
    diagImpedanceMatrix Nsh z = z • (1 : Matrix (Fin Nsh) (Fin Nsh) ℂ) := rfl

/-- Entry evaluation for `diagImpedanceMatrix`. -/
@[simp, grind =] theorem diagImpedanceMatrix_apply (Nsh : ℕ) (z : ℂ) (i j : Fin Nsh) :
    diagImpedanceMatrix Nsh z i j = if i = j then z else 0 := by
  simp [diagImpedanceMatrix_def, Matrix.one_apply]

/-- Any scalar-diagonal impedance matrix is symmetric. -/
theorem diagImpedanceMatrix_isSymm (Nsh : ℕ) (z : ℂ) :
    (diagImpedanceMatrix Nsh z).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, eq_comm]

/-- Scalar multiplication factors out of `diagImpedanceMatrix`. -/
theorem diagImpedanceMatrix_smul (Nsh : ℕ) (c z : ℂ) :
    diagImpedanceMatrix Nsh (c * z) = c • diagImpedanceMatrix Nsh z := by
  rw [diagImpedanceMatrix_def, diagImpedanceMatrix_def, mul_smul]

/-- Matrix-vector action of `diagImpedanceMatrix` reduces to scalar multiplication. -/
@[simp] theorem diagImpedanceMatrix_mulVec (Nsh : ℕ) (z : ℂ) (x : Fin Nsh → ℂ) :
    diagImpedanceMatrix Nsh z *ᵥ x = z • x := by
  rw [diagImpedanceMatrix_def, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Determinant of `diagImpedanceMatrix Nsh z` is `z ^ Nsh`. -/
@[simp] theorem det_diagImpedanceMatrix (Nsh : ℕ) (z : ℂ) :
    (diagImpedanceMatrix Nsh z).det = z ^ Nsh := by
  rw [diagImpedanceMatrix_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- A diagonal impedance matrix with nonzero scalar impedance `z` has unit determinant. -/
theorem isUnit_diagImpedanceMatrix_det (Nsh : ℕ) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (diagImpedanceMatrix Nsh z).det := by
  rw [det_diagImpedanceMatrix]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero Nsh hz)

/-- Inverse of `diagImpedanceMatrix Nsh z` for nonzero `z`. -/
theorem inv_diagImpedanceMatrix (Nsh : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (diagImpedanceMatrix Nsh z)⁻¹ = diagImpedanceMatrix Nsh z⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagImpedanceMatrix_def, diagImpedanceMatrix_def, smul_mul_smul_comm,
    mul_inv_cancel₀ hz, one_smul, Matrix.mul_one]

/-- Diagonal impedance scaling `Z_{A,k} = α_w * Z_{strd,act,k} • I_{Nsh}` when strand resistance
and inductance scale by the end-winding ratio `α_w`. -/
theorem diagImpedanceMatrix_strand_eq_active (Nsh : ℕ) {αw Rstrd RstrdAct Lstrd LstrdAct : ℝ}
    (hR : Rstrd = αw * RstrdAct) (hL : Lstrd = αw * LstrdAct) (ω : ℝ) (k : ℕ) :
    diagImpedanceMatrix Nsh (strandImpedance Rstrd Lstrd ω k) =
      diagImpedanceMatrix Nsh ((αw : ℂ) * activeStrandImpedance RstrdAct LstrdAct ω k) := by
  rw [strandImpedance_eq_mul_active hR hL ω k]

end DiagImpedance

/-! ### 2. Centering Projection Matrix and Single-Harmonic Bordered Inverse -/

section SingleHarmonicInverse

/-- Active-impedance-scaled centering projection matrix
`P_k = Z_{strd,act,k}⁻¹ • (I_{Nsh} - Nsh⁻¹ • J_{Nsh,Nsh})`. -/
def centeringProjectionMatrix (Nsh : ℕ) (Zact : ℂ) : Matrix (Fin Nsh) (Fin Nsh) ℂ :=
  Zact⁻¹ • ((1 : Matrix (Fin Nsh) (Fin Nsh) ℂ) - ((Nsh : ℂ)⁻¹) • allOnesMatrix Nsh Nsh ℂ)

/-- Definitional equation for `centeringProjectionMatrix`. -/
theorem centeringProjectionMatrix_def (Nsh : ℕ) (Zact : ℂ) :
    centeringProjectionMatrix Nsh Zact =
      Zact⁻¹ • ((1 : Matrix (Fin Nsh) (Fin Nsh) ℂ) -
        ((Nsh : ℂ)⁻¹) • allOnesMatrix Nsh Nsh ℂ) := rfl

/-- Entry evaluation for `centeringProjectionMatrix`. -/
@[simp, grind =] theorem centeringProjectionMatrix_apply (Nsh : ℕ) (Zact : ℂ)
    (i j : Fin Nsh) :
    centeringProjectionMatrix Nsh Zact i j =
      Zact⁻¹ * ((if i = j then 1 else 0) - (Nsh : ℂ)⁻¹) := by
  simp [centeringProjectionMatrix_def, Matrix.one_apply]

/-- The centering projection matrix `P_k` is symmetric. -/
theorem centeringProjectionMatrix_isSymm (Nsh : ℕ) (Zact : ℂ) :
    (centeringProjectionMatrix Nsh Zact).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, eq_comm]

/-- Entrywise action of `centeringProjectionMatrix` subtracts the strandwise mean before scaling
by `Zact⁻¹`. -/
theorem centeringProjectionMatrix_mulVec_apply (Nsh : ℕ) (Zact : ℂ) (φ : Fin Nsh → ℂ)
    (j : Fin Nsh) :
    (centeringProjectionMatrix Nsh Zact *ᵥ φ) j =
      Zact⁻¹ * (φ j - (∑ n : Fin Nsh, φ n) / (Nsh : ℂ)) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ n : Fin Nsh,
      centeringProjectionMatrix Nsh Zact j n * φ n =
        Zact⁻¹ * ((if j = n then φ n else 0) - (Nsh : ℂ)⁻¹ * φ n) := by
    intro n
    rw [centeringProjectionMatrix_apply]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [-mul_eq_mul_left_iff, ← Finset.mul_sum, div_eq_mul_inv]
  ring

/-- For `Nsh ≠ 0`, `centeringProjectionMatrix` annihilates every constant vector. -/
theorem centeringProjectionMatrix_mulVec_const {Nsh : ℕ} (hN : Nsh ≠ 0) (Zact c : ℂ) :
    centeringProjectionMatrix Nsh Zact *ᵥ (fun _ ↦ c) = 0 := by
  have hN_ne : (Nsh : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  ext j
  rw [centeringProjectionMatrix_mulVec_apply, Pi.zero_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ c hN_ne,
    sub_self, mul_zero]

/-- Explicit block-bordered inverse `A_k⁻¹` of the single-harmonic system matrix `A_k` in the
diagonal-impedance case. -/
def diagHarmonicSystemInv (Nsh : ℕ) (αw Zact : ℂ) :
    Matrix (Fin Nsh ⊕ Unit) (Fin Nsh ⊕ Unit) ℂ :=
  Matrix.blockBorder (αw⁻¹ • centeringProjectionMatrix Nsh Zact)
    (fun _ ↦ (Nsh : ℂ)⁻¹) (-(αw * Zact) / (Nsh : ℂ))

/-- Definitional equation for `diagHarmonicSystemInv`. -/
theorem diagHarmonicSystemInv_def (Nsh : ℕ) (αw Zact : ℂ) :
    diagHarmonicSystemInv Nsh αw Zact =
      Matrix.blockBorder (αw⁻¹ • centeringProjectionMatrix Nsh Zact)
        (fun _ ↦ (Nsh : ℂ)⁻¹) (-(αw * Zact) / (Nsh : ℂ)) := rfl

/-- The explicit diagonal-case harmonic system inverse `A_k⁻¹` is symmetric. -/
theorem diagHarmonicSystemInv_isSymm (Nsh : ℕ) (αw Zact : ℂ) :
    (diagHarmonicSystemInv Nsh αw Zact).IsSymm := by
  rw [diagHarmonicSystemInv_def, Matrix.isSymm_blockBorder_iff]
  exact (centeringProjectionMatrix_isSymm Nsh Zact).smul αw⁻¹

/-- Right-inverse identity `A_k * A_k⁻¹ = 1` for the diagonal-impedance harmonic system matrix
when `Nsh ≠ 0`, `α_w ≠ 0`, and `Z_{strd,act,k} ≠ 0`. -/
theorem harmonicSystemMatrix_mul_diagHarmonicSystemInv {Nsh : ℕ} (hN : Nsh ≠ 0)
    {αw Zact : ℂ} (hα : αw ≠ 0) (hZ : Zact ≠ 0) :
    harmonicSystemMatrix (diagImpedanceMatrix Nsh (αw * Zact)) *
      diagHarmonicSystemInv Nsh αw Zact = 1 := by
  have hαZ : αw * Zact ≠ 0 := mul_ne_zero hα hZ
  have hdet : IsUnit (diagImpedanceMatrix Nsh (αw * Zact)).det :=
    isUnit_diagImpedanceMatrix_det Nsh hαZ
  let u : Fin Nsh → ℂ := fun _ ↦ 1
  let v : ℂ := -((Nsh : ℂ) * (αw * Zact)⁻¹)
  have hN_ne : (Nsh : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hv : v ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hN_ne (inv_ne_zero hαZ))
  have hinvA : (diagImpedanceMatrix Nsh (αw * Zact))⁻¹ =
      diagImpedanceMatrix Nsh (αw * Zact)⁻¹ :=
    inv_diagImpedanceMatrix Nsh hαZ
  have hAu : (diagImpedanceMatrix Nsh (αw * Zact))⁻¹ *ᵥ u = fun _ ↦ (αw * Zact)⁻¹ := by
    rw [hinvA, diagImpedanceMatrix_mulVec]
    ext i
    simp [u]
  have hs0 : v + u ⬝ᵥ ((diagImpedanceMatrix Nsh (αw * Zact))⁻¹ *ᵥ u) = 0 := by
    rw [hAu]
    simp [v, u, dotProduct]
  have hblk_inv : Matrix.blockBorderInv (diagImpedanceMatrix Nsh (αw * Zact)) u v =
      diagHarmonicSystemInv Nsh αw Zact := by
    rw [Matrix.blockBorderInv_eq_blockBorder_of_isSymm
      (diagImpedanceMatrix_isSymm Nsh (αw * Zact)), diagHarmonicSystemInv_def]
    congr 1
    · ext i j
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hAu, hinvA,
        diagImpedanceMatrix_apply, Matrix.smul_apply, centeringProjectionMatrix_apply,
        smul_eq_mul, smul_eq_mul]
      dsimp only [v]
      by_cases hij : i = j <;> simp [hij] <;> field_simp [hN_ne, hα, hZ]
      ring
    · ext i
      rw [Pi.neg_apply, Pi.smul_apply, hAu, smul_eq_mul]
      dsimp only [v]
      field_simp [hN_ne, hα, hZ]
    · dsimp only [v]
      field_simp [hN_ne, hα, hZ]
  have hmul := Matrix.blockBorder_mul_blockBorderInv hdet u hv
  rw [hs0, hblk_inv, ← harmonicSystemMatrix_def] at hmul
  exact hmul

/-- Left-inverse identity `A_k⁻¹ * A_k = 1` for the diagonal-impedance harmonic system matrix
when `Nsh ≠ 0`, `α_w ≠ 0`, and `Z_{strd,act,k} ≠ 0`. -/
theorem diagHarmonicSystemInv_mul_harmonicSystemMatrix {Nsh : ℕ} (hN : Nsh ≠ 0)
    {αw Zact : ℂ} (hα : αw ≠ 0) (hZ : Zact ≠ 0) :
    diagHarmonicSystemInv Nsh αw Zact *
      harmonicSystemMatrix (diagImpedanceMatrix Nsh (αw * Zact)) = 1 :=
  mul_eq_one_comm.mp (harmonicSystemMatrix_mul_diagHarmonicSystemInv hN hα hZ)

/-- Invertibility of the determinant of the diagonal-impedance harmonic system matrix `A_k` when
`Nsh ≠ 0`, `α_w ≠ 0`, and `Z_{strd,act,k} ≠ 0`. -/
theorem isUnit_diagHarmonicSystemMatrix_det {Nsh : ℕ} (hN : Nsh ≠ 0)
    {αw Zact : ℂ} (hα : αw ≠ 0) (hZ : Zact ≠ 0) :
    IsUnit (harmonicSystemMatrix (diagImpedanceMatrix Nsh (αw * Zact))).det :=
  Matrix.isUnit_det_of_right_inverse (harmonicSystemMatrix_mul_diagHarmonicSystemInv hN hα hZ)

/-- Invertibility of the diagonal-impedance harmonic system matrix `A_k` when `Nsh ≠ 0`,
`α_w ≠ 0`, and `Z_{strd,act,k} ≠ 0`. -/
theorem isUnit_diagHarmonicSystemMatrix {Nsh : ℕ} (hN : Nsh ≠ 0)
    {αw Zact : ℂ} (hα : αw ≠ 0) (hZ : Zact ≠ 0) :
    IsUnit (harmonicSystemMatrix (diagImpedanceMatrix Nsh (αw * Zact))) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_diagHarmonicSystemMatrix_det hN hα hZ)

/-- Nonsingular inverse formula `(A_k)⁻¹ = diagHarmonicSystemInv Nsh αw Zact` in the
diagonal-impedance case when `Nsh ≠ 0`, `α_w ≠ 0`, and `Z_{strd,act,k} ≠ 0`. -/
theorem inv_diagHarmonicSystemMatrix {Nsh : ℕ} (hN : Nsh ≠ 0)
    {αw Zact : ℂ} (hα : αw ≠ 0) (hZ : Zact ≠ 0) :
    (harmonicSystemMatrix (diagImpedanceMatrix Nsh (αw * Zact)))⁻¹ =
      diagHarmonicSystemInv Nsh αw Zact :=
  Matrix.inv_eq_right_inv (harmonicSystemMatrix_mul_diagHarmonicSystemInv hN hα hZ)

end SingleHarmonicInverse

/-! ### 3. Multi-Harmonic Block-Diagonal System Inverse -/

section MultiHarmonicInverse

/-- The inverse of a block-diagonal matrix over a commutative ring whose diagonal blocks all
have unit determinant is the block-diagonal matrix of block inverses. -/
theorem inv_blockDiagonal_of_isUnit_det {o m : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
    (M : o → Matrix m m R) (hM : ∀ h, IsUnit (M h).det) :
    (Matrix.blockDiagonal M)⁻¹ = Matrix.blockDiagonal (fun h ↦ (M h)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal_mul]
  simp_rw [Matrix.mul_nonsing_inv _ (hM _)]
  exact Matrix.blockDiagonal_one

/-- Right-inverse identity `A * blockDiagonal (A_h⁻¹) = 1` for the multi-harmonic hybrid system
matrix in the diagonal-impedance case. -/
theorem hybridSystemMatrix_diag_mul_inv {Nsh Nh : ℕ} (hN : Nsh ≠ 0) {αw : ℂ} (hα : αw ≠ 0)
    {Zact : Fin Nh → ℂ} (hZ : ∀ h, Zact h ≠ 0) :
    hybridSystemMatrix (fun h ↦ diagImpedanceMatrix Nsh (αw * Zact h)) *
      Matrix.blockDiagonal (fun h ↦ diagHarmonicSystemInv Nsh αw (Zact h)) = 1 := by
  rw [hybridSystemMatrix_def, ← Matrix.blockDiagonal_mul]
  have h1 : (fun h ↦ harmonicSystemMatrix (diagImpedanceMatrix Nsh (αw * Zact h)) *
      diagHarmonicSystemInv Nsh αw (Zact h)) = 1 := by
    funext h
    exact harmonicSystemMatrix_mul_diagHarmonicSystemInv hN hα (hZ h)
  rw [h1, Matrix.blockDiagonal_one]

/-- Left-inverse identity `blockDiagonal (A_h⁻¹) * A = 1` for the multi-harmonic hybrid system
matrix in the diagonal-impedance case. -/
theorem inv_mul_hybridSystemMatrix_diag {Nsh Nh : ℕ} (hN : Nsh ≠ 0) {αw : ℂ} (hα : αw ≠ 0)
    {Zact : Fin Nh → ℂ} (hZ : ∀ h, Zact h ≠ 0) :
    Matrix.blockDiagonal (fun h ↦ diagHarmonicSystemInv Nsh αw (Zact h)) *
      hybridSystemMatrix (fun h ↦ diagImpedanceMatrix Nsh (αw * Zact h)) = 1 :=
  mul_eq_one_comm.mp (hybridSystemMatrix_diag_mul_inv hN hα hZ)

/-- Invertibility of the multi-harmonic hybrid system matrix `A` in the diagonal-impedance case
when `Nsh ≠ 0`, `α_w ≠ 0`, and `Z_{strd,act,h} ≠ 0` for every harmonic `h`. -/
theorem isUnit_hybridSystemMatrix_diag {Nsh Nh : ℕ} (hN : Nsh ≠ 0) {αw : ℂ} (hα : αw ≠ 0)
    {Zact : Fin Nh → ℂ} (hZ : ∀ h, Zact h ≠ 0) :
    IsUnit (hybridSystemMatrix (fun h ↦ diagImpedanceMatrix Nsh (αw * Zact h))) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (hybridSystemMatrix_diag_mul_inv hN hα hZ))

/-- Explicit block-diagonal inverse of the multi-harmonic hybrid system matrix `A` in the
diagonal-impedance case when `Nsh ≠ 0`, `α_w ≠ 0`, and `Z_{strd,act,h} ≠ 0` for all `h`. -/
theorem inv_hybridSystemMatrix_diag {Nsh Nh : ℕ} (hN : Nsh ≠ 0) {αw : ℂ} (hα : αw ≠ 0)
    {Zact : Fin Nh → ℂ} (hZ : ∀ h, Zact h ≠ 0) :
    (hybridSystemMatrix (fun h ↦ diagImpedanceMatrix Nsh (αw * Zact h)))⁻¹ =
      Matrix.blockDiagonal (fun h ↦ diagHarmonicSystemInv Nsh αw (Zact h)) := by
  rw [hybridSystemMatrix_def,
    inv_blockDiagonal_of_isUnit_det _ fun h ↦ isUnit_diagHarmonicSystemMatrix_det hN hα (hZ h)]
  congr 1
  funext h
  exact inv_diagHarmonicSystemMatrix hN hα (hZ h)

end MultiHarmonicInverse

/-! ### 4. Closed-Form Strand Currents, Zero-Mean Property, and Uniform-Sharing Limit -/

section ClosedFormCurrents

/-- Harmonic circulating-current phasor component `I_{δ,j,k}` in parallel strand `j`
(normalized to `α_w = 1`). -/
def circulatingCurrentPhasor (Nsh : ℕ) (Zact ω : ℂ) (k : ℕ) (φA : Fin Nsh → ℂ)
    (j : Fin Nsh) : ℂ :=
  (-Complex.I * (k : ℂ) * ω / Zact) * (φA j - (∑ n : Fin Nsh, φA n) / (Nsh : ℂ))

/-- Definitional equation for `circulatingCurrentPhasor`. -/
theorem circulatingCurrentPhasor_def (Nsh : ℕ) (Zact ω : ℂ) (k : ℕ) (φA : Fin Nsh → ℂ)
    (j : Fin Nsh) :
    circulatingCurrentPhasor Nsh Zact ω k φA j =
      (-Complex.I * (k : ℂ) * ω / Zact) * (φA j - (∑ n : Fin Nsh, φA n) / (Nsh : ℂ)) := rfl

/-- Closed-form harmonic strand current phasor `I_{j,k} = I_{bundle,k} / Nsh + α_w⁻¹ * I_{δ,j,k}`
in parallel strand `j` under diagonal phase impedance. -/
def strandCurrentPhasor (Nsh : ℕ) (αw Zact ω : ℂ) (k : ℕ) (Ibundle : ℂ) (φA : Fin Nsh → ℂ)
    (j : Fin Nsh) : ℂ :=
  Ibundle / (Nsh : ℂ) + αw⁻¹ * circulatingCurrentPhasor Nsh Zact ω k φA j

/-- Definitional equation for `strandCurrentPhasor`. -/
theorem strandCurrentPhasor_def (Nsh : ℕ) (αw Zact ω : ℂ) (k : ℕ) (Ibundle : ℂ)
    (φA : Fin Nsh → ℂ) (j : Fin Nsh) :
    strandCurrentPhasor Nsh αw Zact ω k Ibundle φA j =
      Ibundle / (Nsh : ℂ) + αw⁻¹ * circulatingCurrentPhasor Nsh Zact ω k φA j := rfl

/-- Closed-form harmonic terminal potential difference phasor `Δφ_k` under diagonal phase
impedance. -/
def potentialDiffPhasor (Nsh : ℕ) (αw Zact ω : ℂ) (k : ℕ) (Ibundle : ℂ)
    (φA : Fin Nsh → ℂ) : ℂ :=
  -Complex.I * (k : ℂ) * ω * ((∑ n : Fin Nsh, φA n) / (Nsh : ℂ)) -
    (αw * Zact / (Nsh : ℂ)) * Ibundle

/-- Definitional equation for `potentialDiffPhasor`. -/
theorem potentialDiffPhasor_def (Nsh : ℕ) (αw Zact ω : ℂ) (k : ℕ) (Ibundle : ℂ)
    (φA : Fin Nsh → ℂ) :
    potentialDiffPhasor Nsh αw Zact ω k Ibundle φA =
      -Complex.I * (k : ℂ) * ω * ((∑ n : Fin Nsh, φA n) / (Nsh : ℂ)) -
        (αw * Zact / (Nsh : ℂ)) * Ibundle := rfl

private theorem harmonicUnknownVec_inj {Nsh : ℕ} {I₁ I₂ : Fin Nsh → ℂ} {Δφ₁ Δφ₂ : ℂ} :
    harmonicUnknownVec I₁ Δφ₁ = harmonicUnknownVec I₂ Δφ₂ ↔ I₁ = I₂ ∧ Δφ₁ = Δφ₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · ext j
    simpa [harmonicUnknownVec_def] using congrFun h (Sum.inl j)
  · simpa [harmonicUnknownVec_def] using congrFun h (Sum.inr ())
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Action of `diagHarmonicSystemInv` on the single-harmonic right-hand-side vector `B_k`. -/
theorem diagHarmonicSystemInv_mulVec_rhs (Nsh : ℕ) (αw Zact ω : ℂ) (k : ℕ) (Ibundle : ℂ)
    (φA : Fin Nsh → ℂ) :
    diagHarmonicSystemInv Nsh αw Zact *ᵥ harmonicRhsVec φA Ibundle ω k =
      harmonicUnknownVec (strandCurrentPhasor Nsh αw Zact ω k Ibundle φA)
        (potentialDiffPhasor Nsh αw Zact ω k Ibundle φA) := by
  rw [diagHarmonicSystemInv_def, harmonicRhsVec_def, harmonicUnknownVec_def,
    Matrix.blockBorder_mulVec]
  congr 1
  · ext j
    rw [Pi.add_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply,
      centeringProjectionMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, strandCurrentPhasor_def, circulatingCurrentPhasor_def]
    simp only [div_eq_mul_inv]
    ring
  · ext _
    rw [dotProduct, potentialDiffPhasor_def]
    have hsum : ∑ n : Fin Nsh, (Nsh : ℂ)⁻¹ * ((-Complex.I * (k : ℂ) * ω) • φA) n =
        (Nsh : ℂ)⁻¹ * (-Complex.I * (k : ℂ) * ω) * ∑ n : Fin Nsh, φA n := by
      simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
    rw [hsum]
    simp only [div_eq_mul_inv]
    ring

/-- Unique closed-form solution of the single-harmonic diagonal-impedance system `A_k *ᵥ X_k = B_k`
when `Nsh ≠ 0`, `α_w ≠ 0`, and `Z_{strd,act,k} ≠ 0`. -/
theorem harmonicSystem_diag_mulVec_eq_iff {Nsh : ℕ} (hN : Nsh ≠ 0) {αw Zact : ℂ}
    (hα : αw ≠ 0) (hZ : Zact ≠ 0) (I : Fin Nsh → ℂ) (Δφ : ℂ) (φA : Fin Nsh → ℂ)
    (Ibundle ω : ℂ) (k : ℕ) :
    harmonicSystemMatrix (diagImpedanceMatrix Nsh (αw * Zact)) *ᵥ harmonicUnknownVec I Δφ =
        harmonicRhsVec φA Ibundle ω k ↔
      I = strandCurrentPhasor Nsh αw Zact ω k Ibundle φA ∧
        Δφ = potentialDiffPhasor Nsh αw Zact ω k Ibundle φA := by
  have hAB := harmonicSystemMatrix_mul_diagHarmonicSystemInv hN hα hZ
  have hBA := diagHarmonicSystemInv_mul_harmonicSystemMatrix hN hα hZ
  rw [← harmonicUnknownVec_inj, ← diagHarmonicSystemInv_mulVec_rhs]
  constructor
  · intro heq
    rw [← heq, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  · intro heq
    rw [heq, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]

/-- Specialization of `harmonicSystem_diag_mulVec_eq_iff` to physical strand resistances,
inductances, and geometric end-winding ratio `α_w = endWindingRatio lActive lEW`. -/
theorem harmonicSystem_diag_strand_mulVec_eq_iff {Nsh : ℕ} (hN : Nsh ≠ 0)
    {lActive lEW Rstrd RstrdAct Lstrd LstrdAct : ℝ} (hla : 0 < lActive) (hlew : 0 ≤ lEW)
    (hRact : 0 < RstrdAct) (hR : Rstrd = endWindingRatio lActive lEW * RstrdAct)
    (hL : Lstrd = endWindingRatio lActive lEW * LstrdAct) (ω : ℝ) (k : ℕ)
    (I : Fin Nsh → ℂ) (Δφ : ℂ) (φA : Fin Nsh → ℂ) (Ibundle : ℂ) :
    harmonicSystemMatrix (diagImpedanceMatrix Nsh (strandImpedance Rstrd Lstrd ω k)) *ᵥ
        harmonicUnknownVec I Δφ =
      harmonicRhsVec φA Ibundle (ω : ℂ) k ↔
        I = strandCurrentPhasor Nsh (endWindingRatio lActive lEW : ℂ)
          (activeStrandImpedance RstrdAct LstrdAct ω k) (ω : ℂ) k Ibundle φA ∧
        Δφ = potentialDiffPhasor Nsh (endWindingRatio lActive lEW : ℂ)
          (activeStrandImpedance RstrdAct LstrdAct ω k) (ω : ℂ) k Ibundle φA := by
  rw [diagImpedanceMatrix_strand_eq_active Nsh hR hL ω k]
  exact harmonicSystem_diag_mulVec_eq_iff hN
    (Complex.ofReal_ne_zero.mpr (endWindingRatio_pos hla hlew).ne')
    (activeStrandImpedance_ne_zero_of_pos_res hRact LstrdAct ω k)
    I Δφ φA Ibundle (ω : ℂ) k

/-- Unique closed-form solution of the multi-harmonic hybrid circuit–FEM system `A *ᵥ X = B` in
the diagonal-impedance case when `Nsh ≠ 0`, `α_w ≠ 0`, and `Z_{strd,act,h} ≠ 0` for all `h`. -/
theorem hybridSystem_diag_mulVec_eq_iff {Nsh Nh : ℕ} (hN : Nsh ≠ 0) {αw : ℂ} (hα : αw ≠ 0)
    {Zact : Fin Nh → ℂ} (hZ : ∀ h, Zact h ≠ 0) (I : Fin Nh → Fin Nsh → ℂ)
    (Δφ : Fin Nh → ℂ) (φA : Fin Nh → Fin Nsh → ℂ) (Ibundle : Fin Nh → ℂ) (ω : ℂ)
    (harm : Fin Nh → ℕ) :
    hybridSystemMatrix (fun h ↦ diagImpedanceMatrix Nsh (αw * Zact h)) *ᵥ
        hybridUnknownVec I Δφ = hybridRhsVec φA Ibundle ω harm ↔
      ∀ h : Fin Nh,
        I h = strandCurrentPhasor Nsh αw (Zact h) ω (harm h) (Ibundle h) (φA h) ∧
          Δφ h = potentialDiffPhasor Nsh αw (Zact h) ω (harm h) (Ibundle h) (φA h) := by
  rw [hybridSystem_mulVec_eq_iff]
  exact forall_congr' fun h ↦
    harmonicSystem_diag_mulVec_eq_iff hN hα (hZ h) (I h) (Δφ h) (φA h) (Ibundle h) ω (harm h)

/-- The circulating-current phasor components `I_{δ,j,k}` sum to zero across all `Nsh` parallel
strands. -/
theorem sum_circulatingCurrentPhasor_eq_zero (Nsh : ℕ) (Zact ω : ℂ) (k : ℕ)
    (φA : Fin Nsh → ℂ) :
    ∑ j : Fin Nsh, circulatingCurrentPhasor Nsh Zact ω k φA j = 0 := by
  by_cases hN : Nsh = 0
  · subst hN
    simp
  · have hN_ne : (Nsh : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    simp only [circulatingCurrentPhasor_def, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hN_ne, sub_self, mul_zero]

/-- For `Nsh ≠ 0`, the closed-form strand current phasors `I_{j,k}` satisfy Kirchhoff's current
law `∑ j, I_{j,k} = I_{bundle,k}`. -/
theorem sum_strandCurrentPhasor_eq {Nsh : ℕ} (hN : Nsh ≠ 0) (αw Zact ω : ℂ) (k : ℕ)
    (Ibundle : ℂ) (φA : Fin Nsh → ℂ) :
    ∑ j : Fin Nsh, strandCurrentPhasor Nsh αw Zact ω k Ibundle φA j = Ibundle := by
  have hN_ne : (Nsh : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [strandCurrentPhasor_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_circulatingCurrentPhasor_eq_zero, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hN_ne]

/-- As the end-winding ratio `α_w → ∞`, the circulating-current component `α_w⁻¹ * I_{δ,j,k}`
vanishes and each strand current phasor `I_{j,k}` converges to the uniform-sharing value
`I_{bundle,k} / Nsh`. -/
theorem tendsto_strandCurrentPhasor_atTop (Nsh : ℕ) (Zact ω : ℂ) (k : ℕ) (Ibundle : ℂ)
    (φA : Fin Nsh → ℂ) (j : Fin Nsh) :
    Filter.Tendsto (fun αw : ℝ ↦ strandCurrentPhasor Nsh (αw : ℂ) Zact ω k Ibundle φA j)
      Filter.atTop (nhds (Ibundle / (Nsh : ℂ))) := by
  have hinv : Filter.Tendsto (fun αw : ℝ ↦ (αw : ℂ)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  simpa only [strandCurrentPhasor_def, zero_mul, add_zero] using
    tendsto_const_nhds.add (hinv.mul_const (circulatingCurrentPhasor Nsh Zact ω k φA j))

/-- Vector form of the uniform current-sharing limit: as `α_w → ∞`, the strand current vector
`(I_{1,k}, ..., I_{Nsh,k})` converges in `Fin Nsh → ℂ` to the constant vector `I_{bundle,k} / Nsh`.
-/
theorem tendsto_strandCurrentPhasor_vec_atTop (Nsh : ℕ) (Zact ω : ℂ) (k : ℕ) (Ibundle : ℂ)
    (φA : Fin Nsh → ℂ) :
    Filter.Tendsto (fun αw : ℝ ↦ strandCurrentPhasor Nsh (αw : ℂ) Zact ω k Ibundle φA)
      Filter.atTop (nhds (fun _ ↦ Ibundle / (Nsh : ℂ))) :=
  tendsto_pi_nhds.mpr fun j ↦ tendsto_strandCurrentPhasor_atTop Nsh Zact ω k Ibundle φA j

end ClosedFormCurrents

end Papers.arxiv_2411_07235
