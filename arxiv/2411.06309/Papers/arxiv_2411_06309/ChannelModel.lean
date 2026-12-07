module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems",
   arXiv:2411.06309 (v2), https://arxiv.org/abs/2411.06309v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2411_06309.BlockBidiagonal

/-!
# Multiport Network Theory and Multi-RIS Channel Models

This module formalizes Sections II, III, and IV of Nerini–Gradoni–Clerckx (`arXiv:2411.06309v2`)
under standard Lean axioms: the `N`-port impedance partition (`N = N_T + L N_I + N_R`), the
Kirchhoff/Ohm derivation of the unilateral impedance channel, the block-admittance and cascade
expansions via Proposition 1, the perfect-matching reduction, the microwave scattering-matrix
mapping, the general `1 + L(L+1)/2`-path scattering model, and the obstructed multi-hop
physics-compliant and widely used channel models.

## Main declarations

* `Papers.arxiv_2411_06309.fullImpedanceMatrix`,
  `Papers.arxiv_2411_06309.IsReciprocalImpedance`: partitioned `N`-port impedance matrix and
  reciprocity characterization.
* `Papers.arxiv_2411_06309.channelImpedance`,
  `Papers.arxiv_2411_06309.mulVec_channelImpedance_of_circuitEqs`: unilateral multiport impedance
  channel and its circuit-law derivation `v_R = H v_T`.
* `Papers.arxiv_2411_06309.channelImpedance_eq_admittance_sum`,
  `Papers.arxiv_2411_06309.channelImpedance_eq_cascade`,
  `Papers.arxiv_2411_06309.channelImpedance_single_ris`: block-admittance expansion, explicit
  multi-hop impedance expansion, and `L = 1` specialization.
* `Papers.arxiv_2411_06309.channelImpedance_perfectMatching_eq`,
  `Papers.arxiv_2411_06309.scatteringMatrix`,
  `Papers.arxiv_2411_06309.inv_add_smul_one_eq_scatteringMatrix`: perfect-matching impedance
  simplification and scattering-to-impedance resolvent identity.
* `Papers.arxiv_2411_06309.channelPhysicsFull`, `Papers.arxiv_2411_06309.channelWidelyUsedFull`,
  `Papers.arxiv_2411_06309.channelPhysics`, `Papers.arxiv_2411_06309.channelWidelyUsed`:
  general and obstructed multi-hop physics-compliant vs. widely used channel matrices.
* `Papers.arxiv_2411_06309.diagPhase`, `Papers.arxiv_2411_06309.diagPhase_mem_unitaryGroup`:
  diagonal D-RIS phase-shift scattering matrix and unitarity certificate.

## Source correspondence

* `main.tex`: `\label{eq:Z}`, `\label{eq:Hprime}`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2411_06309

open scoped Matrix BigOperators

/-! ### Section II: Partitioned `N`-Port Network Impedance Matrix -/

section MultiportPartition

variable {N_T N_R L N_I : ℕ}

/-- Port index type `(Fin N_T ⊕ (Fin N_I × Fin L)) ⊕ Fin N_R` of the `N`-port wireless channel
network with `N = N_T + L N_I + N_R` ports. -/
abbrev PortIndex (N_T N_I L N_R : ℕ) : Type :=
  (Fin N_T ⊕ (Fin N_I × Fin L)) ⊕ Fin N_R

/-- Total port count of `PortIndex N_T N_I L N_R` equals `N_T + L * N_I + N_R`. -/
theorem card_portIndex :
    Fintype.card (PortIndex N_T N_I L N_R) = N_T + L * N_I + N_R := by
  simp only [PortIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Three-by-three block-partitioned `N`-port impedance matrix `Z` across transmitter (`T`),
multi-RIS (`I`), and receiver (`R`) ports. -/
def fullImpedanceMatrix
    (Z_TT : Matrix (Fin N_T) (Fin N_T) ℂ)
    (Z_TI : Matrix (Fin N_T) (Fin N_I × Fin L) ℂ)
    (Z_TR : Matrix (Fin N_T) (Fin N_R) ℂ)
    (Z_IT : Matrix (Fin N_I × Fin L) (Fin N_T) ℂ)
    (Z_II : Matrix (Fin N_I × Fin L) (Fin N_I × Fin L) ℂ)
    (Z_IR : Matrix (Fin N_I × Fin L) (Fin N_R) ℂ)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Matrix (Fin N_R) (Fin N_I × Fin L) ℂ)
    (Z_RR : Matrix (Fin N_R) (Fin N_R) ℂ) :
    Matrix (PortIndex N_T N_I L N_R) (PortIndex N_T N_I L N_R) ℂ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks Z_TT Z_TI Z_IT Z_II)
    (Matrix.of fun i j ↦ match i with
      | Sum.inl iT => Z_TR iT j
      | Sum.inr iI => Z_IR iI j)
    (Matrix.of fun i j ↦ match j with
      | Sum.inl jT => Z_RT i jT
      | Sum.inr jI => Z_RI i jI)
    Z_RR

/-- Cross-block reciprocity condition `Z_TR = Z_RTᵀ`, `Z_TI = Z_ITᵀ`, and `Z_IR = Z_RIᵀ`. -/
def IsReciprocalImpedance
    (Z_TI : Matrix (Fin N_T) (Fin N_I × Fin L) ℂ)
    (Z_TR : Matrix (Fin N_T) (Fin N_R) ℂ)
    (Z_IT : Matrix (Fin N_I × Fin L) (Fin N_T) ℂ)
    (Z_IR : Matrix (Fin N_I × Fin L) (Fin N_R) ℂ)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Matrix (Fin N_R) (Fin N_I × Fin L) ℂ) : Prop :=
  Z_TR = Z_RTᵀ ∧ Z_TI = Z_ITᵀ ∧ Z_IR = Z_RIᵀ

@[simp]
lemma isReciprocalImpedance_iff
    (Z_TI : Matrix (Fin N_T) (Fin N_I × Fin L) ℂ)
    (Z_TR : Matrix (Fin N_T) (Fin N_R) ℂ)
    (Z_IT : Matrix (Fin N_I × Fin L) (Fin N_T) ℂ)
    (Z_IR : Matrix (Fin N_I × Fin L) (Fin N_R) ℂ)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Matrix (Fin N_R) (Fin N_I × Fin L) ℂ) :
    IsReciprocalImpedance Z_TI Z_TR Z_IT Z_IR Z_RT Z_RI ↔
      Z_TR = Z_RTᵀ ∧ Z_TI = Z_ITᵀ ∧ Z_IR = Z_RIᵀ := by
  rfl

/-- Symmetry of the full `N`-port impedance matrix is equivalent to symmetry of the diagonal array
blocks together with `IsReciprocalImpedance`. -/
theorem transpose_fullImpedanceMatrix_eq_self_iff
    (Z_TT : Matrix (Fin N_T) (Fin N_T) ℂ)
    (Z_TI : Matrix (Fin N_T) (Fin N_I × Fin L) ℂ)
    (Z_TR : Matrix (Fin N_T) (Fin N_R) ℂ)
    (Z_IT : Matrix (Fin N_I × Fin L) (Fin N_T) ℂ)
    (Z_II : Matrix (Fin N_I × Fin L) (Fin N_I × Fin L) ℂ)
    (Z_IR : Matrix (Fin N_I × Fin L) (Fin N_R) ℂ)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Matrix (Fin N_R) (Fin N_I × Fin L) ℂ)
    (Z_RR : Matrix (Fin N_R) (Fin N_R) ℂ) :
    (fullImpedanceMatrix Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR)ᵀ =
      fullImpedanceMatrix Z_TT Z_TI Z_TR Z_IT Z_II Z_IR Z_RT Z_RI Z_RR ↔
      Z_TTᵀ = Z_TT ∧ Z_IIᵀ = Z_II ∧ Z_RRᵀ = Z_RR ∧
        IsReciprocalImpedance Z_TI Z_TR Z_IT Z_IR Z_RT Z_RI := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      exact congrArg (fun M ↦ M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))) h
    · ext i j
      exact congrArg (fun M ↦ M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j))) h
    · ext i j
      exact congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) h
    · ext i j
      exact (congrArg (fun M ↦ M (Sum.inl (Sum.inl i)) (Sum.inr j)) h).symm
    · ext i j
      exact (congrArg (fun M ↦ M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j))) h).symm
    · ext i j
      exact (congrArg (fun M ↦ M (Sum.inl (Sum.inr i)) (Sum.inr j)) h).symm
  · rintro ⟨hTT, hII, hRR, hTR, hTI, hIR⟩
    ext i j
    rcases i with ((iT | iI) | iR) <;> rcases j with ((jT | jI) | jR)
    · simpa [fullImpedanceMatrix] using congrFun (congrFun hTT iT) jT
    · simp [fullImpedanceMatrix, hTI]
    · simp [fullImpedanceMatrix, hTR]
    · simp [fullImpedanceMatrix, hTI]
    · simpa [fullImpedanceMatrix] using congrFun (congrFun hII iI) jI
    · simp [fullImpedanceMatrix, hIR]
    · simp [fullImpedanceMatrix, hTR]
    · simp [fullImpedanceMatrix, hIR]
    · simpa [fullImpedanceMatrix] using congrFun (congrFun hRR iR) jR

end MultiportPartition

/-! ### Section III: Unilateral Multiport Channel Model and Block-Cascade Expansion -/

private lemma isUnit_det_of_mul_eq_one_complex {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (hR : M * N = 1) : IsUnit M.det := by
  have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hR, Matrix.det_one]
  exact ⟨⟨M.det, N.det, hdet, by rw [mul_comm, hdet]⟩, rfl⟩

private lemma matrix_inv_mul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : M⁻¹ * M = 1 := by
  rcases hM with ⟨u, rfl⟩
  exact Matrix.nonsing_inv_mul u.val (isUnit_det_of_mul_eq_one_complex (Units.mul_inv u))

private lemma matrix_inv_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℂ))⁻¹ = c⁻¹ • (1 : Matrix n n ℂ) := by
  have hmul : (c • (1 : Matrix n n ℂ)) * (c⁻¹ • (1 : Matrix n n ℂ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]
  have hLinv : (c • (1 : Matrix n n ℂ))⁻¹ * (c • (1 : Matrix n n ℂ)) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_of_mul_eq_one_complex hmul)
  calc
    (c • (1 : Matrix n n ℂ))⁻¹
        = (c • (1 : Matrix n n ℂ))⁻¹ * ((c • 1) * (c⁻¹ • 1)) := by rw [hmul, Matrix.mul_one]
    _ = ((c • (1 : Matrix n n ℂ))⁻¹ * (c • 1)) * (c⁻¹ • 1) := (Matrix.mul_assoc _ _ _).symm
    _ = c⁻¹ • (1 : Matrix n n ℂ) := by rw [hLinv, Matrix.one_mul]

section MultiportChannel

variable {N_T N_R L N_I : ℕ}

/-- Multiport channel matrix under the unilateral approximation (`Z_{TI} = 0`, `Z_{TR} = 0`,
`Z_{IR} = 0`):
`H = Z₀ (Z₀ I + Z_RR)⁻¹ (Z_RT - Z_RI (Z_I + Z_II)⁻¹ Z_IT) Z_TT⁻¹`. -/
noncomputable def channelImpedance (Z₀ : ℂ)
    (Z_TT : Matrix (Fin N_T) (Fin N_T) ℂ)
    (Z_RR : Matrix (Fin N_R) (Fin N_R) ℂ)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (Z_II : Matrix (Fin N_I × Fin L) (Fin N_I × Fin L) ℂ)
    (Z_I : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ) : Matrix (Fin N_R) (Fin N_T) ℂ :=
  Z₀ • (Z₀ • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) + Z_RR)⁻¹ *
    (Z_RT - rowBlock Z_RI * (Matrix.blockDiagonal Z_I + Z_II)⁻¹ * colBlock Z_IT) * Z_TT⁻¹

lemma channelImpedance_def (Z₀ : ℂ)
    (Z_TT : Matrix (Fin N_T) (Fin N_T) ℂ)
    (Z_RR : Matrix (Fin N_R) (Fin N_R) ℂ)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (Z_II : Matrix (Fin N_I × Fin L) (Fin N_I × Fin L) ℂ)
    (Z_I : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ) :
    channelImpedance Z₀ Z_TT Z_RR Z_RT Z_RI Z_II Z_I Z_IT =
      Z₀ • (Z₀ • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) + Z_RR)⁻¹ *
        (Z_RT - rowBlock Z_RI * (Matrix.blockDiagonal Z_I + Z_II)⁻¹ * colBlock Z_IT) * Z_TT⁻¹ := by
  rfl

/-- Derivation of `v_R = H v_T` from the `N`-port Kirchhoff/Ohm equations
`(v_T, v_I, v_R) = Z (i_T, i_I, i_R)` under the unilateral approximation (`Z_{TI} = 0`,
`Z_{TR} = 0`, `Z_{IR} = 0`), RIS load `v_I = -Z_I i_I`, and receiver load `v_R = -Z₀ i_R`. -/
theorem mulVec_channelImpedance_of_circuitEqs (Z₀ : ℂ)
    {Z_TT : Matrix (Fin N_T) (Fin N_T) ℂ} (hTT : IsUnit Z_TT)
    {Z_RR : Matrix (Fin N_R) (Fin N_R) ℂ} (hRR : IsUnit (Z₀ • 1 + Z_RR))
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (Z_II : Matrix (Fin N_I × Fin L) (Fin N_I × Fin L) ℂ)
    (Z_I : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hI : IsUnit (Matrix.blockDiagonal Z_I + Z_II))
    (Z_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    {v_T i_T : Fin N_T → ℂ} {v_I i_I : Fin N_I × Fin L → ℂ} {v_R i_R : Fin N_R → ℂ}
    (hvT : v_T = Z_TT *ᵥ i_T)
    (hvI : v_I = colBlock Z_IT *ᵥ i_T + Z_II *ᵥ i_I)
    (hvR : v_R = Z_RT *ᵥ i_T + rowBlock Z_RI *ᵥ i_I + Z_RR *ᵥ i_R)
    (hloadI : v_I = (-Matrix.blockDiagonal Z_I) *ᵥ i_I)
    (hloadR : v_R = -(Z₀ • i_R)) :
    v_R = channelImpedance Z₀ Z_TT Z_RR Z_RT Z_RI Z_II Z_I Z_IT *ᵥ v_T := by
  have hiT : i_T = Z_TT⁻¹ *ᵥ v_T := by
    rw [hvT, Matrix.mulVec_mulVec, matrix_inv_mul_of_isUnit hTT, Matrix.one_mulVec]
  have hloadI' : v_I = -(Matrix.blockDiagonal Z_I *ᵥ i_I) := by
    rw [hloadI, Matrix.neg_mulVec]
  have hvI' : -(Matrix.blockDiagonal Z_I *ᵥ i_I) = colBlock Z_IT *ᵥ i_T + Z_II *ᵥ i_I := by
    rw [← hloadI', hvI]
  have hsumI : (Matrix.blockDiagonal Z_I + Z_II) *ᵥ i_I = -(colBlock Z_IT *ᵥ i_T) := by
    rw [Matrix.add_mulVec]
    calc
      Matrix.blockDiagonal Z_I *ᵥ i_I + Z_II *ᵥ i_I
          = Matrix.blockDiagonal Z_I *ᵥ i_I +
              (colBlock Z_IT *ᵥ i_T + Z_II *ᵥ i_I) - colBlock Z_IT *ᵥ i_T := by abel
      _ = Matrix.blockDiagonal Z_I *ᵥ i_I +
            (-(Matrix.blockDiagonal Z_I *ᵥ i_I)) - colBlock Z_IT *ᵥ i_T := by rw [← hvI']
      _ = -(colBlock Z_IT *ᵥ i_T) := by abel
  have hiI : i_I = -((Matrix.blockDiagonal Z_I + Z_II)⁻¹ *ᵥ (colBlock Z_IT *ᵥ i_T)) := by
    have h := congrArg ((Matrix.blockDiagonal Z_I + Z_II)⁻¹ *ᵥ ·) hsumI
    rw [Matrix.mulVec_mulVec, matrix_inv_mul_of_isUnit hI, Matrix.one_mulVec,
      Matrix.mulVec_neg] at h
    exact h
  have hZ₀R : Z₀ • v_R + Z_RR *ᵥ v_R =
      Z₀ • ((Z_RT - rowBlock Z_RI * (Matrix.blockDiagonal Z_I + Z_II)⁻¹ * colBlock Z_IT) *ᵥ
        i_T) := by
    have hiR : Z₀ • i_R = -v_R := by rw [hloadR, neg_neg]
    have hZRR : Z₀ • (Z_RR *ᵥ i_R) = -(Z_RR *ᵥ v_R) := by
      rw [← Matrix.mulVec_smul, hiR, Matrix.mulVec_neg]
    calc
      Z₀ • v_R + Z_RR *ᵥ v_R
          = Z₀ • (Z_RT *ᵥ i_T + rowBlock Z_RI *ᵥ i_I + Z_RR *ᵥ i_R) + Z_RR *ᵥ v_R := by rw [hvR]
      _ = Z₀ • (Z_RT *ᵥ i_T + rowBlock Z_RI *ᵥ i_I) + (Z₀ • (Z_RR *ᵥ i_R) + Z_RR *ᵥ v_R) := by
            simp [smul_add, add_assoc]
      _ = Z₀ • (Z_RT *ᵥ i_T + rowBlock Z_RI *ᵥ i_I) := by rw [hZRR, neg_add_cancel, add_zero]
      _ = Z₀ • ((Z_RT - rowBlock Z_RI * (Matrix.blockDiagonal Z_I + Z_II)⁻¹ * colBlock Z_IT) *ᵥ
            i_T) := by
            rw [hiI, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mul_assoc,
              ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_eq_add_neg]
  have hLHS : (Z₀ • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) + Z_RR) *ᵥ v_R =
      Z₀ • v_R + Z_RR *ᵥ v_R := by
    ext r
    simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Matrix.one_apply]
  rw [← hLHS] at hZ₀R
  have hfin := congrArg ((Z₀ • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) + Z_RR)⁻¹ *ᵥ ·) hZ₀R
  rw [Matrix.mulVec_mulVec, matrix_inv_mul_of_isUnit hRR, Matrix.one_mulVec] at hfin
  rw [hfin, channelImpedance_def, hiT]
  simp only [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  ext r
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Expansion of `channelImpedance` in terms of the diagonal and strictly lower-triangular blocks
of `Ȳ = (Z_I + Z_II)⁻¹` when `Ȳ` is block lower triangular. -/
theorem channelImpedance_eq_admittance_sum
    (Z₀ : ℂ)
    (Z_TT : Matrix (Fin N_T) (Fin N_T) ℂ)
    (Z_RR : Matrix (Fin N_R) (Fin N_R) ℂ)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (Z_II : Matrix (Fin N_I × Fin L) (Fin N_I × Fin L) ℂ)
    (Z_I : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (hLower : ∀ i j : Fin L, i < j → blockEntry (Matrix.blockDiagonal Z_I + Z_II)⁻¹ i j = 0) :
    let Ybar := (Matrix.blockDiagonal Z_I + Z_II)⁻¹
    channelImpedance Z₀ Z_TT Z_RR Z_RT Z_RI Z_II Z_I Z_IT =
      Z₀ • (Z₀ • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) + Z_RR)⁻¹ *
        (Z_RT
          - ∑ ℓ : Fin L, Z_RI ℓ * blockEntry Ybar ℓ ℓ * Z_IT ℓ
          - ∑ ℓ : Fin L, Z_RI ℓ *
              ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
                blockEntry Ybar ℓ k * Z_IT k) * Z_TT⁻¹ := by
  dsimp only
  rw [channelImpedance_def, rowBlock_mul_matrix_mul_colBlock]
  congr 2
  have hsplit (ℓ : Fin L) :
      ∑ k : Fin L, Z_RI ℓ * blockEntry (Matrix.blockDiagonal Z_I + Z_II)⁻¹ ℓ k * Z_IT k =
        Z_RI ℓ * blockEntry (Matrix.blockDiagonal Z_I + Z_II)⁻¹ ℓ ℓ * Z_IT ℓ +
        Z_RI ℓ * ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
          blockEntry (Matrix.blockDiagonal Z_I + Z_II)⁻¹ ℓ k * Z_IT k := by
    rw [Matrix.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ), Finset.sum_filter]
    congr 1
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
    have hself :
        (if ℓ < ℓ then
          Z_RI ℓ * (blockEntry (Matrix.blockDiagonal Z_I + Z_II)⁻¹ ℓ ℓ * Z_IT ℓ) else 0) = 0 := by
      simp
    rw [hself, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : k ≠ ℓ := (Finset.mem_erase.mp hk).1
    by_cases hkl : k < ℓ
    · simp only [hkl, ↓reduceIte, Matrix.mul_assoc]
    · have hlt : ℓ < k := lt_of_le_of_ne (not_lt.mp hkl) hk_ne.symm
      simp only [hkl, ↓reduceIte, hLower ℓ k hlt, Matrix.mul_zero, Matrix.zero_mul]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sub_add_eq_sub_sub]

/-- Under Assumptions 2 and 3 (`Z_{i,j} = 0` for `i < j` and for `i - j ≥ 2`), `Z_I + Z_II` is
`blockLowerBidiag (fun ℓ ↦ Z_I ℓ + Z_II_diag ℓ) Z_sub`, expanding `channelImpedance` into the
explicit cascade impedance formula. -/
theorem channelImpedance_eq_cascade
    (Z₀ : ℂ)
    (Z_TT : Matrix (Fin N_T) (Fin N_T) ℂ)
    (Z_RR : Matrix (Fin N_R) (Fin N_R) ℂ)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (Z_II_diag : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_sub : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_I : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (hD : ∀ ℓ : Fin L, IsUnit (Z_I ℓ + Z_II_diag ℓ)) :
    channelImpedance Z₀ Z_TT Z_RR Z_RT Z_RI (blockLowerBidiag Z_II_diag Z_sub) Z_I Z_IT =
      Z₀ • (Z₀ • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) + Z_RR)⁻¹ *
        (Z_RT
          - ∑ ℓ : Fin L, Z_RI ℓ * (Z_I ℓ + Z_II_diag ℓ)⁻¹ * Z_IT ℓ
          - ∑ ℓ : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
              ((-1 : ℂ) ^ (ℓ.1 - k.1)) •
                (Z_RI ℓ * (Z_I ℓ + Z_II_diag ℓ)⁻¹ *
                  descProd (fun p ↦ if hp : p < L - 1 then
                    Z_sub ⟨p, hp⟩ * (Z_I ⟨p, by omega⟩ + Z_II_diag ⟨p, by omega⟩)⁻¹ else 1)
                    k.1 (ℓ.1 - k.1) *
                  Z_IT k)) * Z_TT⁻¹ := by
  have hinv := (blockLowerBidiag_isUnit_and_inv (fun ℓ ↦ Z_I ℓ + Z_II_diag ℓ) Z_sub hD).2.2
  rw [channelImpedance_def, blockDiagonal_add_blockLowerBidiag, hinv,
    rowBlock_mul_matrix_mul_colBlock]
  congr 2
  have hsplit (ℓ : Fin L) :
      ∑ k : Fin L,
        Z_RI ℓ * blockEntry (blockLowerBidiagInv (fun m ↦ (Z_I m + Z_II_diag m)⁻¹) Z_sub) ℓ k *
          Z_IT k =
        Z_RI ℓ * (Z_I ℓ + Z_II_diag ℓ)⁻¹ * Z_IT ℓ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
          ((-1 : ℂ) ^ (ℓ.1 - k.1)) •
            (Z_RI ℓ * (Z_I ℓ + Z_II_diag ℓ)⁻¹ *
              descProd (fun p ↦ if hp : p < L - 1 then
                Z_sub ⟨p, hp⟩ * (Z_I ⟨p, by omega⟩ + Z_II_diag ⟨p, by omega⟩)⁻¹ else 1)
                k.1 (ℓ.1 - k.1) *
              Z_IT k) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ), Finset.sum_filter]
    congr 1
    · simp
    · symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
      have hself :
          (if ℓ < ℓ then
            ((-1 : ℂ) ^ (ℓ.1 - ℓ.1)) •
              (Z_RI ℓ * (Z_I ℓ + Z_II_diag ℓ)⁻¹ *
                descProd (fun p ↦ if hp : p < L - 1 then
                  Z_sub ⟨p, hp⟩ * (Z_I ⟨p, by omega⟩ + Z_II_diag ⟨p, by omega⟩)⁻¹ else 1)
                  ℓ.1 (ℓ.1 - ℓ.1) *
                Z_IT ℓ)
          else 0) = 0 := by
        simp
      rw [hself, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ ℓ := (Finset.mem_erase.mp hk).1
      by_cases hkl : k < ℓ
      · simp only [hkl, ↓reduceIte, blockEntry_blockLowerBidiagInv,
          blockLowerBidiagInvBlock_gt _ _ hkl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      · have hlt : ℓ < k := lt_of_le_of_ne (not_lt.mp hkl) hk_ne.symm
        simp only [hkl, ↓reduceIte, blockEntry_blockLowerBidiagInv,
          blockLowerBidiagInvBlock_lt _ _ hlt, Matrix.mul_zero, Matrix.zero_mul]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sub_add_eq_sub_sub]

/-- Single-RIS (`L = 1`) specialization of the cascade impedance channel model. -/
theorem channelImpedance_single_ris
    (Z₀ : ℂ)
    (Z_TT : Matrix (Fin N_T) (Fin N_T) ℂ)
    (Z_RR : Matrix (Fin N_R) (Fin N_R) ℂ)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Fin 1 → Matrix (Fin N_R) (Fin N_I) ℂ)
    (Z_II_diag : Fin 1 → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_sub : Fin 0 → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_I : Fin 1 → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_IT : Fin 1 → Matrix (Fin N_I) (Fin N_T) ℂ)
    (hD : IsUnit (Z_I 0 + Z_II_diag 0)) :
    channelImpedance Z₀ Z_TT Z_RR Z_RT Z_RI (blockLowerBidiag Z_II_diag Z_sub) Z_I Z_IT =
      Z₀ • (Z₀ • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) + Z_RR)⁻¹ *
        (Z_RT - Z_RI 0 * (Z_I 0 + Z_II_diag 0)⁻¹ * Z_IT 0) * Z_TT⁻¹ := by
  have hD' : ∀ ℓ : Fin 1, IsUnit (Z_I ℓ + Z_II_diag ℓ) := fun ℓ ↦ by
    rw [Fin.eq_zero ℓ]; exact hD
  rw [channelImpedance_eq_cascade Z₀ Z_TT Z_RR Z_RT Z_RI Z_II_diag Z_sub Z_I Z_IT hD']
  have hsubempty :
      ∑ ℓ : Fin 1, ∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ k < ℓ),
        ((-1 : ℂ) ^ (ℓ.1 - k.1)) •
          (Z_RI ℓ * (Z_I ℓ + Z_II_diag ℓ)⁻¹ *
            descProd (fun p ↦ if hp : p < 1 - 1 then
              Z_sub ⟨p, hp⟩ * (Z_I ⟨p, by omega⟩ + Z_II_diag ⟨p, by omega⟩)⁻¹ else 1)
              k.1 (ℓ.1 - k.1) *
            Z_IT k) = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    exfalso
    have hklt : k < ℓ := (Finset.mem_filter.mp hk).2
    omega
  rw [hsubempty, sub_zero, Fin.sum_univ_one]

end MultiportChannel

/-! ### Section IV: Perfect Matching, Scattering Transformation, and Multi-Hop Channels -/

section ScatteringModel

variable {N_T N_R L N_I : ℕ}

/-- Under Assumptions 4 and 5 (`Z_TT = Z₀ I`, `Z_RR = Z₀ I`, and `Z_{II,ℓ} = Z₀ I` for all `ℓ`),
the cascade impedance channel simplifies to the `(1 / (2 Z₀))`-scaled impedance expansion. -/
theorem channelImpedance_perfectMatching_eq
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (Z_sub : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_I : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (hI : ∀ ℓ : Fin L, IsUnit (Z_I ℓ + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ))) :
    channelImpedance Z₀ (Z₀ • 1) (Z₀ • 1) Z_RT Z_RI
        (blockLowerBidiag (fun _ ↦ Z₀ • 1) Z_sub) Z_I Z_IT =
      (1 / (2 * Z₀)) •
        (Z_RT
          - ∑ ℓ : Fin L, Z_RI ℓ * (Z_I ℓ + Z₀ • 1)⁻¹ * Z_IT ℓ
          - ∑ ℓ : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
              ((-1 : ℂ) ^ (ℓ.1 - k.1)) •
                (Z_RI ℓ * (Z_I ℓ + Z₀ • 1)⁻¹ *
                  descProd (fun p ↦ if hp : p < L - 1 then
                    Z_sub ⟨p, hp⟩ * (Z_I ⟨p, by omega⟩ + Z₀ • 1)⁻¹ else 1)
                    k.1 (ℓ.1 - k.1) *
                  Z_IT k)) := by
  have h2Z₀ : 2 * Z₀ ≠ 0 := mul_ne_zero two_ne_zero hZ₀
  have hTT : (Z₀ • (1 : Matrix (Fin N_T) (Fin N_T) ℂ))⁻¹ = Z₀⁻¹ • 1 :=
    matrix_inv_smul_one hZ₀
  have hRR : (Z₀ • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) + Z₀ • 1)⁻¹ = (2 * Z₀)⁻¹ • 1 := by
    have hadd : Z₀ • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) + Z₀ • 1 = (2 * Z₀) • 1 := by
      rw [← add_smul, two_mul]
    rw [hadd]
    exact matrix_inv_smul_one h2Z₀
  rw [channelImpedance_eq_cascade Z₀ (Z₀ • 1) (Z₀ • 1) Z_RT Z_RI
    (fun _ ↦ Z₀ • 1) Z_sub Z_I Z_IT hI, hRR, hTT]
  rw [smul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1
  field_simp [hZ₀]

/-- Microwave scattering matrix `Θ = (Z_I + Z₀ I)⁻¹ (Z_I - Z₀ I)` associated with a reconfigurable
impedance matrix `Z_I` at reference impedance `Z₀`. -/
noncomputable def scatteringMatrix (Z₀ : ℂ) (Z_I : Matrix (Fin N_I) (Fin N_I) ℂ) :
    Matrix (Fin N_I) (Fin N_I) ℂ :=
  (Z_I + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ))⁻¹ *
    (Z_I - Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ))

lemma scatteringMatrix_def (Z₀ : ℂ) (Z_I : Matrix (Fin N_I) (Fin N_I) ℂ) :
    scatteringMatrix Z₀ Z_I =
      (Z_I + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ))⁻¹ *
        (Z_I - Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ)) := by
  rfl

/-- Scattering-to-impedance resolvent identity `(Z_I + Z₀ I)⁻¹ = -(1 / (2 Z₀)) (Θ - I)`. -/
lemma inv_add_smul_one_eq_scatteringMatrix {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {Z_I : Matrix (Fin N_I) (Fin N_I) ℂ}
    (hInv : IsUnit (Z_I + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ))) :
    (Z_I + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ))⁻¹ =
      (-(1 / (2 * Z₀))) • (scatteringMatrix Z₀ Z_I - 1) := by
  have hΘ : scatteringMatrix Z₀ Z_I =
      1 - (2 * Z₀) • (Z_I + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ))⁻¹ := by
    rw [scatteringMatrix_def]
    have hsplit : Z_I - Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ) =
        (Z_I + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ)) -
          (2 * Z₀) • (1 : Matrix (Fin N_I) (Fin N_I) ℂ) := by
      ext i j; simp; ring
    rw [hsplit, Matrix.mul_sub, matrix_inv_mul_of_isUnit hInv, Matrix.mul_smul, Matrix.mul_one]
  rw [hΘ]
  ext i j
  simp
  field_simp [hZ₀]

/-- General physics-compliant channel model with perfect matching and no mutual coupling across
all `1 + L(L+1)/2` propagation paths. -/
noncomputable def channelPhysicsFull
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (H_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) : Matrix (Fin N_R) (Fin N_T) ℂ :=
  H_RT
    + ∑ ℓ : Fin L, H_RI ℓ * (Θ ℓ - 1) * H_IT ℓ
    + ∑ ℓ : Fin L, H_RI ℓ * (Θ ℓ - 1) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
          descProd (fun p ↦ if hp : p < L - 1 then H_hop ⟨p, hp⟩ * (Θ ⟨p, by omega⟩ - 1) else 1)
            k.1 (ℓ.1 - k.1) *
          H_IT k

lemma channelPhysicsFull_def
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (H_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelPhysicsFull H_RT H_RI H_IT H_hop Θ =
      H_RT
        + ∑ ℓ : Fin L, H_RI ℓ * (Θ ℓ - 1) * H_IT ℓ
        + ∑ ℓ : Fin L, H_RI ℓ * (Θ ℓ - 1) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
              descProd (fun p ↦ if hp : p < L - 1 then
                H_hop ⟨p, hp⟩ * (Θ ⟨p, by omega⟩ - 1) else 1) k.1 (ℓ.1 - k.1) *
              H_IT k := by
  rfl

/-- Widely used full-path channel model obtained by omitting RIS structural scattering
(replacing `Θ ℓ - I` with `Θ ℓ`). -/
noncomputable def channelWidelyUsedFull
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (H_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) : Matrix (Fin N_R) (Fin N_T) ℂ :=
  H_RT
    + ∑ ℓ : Fin L, H_RI ℓ * Θ ℓ * H_IT ℓ
    + ∑ ℓ : Fin L, H_RI ℓ * Θ ℓ *
        ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
          descProd (fun p ↦ if hp : p < L - 1 then H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1)
            k.1 (ℓ.1 - k.1) *
          H_IT k

lemma channelWidelyUsedFull_def
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (H_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelWidelyUsedFull H_RT H_RI H_IT H_hop Θ =
      H_RT
        + ∑ ℓ : Fin L, H_RI ℓ * Θ ℓ * H_IT ℓ
        + ∑ ℓ : Fin L, H_RI ℓ * Θ ℓ *
            ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
              descProd (fun p ↦ if hp : p < L - 1 then
                H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) k.1 (ℓ.1 - k.1) *
              H_IT k := by
  rfl

/-- Multi-hop physics-compliant channel model (for `L ≥ 1`) when the transmitter connects only to
RIS `1` (index `0`) and the receiver connects only to RIS `L` (index `L - 1`). -/
noncomputable def channelPhysics {L : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) : Matrix (Fin N_R) (Fin N_T) ℂ :=
  H_RI_L * (Θ ⟨L - 1, by omega⟩ - 1) *
    descProd (fun p ↦ if hp : p < L - 1 then
      H_hop ⟨p, hp⟩ * (Θ ⟨p, by omega⟩ - 1) else 1) 0 (L - 1) *
    H_IT_1

lemma channelPhysics_def {L : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelPhysics hL H_RI_L H_hop H_IT_1 Θ =
      H_RI_L * (Θ ⟨L - 1, by omega⟩ - 1) *
        descProd (fun p ↦ if hp : p < L - 1 then
          H_hop ⟨p, hp⟩ * (Θ ⟨p, by omega⟩ - 1) else 1) 0 (L - 1) *
        H_IT_1 := by
  rfl

/-- Widely used multi-hop channel model (omitting RIS structural scattering). -/
noncomputable def channelWidelyUsed {L : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) : Matrix (Fin N_R) (Fin N_T) ℂ :=
  H_RI_L * Θ ⟨L - 1, by omega⟩ *
    descProd (fun p ↦ if hp : p < L - 1 then
      H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 (L - 1) *
    H_IT_1

lemma channelWidelyUsed_def {L : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ =
      H_RI_L * Θ ⟨L - 1, by omega⟩ *
        descProd (fun p ↦ if hp : p < L - 1 then
          H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 (L - 1) *
        H_IT_1 := by
  rfl

/-- Notice that `channelPhysicsFull` equals `channelWidelyUsedFull` applied to shifted matrices
`Θ ℓ - I`. -/
lemma channelPhysicsFull_eq_channelWidelyUsedFull_sub_one
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (H_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelPhysicsFull H_RT H_RI H_IT H_hop Θ =
      channelWidelyUsedFull H_RT H_RI H_IT H_hop (fun ℓ ↦ Θ ℓ - 1) := by
  rfl

/-- `channelPhysics` equals `channelWidelyUsed` applied to shifted matrices `Θ ℓ - I`. -/
lemma channelPhysics_eq_channelWidelyUsed_sub_one {L : ℕ} (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelPhysics hL H_RI_L H_hop H_IT_1 Θ =
      channelWidelyUsed hL H_RI_L H_hop H_IT_1 (fun ℓ ↦ Θ ℓ - 1) := by
  rfl

private lemma descProd_impedance_to_scattering {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    (Z_sub : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_I : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hI : ∀ ℓ : Fin L, IsUnit (Z_I ℓ + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ)))
    (k m : ℕ) (hkm : k + m < L) :
    descProd (fun p ↦ if hp : p < L - 1 then
      Z_sub ⟨p, hp⟩ * (Z_I ⟨p, by omega⟩ + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ))⁻¹ else 1)
      k m =
      ((-1 : ℂ) ^ m) •
        descProd (fun p ↦ if hp : p < L - 1 then
          ((1 / (2 * Z₀)) • Z_sub ⟨p, hp⟩) *
            (scatteringMatrix Z₀ (Z_I ⟨p, by omega⟩) - 1) else 1) k m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hkm' : k + m < L := by omega
    have hkl : k + m < L - 1 := by omega
    rw [descProd_succ_left, descProd_succ_left, ih hkm']
    simp only [hkl, ↓reduceDIte]
    rw [inv_add_smul_one_eq_scatteringMatrix hZ₀ (hI ⟨k + m, hkm'⟩)]
    have hstep :
        (Z_sub ⟨k + m, hkl⟩ *
          ((-(1 / (2 * Z₀))) • (scatteringMatrix Z₀ (Z_I ⟨k + m, hkm'⟩) - 1))) =
        (-1 : ℂ) • (((1 / (2 * Z₀)) • Z_sub ⟨k + m, hkl⟩) *
          (scatteringMatrix Z₀ (Z_I ⟨k + m, hkm'⟩) - 1)) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1; ring
    rw [hstep, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ', neg_one_mul]

/-- Substitution of the scattering transformation `Θ_ℓ = (Z_{I,ℓ} + Z₀ I)⁻¹ (Z_{I,ℓ} - Z₀ I)` and
normalized impedance links `H = Z / (2 Z₀)` converts the perfectly matched impedance model into
`channelPhysicsFull`. -/
theorem channelImpedance_perfectMatching_eq_channelPhysicsFull
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    (Z_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (Z_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (Z_sub : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_I : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (hI : ∀ ℓ : Fin L, IsUnit (Z_I ℓ + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ))) :
    channelImpedance Z₀ (Z₀ • 1) (Z₀ • 1) Z_RT Z_RI
        (blockLowerBidiag (fun _ ↦ Z₀ • 1) Z_sub) Z_I Z_IT =
      channelPhysicsFull ((1 / (2 * Z₀)) • Z_RT)
        (fun ℓ ↦ (1 / (2 * Z₀)) • Z_RI ℓ) (fun ℓ ↦ (1 / (2 * Z₀)) • Z_IT ℓ)
        (fun p ↦ (1 / (2 * Z₀)) • Z_sub p) (fun ℓ ↦ scatteringMatrix Z₀ (Z_I ℓ)) := by
  rw [channelImpedance_perfectMatching_eq hZ₀ Z_RT Z_RI Z_sub Z_I Z_IT hI]
  simp only [smul_sub, channelPhysicsFull_def]
  have hdiag : (1 / (2 * Z₀)) • ∑ ℓ : Fin L, Z_RI ℓ * (Z_I ℓ + Z₀ • 1)⁻¹ * Z_IT ℓ =
      -(∑ ℓ : Fin L, ((1 / (2 * Z₀)) • Z_RI ℓ) * (scatteringMatrix Z₀ (Z_I ℓ) - 1) *
        ((1 / (2 * Z₀)) • Z_IT ℓ)) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [inv_add_smul_one_eq_scatteringMatrix hZ₀ (hI ℓ)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← neg_smul]
    congr 1
    field_simp [hZ₀]
  have hoff : (1 / (2 * Z₀)) •
      ∑ ℓ : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
        ((-1 : ℂ) ^ (ℓ.1 - k.1)) •
          (Z_RI ℓ * (Z_I ℓ + Z₀ • 1)⁻¹ *
            descProd (fun p ↦ if hp : p < L - 1 then
              Z_sub ⟨p, hp⟩ * (Z_I ⟨p, by omega⟩ + Z₀ • 1)⁻¹ else 1) k.1 (ℓ.1 - k.1) *
            Z_IT k) =
      -(∑ ℓ : Fin L, ((1 / (2 * Z₀)) • Z_RI ℓ) * (scatteringMatrix Z₀ (Z_I ℓ) - 1) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
          descProd (fun p ↦ if hp : p < L - 1 then
            ((1 / (2 * Z₀)) • Z_sub ⟨p, hp⟩) *
              (scatteringMatrix Z₀ (Z_I ⟨p, by omega⟩) - 1) else 1) k.1 (ℓ.1 - k.1) *
            ((1 / (2 * Z₀)) • Z_IT k)) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.smul_sum, Matrix.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < ℓ := (Finset.mem_filter.mp hk).2
    have hklen : k.1 + (ℓ.1 - k.1) < L := by omega
    rw [inv_add_smul_one_eq_scatteringMatrix hZ₀ (hI ℓ),
      descProd_impedance_to_scattering hZ₀ Z_sub Z_I hI k.1 (ℓ.1 - k.1) hklen]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← neg_smul, Matrix.mul_assoc]
    congr 1
    have hpow : (-1 : ℂ) ^ (ℓ.1 - k.1) * (-1 : ℂ) ^ (ℓ.1 - k.1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (1 / (2 * Z₀)) * ((-1 : ℂ) ^ (ℓ.1 - k.1) * ((-1 : ℂ) ^ (ℓ.1 - k.1) * -(1 / (2 * Z₀))))
          = -(((1 / (2 * Z₀)) * (1 / (2 * Z₀))) *
              ((-1 : ℂ) ^ (ℓ.1 - k.1) * (-1 : ℂ) ^ (ℓ.1 - k.1))) := by ring
      _ = -((1 / (2 * Z₀)) * (1 / (2 * Z₀))) := by rw [hpow, mul_one]
  rw [hdiag, hoff]
  abel

/-- Counting the `1 + L(L+1)/2` additive propagation paths in `channelPhysicsFull`. -/
theorem path_count_channelPhysicsFull (L : ℕ) :
    1 + L + ∑ ℓ : Fin L, (Finset.univ.filter (fun k : Fin L ↦ k < ℓ)).card =
      1 + L * (L + 1) / 2 := by
  have hfilt (ℓ : Fin L) :
      (Finset.univ.filter (fun k : Fin L ↦ k < ℓ)).card = ℓ.1 := by
    rw [← Finset.card_range ℓ.1]
    refine Finset.card_bij (fun (k : Fin L) _ ↦ k.1)
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun b hb ↦ ⟨⟨b, lt_trans (Finset.mem_range.mp hb) ℓ.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hb⟩, rfl⟩)
  simp_rw [hfilt]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) L]
  have hsum2 : ∀ n : ℕ, (n + ∑ i ∈ Finset.range n, i) * 2 = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        (n + 1 + (∑ i ∈ Finset.range n, i + n)) * 2
            = (n + ∑ i ∈ Finset.range n, i) * 2 + 2 * n + 2 := by ring
        _ = n * (n + 1) + 2 * n + 2 := by rw [ih]
        _ = (n + 1) * (n + 1 + 1) := by ring
  rw [add_assoc, ← hsum2 L, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- Two-RIS (`L = 2`) specialization of the general physics-compliant model `channelPhysicsFull`. -/
theorem channelPhysicsFull_two_ris
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (H_RI : Fin 2 → Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_IT : Fin 2 → Matrix (Fin N_I) (Fin N_T) ℂ)
    (H_hop : Fin 1 → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin 2 → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelPhysicsFull H_RT H_RI H_IT H_hop Θ =
      H_RT
        + H_RI 0 * (Θ 0 - 1) * H_IT 0
        + H_RI 1 * (Θ 1 - 1) * H_IT 1
        + H_RI 1 * (Θ 1 - 1) * H_hop 0 * (Θ 0 - 1) * H_IT 0 := by
  rw [channelPhysicsFull_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : Finset.univ.filter (fun k : Fin 2 ↦ k < 0) = ∅ := by
    ext k; simp
  have h1 : Finset.univ.filter (fun k : Fin 2 ↦ k < 1) = {0} := by
    ext k; fin_cases k <;> simp
  rw [h0, h1, Finset.sum_empty, Matrix.mul_zero, zero_add, Finset.sum_singleton]
  simp [Matrix.mul_assoc]
  abel

/-- Two-RIS (`L = 2`) specialization of the widely used full-path model `channelWidelyUsedFull`. -/
theorem channelWidelyUsedFull_two_ris
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (H_RI : Fin 2 → Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_IT : Fin 2 → Matrix (Fin N_I) (Fin N_T) ℂ)
    (H_hop : Fin 1 → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin 2 → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelWidelyUsedFull H_RT H_RI H_IT H_hop Θ =
      H_RT
        + H_RI 0 * Θ 0 * H_IT 0
        + H_RI 1 * Θ 1 * H_IT 1
        + H_RI 1 * Θ 1 * H_hop 0 * Θ 0 * H_IT 0 := by
  rw [channelWidelyUsedFull_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : Finset.univ.filter (fun k : Fin 2 ↦ k < 0) = ∅ := by
    ext k; simp
  have h1 : Finset.univ.filter (fun k : Fin 2 ↦ k < 1) = {0} := by
    ext k; fin_cases k <;> simp
  rw [h0, h1, Finset.sum_empty, Matrix.mul_zero, zero_add, Finset.sum_singleton]
  simp [Matrix.mul_assoc]
  abel

/-- Reduction of `channelWidelyUsedFull` to the multi-hop channel `channelWidelyUsed` when the
direct link and intermediate Tx/Rx links are obstructed (Assumption 6). -/
theorem channelWidelyUsedFull_eq_channelWidelyUsed_of_obstructed {L : ℕ} (hL : 1 ≤ L)
    (H_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hIT : ∀ ℓ : Fin L, ℓ.1 ≠ 0 → H_IT ℓ = 0)
    (hRI : ∀ ℓ : Fin L, ℓ.1 ≠ L - 1 → H_RI ℓ = 0) :
    channelWidelyUsedFull 0 H_RI H_IT H_hop Θ =
      channelWidelyUsed hL (H_RI ⟨L - 1, by omega⟩) H_hop (H_IT ⟨0, hL⟩) Θ := by
  rw [channelWidelyUsedFull_def, zero_add]
  let last : Fin L := ⟨L - 1, by omega⟩
  let first : Fin L := ⟨0, hL⟩
  have hmiddle : ∑ ℓ : Fin L, H_RI ℓ * Θ ℓ * H_IT ℓ =
      if L = 1 then H_RI last * Θ last * H_IT first else 0 := by
    by_cases hL1 : L = 1
    · subst hL1
      simp [first, last]
    · simp only [hL1, ↓reduceIte]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      by_cases hℓ : ℓ.1 = 0
      · have hne : ℓ.1 ≠ L - 1 := by omega
        rw [hRI ℓ hne, Matrix.zero_mul, Matrix.zero_mul]
      · rw [hIT ℓ hℓ, Matrix.mul_zero]
  have houter :
      ∑ ℓ : Fin L, H_RI ℓ * Θ ℓ *
        ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < ℓ),
          descProd (fun p ↦ if hp : p < L - 1 then
            H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) k.1 (ℓ.1 - k.1) *
          H_IT k =
      if L = 1 then 0 else
        H_RI last * Θ last *
          descProd (fun p ↦ if hp : p < L - 1 then
            H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 (L - 1) *
          H_IT first := by
    by_cases hL1 : L = 1
    · subst hL1
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      have hflt : Finset.univ.filter (fun k : Fin 1 ↦ k < ℓ) = ∅ := by
        ext k; simp [Fin.eq_zero ℓ, Fin.eq_zero k]
      rw [hflt, Finset.sum_empty, Matrix.mul_zero]
    · simp only [hL1, ↓reduceIte]
      rw [Finset.sum_eq_single last]
      · have hfirst_lt : first < last := Fin.lt_def.mpr (by simp [first, last]; omega)
        have hsum_k :
            ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k < last),
              descProd (fun p ↦ if hp : p < L - 1 then
                H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) k.1 (last.1 - k.1) *
                H_IT k =
              descProd (fun p ↦ if hp : p < L - 1 then
                H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 (L - 1) *
                H_IT first := by
          rw [Finset.sum_eq_single first]
          · simp [first, last]
          · intro k _ hk0
            have hkval : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
            rw [hIT k hkval, Matrix.mul_zero]
          · intro hf
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ first, hfirst_lt⟩) hf
        rw [hsum_k]
        simp only [Matrix.mul_assoc]
      · intro ℓ _ hℓlast
        have hne : ℓ.1 ≠ L - 1 := fun h ↦ hℓlast (Fin.ext h)
        rw [hRI ℓ hne, Matrix.zero_mul, Matrix.zero_mul]
      · intro hl; exact absurd (Finset.mem_univ last) hl
  rw [hmiddle, houter]
  by_cases hL1 : L = 1
  · subst hL1
    simp [channelWidelyUsed_def, first, last]
  · simp [hL1, channelWidelyUsed_def, first, last]

/-- Reduction of `channelPhysicsFull` to the multi-hop channel `channelPhysics` under Assumption 6
(obstructed direct link and obstructed intermediate Tx/Rx links). -/
theorem channelPhysicsFull_eq_channelPhysics_of_obstructed {L : ℕ} (hL : 1 ≤ L)
    (H_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hIT : ∀ ℓ : Fin L, ℓ.1 ≠ 0 → H_IT ℓ = 0)
    (hRI : ∀ ℓ : Fin L, ℓ.1 ≠ L - 1 → H_RI ℓ = 0) :
    channelPhysicsFull 0 H_RI H_IT H_hop Θ =
      channelPhysics hL (H_RI ⟨L - 1, by omega⟩) H_hop (H_IT ⟨0, hL⟩) Θ := by
  rw [channelPhysicsFull_eq_channelWidelyUsedFull_sub_one,
    channelPhysics_eq_channelWidelyUsed_sub_one]
  exact channelWidelyUsedFull_eq_channelWidelyUsed_of_obstructed hL H_RI H_IT H_hop
    (fun ℓ ↦ Θ ℓ - 1) hIT hRI

/-- Multi-hop impedance formula under Assumption 6 and perfect matching:
`H = -((-1)^{L-1} / (2 Z₀)) Z_{RI,L} (Z_{I,L} + Z₀ I)⁻¹`
`  * ∏_{ℓ=L-1}^{1} (Z_{ℓ+1,ℓ} (Z_{I,ℓ} + Z₀ I)⁻¹) Z_{IT,1}`. -/
theorem channelImpedance_obstructed_eq {L : ℕ} (hL : 1 ≤ L)
    {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    (Z_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (Z_sub : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_I : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Z_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (hI : ∀ ℓ : Fin L, IsUnit (Z_I ℓ + Z₀ • (1 : Matrix (Fin N_I) (Fin N_I) ℂ))) :
    channelImpedance Z₀ (Z₀ • 1) (Z₀ • 1) 0
        (fun ℓ ↦ if ℓ.1 = L - 1 then Z_RI_L else 0)
        (blockLowerBidiag (fun _ ↦ Z₀ • 1) Z_sub)
        Z_I
        (fun ℓ ↦ if ℓ.1 = 0 then Z_IT_1 else 0) =
      (-((-1 : ℂ) ^ (L - 1) / (2 * Z₀))) •
        (Z_RI_L * (Z_I ⟨L - 1, by omega⟩ + Z₀ • 1)⁻¹ *
          descProd (fun p ↦ if hp : p < L - 1 then
            Z_sub ⟨p, hp⟩ * (Z_I ⟨p, by omega⟩ + Z₀ • 1)⁻¹ else 1) 0 (L - 1) *
          Z_IT_1) := by
  let Z_RI : Fin L → Matrix (Fin N_R) (Fin N_I) ℂ :=
    fun ℓ ↦ if ℓ.1 = L - 1 then Z_RI_L else 0
  let Z_IT : Fin L → Matrix (Fin N_I) (Fin N_T) ℂ :=
    fun ℓ ↦ if ℓ.1 = 0 then Z_IT_1 else 0
  change channelImpedance Z₀ (Z₀ • 1) (Z₀ • 1) 0 Z_RI
      (blockLowerBidiag (fun _ ↦ Z₀ • 1) Z_sub) Z_I Z_IT = _
  have h1 := channelImpedance_perfectMatching_eq_channelPhysicsFull hZ₀ 0 Z_RI Z_sub Z_I Z_IT hI
  rw [smul_zero] at h1
  have h2 := channelPhysicsFull_eq_channelPhysics_of_obstructed hL
    (fun ℓ ↦ (1 / (2 * Z₀)) • Z_RI ℓ)
    (fun ℓ ↦ (1 / (2 * Z₀)) • Z_IT ℓ)
    (fun p ↦ (1 / (2 * Z₀)) • Z_sub p)
    (fun ℓ ↦ scatteringMatrix Z₀ (Z_I ℓ))
    (fun ℓ hℓ ↦ by simp [Z_IT, hℓ])
    (fun ℓ hℓ ↦ by simp [Z_RI, hℓ])
  rw [h1, h2, channelPhysics_def]
  have hRIlast : Z_RI ⟨L - 1, by omega⟩ = Z_RI_L := by simp [Z_RI]
  have hITfirst : Z_IT ⟨0, hL⟩ = Z_IT_1 := by simp [Z_IT]
  rw [hRIlast, hITfirst, inv_add_smul_one_eq_scatteringMatrix hZ₀ (hI ⟨L - 1, by omega⟩),
    descProd_impedance_to_scattering hZ₀ Z_sub Z_I hI 0 (L - 1) (by omega)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  congr 1
  have hpow : (-1 : ℂ) ^ (L - 1) * (-1 : ℂ) ^ (L - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (1 / (2 * Z₀)) * (1 / (2 * Z₀))
        = ((-1 : ℂ) ^ (L - 1) * (-1 : ℂ) ^ (L - 1)) *
            ((1 / (2 * Z₀)) * (1 / (2 * Z₀))) := by rw [hpow, one_mul]
    _ = -((-1 : ℂ) ^ (L - 1) / (2 * Z₀)) *
          ((-1 : ℂ) ^ (L - 1) * -(1 / (2 * Z₀))) := by ring

/-! ### Diagonal RIS (D-RIS) Scattering Matrices -/

/-- Diagonal RIS (D-RIS) scattering matrix `diag(e^{j θ_1}, ..., e^{j θ_n})`. -/
noncomputable def diagPhase {n : ℕ} (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (θ k : ℂ))

lemma diagPhase_def {n : ℕ} (θ : Fin n → ℝ) :
    diagPhase θ = Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (θ k : ℂ)) := by
  rfl

@[simp]
lemma diagPhase_apply_self {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    diagPhase θ k k = Complex.exp (Complex.I * (θ k : ℂ)) := by
  simp [diagPhase]

lemma diagPhase_apply_of_ne {n : ℕ} (θ : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    diagPhase θ i j = 0 := by
  simp [diagPhase, hij]

/-- Every D-RIS phase-shift matrix `diagPhase θ` belongs to `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem diagPhase_mem_unitaryGroup {n : ℕ} (θ : Fin n → ℝ) :
    diagPhase θ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hunit (k : Fin n) :
      (starRingEnd ℂ) (Complex.exp (Complex.I * (θ k : ℂ))) *
        Complex.exp (Complex.I * (θ k : ℂ)) = 1 := by
    rw [← Complex.exp_conj]
    simp [← Complex.exp_add]
  rw [Matrix.mem_unitaryGroup_iff']
  change (diagPhase θ)ᴴ * diagPhase θ = 1
  rw [diagPhase_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa [Pi.star_apply] using hunit i
  · simp [hij]

end ScatteringModel

end Papers.arxiv_2411_06309
