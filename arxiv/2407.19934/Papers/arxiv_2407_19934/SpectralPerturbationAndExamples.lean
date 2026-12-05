module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Bagheri Bardi, Taher Yazdanpanah, Milos
   Dakovic, Ljubisa Stankovic, "Graph Fourier Transform Enhancement through Envelope
   Extensions", arXiv:2407.19934 (v1), https://arxiv.org/abs/2407.19934. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2407_19934.Defs
public import Papers.arxiv_2407_19934.FrameworkAndConvolution

import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Perturbation and Weighted Cyclic Examples

Formalization of Section II.B, Example `ex10`, and Example `ex6` of *Graph Fourier Transform
Enhancement through Envelope Extensions* (`arXiv:2407.19934v1`) inside
`namespace Papers.arxiv_2407_19934` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Section II.B (`SpectralPerturbation`)**:
  `neg_sub_eigendecomp_eq`, `mulVec_col_sub_smul_col_eq`, `erratum_spectral_col_sign_false`,
  `eigendecomp_smul`, `spectralErrorDelta_smul`, `spectralErrorSmallDelta_smul`,
  `l2CondNumber_smul_eq`, `spectralErrorSmallDelta_le_spectralErrorDelta`,
  `exists_norm_sub_le_l2CondNumber_mul_of_extension_mulVec`,
  `exists_norm_sub_le_l2CondNumber_mul_of_extension_hasEigenvalue`.
- **Example `ex10` (`Ex10WeightedCyclic`)**:
  `l2_opNorm_invNormDFT`, `l2CondNumber_invNormDFT`, `charpoly_weightedCyclicMatrix`,
  `weightedCyclicEigVecMatrix_eq_diag_mul_invNormDFT`, `isUnit_weightedCyclicEigVecMatrix`,
  `weightedCyclicMatrix_mul_eigVec`, `weightedCyclicMatrix_eq_eigVec_mul_diag_mul_inv`,
  `weightedCyclicEigVal_ne_zero`, `weightedCyclicEigVal_injective`,
  `spectralErrorDelta_weightedCyclic`, `spectralErrorSmallDelta_weightedCyclic`,
  `spectralErrorDelta_unweightedCyclic`, `spectralErrorSmallDelta_unweightedCyclic`,
  `l2CondNumber_weightedCyclic_of_le_one`, `l2CondNumber_weightedCyclic_of_one_le`,
  `erratum_ex10_cond_gt_one_false`, `l2CondNumber_weightedCyclic_16_bounds`.
- **Example `ex6` (`Ex6WeightedConvolution`)**:
  `weightedCyclicConv`, `weightedCyclicConv_isConvolutionProduct`,
  `dspCyclicConv_impulse`, `weightedCyclicConv_impulse_eq_smul_diag_dspCyclicConv`,
  `weightedCyclicConv_impulse`, `weightedCyclicConv_one_eq_dspCyclicConv`,
  `erratum_ex6_sqrt_factor_false`, `erratum_ex6_ne_dspCyclicConv_of_ne_one`.

## Source correspondence

- `Invertibility.tex`:
  - Section II.B (L420–L472), Example `ex10` (L474–L539), Example `ex6` (L619–L635).

## Formalization Notes

- `erratum_spectral_col_sign_false` (L443): `A w_k - λ_k w_k = -(Q w_k)` rather than `Q w_k`.
- `erratum_ex10_cond_gt_one_false` (L524): `κ(V_w) = 1 / w^((N-1)/N)` requires `w ≤ 1`; for
  `w ≥ 1`, `κ(V_w) = w^((N-1)/N)`.
- `erratum_ex6_sqrt_factor_false` and `erratum_ex6_ne_dspCyclicConv_of_ne_one` (L629–L634):
  impulse cyclic convolution carries `(√N)⁻¹` rather than `√N`, and wrap-around sums `m + n ≥ N`
  in `δ[m] ⋆_w δ[n]` pick up `w⁻¹`, so `⋆_w ≠ *` whenever `w ≠ 1` and `N ≥ 2`.
-/

public section

namespace Papers.arxiv_2407_19934

open scoped BigOperators Matrix InnerProductSpace
attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedRing
attribute [local instance] Matrix.instL2OpNormedSpace
attribute [local instance] Matrix.instCStarRing

/-! ### Section II.B: Spectral Components, Error Indices `(δ_V, Δ_V)`, and Bauer–Fike -/

section SpectralPerturbation

private lemma mul_col_eq {V : Type*} [Fintype V] (M Vmat : Matrix V V ℂ) (k : V) :
    (M * Vmat).col k = M *ᵥ Vmat.col k := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma mul_diagonal_col_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Vmat : Matrix V V ℂ) (d : V → ℂ) (k : V) :
    (Vmat * Matrix.diagonal d).col k = d k • Vmat.col k := by
  ext i
  simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]

/-- Eigendecomposition perturbation identity (Eq. (437)): if `A_e = A + Q` and
`A_e * Vmat = Vmat * diagonal d`, then `-(A * Vmat - Vmat * diagonal d) = Q * Vmat`. -/
theorem neg_sub_eigendecomp_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A A_e Q Vmat : Matrix V V ℂ} {d : V → ℂ}
    (hAe : A_e = A + Q) (hdiag : A_e * Vmat = Vmat * Matrix.diagonal d) :
    -(A * Vmat - Vmat * Matrix.diagonal d) = Q * Vmat := by
  rw [hAe, Matrix.add_mul] at hdiag
  calc
    -(A * Vmat - Vmat * Matrix.diagonal d)
        = Vmat * Matrix.diagonal d - A * Vmat := by abel
    _ = (A * Vmat + Q * Vmat) - A * Vmat := by rw [← hdiag]
    _ = Q * Vmat := by simp

/-- Column eigenvector discrepancy formula: for every column `k`,
`A *ᵥ Vmat.col k - d k • Vmat.col k = -(Q *ᵥ Vmat.col k)`. -/
theorem mulVec_col_sub_smul_col_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A A_e Q Vmat : Matrix V V ℂ} {d : V → ℂ}
    (hAe : A_e = A + Q) (hdiag : A_e * Vmat = Vmat * Matrix.diagonal d) (k : V) :
    A *ᵥ Vmat.col k - d k • Vmat.col k = -(Q *ᵥ Vmat.col k) := by
  have hcol := congr_arg (fun M : Matrix V V ℂ ↦ M.col k)
    (neg_sub_eigendecomp_eq hAe hdiag)
  change -((A * Vmat).col k - (Vmat * Matrix.diagonal d).col k) = (Q * Vmat).col k at hcol
  rw [mul_col_eq, mul_diagonal_col_eq, mul_col_eq] at hcol
  rw [← hcol, neg_neg]

/-- **Erratum 3 (`Invertibility.tex` L443)**: the column-wise discrepancy equation omits a
minus sign, writing `A w_k - λ_k w_k = Q w_k` rather than `-(Q w_k)`. Even for the `2 × 2`
line digraph `S` and its unweighted cyclic extension `C`, the unsigned form fails. -/
theorem erratum_spectral_col_sign_false :
    ∃ (A A_e Q Vmat : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ) (k : Fin 2),
      A = lineShiftMatrix 2 ∧ IsUnit Vmat ∧ A_e = A + Q ∧
        A_e * Vmat = Vmat * Matrix.diagonal d ∧
        A *ᵥ Vmat.col k - d k • Vmat.col k ≠ Q *ᵥ Vmat.col k := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := lineShiftMatrix 2
  let A_e : Matrix (Fin 2) (Fin 2) ℂ := weightedCyclicMatrix 2 1
  let Q : Matrix (Fin 2) (Fin 2) ℂ := A_e - A
  let Vmat : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1
  let d : Fin 2 → ℂ := ![1, -1]
  have hVunit : IsUnit Vmat := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [Vmat]
    norm_num
  have hAe : A_e = A + Q := by simp [Q]
  have hdiag : A_e * Vmat = Vmat * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [A_e, Vmat, d]
  have hne : A *ᵥ Vmat.col 0 - d 0 • Vmat.col 0 ≠ Q *ᵥ Vmat.col 0 := by
    intro heq
    have h1 := congr_fun heq 1
    rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    simp [A, A_e, Q, Vmat, d] at h1
    norm_num at h1
  exact ⟨A, A_e, Q, Vmat, d, 0, rfl, hVunit, hAe, hdiag, hne⟩

/-- Scaling an eigenvector matrix `Vmat` by `ε : ℂ` preserves `A_e * (ε • Vmat) = (ε • Vmat) * D`
(Eq. (460)). -/
theorem eigendecomp_smul {V : Type*} [Fintype V] [DecidableEq V]
    {A_e Vmat : Matrix V V ℂ} {d : V → ℂ} (ε : ℂ)
    (hdiag : A_e * Vmat = Vmat * Matrix.diagonal d) :
    A_e * (ε • Vmat) = (ε • Vmat) * Matrix.diagonal d := by
  rw [Matrix.mul_smul, Matrix.smul_mul, hdiag]

/-- Matrix spectral error scales linearly under eigenvector scaling:
`spectralErrorDelta Q (ε • Vmat) = ‖ε‖ * spectralErrorDelta Q Vmat`. -/
theorem spectralErrorDelta_smul {V : Type*} [Fintype V] [DecidableEq V]
    (Q Vmat : Matrix V V ℂ) (ε : ℂ) :
    spectralErrorDelta Q (ε • Vmat) = ‖ε‖ * spectralErrorDelta Q Vmat := by
  rw [spectralErrorDelta_def, spectralErrorDelta_def, Matrix.mul_smul, norm_smul]

/-- Column-wise spectral error scales linearly under eigenvector scaling:
`spectralErrorSmallDelta Q (ε • Vmat) = ‖ε‖ * spectralErrorSmallDelta Q Vmat`. -/
theorem spectralErrorSmallDelta_smul {V : Type*} [Fintype V]
    (Q Vmat : Matrix V V ℂ) (ε : ℂ) :
    spectralErrorSmallDelta Q (ε • Vmat) = ‖ε‖ * spectralErrorSmallDelta Q Vmat := by
  by_cases hV : (Finset.univ : Finset V).Nonempty
  · have : Nonempty V := ⟨hV.choose⟩
    simp only [spectralErrorSmallDelta_of_nonempty]
    have hcol (k : V) :
        ‖WithLp.toLp 2 (Q *ᵥ (ε • Vmat).col k)‖ =
          ‖ε‖ * ‖WithLp.toLp 2 (Q *ᵥ Vmat.col k)‖ := by
      have hsmul : Q *ᵥ (ε • Vmat).col k = ε • (Q *ᵥ Vmat.col k) := by
        rw [show (ε • Vmat).col k = ε • Vmat.col k from rfl, Matrix.mulVec_smul]
      rw [hsmul]
      exact norm_smul ε (WithLp.toLp 2 (Q *ᵥ Vmat.col k))
    simp_rw [hcol]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k hk ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j ↦ ‖WithLp.toLp 2 (Q *ᵥ Vmat.col j)‖) hk) (norm_nonneg ε)
    · obtain ⟨k₀, hk₀, hmax⟩ :=
        Finset.exists_mem_eq_sup' hV (fun j ↦ ‖WithLp.toLp 2 (Q *ᵥ Vmat.col j)‖)
      rw [hmax]
      exact Finset.le_sup' (f := fun j ↦ ‖ε‖ * ‖WithLp.toLp 2 (Q *ᵥ Vmat.col j)‖) hk₀
  · simp [spectralErrorSmallDelta_def, hV]

/-- Scaling by any nonzero `ε : ℂ` leaves `Matrix.l2CondNumber` invariant. -/
theorem l2CondNumber_smul_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Vmat : Matrix V V ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    Matrix.l2CondNumber (ε • Vmat) = Matrix.l2CondNumber Vmat :=
  Matrix.l2CondNumber_smul_of_ne_zero Vmat hε

/-- Column-wise discrepancy never exceeds the matrix operator discrepancy:
`spectralErrorSmallDelta Q Vmat ≤ spectralErrorDelta Q Vmat`. -/
theorem spectralErrorSmallDelta_le_spectralErrorDelta {V : Type*} [Fintype V] [DecidableEq V]
    (Q Vmat : Matrix V V ℂ) :
    spectralErrorSmallDelta Q Vmat ≤ spectralErrorDelta Q Vmat := by
  rw [spectralErrorDelta_def]
  by_cases hV : (Finset.univ : Finset V).Nonempty
  · have : Nonempty V := ⟨hV.choose⟩
    rw [spectralErrorSmallDelta_of_nonempty]
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    let e : EuclideanSpace ℂ V := PiLp.single 2 k (1 : ℂ)
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hmul : (Q * Vmat) *ᵥ (e : V → ℂ) = Q *ᵥ Vmat.col k := by
      rw [← mul_col_eq]
      ext i
      simp [e, Matrix.mulVec_single]
    have hle := (Q * Vmat).l2_opNorm_mulVec e
    rw [he, mul_one] at hle
    simpa [hmul] using hle
  · rw [spectralErrorSmallDelta_def]
    simp [hV, norm_nonneg]

/-- Bauer–Fike perturbation bound (`mulVec` form) for an admissible extension `A_e = A + Q`
with eigendecomposition `A_e = Vmat * diagonal d * Vmat⁻¹`. -/
theorem exists_norm_sub_le_l2CondNumber_mul_of_extension_mulVec {V : Type*} [Fintype V]
    [DecidableEq V] {A A_e Q Vmat : Matrix V V ℂ} {d : V → ℂ} (hV : IsUnit Vmat)
    (hAe : A_e = A + Q) (hdiag : A_e = Vmat * Matrix.diagonal d * Vmat⁻¹)
    {x : V → ℂ} {μ : ℂ} (hAx : A *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i : V, ‖μ - d i‖ ≤ Matrix.l2CondNumber Vmat * ‖Q‖ := by
  have hA : A_e + (-Q) = A := by rw [hAe]; simp
  have hEx : (A_e + (-Q)) *ᵥ x = μ • x := by rwa [hA]
  simpa [norm_neg] using
    Matrix.exists_norm_sub_le_l2CondNumber_mul_of_mulVec_eq_smul hV hdiag hEx hx

/-- Bauer–Fike perturbation bound (`HasEigenvalue` form) for an admissible extension `A_e = A + Q`
with eigendecomposition `A_e = Vmat * diagonal d * Vmat⁻¹`. -/
theorem exists_norm_sub_le_l2CondNumber_mul_of_extension_hasEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V] {A A_e Q Vmat : Matrix V V ℂ} {d : V → ℂ} (hV : IsUnit Vmat)
    (hAe : A_e = A + Q) (hdiag : A_e = Vmat * Matrix.diagonal d * Vmat⁻¹)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i : V, ‖μ - d i‖ ≤ Matrix.l2CondNumber Vmat * ‖Q‖ := by
  have hA : A_e + (-Q) = A := by rw [hAe]; simp
  have hμ' : Module.End.HasEigenvalue (Matrix.toLin' (A_e + (-Q))) μ := by rwa [hA]
  simpa [norm_neg] using
    Matrix.exists_norm_sub_le_l2CondNumber_mul_of_hasEigenvalue hV hdiag hμ'

end SpectralPerturbation

/-! ### Example `ex10`: Unweighted and Weighted Cyclic Extensions of the Line Digraph -/

section Ex10WeightedCyclic

/-- For `N ≠ 0`, `‖invNormDFT N‖ = 1`. -/
theorem l2_opNorm_invNormDFT (N : ℕ) [NeZero N] : ‖invNormDFT N‖ = 1 := by
  have hU : invNormDFT N ∈ Matrix.unitaryGroup (Fin N) ℂ := invNormDFT_mem_unitaryGroup N
  have hone : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  have hmul := congr_arg norm (Unitary.star_mul_self_of_mem hU)
  change ‖(invNormDFT N)ᴴ * invNormDFT N‖ = ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ at hmul
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, hone] at hmul
  nlinarith [norm_nonneg (invNormDFT N)]

/-- Eq. (484): the Euclidean condition number of `invNormDFT N` is `1`. -/
theorem l2CondNumber_invNormDFT (N : ℕ) [NeZero N] :
    Matrix.l2CondNumber (invNormDFT N) = 1 :=
  Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup (invNormDFT_mem_unitaryGroup N)

private lemma det_charmatrix_weightedCyclic_succ_aux (k : ℕ) (w : ℂ) :
    (weightedCyclicMatrix (k + 2) w).charmatrix.det =
      Polynomial.X ^ (k + 2) - Polynomial.C w := by
  let M : Matrix (Fin (k + 2)) (Fin (k + 2)) (Polynomial ℂ) :=
    (weightedCyclicMatrix (k + 2) w).charmatrix
  have hM00 : M 0 0 = Polynomial.X := by
    simp [M, Matrix.charmatrix_apply_eq]
  have hMlast : M (Fin.last (k + 1)) 0 = -Polynomial.C w := by
    have hne : Fin.last (k + 1) ≠ (0 : Fin (k + 2)) := by
      intro h
      have := congr_arg Fin.val h
      simp at this
    simp [M, hne]
  have hMmid : ∀ i : Fin (k + 2), i ≠ 0 → i ≠ Fin.last (k + 1) → M i 0 = 0 := by
    intro i hi0 hil
    have hi0' : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have hil' : (i : ℕ) ≠ k + 1 := fun h ↦ hil (Fin.ext h)
    simp [M, Matrix.charmatrix_apply_ne _ _ _ hi0, hil']
  have hsub0 : (M.submatrix (0 : Fin (k + 2)).succAbove Fin.succ).det =
      Polynomial.X ^ (k + 1) := by
    let B := M.submatrix (0 : Fin (k + 2)).succAbove Fin.succ
    have htri : B.IsUpperTriangular := by
      intro r c hcr
      have hrc : (c : ℕ) < (r : ℕ) := Fin.lt_def.mp hcr
      have hne : r.succ ≠ c.succ := fun h ↦ hcr.ne (Fin.succ_inj.mp h).symm
      have h1 : (c : ℕ) ≠ (r : ℕ) + 1 := by omega
      simp [B, M, Matrix.charmatrix_apply_ne _ _ _ hne, h1]
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ r : Fin (k + 1), B r r = Polynomial.X := fun r ↦ by
      simp [B, M, Fin.succAbove_zero, Matrix.charmatrix_apply_eq]
    simp [hdiag]
  have hsublast : (M.submatrix (Fin.last (k + 1)).succAbove Fin.succ).det =
      (-1 : Polynomial ℂ) ^ (k + 1) := by
    let B := M.submatrix (Fin.last (k + 1)).succAbove Fin.succ
    have htriT : Bᵀ.IsUpperTriangular := by
      intro c r hrc
      have hcr : (r : ℕ) < (c : ℕ) := Fin.lt_def.mp hrc
      have hne : r.castSucc ≠ c.succ := by
        intro h
        have hv : (r.castSucc : ℕ) = (c.succ : ℕ) :=
          congrArg (fun x : Fin (k + 2) ↦ (x : ℕ)) h
        rw [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      have h1 : (c : ℕ) ≠ (r : ℕ) := by omega
      simp [B, M, Matrix.charmatrix_apply_ne _ _ _ hne, h1]
    rw [← Matrix.det_transpose B, Matrix.det_of_isUpperTriangular htriT]
    have hdiag : ∀ r : Fin (k + 1), B r r = -1 := fun r ↦ by
      have hne : r.castSucc ≠ r.succ := by
        intro h
        have hv : (r.castSucc : ℕ) = (r.succ : ℕ) :=
          congrArg (fun x : Fin (k + 2) ↦ (x : ℕ)) h
        rw [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      simp [B, M, Matrix.charmatrix_apply_ne _ _ _ hne]
    simp [hdiag]
  change M.det = Polynomial.X ^ (k + 2) - Polynomial.C w
  rw [Matrix.det_succ_column_zero M]
  have hsplit :
      (∑ i : Fin (k + 2), (-1) ^ (i : ℕ) * M i 0 *
        (M.submatrix i.succAbove Fin.succ).det) =
      (-1) ^ (0 : ℕ) * M 0 0 * (M.submatrix (0 : Fin (k + 2)).succAbove Fin.succ).det +
        (-1) ^ (Fin.last (k + 1) : ℕ) * M (Fin.last (k + 1)) 0 *
          (M.submatrix (Fin.last (k + 1)).succAbove Fin.succ).det := by
    have hne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro h
      have hv := congr_arg Fin.val h
      simp at hv
    let g : Fin (k + 2) → Polynomial ℂ := fun i ↦
      (-1) ^ (i : ℕ) * M i 0 * (M.submatrix i.succAbove Fin.succ).det
    have h1 : g 0 + ∑ i ∈ Finset.univ.erase (0 : Fin (k + 2)), g i = ∑ i : Fin (k + 2), g i :=
      Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin (k + 2)))
    have h2 : g (Fin.last (k + 1)) +
        ∑ i ∈ (Finset.univ.erase (0 : Fin (k + 2))).erase (Fin.last (k + 1)), g i =
        ∑ i ∈ Finset.univ.erase (0 : Fin (k + 2)), g i :=
      Finset.add_sum_erase (Finset.univ.erase (0 : Fin (k + 2))) g
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
    have hrest :
        ∑ i ∈ (Finset.univ.erase (0 : Fin (k + 2))).erase (Fin.last (k + 1)), g i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 := Finset.mem_erase.mp hi
      have hi2 := Finset.mem_erase.mp hi1.2
      simp [g, hMmid i hi2.1 hi1.1]
    change ∑ i : Fin (k + 2), g i = g 0 + g (Fin.last (k + 1))
    rw [← h1, ← h2, hrest, add_zero]
  rw [hsplit, hM00, hsub0, hMlast, hsublast]
  simp only [pow_zero, one_mul, Fin.val_last]
  have hneg1 : (-1 : Polynomial ℂ) ^ (k + 1) * (-Polynomial.C w) * (-1) ^ (k + 1) =
      -Polynomial.C w := by
    calc
      (-1 : Polynomial ℂ) ^ (k + 1) * (-Polynomial.C w) * (-1) ^ (k + 1)
          = ((-1 : Polynomial ℂ) * (-1)) ^ (k + 1) * (-Polynomial.C w) := by
            rw [mul_pow]; ring
      _ = -Polynomial.C w := by norm_num
  rw [add_comm (Polynomial.X * Polynomial.X ^ (k + 1)), hneg1, sub_eq_neg_add]
  ring

/-- Characteristic polynomial of the `N × N` weighted cyclic backward shift `C_w` (`N ≠ 0`):
`(weightedCyclicMatrix N w).charpoly = Polynomial.X ^ N - Polynomial.C w`. -/
theorem charpoly_weightedCyclicMatrix (N : ℕ) [NeZero N] (w : ℂ) :
    (weightedCyclicMatrix N w).charpoly = Polynomial.X ^ N - Polynomial.C w := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    cases m with
    | zero =>
      change (weightedCyclicMatrix 1 w).charpoly = Polynomial.X ^ 1 - Polynomial.C w
      rw [Matrix.charpoly, Matrix.det_fin_one]
      simp [Matrix.charmatrix_apply_eq]
    | succ k =>
      exact det_charmatrix_weightedCyclic_succ_aux k w

/-- At `w = 1`, `weightedCyclicEigVecMatrix N 1` equals `invNormDFT N`. -/
theorem weightedCyclicEigVecMatrix_one_eq_invNormDFT (N : ℕ) :
    weightedCyclicEigVecMatrix N 1 = invNormDFT N := by
  ext r k
  rw [weightedCyclicEigVecMatrix_apply, weightedCyclicEigVal_def, invNormDFT_apply]
  simp only [Real.one_rpow, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
  congr 2
  ring

/-- Eq. (515): `V_w = E_w * 𝔉⁻¹` for every `N ≠ 0` and `0 ≤ w`. -/
theorem weightedCyclicEigVecMatrix_eq_diag_mul_invNormDFT (N : ℕ) [NeZero N] {w : ℝ}
    (hw : 0 ≤ w) :
    weightedCyclicEigVecMatrix N w = weightedCyclicWeightDiag N w * invNormDFT N := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext r k
  rw [weightedCyclicEigVecMatrix_apply, weightedCyclicEigVal_def,
    weightedCyclicWeightDiag_def, Matrix.diagonal_mul, invNormDFT_apply]
  rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hw,
    ← Complex.exp_nat_mul]
  have hexp : (r : ℕ) * (2 * Real.pi * Complex.I * k / N) =
      2 * Real.pi * Complex.I * r * k / N := by ring
  have hrpow : (1 : ℝ) / (N : ℝ) * (r : ℝ) = (r : ℝ) / (N : ℝ) := by ring
  rw [hexp, hrpow]
  ring

/-- Explicit inverse of the diagonal weight matrix `E_w` when `0 < w`. -/
theorem weightedCyclicWeightDiag_inv_eq (N : ℕ) {w : ℝ} (hw : 0 < w) :
    (weightedCyclicWeightDiag N w)⁻¹ =
      Matrix.diagonal fun r : Fin N ↦ ((w ^ (-((r : ℝ) / (N : ℝ))) : ℝ) : ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [weightedCyclicWeightDiag_def, Matrix.diagonal_mul_diagonal]
  ext r s
  by_cases hrs : r = s
  · subst hrs
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [← Complex.ofReal_mul, ← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  · simp [hrs]

/-- For `0 < w`, the diagonal weight matrix `E_w` is invertible. -/
theorem isUnit_weightedCyclicWeightDiag (N : ℕ) {w : ℝ} (hw : 0 < w) :
    IsUnit (weightedCyclicWeightDiag N w) := by
  rw [Matrix.isUnit_iff_isUnit_det, weightedCyclicWeightDiag_def, Matrix.det_diagonal]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hw _).ne'

/-- Explicit inverse of `V_w` for `N ≠ 0` and `0 < w`:
`(weightedCyclicEigVecMatrix N w)⁻¹ = normDFT N * (weightedCyclicWeightDiag N w)⁻¹`. -/
theorem inv_weightedCyclicEigVecMatrix_eq (N : ℕ) [NeZero N] {w : ℝ} (hw : 0 < w) :
    (weightedCyclicEigVecMatrix N w)⁻¹ =
      normDFT N * (weightedCyclicWeightDiag N w)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [weightedCyclicEigVecMatrix_eq_diag_mul_invNormDFT N hw.le, Matrix.mul_assoc,
    ← Matrix.mul_assoc (invNormDFT N) (normDFT N), invNormDFT_mul_normDFT, Matrix.one_mul]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_weightedCyclicWeightDiag N hw))

/-- For `N ≠ 0` and `0 < w`, `weightedCyclicEigVecMatrix N w` is invertible. -/
theorem isUnit_weightedCyclicEigVecMatrix (N : ℕ) [NeZero N] {w : ℝ} (hw : 0 < w) :
    IsUnit (weightedCyclicEigVecMatrix N w) := by
  rw [weightedCyclicEigVecMatrix_eq_diag_mul_invNormDFT N hw.le]
  exact (isUnit_weightedCyclicWeightDiag N hw).mul (isUnit_invNormDFT N)

/-- Eigenvector relation `C_w * V_w = V_w * D_w` for `N ≠ 0` and `0 < w`. -/
theorem weightedCyclicMatrix_mul_eigVec (N : ℕ) [NeZero N] {w : ℝ} (hw : 0 < w) :
    weightedCyclicMatrix N (w : ℂ) * weightedCyclicEigVecMatrix N w =
      weightedCyclicEigVecMatrix N w * weightedCyclicEigMatrix N w := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  ext i k
  rw [Matrix.mul_apply, weightedCyclicEigMatrix_def, Matrix.mul_diagonal]
  by_cases hi : (i : ℕ) + 1 < N
  · let j₀ : Fin N := ⟨(i : ℕ) + 1, hi⟩
    have hine : (i : ℕ) ≠ N - 1 := by omega
    rw [Finset.sum_eq_single j₀]
    · simp only [weightedCyclicMatrix_apply, j₀, ↓reduceIte, hine, false_and, add_zero, one_mul]
      rw [weightedCyclicEigVecMatrix_apply, weightedCyclicEigVecMatrix_apply]
      simp only [pow_succ, mul_assoc]
    · intro j _ hj
      have hjne : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj (Fin.ext h)
      simp [weightedCyclicMatrix_apply, hjne, hine]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · have hilast : (i : ℕ) = N - 1 := by omega
    rw [Finset.sum_eq_single (0 : Fin N)]
    · have h0ne : (0 : ℕ) ≠ N - 1 + 1 := by omega
      simp only [weightedCyclicMatrix_apply, Fin.val_zero, hilast, h0ne, ↓reduceIte, true_and,
        weightedCyclicEigVecMatrix_apply, pow_zero, mul_one]
      have hpow : (weightedCyclicEigVal N w k) ^ ((i : ℕ) + 1) = (w : ℂ) := by
        have hlen : (i : ℕ) + 1 = N := by omega
        rw [hlen, weightedCyclicEigVal_def, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
          ← Real.rpow_mul hw.le, one_div_mul_cancel hNpos.ne', Real.rpow_one,
          ← Complex.exp_nat_mul]
        have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * k / N) =
            ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hNne]
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [zero_add, mul_assoc, ← pow_succ, ← hilast, hpow]
      ring
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      have hj1 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
      simp [weightedCyclicMatrix_apply, hj0, hj1]
    · intro hm
      exact absurd (Finset.mem_univ _) hm

/-- Eq. (513): eigendecomposition `C_w = V_w * D_w * V_w⁻¹` for `N ≠ 0` and `0 < w`. -/
theorem weightedCyclicMatrix_eq_eigVec_mul_diag_mul_inv (N : ℕ) [NeZero N] {w : ℝ} (hw : 0 < w) :
    weightedCyclicMatrix N (w : ℂ) =
      weightedCyclicEigVecMatrix N w * weightedCyclicEigMatrix N w *
        (weightedCyclicEigVecMatrix N w)⁻¹ := by
  have hmul := congr_arg (· * (weightedCyclicEigVecMatrix N w)⁻¹)
    (weightedCyclicMatrix_mul_eigVec N hw)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_weightedCyclicEigVecMatrix N hw)
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet] using hmul

/-- Every eigenvalue `λ_k(w)` (`0 < w`) of `C_w` is nonzero. -/
theorem weightedCyclicEigVal_ne_zero (N : ℕ) {w : ℝ} (hw : 0 < w) (k : Fin N) :
    weightedCyclicEigVal N w k ≠ 0 := by
  rw [weightedCyclicEigVal_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hw _).ne')
    (Complex.exp_ne_zero _)

/-- The eigenvalues `k ↦ λ_k(w)` (`0 < w`) of `C_w` are pairwise distinct. -/
theorem weightedCyclicEigVal_injective (N : ℕ) [NeZero N] {w : ℝ} (hw : 0 < w) :
    Function.Injective (weightedCyclicEigVal N w) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  intro k l hkl
  rw [weightedCyclicEigVal_def, weightedCyclicEigVal_def] at hkl
  have hwr : ((w ^ ((1 : ℝ) / N) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hw _).ne'
  have hexp := mul_left_cancel₀ hwr hkl
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv : (k : ℂ) / N = (l : ℂ) / N + m := mul_left_cancel₀ h2piI <| by
    linear_combination hm
  have hint : (k : ℤ) - (l : ℤ) = (N : ℤ) * m := by
    exact_mod_cast (show (k : ℂ) - (l : ℂ) = (N : ℂ) * (m : ℂ) by
      have hk := congr_arg (· * (N : ℂ)) hdiv
      field_simp [hNne] at hk
      linear_combination hk)
  have hm0 : m = 0 := by nlinarith [Int.ofNat_lt.mpr k.isLt, Int.ofNat_lt.mpr l.isLt]
  rw [hm0, mul_zero] at hint
  exact Fin.ext (by omega)

/-- At `w = 1`, `weightedCyclicMatrix N 1` equals `cyclicBackwardShiftMatrix N`. -/
theorem weightedCyclicMatrix_one_eq_cyclicBackwardShiftMatrix (N : ℕ) [NeZero N] :
    weightedCyclicMatrix N 1 = cyclicBackwardShiftMatrix N :=
  (cyclicBackwardShiftMatrix_eq_weightedCyclic_one N).symm

private lemma perturbation_weightedCyclic_mul_weightDiag (N : ℕ) [NeZero N] (w : ℝ) :
    (weightedCyclicMatrix N (w : ℂ) - lineShiftMatrix N) * weightedCyclicWeightDiag N w =
      weightedCyclicMatrix N (w : ℂ) - lineShiftMatrix N := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hj : j = 0
    · subst hj
      simp [weightedCyclicMatrix_def, weightedCyclicWeightDiag_apply]
    · simp [weightedCyclicMatrix_def, hj]
  · intro r _ hrj
    simp [weightedCyclicWeightDiag_apply, hrj]
  · intro hm
    exact absurd (Finset.mem_univ j) hm

/-- Eq. (522): for `N ≠ 0` and `0 ≤ w`, `Δ_{V_w} = w`. -/
theorem spectralErrorDelta_weightedCyclic (N : ℕ) [NeZero N] {w : ℝ} (hw : 0 ≤ w) :
    spectralErrorDelta (weightedCyclicMatrix N (w : ℂ) - lineShiftMatrix N)
      (weightedCyclicEigVecMatrix N w) = w := by
  let Q : Matrix (Fin N) (Fin N) ℂ := weightedCyclicMatrix N (w : ℂ) - lineShiftMatrix N
  have hQV : Q * weightedCyclicEigVecMatrix N w = Q * invNormDFT N := by
    rw [weightedCyclicEigVecMatrix_eq_diag_mul_invNormDFT N hw, ← Matrix.mul_assoc,
      perturbation_weightedCyclic_mul_weightDiag N w]
  have hQnorm : ‖Q‖ = w := by
    have hGram : Qᴴ * Q = Matrix.diagonal fun j : Fin N ↦
        if j = 0 then ((w ^ 2 : ℝ) : ℂ) else 0 := by
      ext j l
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      by_cases hjl : j = l
      · subst hjl
        by_cases hj : j = 0
        · subst hj
          have hN : 0 < N := NeZero.pos N
          let last : Fin N := ⟨N - 1, by omega⟩
          rw [Finset.sum_eq_single last]
          · simp [Q, weightedCyclicMatrix_def, last]
            norm_cast
            ring
          · intro r _ hr
            have hrne : (r : ℕ) ≠ N - 1 := fun h ↦ hr (Fin.ext h)
            simp [Q, weightedCyclicMatrix_def, hrne]
          · intro hm
            exact absurd (Finset.mem_univ last) hm
        · rw [Finset.sum_eq_zero]
          · simp [hj]
          · intro r _
            simp [Q, weightedCyclicMatrix_def, hj]
      · refine Eq.trans (Finset.sum_eq_zero fun r _ ↦ ?_) (by simp [hjl])
        by_cases hj : j = 0
        · have hl : l ≠ 0 := fun h ↦ hjl (hj.trans h.symm)
          simp [Q, weightedCyclicMatrix_def, hl]
        · simp [Q, weightedCyclicMatrix_def, hj]
    have hsq : ‖Q‖ * ‖Q‖ = w * w := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hGram, Matrix.l2_opNorm_diagonal]
      have hpi : ‖fun j : Fin N ↦ if j = 0 then ((w ^ 2 : ℝ) : ℂ) else 0‖ = w ^ 2 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (sq_nonneg w)).mpr fun j ↦ ?_) ?_
        · split_ifs
          · simp [Complex.norm_real]
          · simp [sq_nonneg w]
        · have h0 := norm_le_pi_norm
            (fun j : Fin N ↦ if j = 0 then ((w ^ 2 : ℝ) : ℂ) else 0) (0 : Fin N)
          simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w)] using h0
      rw [hpi, sq]
    nlinarith [norm_nonneg Q, hw]
  have hU : invNormDFT N ∈ Matrix.unitaryGroup (Fin N) ℂ := invNormDFT_mem_unitaryGroup N
  have hunit : ‖Q * invNormDFT N‖ = ‖Q‖ := by
    change ‖Q * ((⟨invNormDFT N, hU⟩ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
      Matrix (Fin N) (Fin N) ℂ)‖ = ‖Q‖
    exact CStarRing.norm_mul_coe_unitary Q ⟨invNormDFT N, hU⟩
  rw [spectralErrorDelta_def, hQV, hunit, hQnorm]

/-- Eq. (523): for `N ≠ 0` and `0 ≤ w`, `δ_{V_w} = w / √N`. -/
theorem spectralErrorSmallDelta_weightedCyclic (N : ℕ) [NeZero N] {w : ℝ} (hw : 0 ≤ w) :
    spectralErrorSmallDelta (weightedCyclicMatrix N (w : ℂ) - lineShiftMatrix N)
      (weightedCyclicEigVecMatrix N w) = w / Real.sqrt N := by
  let Q : Matrix (Fin N) (Fin N) ℂ := weightedCyclicMatrix N (w : ℂ) - lineShiftMatrix N
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  have hcol (k : Fin N) :
      Q *ᵥ (weightedCyclicEigVecMatrix N w).col k =
        Pi.single last ((w : ℂ) * (Real.sqrt N : ℂ)⁻¹) := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_eq_single (0 : Fin N)]
    · by_cases hi : i = last
      · subst hi
        simp [Q, weightedCyclicMatrix_def, last, weightedCyclicEigVecMatrix_apply]
      · have hine : (i : ℕ) ≠ N - 1 := fun h ↦ hi (Fin.ext h)
        simp [Q, weightedCyclicMatrix_def, hine, hi]
    · intro j _ hj
      simp [Q, weightedCyclicMatrix_def, hj]
    · intro hm
      exact absurd (Finset.mem_univ (0 : Fin N)) hm
  have hnorm (k : Fin N) :
      ‖WithLp.toLp 2 (Q *ᵥ (weightedCyclicEigVecMatrix N w).col k)‖ = w / Real.sqrt N := by
    rw [hcol k]
    have hpt : WithLp.toLp 2 (Pi.single last ((w : ℂ) * (Real.sqrt N : ℂ)⁻¹)) =
        (PiLp.single 2 last ((w : ℂ) * (Real.sqrt N : ℂ)⁻¹) : EuclideanSpace ℂ (Fin N)) := by
      ext i
      simp [PiLp.single_apply, Pi.single_apply]
    rw [hpt, PiLp.norm_single, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hw, Real.norm_of_nonneg (Real.sqrt_nonneg N), div_eq_mul_inv]
  rw [spectralErrorSmallDelta_of_nonempty,
    show (fun k : Fin N ↦ ‖WithLp.toLp 2 (Q *ᵥ (weightedCyclicEigVecMatrix N w).col k)‖) =
      fun _ ↦ w / Real.sqrt N from funext hnorm]
  exact Finset.sup'_const Finset.univ_nonempty (w / Real.sqrt N)

/-- Eq. (482): for the unweighted cyclic extension (`N ≠ 0`), `Δ_{𝔉⁻¹} = 1`. -/
theorem spectralErrorDelta_unweightedCyclic (N : ℕ) [NeZero N] :
    spectralErrorDelta (weightedCyclicMatrix N 1 - lineShiftMatrix N) (invNormDFT N) = 1 := by
  simpa [weightedCyclicEigVecMatrix_one_eq_invNormDFT] using
    spectralErrorDelta_weightedCyclic N zero_le_one

/-- Eq. (483): for the unweighted cyclic extension (`N ≠ 0`), `δ_{𝔉⁻¹} = 1 / √N`. -/
theorem spectralErrorSmallDelta_unweightedCyclic (N : ℕ) [NeZero N] :
    spectralErrorSmallDelta (weightedCyclicMatrix N 1 - lineShiftMatrix N) (invNormDFT N) =
      1 / Real.sqrt N := by
  simpa [weightedCyclicEigVecMatrix_one_eq_invNormDFT] using
    spectralErrorSmallDelta_weightedCyclic N zero_le_one

private lemma l2_opNorm_weightedCyclicEigVecMatrix_eq_diag (N : ℕ) [NeZero N] {w : ℝ}
    (hw : 0 ≤ w) :
    ‖weightedCyclicEigVecMatrix N w‖ = ‖weightedCyclicWeightDiag N w‖ := by
  have hU : invNormDFT N ∈ Matrix.unitaryGroup (Fin N) ℂ := invNormDFT_mem_unitaryGroup N
  rw [weightedCyclicEigVecMatrix_eq_diag_mul_invNormDFT N hw]
  change ‖weightedCyclicWeightDiag N w *
    ((⟨invNormDFT N, hU⟩ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
      Matrix (Fin N) (Fin N) ℂ)‖ = ‖weightedCyclicWeightDiag N w‖
  exact CStarRing.norm_mul_coe_unitary _ ⟨invNormDFT N, hU⟩

private lemma l2_opNorm_inv_weightedCyclicEigVecMatrix_eq_diag_inv (N : ℕ) [NeZero N] {w : ℝ}
    (hw : 0 < w) :
    ‖(weightedCyclicEigVecMatrix N w)⁻¹‖ = ‖(weightedCyclicWeightDiag N w)⁻¹‖ := by
  have hU : normDFT N ∈ Matrix.unitaryGroup (Fin N) ℂ := normDFT_mem_unitaryGroup N
  rw [inv_weightedCyclicEigVecMatrix_eq N hw]
  change ‖((⟨normDFT N, hU⟩ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
    Matrix (Fin N) (Fin N) ℂ) * (weightedCyclicWeightDiag N w)⁻¹‖ =
    ‖(weightedCyclicWeightDiag N w)⁻¹‖
  exact CStarRing.norm_coe_unitary_mul ⟨normDFT N, hU⟩ _

private lemma rpow_fin_div_le_one {N : ℕ} {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (r : Fin N) :
    w ^ ((r : ℝ) / (N : ℝ)) ≤ 1 := by
  have hr : 0 ≤ (r : ℝ) / (N : ℝ) := by positivity
  calc
    w ^ ((r : ℝ) / (N : ℝ)) ≤ w ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hw hw1 hr
    _ = 1 := Real.rpow_zero w

private lemma fin_div_le_pred_div (N : ℕ) [NeZero N] (r : Fin N) :
    (r : ℝ) / (N : ℝ) ≤ ((N : ℝ) - 1) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hrle' : (r : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (r : ℕ) + 1 ≤ N := r.isLt
    have h2 : ((r : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  exact div_le_div_of_nonneg_right hrle' hNpos.le

/-- When `0 < w ≤ 1` (`N ≠ 0`), `V_w` is normalized: `‖V_w‖ = 1` (L519). -/
theorem l2_opNorm_weightedCyclicEigVecMatrix_of_le_one (N : ℕ) [NeZero N] {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) :
    ‖weightedCyclicEigVecMatrix N w‖ = 1 := by
  rw [l2_opNorm_weightedCyclicEigVecMatrix_eq_diag N hw.le, weightedCyclicWeightDiag_def,
    Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ ?_) ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _)]
    exact rpow_fin_div_le_one hw hw1 r
  · have h0 := norm_le_pi_norm (fun r : Fin N ↦ ((w ^ ((r : ℝ) / (N : ℝ)) : ℝ) : ℂ)) 0
    simpa [Real.rpow_zero] using h0

/-- When `0 < w ≤ 1` (`N ≠ 0`), `‖V_w⁻¹‖ = 1 / w ^ (((N : ℝ) - 1) / (N : ℝ))`. -/
theorem l2_opNorm_inv_weightedCyclicEigVecMatrix_of_le_one (N : ℕ) [NeZero N] {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) :
    ‖(weightedCyclicEigVecMatrix N w)⁻¹‖ = 1 / w ^ (((N : ℝ) - 1) / (N : ℝ)) := by
  have hNpos : 0 < N := NeZero.pos N
  let last : Fin N := ⟨N - 1, Nat.sub_lt hNpos zero_lt_one⟩
  have hlast : (last : ℝ) / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) := by
    change ((N - 1 : ℕ) : ℝ) / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ)
    rw [Nat.cast_sub (Nat.succ_le_of_lt hNpos), Nat.cast_one]
  have hinv_ge : 1 ≤ w⁻¹ := (one_le_inv₀ hw).mpr hw1
  have hval (r : Fin N) : w ^ (-((r : ℝ) / (N : ℝ))) = (w⁻¹) ^ ((r : ℝ) / (N : ℝ)) := by
    rw [Real.rpow_neg hw.le, Real.inv_rpow hw.le]
  have hval_last :
      w ^ (-(((N : ℝ) - 1) / (N : ℝ))) = 1 / w ^ (((N : ℝ) - 1) / (N : ℝ)) := by
    rw [Real.rpow_neg hw.le, one_div]
  have hval_last' :
      w ^ (-(((N : ℝ) - 1) / (N : ℝ))) = (w⁻¹) ^ (((N : ℝ) - 1) / (N : ℝ)) := by
    rw [Real.rpow_neg hw.le, Real.inv_rpow hw.le]
  rw [l2_opNorm_inv_weightedCyclicEigVecMatrix_eq_diag_inv N hw,
    weightedCyclicWeightDiag_inv_eq N hw, Matrix.l2_opNorm_diagonal, ← hval_last]
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hw.le _)).mpr fun r ↦ ?_) ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _), hval r, hval_last']
    exact Real.rpow_le_rpow_of_exponent_le hinv_ge (fin_div_le_pred_div N r)
  · have hlast_le := norm_le_pi_norm
      (fun r : Fin N ↦ ((w ^ (-((r : ℝ) / (N : ℝ))) : ℝ) : ℂ)) last
    simpa [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _), hlast] using hlast_le

/-- Eq. (524): when `0 < w ≤ 1` (`N ≠ 0`),
`Matrix.l2CondNumber (weightedCyclicEigVecMatrix N w) = 1 / w ^ (((N : ℝ) - 1) / (N : ℝ))`. -/
theorem l2CondNumber_weightedCyclic_of_le_one (N : ℕ) [NeZero N] {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) :
    Matrix.l2CondNumber (weightedCyclicEigVecMatrix N w) =
      1 / w ^ (((N : ℝ) - 1) / (N : ℝ)) := by
  rw [Matrix.l2CondNumber_def, l2_opNorm_weightedCyclicEigVecMatrix_of_le_one N hw hw1,
    l2_opNorm_inv_weightedCyclicEigVecMatrix_of_le_one N hw hw1, one_mul]

/-- When `1 ≤ w` (`N ≠ 0`), `‖V_w‖ = w ^ (((N : ℝ) - 1) / (N : ℝ))`. -/
theorem l2_opNorm_weightedCyclicEigVecMatrix_of_one_le (N : ℕ) [NeZero N] {w : ℝ}
    (hw1 : 1 ≤ w) :
    ‖weightedCyclicEigVecMatrix N w‖ = w ^ (((N : ℝ) - 1) / (N : ℝ)) := by
  have hw : 0 < w := zero_lt_one.trans_le hw1
  have hNpos : 0 < N := NeZero.pos N
  let last : Fin N := ⟨N - 1, Nat.sub_lt hNpos zero_lt_one⟩
  have hlast : (last : ℝ) / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) := by
    change ((N - 1 : ℕ) : ℝ) / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ)
    rw [Nat.cast_sub (Nat.succ_le_of_lt hNpos), Nat.cast_one]
  rw [l2_opNorm_weightedCyclicEigVecMatrix_eq_diag N hw.le, weightedCyclicWeightDiag_def,
    Matrix.l2_opNorm_diagonal]
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hw.le _)).mpr fun r ↦ ?_) ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _)]
    exact Real.rpow_le_rpow_of_exponent_le hw1 (fin_div_le_pred_div N r)
  · have hlast_le := norm_le_pi_norm
      (fun r : Fin N ↦ ((w ^ ((r : ℝ) / (N : ℝ)) : ℝ) : ℂ)) last
    simpa [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _), hlast] using hlast_le

/-- When `1 ≤ w` (`N ≠ 0`), `‖V_w⁻¹‖ = 1`. -/
theorem l2_opNorm_inv_weightedCyclicEigVecMatrix_of_one_le (N : ℕ) [NeZero N] {w : ℝ}
    (hw1 : 1 ≤ w) :
    ‖(weightedCyclicEigVecMatrix N w)⁻¹‖ = 1 := by
  have hw : 0 < w := zero_lt_one.trans_le hw1
  have hinv_pos : 0 < w⁻¹ := inv_pos.mpr hw
  have hinv_le : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  rw [l2_opNorm_inv_weightedCyclicEigVecMatrix_eq_diag_inv N hw,
    weightedCyclicWeightDiag_inv_eq N hw, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ ?_) ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _),
      Real.rpow_neg hw.le, ← Real.inv_rpow hw.le]
    exact rpow_fin_div_le_one hinv_pos hinv_le r
  · have h0 := norm_le_pi_norm
      (fun r : Fin N ↦ ((w ^ (-((r : ℝ) / (N : ℝ))) : ℝ) : ℂ)) 0
    simpa [Real.rpow_zero] using h0

/-- Sharp formula when `1 ≤ w` (`N ≠ 0`):
`Matrix.l2CondNumber (weightedCyclicEigVecMatrix N w) = w ^ (((N : ℝ) - 1) / (N : ℝ))`. -/
theorem l2CondNumber_weightedCyclic_of_one_le (N : ℕ) [NeZero N] {w : ℝ} (hw1 : 1 ≤ w) :
    Matrix.l2CondNumber (weightedCyclicEigVecMatrix N w) = w ^ (((N : ℝ) - 1) / (N : ℝ)) := by
  rw [Matrix.l2CondNumber_def, l2_opNorm_weightedCyclicEigVecMatrix_of_one_le N hw1,
    l2_opNorm_inv_weightedCyclicEigVecMatrix_of_one_le N hw1, mul_one]

/-- **Erratum 4 (`Invertibility.tex` L524)**: Eq. (524) states `κ(V_w) = 1 / w^((N-1)/N)`
without restricting to `w ≤ 1`. For every `N ≥ 2` and `w > 1`, `1 / w^((N-1)/N) < 1 < κ(V_w)`. -/
theorem erratum_ex10_cond_gt_one_false {N : ℕ} {w : ℝ} (hN : 2 ≤ N) (hw : 1 < w) :
    Matrix.l2CondNumber (weightedCyclicEigVecMatrix N w) ≠
      1 / w ^ (((N : ℝ) - 1) / (N : ℝ)) := by
  have : NeZero N := ⟨by omega⟩
  have hexp_pos : 0 < ((N : ℝ) - 1) / (N : ℝ) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_pos (by linarith) (by linarith)
  have hgt : 1 < w ^ (((N : ℝ) - 1) / (N : ℝ)) := Real.one_lt_rpow hw hexp_pos
  rw [l2CondNumber_weightedCyclic_of_one_le N hw.le]
  intro heq
  have hlt : 1 / w ^ (((N : ℝ) - 1) / (N : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hgt
  linarith

/-- Numeric verification matching Figure `DFT_combined_plots` caption (L534): at `N = 16` and
`w = 0.01`, the condition number `100^(15/16) ≈ 74.98942` lies strictly in `(74.989, 74.990)`. -/
theorem l2CondNumber_weightedCyclic_16_bounds :
    (74.989 : ℝ) < Matrix.l2CondNumber (weightedCyclicEigVecMatrix 16 (1 / 100)) ∧
      Matrix.l2CondNumber (weightedCyclicEigVecMatrix 16 (1 / 100)) < 74.990 := by
  have hκ : Matrix.l2CondNumber (weightedCyclicEigVecMatrix 16 (1 / 100)) =
      (100 : ℝ) ^ ((15 : ℝ) / 16) := by
    rw [l2CondNumber_weightedCyclic_of_le_one 16 (by norm_num) (by norm_num)]
    have hexp : (((16 : ℕ) : ℝ) - 1) / ((16 : ℕ) : ℝ) = (15 : ℝ) / 16 := by norm_num
    rw [hexp, one_div, ← Real.inv_rpow (by norm_num), inv_div, div_one]
  have hpow16 : ((100 : ℝ) ^ ((15 : ℝ) / 16)) ^ (16 : ℕ) = (100 : ℝ) ^ (15 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((15 : ℝ) / 16) * (16 : ℕ) = (15 : ℕ) by norm_num, Real.rpow_natCast]
  have hnonneg : (0 : ℝ) ≤ (100 : ℝ) ^ ((15 : ℝ) / 16) := Real.rpow_nonneg (by norm_num) _
  have hlo : (74.989 : ℝ) ^ (16 : ℕ) < ((100 : ℝ) ^ ((15 : ℝ) / 16)) ^ (16 : ℕ) := by
    rw [hpow16]
    norm_num
  have hhi : ((100 : ℝ) ^ ((15 : ℝ) / 16)) ^ (16 : ℕ) < (74.990 : ℝ) ^ (16 : ℕ) := by
    rw [hpow16]
    norm_num
  rw [hκ]
  exact ⟨(pow_lt_pow_iff_left₀ (by norm_num) hnonneg (by norm_num)).mp hlo,
    (pow_lt_pow_iff_left₀ hnonneg (by norm_num) (by norm_num)).mp hhi⟩

end Ex10WeightedCyclic

/-! ### Example `ex6`: Weighted Cyclic Convolution Product -/

section Ex6WeightedConvolution

/-- The graph convolution product induced by the weighted cyclic GFT `F_w = V_w⁻¹`:
`weightedCyclicConv N w x y = V_w *ᵥ ((V_w⁻¹ *ᵥ x) * (V_w⁻¹ *ᵥ y))`. -/
noncomputable def weightedCyclicConv (N : ℕ) (w : ℝ) (x y : Fin N → ℂ) : Fin N → ℂ :=
  (weightedCyclicEigVecMatrix N w) *ᵥ
    (((weightedCyclicEigVecMatrix N w)⁻¹ *ᵥ x) * ((weightedCyclicEigVecMatrix N w)⁻¹ *ᵥ y))

/-- Definitional expansion of `weightedCyclicConv`. -/
lemma weightedCyclicConv_def (N : ℕ) (w : ℝ) (x y : Fin N → ℂ) :
    weightedCyclicConv N w x y =
      (weightedCyclicEigVecMatrix N w) *ᵥ
        (((weightedCyclicEigVecMatrix N w)⁻¹ *ᵥ x) *
          ((weightedCyclicEigVecMatrix N w)⁻¹ *ᵥ y)) := by
  rfl

/-- Evaluation of `weightedCyclicConv` on signals. -/
@[simp]
theorem weightedCyclicConv_apply (N : ℕ) (w : ℝ) (x y : Fin N → ℂ) (r : Fin N) :
    weightedCyclicConv N w x y r =
      ((weightedCyclicEigVecMatrix N w) *ᵥ
        (((weightedCyclicEigVecMatrix N w)⁻¹ *ᵥ x) *
          ((weightedCyclicEigVecMatrix N w)⁻¹ *ᵥ y))) r := by
  rfl

/-- `weightedCyclicConv N w` is a valid convolution product for `(C_w, F_w = V_w⁻¹)` whenever
`N ≠ 0` and `0 < w`. -/
theorem weightedCyclicConv_isConvolutionProduct (N : ℕ) [NeZero N] {w : ℝ} (hw : 0 < w) :
    IsConvolutionProduct (weightedCyclicMatrix N (w : ℂ))
      (gftMatrix (weightedCyclicEigVecMatrix N w)) (weightedCyclicConv N w) := by
  have hV := isUnit_weightedCyclicEigVecMatrix N hw
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hV
  have hVinv : (weightedCyclicEigVecMatrix N w)⁻¹ * weightedCyclicEigVecMatrix N w = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hVVinv : weightedCyclicEigVecMatrix N w * (weightedCyclicEigVecMatrix N w)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  rw [isConvolutionProduct_iff]
  refine ⟨fun x y ↦ ?_, fun h ↦ ?_⟩
  · rw [gftMatrix_def, weightedCyclicConv_def, Matrix.mulVec_mulVec, hVinv, Matrix.one_mulVec]
  · let Vw := weightedCyclicEigVecMatrix N w
    let Dw := weightedCyclicEigMatrix N w
    let d_h : Fin N → ℂ := fun k ↦ Polynomial.aeval (weightedCyclicEigVal N w k) h
    have haeval_conj : Polynomial.aeval (Vw * Dw * Vw⁻¹) h =
        Vw * Polynomial.aeval Dw h * Vw⁻¹ := by
      refine Polynomial.induction_on' h (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
      · simp only [map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
      · simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
        have hpow : (Vw * Dw * Vw⁻¹) ^ n = Vw * Dw ^ n * Vw⁻¹ := by
          induction n with
          | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hVVinv]
          | succ n ih =>
            calc
              (Vw * Dw * Vw⁻¹) ^ (n + 1) = (Vw * Dw * Vw⁻¹) ^ n * (Vw * Dw * Vw⁻¹) :=
                pow_succ _ _
              _ = Vw * Dw ^ n * (Vw⁻¹ * Vw) * Dw * Vw⁻¹ := by rw [ih]; simp [Matrix.mul_assoc]
              _ = Vw * Dw ^ (n + 1) * Vw⁻¹ := by
                rw [hVinv, Matrix.mul_one, pow_succ, Matrix.mul_assoc Vw (Dw ^ n) Dw]
        simp only [hpow, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    have haeval_diag_all (p : Polynomial ℂ) :
        Polynomial.aeval Dw p =
          Matrix.diagonal fun k ↦ Polynomial.aeval (weightedCyclicEigVal N w k) p := by
      dsimp only [Dw]
      rw [weightedCyclicEigMatrix_def]
      refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
      · simp only [map_add, hp, hq, Matrix.diagonal_add]
      · ext i j
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
          Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
    have haeval_diag : Polynomial.aeval Dw h = Matrix.diagonal d_h := haeval_diag_all h
    refine ⟨Vw *ᵥ d_h, fun x ↦ ?_⟩
    rw [systemMatrix_def, weightedCyclicMatrix_eq_eigVec_mul_diag_mul_inv N hw, haeval_conj,
      haeval_diag, weightedCyclicConv_def]
    have hmul : Vw⁻¹ *ᵥ (Vw *ᵥ d_h) = d_h := by
      dsimp only [Vw]
      rw [Matrix.mulVec_mulVec, hVinv, Matrix.one_mulVec]
    have hdiag_mul : Matrix.diagonal d_h *ᵥ (Vw⁻¹ *ᵥ x) = d_h * (Vw⁻¹ *ᵥ x) := by
      ext i
      exact Matrix.mulVec_diagonal d_h (Vw⁻¹ *ᵥ x) i
    dsimp only [Vw] at hmul hdiag_mul ⊢
    rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag_mul]

/-- Impulse identity for classical normalized DSP cyclic convolution:
`δ[m] * δ[n] = (√N)⁻¹ • δ[m + n]`. -/
theorem dspCyclicConv_impulse (N : ℕ) (m n : Fin N) :
    dspCyclicConv (impulseSignal N m) (impulseSignal N n) =
      ((Real.sqrt N : ℂ)⁻¹) • impulseSignal N (m + n) := by
  rcases N with _ | k
  · exact Fin.elim0 m
  · ext r
    simp only [dspCyclicConv_apply, impulseSignal_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, one_mul]
      by_cases hr : r = m + n
      · subst hr
        simp
      · have hne : r - m ≠ n := fun h ↦ hr (eq_add_of_sub_eq' h)
        simp [hr, hne]
    · intro a _ ha
      simp [ha]
    · intro hm
      exact absurd (Finset.mem_univ m) hm

/-- Eq. (625)–(629) bridge: `weightedCyclicConv N w δ[m] δ[n]` equals
`w ^ (-(m + n)/N) • (E_w *ᵥ (δ[m] * δ[n]))`. -/
theorem weightedCyclicConv_impulse_eq_smul_diag_dspCyclicConv (N : ℕ) [NeZero N] {w : ℝ}
    (hw : 0 < w) (m n : Fin N) :
    weightedCyclicConv N w (impulseSignal N m) (impulseSignal N n) =
      ((w ^ (-(((m : ℝ) + (n : ℝ)) / (N : ℝ))) : ℝ) : ℂ) •
        (weightedCyclicWeightDiag N w *ᵥ
          dspCyclicConv (impulseSignal N m) (impulseSignal N n)) := by
  have hdiag_imp (a : Fin N) :
      (weightedCyclicWeightDiag N w)⁻¹ *ᵥ impulseSignal N a =
        ((w ^ (-((a : ℝ) / (N : ℝ))) : ℝ) : ℂ) • impulseSignal N a := by
    rw [weightedCyclicWeightDiag_inv_eq N hw]
    ext r
    simp only [Matrix.mulVec_diagonal, impulseSignal_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hr
    · subst hr
      ring
    · ring
  have hVinv_imp (a : Fin N) :
      (weightedCyclicEigVecMatrix N w)⁻¹ *ᵥ impulseSignal N a =
        ((w ^ (-((a : ℝ) / (N : ℝ))) : ℝ) : ℂ) • (normDFT N *ᵥ impulseSignal N a) := by
    rw [inv_weightedCyclicEigVecMatrix_eq N hw, ← Matrix.mulVec_mulVec, hdiag_imp a,
      Matrix.mulVec_smul]
  rw [weightedCyclicConv_def, hVinv_imp m, hVinv_imp n]
  have hprod :
      (((w ^ (-((m : ℝ) / (N : ℝ))) : ℝ) : ℂ) • (normDFT N *ᵥ impulseSignal N m)) *
        (((w ^ (-((n : ℝ) / (N : ℝ))) : ℝ) : ℂ) • (normDFT N *ᵥ impulseSignal N n)) =
        ((w ^ (-(((m : ℝ) + (n : ℝ)) / (N : ℝ))) : ℝ) : ℂ) •
          ((normDFT N *ᵥ impulseSignal N m) * (normDFT N *ᵥ impulseSignal N n)) := by
    ext k
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    have hpow : w ^ (-((m : ℝ) / (N : ℝ))) * w ^ (-((n : ℝ) / (N : ℝ))) =
        w ^ (-(((m : ℝ) + (n : ℝ)) / (N : ℝ))) := by
      rw [← Real.rpow_add hw]
      congr 1
      ring
    rw [← hpow]
    push_cast
    ring
  have hinvF (z : Fin N → ℂ) : invNormDFT N *ᵥ (normDFT N *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, invNormDFT_mul_normDFT, Matrix.one_mulVec]
  rw [hprod, ← normDFT_mulVec_dspCyclicConv N, Matrix.mulVec_smul,
    weightedCyclicEigVecMatrix_eq_diag_mul_invNormDFT N hw.le, ← Matrix.mulVec_mulVec, hinvF]

/-- Closed form for weighted cyclic convolution of unit impulses:
`δ[m] ⋆_w δ[n] = ((√N)⁻¹ * (if (m : ℕ) + (n : ℕ) < N then 1 else w⁻¹)) • δ[m + n]`. -/
theorem weightedCyclicConv_impulse (N : ℕ) [NeZero N] {w : ℝ} (hw : 0 < w) (m n : Fin N) :
    weightedCyclicConv N w (impulseSignal N m) (impulseSignal N n) =
      ((Real.sqrt N : ℂ)⁻¹ * if (m : ℕ) + (n : ℕ) < N then 1 else (w : ℂ)⁻¹) •
        impulseSignal N (m + n) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [weightedCyclicConv_impulse_eq_smul_diag_dspCyclicConv N hw m n, dspCyclicConv_impulse,
    Matrix.mulVec_smul, weightedCyclicWeightDiag_def]
  have hdiag : Matrix.diagonal (fun r : Fin N ↦ ((w ^ ((r : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *ᵥ
      impulseSignal N (m + n) =
      ((w ^ ((((m + n : Fin N) : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) • impulseSignal N (m + n) := by
    ext r
    simp only [Matrix.mulVec_diagonal, impulseSignal_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hr
    · subst hr
      ring
    · ring
  rw [hdiag, smul_comm, ← mul_smul, ← mul_smul]
  congr 1
  have hcoeff :
      ((w ^ (-(((m : ℝ) + (n : ℝ)) / (N : ℝ))) : ℝ) : ℂ) *
          ((w ^ ((((m + n : Fin N) : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
        if (m : ℕ) + (n : ℕ) < N then 1 else (w : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hw]
    split_ifs with hlt
    · have hval : (m + n : Fin N).1 = m.1 + n.1 := by
        rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
      rw [hval]
      push_cast
      rw [show -(((m : ℝ) + (n : ℝ)) / (N : ℝ)) + (((m : ℝ) + (n : ℝ)) / (N : ℝ)) = 0 by ring,
        Real.rpow_zero, Complex.ofReal_one]
    · have hlt2 : m.1 + n.1 < 2 * N := by omega
      have hge : N ≤ m.1 + n.1 := le_of_not_gt hlt
      have hval : (m + n : Fin N).1 = m.1 + n.1 - N := by
        rw [Fin.val_add]
        conv_lhs =>
          rw [show m.1 + n.1 = (m.1 + n.1 - N) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [hval, Nat.cast_sub hge, Nat.cast_add]
      have hexp : -(((m : ℝ) + (n : ℝ)) / (N : ℝ)) +
          (((m : ℝ) + (n : ℝ) - (N : ℝ)) / (N : ℝ)) = -1 := by
        field_simp [hNne]
        ring
      rw [hexp, Real.rpow_neg_one, Complex.ofReal_inv]
  rw [mul_assoc, hcoeff]

/-- **Erratum 5a (`Invertibility.tex` L629–L630)**: Eq. (629)–(630) writes `√N` instead of
`(√N)⁻¹` in the impulse convolution identity. For `N = 2` and `w = 1`, both `⋆_1` and `*` give
`(√2)⁻¹ • δ[0] ≠ √2 • δ[0]`. -/
theorem erratum_ex6_sqrt_factor_false :
    weightedCyclicConv 2 1 (impulseSignal 2 0) (impulseSignal 2 0) ≠
      (Real.sqrt 2 : ℂ) • impulseSignal 2 0 ∧
    dspCyclicConv (impulseSignal 2 0) (impulseSignal 2 0) ≠
      (Real.sqrt 2 : ℂ) • impulseSignal 2 0 := by
  have h1 : weightedCyclicConv 2 1 (impulseSignal 2 0) (impulseSignal 2 0) =
      ((Real.sqrt 2 : ℂ)⁻¹) • impulseSignal 2 0 := by
    simpa using weightedCyclicConv_impulse 2 (zero_lt_one) (0 : Fin 2) (0 : Fin 2)
  have h2 : dspCyclicConv (impulseSignal 2 0) (impulseSignal 2 0) =
      ((Real.sqrt 2 : ℂ)⁻¹) • impulseSignal 2 0 := by
    simpa using dspCyclicConv_impulse 2 (0 : Fin 2) (0 : Fin 2)
  have hne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ (Real.sqrt 2 : ℂ) := by
    intro heq
    have hsq := congr_arg (fun z : ℂ ↦ z * (Real.sqrt 2 : ℂ)) heq
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [inv_mul_cancel₀ hsqrt_ne, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)] at hsq
    norm_num at hsq
  refine ⟨fun h ↦ hne ?_, fun h ↦ hne ?_⟩
  · have h0 := congr_fun (h1.symm.trans h) 0
    simpa [impulseSignal_apply] using h0
  · have h0 := congr_fun (h2.symm.trans h) 0
    simpa [impulseSignal_apply] using h0

/-- **Erratum 5b (`Invertibility.tex` L630–L634)**: for `N ≥ 2` and `w > 0` with `w ≠ 1`,
weighted cyclic convolution `⋆_w` disagrees with classical cyclic convolution `*` on wrap-around
impulses `δ[N - 1]` and `δ[1]`. -/
theorem erratum_ex6_ne_dspCyclicConv_of_ne_one {N : ℕ} {w : ℝ} (hN : 2 ≤ N)
    (hw : 0 < w) (hw1 : w ≠ 1) :
    weightedCyclicConv N w (impulseSignal N ⟨N - 1, by omega⟩)
        (impulseSignal N ⟨1, by omega⟩) ≠
      dspCyclicConv (impulseSignal N ⟨N - 1, by omega⟩) (impulseSignal N ⟨1, by omega⟩) := by
  have : NeZero N := ⟨by omega⟩
  let m : Fin N := ⟨N - 1, by omega⟩
  let n : Fin N := ⟨1, by omega⟩
  have hmn_not : ¬ ((m : ℕ) + (n : ℕ) < N) := by
    simp [m, n]
    omega
  have hmn_zero : m + n = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_zero]
    simp [m, n, show N - 1 + 1 = N by omega]
  rw [weightedCyclicConv_impulse N hw m n, dspCyclicConv_impulse N m n, hmn_zero]
  simp only [hmn_not, ↓reduceIte]
  intro heq
  have h0 := congr_fun heq 0
  simp only [Pi.smul_apply, smul_eq_mul, impulseSignal_apply, ↓reduceIte, mul_one] at h0
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have h0' : ((Real.sqrt N : ℂ)⁻¹) * (w : ℂ)⁻¹ = ((Real.sqrt N : ℂ)⁻¹) * 1 := by
    simpa using h0
  have hwinv := mul_left_cancel₀ (inv_ne_zero hsqrt_ne) h0'
  have hwC : (w : ℂ) = 1 := by simpa using congr_arg Inv.inv hwinv
  exact hw1 (Complex.ofReal_injective hwC)

/-- When `w = 1`, `weightedCyclicConv N 1` equals classical normalized cyclic convolution
`dspCyclicConv` on all signals (matching L634 for the unweighted cyclic extension `C_1`). -/
theorem weightedCyclicConv_one_eq_dspCyclicConv (N : ℕ) [NeZero N] (x y : Fin N → ℂ) :
    weightedCyclicConv N 1 x y = dspCyclicConv x y := by
  rw [weightedCyclicConv_def]
  simp only [weightedCyclicEigVecMatrix_one_eq_invNormDFT, inv_invNormDFT]
  rw [← normDFT_mulVec_dspCyclicConv N x y, Matrix.mulVec_mulVec, invNormDFT_mul_normDFT,
    Matrix.one_mulVec]

end Ex6WeightedConvolution

end Papers.arxiv_2407_19934

end
