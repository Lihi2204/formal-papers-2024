module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.MatrixSpectral
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Diagonal Dominance, Tight Jacobi Example, and Adam Quadratic Contraction

Formalization of `ν`-diagonal-dominance spectral bounds (`diag-dom`, `prop:bar-kappa`), the
`2 × 2` ill-conditioned Jacobi-preconditioned example (`bad-kappa-bar`), and the quadratic
error-vector recurrence and one-step contraction for Adam without momentum (`eq:12-dec29`,
`eq:78-sep30`) in Das, Agarwal, Sanghavi, and Dhillon,
*Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024).

## Main declarations

- **Diagonally dominant bounds**: `Papers.«arxiv-2402.07114».IsNuDiagDominant`,
  `Papers.«arxiv-2402.07114».isNuDiagDominant_def`,
  `Papers.«arxiv-2402.07114».isNuDiagDominant_iff`,
  `Papers.«arxiv-2402.07114».prop_bar_kappa`.
- **`2 × 2` ill-conditioned Jacobi example**: `Papers.«arxiv-2402.07114».badKappaBarMat`,
  `Papers.«arxiv-2402.07114».bad_kappa_bar_posDef`,
  `Papers.«arxiv-2402.07114».bad_kappa_bar_eq`.
- **Adam quadratic contraction**: `Papers.«arxiv-2402.07114».vHatCoord`,
  `Papers.«arxiv-2402.07114».wHatCoord`,
  `Papers.«arxiv-2402.07114».gBar_adamNoMomIter_succ`,
  `Papers.«arxiv-2402.07114».norm_gBar_adamNoMomIter_succ_le`.

## Source correspondence

- `diag-dom`, `prop:bar-kappa` (`main-adam.tex`, lines 207–216, 1216–1243): `IsNuDiagDominant`
  and `prop_bar_kappa`.
- `bad-kappa-bar` (`main-adam.tex`, lines 227–234, 1245–1263): `badKappaBarMat`,
  `bad_kappa_bar_posDef`, `bad_kappa_bar_eq`.
- `eq:12-dec29`, `eq:78-sep30` (`main-adam.tex`, lines 306–352, 654–715): `vHatCoord`,
  `wHatCoord`, `gBar_adamNoMomIter_succ`, `norm_gBar_adamNoMomIter_succ_le`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### `ν`-diagonal dominance and condition number bounds (`diag-dom`, `prop:bar-kappa`) -/

section DiagDominant

/-- A square real matrix `P` is `ν`-diagonally-dominant (`diag-dom`) if `0 ≤ ν < 1` and
`∑_{j ≠ i} |P i j| ≤ ν * |P i i|` for every row `i`. -/
def IsNuDiagDominant {n : Type*} [Fintype n] [DecidableEq n]
    (ν : ℝ) (P : Matrix n n ℝ) : Prop :=
  0 ≤ ν ∧ ν < 1 ∧ ∀ i, P.offDiagRowSum i ≤ ν * |P i i|

/-- Definitional characterization of `IsNuDiagDominant`. -/
theorem isNuDiagDominant_def {n : Type*} [Fintype n] [DecidableEq n]
    (ν : ℝ) (P : Matrix n n ℝ) :
    IsNuDiagDominant ν P ↔ 0 ≤ ν ∧ ν < 1 ∧ ∀ i, P.offDiagRowSum i ≤ ν * |P i i| := Iff.rfl

/-- Characterization of `IsNuDiagDominant`. -/
theorem isNuDiagDominant_iff {n : Type*} [Fintype n] [DecidableEq n]
    {ν : ℝ} {P : Matrix n n ℝ} :
    IsNuDiagDominant ν P ↔ 0 ≤ ν ∧ ν < 1 ∧ ∀ i, P.offDiagRowSum i ≤ ν * |P i i| := Iff.rfl

/-- Projection `0 ≤ ν` from `IsNuDiagDominant ν P`. -/
theorem IsNuDiagDominant.nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ν : ℝ} {P : Matrix n n ℝ} (h : IsNuDiagDominant ν P) : 0 ≤ ν := h.1

/-- Projection `ν < 1` from `IsNuDiagDominant ν P`. -/
theorem IsNuDiagDominant.lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {ν : ℝ} {P : Matrix n n ℝ} (h : IsNuDiagDominant ν P) : ν < 1 := h.2.1

/-- Row off-diagonal dominance bound from `IsNuDiagDominant ν P`. -/
theorem IsNuDiagDominant.offDiagRowSum_le {n : Type*} [Fintype n] [DecidableEq n]
    {ν : ℝ} {P : Matrix n n ℝ} (h : IsNuDiagDominant ν P) (i : n) :
    P.offDiagRowSum i ≤ ν * |P i i| := h.2.2 i

/-- Every `ν`-diagonally-dominant matrix with nonzero diagonal entries is strictly row diagonally
dominant (`Matrix.IsStrictlyRowDiagDominant`). -/
theorem IsNuDiagDominant.isStrictlyRowDiagDominant {n : Type*} [Fintype n] [DecidableEq n]
    {ν : ℝ} {P : Matrix n n ℝ} (h : IsNuDiagDominant ν P) (hdiag : ∀ i, P i i ≠ 0) :
    P.IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  have hpos : 0 < |P i i| := abs_pos.mpr (hdiag i)
  calc
    P.offDiagRowSum i ≤ ν * |P i i| := h.offDiagRowSum_le i
    _ < 1 * |P i i| := mul_lt_mul_of_pos_right h.lt_one hpos
    _ = ‖P i i‖ := by rw [one_mul, Real.norm_eq_abs]

/-- **Condition number bounds under `ν`-diagonal dominance (`prop:bar-kappa`)**: for `[NeZero d]`,
`Q.PosDef`, and `IsNuDiagDominant ν Q`, we have `1 - ν ≤ mu1 hQ`, `mu2 hQ ≤ 1 + ν`,
`kappaBar Q ≤ (1 + ν) / (1 - ν)`, and `Q.l2CondNumber ≤ ((1 + ν) / (1 - ν)) * kappaDiag Q`. -/
theorem prop_bar_kappa {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ}
    (hQ : Q.PosDef) (hdom : IsNuDiagDominant ν Q) :
    (1 - ν ≤ mu1 hQ ∧ mu2 hQ ≤ 1 + ν) ∧
      kappaBar Q ≤ (1 + ν) / (1 - ν) ∧
      Q.l2CondNumber ≤ ((1 + ν) / (1 - ν)) * kappaDiag Q := by
  let R : Matrix (Fin d) (Fin d) ℝ := diagInv Q * Q
  have hR_diag : ∀ i : Fin d, R i i = 1 := fun i ↦ by
    dsimp [R]
    rw [diagInv_def, Matrix.diagonal_mul, inv_mul_cancel₀ hQ.diag_pos.ne']
  have hR_off : ∀ i : Fin d, R.offDiagRowSum i ≤ ν := fun i ↦ by
    dsimp [R]; rw [diagInv_def, offDiagRowSum_diagonal_mul, Real.norm_of_nonneg
      (inv_pos.mpr hQ.diag_pos).le]
    calc
      (Q i i)⁻¹ * Q.offDiagRowSum i ≤ (Q i i)⁻¹ * (ν * |Q i i|) :=
        mul_le_mul_of_nonneg_left (hdom.offDiagRowSum_le i) (inv_nonneg.mpr hQ.diag_pos.le)
      _ = ν := by
        rw [abs_of_pos hQ.diag_pos]
        field_simp [hQ.diag_pos.ne']
  have hR_eig_bounds : ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' R) μ →
      1 - ν ≤ μ ∧ μ ≤ 1 + ν := fun μ hμ ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (R.eigenvalue_mem_iUnion_gershgorinDisc hμ)
    rw [mem_gershgorinDisc_iff, hR_diag i, Real.norm_eq_abs] at hi
    have habs := abs_le.mp (hi.trans (hR_off i))
    exact ⟨by linarith, by linarith⟩
  have hjac_to_R : ∀ k : Fin d,
      Module.End.HasEigenvalue (Matrix.toLin' R)
        ((jacobiPrecond_posDef hQ).isHermitian.eigenvalues k) := fun k ↦ by
    let hjac := jacobiPrecond_posDef hQ
    let v := hjac.isHermitian.eigenvectorBasis k
    let w : Fin d → ℝ := diagInvSqrt Q *ᵥ v.ofLp
    have hw_ne : w ≠ 0 := by
      have hv_ne : v.ofLp ≠ 0 :=
        (WithLp.ofLp_eq_zero 2).ne.mpr (hjac.isHermitian.eigenvectorBasis.orthonormal.ne_zero k)
      intro h0
      exact hv_ne ((diagInvSqrt_posDef hQ).mulVec_injective (by simpa [w] using h0))
    have hRw : R *ᵥ w = hjac.isHermitian.eigenvalues k • w := by
      have hRmat : R * diagInvSqrt Q = diagInvSqrt Q * jacobiPrecond Q := by
        dsimp [R]
        rw [jacobiPrecond_def, ← diagInvSqrt_mul_diagInvSqrt hQ, Matrix.mul_assoc,
          Matrix.mul_assoc, Matrix.mul_assoc]
      calc
        R *ᵥ w = (R * diagInvSqrt Q) *ᵥ v.ofLp := by dsimp [w]; rw [mulVec_mulVec]
        _ = (diagInvSqrt Q * jacobiPrecond Q) *ᵥ v.ofLp := by rw [hRmat]
        _ = diagInvSqrt Q *ᵥ (jacobiPrecond Q *ᵥ v.ofLp) := (mulVec_mulVec _ _ _).symm
        _ = diagInvSqrt Q *ᵥ (hjac.isHermitian.eigenvalues k • v.ofLp) := by
          rw [hjac.isHermitian.mulVec_eigenvectorBasis k]
        _ = hjac.isHermitian.eigenvalues k • w := by rw [mulVec_smul]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hRw), hw_ne⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let kMin := e ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let kMax := e ⟨0, Fintype.card_pos⟩
  have hmu1_eq : (jacobiPrecond_posDef hQ).isHermitian.eigenvalues kMin = mu1 hQ := by
    dsimp [kMin]
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq (jacobiPrecond_posDef hQ).isHermitian]
    exact (eigMin_eq_eigenvalues₀ (jacobiPrecond_posDef hQ)).symm.trans
      (eigMin_jacobiPrecond_eq_mu1 hQ)
  have hmu2_eq : (jacobiPrecond_posDef hQ).isHermitian.eigenvalues kMax = mu2 hQ := by
    dsimp [kMax]
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq (jacobiPrecond_posDef hQ).isHermitian]
    exact (eigMax_eq_eigenvalues₀ (jacobiPrecond_posDef hQ)).symm.trans
      (eigMax_jacobiPrecond_eq_mu2 hQ)
  have hmu1_ge : 1 - ν ≤ mu1 hQ := hmu1_eq ▸ (hR_eig_bounds _ (hjac_to_R kMin)).1
  have hmu2_le : mu2 hQ ≤ 1 + ν := hmu2_eq ▸ (hR_eig_bounds _ (hjac_to_R kMax)).2
  have h1sub_pos : 0 < 1 - ν := sub_pos.mpr hdom.lt_one
  have h1add_nonneg : 0 ≤ 1 + ν := by linarith [hdom.nonneg]
  have hkbar : kappaBar Q ≤ (1 + ν) / (1 - ν) := by
    rw [kappaBar_eq_mu2_div_mu1 hQ]
    exact div_le_div₀ h1add_nonneg hmu2_le h1sub_pos hmu1_ge
  have hQ_eig_bounds : ∀ k : Fin d,
      (1 - ν) * qMin Q ≤ hQ.isHermitian.eigenvalues k ∧
        hQ.isHermitian.eigenvalues k ≤ (1 + ν) * qMax Q := fun k ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Q.eigenvalue_mem_iUnion_gershgorinDisc
      (hasEigenvalue_isHermitian_eigenvalues hQ.isHermitian k))
    rw [mem_gershgorinDisc_iff, Real.norm_eq_abs] at hi
    have hle : |hQ.isHermitian.eigenvalues k - Q i i| ≤ ν * Q i i := by
      refine hi.trans ?_
      simpa only [abs_of_pos hQ.diag_pos] using hdom.offDiagRowSum_le i
    have habs := abs_le.mp hle
    exact ⟨(mul_le_mul_of_nonneg_left (qMin_le_diag Q i) h1sub_pos.le).trans (by linarith [habs.1]),
      (by linarith [habs.2] : hQ.isHermitian.eigenvalues k ≤ (1 + ν) * Q i i).trans
        (mul_le_mul_of_nonneg_left (diag_le_qMax Q i) h1add_nonneg)⟩
  have heigMin_ge : (1 - ν) * qMin Q ≤ eigMin hQ := by
    have h := (hQ_eig_bounds kMin).1
    dsimp [kMin] at h
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hQ.isHermitian] at h
    exact h.trans_eq (eigMin_eq_eigenvalues₀ hQ).symm
  have heigMax_le : eigMax hQ ≤ (1 + ν) * qMax Q := by
    have h := (hQ_eig_bounds kMax).2
    dsimp [kMax] at h
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hQ.isHermitian] at h
    exact (eigMax_eq_eigenvalues₀ hQ).trans_le h
  have hk : Q.l2CondNumber ≤ ((1 + ν) / (1 - ν)) * kappaDiag Q := by
    rw [l2CondNumber_posDef hQ, kappaDiag_def, ← mul_div_mul_comm]
    exact div_le_div₀ (mul_nonneg h1add_nonneg (qMax_pos hQ).le) heigMax_le
      (mul_pos h1sub_pos (qMin_pos hQ)) heigMin_ge
  exact ⟨⟨hmu1_ge, hmu2_le⟩, hkbar, hk⟩

end DiagDominant

/-! ### `2 × 2` ill-conditioned Jacobi example (`bad-kappa-bar`) -/

section BadKappaBar

/-- Explicit `2 × 2` matrix `![![b, b - 1], ![b - 1, b]]` demonstrating `κ̄ = κ = 2b - 1`. -/
def badKappaBarMat (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b, b - 1], ![b - 1, b]]

/-- Definitional formula for `badKappaBarMat`. -/
theorem badKappaBarMat_def (b : ℝ) :
    badKappaBarMat b = Matrix.of ![![b, b - 1], ![b - 1, b]] := rfl

/-- Entrywise formula for `badKappaBarMat`. -/
@[simp]
theorem badKappaBarMat_apply (b : ℝ) (i j : Fin 2) :
    badKappaBarMat b i j = ![![b, b - 1], ![b - 1, b]] i j := rfl

/-- `badKappaBarMat b` is positive definite for all `b > 1 / 2`. -/
theorem bad_kappa_bar_posDef {b : ℝ} (hb : 1 / 2 < b) : (badKappaBarMat b).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hquad : star x ⬝ᵥ badKappaBarMat b *ᵥ x =
        (b - 1 / 2) * (x 0 + x 1) ^ 2 + (1 / 2) * (x 0 - x 1) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        badKappaBarMat_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    have hne : x 0 + x 1 ≠ 0 ∨ x 0 - x 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have h0 : x 0 = 0 := by linarith
      have h1 : x 1 = 0 := by linarith
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    rcases hne with hadd | hsub
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hb) (sq_pos_of_ne_zero hadd))
        (mul_nonneg (by norm_num) (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hb).le (sq_nonneg _))
        (mul_pos (by norm_num) (sq_pos_of_ne_zero hsub))

/-- For `1 ≤ b`, both `(badKappaBarMat b).l2CondNumber` and `kappaBar (badKappaBarMat b)` equal
`2 * b - 1`. -/
theorem bad_kappa_bar_eq {b : ℝ} (hb : 1 ≤ b) :
    (badKappaBarMat b).l2CondNumber = 2 * b - 1 ∧ kappaBar (badKappaBarMat b) = 2 * b - 1 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pow : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let U0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![s, s], ![s, -s]]
  have hU0_mem : U0 ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    revert i j
    simp only [Fin.forall_fin_two]
    have hs_mul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← sq]; exact hs_pow
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      · simp only [U0, s, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
          star_trivial, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num [hs_mul]
  have hU0_t_mem : U0ᵀ ∈ unitaryGroup (Fin 2) ℝ := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mem hU0_mem
  have hfac : U0 * diagonal ![2 * b - 1, 1] * U0ᵀ = badKappaBarMat b := by
    rw [Matrix.mul_assoc]
    ext i j
    revert i j
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      · simp only [U0, s, Matrix.mul_apply, diagonal_apply, Matrix.transpose_apply,
          Matrix.of_apply, badKappaBarMat_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
        ring_nf
        rw [hs_pow]
        ring
  have hl2 : (badKappaBarMat b).l2CondNumber = 2 * b - 1 := by
    rw [← hfac, l2CondNumber_unitary_mul_mul _ hU0_mem hU0_t_mem]
    have hpos : ∀ i : Fin 2, 0 < ![2 * b - 1, (1 : ℝ)] i := fun i ↦ by
      fin_cases i
      · change 0 < 2 * b - 1; linarith
      · change 0 < (1 : ℝ); norm_num
    rw [← kappaDiag_eq_l2CondNumber_of_diagonal hpos, kappaDiag_def, qMax_def, qMin_def]
    have hsup : Finset.sup' Finset.univ Finset.univ_nonempty
        (fun i : Fin 2 ↦ diagonal ![2 * b - 1, (1 : ℝ)] i i) = 2 * b - 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        (Finset.le_sup' (fun i : Fin 2 ↦ diagonal ![2 * b - 1, (1 : ℝ)] i i) (Finset.mem_univ 0))
      fin_cases i
      · rw [diagonal_apply_eq]; exact le_rfl
      · rw [diagonal_apply_eq]; change (1 : ℝ) ≤ 2 * b - 1; linarith
    have hinf : Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i : Fin 2 ↦ diagonal ![2 * b - 1, (1 : ℝ)] i i) = 1 := by
      refine le_antisymm
        (Finset.inf'_le (fun i : Fin 2 ↦ diagonal ![2 * b - 1, (1 : ℝ)] i i) (Finset.mem_univ 1))
        (Finset.le_inf' _ _ fun i _ ↦ ?_)
      fin_cases i
      · rw [diagonal_apply_eq]; change (1 : ℝ) ≤ 2 * b - 1; linarith
      · rw [diagonal_apply_eq]; exact le_rfl
    rw [hsup, hinf, div_one]
  have hb_pos : 0 < b := by linarith
  have hdiag : diagInvSqrt (badKappaBarMat b) = (Real.sqrt b)⁻¹ • 1 := by
    rw [diagInvSqrt_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [badKappaBarMat_apply]
  have hjac : jacobiPrecond (badKappaBarMat b) = b⁻¹ • badKappaBarMat b := by
    rw [jacobiPrecond_def, hdiag, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, ← mul_inv, Real.mul_self_sqrt hb_pos.le]
  have hkbar : kappaBar (badKappaBarMat b) = 2 * b - 1 := by
    rw [kappaBar_def, hjac, l2CondNumber_smul_of_ne_zero _ (inv_ne_zero hb_pos.ne'), hl2]
  exact ⟨hl2, hkbar⟩

end BadKappaBar

/-! ### Adam quadratic error-vector recurrence and contraction (`eq:12-dec29`, `eq:78-sep30`) -/

section AdamContraction

variable {d : ℕ}

/-- Normalized EMA second moment `v̂_k^(j) = v_k^(j) / Q[j,j]²` along `adamNoMomIter`. -/
def vHatCoord (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (j : Fin d) : ℝ :=
  adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k j / (Q j j) ^ 2

/-- Definitional formula for `vHatCoord`. -/
theorem vHatCoord_def (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (j : Fin d) :
    vHatCoord Q xStar alpha beta2 phi delta x0 k j =
      adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k j / (Q j j) ^ 2 := rfl

/-- Sum expansion `v̂_k^(j) = ∑_{l=0}^k β₂^{k-l} (ĝ_l^(j))²`. -/
theorem vHatCoord_eq_sum (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (j : Fin d) :
    vHatCoord Q xStar alpha beta2 phi delta x0 k j =
      ∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) *
        (gHat Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 l) j) ^ 2 := by
  rw [vHatCoord_def, adamPaperV_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hparams : (adamPaperIter (quadGrad Q xStar) alpha 0 beta2 phi delta x0 l).params =
      adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 l := rfl
  rw [hparams, gHat_apply, div_pow, mul_div_assoc]

/-- Nonnegativity of `vHatCoord` when `0 ≤ beta2`. -/
theorem vHatCoord_nonneg (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha : ℝ) {beta2 : ℝ} (hβ2 : 0 ≤ beta2) (phi : ℝ) (delta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) (j : Fin d) :
    0 ≤ vHatCoord Q xStar alpha beta2 phi delta x0 k j :=
  div_nonneg (adamPaperV_nonneg _ _ _ _ _ _ _ hβ2 _ _) (sq_nonneg _)

/-- Normalized preconditioner denominator
`ŵ_k^(j) = v̂_k^(j) + max ((ĝ_0^(j))²) ((φ / q_j)²) δ_k²`. -/
def wHatCoord (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (j : Fin d) : ℝ :=
  vHatCoord Q xStar alpha beta2 phi delta x0 k j +
    max ((gHat Q xStar x0 j) ^ 2) ((phi / Q j j) ^ 2) * (delta k) ^ 2

/-- Definitional formula for `wHatCoord`. -/
theorem wHatCoord_def (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha beta2 phi : ℝ) (delta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (j : Fin d) :
    wHatCoord Q xStar alpha beta2 phi delta x0 k j =
      vHatCoord Q xStar alpha beta2 phi delta x0 k j +
        max ((gHat Q xStar x0 j) ^ 2) ((phi / Q j j) ^ 2) * (delta k) ^ 2 := rfl

/-- Nonnegativity of `wHatCoord` when `0 ≤ beta2`. -/
theorem wHatCoord_nonneg (Q : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (alpha : ℝ) {beta2 : ℝ} (hβ2 : 0 ≤ beta2) (phi : ℝ) (delta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) (j : Fin d) :
    0 ≤ wHatCoord Q xStar alpha beta2 phi delta x0 k j := by
  rw [wHatCoord_def]
  exact add_nonneg (vHatCoord_nonneg Q xStar alpha hβ2 phi delta x0 k j)
    (mul_nonneg (le_max_of_le_left (sq_nonneg _)) (sq_nonneg _))

/-- Exact transformed error-vector recurrence (`eq:12-dec29`):
`ḡ(x_{k+1}) = (I - α Q̄ᵀ V̂_k Q̄) ḡ(x_k)`. -/
theorem gBar_adamNoMomIter_succ {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (xStar : EuclideanSpace ℝ (Fin d)) (alpha beta2 phi : ℝ) (delta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    gBar hQ xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 (k + 1)) =
      (1 - alpha • ((qBar hQ)ᵀ *
        diagonal (fun j ↦ (Real.sqrt (wHatCoord Q xStar alpha beta2 phi delta x0 k j))⁻¹) *
        qBar hQ)).toEuclideanLin
        (gBar hQ xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k)) := by
  let xk := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k
  let xk1 := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 (k + 1)
  let V : Matrix (Fin d) (Fin d) ℝ := diagonal fun j ↦
    (Real.sqrt (adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k j +
      max ((quadGrad Q xStar x0 j) ^ 2) (phi ^ 2) * (delta k) ^ 2))⁻¹
  let VHat : Matrix (Fin d) (Fin d) ℝ := diagonal fun j ↦
    (Real.sqrt (wHatCoord Q xStar alpha beta2 phi delta x0 k j))⁻¹
  let M : Matrix (Fin d) (Fin d) ℝ := sqrtEigDiag hQ * (eigVecUnitary hQ)ᵀ
  have hV_fac : V = diagInvSqrt Q * VHat * diagInvSqrt Q := by
    rw [diagInvSqrt_def, diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun j ↦ ?_)
    have hq_pos : 0 < Q j j := hQ.diag_pos
    have hden_eq : adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k j +
          max ((quadGrad Q xStar x0 j) ^ 2) (phi ^ 2) * (delta k) ^ 2 =
        (Q j j) ^ 2 * wHatCoord Q xStar alpha beta2 phi delta x0 k j := by
      rw [wHatCoord_def, vHatCoord_def, gHat_apply, div_pow, div_pow, mul_add,
        mul_div_cancel₀ _ (pow_ne_zero 2 hq_pos.ne'), ← mul_assoc,
        mul_max_of_nonneg _ _ (sq_nonneg (Q j j)),
        mul_div_cancel₀ _ (pow_ne_zero 2 hq_pos.ne'),
        mul_div_cancel₀ _ (pow_ne_zero 2 hq_pos.ne')]
    have hsqrt_den : Real.sqrt (adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k j +
          max ((quadGrad Q xStar x0 j) ^ 2) (phi ^ 2) * (delta k) ^ 2) =
        Q j j * Real.sqrt (wHatCoord Q xStar alpha beta2 phi delta x0 k j) := by
      rw [hden_eq, Real.sqrt_mul (sq_nonneg (Q j j)), Real.sqrt_sq hq_pos.le]
    have hq_inv : (Q j j)⁻¹ = (Real.sqrt (Q j j))⁻¹ * (Real.sqrt (Q j j))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hq_pos.le]
    rw [hsqrt_den, mul_inv, hq_inv]
    ring
  have hx_sub : xk1 - xStar = (1 - alpha • (V * Q)).toEuclideanLin (xk - xStar) := by
    apply WithLp.ofLp_injective 2
    ext i
    have hstep := adamNoMomIter_succ (quadGrad Q xStar) alpha beta2 phi delta x0 k i
    have hxk1 : xk1.ofLp i = xk.ofLp i - alpha * quadGrad Q xStar xk i /
        Real.sqrt (adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k i +
          max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2) := hstep
    have hrhs : ((1 - alpha • (V * Q)).toEuclideanLin (xk - xStar)).ofLp i =
        (xk.ofLp i - xStar.ofLp i) -
          alpha * (Real.sqrt (adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k i +
            max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2))⁻¹ *
            quadGrad Q xStar xk i := by
      change ((1 - alpha • (V * Q)) *ᵥ (xk - xStar).ofLp) i = _
      rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
        PiLp.sub_apply, smul_eq_mul, ← mulVec_mulVec]
      dsimp only [V]
      have hq : (Q *ᵥ (xk - xStar).ofLp) i = quadGrad Q xStar xk i := rfl
      rw [mulVec_diagonal, hq]
      ring
    rw [PiLp.sub_apply, hxk1, hrhs, div_eq_mul_inv]
    ring
  have hQ_fac : Mᵀ * M = Q := by
    have hsq : (sqrtEigDiag hQ)ᵀ * sqrtEigDiag hQ = eigDiag hQ := by
      rw [sqrtEigDiag_def, diagonal_transpose, diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i ↦ Real.mul_self_sqrt (hQ.eigenvalues_pos i).le)
    calc
      Mᵀ * M = eigVecUnitary hQ * ((sqrtEigDiag hQ)ᵀ * sqrtEigDiag hQ) *
          (eigVecUnitary hQ)ᵀ := by
        simp [M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q := by rw [hsq, ← eq_eigVecUnitary_mul_eigDiag_mul_transpose hQ]
  have hqBar_M : diagInvSqrt Q * Mᵀ = qBar hQ := by
    simp only [M, qBar_def, Matrix.transpose_mul, transpose_transpose, sqrtEigDiag_def,
      diagonal_transpose, Matrix.mul_assoc]
  have hM_qBar : M * diagInvSqrt Q = (qBar hQ)ᵀ := by
    rw [← hqBar_M, Matrix.transpose_mul, transpose_transpose, diagInvSqrt_def, diagonal_transpose]
  have hmat_mul : M * (V * Q) = ((qBar hQ)ᵀ * VHat * qBar hQ) * M := by
    calc
      M * (V * Q) = M * ((diagInvSqrt Q * VHat * diagInvSqrt Q) * (Mᵀ * M)) := by
        rw [hV_fac, hQ_fac]
      _ = (M * diagInvSqrt Q) * VHat * (diagInvSqrt Q * Mᵀ) * M := by
        simp only [Matrix.mul_assoc]
      _ = ((qBar hQ)ᵀ * VHat * qBar hQ) * M := by rw [hM_qBar, hqBar_M]
  have hmat_comm : M * (1 - alpha • (V * Q)) =
      (1 - alpha • ((qBar hQ)ᵀ * VHat * qBar hQ)) * M := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, mul_smul_comm,
      smul_mul_assoc, hmat_mul]
  calc
    gBar hQ xStar xk1 = M.toEuclideanLin (xk1 - xStar) := by rw [gBar_def]
    _ = (M * (1 - alpha • (V * Q))).toEuclideanLin (xk - xStar) := by
      rw [hx_sub, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    _ = ((1 - alpha • ((qBar hQ)ᵀ * VHat * qBar hQ)) * M).toEuclideanLin (xk - xStar) := by
      rw [hmat_comm]
    _ = (1 - alpha • ((qBar hQ)ᵀ * VHat * qBar hQ)).toEuclideanLin (gBar hQ xStar xk) := by
      rw [gBar_def, ← LinearMap.comp_apply, ← toLpLin_mul_same]

/-- One-step contraction of `‖ḡ(x_k)‖` under continuous descent (`eq:78-sep30`):
if `(μ₂ α)² ≤ ŵ_k^(j)` for all `j`, then `A_k = I - α Q̄ᵀ V̂_k Q̄` is positive semidefinite and
`‖ḡ(x_{k+1})‖ ≤ (1 - μ₁ α / √(max_j ŵ_k^(j))) ‖ḡ(x_k)‖`. -/
theorem norm_gBar_adamNoMomIter_succ_le [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {xStar : EuclideanSpace ℝ (Fin d)} {alpha beta2 phi : ℝ}
    (halpha : 0 < alpha) {delta : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hw : ∀ j : Fin d,
      (mu2 hQ * alpha) ^ 2 ≤ wHatCoord Q xStar alpha beta2 phi delta x0 k j) :
    ‖gBar hQ xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 (k + 1))‖ ≤
      (1 - mu1 hQ * alpha / Real.sqrt
        (Finset.sup' Finset.univ Finset.univ_nonempty
          (wHatCoord Q xStar alpha beta2 phi delta x0 k))) *
        ‖gBar hQ xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k)‖ := by
  let wMax : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
    (wHatCoord Q xStar alpha beta2 phi delta x0 k)
  let VHat : Matrix (Fin d) (Fin d) ℝ := diagonal fun j ↦
    (Real.sqrt (wHatCoord Q xStar alpha beta2 phi delta x0 k j))⁻¹
  let B : Matrix (Fin d) (Fin d) ℝ := (qBar hQ)ᵀ * VHat * qBar hQ
  let A : Matrix (Fin d) (Fin d) ℝ := 1 - alpha • B
  have hmu2_pos : 0 < mu2 hQ := mu2_pos hQ
  have hmu_alpha_pos : 0 < mu2 hQ * alpha := mul_pos hmu2_pos halpha
  have hw_pos : ∀ j : Fin d, 0 < wHatCoord Q xStar alpha beta2 phi delta x0 k j := fun j ↦
    (sq_pos_of_pos hmu_alpha_pos).trans_le (hw j)
  have hwMax_pos : 0 < wMax :=
    (hw_pos ⟨0, Nat.pos_of_neZero d⟩).trans_le
      (Finset.le_sup' (wHatCoord Q xStar alpha beta2 phi delta x0 k) (Finset.mem_univ _))
  have hVHat_herm : VHat.IsHermitian := isHermitian_diagonal _
  have hB_herm : B.IsHermitian := by
    simpa only [B, conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul (qBar hQ) hVHat_herm
  have hA_herm : A.IsHermitian :=
    (isHermitian_one).sub (by rw [IsHermitian, conjTranspose_smul, star_trivial, hB_herm.eq])
  have hB_ray : ∀ v : EuclideanSpace ℝ (Fin d),
      (mu1 hQ / Real.sqrt wMax) * ‖v‖ ^ 2 ≤ ⟪v, B.toEuclideanLin v⟫ ∧
        ⟪v, B.toEuclideanLin v⟫ ≤ alpha⁻¹ * ‖v‖ ^ 2 := fun v ↦ by
    let u : EuclideanSpace ℝ (Fin d) := (qBar hQ).toEuclideanLin v
    have hquad : ⟪v, B.toEuclideanLin v⟫ =
        ∑ j : Fin d,
          ‖u j‖ ^ 2 * (Real.sqrt (wHatCoord Q xStar alpha beta2 phi delta x0 k j))⁻¹ := by
      have h1 : ⟪v, B.toEuclideanLin v⟫ = ⟪u, VHat.toEuclideanLin u⟫ := by
        simpa only [B, u, conjTranspose_eq_transpose_of_trivial] using
          ((qBar hQ).inner_toEuclideanLin_toEuclideanLin VHat v).symm
      rw [h1, real_inner_comm]
      exact re_inner_toEuclideanLin_diagonal_apply_self _ u
    have hnorm_u_sq : ∑ j : Fin d, ‖u j‖ ^ 2 = ‖u‖ ^ 2 := (EuclideanSpace.norm_sq_eq u).symm
    have hVHat_lo : (Real.sqrt wMax)⁻¹ * ‖u‖ ^ 2 ≤ ⟪v, B.toEuclideanLin v⟫ := by
      rw [hquad, ← hnorm_u_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact inv_anti₀ (Real.sqrt_pos.mpr (hw_pos j))
        (Real.sqrt_le_sqrt (Finset.le_sup' _ (Finset.mem_univ j)))
    have hVHat_hi : ⟪v, B.toEuclideanLin v⟫ ≤ (mu2 hQ * alpha)⁻¹ * ‖u‖ ^ 2 := by
      rw [hquad, ← hnorm_u_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsq_le : mu2 hQ * alpha ≤
          Real.sqrt (wHatCoord Q xStar alpha beta2 phi delta x0 k j) := by
        rw [← Real.sqrt_sq hmu_alpha_pos.le]
        exact Real.sqrt_le_sqrt (hw j)
      exact inv_anti₀ hmu_alpha_pos hsq_le
    have hu_le : ‖u‖ ^ 2 ≤ mu2 hQ * ‖v‖ ^ 2 := by
      have hlin : ‖u‖ ≤ ‖qBar hQ‖ * ‖v‖ := by
        simpa [u, cstar_norm_def] using (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (qBar hQ)).le_opNorm v
      calc
        ‖u‖ ^ 2 ≤ (‖qBar hQ‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlin 2
        _ = mu2 hQ * ‖v‖ ^ 2 := by rw [mul_pow, mu2_def]
    have hu_ge : mu1 hQ * ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hvinv : v = (qBar hQ)⁻¹.toEuclideanLin u := by
        rw [show u = (qBar hQ).toEuclideanLin v from rfl, ← LinearMap.comp_apply,
          ← toLpLin_mul_same, Matrix.nonsing_inv_mul _
          ((qBar hQ).isUnit_iff_isUnit_det.mp (isUnit_qBar hQ)), toLpLin_one, LinearMap.id_apply]
      have hlin : ‖v‖ ≤ ‖(qBar hQ)⁻¹‖ * ‖u‖ := by
        conv_lhs => rw [hvinv]
        simpa [cstar_norm_def] using (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (qBar hQ)⁻¹).le_opNorm u
      have hinv_pos : 0 < ‖(qBar hQ)⁻¹‖ := norm_inv_pos_of_isUnit (isUnit_qBar hQ)
      have hlin2 : ‖(qBar hQ)⁻¹‖⁻¹ * ‖v‖ ≤ ‖u‖ := (inv_mul_le_iff₀ hinv_pos).mpr hlin
      calc
        mu1 hQ * ‖v‖ ^ 2 = (‖(qBar hQ)⁻¹‖⁻¹ * ‖v‖) ^ 2 := by rw [mul_pow, mu1_def]
        _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hinv_pos.le) (norm_nonneg _))
            hlin2 2
    refine ⟨?_, ?_⟩
    · calc
        (mu1 hQ / Real.sqrt wMax) * ‖v‖ ^ 2 = (Real.sqrt wMax)⁻¹ * (mu1 hQ * ‖v‖ ^ 2) := by
          rw [div_eq_inv_mul]; ring
        _ ≤ (Real.sqrt wMax)⁻¹ * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hu_ge (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ ≤ ⟪v, B.toEuclideanLin v⟫ := hVHat_lo
    · calc
        ⟪v, B.toEuclideanLin v⟫ ≤ (mu2 hQ * alpha)⁻¹ * ‖u‖ ^ 2 := hVHat_hi
        _ ≤ (mu2 hQ * alpha)⁻¹ * (mu2 hQ * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hu_le (inv_nonneg.mpr hmu_alpha_pos.le)
        _ = alpha⁻¹ * ‖v‖ ^ 2 := by field_simp [hmu2_pos.ne', halpha.ne']
  have hA_ray : ∀ v : EuclideanSpace ℝ (Fin d),
      0 ≤ ⟪v, A.toEuclideanLin v⟫ ∧
        ⟪v, A.toEuclideanLin v⟫ ≤ (1 - mu1 hQ * alpha / Real.sqrt wMax) * ‖v‖ ^ 2 := fun v ↦ by
    have hinner : ⟪v, A.toEuclideanLin v⟫ = ‖v‖ ^ 2 - alpha * ⟪v, B.toEuclideanLin v⟫ := by
      simp only [A, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toLpLin_one,
        LinearMap.id_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    obtain ⟨hBlo, hBhi⟩ := hB_ray v
    rw [hinner]
    refine ⟨?_, ?_⟩
    · have hmul : alpha * ⟪v, B.toEuclideanLin v⟫ ≤ alpha * (alpha⁻¹ * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hBhi halpha.le
      rw [← mul_assoc, mul_inv_cancel₀ halpha.ne', one_mul] at hmul
      linarith
    · have hmul : alpha * ((mu1 hQ / Real.sqrt wMax) * ‖v‖ ^ 2) ≤
          alpha * ⟪v, B.toEuclideanLin v⟫ := mul_le_mul_of_nonneg_left hBlo halpha.le
      rw [show alpha * ((mu1 hQ / Real.sqrt wMax) * ‖v‖ ^ 2) =
          (mu1 hQ * alpha / Real.sqrt wMax) * ‖v‖ ^ 2 by ring] at hmul
      linarith
  have hA_psd : A.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hA_herm fun x ↦ ?_
    have h0 := (hA_ray (WithLp.toLp 2 x)).1
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply] at h0
  have heigMax_le : hA_psd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      1 - mu1 hQ * alpha / Real.sqrt wMax := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    let i0 : Fin d := e ⟨0, Fintype.card_pos⟩
    let v : EuclideanSpace ℝ (Fin d) := hA_psd.isHermitian.eigenvectorBasis i0
    have hv_norm : ‖v‖ = 1 := hA_psd.isHermitian.eigenvectorBasis.orthonormal.1 i0
    have hAv : A.toEuclideanLin v = hA_psd.isHermitian.eigenvalues i0 • v := by
      apply WithLp.ofLp_injective 2
      simpa [v, toLpLin_apply] using hA_psd.isHermitian.mulVec_eigenvectorBasis i0
    have hinner : ⟪v, A.toEuclideanLin v⟫ =
        hA_psd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [hAv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
      dsimp [i0]
      exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA_psd.isHermitian _
    have hup := (hA_ray v).2
    rwa [hinner, hv_norm, one_pow, mul_one] at hup
  rw [gBar_adamNoMomIter_succ hQ xStar alpha beta2 phi delta x0 k]
  refine (hA_psd.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm _).trans ?_
  exact mul_le_mul_of_nonneg_right heigMax_le (norm_nonneg _)

end AdamContraction

end Papers.arxiv_2402_07114
