module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas A. Corbin, Boris Kramer, "Scalable
   Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems",
   arXiv:2408.08970v1, https://arxiv.org/abs/2408.08970v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08970.PolynomialHJBEquivalence

import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $k$-Way Lyapunov Invertibility (Theorem 3) and Recursive Symmetric Energy Solvers (Algorithm 1)

This module completes Section III.A (`arXiv:2408.08970v1`) under standard Lean axioms by proving
invertibility of $k$-way Lyapunov matrices for Hurwitz-stable matrices, uniqueness of symmetric
solutions, and correctness of Algorithm 1 for computing degree-`2..d` past and future
$\mathcal{H}_\infty$ energy coefficients:

1. **$k$-way Lyapunov invertibility (Theorem 3)**:
   - Recursive Kronecker-sum factorization of `kWayLyapunov (k + 1) M` and Kronecker similarity
     conjugation via `Matrix.GeneralLinearGroup`.
   - Invertibility `kWayLyapunov_isUnit_of_isHurwitzStable` for every Hurwitz-stable real matrix
     `M` and `1 ≤ k`, yielding `pastLinearSysLHS_isUnit` (under reverse-time Hurwitz stability
     `(-(A + B Bᵀ V₂)).IsHurwitzStable`) and `futureLinearSysLHS_isUnit` (under
     `(A - η B Bᵀ W₂).IsHurwitzStable`), together with unique solvability of the linear systems.
2. **Uniqueness of symmetric solutions (Remark 2) and Algorithm 1**:
   - Contraction invariance `symmetrizeCoeff_solves_dotProduct_kronPow` and symmetric uniqueness
     `eq_of_isSymmetricCoeff_of_kWayLyapunov_contraction`.
   - Recursive symmetric solvers `pastEnergyCoeffs` and `futureEnergyCoeffs` (Algorithm 1), proved
     to produce symmetric coefficients solving the past and future HJB PDEs up to `o(‖x‖ ^ d)` as
     `x → 0` (`pastEnergyCoeffs_isLittleO`, `futureEnergyCoeffs_isLittleO`) and to be the unique
     symmetric solutions (`pastEnergyCoeffs_unique`, `futureEnergyCoeffs_unique`), together with
     critical-gain link `gammaZero_le_of_futureEnergy_poly_coeffs`, general stabilizing-ARE and
     open-loop (`η = 0`, `γ = 1`) solvability, and `1 < γ` unconditional solvability.

## Main declarations

* `Papers.arxiv_2408_08970.kWayLyapunov_isUnit_of_isHurwitzStable`,
  `Papers.arxiv_2408_08970.pastLinearSysLHS_isUnit`,
  `Papers.arxiv_2408_08970.futureLinearSysLHS_isUnit`: **Theorem 3** — every `k`-way Lyapunov
  matrix of a Hurwitz-stable (or anti-Hurwitz) matrix (`1 ≤ k`) is invertible.
* `Papers.arxiv_2408_08970.symmetrizeCoeff_solves_dotProduct_kronPow`,
  `Papers.arxiv_2408_08970.eq_of_isSymmetricCoeff_of_kWayLyapunov_contraction`: **Remark 2** —
  symmetrization preserves the polynomial equation and yields the unique symmetric solution.
* `Papers.arxiv_2408_08970.solveLinearSys`,
  `Papers.arxiv_2408_08970.pastEnergyCoeffs`,
  `Papers.arxiv_2408_08970.futureEnergyCoeffs`,
  `Papers.arxiv_2408_08970.pastEnergyCoeffs_isLittleO`,
  `Papers.arxiv_2408_08970.futureEnergyCoeffs_isLittleO`,
  `Papers.arxiv_2408_08970.pastEnergyCoeffs_unique`,
  `Papers.arxiv_2408_08970.futureEnergyCoeffs_unique`,
  `Papers.arxiv_2408_08970.pastEnergy_poly_coeffs_thm1`,
  `Papers.arxiv_2408_08970.futureEnergy_poly_coeffs_thm2`,
  `Papers.arxiv_2408_08970.gammaZero_le_of_futureEnergy_poly_coeffs`,
  `Papers.arxiv_2408_08970.exists_past_and_future_polyEnergy_of_isStabilizingARE`,
  `Papers.arxiv_2408_08970.exists_past_and_future_polyEnergy_zero`,
  `Papers.arxiv_2408_08970.exists_past_and_future_polyEnergy_of_one_lt`: **Theorems 1–3 &
  Algorithm 1** — forward characterization, critical-gain `gammaZero` bound, recursive
  construction, symmetry, HJB `o(‖x‖ ^ d)` accuracy, and uniqueness of the degree-`2..d` past and
  future $\mathcal{H}_\infty$ energy coefficients across general `η`, open-loop `η = 0`, and
  `1 < γ`.

## Source correspondence

Corresponds to Nicholas A. Corbin and Boris Kramer, `arXiv:2408.08970v1`:
* Section III.A:
  - Remark 2 (lines 958–962): `symmetrizeCoeff_solves_dotProduct_kronPow`,
    `eq_of_isSymmetricCoeff_of_kWayLyapunov_contraction`.
  - Theorem 3 (lines 969–978): `kWayLyapunov_isUnit_of_isHurwitzStable`,
    `pastLinearSysLHS_isUnit`, `futureLinearSysLHS_isUnit`, `existsUnique_pastLinearSys_sol`,
    `existsUnique_futureLinearSys_sol`.
  - Algorithm 1 (, lines 981–993) & Theorems 1–2: `pastEnergyCoeffs`, `futureEnergyCoeffs`,
    `pastEnergyCoeffs_isLittleO`, `futureEnergyCoeffs_isLittleO`,
    `pastEnergyCoeffs_unique`, `futureEnergyCoeffs_unique`,
    `pastEnergy_poly_coeffs_thm1`, `futureEnergy_poly_coeffs_thm2`,
    `gammaZero_le_of_futureEnergy_poly_coeffs`,
    `exists_past_and_future_polyEnergy_of_isStabilizingARE`,
    `exists_past_and_future_polyEnergy_zero`, `exists_past_and_future_polyEnergy_of_one_lt`.

## Formalization Notes

In the proof of Theorem 3 (`main.tex:974–976`), the text writes that `A + B Bᵀ V₂` is
asymptotically stable; per Eq. (6) (`main.tex:568`, citing Scherpen 1996, Thm. 5.2), it is
`-(A + B Bᵀ V₂)` that is Hurwitz stable while `A + B Bᵀ V₂` is anti-Hurwitz. Because
`ℒ_k(A + B Bᵀ V₂)ᵀ = -ℒ_k(-(A + B Bᵀ V₂))ᵀ`, Theorem 3's invertibility conclusion holds
unchanged (`pastLinearSysLHS_isUnit`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_08970

open Matrix Filter
open scoped Kronecker Topology Asymptotics

/-! ### 1. $k$-way Lyapunov invertibility (Theorem 3) -/

private lemma isStrictlyAccretive_reindexMat {a b : ℕ} (h : a = b)
    {M : Matrix (Fin a) (Fin a) ℝ} (hM : M.IsStrictlyAccretive) :
    (reindexMat h h M).IsStrictlyAccretive := by
  subst h
  simpa only [reindexMat_rfl] using hM

private lemma kWayLyapunov_kronMat_one {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    kWayLyapunov (k + 1) M =
      reindexMat (pow_succ n k).symm (pow_succ n k).symm
        (kronMat (kWayLyapunov k M) (1 : Matrix (Fin n) (Fin n) ℝ) +
          kronMat (1 : Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ) M) := by
  ext idx₁ idx₂
  obtain ⟨α, rfl⟩ := (finTensorEquiv n (k + 1)).surjective idx₁
  obtain ⟨β, rfl⟩ := (finTensorEquiv n (k + 1)).surjective idx₂
  let α' : Fin k → Fin n := fun r ↦ α r.castSucc
  let β' : Fin k → Fin n := fun r ↦ β r.castSucc
  have hL : Fin.cast (pow_succ n k) (finTensorEquiv n (k + 1) α) =
      finProdFinEquiv (finTensorEquiv n k α', α (Fin.last k)) := by
    ext; simp [finTensorEquiv_succ_apply, α']
  have hR : Fin.cast (pow_succ n k) (finTensorEquiv n (k + 1) β) =
      finProdFinEquiv (finTensorEquiv n k β', β (Fin.last k)) := by
    ext; simp [finTensorEquiv_succ_apply, β']
  rw [kWayLyapunov_apply_finTensorEquiv, Fin.sum_univ_castSucc, reindexMat_apply]
  change (∑ i : Fin k, if ∀ q : Fin (k + 1), q ≠ i.castSucc → α q = β q then
        M (α i.castSucc) (β i.castSucc) else 0) +
      (if ∀ q : Fin (k + 1), q ≠ Fin.last k → α q = β q then
        M (α (Fin.last k)) (β (Fin.last k)) else 0) =
    (kronMat (kWayLyapunov k M) (1 : Matrix (Fin n) (Fin n) ℝ) +
      kronMat (1 : Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ) M)
      (Fin.cast (pow_succ n k) (finTensorEquiv n (k + 1) α))
      (Fin.cast (pow_succ n k) (finTensorEquiv n (k + 1) β))
  rw [hL, hR, Matrix.add_apply, kronMat_apply_finProdFinEquiv, kronMat_apply_finProdFinEquiv,
    kWayLyapunov_apply_finTensorEquiv, Matrix.one_apply, Matrix.one_apply]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have heq : (∀ q : Fin (k + 1), q ≠ r.castSucc → α q = β q) ↔
        ((∀ q : Fin k, q ≠ r → α' q = β' q) ∧ α (Fin.last k) = β (Fin.last k)) := by
      constructor
      · intro h
        exact ⟨fun q hq ↦ h q.castSucc (fun h0 ↦ hq (Fin.castSucc_injective k h0)),
          h (Fin.last k) (Fin.castSucc_ne_last r).symm⟩
      · rintro ⟨h1, hlast⟩ q hqr
        refine Fin.lastCases (fun _ ↦ hlast)
          (fun q' hq' ↦ h1 q' fun h0 ↦ hq' (congrArg Fin.castSucc h0)) q hqr
    by_cases hcond : ∀ q : Fin (k + 1), q ≠ r.castSucc → α q = β q
    · have hp := heq.mp hcond
      rw [ite_eq_left hcond, ite_eq_left hp.1, ite_eq_left hp.2, mul_one]
    · have hnp := mt heq.mpr hcond
      rw [ite_eq_right hcond]
      by_cases h1 : ∀ q : Fin k, q ≠ r → α' q = β' q
      · have h2 : α (Fin.last k) ≠ β (Fin.last k) := fun h ↦ hnp ⟨h1, h⟩
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  · have heq : (∀ q : Fin (k + 1), q ≠ Fin.last k → α q = β q) ↔
        (finTensorEquiv n k α' = finTensorEquiv n k β') := by
      rw [(finTensorEquiv n k).injective.eq_iff, funext_iff]
      constructor
      · intro h q; exact h q.castSucc (Fin.castSucc_ne_last q)
      · intro h q hq; refine Fin.lastCases (fun h' ↦ absurd rfl h') (fun q' _ ↦ h q') q hq
    by_cases hcond : ∀ q : Fin (k + 1), q ≠ Fin.last k → α q = β q
    · rw [ite_eq_left hcond, ite_eq_left (heq.mp hcond), one_mul]
    · rw [ite_eq_right hcond, ite_eq_right (mt heq.mpr hcond), zero_mul]

private lemma kWayLyapunov_isStrictlyAccretive_of_isStrictlyAccretive {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsStrictlyAccretive) :
    ∀ k : ℕ, 1 ≤ k → (kWayLyapunov k M).IsStrictlyAccretive := by
  intro k hk
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
  induction k' with
  | zero =>
    have h1 : kWayLyapunov 1 M = reindexMat (pow_one n).symm (pow_one n).symm M := by
      calc kWayLyapunov 1 M
          = reindexMat (pow_one n).symm (pow_one n).symm
              (reindexMat (pow_one n) (pow_one n) (kWayLyapunov 1 M)) := by
              rw [reindexMat_trans, reindexMat_rfl]
        _ = reindexMat (pow_one n).symm (pow_one n).symm M := by rw [kWayLyapunov_one M]
    rw [h1]
    exact isStrictlyAccretive_reindexMat (pow_one n).symm hM
  | succ k' ih =>
    have hstep := ih (by omega : 1 ≤ k' + 1)
    rw [kWayLyapunov_kronMat_one]
    have hksum : (kronMat (kWayLyapunov (k' + 1) M) (1 : Matrix (Fin n) (Fin n) ℝ) +
          kronMat (1 : Matrix (Fin (n ^ (k' + 1))) (Fin (n ^ (k' + 1))) ℝ) M) =
        (kroneckerSum (kWayLyapunov (k' + 1) M) M).submatrix finProdFinEquiv.symm
          finProdFinEquiv.symm := by
      ext i j
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨a₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.kroneckerSum_apply,
        kronMat_apply_finProdFinEquiv, Equiv.symm_apply_apply, Matrix.one_apply]
      split_ifs <;> ring
    have hsub_acc :
        ((kroneckerSum (kWayLyapunov (k' + 1) M) M).submatrix finProdFinEquiv.symm
          finProdFinEquiv.symm).IsStrictlyAccretive := by
      have hacc := isStrictlyAccretive_kroneckerSum_of_left hstep hM.isAccretive
      rw [Matrix.isStrictlyAccretive_real_iff_dotProduct] at hacc ⊢
      intro v hv
      let v' : Fin (n ^ (k' + 1)) × Fin n → ℝ := v ∘ finProdFinEquiv
      have hv' : v' ≠ 0 := fun h0 ↦ hv (funext fun idx ↦ by
        have h := congr_fun h0 (finProdFinEquiv.symm idx)
        simpa only [v', Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] using h)
      have hdot : v ⬝ᵥ (((kroneckerSum (kWayLyapunov (k' + 1) M) M).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ v) =
          v' ⬝ᵥ (kroneckerSum (kWayLyapunov (k' + 1) M) M *ᵥ v') := by
        simp only [dotProduct, mulVec, submatrix_apply]
        rw [← finProdFinEquiv.sum_comp]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 1
        rw [← finProdFinEquiv.sum_comp]
        simp [v']
      rw [hdot]
      exact hacc v' hv'
    rw [hksum]
    exact isStrictlyAccretive_reindexMat (pow_succ n (k' + 1)).symm hsub_acc

private lemma kWayLyapunov_conj {n : ℕ} (k : ℕ)
    (T : Matrix.GeneralLinearGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Tk : Matrix.GeneralLinearGroup (Fin (n ^ k)) ℝ,
      (Tk : Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ) * kWayLyapunov k M *
          ((Tk⁻¹ : Matrix.GeneralLinearGroup (Fin (n ^ k)) ℝ) :
            Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ) =
        kWayLyapunov k ((T : Matrix (Fin n) (Fin n) ℝ) * M *
          ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
  induction k with
  | zero =>
    refine ⟨1, ?_⟩
    rw [Units.val_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, kWayLyapunov_zero,
      kWayLyapunov_zero]
  | succ k ih =>
    obtain ⟨Tk, hTk⟩ := ih
    let Tm : Matrix (Fin n) (Fin n) ℝ := T
    let Tmi : Matrix (Fin n) (Fin n) ℝ := (T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ)
    let Tkm : Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ := Tk
    let Tkmi : Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ :=
      (Tk⁻¹ : Matrix.GeneralLinearGroup (Fin (n ^ k)) ℝ)
    have hTkm_r : Tkm * Tkmi = 1 := by
      change (Tk * Tk⁻¹ : Matrix.GeneralLinearGroup (Fin (n ^ k)) ℝ).val = 1; simp
    have hTkm_l : Tkmi * Tkm = 1 := by
      change (Tk⁻¹ * Tk : Matrix.GeneralLinearGroup (Fin (n ^ k)) ℝ).val = 1; simp
    have hTm_r : Tm * Tmi = 1 := by
      change (T * T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val = 1; simp
    have hTm_l : Tmi * Tm = 1 := by
      change (T⁻¹ * T : Matrix.GeneralLinearGroup (Fin n) ℝ).val = 1; simp
    let U : Matrix (Fin (n ^ (k + 1))) (Fin (n ^ (k + 1))) ℝ :=
      reindexMat (pow_succ n k).symm (pow_succ n k).symm (kronMat Tkm Tm)
    let Ui : Matrix (Fin (n ^ (k + 1))) (Fin (n ^ (k + 1))) ℝ :=
      reindexMat (pow_succ n k).symm (pow_succ n k).symm (kronMat Tkmi Tmi)
    have hmul_U : U * Ui = 1 := by
      dsimp only [U, Ui]
      rw [reindexMat_mul, kronMat_mul_kronMat, hTkm_r, hTm_r, kronMat_one_one, reindexMat_one]
    have hmul_Ui : Ui * U = 1 := by
      dsimp only [U, Ui]
      rw [reindexMat_mul, kronMat_mul_kronMat, hTkm_l, hTm_l, kronMat_one_one, reindexMat_one]
    let Tsucc : Matrix.GeneralLinearGroup (Fin (n ^ (k + 1))) ℝ := ⟨U, Ui, hmul_U, hmul_Ui⟩
    refine ⟨Tsucc, ?_⟩
    change U * kWayLyapunov (k + 1) M * Ui = kWayLyapunov (k + 1) (Tm * M * Tmi)
    dsimp only [U, Ui]
    rw [kWayLyapunov_kronMat_one M, kWayLyapunov_kronMat_one (Tm * M * Tmi),
      reindexMat_mul, reindexMat_mul, Matrix.mul_add, Matrix.add_mul,
      kronMat_mul_kronMat, kronMat_mul_kronMat, kronMat_mul_kronMat, kronMat_mul_kronMat,
      Matrix.mul_one, Matrix.mul_one, hTkm_r, hTm_r]
    have hconj : Tkm * kWayLyapunov k M * Tkmi = kWayLyapunov k (Tm * M * Tmi) := hTk
    rw [hconj]

/-- **Theorem 3 (Invertibility of `k`-way Lyapunov matrices for Hurwitz-stable matrices)**:
for every Hurwitz-stable real matrix `M : Matrix (Fin n) (Fin n) ℝ` and every `1 ≤ k`,
`kWayLyapunov k M` and its transpose `(kWayLyapunov k M)ᵀ` are invertible (`IsUnit`), so
`((kWayLyapunov k M)ᵀ) *ᵥ v = b` has a unique solution for every right-hand side `b`. -/
theorem kWayLyapunov_isUnit_of_isHurwitzStable {n k : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHurwitzStable) :
    IsUnit (kWayLyapunov k M) ∧ IsUnit (kWayLyapunov k M)ᵀ := by
  obtain ⟨T, hT⟩ := exists_gl_conj_isStrictlyAccretive_of_isHurwitzStable hM
  obtain ⟨Tk, hTk⟩ := kWayLyapunov_conj k T M
  let M' := -((T : Matrix (Fin n) (Fin n) ℝ) * M *
    ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
  have hacc : (kWayLyapunov k M').IsStrictlyAccretive :=
    kWayLyapunov_isStrictlyAccretive_of_isStrictlyAccretive hT k hk
  have hunit' : IsUnit (kWayLyapunov k M') := hacc.isUnit
  have hneg : kWayLyapunov k (-M') = -kWayLyapunov k M' := by
    rw [← neg_one_smul ℝ M', kWayLyapunov_smul, neg_one_smul]
  have hunit_conj : IsUnit (kWayLyapunov k ((T : Matrix (Fin n) (Fin n) ℝ) * M *
      ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))) := by
    have hM_eq : (T : Matrix (Fin n) (Fin n) ℝ) * M *
        ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = -M' := by
      simp [M']
    rw [hM_eq, hneg]
    exact hunit'.neg
  rw [← hTk] at hunit_conj
  have hdet_conj : IsUnit ((Tk : Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ) * kWayLyapunov k M *
      ((Tk⁻¹ : Matrix.GeneralLinearGroup (Fin (n ^ k)) ℝ) :
        Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit_conj
  rw [Matrix.det_mul, Matrix.det_mul] at hdet_conj
  have hdet_M : IsUnit (kWayLyapunov k M).det :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hdet_conj)
  have hunit_M : IsUnit (kWayLyapunov k M) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet_M
  refine ⟨hunit_M, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [Matrix.det_transpose]
  exact hdet_M

/-- **Theorem 3 (Past linear system invertibility)**: for any stabilizing past ARE solution `V₂`
(meaning `-(A + B Bᵀ V₂)` is Hurwitz stable), `pastLinearSysLHS sys v₂ k` is invertible for every
degree `k ≥ 1`. -/
theorem pastLinearSysLHS_isUnit {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    {v₂ : Fin (n ^ 2) → ℝ} (hstab : (-(sys.A + sys.B * sys.Bᵀ * quadEnergyMat v₂)).IsHurwitzStable)
    {k : ℕ} (hk : 1 ≤ k) :
    IsUnit (pastLinearSysLHS sys v₂ k) := by
  have hneg := (kWayLyapunov_isUnit_of_isHurwitzStable hk hstab).2
  rw [pastLinearSysLHS_def]
  have heq : (kWayLyapunov k (-(sys.A + sys.B * sys.Bᵀ * quadEnergyMat v₂)))ᵀ =
      -(kWayLyapunov k (sys.A + sys.B * sys.Bᵀ * quadEnergyMat v₂))ᵀ := by
    rw [← neg_one_smul ℝ (sys.A + _), kWayLyapunov_smul, neg_one_smul, transpose_neg]
  rw [heq] at hneg
  simpa only [neg_neg] using hneg.neg

/-- **Theorem 3 (Future linear system invertibility)**: for any stabilizing future ARE solution `W₂`
(meaning `A - η B Bᵀ W₂` is Hurwitz stable), `futureLinearSysLHS sys η w₂ k` is invertible for
every degree `k ≥ 1`. -/
theorem futureLinearSysLHS_isUnit {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (η : ℝ) {w₂ : Fin (n ^ 2) → ℝ}
    (hstab : (sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat w₂)).IsHurwitzStable)
    {k : ℕ} (hk : 1 ≤ k) :
    IsUnit (futureLinearSysLHS sys η w₂ k) := by
  rw [futureLinearSysLHS_def]
  exact (kWayLyapunov_isUnit_of_isHurwitzStable hk hstab).2

/-- **Theorem 3 (Unique solvability of the past energy linear system)**: under reverse-time
Hurwitz stability `(-(A + B Bᵀ V₂)).IsHurwitzStable`, for every `k ≥ 1` and right-hand side `b`,
the linear system `pastLinearSysLHS sys v₂ k *ᵥ vTilde = b` has a unique solution. -/
theorem existsUnique_pastLinearSys_sol {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    {v₂ : Fin (n ^ 2) → ℝ} (hstab : (-(sys.A + sys.B * sys.Bᵀ * quadEnergyMat v₂)).IsHurwitzStable)
    {k : ℕ} (hk : 1 ≤ k) (b : Fin (n ^ k) → ℝ) :
    ∃! vTilde : Fin (n ^ k) → ℝ, pastLinearSysLHS sys v₂ k *ᵥ vTilde = b := by
  have hunit := pastLinearSysLHS_isUnit sys hstab hk
  refine ⟨(pastLinearSysLHS sys v₂ k)⁻¹ *ᵥ b, ?_, fun w hw ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  · exact (Matrix.mulVec_injective_iff_isUnit.mpr hunit) (by
      rw [hw, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec])

/-- **Theorem 3 (Unique solvability of the future energy linear system)**: under Hurwitz stability
`(A - η B Bᵀ W₂).IsHurwitzStable`, for every `k ≥ 1` and right-hand side `b`, the linear system
`futureLinearSysLHS sys η w₂ k *ᵥ wTilde = b` has a unique solution. -/
theorem existsUnique_futureLinearSys_sol {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (η : ℝ) {w₂ : Fin (n ^ 2) → ℝ}
    (hstab : (sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat w₂)).IsHurwitzStable)
    {k : ℕ} (hk : 1 ≤ k) (b : Fin (n ^ k) → ℝ) :
    ∃! wTilde : Fin (n ^ k) → ℝ, futureLinearSysLHS sys η w₂ k *ᵥ wTilde = b := by
  have hunit := futureLinearSysLHS_isUnit sys η hstab hk
  refine ⟨(futureLinearSysLHS sys η w₂ k)⁻¹ *ᵥ b, ?_, fun w hw ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  · exact (Matrix.mulVec_injective_iff_isUnit.mpr hunit) (by
      rw [hw, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec])

/-! ### 2. Uniqueness of symmetric solutions (Remark 2) and Algorithm 1 -/

/-- **Remark 2 (Symmetrization preserves polynomial contraction)**: symmetrizing any solution `ṽ`
to `(kWayLyapunov k M)ᵀ *ᵥ ṽ = b` preserves the Kronecker polynomial equation
`((kWayLyapunov k M)ᵀ *ᵥ symmetrizeCoeff ṽ) ⬝ᵥ x^{[k]} = b ⬝ᵥ x^{[k]}` for all `x`. -/
theorem symmetrizeCoeff_solves_dotProduct_kronPow {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {vTilde b : Fin (n ^ k) → ℝ}
    (hsol : (kWayLyapunov k M)ᵀ *ᵥ vTilde = b) (x : Fin n → ℝ) :
    ((kWayLyapunov k M)ᵀ *ᵥ symmetrizeCoeff vTilde) ⬝ᵥ kronPow x k = b ⬝ᵥ kronPow x k := by
  rw [← symmetrizeCoeff_kWayLyapunov_transpose_mulVec M vTilde, hsol,
    symmetrizeCoeff_dotProduct_kronPow]

/-- **Remark 2 (Uniqueness of symmetric solutions)**: if `v₁` and `v₂` are symmetric and
`((kWayLyapunov k M)ᵀ *ᵥ v₁) ⬝ᵥ x^{[k]} = ((kWayLyapunov k M)ᵀ *ᵥ v₂) ⬝ᵥ x^{[k]}` for all `x`,
and either `M` or `-M` is Hurwitz stable (`1 ≤ k`), then `v₁ = v₂`. -/
theorem eq_of_isSymmetricCoeff_of_kWayLyapunov_contraction {n k : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHurwitzStable ∨ (-M).IsHurwitzStable)
    {v₁ v₂ : Fin (n ^ k) → ℝ} (hv₁ : IsSymmetricCoeff v₁) (hv₂ : IsSymmetricCoeff v₂)
    (heq : ∀ x : Fin n → ℝ, ((kWayLyapunov k M)ᵀ *ᵥ v₁) ⬝ᵥ kronPow x k =
        ((kWayLyapunov k M)ᵀ *ᵥ v₂) ⬝ᵥ kronPow x k) :
    v₁ = v₂ := by
  have hsym_eq : symmetrizeCoeff ((kWayLyapunov k M)ᵀ *ᵥ v₁) =
      symmetrizeCoeff ((kWayLyapunov k M)ᵀ *ᵥ v₂) :=
    (forall_dotProduct_kronPow_eq_iff_symmetrizeCoeff_eq _ _).mp fun x ↦ heq x
  rw [symmetrizeCoeff_kWayLyapunov_transpose_mulVec, symmetrizeCoeff_kWayLyapunov_transpose_mulVec,
    hv₁.symmetrizeCoeff_eq, hv₂.symmetrizeCoeff_eq] at hsym_eq
  have hunit : IsUnit (kWayLyapunov k M)ᵀ := by
    rcases hM with hpos | hneg
    · exact (kWayLyapunov_isUnit_of_isHurwitzStable hk hpos).2
    · have h := (kWayLyapunov_isUnit_of_isHurwitzStable hk hneg).2
      have hneg_eq : (kWayLyapunov k (-M))ᵀ = -(kWayLyapunov k M)ᵀ := by
        rw [← neg_one_smul ℝ M, kWayLyapunov_smul, neg_one_smul, transpose_neg]
      rw [hneg_eq] at h
      simpa only [neg_neg] using h.neg
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hunit) hsym_eq

/-- Invertible linear-system solver `L⁻¹ *ᵥ b` returning the unique vector `v` solving `L *ᵥ v = b`
when `IsUnit L`. -/
noncomputable def solveLinearSys {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    Fin N → ℝ :=
  L⁻¹ *ᵥ b

/-- Definitional expansion of `solveLinearSys`. -/
theorem solveLinearSys_def {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    solveLinearSys L b = L⁻¹ *ᵥ b := by rfl

/-- When `L` is invertible, `solveLinearSys L b` satisfies `L *ᵥ solveLinearSys L b = b`. -/
theorem mulVec_solveLinearSys {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : IsUnit L)
    (b : Fin N → ℝ) : L *ᵥ solveLinearSys L b = b := by
  rw [solveLinearSys_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL), Matrix.one_mulVec]

/-- **Algorithm 1 (Recursive Past Energy Coefficient Solver)**: given a degree-`2` coefficient `v₂`
(e.g. `reindexVec (sq n).symm (vecFlat V₂)` for the stabilizing past ARE solution `V₂`),
recursively constructs `pastEnergyCoeffs sys η v₂ k` by setting `k = 2 ↦ symmetrizeCoeff v₂` and,
for `k ≥ 3`, solving
`pastLinearSysLHS sys v₂ k *ᵥ ṽ_k = pastLinearSysRHS sys η (pastEnergyCoeffs ...) k`
and symmetrizing `v_k := symmetrizeCoeff ṽ_k`. -/
noncomputable def pastEnergyCoeffs {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (v₂ : Fin (n ^ 2) → ℝ) :
    ∀ k : ℕ, Fin (n ^ k) → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => symmetrizeCoeff v₂
  | k + 3 =>
    let prev : ∀ i : ℕ, Fin (n ^ i) → ℝ := fun i ↦
      if _h : i < k + 3 then pastEnergyCoeffs sys η v₂ i else 0
    symmetrizeCoeff (solveLinearSys (pastLinearSysLHS sys v₂ (k + 3))
      (pastLinearSysRHS sys η prev (k + 3)))

/-- All coefficients `pastEnergyCoeffs sys η v₂ k` (`2 ≤ k`) are symmetric (`IsSymmetricCoeff`). -/
theorem isSymmetricCoeff_pastEnergyCoeffs {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (v₂ : Fin (n ^ 2) → ℝ) :
    ∀ k : ℕ, 2 ≤ k → IsSymmetricCoeff (pastEnergyCoeffs sys η v₂ k) := by
  intro k hk
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  cases m with
  | zero =>
    rw [show 0 + 2 = 2 by omega, pastEnergyCoeffs]
    exact isSymmetricCoeff_symmetrizeCoeff _
  | succ m =>
    rw [show m + 1 + 2 = m + 3 by omega, pastEnergyCoeffs]
    exact isSymmetricCoeff_symmetrizeCoeff _

/-- At degree `2`, `reindexVec (sq n).symm (vecFlat V₂)` is symmetric whenever `V₂.IsSymm`, is
fixed by `pastEnergyCoeffs`, and recovers `V₂` under `quadEnergyMat`. -/
theorem pastEnergyCoeffs_two_of_isSymm {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    {V₂ : Matrix (Fin n) (Fin n) ℝ} (hV₂ : V₂.IsSymm) :
    let v₂ : Fin (n ^ 2) → ℝ := reindexVec (sq n).symm (vecFlat V₂)
    IsSymmetricCoeff v₂ ∧ pastEnergyCoeffs sys η v₂ 2 = v₂ ∧ quadEnergyMat v₂ = V₂ := by
  intro v₂
  have hsym : IsSymmetricCoeff v₂ := by
    rw [isSymmetricCoeff_iff_perm]
    intro α σ
    have hidx : ∀ β : Fin 2 → Fin n,
        Fin.cast (sq n) (finTensorEquiv n 2 β) = finProdFinEquiv (β 0, β 1) := fun β ↦ by
      ext
      have h0 : (Fin.last 0).castSucc = (0 : Fin 2) := by decide
      have h1 : Fin.last 1 = (1 : Fin 2) := by decide
      rw [Fin.val_cast, finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
        finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
        finTensorEquiv_zero_apply, h0, h1, finProdFinEquiv_apply_val]
      ring
    change v₂ (finTensorEquiv n 2 α) = v₂ (finTensorEquiv n 2 (α ∘ σ))
    rw [show v₂ = reindexVec (sq n).symm (vecFlat V₂) from rfl, reindexVec_apply,
      reindexVec_apply, hidx, hidx, vecFlat_apply_finProdFinEquiv, vecFlat_apply_finProdFinEquiv]
    have hcard : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by omega
    rcases hcard (σ 0) with h0 | h0 <;> rcases hcard (σ 1) with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · simp only [Function.comp_apply, h0, h1]
    · have hsymV : V₂ (α 0) (α 1) = V₂ (α 1) (α 0) := by
        calc V₂ (α 0) (α 1) = V₂ᵀ (α 0) (α 1) := by rw [hV₂.eq]
          _ = V₂ (α 1) (α 0) := rfl
      simpa only [Function.comp_apply, h0, h1] using hsymV.symm
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  refine ⟨hsym, ?_, ?_⟩
  · rw [pastEnergyCoeffs, hsym.symmetrizeCoeff_eq]
  · apply vecFlat_injective
    have h1 : reindexVec (sq n).symm (vecFlat (quadEnergyMat v₂)) = v₂ :=
      hsym.vecFlat_quadEnergyMat
    have h2 : reindexVec (sq n) (reindexVec (sq n).symm (vecFlat (quadEnergyMat v₂))) =
        reindexVec (sq n) v₂ := congr_arg (reindexVec (sq n)) h1
    rw [reindexVec_trans, reindexVec_rfl] at h2
    rw [h2]
    change reindexVec (sq n) (reindexVec (sq n).symm (vecFlat V₂)) = vecFlat V₂
    rw [reindexVec_trans, reindexVec_rfl]

private lemma pastEnergyCoeffs_succ3 {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (v₂ : Fin (n ^ 2) → ℝ) (k : ℕ) :
    pastEnergyCoeffs sys η v₂ (k + 3) =
      symmetrizeCoeff (solveLinearSys (pastLinearSysLHS sys v₂ (k + 3))
        (pastLinearSysRHS sys η
          (fun i ↦ if i < k + 3 then pastEnergyCoeffs sys η v₂ i else 0) (k + 3))) := by
  rw [pastEnergyCoeffs]; rfl

/-- **Theorem 1 & Algorithm 1 (Solvability & Past HJB vanishing to `o(‖x‖ ^ d)`)**:
if `V₂` is a symmetric stabilizing past ARE solution
(`IsStabilizingPastARE sys.A sys.B sys.C η V₂`), then setting
`v₂ := reindexVec (sq n).symm (vecFlat V₂)` and `v := pastEnergyCoeffs sys η v₂`, every `v k`
(`2 ≤ k`) is symmetric and `polyEnergy d v` solves the past HJB PDE up to `o(‖x‖ ^ d)` as
`x → 0` for every truncation degree `d ≥ 2`. -/
theorem pastEnergyCoeffs_isLittleO {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    {V₂ : Matrix (Fin n) (Fin n) ℝ} (hV₂ : IsStabilizingPastARE sys.A sys.B sys.C η V₂)
    (d : ℕ) (hd : 2 ≤ d) :
    (∀ k ∈ Finset.Icc 2 d,
      IsSymmetricCoeff (pastEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat V₂)) k)) ∧
      pastHJBOp sys.toControlAffineSystem η
        (polyEnergy d (pastEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat V₂)))) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ d := by
  let v₂ : Fin (n ^ 2) → ℝ := reindexVec (sq n).symm (vecFlat V₂)
  let v := pastEnergyCoeffs sys η v₂
  obtain ⟨_, hv2, hquad2⟩ := pastEnergyCoeffs_two_of_isSymm sys η hV₂.1.1
  have hsym_all : ∀ k ∈ Finset.Icc 2 d, IsSymmetricCoeff (v k) := fun k hk ↦
    isSymmetricCoeff_pastEnergyCoeffs sys η v₂ k (Finset.mem_Icc.mp hk).1
  refine ⟨hsym_all, (pastLinearSys_iff_pastHJBOp_isLittleO sys η d hd hsym_all).mpr ⟨?_, ?_⟩⟩
  · have hv2' : v 2 = v₂ := hv2
    rw [hv2', hquad2]; exact hV₂.1.2.2
  · intro k hk x
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk3
    have hv2' : v 2 = v₂ := hv2
    have hq : quadEnergyMat (v 2) = V₂ := by rw [hv2', hquad2]
    have hstab : (-(sys.A + sys.B * sys.Bᵀ * quadEnergyMat v₂)).IsHurwitzStable := by
      rw [hquad2]; exact hV₂.2
    have hunit := pastLinearSysLHS_isUnit sys hstab (by omega : 1 ≤ m + 3)
    let prev : ∀ i : ℕ, Fin (n ^ i) → ℝ := fun i ↦ if i < m + 3 then v i else 0
    have hrhs_eq : pastLinearSysRHS sys η v (m + 3) = pastLinearSysRHS sys η prev (m + 3) := by
      refine pastLinearSysRHS_congr sys η fun i hi ↦ ?_
      have hilt : i < m + 3 := by have := (Finset.mem_Icc.mp hi).2; omega
      simp [prev, hilt]
    have hv_def : v (m + 3) = symmetrizeCoeff (solveLinearSys (pastLinearSysLHS sys v₂ (m + 3))
        (pastLinearSysRHS sys η prev (m + 3))) :=
      pastEnergyCoeffs_succ3 sys η v₂ m
    have hv_lhs : pastLinearSysLHS sys (v 2) (m + 3) = pastLinearSysLHS sys v₂ (m + 3) := by
      rw [pastLinearSysLHS_def, pastLinearSysLHS_def, hq, hquad2]
    have hsol : (kWayLyapunov (m + 3) (sys.A + sys.B * sys.Bᵀ * quadEnergyMat v₂))ᵀ *ᵥ
          solveLinearSys (pastLinearSysLHS sys v₂ (m + 3)) (pastLinearSysRHS sys η prev (m + 3)) =
        pastLinearSysRHS sys η prev (m + 3) := by
      rw [← pastLinearSysLHS_def sys v₂ (m + 3)]
      exact mulVec_solveLinearSys hunit _
    have hdot := symmetrizeCoeff_solves_dotProduct_kronPow
      (sys.A + sys.B * sys.Bᵀ * quadEnergyMat v₂) hsol x
    rw [sub_dotProduct, hv_lhs, hv_def, hrhs_eq]
    calc (pastLinearSysLHS sys v₂ (m + 3) *ᵥ
            symmetrizeCoeff (solveLinearSys (pastLinearSysLHS sys v₂ (m + 3))
              (pastLinearSysRHS sys η prev (m + 3)))) ⬝ᵥ kronPow x (m + 3) -
          pastLinearSysRHS sys η prev (m + 3) ⬝ᵥ kronPow x (m + 3)
        = ((kWayLyapunov (m + 3) (sys.A + sys.B * sys.Bᵀ * quadEnergyMat v₂))ᵀ *ᵥ
            symmetrizeCoeff (solveLinearSys (pastLinearSysLHS sys v₂ (m + 3))
              (pastLinearSysRHS sys η prev (m + 3)))) ⬝ᵥ kronPow x (m + 3) -
          pastLinearSysRHS sys η prev (m + 3) ⬝ᵥ kronPow x (m + 3) := by
          rw [pastLinearSysLHS_def sys v₂ (m + 3)]
      _ = 0 := by rw [hdot, sub_self]

/-- **Uniqueness of symmetric past energy polynomial coefficients (Theorems 1 & 3, Remark 2)**:
if `v` is any symmetric family of degree-`2..d` coefficients whose degree-`2` matrix is the
stabilizing past ARE solution `V₂` and whose `polyEnergy d v` satisfies the past HJB PDE up to
`o(‖x‖ ^ d)` as `x → 0`, then `v k = pastEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat V₂)) k`
for all `k ∈ [2, d]`. -/
theorem pastEnergyCoeffs_unique {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    {V₂ : Matrix (Fin n) (Fin n) ℝ} (hV₂ : IsStabilizingPastARE sys.A sys.B sys.C η V₂)
    (d : ℕ) (hd : 2 ≤ d) {v : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hv_sym : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (v i))
    (hv2 : quadEnergyMat (v 2) = V₂)
    (hHJB : pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) =o[𝓝 0]
      fun x : Fin n → ℝ ↦ ‖x‖ ^ d) :
    ∀ k ∈ Finset.Icc 2 d,
      v k = pastEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat V₂)) k := by
  let v₂ : Fin (n ^ 2) → ℝ := reindexVec (sq n).symm (vecFlat V₂)
  let vStar := pastEnergyCoeffs sys η v₂
  obtain ⟨_, hvStar2, hquadStar2⟩ := pastEnergyCoeffs_two_of_isSymm sys η hV₂.1.1
  obtain ⟨hstar_sym, hstar_O⟩ := pastEnergyCoeffs_isLittleO sys η hV₂ d hd
  have hlin_v := ((pastLinearSys_iff_pastHJBOp_isLittleO sys η d hd hv_sym).mp hHJB).2
  have hlin_star := ((pastLinearSys_iff_pastHJBOp_isLittleO sys η d hd hstar_sym).mp hstar_O).2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hkd⟩
    rcases hk2.eq_or_lt with rfl | hkgt
    · have hv2_sym : IsSymmetricCoeff (v 2) := hv_sym 2 hk
      have hvec : v 2 = v₂ := by
        rw [← hv2_sym.vecFlat_quadEnergyMat, hv2]
      exact hvec.trans hvStar2.symm
    · have hk3 : 3 ≤ k := hkgt
      have hprev : ∀ i ∈ Finset.Icc 2 (k - 1), v i = vStar i := fun i hi ↦
        ih i (by have := (Finset.mem_Icc.mp hi).2; omega)
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
            by have := (Finset.mem_Icc.mp hi).2; omega⟩)
      have hrhs : pastLinearSysRHS sys η v k = pastLinearSysRHS sys η vStar k :=
        pastLinearSysRHS_congr sys η hprev
      have hstab : (-(sys.A + sys.B * sys.Bᵀ * V₂)).IsHurwitzStable := hV₂.2
      refine eq_of_isSymmetricCoeff_of_kWayLyapunov_contraction (by omega : 1 ≤ k)
        (Or.inr hstab) (hv_sym k hk) (hstar_sym k hk) fun x ↦ ?_
      have hv_eq := hlin_v k (Finset.mem_Icc.mpr ⟨hk3, hkd⟩) x
      have hstar_eq := hlin_star k (Finset.mem_Icc.mpr ⟨hk3, hkd⟩) x
      rw [pastLinearSysLHS_def, hv2, sub_dotProduct, sub_eq_zero] at hv_eq
      rw [pastLinearSysLHS_def, hvStar2, hquadStar2, sub_dotProduct, sub_eq_zero] at hstar_eq
      change ((kWayLyapunov k (sys.A + sys.B * sys.Bᵀ * V₂))ᵀ *ᵥ vStar k) ⬝ᵥ kronPow x k =
        pastLinearSysRHS sys η vStar k ⬝ᵥ kronPow x k at hstar_eq
      rw [hv_eq, hrhs, ← hstar_eq]

/-- **Algorithm 1 (Recursive Future Energy Coefficient Solver)**: given a degree-`2` coefficient
`w₂`, recursively constructs `futureEnergyCoeffs sys η w₂ k` by setting `k = 2 ↦ symmetrizeCoeff w₂`
and, for `k ≥ 3`, solving `futureLinearSysLHS sys η w₂ k *ᵥ w̃_k = futureLinearSysRHS sys η ... k`
and symmetrizing `w_k := symmetrizeCoeff w̃_k`. -/
noncomputable def futureEnergyCoeffs {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (w₂ : Fin (n ^ 2) → ℝ) :
    ∀ k : ℕ, Fin (n ^ k) → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => symmetrizeCoeff w₂
  | k + 3 =>
    let prev : ∀ i : ℕ, Fin (n ^ i) → ℝ := fun i ↦
      if _h : i < k + 3 then futureEnergyCoeffs sys η w₂ i else 0
    symmetrizeCoeff (solveLinearSys (futureLinearSysLHS sys η w₂ (k + 3))
      (futureLinearSysRHS sys η prev (k + 3)))

/-- All coefficients `futureEnergyCoeffs sys η w₂ k` (`2 ≤ k`) are symmetric (`IsSymmetricCoeff`).
-/
theorem isSymmetricCoeff_futureEnergyCoeffs {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (w₂ : Fin (n ^ 2) → ℝ) :
    ∀ k : ℕ, 2 ≤ k → IsSymmetricCoeff (futureEnergyCoeffs sys η w₂ k) := by
  intro k hk
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  cases m with
  | zero =>
    rw [show 0 + 2 = 2 by omega, futureEnergyCoeffs]
    exact isSymmetricCoeff_symmetrizeCoeff _
  | succ m =>
    rw [show m + 1 + 2 = m + 3 by omega, futureEnergyCoeffs]
    exact isSymmetricCoeff_symmetrizeCoeff _

/-- At degree `2`, `futureEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat W₂)) 2` equals the
symmetric degree-`2` coefficient vector when `W₂.IsSymm`. -/
theorem futureEnergyCoeffs_two_of_isSymm {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    {W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₂ : W₂.IsSymm) :
    let w₂ : Fin (n ^ 2) → ℝ := reindexVec (sq n).symm (vecFlat W₂)
    IsSymmetricCoeff w₂ ∧ futureEnergyCoeffs sys η w₂ 2 = w₂ ∧ quadEnergyMat w₂ = W₂ := by
  intro w₂
  obtain ⟨hsym, _, hq⟩ := pastEnergyCoeffs_two_of_isSymm sys η hW₂
  refine ⟨hsym, ?_, hq⟩
  rw [futureEnergyCoeffs, hsym.symmetrizeCoeff_eq]

private lemma futureEnergyCoeffs_succ3 {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (w₂ : Fin (n ^ 2) → ℝ) (k : ℕ) :
    futureEnergyCoeffs sys η w₂ (k + 3) =
      symmetrizeCoeff (solveLinearSys (futureLinearSysLHS sys η w₂ (k + 3))
        (futureLinearSysRHS sys η
          (fun i ↦ if i < k + 3 then futureEnergyCoeffs sys η w₂ i else 0) (k + 3))) := by
  rw [futureEnergyCoeffs]; rfl

/-- **Theorem 2 & Algorithm 1 (Solvability & Future HJB vanishing to `o(‖x‖ ^ d)`)**:
if `W₂` is a symmetric stabilizing future ARE solution
(`IsStabilizingFutureARE sys.A sys.B sys.C η W₂`), then setting
`w₂ := reindexVec (sq n).symm (vecFlat W₂)` and `w := futureEnergyCoeffs sys η w₂`, every `w k`
(`2 ≤ k`) is symmetric and `polyEnergy d w` solves the future HJB PDE up to `o(‖x‖ ^ d)` as
`x → 0` for every truncation degree `d ≥ 2`. -/
theorem futureEnergyCoeffs_isLittleO {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    {W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₂ : IsStabilizingFutureARE sys.A sys.B sys.C η W₂)
    (d : ℕ) (hd : 2 ≤ d) :
    (∀ k ∈ Finset.Icc 2 d,
      IsSymmetricCoeff (futureEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat W₂)) k)) ∧
      futureHJBOp sys.toControlAffineSystem η
        (polyEnergy d (futureEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat W₂)))) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ d := by
  let w₂ : Fin (n ^ 2) → ℝ := reindexVec (sq n).symm (vecFlat W₂)
  let w := futureEnergyCoeffs sys η w₂
  obtain ⟨_, hw2, hquad2⟩ := futureEnergyCoeffs_two_of_isSymm sys η hW₂.1.1
  have hsym_all : ∀ k ∈ Finset.Icc 2 d, IsSymmetricCoeff (w k) := fun k hk ↦
    isSymmetricCoeff_futureEnergyCoeffs sys η w₂ k (Finset.mem_Icc.mp hk).1
  refine ⟨hsym_all, (futureLinearSys_iff_futureHJBOp_isLittleO sys η d hd hsym_all).mpr ⟨?_, ?_⟩⟩
  · have hw2' : w 2 = w₂ := hw2
    rw [hw2', hquad2]; exact hW₂.1.2.2
  · intro k hk x
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk3
    have hw2' : w 2 = w₂ := hw2
    have hq : quadEnergyMat (w 2) = W₂ := by rw [hw2', hquad2]
    have hstab : (sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat w₂)).IsHurwitzStable := by
      rw [hquad2]; exact hW₂.2
    have hunit := futureLinearSysLHS_isUnit sys η hstab (by omega : 1 ≤ m + 3)
    let prev : ∀ i : ℕ, Fin (n ^ i) → ℝ := fun i ↦ if i < m + 3 then w i else 0
    have hrhs_eq : futureLinearSysRHS sys η w (m + 3) =
        futureLinearSysRHS sys η prev (m + 3) := by
      refine futureLinearSysRHS_congr sys η fun i hi ↦ ?_
      have hilt : i < m + 3 := by have := (Finset.mem_Icc.mp hi).2; omega
      simp [prev, hilt]
    have hw_def : w (m + 3) = symmetrizeCoeff (solveLinearSys (futureLinearSysLHS sys η w₂ (m + 3))
        (futureLinearSysRHS sys η prev (m + 3))) :=
      futureEnergyCoeffs_succ3 sys η w₂ m
    have hw_lhs : futureLinearSysLHS sys η (w 2) (m + 3) = futureLinearSysLHS sys η w₂ (m + 3) := by
      rw [futureLinearSysLHS_def, futureLinearSysLHS_def, hq, hquad2]
    have hsol : (kWayLyapunov (m + 3) (sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat w₂)))ᵀ *ᵥ
          solveLinearSys (futureLinearSysLHS sys η w₂ (m + 3))
            (futureLinearSysRHS sys η prev (m + 3)) =
        futureLinearSysRHS sys η prev (m + 3) := by
      rw [← futureLinearSysLHS_def sys η w₂ (m + 3)]
      exact mulVec_solveLinearSys hunit _
    have hdot := symmetrizeCoeff_solves_dotProduct_kronPow
      (sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat w₂)) hsol x
    rw [sub_dotProduct, hw_lhs, hw_def, hrhs_eq]
    calc (futureLinearSysLHS sys η w₂ (m + 3) *ᵥ
            symmetrizeCoeff (solveLinearSys (futureLinearSysLHS sys η w₂ (m + 3))
              (futureLinearSysRHS sys η prev (m + 3)))) ⬝ᵥ kronPow x (m + 3) -
          futureLinearSysRHS sys η prev (m + 3) ⬝ᵥ kronPow x (m + 3)
        = ((kWayLyapunov (m + 3) (sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat w₂)))ᵀ *ᵥ
            symmetrizeCoeff (solveLinearSys (futureLinearSysLHS sys η w₂ (m + 3))
              (futureLinearSysRHS sys η prev (m + 3)))) ⬝ᵥ kronPow x (m + 3) -
          futureLinearSysRHS sys η prev (m + 3) ⬝ᵥ kronPow x (m + 3) := by
          rw [futureLinearSysLHS_def sys η w₂ (m + 3)]
      _ = 0 := by rw [hdot, sub_self]

/-- **Uniqueness of symmetric future energy polynomial coefficients (Theorems 2 & 3, Remark 2)**:
if `w` is any symmetric family of degree-`2..d` coefficients whose degree-`2` matrix is the
stabilizing future ARE solution `W₂` and whose `polyEnergy d w` satisfies the future HJB PDE up to
`o(‖x‖ ^ d)` as `x → 0`, then
`w k = futureEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat W₂)) k` for all `k ∈ [2, d]`. -/
theorem futureEnergyCoeffs_unique {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    {W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₂ : IsStabilizingFutureARE sys.A sys.B sys.C η W₂)
    (d : ℕ) (hd : 2 ≤ d) {w : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hw_sym : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (w i))
    (hw2 : quadEnergyMat (w 2) = W₂)
    (hHJB : futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) =o[𝓝 0]
      fun x : Fin n → ℝ ↦ ‖x‖ ^ d) :
    ∀ k ∈ Finset.Icc 2 d,
      w k = futureEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat W₂)) k := by
  let w₂ : Fin (n ^ 2) → ℝ := reindexVec (sq n).symm (vecFlat W₂)
  let wStar := futureEnergyCoeffs sys η w₂
  obtain ⟨_, hwStar2, hquadStar2⟩ := futureEnergyCoeffs_two_of_isSymm sys η hW₂.1.1
  obtain ⟨hstar_sym, hstar_O⟩ := futureEnergyCoeffs_isLittleO sys η hW₂ d hd
  have hlin_w := ((futureLinearSys_iff_futureHJBOp_isLittleO sys η d hd hw_sym).mp hHJB).2
  have hlin_star := ((futureLinearSys_iff_futureHJBOp_isLittleO sys η d hd hstar_sym).mp hstar_O).2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hkd⟩
    rcases hk2.eq_or_lt with rfl | hkgt
    · have hw2_sym : IsSymmetricCoeff (w 2) := hw_sym 2 hk
      have hvec : w 2 = w₂ := by
        rw [← hw2_sym.vecFlat_quadEnergyMat, hw2]
      exact hvec.trans hwStar2.symm
    · have hk3 : 3 ≤ k := hkgt
      have hprev : ∀ i ∈ Finset.Icc 2 (k - 1), w i = wStar i := fun i hi ↦
        ih i (by have := (Finset.mem_Icc.mp hi).2; omega)
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
            by have := (Finset.mem_Icc.mp hi).2; omega⟩)
      have hrhs : futureLinearSysRHS sys η w k = futureLinearSysRHS sys η wStar k :=
        futureLinearSysRHS_congr sys η hprev
      have hstab : (sys.A - η • (sys.B * sys.Bᵀ * W₂)).IsHurwitzStable := hW₂.2
      refine eq_of_isSymmetricCoeff_of_kWayLyapunov_contraction (by omega : 1 ≤ k)
        (Or.inl hstab) (hw_sym k hk) (hstar_sym k hk) fun x ↦ ?_
      have hw_eq := hlin_w k (Finset.mem_Icc.mpr ⟨hk3, hkd⟩) x
      have hstar_eq := hlin_star k (Finset.mem_Icc.mpr ⟨hk3, hkd⟩) x
      rw [futureLinearSysLHS_def, hw2, sub_dotProduct, sub_eq_zero] at hw_eq
      rw [futureLinearSysLHS_def, hwStar2, hquadStar2, sub_dotProduct, sub_eq_zero] at hstar_eq
      change ((kWayLyapunov k (sys.A - η • (sys.B * sys.Bᵀ * W₂)))ᵀ *ᵥ wStar k) ⬝ᵥ kronPow x k =
        futureLinearSysRHS sys η wStar k ⬝ᵥ kronPow x k at hstar_eq
      rw [hw_eq, hrhs, ← hstar_eq]

/-! ### 3. Forward Characterization, Critical Gain `gammaZero`, and End-to-End Solvability -/

/-- **Theorem 1 (Past energy polynomial coefficients, forward characterization)**:
if `polyEnergy d v` (`2 ≤ d`) has symmetric coefficients `v 2, ..., v d`, is locally nonnegative
near `0`, has Hurwitz-stable reverse-time closed-loop linearization
`(-(sys.A + sys.B * sys.Bᵀ * quadEnergyMat (v 2))).IsHurwitzStable`, and solves the past HJB PDE
up to `o(‖x‖ ^ d)` as `x → 0`, then:
1. `V₂ := quadEnergyMat (v 2)` is the unique stabilizing symmetric positive-semidefinite solution
   to the past $\mathcal{H}_\infty$ ARE (`IsStabilizingPastARE sys.A sys.B sys.C η V₂`), and
   `v 2 = reindexVec (sq n).symm (vecFlat V₂)`;
2. for every `k ∈ Finset.Icc 3 d`, the linear system
   `pastLinearSysLHS sys (v 2) k *ᵥ vTilde = pastLinearSysRHS sys η v k` has a unique solution, and
   every solution `vTilde` satisfies `v k = symmetrizeCoeff vTilde`. -/
theorem pastEnergy_poly_coeffs_thm1 {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (d : ℕ) (hd : 2 ≤ d)
    {v : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hv_sym : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (v i))
    (hnn : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), 0 ≤ polyEnergy d v x)
    (hstab : (-(sys.A + sys.B * sys.Bᵀ * quadEnergyMat (v 2))).IsHurwitzStable)
    (hHJB : pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) =o[𝓝 0]
      fun x : Fin n → ℝ ↦ ‖x‖ ^ d) :
    let V₂ := quadEnergyMat (v 2)
    IsStabilizingPastARE sys.A sys.B sys.C η V₂ ∧
      v 2 = reindexVec (sq n).symm (vecFlat V₂) ∧
      ∀ k ∈ Finset.Icc 3 d,
        (∃! vTilde : Fin (n ^ k) → ℝ,
          pastLinearSysLHS sys (v 2) k *ᵥ vTilde = pastLinearSysRHS sys η v k) ∧
        ∀ vTilde : Fin (n ^ k) → ℝ,
          pastLinearSysLHS sys (v 2) k *ᵥ vTilde = pastLinearSysRHS sys η v k →
            v k = symmetrizeCoeff vTilde := by
  intro V₂
  have hv₂ : IsSymmetricCoeff (v 2) := hv_sym 2 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
  obtain ⟨hare, hlin⟩ := (pastLinearSys_iff_pastHJBOp_isLittleO sys η d hd hv_sym).mp hHJB
  have hpsd : V₂.PosSemidef := posSemidef_quadEnergyMat_of_eventually_nonneg hd hv₂ hnn
  have hV₂ : IsStabilizingPastARE sys.A sys.B sys.C η V₂ :=
    ⟨⟨hv₂.isSymm_quadEnergyMat, hpsd, hare⟩, hstab⟩
  refine ⟨hV₂, hv₂.vecFlat_quadEnergyMat.symm, fun k hk ↦ ?_⟩
  have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
  refine ⟨existsUnique_pastLinearSys_sol sys hstab (by omega : 1 ≤ k) _, fun vTilde hsol ↦ ?_⟩
  have hsol' : (kWayLyapunov k (sys.A + sys.B * sys.Bᵀ * V₂))ᵀ *ᵥ vTilde =
      pastLinearSysRHS sys η v k := by
    rwa [← pastLinearSysLHS_def]
  have hdot_sym := symmetrizeCoeff_solves_dotProduct_kronPow
    (sys.A + sys.B * sys.Bᵀ * V₂) hsol'
  refine eq_of_isSymmetricCoeff_of_kWayLyapunov_contraction (by omega : 1 ≤ k)
    (Or.inr hstab) (hv_sym k (Finset.mem_Icc.mpr ⟨by omega, hkd⟩))
    (isSymmetricCoeff_symmetrizeCoeff vTilde) fun x ↦ ?_
  have hvx := hlin k hk x
  rw [pastLinearSysLHS_def, sub_dotProduct, sub_eq_zero] at hvx
  change ((kWayLyapunov k (sys.A + sys.B * sys.Bᵀ * V₂))ᵀ *ᵥ v k) ⬝ᵥ kronPow x k = _
  rw [hvx, ← hdot_sym x]

/-- **Theorem 2 (Future energy polynomial coefficients, forward characterization)**:
if `polyEnergy d w` (`2 ≤ d`) has symmetric coefficients `w 2, ..., w d`, is locally nonnegative
near `0`, has Hurwitz-stable closed-loop linearization
`(sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat (w 2))).IsHurwitzStable`, and solves the future HJB
PDE up to `o(‖x‖ ^ d)` as `x → 0`, then:
1. `W₂ := quadEnergyMat (w 2)` is the unique stabilizing symmetric positive-semidefinite solution
   to the future $\mathcal{H}_\infty$ ARE (`IsStabilizingFutureARE sys.A sys.B sys.C η W₂`), and
   `w 2 = reindexVec (sq n).symm (vecFlat W₂)`;
2. for every `k ∈ Finset.Icc 3 d`, the linear system
   `futureLinearSysLHS sys η (w 2) k *ᵥ wTilde = futureLinearSysRHS sys η w k` has a unique
   solution, and every solution `wTilde` satisfies `w k = symmetrizeCoeff wTilde`. -/
theorem futureEnergy_poly_coeffs_thm2 {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (d : ℕ) (hd : 2 ≤ d)
    {w : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hw_sym : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (w i))
    (hnn : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), 0 ≤ polyEnergy d w x)
    (hstab : (sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat (w 2))).IsHurwitzStable)
    (hHJB : futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) =o[𝓝 0]
      fun x : Fin n → ℝ ↦ ‖x‖ ^ d) :
    let W₂ := quadEnergyMat (w 2)
    IsStabilizingFutureARE sys.A sys.B sys.C η W₂ ∧
      w 2 = reindexVec (sq n).symm (vecFlat W₂) ∧
      ∀ k ∈ Finset.Icc 3 d,
        (∃! wTilde : Fin (n ^ k) → ℝ,
          futureLinearSysLHS sys η (w 2) k *ᵥ wTilde = futureLinearSysRHS sys η w k) ∧
        ∀ wTilde : Fin (n ^ k) → ℝ,
          futureLinearSysLHS sys η (w 2) k *ᵥ wTilde = futureLinearSysRHS sys η w k →
            w k = symmetrizeCoeff wTilde := by
  intro W₂
  have hw₂ : IsSymmetricCoeff (w 2) := hw_sym 2 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
  obtain ⟨hare, hlin⟩ := (futureLinearSys_iff_futureHJBOp_isLittleO sys η d hd hw_sym).mp hHJB
  have hpsd : W₂.PosSemidef := posSemidef_quadEnergyMat_of_eventually_nonneg hd hw₂ hnn
  have hW₂ : IsStabilizingFutureARE sys.A sys.B sys.C η W₂ :=
    ⟨⟨hw₂.isSymm_quadEnergyMat, hpsd, hare⟩, hstab⟩
  refine ⟨hW₂, hw₂.vecFlat_quadEnergyMat.symm, fun k hk ↦ ?_⟩
  have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
  refine ⟨existsUnique_futureLinearSys_sol sys η hstab (by omega : 1 ≤ k) _, fun wTilde hsol ↦ ?_⟩
  have hsol' : (kWayLyapunov k (sys.A - η • (sys.B * sys.Bᵀ * W₂)))ᵀ *ᵥ wTilde =
      futureLinearSysRHS sys η w k := by
    rwa [← futureLinearSysLHS_def]
  have hdot_sym := symmetrizeCoeff_solves_dotProduct_kronPow
    (sys.A - η • (sys.B * sys.Bᵀ * W₂)) hsol'
  refine eq_of_isSymmetricCoeff_of_kWayLyapunov_contraction (by omega : 1 ≤ k)
    (Or.inl hstab) (hw_sym k (Finset.mem_Icc.mpr ⟨by omega, hkd⟩))
    (isSymmetricCoeff_symmetrizeCoeff wTilde) fun x ↦ ?_
  have hwx := hlin k hk x
  rw [futureLinearSysLHS_def, sub_dotProduct, sub_eq_zero] at hwx
  change ((kWayLyapunov k (sys.A - η • (sys.B * sys.Bᵀ * W₂)))ᵀ *ᵥ w k) ⬝ᵥ kronPow x k = _
  rw [hwx, ← hdot_sym x]

open scoped Matrix.Norms.L2Operator in
/-- **Critical-gain link for Theorem 2**: under the hypotheses of `futureEnergy_poly_coeffs_thm2`
at `η = etaOfGamma γ` with `0 < γ`, the state-feedback law `K = -Bᵀ W₂` (where
`W₂ = quadEnergyMat (w 2)`) stabilizes `(sys.A, sys.B)` with closed-loop $\mathcal{H}_\infty$ norm
`≤ γ`, so `gammaZero sys.A sys.B sys.C ≤ γ`. -/
theorem gammaZero_le_of_futureEnergy_poly_coeffs {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {γ : ℝ} (hγ : 0 < γ) (d : ℕ) (hd : 2 ≤ d)
    {w : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hw_sym : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (w i))
    (hnn : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), 0 ≤ polyEnergy d w x)
    (hstab : (sys.A - etaOfGamma γ • (sys.B * sys.Bᵀ * quadEnergyMat (w 2))).IsHurwitzStable)
    (hHJB : futureHJBOp sys.toControlAffineSystem (etaOfGamma γ) (polyEnergy d w) =o[𝓝 0]
      fun x : Fin n → ℝ ↦ ‖x‖ ^ d) :
    let W₂ := quadEnergyMat (w 2)
    (sys.A + sys.B * (-sys.Bᵀ * W₂)).IsHurwitzStable ∧
      RobustControl.hInftyNorm (closedLoopFreqResponse sys.A sys.B sys.C (-sys.Bᵀ * W₂)) ≤ γ ∧
      gammaZero sys.A sys.B sys.C ≤ γ := by
  have hW₂ := (futureEnergy_poly_coeffs_thm2 sys (etaOfGamma γ) d hd hw_sym hnn hstab hHJB).1
  exact gammaZero_le_of_isStabilizingFutureARE hγ hW₂

/-- **End-to-end solvability and uniqueness for general stabilizing ARE solutions**: for any
`η : ℝ` (covering `0 < γ < 1` above `γ₀`, `γ = 1` open-loop balancing, and `1 < γ`) and any
truncation degree `d ≥ 2`, stabilizing solutions `V₂` and `W₂` to the linearized past and future
$\mathcal{H}_\infty$ AREs yield unique symmetric degree-`2..d` Algorithm 1 coefficient sequences
solving the past and future HJB PDEs up to `o(‖x‖ ^ d)` as `x → 0`. -/
theorem exists_past_and_future_polyEnergy_of_isStabilizingARE {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (d : ℕ) (hd : 2 ≤ d)
    {V₂ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hV₂ : IsStabilizingPastARE sys.A sys.B sys.C η V₂)
    (hW₂ : IsStabilizingFutureARE sys.A sys.B sys.C η W₂) :
    (let v := pastEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat V₂));
      (∀ k ∈ Finset.Icc 2 d, IsSymmetricCoeff (v k)) ∧
      pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) =o[𝓝 0]
        (fun x : Fin n → ℝ ↦ ‖x‖ ^ d) ∧
      (∀ v' : ∀ i : ℕ, Fin (n ^ i) → ℝ,
        (∀ k ∈ Finset.Icc 2 d, IsSymmetricCoeff (v' k)) →
        quadEnergyMat (v' 2) = V₂ →
        pastHJBOp sys.toControlAffineSystem η (polyEnergy d v') =o[𝓝 0]
          (fun x : Fin n → ℝ ↦ ‖x‖ ^ d) →
        ∀ k ∈ Finset.Icc 2 d, v' k = v k)) ∧
    (let w := futureEnergyCoeffs sys η (reindexVec (sq n).symm (vecFlat W₂));
      (∀ k ∈ Finset.Icc 2 d, IsSymmetricCoeff (w k)) ∧
      futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) =o[𝓝 0]
        (fun x : Fin n → ℝ ↦ ‖x‖ ^ d) ∧
      (∀ w' : ∀ i : ℕ, Fin (n ^ i) → ℝ,
        (∀ k ∈ Finset.Icc 2 d, IsSymmetricCoeff (w' k)) →
        quadEnergyMat (w' 2) = W₂ →
        futureHJBOp sys.toControlAffineSystem η (polyEnergy d w') =o[𝓝 0]
          (fun x : Fin n → ℝ ↦ ‖x‖ ^ d) →
        ∀ k ∈ Finset.Icc 2 d, w' k = w k)) := by
  obtain ⟨hv_sym, hv_O⟩ := pastEnergyCoeffs_isLittleO sys η hV₂ d hd
  obtain ⟨hw_sym, hw_O⟩ := futureEnergyCoeffs_isLittleO sys η hW₂ d hd
  exact ⟨⟨hv_sym, hv_O, fun _ hv'_sym hv'2 hv'_O ↦
      pastEnergyCoeffs_unique sys η hV₂ d hd hv'_sym hv'2 hv'_O⟩,
    ⟨hw_sym, hw_O, fun _ hw'_sym hw'2 hw'_O ↦
      futureEnergyCoeffs_unique sys η hW₂ d hd hw'_sym hw'2 hw'_O⟩⟩

/-- **Open-loop (`η = 0`, `γ = 1`, Remark 1) end-to-end polynomial energy solvability**: for any
Hurwitz-stable, controllable, and observable `(sys.A, sys.B, sys.C)` and truncation degree `d ≥ 2`,
there exist unique stabilizing symmetric positive-definite open-loop ARE matrices `V₂` and `W₂`,
and `pastEnergyCoeffs` / `futureEnergyCoeffs` at `η = 0` yield symmetric degree-`2..d` polynomial
solutions to the open-loop HJB PDEs up to `o(‖x‖ ^ d)` as `x → 0`. -/
theorem exists_past_and_future_polyEnergy_zero {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut)
    (hA : sys.A.IsHurwitzStable) (hctrl : sys.A.IsControllable sys.B)
    (hobs : sys.A.IsObservable sys.C) (d : ℕ) (hd : 2 ≤ d) :
    (∃ V₂ : Matrix (Fin n) (Fin n) ℝ,
      IsStabilizingPastARE sys.A sys.B sys.C 0 V₂ ∧ V₂.PosDef ∧
      let v := pastEnergyCoeffs sys 0 (reindexVec (sq n).symm (vecFlat V₂))
      (∀ k ∈ Finset.Icc 2 d, IsSymmetricCoeff (v k)) ∧
      pastHJBOp sys.toControlAffineSystem 0 (polyEnergy d v) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ d) ∧
    (∃ W₂ : Matrix (Fin n) (Fin n) ℝ,
      IsStabilizingFutureARE sys.A sys.B sys.C 0 W₂ ∧ W₂.PosDef ∧
      let w := futureEnergyCoeffs sys 0 (reindexVec (sq n).symm (vecFlat W₂))
      (∀ k ∈ Finset.Icc 2 d, IsSymmetricCoeff (w k)) ∧
      futureHJBOp sys.toControlAffineSystem 0 (polyEnergy d w) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ d) := by
  obtain ⟨⟨V₂, hV₂, _⟩, hV₂_pd⟩ := existsUnique_isStabilizingPastARE_zero hA hctrl
  obtain ⟨⟨W₂, hW₂, _⟩, hW₂_pd⟩ := existsUnique_isStabilizingFutureARE_zero sys.B hA hobs
  exact ⟨⟨V₂, hV₂, hV₂_pd V₂ hV₂, pastEnergyCoeffs_isLittleO sys 0 hV₂ d hd⟩,
    ⟨W₂, hW₂, hW₂_pd W₂ hW₂, futureEnergyCoeffs_isLittleO sys 0 hW₂ d hd⟩⟩

/-- **End-to-end solvability and uniqueness of polynomial $\mathcal{H}_\infty$ past and future
energy approximations for `1 < γ`**: for any controllable and observable linearization `(A, B, C)`,
any `γ > 1`, and any truncation degree `d ≥ 2`, there exist unique stabilizing symmetric
positive-definite ARE matrices `V₂` and `W₂`, and `pastEnergyCoeffs` / `futureEnergyCoeffs` yield
the unique symmetric degree-`2..d` polynomial solutions to the past and future HJB PDEs up to
`o(‖x‖ ^ d)` as `x → 0` (moreover `gammaZero sys.A sys.B sys.C ≤ 1 < γ`). -/
theorem exists_past_and_future_polyEnergy_of_one_lt {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut)
    (hctrl : sys.A.IsControllable sys.B) (hobs : sys.A.IsObservable sys.C)
    {γ : ℝ} (hγ : 1 < γ) (d : ℕ) (hd : 2 ≤ d) :
    (∃ V₂ : Matrix (Fin n) (Fin n) ℝ,
      IsStabilizingPastARE sys.A sys.B sys.C (etaOfGamma γ) V₂ ∧ V₂.PosDef ∧
      let v := pastEnergyCoeffs sys (etaOfGamma γ) (reindexVec (sq n).symm (vecFlat V₂))
      (∀ k ∈ Finset.Icc 2 d, IsSymmetricCoeff (v k)) ∧
      pastHJBOp sys.toControlAffineSystem (etaOfGamma γ) (polyEnergy d v) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ d) ∧
    (∃ W₂ : Matrix (Fin n) (Fin n) ℝ,
      IsStabilizingFutureARE sys.A sys.B sys.C (etaOfGamma γ) W₂ ∧ W₂.PosDef ∧
      let w := futureEnergyCoeffs sys (etaOfGamma γ) (reindexVec (sq n).symm (vecFlat W₂))
      (∀ k ∈ Finset.Icc 2 d, IsSymmetricCoeff (w k)) ∧
      futureHJBOp sys.toControlAffineSystem (etaOfGamma γ) (polyEnergy d w) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ d) := by
  obtain ⟨⟨V₂, hV₂, _⟩, hV₂_pd⟩ := existsUnique_isStabilizingPastARE_of_one_lt hctrl hobs hγ
  obtain ⟨⟨W₂, hW₂, _⟩, hW₂_pd⟩ := existsUnique_isStabilizingFutureARE_of_one_lt hctrl hobs hγ
  exact ⟨⟨V₂, hV₂, hV₂_pd V₂ hV₂, pastEnergyCoeffs_isLittleO sys (etaOfGamma γ) hV₂ d hd⟩,
    ⟨W₂, hW₂, hW₂_pd W₂ hW₂, futureEnergyCoeffs_isLittleO sys (etaOfGamma γ) hW₂ d hd⟩⟩

end Papers.arxiv_2408_08970
