module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2410_13558.OrthogonalPolar

/-!
# Polar Coordinates for Real Symmetric Matrices

Formalizes Section 3.2 (lines 269–289, Eqs. (3.2)–(3.4)) of Haoming Wang, *An explicit formula for
zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.exists_symm_orth_conj_diag`,
  `Papers.arxiv_2410_13558.exists_symm_specialOrth_conj_diag`: orthogonal and special orthogonal
  diagonalization `T = Γ * Matrix.diagonal lam * Γᵀ` of real symmetric matrices (Eq. (3.2)).
* `Papers.arxiv_2410_13558.symmPullbackDeriv`,
  `Papers.arxiv_2410_13558.symmPullbackDeriv_conj`,
  `Papers.arxiv_2410_13558.symmPullbackDeriv_of_orth_diff`,
  `Papers.arxiv_2410_13558.commutator_diag_isSymm`,
  `Papers.arxiv_2410_13558.trace_symm_deriv_sq_eq`,
  `Papers.arxiv_2410_13558.trace_commutator_diag_sq_eq`,
  `Papers.arxiv_2410_13558.symmEigenJacobianFactor`: differential pullback
  `Γᵀ dT Γ = Ω Λ + dΛ - Λ Ω`, trace splitting `tr(dT dTᵀ) = tr((Ω Λ - Λ Ω)²) + tr(dΛ dΛᵀ)`,
  and eigenvalue Jacobian factor `2^{n(n-1)/2} ∏_{i < j} |λᵢ - λⱼ|` (Eqs. (3.3)–(3.4)).

## Source correspondence

* `inventiones.tex` Section 3.2 (lines 269–289):
  * Eq. (3.2): `exists_symm_orth_conj_diag`,
    `exists_symm_specialOrth_conj_diag`.
  * Eqs. (3.3)–(3.4): `symmPullbackDeriv`, `symmPullbackDeriv_conj`,
    `symmPullbackDeriv_of_orth_diff`, `commutator_diag_isSymm`, `trace_symm_deriv_sq_eq`,
    `trace_commutator_diag_sq_eq`, `symmEigenJacobianFactor`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_13558

open scoped Matrix

/-! ### Section 1: Spectral decomposition of real symmetric matrices (Eq. (3.2)) -/

section SymmetricSpectral

/-- **Orthogonal spectral decomposition**: every real symmetric matrix
`T : Matrix (Fin n) (Fin n) ℝ` decomposes as `T = Γ * Matrix.diagonal lam * Γᵀ` with
`Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ` and `Antitone lam`. -/
theorem exists_symm_orth_conj_diag {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsSymm) :
    ∃ (Γ : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ Antitone lam ∧
        T = Γ * Matrix.diagonal lam * Γᵀ := by
  have hH : T.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hT.eq
  let e : Fin (Fintype.card (Fin n)) ≃o Fin n := Fin.castOrderIso (Fintype.card_fin n)
  let hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (hsym.eigenvectorBasis finrank_euclideanSpace).reindex e.toEquiv
  let lam : Fin n → ℝ := fun i ↦ hH.eigenvalues₀ (e.symm i)
  let Γ : Matrix (Fin n) (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis
  have hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨Γ, lam, hΓ, fun _ _ hij ↦ hH.eigenvalues₀_antitone (e.symm.monotone hij), ?_⟩
  have hmulVec : ∀ j : Fin n, T *ᵥ ⇑(b j) = lam j • ⇑(b j) := fun j ↦ by
    have heig := congrArg WithLp.ofLp
      (hsym.apply_eigenvectorBasis finrank_euclideanSpace (e.symm j))
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] at heig
    simp only [b, lam, Matrix.IsHermitian.eigenvalues₀, OrthonormalBasis.reindex_apply]
    exact heig
  have hΓcol : ∀ j : Fin n, Γ *ᵥ Pi.single j 1 = ⇑(b j) := fun j ↦ by
    ext i
    rw [Matrix.mulVec_single_one]
    rfl
  ext i j
  have hcol : T *ᵥ Pi.single j 1 = (Γ * Matrix.diagonal lam * Γᵀ) *ᵥ Pi.single j 1 := by
    calc T *ᵥ Pi.single j 1
        = T *ᵥ ((Γ * Γᵀ) *ᵥ Pi.single j 1) := by
            rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hΓ, Matrix.one_mulVec]
      _ = (Γ * Matrix.diagonal lam * Γᵀ) *ᵥ Pi.single j 1 := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              show (Γᵀ *ᵥ Pi.single j 1) = ∑ k : Fin n, Γ j k • Pi.single k 1 by
                ext k; simp [Pi.single_apply],
              Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hsingle : Pi.single k (lam k) = lam k • Pi.single k (1 : ℝ) := by
              ext a; simp [Pi.single_apply]
            rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
              hΓcol k, hmulVec k, Matrix.diagonal_mulVec_single, mul_one, hsingle,
              Matrix.mulVec_smul, hΓcol k, smul_smul, mul_comm]
  simpa [Matrix.mulVec_single_one] using congrFun hcol i

/-- **Special orthogonal spectral decomposition**: for `n ≥ 1`, every real symmetric matrix
`T : Matrix (Fin n) (Fin n) ℝ` decomposes as `T = Γ * Matrix.diagonal lam * Γᵀ` with
`Γ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ` (`Γ.det = 1`) and `Antitone lam`. -/
theorem exists_symm_specialOrth_conj_diag {n : ℕ} (hn : 1 ≤ n) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsSymm) :
    ∃ (Γ : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Γ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧ Antitone lam ∧
        T = Γ * Matrix.diagonal lam * Γᵀ := by
  obtain ⟨Γ₀, lam, hΓ₀, hAntitone, hdiag⟩ := exists_symm_orth_conj_diag hT
  have hdet_sq : Γ₀.det ^ 2 = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hΓ₀)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  rcases sq_eq_one_iff.mp hdet_sq with hdet | hdet
  · exact ⟨Γ₀, lam, ⟨hΓ₀, hdet⟩, hAntitone, hdiag⟩
  · let i₀ : Fin n := ⟨0, by omega⟩
    have hcoordRefl : coordRefl n i₀ = Matrix.diagonal fun j ↦ if j = i₀ then (-1 : ℝ) else 1 := rfl
    have hU_diag : coordRefl n i₀ * Matrix.diagonal lam * (coordRefl n i₀)ᵀ =
        Matrix.diagonal lam := by
      rw [hcoordRefl, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]; congr 1; ext j; split_ifs <;> ring
    refine ⟨Γ₀ * coordRefl n i₀, lam,
      ⟨Submonoid.mul_mem _ hΓ₀ (coordRefl_mem_orthogonalGroup n i₀), ?_⟩, hAntitone, ?_⟩
    · change Matrix.det (Γ₀ * coordRefl n i₀) = 1
      rw [Matrix.det_mul, hdet, det_coordRefl]; norm_num
    · rw [Matrix.transpose_mul]
      calc T = Γ₀ * Matrix.diagonal lam * Γ₀ᵀ := hdiag
        _ = Γ₀ * (coordRefl n i₀ * Matrix.diagonal lam * (coordRefl n i₀)ᵀ) * Γ₀ᵀ := by
            rw [hU_diag]
        _ = (Γ₀ * coordRefl n i₀ * Matrix.diagonal lam) * ((coordRefl n i₀)ᵀ * Γ₀ᵀ) := by
            simp only [mul_assoc]

end SymmetricSpectral

/-! ### Section 2: Differential pullback and eigenvalue Jacobian factor (Eqs. (3.3)–(3.4)) -/

section SymmetricJacobian

/-- Orthogonal pullback `Γᵀ * dT * Γ` of a symmetric matrix variation `dT` by `Γ`. -/
def symmPullbackDeriv {n : ℕ} (Γ dT : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Γᵀ * dT * Γ

theorem symmPullbackDeriv_def {n : ℕ} (Γ dT : Matrix (Fin n) (Fin n) ℝ) :
    symmPullbackDeriv Γ dT = Γᵀ * dT * Γ := by rfl

/-- For `Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ`, pulling back
`Γ * (Ω * Λ + dΛ - Λ * Ω) * Γᵀ` by `Γᵀ (·) Γ` recovers `Ω * Λ + dΛ - Λ * Ω`. -/
theorem symmPullbackDeriv_conj {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (Ω Λ dΛ : Matrix (Fin n) (Fin n) ℝ) :
    symmPullbackDeriv Γ (Γ * (Ω * Λ + dΛ - Λ * Ω) * Γᵀ) = Ω * Λ + dΛ - Λ * Ω := by
  have horth : Γᵀ * Γ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hΓ
  rw [symmPullbackDeriv, ← mul_assoc, ← mul_assoc, horth, one_mul, mul_assoc, horth, mul_one]

/-- Product-rule differential pullback: differentiating `T = Γ * Λ * Γᵀ` with `Ω = Γᵀ * dΓ` and
`dΓᵀ * Γ = -Ω` gives `Γᵀ * (dΓ * Λ * Γᵀ + Γ * dΛ * Γᵀ + Γ * Λ * dΓᵀ) * Γ = Ω * Λ + dΛ - Λ * Ω`. -/
theorem symmPullbackDeriv_of_orth_diff {n : ℕ} {Γ dΓ Λ dΛ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hskew : dΓᵀ * Γ = -(Γᵀ * dΓ)) :
    symmPullbackDeriv Γ (dΓ * Λ * Γᵀ + Γ * dΛ * Γᵀ + Γ * Λ * dΓᵀ) =
      (Γᵀ * dΓ) * Λ + dΛ - Λ * (Γᵀ * dΓ) := by
  have horth : Γᵀ * Γ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hΓ
  rw [symmPullbackDeriv, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    show Γᵀ * (dΓ * Λ * Γᵀ) * Γ = (Γᵀ * dΓ) * Λ by
      calc Γᵀ * (dΓ * Λ * Γᵀ) * Γ = (Γᵀ * dΓ) * Λ * (Γᵀ * Γ) := by simp only [mul_assoc]
        _ = (Γᵀ * dΓ) * Λ := by rw [horth, mul_one],
    show Γᵀ * (Γ * dΛ * Γᵀ) * Γ = dΛ by
      calc Γᵀ * (Γ * dΛ * Γᵀ) * Γ = (Γᵀ * Γ) * dΛ * (Γᵀ * Γ) := by simp only [mul_assoc]
        _ = dΛ := by rw [horth, one_mul, mul_one],
    show Γᵀ * (Γ * Λ * dΓᵀ) * Γ = -(Λ * (Γᵀ * dΓ)) by
      calc Γᵀ * (Γ * Λ * dΓᵀ) * Γ = (Γᵀ * Γ) * Λ * (dΓᵀ * Γ) := by simp only [mul_assoc]
        _ = -(Λ * (Γᵀ * dΓ)) := by rw [horth, one_mul, hskew, Matrix.mul_neg],
    sub_eq_add_neg]

/-- For skew-symmetric `Ω` (`Ωᵀ = -Ω`) and diagonal `Λ = Matrix.diagonal lam`, the commutator
`Ω * Λ - Λ * Ω` is symmetric. -/
theorem commutator_diag_isSymm {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : Ωᵀ = -Ω) (lam : Fin n → ℝ) :
    (Ω * Matrix.diagonal lam - Matrix.diagonal lam * Ω).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, hΩ, Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg]

/-- **Trace orthogonal splitting**: for skew-symmetric `Ω` (`Ωᵀ = -Ω`),
`Λ = Matrix.diagonal lam`, and `dΛ = Matrix.diagonal dlam`,
`tr((Ω Λ + dΛ - Λ Ω)(Ω Λ + dΛ - Λ Ω)ᵀ) = tr((Ω Λ - Λ Ω)²) + tr(dΛ dΛᵀ)`. -/
theorem trace_symm_deriv_sq_eq {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : Ωᵀ = -Ω) (lam dlam : Fin n → ℝ) :
    let Λ := Matrix.diagonal lam
    let dΛ := Matrix.diagonal dlam
    Matrix.trace ((Ω * Λ + dΛ - Λ * Ω) * (Ω * Λ + dΛ - Λ * Ω)ᵀ) =
      Matrix.trace ((Ω * Λ - Λ * Ω) ^ 2) + Matrix.trace (dΛ * dΛᵀ) := by
  dsimp only
  set S : Matrix (Fin n) (Fin n) ℝ := Ω * Matrix.diagonal lam - Matrix.diagonal lam * Ω
  set dΛ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal dlam
  have hS_symm : Sᵀ = S := commutator_diag_isSymm hΩ lam
  have htr_cross1 : Matrix.trace (S * dΛᵀ) = 0 := by
    rw [Matrix.trace]; exact Finset.sum_eq_zero fun i _ ↦ by
      simp [dΛ, S, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  rw [show Ω * Matrix.diagonal lam + dΛ - Matrix.diagonal lam * Ω = S + dΛ by dsimp only [S]; abel,
    Matrix.transpose_add, hS_symm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, ← sq, htr_cross1,
    show Matrix.trace (dΛ * S) = 0 by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, hS_symm, htr_cross1]]; ring

/-- **Angular trace quadratic form**: for skew-symmetric `Ω` (`Ωᵀ = -Ω`) and
`Λ = Matrix.diagonal lam`,
`tr((Ω Λ - Λ Ω)²) = 2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (lam i - lam j) ^ 2 * (Ω i j) ^ 2`. -/
theorem trace_commutator_diag_sq_eq {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : Ωᵀ = -Ω) (lam : Fin n → ℝ) :
    Matrix.trace ((Ω * Matrix.diagonal lam - Matrix.diagonal lam * Ω) ^ 2) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (lam i - lam j) ^ 2 * (Ω i j) ^ 2 := by
  set S : Matrix (Fin n) (Fin n) ℝ := Ω * Matrix.diagonal lam - Matrix.diagonal lam * Ω
  have hS_symm : Sᵀ = S := commutator_diag_isSymm hΩ lam
  have hS_ji : ∀ i j : Fin n, S j i = S i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hS_symm i) j
  have hS_entry : ∀ i j : Fin n, S i j = (lam j - lam i) * Ω i j := fun i j ↦ by
    simp only [S, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  have hΩ_skew : ∀ i j : Fin n, Ω j i = -Ω i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hΩ i) j
  rw [sq, Matrix.trace, show (∑ i : Fin n, (S * S).diag i) =
      ∑ i : Fin n, ∑ j : Fin n, (lam i - lam j) ^ 2 * (Ω i j) ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hS_ji i j, hS_entry]; ring]
  rw [show (∑ i : Fin n, ∑ j : Fin n, (lam i - lam j) ^ 2 * (Ω i j) ^ 2) =
      ∑ i : Fin n, ((∑ j ∈ Finset.Iio i, (lam i - lam j) ^ 2 * (Ω i j) ^ 2) +
        ∑ j ∈ Finset.Ioi i, (lam i - lam j) ^ 2 * (Ω i j) ^ 2) from
    Finset.sum_congr rfl fun i _ ↦ by
      have huniv : (Finset.univ : Finset (Fin n)) = insert i (Finset.Iio i ∪ Finset.Ioi i) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
          Finset.mem_Ioi, true_iff]
        rcases lt_trichotomy j i with h | rfl | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      rw [huniv, Finset.sum_insert (by simp), Finset.sum_union
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1)
          (Finset.mem_Ioi.mp h2))]; simp, Finset.sum_add_distrib]
  rw [show (∑ i : Fin n, ∑ j ∈ Finset.Iio i, (lam i - lam j) ^ 2 * (Ω i j) ^ 2) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (lam i - lam j) ^ 2 * (Ω i j) ^ 2 by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun _ hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hp; simp [hp])
      (fun p₁ _ p₂ _ h ↦ by
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h; cases h.1; cases h.2; rfl)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩)
      (fun p _ ↦ by rw [hΩ_skew]; ring)]; ring

/-- Jacobian factor `2^{n(n-1)/2} ∏_{i < j} |λᵢ - λⱼ|` transforming the Lebesgue volume element on
real symmetric matrices into eigenvalue–eigenvector polar coordinates. -/
def symmEigenJacobianFactor (n : ℕ) (lam : Fin n → ℝ) : ℝ :=
  (2 : ℝ) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |lam i - lam j|

theorem symmEigenJacobianFactor_def (n : ℕ) (lam : Fin n → ℝ) :
    symmEigenJacobianFactor n lam =
      (2 : ℝ) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |lam i - lam j| := by rfl

@[simp]
theorem symmEigenJacobianFactor_zero (lam : Fin 0 → ℝ) :
    symmEigenJacobianFactor 0 lam = 1 := by simp [symmEigenJacobianFactor]

@[simp]
theorem symmEigenJacobianFactor_one (lam : Fin 1 → ℝ) :
    symmEigenJacobianFactor 1 lam = 1 := by simp [symmEigenJacobianFactor]

theorem symmEigenJacobianFactor_nonneg (n : ℕ) (lam : Fin n → ℝ) :
    0 ≤ symmEigenJacobianFactor n lam := by unfold symmEigenJacobianFactor; positivity

end SymmetricJacobian

end Papers.arxiv_2410_13558
