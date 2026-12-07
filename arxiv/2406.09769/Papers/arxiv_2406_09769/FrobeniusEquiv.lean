module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v3), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Canonicalization vs. Density Matrix Optimization Equivalence

Formalization (using only the standard Lean axioms, without `sorry`) of the equivalence between
the canonicalization-based and density matrix low-rank tensor network algorithms
(`subsec:can_dm`, `2d.tex:53-62`):

- `frobenius_sq_sub_mul_transpose_eq` and `isLeast_frobenius_sub_mul_transpose`: Pythagorean
  Frobenius splitting and global minimizer `(A * B * V, V)` attaining `‖M - M.truncatedSVD r‖`.
- `qr_canonical_equiv_of_isUnitaryCols` and `qr_canonical_equiv`: QR canonicalization preserves
  Gram matrices, projection residuals, singular values, and truncated SVD errors.
- `gramMatrix_posSemidef`, `densityMatrix_rayleigh_eq`,
  `rightSingularVectors_eigenvectors_densityMatrix`, and `densityMatrix_isGreatest_iff_isLeast`:
  `L := Mᵀ * M` is symmetric PSD, `‖M * (1 - V * Vᵀ)‖ ^ 2 = L.trace - (Vᵀ * L * V).trace`, and
  leading right singular vectors of `M` are eigenvectors of `L` simultaneously achieving both
  optima.

## Source correspondence

* `2d.tex:53-62`: `frobenius_sq_sub_mul_transpose_eq`, `frobenius_sub_right_proj_le`,
  `frobenius_truncatedSVD_le_sub_mul_transpose`, `frobenius_sub_rightSingular_eq_truncatedSVD`,
  `isLeast_frobenius_sub_mul_transpose`, `qr_canonical_equiv_of_isUnitaryCols`,
  `qr_canonical_equiv`, `gramMatrix_posSemidef`, `densityMatrix_rayleigh_eq`,
  `rightSingularVectors_eigenvectors_densityMatrix`, `densityMatrix_isGreatest_iff_isLeast`.
-/

public section

namespace Papers.arxiv_2406_09769

section CanonicalizationVsDensityMatrix

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma isUnitaryCols_tr {ι κ : Type*} [Fintype ι] [DecidableEq κ] {Q : Matrix ι κ ℝ}
    (hQ : Q.IsUnitaryCols) : Matrix.transpose Q * Q = 1 := by
  simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ

private lemma norm_eq_of_sq_eq {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    {a : α} {b : β} (h : ‖a‖ ^ 2 = ‖b‖ ^ 2) : ‖a‖ = ‖b‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real]

private lemma frobenius_norm_isUnitaryCols_mul {m k n : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) (X : Matrix (Fin k) (Fin n) ℝ) : ‖Q * X‖ = ‖X‖ :=
  norm_eq_of_sq_eq <| by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
      Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q X, hQ, Matrix.one_mul]

private lemma unitary_transpose_mul_self {a : ℕ} (U : Matrix.unitaryGroup (Fin a) ℝ) :
    (U : Matrix (Fin a) (Fin a) ℝ)ᵀ * (U : Matrix (Fin a) (Fin a) ℝ) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma frobenius_norm_unitary_mul_conj {a c : ℕ} (U : Matrix.unitaryGroup (Fin a) ℝ)
    (V : Matrix.unitaryGroup (Fin c) ℝ) (X : Matrix (Fin a) (Fin c) ℝ) :
    ‖(U : Matrix (Fin a) (Fin a) ℝ) * X * (V : Matrix (Fin c) (Fin c) ℝ)ᵀ‖ ^ 2 = ‖X‖ ^ 2 := by
  let Um : Matrix (Fin a) (Fin a) ℝ := U; let Vm : Matrix (Fin c) (Fin c) ℝ := V
  rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
    show (Um * X * Vmᵀ)ᵀ * (Um * X * Vmᵀ) = Vm * (Xᵀ * (Umᵀ * Um) * X) * Vmᵀ by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
    unitary_transpose_mul_self U, Matrix.mul_one, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc Vmᵀ Vm, unitary_transpose_mul_self V, Matrix.one_mul]

private lemma rectDiagMatrix_tr_mul {a c : ℕ} (σ : Fin (min a c) → ℝ) :
    (Matrix.rectDiagMatrix σ)ᵀ * Matrix.rectDiagMatrix σ =
      Matrix.diagonal (fun j : Fin c ↦ if h : (j : ℕ) < min a c then σ ⟨j, h⟩ ^ 2 else 0) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial, ← sq] using
    Matrix.conjTranspose_rectDiagMatrix_mul σ

private lemma rank_mul_transpose_le {a c r : ℕ} (E : Matrix (Fin a) (Fin r) ℝ)
    (W : Matrix (Fin c) (Fin r) ℝ) : (E * Wᵀ).rank ≤ r :=
  (Matrix.rank_mul_le_right _ _).trans (by simpa using Wᵀ.rank_le_card_height)

private lemma frobenius_sq_sub_mul_transpose_eq_of_matrix {a b c r : ℕ}
    (M : Matrix (Fin a) (Fin c) ℝ) (E : Matrix (Fin a) (Fin b) ℝ)
    (V : Matrix (Fin c) (Fin r) ℝ) (hV : Vᵀ * V = 1) (Ahat : Matrix (Fin b) (Fin r) ℝ) :
    ‖M - E * Ahat * Vᵀ‖ ^ 2 = ‖M * (1 - V * Vᵀ)‖ ^ 2 + ‖M * V - E * Ahat‖ ^ 2 := by
  let X := M * (1 - V * Vᵀ); let Y := (M * V - E * Ahat) * Vᵀ
  have hsplit : M - E * Ahat * Vᵀ = X + Y := by
    simp only [X, Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
  have hinner : ⟪X, Y⟫_ℝ = 0 := by
    have horth : Vᵀ * (1 - V * Vᵀ)ᵀ = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hV]
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm, show Y * Xᵀ = 0 by
        simp only [X, Y, Matrix.transpose_mul]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, horth, Matrix.zero_mul, Matrix.mul_zero],
      Matrix.trace_zero]
  have hY : ‖Y‖ ^ 2 = ‖M * V - E * Ahat‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
      show Yᵀ * Y = V * ((M * V - E * Ahat)ᵀ * ((M * V - E * Ahat) * Vᵀ)) by
        simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero X Y hinner
  rw [← hsplit, ← sq, ← sq, ← sq, hY] at hpyth
  exact hpyth

/-- **Pythagorean Frobenius identity (`2d.tex:55-57`).** For `M = E * A * B`, any `V` with
`Vᵀ * V = 1`, and any `Ahat`, the squared Frobenius approximation error splits orthogonally as
`‖M - E * Ahat * Vᵀ‖ ^ 2 = ‖M * (1 - V * Vᵀ)‖ ^ 2 + ‖M * V - E * Ahat‖ ^ 2`. -/
theorem frobenius_sq_sub_mul_transpose_eq {a b R c r : ℕ}
    (E : Matrix (Fin a) (Fin b) ℝ) (A : Matrix (Fin b) (Fin R) ℝ)
    (B : Matrix (Fin R) (Fin c) ℝ) (V : Matrix (Fin c) (Fin r) ℝ) (hV : Vᵀ * V = 1)
    (Ahat : Matrix (Fin b) (Fin r) ℝ) :
    ‖E * A * B - E * Ahat * Vᵀ‖ ^ 2 =
      ‖E * A * B * (1 - V * Vᵀ)‖ ^ 2 + ‖E * A * B * V - E * Ahat‖ ^ 2 :=
  frobenius_sq_sub_mul_transpose_eq_of_matrix (E * A * B) E V hV Ahat

/-- For any fixed `V` with `Vᵀ * V = 1`, `Ahat := A * B * V` eliminates the second Pythagorean
term and uniquely achieves the projection error `‖E * A * B * (1 - V * Vᵀ)‖`. -/
theorem frobenius_sub_right_proj_le {a b R c r : ℕ}
    (E : Matrix (Fin a) (Fin b) ℝ) (A : Matrix (Fin b) (Fin R) ℝ)
    (B : Matrix (Fin R) (Fin c) ℝ) (V : Matrix (Fin c) (Fin r) ℝ) (hV : Vᵀ * V = 1)
    (Ahat : Matrix (Fin b) (Fin r) ℝ) :
    ‖E * A * B - E * (A * B * V) * Vᵀ‖ = ‖E * A * B * (1 - V * Vᵀ)‖ ∧
      ‖E * A * B - E * (A * B * V) * Vᵀ‖ ≤ ‖E * A * B - E * Ahat * Vᵀ‖ := by
  have h1 : ‖E * A * B - E * (A * B * V) * Vᵀ‖ = ‖E * A * B * (1 - V * Vᵀ)‖ :=
    norm_eq_of_sq_eq <| by
      rw [frobenius_sq_sub_mul_transpose_eq E A B V hV (A * B * V),
        show E * A * B * V - E * (A * B * V) = 0 by simp [Matrix.mul_assoc]]; simp
  exact ⟨h1, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [h1, frobenius_sq_sub_mul_transpose_eq E A B V hV Ahat]
    exact le_add_of_nonneg_right (sq_nonneg _)⟩

/-- Eckart–Young lower bound for the low-rank tensor approximation objective (`2d.tex:55-57`). -/
theorem frobenius_truncatedSVD_le_sub_mul_transpose {a b R c r : ℕ}
    (E : Matrix (Fin a) (Fin b) ℝ) (A : Matrix (Fin b) (Fin R) ℝ)
    (B : Matrix (Fin R) (Fin c) ℝ) (Ahat : Matrix (Fin b) (Fin r) ℝ)
    (V : Matrix (Fin c) (Fin r) ℝ) :
    ‖E * A * B - (E * A * B).truncatedSVD r‖ ≤ ‖E * A * B - E * Ahat * Vᵀ‖ :=
  (PaperLib.Matrix.isLeast_frobenius_norm_sub_rank_le (E * A * B) r).2
    ⟨_, rank_mul_transpose_le (E * Ahat) V, rfl⟩

/-- Given a full unitary SVD `M = U * S * Vfullᵀ` and `r ≤ c`, the leading `r` right singular
vectors `V` satisfy `Vᵀ * V = 1` and attain the optimal rank-`r` Frobenius residual
`‖M - M * V * Vᵀ‖ = ‖M - M.truncatedSVD r‖`. -/
theorem frobenius_sub_rightSingular_eq_truncatedSVD {a c r : ℕ} (hr : r ≤ c)
    {M : Matrix (Fin a) (Fin c) ℝ} {U : Matrix.unitaryGroup (Fin a) ℝ}
    {σ : Fin (min a c) → ℝ} {Vfull : Matrix.unitaryGroup (Fin c) ℝ}
    (hSVD : M.IsUnitaryFullSVD U σ Vfull) :
    let V : Matrix (Fin c) (Fin r) ℝ :=
      (Vfull : Matrix (Fin c) (Fin c) ℝ).submatrix id (Fin.castLE hr)
    Vᵀ * V = 1 ∧ ‖M * (1 - V * Vᵀ)‖ = ‖M - M.truncatedSVD r‖ ∧
      ‖M - M * V * Vᵀ‖ = ‖M - M.truncatedSVD r‖ := by
  intro V; let Vf : Matrix (Fin c) (Fin c) ℝ := Vfull
  have hV_cols := isUnitaryCols_tr
    (Matrix.isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup Vfull.2 hr)
  let D : Matrix (Fin c) (Fin c) ℝ :=
    Matrix.diagonal (fun j : Fin c ↦ if (j : ℕ) < r then (0 : ℝ) else 1)
  have h1D :
      1 - D = Matrix.diagonal (fun j : Fin c ↦ if (j : ℕ) < r then (1 : ℝ) else 0) := by
    ext j l; by_cases hjl : j = l <;> simp [D, hjl]; split_ifs <;> norm_num
  have hV_proj : V * Vᵀ = Vf * (1 - D) * Vfᵀ := by
    rw [h1D]; ext i l
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_one, ite_mul, zero_mul, ← Finset.sum_filter]
    exact Finset.sum_bij (fun (k : Fin r) _ ↦ Fin.castLE hr k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun _ _ ↦ rfl
  have hproj : Vfᵀ * (1 - V * Vᵀ) = D * Vfᵀ := by
    rw [hV_proj, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Vfᵀ (Vf * _) Vfᵀ,
      ← Matrix.mul_assoc Vfᵀ Vf, unitary_transpose_mul_self Vfull, Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
  obtain ⟨_, _, hM⟩ := (Matrix.isUnitaryFullSVD_def M U σ Vfull).mp hSVD
  simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.conjTranspose_eq_transpose_of_trivial] at hM
  let S : Matrix (Fin a) (Fin c) ℝ := Matrix.rectDiagMatrix σ
  have hSD_sq : ‖S * D‖ ^ 2 = ‖M - M.truncatedSVD r‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, M.frobenius_norm_sub_truncatedSVD_sq r,
      show (S * D)ᵀ * (S * D) = D * (Sᵀ * S) * D by
        simp only [D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc],
      rectDiagMatrix_tr_mul σ]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Finset.sum_filter]
    have hterm (j : Fin c) : (if (j : ℕ) < r then (0 : ℝ) else 1) *
        (if h : (j : ℕ) < min a c then σ ⟨j, h⟩ ^ 2 else 0) *
        (if (j : ℕ) < r then (0 : ℝ) else 1) = if h : (j : ℕ) < min c a then
          if r ≤ (j : ℕ) then (Matrix.toEuclideanLin M).singularValues j ^ 2 else 0 else 0 := by
      by_cases hjr : (j : ℕ) < r; · simp [hjr, show ¬ r ≤ (j : ℕ) by omega]
      · by_cases hjm : (j : ℕ) < min a c
        · simp [hjr, hjm, show (j : ℕ) < min c a by omega, show r ≤ (j : ℕ) by omega,
            Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD ⟨j, hjm⟩]
        · simp [hjr, hjm, show ¬ (j : ℕ) < min c a by omega]
    simp_rw [hterm]; symm
    refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE (by simp [min_le_left c a]) j)
      (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective _ h)
      (fun j _ hj ↦ ?_) fun j _ _ ↦ by simp [show (j : ℕ) < min c a by simpa using j.isLt]
    by_cases hjm : (j : ℕ) < min c a
    · exact ⟨⟨j, by simpa using hjm⟩, Finset.mem_univ _, by simpa [hjm] using hj, Fin.ext rfl⟩
    · simp [hjm] at hj
  have h1 : ‖M * (1 - V * Vᵀ)‖ = ‖M - M.truncatedSVD r‖ := norm_eq_of_sq_eq <| by
    rw [show M * (1 - V * Vᵀ) = (U : Matrix (Fin a) (Fin a) ℝ) * (S * D) * Vfᵀ by
          rw [hM]; simp only [S, Vf, Matrix.mul_assoc, hproj],
        frobenius_norm_unitary_mul_conj U Vfull (S * D), hSD_sq]
  exact ⟨hV_cols, h1, by simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using h1⟩

/-- **Global minimizer of the low-rank tensor network problem (`2d.tex:55-57`).** When `r ≤ c`,
taking `V` to be the leading `r` right singular vectors of `M = E * A * B` and `Ahat = A * B * V`
achieves the exact Eckart–Young optimal error `‖M - M.truncatedSVD r‖` over all `(Ahat, W)` with
`Wᵀ * W = 1`. -/
theorem isLeast_frobenius_sub_mul_transpose {a b R c r : ℕ} (hr : r ≤ c)
    (E : Matrix (Fin a) (Fin b) ℝ) (A : Matrix (Fin b) (Fin R) ℝ)
    (B : Matrix (Fin R) (Fin c) ℝ) :
    ∃ V : Matrix (Fin c) (Fin r) ℝ, Vᵀ * V = 1 ∧
      ‖E * A * B - E * (A * B * V) * Vᵀ‖ = ‖E * A * B - (E * A * B).truncatedSVD r‖ ∧
      IsLeast ((fun p : Matrix (Fin b) (Fin r) ℝ × Matrix (Fin c) (Fin r) ℝ ↦
        ‖E * A * B - E * p.1 * p.2ᵀ‖) '' {p | p.2ᵀ * p.2 = 1})
        ‖E * A * B - E * (A * B * V) * Vᵀ‖ ∧
      IsLeast ((fun W : Matrix (Fin c) (Fin r) ℝ ↦ ‖E * A * B - E * A * B * W * Wᵀ‖) ''
        {W | Wᵀ * W = 1}) ‖E * A * B - (E * A * B).truncatedSVD r‖ := by
  obtain ⟨U, Vfull, σ, hSVD, -⟩ := Matrix.exists_unitary_full_svd (E * A * B)
  let V : Matrix (Fin c) (Fin r) ℝ :=
    (Vfull : Matrix (Fin c) (Fin c) ℝ).submatrix id (Fin.castLE hr)
  obtain ⟨hV_cols, h1, h2⟩ := frobenius_sub_rightSingular_eq_truncatedSVD hr hSVD
  have hABV := (frobenius_sub_right_proj_le E A B V hV_cols (A * B * V)).1.trans h1
  refine ⟨V, hV_cols, hABV, ⟨⟨(A * B * V, V), hV_cols, rfl⟩, fun _ ⟨⟨Ahat, W⟩, _, h⟩ ↦
      h ▸ hABV ▸ frobenius_truncatedSVD_le_sub_mul_transpose E A B Ahat W⟩,
    ⟨⟨V, hV_cols, h2⟩, fun _ ⟨W, _, h⟩ ↦ h ▸ by
      dsimp only; rw [show E * A * B - E * A * B * W * Wᵀ = E * A * B - E * (A * B * W) * Wᵀ by
        simp only [Matrix.mul_assoc]]
      exact frobenius_truncatedSVD_le_sub_mul_transpose E A B (A * B * W) W⟩⟩

private lemma norm_sq_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sq]

private lemma singularValues_isUnitaryCols_mul {a k c : ℕ}
    {Q : Matrix (Fin a) (Fin k) ℝ} (hQ : Q.IsUnitaryCols) (X : Matrix (Fin k) (Fin c) ℝ) :
    (Matrix.toEuclideanLin (Q * X)).singularValues =
      (Matrix.toEuclideanLin X).singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ norm_eq_of_sq_eq ?_
  rw [norm_sq_toEuclideanLin, norm_sq_toEuclideanLin, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    isUnitaryCols_tr hQ, Matrix.one_mulVec]

/-- **QR canonicalization invariance (`2d.tex:59`).** Given any factorization `E * A = Q * R_EA`
with orthonormal columns `Q.IsUnitaryCols`, replacing `E * A * B` by `R_EA * B` preserves the
Gram matrix, every projection residual `‖· - · * V * Vᵀ‖`, all singular values, and every
truncated SVD approximation error `‖· - ·.truncatedSVD r‖`. -/
theorem qr_canonical_equiv_of_isUnitaryCols {a b R c k : ℕ}
    (E : Matrix (Fin a) (Fin b) ℝ) (A : Matrix (Fin b) (Fin R) ℝ)
    (B : Matrix (Fin R) (Fin c) ℝ) (Q : Matrix (Fin a) (Fin k) ℝ)
    (hQ : Q.IsUnitaryCols) (R_EA : Matrix (Fin k) (Fin R) ℝ) (hEA : E * A = Q * R_EA) :
    (R_EA * B)ᵀ * (R_EA * B) = (E * A * B)ᵀ * (E * A * B) ∧
    (∀ {r : ℕ} (V : Matrix (Fin c) (Fin r) ℝ),
      ‖R_EA * B - R_EA * B * V * Vᵀ‖ = ‖E * A * B - E * A * B * V * Vᵀ‖) ∧
    (Matrix.toEuclideanLin (R_EA * B)).singularValues =
      (Matrix.toEuclideanLin (E * A * B)).singularValues ∧
    (∀ r : ℕ, ‖R_EA * B - (R_EA * B).truncatedSVD r‖ =
      ‖E * A * B - (E * A * B).truncatedSVD r‖) := by
  have hQ' := isUnitaryCols_tr hQ
  have hM : E * A * B = Q * (R_EA * B) := by rw [hEA, Matrix.mul_assoc]
  have hsing : (Matrix.toEuclideanLin (R_EA * B)).singularValues =
      (Matrix.toEuclideanLin (E * A * B)).singularValues :=
    hM ▸ (singularValues_isUnitaryCols_mul hQ (R_EA * B)).symm
  refine ⟨by rw [hM, Matrix.transpose_mul Q, Matrix.mul_assoc _ Qᵀ, ← Matrix.mul_assoc Qᵀ, hQ',
      Matrix.one_mul, Matrix.transpose_mul], fun V ↦ by
      rw [show E * A * B - E * A * B * V * Vᵀ = Q * (R_EA * B - R_EA * B * V * Vᵀ) by
          rw [hM]; simp only [Matrix.mul_sub, Matrix.mul_assoc],
        frobenius_norm_isUnitaryCols_mul hQ'], hsing, fun r ↦ norm_eq_of_sq_eq <| by
      rw [Matrix.frobenius_norm_sub_truncatedSVD_sq, Matrix.frobenius_norm_sub_truncatedSVD_sq,
        Finset.sum_filter, Finset.sum_filter]
      have hk_card : min (Fintype.card (Fin c)) (Fintype.card (Fin k)) ≤
          min (Fintype.card (Fin c)) (Fintype.card (Fin a)) := by
        simpa only [Fintype.card_fin] using min_le_min_left c (by simpa using hQ.card_le)
      refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hk_card j)
        (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective _ h)
        (fun j _ hj ↦ ?_) (fun j _ _ ↦ by simp only [hsing, Fin.val_castLE])
      by_cases hjk : (j : ℕ) < min (Fintype.card (Fin c)) (Fintype.card (Fin k))
      · exact ⟨⟨j, hjk⟩, Finset.mem_univ _, by simpa only [← hsing] using hj, Fin.ext rfl⟩
      · have hkj : k ≤ (j : ℕ) := by have := j.isLt; simp only [Fintype.card_fin] at *; omega
        have hz := LinearMap.singularValues_of_finrank_le_right
          (Matrix.toEuclideanLin (R_EA * B)) (by simpa using hkj)
        simp only [hsing] at hz; simp only [hz, zero_pow two_ne_zero, ite_self] at hj
        exact absurd rfl hj⟩

/-- **Existence of QR canonicalization (`2d.tex:59`).** Using QR factorization of `E * A`, there
exist `Q ∈ unitaryGroup (Fin a) ℝ` and upper-trapezoidal `R_EA` with `E * A = Q * R_EA` such that
`R_EA * B` has the exact same Gram matrix, projection residuals, singular values, and truncated
SVD errors as `E * A * B`. -/
theorem qr_canonical_equiv {a b R c : ℕ}
    (E : Matrix (Fin a) (Fin b) ℝ) (A : Matrix (Fin b) (Fin R) ℝ)
    (B : Matrix (Fin R) (Fin c) ℝ) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin a) ℝ, ∃ R_EA : Matrix (Fin a) (Fin R) ℝ,
      R_EA.IsUpperTrapezoidal ∧ E * A = (Q : Matrix (Fin a) (Fin a) ℝ) * R_EA ∧
      (R_EA * B)ᵀ * (R_EA * B) = (E * A * B)ᵀ * (E * A * B) ∧
      (∀ {r : ℕ} (V : Matrix (Fin c) (Fin r) ℝ),
        ‖R_EA * B - R_EA * B * V * Vᵀ‖ = ‖E * A * B - E * A * B * V * Vᵀ‖) ∧
      (Matrix.toEuclideanLin (R_EA * B)).singularValues =
        (Matrix.toEuclideanLin (E * A * B)).singularValues ∧
      (∀ r : ℕ, ‖R_EA * B - (R_EA * B).truncatedSVD r‖ =
        ‖E * A * B - (E * A * B).truncatedSVD r‖) := by
  obtain ⟨Q, hQ, R_EA, hR_trap, -, hEA⟩ := Matrix.exists_qr_factorization (E * A)
  exact ⟨Q, hQ, R_EA, hR_trap, hEA, qr_canonical_equiv_of_isUnitaryCols E A B Q
    (Matrix.IsUnitaryCols.of_mem_unitaryGroup hQ) R_EA hEA⟩

/-- The density (Gram) matrix `L = Mᵀ * M` is symmetric and positive semidefinite. -/
theorem gramMatrix_posSemidef {a c : ℕ} (M : Matrix (Fin a) (Fin c) ℝ) :
    (Mᵀ * M)ᵀ = Mᵀ * M ∧ (Mᵀ * M).PosSemidef :=
  ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose], by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M⟩

/-- **Density matrix Rayleigh-trace identity (`2d.tex:60-62`).** For `L := Mᵀ * M` and any `V`
with `Vᵀ * V = 1`, `‖M * (1 - V * Vᵀ)‖ ^ 2 = L.trace - (Vᵀ * L * V).trace`. -/
theorem densityMatrix_rayleigh_eq {a c r : ℕ} (M : Matrix (Fin a) (Fin c) ℝ)
    (V : Matrix (Fin c) (Fin r) ℝ) (hV : Vᵀ * V = 1) :
    let L : Matrix (Fin c) (Fin c) ℝ := Mᵀ * M
    ‖M * (1 - V * Vᵀ)‖ ^ 2 = L.trace - (Vᵀ * L * V).trace ∧
      ‖M - M * V * Vᵀ‖ ^ 2 = L.trace - (Vᵀ * L * V).trace := by
  intro L; let P : Matrix (Fin c) (Fin c) ℝ := 1 - V * Vᵀ
  have hPT : Pᵀ = P := by simp [P]
  have hPP : P * P = P := by
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]; abel
  have htr : ‖M * P‖ ^ 2 = L.trace - (Vᵀ * L * V).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, show (M * P)ᵀ * (M * P) = P * (L * P) by
        simp only [L, Matrix.transpose_mul, hPT, Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc L P P, hPP]
    simp only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L V Vᵀ, Matrix.trace_mul_comm (L * V) Vᵀ, Matrix.mul_assoc]
  exact ⟨htr, by simpa only [P, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using htr⟩

/-- Right singular vectors of `M` are eigenvectors of the density matrix `L = Mᵀ * M` with
eigenvalues `σ_j ^ 2`. -/
theorem rightSingularVectors_eigenvectors_densityMatrix {a c : ℕ}
    {M : Matrix (Fin a) (Fin c) ℝ} {U : Matrix.unitaryGroup (Fin a) ℝ}
    {σ : Fin (min a c) → ℝ} {Vfull : Matrix.unitaryGroup (Fin c) ℝ}
    (hSVD : M.IsUnitaryFullSVD U σ Vfull) :
    let L : Matrix (Fin c) (Fin c) ℝ := Mᵀ * M
    let μ : Fin c → ℝ := fun j ↦ if h : (j : ℕ) < min a c then σ ⟨j, h⟩ ^ 2 else 0
    L * (Vfull : Matrix (Fin c) (Fin c) ℝ) =
        (Vfull : Matrix (Fin c) (Fin c) ℝ) * Matrix.diagonal μ ∧
      ∀ j : Fin c, L *ᵥ (fun i ↦ (Vfull : Matrix (Fin c) (Fin c) ℝ) i j) =
        μ j • (fun i ↦ (Vfull : Matrix (Fin c) (Fin c) ℝ) i j) := by
  intro L μ
  have hmat : L * (Vfull : Matrix (Fin c) (Fin c) ℝ) =
      (Vfull : Matrix (Fin c) (Fin c) ℝ) * Matrix.diagonal μ := by
    simpa only [L, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq,
      rectDiagMatrix_tr_mul] using Matrix.conjTranspose_mul_self_mul_eq_of_isUnitaryFullSVD hSVD
  refine ⟨hmat, fun j ↦ funext fun i ↦ ?_⟩
  have hij := congr_fun (congr_fun hmat i) j; rw [Matrix.mul_diagonal] at hij
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm (μ j)] using hij

/-- **Equivalence of residual minimization and density-matrix trace maximization
(`2d.tex:60-62`).** For orthonormal `V`, minimizing `‖M - M * V * Vᵀ‖` is equivalent to
maximizing `(Vᵀ * (Mᵀ * M) * V).trace`, and when `r ≤ c`, the leading `r` right singular vectors
of `M` (leading `r` eigenvectors of `L = Mᵀ * M`) simultaneously achieve both optima. -/
theorem densityMatrix_isGreatest_iff_isLeast {a c r : ℕ} (M : Matrix (Fin a) (Fin c) ℝ) :
    (∀ {V₁ V₂ : Matrix (Fin c) (Fin r) ℝ}, V₁ᵀ * V₁ = 1 → V₂ᵀ * V₂ = 1 →
      (‖M - M * V₁ * V₁ᵀ‖ ≤ ‖M - M * V₂ * V₂ᵀ‖ ↔
        (V₂ᵀ * (Mᵀ * M) * V₂).trace ≤ (V₁ᵀ * (Mᵀ * M) * V₁).trace)) ∧
    (r ≤ c → ∃ V : Matrix (Fin c) (Fin r) ℝ, Vᵀ * V = 1 ∧
      ‖M - M * V * Vᵀ‖ = ‖M - M.truncatedSVD r‖ ∧
      (Vᵀ * (Mᵀ * M) * V).trace = (Mᵀ * M).trace - ‖M - M.truncatedSVD r‖ ^ 2 ∧
      IsLeast ((fun W : Matrix (Fin c) (Fin r) ℝ ↦ ‖M - M * W * Wᵀ‖) '' {W | Wᵀ * W = 1})
        ‖M - M * V * Vᵀ‖ ∧
      IsGreatest ((fun W : Matrix (Fin c) (Fin r) ℝ ↦ (Wᵀ * (Mᵀ * M) * W).trace) ''
        {W | Wᵀ * W = 1}) (Vᵀ * (Mᵀ * M) * V).trace) := by
  have hord : ∀ {V₁ V₂ : Matrix (Fin c) (Fin r) ℝ}, V₁ᵀ * V₁ = 1 → V₂ᵀ * V₂ = 1 →
      (‖M - M * V₁ * V₁ᵀ‖ ≤ ‖M - M * V₂ * V₂ᵀ‖ ↔
        (V₂ᵀ * (Mᵀ * M) * V₂).trace ≤ (V₁ᵀ * (Mᵀ * M) * V₁).trace) := fun hV₁ hV₂ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), (densityMatrix_rayleigh_eq M _ hV₁).2,
      (densityMatrix_rayleigh_eq M _ hV₂).2]; constructor <;> intro h <;> linarith
  refine ⟨hord, fun hr ↦ ?_⟩
  obtain ⟨U, Vfull, σ, hSVD, -⟩ := Matrix.exists_unitary_full_svd M
  let V : Matrix (Fin c) (Fin r) ℝ :=
    (Vfull : Matrix (Fin c) (Fin c) ℝ).submatrix id (Fin.castLE hr)
  obtain ⟨hV_cols, -, hV_err⟩ := frobenius_sub_rightSingular_eq_truncatedSVD hr hSVD
  have hleast : IsLeast ((fun W : Matrix (Fin c) (Fin r) ℝ ↦ ‖M - M * W * Wᵀ‖) ''
      {W | Wᵀ * W = 1}) ‖M - M * V * Vᵀ‖ :=
    ⟨⟨V, hV_cols, rfl⟩, fun _ ⟨W, _, h⟩ ↦ h ▸ hV_err ▸
      (PaperLib.Matrix.isLeast_frobenius_norm_sub_rank_le M r).2
        ⟨_, rank_mul_transpose_le (M * W) W, rfl⟩⟩
  exact ⟨V, hV_cols, hV_err, by
      have hray := (densityMatrix_rayleigh_eq M V hV_cols).2; rw [hV_err] at hray; linarith,
    hleast, ⟨⟨V, hV_cols, rfl⟩,
      fun _ ⟨W, hW, heq⟩ ↦ heq ▸ (hord hV_cols hW).mp (hleast.2 ⟨W, hW, rfl⟩)⟩⟩

end CanonicalizationVsDensityMatrix

end Papers.arxiv_2406_09769
