module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A theoretical analysis of mass scaling techniques", arXiv:2410.23816 (v2),
   https://arxiv.org/abs/2410.23816. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2410_23816.Defs
public import Papers.arxiv_2410_23816.GlobalMassScaling
public import Papers.arxiv_2410_23816.LocalPreliminaries
public import Papers.arxiv_2410_23816.LocalDeflation
public import Papers.arxiv_2410_23816.HexahedralScaling

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Analytical Supplements: Polynomial SMS, Woodbury Inverse, and Spectral Stabilization

Formalization of the remaining analytical formulas and remarks in Voet, Sande, and Buffa,
*A theoretical analysis of mass scaling techniques* (`arXiv:2410.23816v2`):

* Section 2.1.2: reduction of regular matrix pencils `(A, B)` to standard form `(B⁻¹ A, I)` and
  rational polynomial matrix selective mass scaling `(K, M (I + p(M⁻¹ K)))` of Tkachuk and
  Bischoff (2014).
* Section 2.1.3: explicit Woodbury inverse of the globally deflated mass matrix `B̄`
  (González and Park 2020, Equation (28)).
* Section 2.2.3: concrete cut-element spectral stabilization construction shifting the lowest `r`
  eigenvalues by `ε` and its global condition number bounds for fully stabilized and cut/uncut
  element meshes (plus a concrete two-element cut/uncut witness).
* Section 2.2.4, Section 2.2.5 (`eq: projector_gen`), & Section 3.1: exact spectrum and Gershgorin
  bound `[0, β m_e / 4]` of the scalar Olovsson scaling matrix `E_e`, single-element critical time
  step ratio `√(1 + (8 / 7) β)` (with concrete stiffness witness), generalized low-frequency
  projector scaling `(β m_e / 7) (I_8 - U Uᵀ)`, exact condition number `κ(M) = p_max` and bound
  coincidence for uniform scalar element lumped mass matrices, element mode-by-mode Rayleigh
  quotient eigenvalue transformation (including Hoffmann element Rayleigh-quotient membership),
  and global linear-momentum / constant-vector quadratic-form identities.

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace Kronecker

namespace Papers.arxiv_2410_23816

private theorem mul_eq_one_symm {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℝ} (h : A * C = 1) :
    C * A = 1 := by
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 : (A * C).det = 1 := by rw [h, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hC : C = A⁻¹ := by
    calc C = (A⁻¹ * A) * C := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
      _ = A⁻¹ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  rw [hC, Matrix.nonsing_inv_mul A hdet]

/-! ### Section 2.1.2: Polynomial Matrix Selective Mass Scaling -/

section PolynomialMatrixSMS

/-- Reduction of a generalized eigenproblem `(A, B)` with invertible `B` to the standard
eigenproblem `(B⁻¹ A, I)`. -/
theorem isGenEigenpair_inv_mul_one_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A B : Matrix ι ι R} (hB : IsUnit B) (μ : R) (u : ι → R) :
    IsGenEigenpair A B μ u ↔ IsGenEigenpair (B⁻¹ * A) 1 μ u := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  rw [isGenEigenpair_iff, isGenEigenpair_iff, one_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul B hdet, one_mulVec]
  · have h1 := congrArg (B *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hdet,
      Matrix.one_mul, Matrix.mulVec_smul] at h1

private theorem algebraMap_matrix_eq_smul_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (c : R) :
    algebraMap R (Matrix ι ι R) c = c • (1 : Matrix ι ι R) := by
  ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.one_apply]

private theorem pow_mulVec_of_mulVec_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {X : Matrix ι ι R} {lam : R} {u : ι → R} (hXu : X *ᵥ u = lam • u) (n : ℕ) :
    X ^ n *ᵥ u = lam ^ n • u := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hXu, smul_smul, pow_succ',
        mul_comm]

private theorem aeval_mulVec_of_mulVec_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {X : Matrix ι ι R} {lam : R} {u : ι → R} (hXu : X *ᵥ u = lam • u) (p : Polynomial R) :
    Polynomial.aeval X p *ᵥ u = p.eval lam • u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.eval_add, Matrix.add_mulVec, hp, hq, add_smul]
  | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, algebraMap_matrix_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, pow_mulVec_of_mulVec_eq hXu,
        smul_smul]

/-- Eigenpair transformation under polynomial matrix selective mass scaling
`(K, M (I + p(M⁻¹ K)))` of Tkachuk and Bischoff (2014): an eigenpair `(λ, u)` of `(K, M)` with
`1 + p(λ) ≠ 0` becomes `(λ / (1 + p(λ)), u)`. -/
theorem polynomial_matrix_sms_eigenpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K M : Matrix ι ι ℝ} (hM : IsUnit M) (p : Polynomial ℝ) {lam : ℝ} {u : ι → ℝ}
    (heig : IsGenEigenpair K M lam u) (hden : 1 + p.eval lam ≠ 0) :
    IsGenEigenpair K (M * (1 + Polynomial.aeval (M⁻¹ * K) p)) (lam / (1 + p.eval lam)) u := by
  have heig' := (isGenEigenpair_inv_mul_one_iff hM lam u).mp heig
  rw [isGenEigenpair_iff, one_mulVec] at heig'
  obtain ⟨hu, hMKu⟩ := heig'
  rw [isGenEigenpair_iff]
  refine ⟨hu, ?_⟩
  have hu1 : u + p.eval lam • u = (1 + p.eval lam) • u := by rw [add_smul, one_smul]
  have hrhs : (M * (1 + Polynomial.aeval (M⁻¹ * K) p)) *ᵥ u = (1 + p.eval lam) • (M *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, one_mulVec,
      aeval_mulVec_of_mulVec_eq hMKu p, hu1, Matrix.mulVec_smul]
  have hKu : K *ᵥ u = lam • (M *ᵥ u) := ((isGenEigenpair_iff K M lam u).mp heig).2
  rw [hrhs, hKu, smul_smul, div_mul_cancel₀ _ hden]

/-- Quadratic specialization `p(t) = c t²` (`c ≥ 0`) of polynomial matrix SMS:
`(K, M (I + c (M⁻¹ K)²))` maps `(λ, u)` to `(λ / (1 + c λ²), u)`. -/
theorem quadratic_polynomial_matrix_sms_eigenpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K M : Matrix ι ι ℝ} (hM : IsUnit M) {c : ℝ} (hc : 0 ≤ c) {lam : ℝ} {u : ι → ℝ}
    (heig : IsGenEigenpair K M lam u) :
    IsGenEigenpair K (M * (1 + c • ((M⁻¹ * K) * (M⁻¹ * K)))) (lam / (1 + c * lam ^ 2)) u := by
  let p : Polynomial ℝ := Polynomial.C c * Polynomial.X ^ 2
  have hp_eval : p.eval lam = c * lam ^ 2 := by simp [p]
  have hp_aeval : Polynomial.aeval (M⁻¹ * K) p = c • ((M⁻¹ * K) * (M⁻¹ * K)) := by
    simp [p, sq, algebraMap_matrix_eq_smul_one]
  have hden : 1 + p.eval lam ≠ 0 := by rw [hp_eval]; positivity
  have h := polynomial_matrix_sms_eigenpair hM p heig hden
  rwa [hp_aeval, hp_eval] at h

end PolynomialMatrixSMS

/-! ### Section 2.1.3: Woodbury Explicit Inverse of Globally Deflated Mass Matrix -/

section WoodburyDeflatedInverse

/-- Explicit Woodbury inverse
`B̄⁻¹ = B⁻¹ - U₂ diag(g(λ_j) / (1 + g(λ_j))) U₂ᵀ`
of the globally deflated mass matrix `B̄` (González and Park 2020, Equation (28)). -/
def deflatedBWoodburyInv {n r : ℕ} (B U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (r_le : r ≤ n) (g : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B⁻¹ - deflationTailMatrix U r r_le *
    diagonal (fun j : Fin r ↦ g (d ⟨n - r + j.1, by omega⟩) / (1 + g (d ⟨n - r + j.1, by omega⟩))) *
    (deflationTailMatrix U r r_le)ᵀ

theorem deflatedBWoodburyInv_def {n r : ℕ} (B U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (r_le : r ≤ n) (g : ℝ → ℝ) :
    deflatedBWoodburyInv B U d r_le g =
      B⁻¹ - deflationTailMatrix U r r_le *
        diagonal (fun j : Fin r ↦
          g (d ⟨n - r + j.1, by omega⟩) / (1 + g (d ⟨n - r + j.1, by omega⟩))) *
        (deflationTailMatrix U r r_le)ᵀ := by
  rfl

private theorem deflationTail_transpose_mul_B_mul_tail {n r : ℕ} {B U : Matrix (Fin n) (Fin n) ℝ}
    (hUBU : Uᵀ * B * U = 1) (hr : r ≤ n) :
    (deflationTailMatrix U r hr)ᵀ * B * deflationTailMatrix U r hr = 1 := by
  ext a b
  have h1 : ((deflationTailMatrix U r hr)ᵀ * B * deflationTailMatrix U r hr) a b =
      (Uᵀ * B * U) ⟨n - r + a.1, by omega⟩ ⟨n - r + b.1, by omega⟩ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, deflationTailMatrix_apply]
  rw [h1, hUBU, Matrix.one_apply, Matrix.one_apply]
  simp only [Fin.ext_iff]
  by_cases hab : a.1 = b.1 <;> simp [hab]

/-- Right-inverse verification `B̄ B̄⁻¹ = I` for the Woodbury formula. -/
theorem deflatedB_mul_woodburyInv {n r : ℕ} {B U : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (hBunit : IsUnit B) (hUBU : Uᵀ * B * U = 1)
    (d : Fin n → ℝ) (hr : r ≤ n) (g : ℝ → ℝ)
    (hg : ∀ j : Fin r, 1 + g (d ⟨n - r + j.1, by omega⟩) ≠ 0) :
    deflatedB B U d r hr g * deflatedBWoodburyInv B U d hr g = 1 := by
  have hBBinv : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hBunit)
  have hBsym : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB
  set U₂ := deflationTailMatrix U r hr
  set G : Matrix (Fin r) (Fin r) ℝ := diagonal (fun j : Fin r ↦ g (d ⟨n - r + j.1, by omega⟩))
  set H : Matrix (Fin r) (Fin r) ℝ :=
    diagonal (fun j : Fin r ↦ g (d ⟨n - r + j.1, by omega⟩) / (1 + g (d ⟨n - r + j.1, by omega⟩)))
  have hU2BU2 : U₂ᵀ * B * U₂ = 1 := deflationTail_transpose_mul_B_mul_tail hUBU hr
  have hdiag0 : -H + G - G * H = 0 := by
    ext a b
    simp only [H, G, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hab : a = b
    · subst hab; have hne := hg a; simp only [↓reduceIte]; field_simp [hne]; ring
    · simp [hab]
  rw [deflatedB_def, deflatedBWoodburyInv_def]
  change (B + (B * U₂) * G * (B * U₂)ᵀ) * (B⁻¹ - U₂ * H * U₂ᵀ) = 1
  rw [Matrix.transpose_mul, hBsym, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hBBinv]
  have ht1 : (B * U₂) * G * (U₂ᵀ * B) * B⁻¹ = B * U₂ * G * U₂ᵀ := by
    calc (B * U₂) * G * (U₂ᵀ * B) * B⁻¹ = B * U₂ * G * U₂ᵀ * (B * B⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = B * U₂ * G * U₂ᵀ := by rw [hBBinv, Matrix.mul_one]
  have ht2 : (B * U₂) * G * (U₂ᵀ * B) * (U₂ * H * U₂ᵀ) = B * U₂ * (G * H) * U₂ᵀ := by
    calc (B * U₂) * G * (U₂ᵀ * B) * (U₂ * H * U₂ᵀ)
        = B * U₂ * G * (U₂ᵀ * B * U₂) * H * U₂ᵀ := by simp only [Matrix.mul_assoc]
      _ = B * U₂ * (G * H) * U₂ᵀ := by rw [hU2BU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [ht1, ht2]
  calc (1 - B * (U₂ * H * U₂ᵀ)) + (B * U₂ * G * U₂ᵀ - B * U₂ * (G * H) * U₂ᵀ)
      = 1 + B * U₂ * (-H + G - G * H) * U₂ᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
    _ = 1 := by rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Left-inverse verification `B̄⁻¹ B̄ = I` for the Woodbury formula. -/
theorem woodburyInv_mul_deflatedB {n r : ℕ} {B U : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (hBunit : IsUnit B) (hUBU : Uᵀ * B * U = 1)
    (d : Fin n → ℝ) (hr : r ≤ n) (g : ℝ → ℝ)
    (hg : ∀ j : Fin r, 1 + g (d ⟨n - r + j.1, by omega⟩) ≠ 0) :
    deflatedBWoodburyInv B U d hr g * deflatedB B U d r hr g = 1 :=
  mul_eq_one_symm (deflatedB_mul_woodburyInv hB hBunit hUBU d hr g hg)

end WoodburyDeflatedInverse

/-! ### Section 2.2.3: Concrete Cut-Element Spectral Stabilization Construction -/

section SpectralStabilizationConstruction

/-- Concrete cut-element spectral stabilization
`M̄ = Q diag(λ₁ + ε, …, λ_r + ε, λ_{r+1}, …, λ_m) Qᵀ`
shifting the smallest `r` eigenvalues of a symmetric element mass matrix `M` by `ε`. -/
def spectralStabilizedElem {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (r : ℕ) (ε : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let Q : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of (fun i j ↦
      (hT.eigenvectorBasis finrank_euclideanSpace
        (Fin.cast (Fintype.card_fin m).symm j).rev).ofLp i)
  Q * diagonal (fun j : Fin m ↦
    if j.1 < r then hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j) + ε
    else hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j)) * Qᵀ

private theorem spectralStabilizedElem_orth {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    let Q : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of (fun i j ↦
        (hT.eigenvectorBasis finrank_euclideanSpace
          (Fin.cast (Fintype.card_fin m).symm j).rev).ofLp i)
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := by
  intro hT Q
  have hQTQ : Qᵀ * Q = 1 := by
    ext a b
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have horth := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal
    let ia : Fin (Fintype.card (Fin m)) := (Fin.cast (Fintype.card_fin m).symm a).rev
    let ib : Fin (Fintype.card (Fin m)) := (Fin.cast (Fintype.card_fin m).symm b).rev
    have hinner : ⟪hT.eigenvectorBasis finrank_euclideanSpace ia,
        hT.eigenvectorBasis finrank_euclideanSpace ib⟫_ℝ = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab
        dsimp only [ia, ib]
        simp [horth.1]
      · have hrev : ia ≠ ib := by
          intro h
          apply hab
          have h1 := Fin.rev_injective h
          exact Fin.ext (by simpa [Fin.ext_iff] using h1)
        simp [hab, horth.2 hrev]
    simpa [ia, ib, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hinner
  exact ⟨hQTQ, mul_eq_one_symm hQTQ⟩

/-- Symmetry (`IsHermitian`) of `spectralStabilizedElem`. -/
theorem spectralStabilizedElem_isHermitian {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (r : ℕ) (ε : ℝ) :
    (spectralStabilizedElem hM r ε).IsHermitian := by
  dsimp only [spectralStabilizedElem]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Positive definiteness of `spectralStabilizedElem` when `M` is positive definite and `ε ≥ 0`. -/
theorem spectralStabilizedElem_posDef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (r : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (spectralStabilizedElem hM.isHermitian r ε).PosDef := by
  dsimp only [spectralStabilizedElem]
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  set Q : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of (fun i j ↦
      (hT.eigenvectorBasis finrank_euclideanSpace
        (Fin.cast (Fintype.card_fin m).symm j).rev).ofLp i)
  have hQQT : Q * Qᵀ = 1 := (spectralStabilizedElem_orth hM.isHermitian).2
  have hQT_inj : Function.Injective Qᵀ.mulVec := fun x y hxy ↦ by
    have h := congrArg (Q *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hQQT] using h
  have hdiag : (diagonal (fun j : Fin m ↦
      if j.1 < r then hM.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j) + ε
      else hM.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j))).PosDef := by
    apply Matrix.PosDef.diagonal
    intro j
    have hpos : 0 < hM.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j) := by
      simpa [genEigenvalues_one_right] using genEigenvalues_pos hM Matrix.PosDef.one
        (Fin.cast (Fintype.card_fin m).symm j)
    split_ifs <;> linarith
  have hconj := hdiag.conjTranspose_mul_mul_same hQT_inj
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hconj

/-- Exact ascending eigenvalues of `spectralStabilizedElem` when the shifted eigenvalues remain
below the unshifted ones (`λ_r(M) + ε ≤ λ_{r+1}(M)`). -/
theorem spectralStabilizedElem_eigenvalues {m r : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) {ε : ℝ}
    (hsep : ∀ (i j : Fin m), i.1 < r → r ≤ j.1 →
      hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) + ε ≤
        hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j))
    (k : Fin (Fintype.card (Fin m))) :
    (spectralStabilizedElem_isHermitian hM r ε).eigenvaluesInc k =
      let j := Fin.cast (Fintype.card_fin m) k
      if j.1 < r then hM.eigenvaluesInc k + ε else hM.eigenvaluesInc k := by
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  set Q : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of (fun i j ↦
      (hT.eigenvectorBasis finrank_euclideanSpace
        (Fin.cast (Fintype.card_fin m).symm j).rev).ofLp i)
  let d : Fin m → ℝ := fun j ↦
    if j.1 < r then hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j) + ε
    else hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j)
  have hd_mono : Monotone d := by
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    dsimp only [d]
    by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
    · simp only [ha, hb, ↓reduceIte]
      linarith [hM.eigenvaluesInc_mono (show Fin.cast (Fintype.card_fin m).symm a ≤
        Fin.cast (Fintype.card_fin m).symm b from hab)]
    · simp only [ha, hb, ↓reduceIte]; exact hsep a b ha (by omega)
    · omega
    · simp only [ha, hb, ↓reduceIte]
      exact hM.eigenvaluesInc_mono (show Fin.cast (Fintype.card_fin m).symm a ≤
        Fin.cast (Fintype.card_fin m).symm b from hab)
  have hdiag_herm : (diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint d (isSelfAdjoint_iff.mpr rfl)
  have hQT_unit : (Qᵀ)ᴴ * Qᵀ = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact (spectralStabilizedElem_orth hM).2
  have heq_mat : (Qᵀ)ᴴ * diagonal d * Qᵀ = spectralStabilizedElem hM r ε := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]; rfl
  have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr heq_mat
    (isHermitian_conjTranspose_mul_mul Qᵀ hdiag_herm)
    (spectralStabilizedElem_isHermitian hM r ε)) k
  rw [← hcongr, Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary
    hdiag_herm hQT_unit k, Matrix.IsHermitian.eigenvaluesInc_diagonal hd_mono hdiag_herm k]
  have hcast_back : Fin.cast (Fintype.card_fin m).symm (Fin.cast (Fintype.card_fin m) k) = k := by
    ext; rfl
  simp only [d, hcast_back]

/-- Condition number upper bound `κ(M̄) ≤ (p_max / ε) * max_e λ_m(M_e)` for an assembled mesh
of spectrally stabilized element mass matrices. -/
theorem spectralStabilizedElem_cond_bound {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ} [NeZero m]
    (φ : E → (Fin m ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {Me : E → Matrix (Fin m) (Fin m) ℝ} (hMe : ∀ e, (Me e).PosDef)
    (r : E → ℕ) (hr0 : ∀ e, 0 < r e) (hrm : ∀ e, r e < m)
    {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ e (i j : Fin m), i.1 < r e → r e ≤ j.1 →
      (hMe e).isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) + ε ≤
        (hMe e).isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j)) :
    let hMbare := fun e ↦ spectralStabilizedElem_posDef (hMe e) (r e) (le_of_lt hε)
    condNum (assembleMatrix_posDef φ hMbare hcov) ≤
      (maxNodeMultiplicity φ : ℝ) / ε *
        Finset.univ.sup' Finset.univ_nonempty
          (fun e ↦ (hMe e).isHermitian.eigenvaluesInc
            ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  refine stabilized_mass_cond_bound φ hcov hMe
    (fun e ↦ spectralStabilizedElem_posDef (hMe e) (r e) (le_of_lt hε)) hε ?_ ?_
  · intro e
    rw [spectralStabilizedElem_eigenvalues (hMe e).isHermitian (hsep e)]
    have h0 : (Fin.cast (Fintype.card_fin m)
        (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin m)))).1 < r e := by simp [hr0 e]
    simp only [h0, ↓reduceIte]
    linarith [(hMe e).posSemidef.eigenvaluesInc_nonneg ⟨0, Fintype.card_pos⟩]
  · intro e
    rw [spectralStabilizedElem_eigenvalues (hMe e).isHermitian (hsep e)]
    have hnlt : ¬ (Fin.cast (Fintype.card_fin m)
        (⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
          Fin (Fintype.card (Fin m)))).1 < r e := by
      have := hrm e; simp only [Fin.val_cast, Fintype.card_fin]; omega
    simp only [hnlt, ↓reduceIte, le_rfl]

/-- Condition number upper bound `κ(M̄) ≤ (p_max / ε) * max_e λ_m(M_e)` when only cut elements
(`isCut e`) are stabilized by `spectralStabilizedElem` while uncut elements (`¬ isCut e`) satisfy
`ε ≤ λ₁(M_e)` (`main.tex:539-546`). -/
theorem spectralStabilizedCutMesh_cond_bound {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ} [NeZero m]
    (φ : E → (Fin m ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    (isCut : E → Prop) [DecidablePred isCut]
    {Me : E → Matrix (Fin m) (Fin m) ℝ} (hMe : ∀ e, (Me e).PosDef)
    (r : E → ℕ) (hr0 : ∀ e, isCut e → 0 < r e) (hrm : ∀ e, isCut e → r e < m)
    {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ e, isCut e → ∀ (i j : Fin m), i.1 < r e → r e ≤ j.1 →
      (hMe e).isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) + ε ≤
        (hMe e).isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j))
    (huncut : ∀ e, ¬ isCut e →
      ε ≤ (hMe e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩) :
    let Mbare : E → Matrix (Fin m) (Fin m) ℝ := fun e ↦
      if isCut e then spectralStabilizedElem (hMe e).isHermitian (r e) ε else Me e
    let hMbare : ∀ e, (Mbare e).PosDef := fun e ↦ by
      by_cases hc : isCut e
      · simp only [Mbare, hc, ↓reduceIte]
        exact spectralStabilizedElem_posDef (hMe e) (r e) (le_of_lt hε)
      · simp only [Mbare, hc, ↓reduceIte]
        exact hMe e
    condNum (assembleMatrix_posDef φ hMbare hcov) ≤
      (maxNodeMultiplicity φ : ℝ) / ε *
        Finset.univ.sup' Finset.univ_nonempty
          (fun e ↦ (hMe e).isHermitian.eigenvaluesInc
            ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  intro Mbare hMbare
  refine stabilized_mass_cond_bound φ hcov hMe hMbare hε ?_ ?_
  · intro e
    by_cases hc : isCut e
    · have hEq : Mbare e = spectralStabilizedElem (hMe e).isHermitian (r e) ε := by
        simp [Mbare, hc]
      have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hEq
        (hMbare e).isHermitian (spectralStabilizedElem_isHermitian (hMe e).isHermitian (r e) ε))
        ⟨0, Fintype.card_pos⟩
      rw [hcongr, spectralStabilizedElem_eigenvalues (hMe e).isHermitian (hsep e hc)]
      have h0 : (Fin.cast (Fintype.card_fin m)
          (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin m)))).1 < r e := by
        simp [hr0 e hc]
      simp only [h0, ↓reduceIte]
      linarith [(hMe e).posSemidef.eigenvaluesInc_nonneg ⟨0, Fintype.card_pos⟩]
    · have hEq : Mbare e = Me e := by simp [Mbare, hc]
      have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hEq
        (hMbare e).isHermitian (hMe e).isHermitian) ⟨0, Fintype.card_pos⟩
      rw [hcongr]
      exact huncut e hc
  · intro e
    by_cases hc : isCut e
    · have hEq : Mbare e = spectralStabilizedElem (hMe e).isHermitian (r e) ε := by
        simp [Mbare, hc]
      have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hEq
        (hMbare e).isHermitian (spectralStabilizedElem_isHermitian (hMe e).isHermitian (r e) ε))
        ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      rw [hcongr, spectralStabilizedElem_eigenvalues (hMe e).isHermitian (hsep e hc)]
      have hnlt : ¬ (Fin.cast (Fintype.card_fin m)
          (⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
            Fin (Fintype.card (Fin m)))).1 < r e := by
        have := hrm e hc; simp only [Fin.val_cast, Fintype.card_fin]; omega
      simp only [hnlt, ↓reduceIte, le_rfl]
    · have hEq : Mbare e = Me e := by simp [Mbare, hc]
      have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hEq
        (hMbare e).isHermitian (hMe e).isHermitian)
        ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      rw [hcongr]

private def cutMeshMap (e : Fin 2) : Fin 2 ↪ Fin 3 where
  toFun k := if e.1 = 0 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
  inj' a b h := by
    by_cases he : e.1 = 0 <;> simp only [he, ↓reduceIte, Fin.mk.injEq] at h <;> ext <;> omega

private def cutMeshMass (e : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal (fun k : Fin 2 ↦
    if e.1 = 0 then (if k.1 = 0 then (1 / 2 : ℝ) else 3)
    else (if k.1 = 0 then 2 else 4))

private theorem cutMeshMass_posDef (e : Fin 2) : (cutMeshMass e).PosDef := by
  rw [cutMeshMass, Matrix.posDef_diagonal_iff]
  intro k
  fin_cases e <;> fin_cases k <;> norm_num

private theorem cutMeshMass_eig (e : Fin 2) (hMe : (cutMeshMass e).PosDef)
    (k : Fin (Fintype.card (Fin 2))) :
    hMe.isHermitian.eigenvaluesInc k =
      let j := Fin.cast (Fintype.card_fin 2) k
      if e.1 = 0 then (if j.1 = 0 then (1 / 2 : ℝ) else 3)
      else (if j.1 = 0 then 2 else 4) := by
  let d : Fin 2 → ℝ := fun j ↦
    if e.1 = 0 then (if j.1 = 0 then (1 / 2 : ℝ) else 3)
    else (if j.1 = 0 then 2 else 4)
  have hd_mono : Monotone d := by
    intro a b hab
    fin_cases e <;> fin_cases a <;> fin_cases b <;> simp_all [d] <;> norm_num
  have hdiag : (diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint d (isSelfAdjoint_iff.mpr rfl)
  have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr
    (show cutMeshMass e = diagonal d from rfl) hMe.isHermitian hdiag) k
  rw [hcongr, Matrix.IsHermitian.eigenvaluesInc_diagonal hd_mono hdiag k]

/-- Concrete non-degenerate 2-element witness for `spectralStabilizedCutMesh_cond_bound` with
one cut element (`λ₁ = 1 / 2 < 1 = ε`), one uncut element (`λ₁ = 2 ≥ 1 = ε`), and shared global
node `1`. -/
theorem spectralStabilizedCutMesh_witness :
    ∃ (φ : Fin 2 → (Fin 2 ↪ Fin 3))
      (hcov : ∀ i : Fin 3, ∃ e k, φ e k = i)
      (isCut : Fin 2 → Prop) (hdec : DecidablePred isCut)
      (Me : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (hMe : ∀ e, (Me e).PosDef)
      (r : Fin 2 → ℕ) (ε : ℝ),
      0 < ε ∧
      (∃ e₁ e₂ k₁ k₂, e₁ ≠ e₂ ∧ φ e₁ k₁ = φ e₂ k₂) ∧
      (∃ e, isCut e ∧ (hMe e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ < ε) ∧
      (∃ e, ¬ isCut e ∧ ε ≤ (hMe e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩) ∧
      (∀ e, isCut e → 0 < r e) ∧
      (∀ e, isCut e → r e < 2) ∧
      (∀ e, isCut e → ∀ (i j : Fin 2), i.1 < r e → r e ≤ j.1 →
        (hMe e).isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm i) + ε ≤
          (hMe e).isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm j)) ∧
      (∀ e, ¬ isCut e → ε ≤ (hMe e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩) ∧
      (let _ := hdec
       let Mbare : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun e ↦
         if isCut e then spectralStabilizedElem (hMe e).isHermitian (r e) ε else Me e
       ∃ hMbare : ∀ e, (Mbare e).PosDef,
         condNum (assembleMatrix_posDef φ hMbare hcov) ≤
           (maxNodeMultiplicity φ : ℝ) / ε *
             Finset.univ.sup' Finset.univ_nonempty
               (fun e ↦ (hMe e).isHermitian.eigenvaluesInc
                 ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) := by
  have hcov : ∀ i : Fin 3, ∃ e k, cutMeshMap e k = i := by
    intro i
    fin_cases i
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, rfl⟩
  have hr0 : ∀ e : Fin 2, e = 0 → 0 < (1 : ℕ) := fun _ _ ↦ by norm_num
  have hrm : ∀ e : Fin 2, e = 0 → (1 : ℕ) < 2 := fun _ _ ↦ by norm_num
  have hsep : ∀ e : Fin 2, e = 0 → ∀ (i j : Fin 2), i.1 < 1 → 1 ≤ j.1 →
      (cutMeshMass_posDef e).isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm i) +
        (1 : ℝ) ≤
        (cutMeshMass_posDef e).isHermitian.eigenvaluesInc
          (Fin.cast (Fintype.card_fin 2).symm j) := by
    intro e he i j hi hj
    subst he
    rw [cutMeshMass_eig 0 (cutMeshMass_posDef 0), cutMeshMass_eig 0 (cutMeshMass_posDef 0)]
    have hi0 : (Fin.cast (Fintype.card_fin 2) (Fin.cast (Fintype.card_fin 2).symm i)).1 = 0 := by
      simp only [Fin.val_cast]; omega
    have hj1 : (Fin.cast (Fintype.card_fin 2) (Fin.cast (Fintype.card_fin 2).symm j)).1 ≠ 0 := by
      simp only [Fin.val_cast]; omega
    simp only [Fin.val_zero, ↓reduceIte, hi0, hj1]
    norm_num
  have huncut : ∀ e : Fin 2, ¬ (e = 0) →
      (1 : ℝ) ≤ (cutMeshMass_posDef e).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
    intro e he
    have he1 : e = 1 := by fin_cases e <;> [exact absurd rfl he; rfl]
    subst he1
    rw [cutMeshMass_eig 1 (cutMeshMass_posDef 1)]
    norm_num
  refine ⟨cutMeshMap, hcov, fun e ↦ e = 0, inferInstance, cutMeshMass, cutMeshMass_posDef,
    fun _ ↦ 1, 1, zero_lt_one, ?_, ?_, ?_, hr0, hrm, hsep, huncut, ?_⟩
  · exact ⟨0, 1, 1, 0, by decide, rfl⟩
  · refine ⟨0, rfl, ?_⟩
    rw [cutMeshMass_eig 0 (cutMeshMass_posDef 0)]
    norm_num
  · refine ⟨1, by decide, huncut 1 (by decide)⟩
  · have hMbare : ∀ e : Fin 2,
        (if e = 0 then spectralStabilizedElem (cutMeshMass_posDef e).isHermitian 1 1
         else cutMeshMass e).PosDef := fun e ↦ by
      by_cases hc : e = 0
      · simp only [hc, ↓reduceIte]
        exact spectralStabilizedElem_posDef (cutMeshMass_posDef e) 1 zero_le_one
      · simp only [hc, ↓reduceIte]
        exact cutMeshMass_posDef e
    refine ⟨hMbare, ?_⟩
    exact spectralStabilizedCutMesh_cond_bound cutMeshMap hcov (fun e ↦ e = 0)
      cutMeshMass_posDef (fun _ ↦ 1) hr0 hrm zero_lt_one hsep huncut

end SpectralStabilizationConstruction

/-! ### Section 2.2.4 & Section 3.1: Olovsson Spectrum, Uniform Mesh `κ(M)`, and Global Momentum -/

section OlovssonAndAssemblySupplements

private def hadamard8Int (i j : Fin 8) : ℤ :=
  (-1 : ℤ) ^ ((i.1 % 2) * (j.1 % 2) + ((i.1 / 2) % 2) * ((j.1 / 2) % 2) +
    ((i.1 / 4) % 2) * ((j.1 / 4) % 2))

private theorem hadamard8Int_sum_col (j : Fin 8) :
    ∑ i : Fin 8, hadamard8Int i j = if j = 0 then 8 else 0 := by
  decide +revert

private theorem hadamard8Int_orth (a b : Fin 8) :
    ∑ i : Fin 8, hadamard8Int i a * hadamard8Int i b = if a = b then 8 else 0 := by
  decide +revert

/-- Exact ascending eigenvalues of the scalar 8-node Olovsson scaling matrix `E_e`:
`λ₁(E_e) = 0` and `λ_k(E_e) = β m_e / 7` for `k = 2, …, 8` (`main.tex:567`). -/
theorem olovssonScaling8_eigenvalues {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ mₑ)
    (k : Fin (Fintype.card (Fin 8))) :
    (olovssonScaling8_posSemidef hβ hm).isHermitian.eigenvaluesInc k =
      if k.1 = 0 then 0 else β * mₑ / 7 := by
  let H : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of (fun i j ↦ (hadamard8Int i j : ℝ))
  let Q : Matrix (Fin 8) (Fin 8) ℝ := (1 / Real.sqrt 8) • H
  let d : Fin 8 → ℝ := fun j ↦ if j.1 = 0 then 0 else β * mₑ / 7
  have hsq : (1 / Real.sqrt 8) * (1 / Real.sqrt 8) = 1 / 8 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hHTH : Hᵀ * H = (8 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hcast : (∑ i : Fin 8, (hadamard8Int i a : ℝ) * (hadamard8Int i b : ℝ)) =
        ((∑ i : Fin 8, hadamard8Int i a * hadamard8Int i b : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hadamard8Int_orth]
    split_ifs <;> norm_num
  have hQTQ : Qᵀ * (1 : Matrix (Fin 8) (Fin 8) ℝ) * Q = 1 := by
    rw [Matrix.mul_one]
    simp only [Q, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hHTH]
    rw [← mul_assoc, hsq]
    ext a b
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have hH1H : Hᵀ * Matrix.vecMulVec (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ : Fin 8 ↦ (1 : ℝ)) * H =
      diagonal (fun j : Fin 8 ↦ if j.1 = 0 then (64 : ℝ) else 0) := by
    have hsum : ∀ j : Fin 8,
        (∑ i : Fin 8, (hadamard8Int i j : ℝ)) = if j = 0 then (8 : ℝ) else 0 := fun j ↦ by
      have hcast : (∑ i : Fin 8, (hadamard8Int i j : ℝ)) =
          ((∑ i : Fin 8, hadamard8Int i j : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, hadamard8Int_sum_col]; split_ifs <;> norm_num
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply,
      Matrix.vecMulVec_apply, mul_one, Matrix.diagonal_apply, ← Finset.mul_sum, hsum]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; norm_num
    · subst ha; have hab : (0 : Fin 8) ≠ b := Ne.symm hb; simp [hb, hab]
    · subst hb; simp [ha]
    · by_cases hab : a = b <;> simp [ha, hb, hab]
  have hQTEQ : Qᵀ * olovssonScaling8 β mₑ * Q = diagonal d := by
    rw [olovssonScaling8_def]
    simp only [Q, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      mul_left_comm (1 / Real.sqrt 8), hsq, hHTH, hH1H]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, d]
    by_cases hab : a = b
    · subst hab; by_cases ha : a.1 = 0 <;> simp only [ha, ↓reduceIte] <;> ring
    · simp [hab]
  have hd_mono : Monotone d := fun a b hab ↦ by
    have hnonneg : 0 ≤ β * mₑ / 7 := div_nonneg (mul_nonneg hβ hm) (by norm_num)
    simp only [d]; split_ifs with ha hb <;> [exact le_rfl; exact hnonneg; omega; exact le_rfl]
  rw [← genEigenvalues_one_right (olovssonScaling8_posSemidef hβ hm).isHermitian k]
  exact genEigenvalues_of_simultaneous_diag_mono (olovssonScaling8_posSemidef hβ hm).isHermitian
    Matrix.PosDef.one Q (Fintype.card_fin 8) hd_mono hQTEQ hQTQ k

/-- Gershgorin upper bound `λ_k(E_e) ≤ β m_e / 4` for the scalar Olovsson scaling matrix
(`main.tex:567`). -/
theorem olovssonScaling8_eigenvalues_le_quarter {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ mₑ)
    (k : Fin (Fintype.card (Fin 8))) :
    (olovssonScaling8_posSemidef hβ hm).isHermitian.eigenvaluesInc k ≤ β * mₑ / 4 := by
  rw [olovssonScaling8_eigenvalues hβ hm k]
  have hprod : 0 ≤ β * mₑ := mul_nonneg hβ hm
  split_ifs <;> linarith

private theorem eigenvaluesInc_smul_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (h : (c • (1 : Matrix ι ι ℝ)).IsHermitian) (k : Fin (Fintype.card ι)) :
    h.eigenvaluesInc k = c := by
  have hdiag : (diagonal (fun _ : Fin (Fintype.card ι) ↦ c)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (isSelfAdjoint_iff.mpr rfl)
  have heq : (c • (1 : Matrix ι ι ℝ)) =
      (diagonal (fun _ : Fin (Fintype.card ι) ↦ c)).reindex
        (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm := by
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply, Matrix.diagonal_apply]
  have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr heq h
    (hdiag.reindex (Fintype.equivFin ι).symm)) k
  rw [hcongr, Matrix.IsHermitian.eigenvaluesInc_reindex hdiag (Fintype.equivFin ι).symm k]
  exact Matrix.IsHermitian.eigenvaluesInc_diagonal monotone_const hdiag
    (Fin.cast (Fintype.card_congr (Fintype.equivFin ι).symm).symm k)

/-- Exact condition number `κ(M) = p_max` for a uniform mesh whose element lumped mass matrices
are all equal to `α I` (`α > 0`), provided at least one node has multiplicity `1` (`main.tex:628`).
-/
theorem uniform_lumped_mass_condNum {E ιₑ ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ιₑ] [DecidableEq ιₑ] [Nonempty ιₑ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → (ιₑ ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {α : ℝ} (hα : 0 < α) (hcorner : ∃ i₀ : ι, nodeMultiplicity φ i₀ = 1) :
    let hM := assembleMatrix_posDef φ (fun _ : E ↦ Matrix.PosDef.one.smul hα) hcov
    condNum hM = (maxNodeMultiplicity φ : ℝ) := by
  classical
  intro hM
  set k₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  set kₙ : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsingle0 : ∀ i : ι, (Pi.single i (1 : ℝ) : ι → ℝ) ≠ 0 := fun i h0 ↦ by
    have := congrFun h0 i; simp at this
  have hray_single : ∀ i : ι,
      rayleighQuotient (assembleMatrix φ (fun _ : E ↦ α • (1 : Matrix ιₑ ιₑ ℝ)))
        (Pi.single i (1 : ℝ)) = α * (nodeMultiplicity φ i : ℝ) := by
    intro i
    rw [rayleighQuotient_def, assembleMatrix_eq_globalExtract]
    have hblk : blockDiagElem (fun _ : E ↦ α • (1 : Matrix ιₑ ιₑ ℝ)) =
        α • (1 : Matrix (E × ιₑ) (E × ιₑ) ℝ) := by
      ext ⟨e₁, k₁⟩ ⟨e₂, k₂⟩
      simp only [blockDiagElem_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Prod.mk.injEq]
      by_cases he : e₁ = e₂ <;> by_cases hk : k₁ = k₂ <;> simp [he, hk]
    have hquad : ∀ x : ι → ℝ,
        x ⬝ᵥ ((globalExtract φ)ᵀ * blockDiagElem (fun _ : E ↦ α • (1 : Matrix ιₑ ιₑ ℝ)) *
          globalExtract φ) *ᵥ x = α * ∑ j : ι, (nodeMultiplicity φ j : ℝ) * (x j) ^ 2 := by
      intro x
      rw [hblk]
      calc x ⬝ᵥ ((globalExtract φ)ᵀ * (α • (1 : Matrix (E × ιₑ) (E × ιₑ) ℝ)) * globalExtract φ) *ᵥ x
          = α * (x ⬝ᵥ ((globalExtract φ)ᵀ * globalExtract φ) *ᵥ x) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mulVec,
                dotProduct_smul, smul_eq_mul]
        _ = α * ((globalExtract φ *ᵥ x) ⬝ᵥ (globalExtract φ *ᵥ x)) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
                dotProduct_comm x, ← Matrix.dotProduct_mulVec]
        _ = α * ∑ j : ι, (nodeMultiplicity φ j : ℝ) * (x j) ^ 2 := by
              rw [dotProduct_globalExtract_self]
    rw [hquad]
    have hnum : ∑ j : ι, (nodeMultiplicity φ j : ℝ) * ((Pi.single i (1 : ℝ) : ι → ℝ) j) ^ 2 =
        (nodeMultiplicity φ i : ℝ) := by
      rw [Finset.sum_eq_single i] <;> simp_all
    have hden : (Pi.single i (1 : ℝ) : ι → ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by
      simp only [dotProduct]; rw [Finset.sum_eq_single i] <;> simp_all
    rw [hnum, hden, div_one]
  have hmax_eq : hM.isHermitian.eigenvaluesInc kₙ = α * (maxNodeMultiplicity φ : ℝ) := by
    apply le_antisymm
    · have hle := conditioning_FEM_matrices_le_pmax_mul φ
        (fun _ : E ↦ (Matrix.PosDef.one.smul hα).posSemidef)
      rw [mul_comm α]
      exact le_trans hle (mul_le_mul_of_nonneg_left
        ((Finset.sup'_le_iff _ _).mpr fun _ _ ↦ le_of_eq (eigenvaluesInc_smul_one_eq α _ _))
        (Nat.cast_nonneg _))
    · obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (nodeMultiplicity φ)
      have hle := hM.isHermitian.rayleighQuotient_le_eigenvaluesInc_last (hsingle0 i₁)
      rw [hray_single i₁, ← hi₁, ← maxNodeMultiplicity_def] at hle
      exact hle
  have hmin_eq : hM.isHermitian.eigenvaluesInc k₀ = α := by
    apply le_antisymm
    · rcases hcorner with ⟨i₀, hi₀⟩
      have hle := hM.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient (hsingle0 i₀)
      rw [hray_single i₀, hi₀, Nat.cast_one, mul_one] at hle
      exact hle
    · have hle := conditioning_FEM_matrices_min_le φ hcov
        (fun _ : E ↦ (Matrix.PosDef.one.smul hα).posSemidef)
      exact le_trans
        ((Finset.le_inf'_iff _ _).mpr fun _ _ ↦ le_of_eq (eigenvaluesInc_smul_one_eq α _ _).symm)
        hle
  rw [condNum_def]
  change hM.isHermitian.eigenvaluesInc kₙ / hM.isHermitian.eigenvaluesInc k₀ = _
  rw [hmax_eq, hmin_eq, mul_div_cancel_left₀ _ (ne_of_gt hα)]

/-- Coincidence of the `cor: bounds_olovsson` and `eq: upper_cond_Ms` condition number bounds on a
uniform mesh (`me = fun _ ↦ m₀`, `m₀ > 0`) having a corner node of multiplicity `1`
(`main.tex:628`). -/
theorem olovsson_uniform_mesh_cond_bounds_coincide {E ι : Type*} [Fintype E] [Nonempty E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → ((Fin 3 × Fin 8) ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {m₀ β : ℝ} (hm₀ : 0 < m₀) (hβ : 0 ≤ β)
    (hcorner : ∃ i₀ : ι, nodeMultiplicity φ i₀ = 1) :
    let hM := assembleMatrix_posDef φ (fun _ : E ↦ olovssonMassElem_posDef hm₀) hcov
    let hMbar := assembleMatrix_posDef φ (fun _ : E ↦ olovssonScaledMassElem_posDef hβ hm₀) hcov
    condNum hMbar ≤ (1 + (8 / 7 : ℝ) * β) * condNum hM ∧
    (1 + (8 / 7 : ℝ) * β) * condNum hM =
      (maxNodeMultiplicity φ : ℝ) * (1 + (8 / 7 : ℝ) * β) *
        (Finset.univ.sup' Finset.univ_nonempty (fun _ : E ↦ m₀) /
          Finset.univ.inf' Finset.univ_nonempty (fun _ : E ↦ m₀)) := by
  intro hM hMbar
  have hratio := bounds_olovsson_cond φ hcov (fun _ : E ↦ hm₀) hβ
  have hMbar_le : condNum hMbar ≤ (1 + (8 / 7 : ℝ) * β) * condNum hM :=
    (div_le_iff₀ (condNum_pos hM)).mp hratio
  refine ⟨hMbar_le, ?_⟩
  have hα : 0 < m₀ / 8 := div_pos hm₀ (by norm_num)
  let hM' := assembleMatrix_posDef φ (fun _ : E ↦ Matrix.PosDef.one.smul hα) hcov
  have hMeq : assembleMatrix φ (fun _ : E ↦ olovssonMassElem m₀) =
      assembleMatrix φ (fun _ : E ↦ (m₀ / 8) • (1 : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ)) := by
    simp only [olovssonMassElem_eq_smul_one]
  have hcond_eq : condNum hM = condNum hM' := by
    rw [condNum_def, condNum_def]
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hMeq hM.isHermitian hM'.isHermitian
    rw [congrFun hcongr _, congrFun hcongr _]
  have hcond_M : condNum hM = (maxNodeMultiplicity φ : ℝ) := by
    rw [hcond_eq]
    exact uniform_lumped_mass_condNum φ hcov hα hcorner
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun _ : E ↦ m₀) = m₀ := by
    apply le_antisymm
    · exact (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun _ _ ↦ le_rfl
    · obtain ⟨e₀⟩ := ‹Nonempty E›
      exact Finset.le_sup' (fun _ : E ↦ m₀) (Finset.mem_univ e₀)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun _ : E ↦ m₀) = m₀ := by
    apply le_antisymm
    · obtain ⟨e₀⟩ := ‹Nonempty E›
      exact Finset.inf'_le (fun _ : E ↦ m₀) (Finset.mem_univ e₀)
    · exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun _ _ ↦ le_rfl
  rw [hcond_M, hsup, hinf, div_self (ne_of_gt hm₀), mul_one, mul_comm]

private theorem olovssonScalingElem_mulVec_ones (β mₑ : ℝ) :
    olovssonScalingElem β mₑ *ᵥ (fun _ : Fin 3 × Fin 8 ↦ (1 : ℝ)) = 0 := by
  ext ⟨a, i⟩
  simp only [Matrix.mulVec, dotProduct, olovssonScalingElem_def, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_one, Pi.zero_apply]
  rw [Finset.sum_eq_single a]
  · have hrow := congrFun (olovssonScaling8_mulVec_ones β mₑ) i
    simpa [Matrix.mulVec, dotProduct] using hrow
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Global conservation of linear momentum under Olovsson mass scaling: `M̄ 1 = M 1`
(`main.tex:776`). -/
theorem olovsson_assembled_mulVec_ones {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (φ : E → ((Fin 3 × Fin 8) ↪ ι)) (me : E → ℝ) (β : ℝ) :
    assembleMatrix φ (fun e ↦ olovssonScaledMassElem β (me e)) *ᵥ (fun _ : ι ↦ (1 : ℝ)) =
      assembleMatrix φ (fun e ↦ olovssonMassElem (me e)) *ᵥ (fun _ : ι ↦ (1 : ℝ)) := by
  rw [assembleMatrix_def, assembleMatrix_def, Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [olovssonScaledMassElem_def, Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
  have hzero : ((elemExtract (φ e))ᵀ * olovssonScalingElem β (me e) * elemExtract (φ e)) *ᵥ
      (fun _ : ι ↦ (1 : ℝ)) = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, elemExtract_mulVec]
    have hcomp : ((fun _ : ι ↦ (1 : ℝ)) ∘ φ e) = fun _ : Fin 3 × Fin 8 ↦ (1 : ℝ) := rfl
    rw [hcomp, olovssonScalingElem_mulVec_ones, Matrix.mulVec_zero]
  rw [hzero, add_zero]

/-- Invariance of the quadratic form on the normalized constant vector `x₁ = (1 / √n) 1` under
Olovsson mass scaling: `x₁ᵀ M̄ x₁ = x₁ᵀ M x₁` (`main.tex:776-783`). -/
theorem olovsson_assembled_quadForm_const {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (φ : E → ((Fin 3 × Fin 8) ↪ ι)) (me : E → ℝ) (β : ℝ) :
    (fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) ⬝ᵥ
        assembleMatrix φ (fun e ↦ olovssonScaledMassElem β (me e)) *ᵥ
          (fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) =
      (fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) ⬝ᵥ
        assembleMatrix φ (fun e ↦ olovssonMassElem (me e)) *ᵥ
          (fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) := by
  have hx : (fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) =
      (1 / Real.sqrt (Fintype.card ι)) • (fun _ : ι ↦ (1 : ℝ)) := by
    ext; simp
  rw [hx, Matrix.mulVec_smul, Matrix.mulVec_smul, olovsson_assembled_mulVec_ones]

/-- Exact value of the normalized constant-vector quadratic form `x₁ᵀ M̄ x₁ = (m₀ / 8) (24 N / n)`
for uniform element masses `m_e = m₀` (`main.tex:778-783`). -/
theorem olovsson_uniform_mesh_const_quadForm {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (φ : E → ((Fin 3 × Fin 8) ↪ ι)) (m₀ β : ℝ) :
    (fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) ⬝ᵥ
        assembleMatrix φ (fun _ : E ↦ olovssonScaledMassElem β m₀) *ᵥ
          (fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) =
      (m₀ / 8) * ((24 * (Fintype.card E : ℝ)) / (Fintype.card ι : ℝ)) := by
  rw [olovsson_assembled_quadForm_const, dotProduct_assembleMatrix_mulVec]
  have hn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hsq : (1 / Real.sqrt (Fintype.card ι)) * (1 / Real.sqrt (Fintype.card ι)) =
      1 / (Fintype.card ι : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hn]
  have helem : ∀ e : E,
      ((fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) ∘ φ e) ⬝ᵥ
        olovssonMassElem m₀ *ᵥ ((fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)) ∘ φ e) =
      (m₀ / 8) * (24 / (Fintype.card ι : ℝ)) := by
    intro e
    simp only [Function.comp_apply, dotProduct, Matrix.mulVec, olovssonMassElem_eq_smul_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hinner : ∀ x : Fin 3 × Fin 8,
        (∑ y : Fin 3 × Fin 8, (m₀ / 8 * if x = y then 1 else 0) *
          (1 / Real.sqrt (Fintype.card ι))) =
        (m₀ / 8) * (1 / Real.sqrt (Fintype.card ι)) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun x _ ↦
      congrArg ((1 / Real.sqrt (Fintype.card ι)) * ·) (hinner x)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Fin 3 × Fin 8) : ℝ) = 24 := by norm_num
    rw [hcard]
    calc 24 * ((1 / Real.sqrt (Fintype.card ι)) *
          (m₀ / 8 * (1 / Real.sqrt (Fintype.card ι))))
        = (m₀ / 8) * 24 *
            ((1 / Real.sqrt (Fintype.card ι)) * (1 / Real.sqrt (Fintype.card ι))) := by ring
      _ = (m₀ / 8) * (24 / (Fintype.card ι : ℝ)) := by rw [hsq]; ring
  simp_rw [helem, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Rayleigh-Ritz upper bound on the smallest eigenvalue of the assembled Olovsson mass matrix
using the normalized constant test vector `x₁ = (1 / √n) 1` (`main.tex:776-783`). -/
theorem olovsson_uniform_mesh_min_eig_le_const_rayleigh {E ι : Type*} [Fintype E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : E → ((Fin 3 × Fin 8) ↪ ι)) (hcov : ∀ i : ι, ∃ e k, φ e k = i)
    {m₀ β : ℝ} (hm₀ : 0 < m₀) (hβ : 0 ≤ β) :
    let hMbar := assembleMatrix_posDef φ (fun _ : E ↦ olovssonScaledMassElem_posDef hβ hm₀) hcov
    hMbar.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      (m₀ / 8) * ((24 * (Fintype.card E : ℝ)) / (Fintype.card ι : ℝ)) := by
  intro hMbar
  let x₁ : ι → ℝ := fun _ : ι ↦ 1 / Real.sqrt (Fintype.card ι)
  have hx₁_norm : x₁ ⬝ᵥ x₁ = 1 := by
    have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [dotProduct, x₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hn),
      mul_one_div_cancel (ne_of_gt hn)]
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    have hdot : x₁ ⬝ᵥ x₁ = 0 := by rw [h0, dotProduct_zero]
    linarith
  have hray : rayleighQuotient (assembleMatrix φ (fun _ : E ↦ olovssonScaledMassElem β m₀)) x₁ =
      (m₀ / 8) * ((24 * (Fintype.card E : ℝ)) / (Fintype.card ι : ℝ)) := by
    rw [rayleighQuotient_def, hx₁_norm, div_one]
    exact olovsson_uniform_mesh_const_quadForm φ m₀ β
  rw [← hray]
  exact hMbar.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hx₁_ne

/-- Generalized low-frequency projector scaling matrix `E_e = (β m_e / 7) (I_8 - U Uᵀ)`
(`eq: projector_gen`, `main.tex:638-641`). -/
def projectorGenScaling8 {r : ℕ} (β mₑ : ℝ) (U : Matrix (Fin 8) (Fin r) ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  (β * mₑ / 7) • ((1 : Matrix (Fin 8) (Fin 8) ℝ) - U * Uᵀ)

theorem projectorGenScaling8_def {r : ℕ} (β mₑ : ℝ) (U : Matrix (Fin 8) (Fin r) ℝ) :
    projectorGenScaling8 β mₑ U = (β * mₑ / 7) • ((1 : Matrix (Fin 8) (Fin 8) ℝ) - U * Uᵀ) := by
  rfl

/-- Symmetry (`IsHermitian`) of `projectorGenScaling8`. -/
theorem projectorGenScaling8_isHermitian {r : ℕ} (β mₑ : ℝ) (U : Matrix (Fin 8) (Fin r) ℝ) :
    (projectorGenScaling8 β mₑ U).IsHermitian := by
  rw [projectorGenScaling8_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- For a matrix `U ∈ ℝ^{8 × r}` with orthonormal columns (`Uᵀ U = I_r`), the generalized
projector scaling matrix `(β m_e / 7) (I_8 - U Uᵀ)` annihilates every column of `U`. -/
theorem projectorGenScaling8_mul_basis {r : ℕ} (β mₑ : ℝ) {U : Matrix (Fin 8) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) :
    projectorGenScaling8 β mₑ U * U = 0 := by
  rw [projectorGenScaling8_def, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    hU, Matrix.mul_one, sub_self, smul_zero]

/-- Positive semidefiniteness of `projectorGenScaling8` when `Uᵀ U = I_r`, `β ≥ 0`, and `m_e ≥ 0`.
-/
theorem projectorGenScaling8_posSemidef {r : ℕ} {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ mₑ)
    {U : Matrix (Fin 8) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    (projectorGenScaling8 β mₑ U).PosSemidef := by
  have hidem : ((1 : Matrix (Fin 8) (Fin 8) ℝ) - U * Uᵀ) *
      ((1 : Matrix (Fin 8) (Fin 8) ℝ) - U * Uᵀ) = (1 : Matrix (Fin 8) (Fin 8) ℝ) - U * Uᵀ := by
    calc ((1 : Matrix (Fin 8) (Fin 8) ℝ) - U * Uᵀ) * ((1 : Matrix (Fin 8) (Fin 8) ℝ) - U * Uᵀ)
        = 1 - U * Uᵀ - U * Uᵀ + U * (Uᵀ * U) * Uᵀ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]; abel
      _ = 1 - U * Uᵀ := by rw [hU, Matrix.mul_one]; abel
  have hsym : ((1 : Matrix (Fin 8) (Fin 8) ℝ) - U * Uᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hproj_psd : ((1 : Matrix (Fin 8) (Fin 8) ℝ) - U * Uᵀ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsym, fun x ↦ ?_⟩
    set P : Matrix (Fin 8) (Fin 8) ℝ := 1 - U * Uᵀ
    have hPsym : Pᵀ = P := by simpa [Matrix.IsHermitian] using hsym
    have hquad : x ⬝ᵥ P *ᵥ x = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
      calc x ⬝ᵥ P *ᵥ x
          = x ⬝ᵥ (P * P) *ᵥ x := by rw [hidem]
        _ = x ⬝ᵥ (Pᵀ * P) *ᵥ x := by rw [hPsym]
        _ = (x ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ x) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
        _ = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [Matrix.vecMul_transpose]
    simp only [star_trivial]
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [projectorGenScaling8_def]
  exact hproj_psd.smul (div_nonneg (mul_nonneg hβ hm) (by norm_num))

/-- Reciprocal Rayleigh quotient eigenvalue transformation for a common eigenvector:
if `(λ, u)` is an eigenpair of `(K, M)` and `(μ, u)` is an eigenpair of `(M̄, M)` with
`M, M̄ ∈ 𝒮_n⁺`, then `μ = Q(u) > 0` and `(λ / Q(u), u)` is an eigenpair of `(K, M̄)`
(`main.tex:702, 706`). -/
theorem common_eigenvector_inverse_rayleigh {ι : Type*} [Fintype ι]
    {K M Mbar : Matrix ι ι ℝ} (hM : M.PosDef) (hMbar : Mbar.PosDef)
    {lam μ : ℝ} {u : ι → ℝ}
    (hKM : IsGenEigenpair K M lam u) (hMbarM : IsGenEigenpair Mbar M μ u) :
    μ = genRayleighQuotient Mbar M u ∧
      0 < genRayleighQuotient Mbar M u ∧
      IsGenEigenpair K Mbar (lam / genRayleighQuotient Mbar M u) u := by
  rw [isGenEigenpair_iff] at hKM hMbarM
  have hMu : 0 < u ⬝ᵥ M *ᵥ u := by simpa using hM.dotProduct_mulVec_pos hKM.1
  have hMbaru : 0 < u ⬝ᵥ Mbar *ᵥ u := by simpa using hMbar.dotProduct_mulVec_pos hMbarM.1
  have hQ : genRayleighQuotient Mbar M u = μ := by
    rw [genRayleighQuotient_def, hMbarM.2, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ (ne_of_gt hMu)]
  have hQ_pos : 0 < genRayleighQuotient Mbar M u := by
    rw [genRayleighQuotient_def]
    exact div_pos hMbaru hMu
  refine ⟨hQ.symm, hQ_pos, ?_⟩
  rw [isGenEigenpair_iff]
  refine ⟨hKM.1, ?_⟩
  rw [hQ, hKM.2, hMbarM.2, smul_smul, div_mul_cancel₀ _ (by rw [← hQ]; exact ne_of_gt hQ_pos)]

private theorem olovssonScalingElem_mulVec_of_orth (β mₑ : ℝ) {u : Fin 3 × Fin 8 → ℝ}
    (horth : ∀ d : Fin 3, ∑ i : Fin 8, u (d, i) = 0) :
    olovssonScalingElem β mₑ *ᵥ u = ((8 / 7 : ℝ) * β) • (olovssonMassElem mₑ *ᵥ u) := by
  ext ⟨d, i⟩
  simp only [Matrix.mulVec, dotProduct, olovssonScalingElem_def, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, olovssonMassElem_def, olovssonMass8_apply,
    olovssonScaling8_entry, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single d, Finset.sum_eq_single d]
  · simp only [↓reduceIte, one_mul]
    have hterm : ∀ j : Fin 8,
        (if i = j then 7 * (β * mₑ / 56) else -(β * mₑ / 56)) * u (d, j) =
        (if i = j then 8 * (β * mₑ / 56) * u (d, i) else 0) - (β * mₑ / 56) * u (d, j) := by
      intro j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, horth d, mul_zero, sub_zero]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro d' _ hd'; simp [Ne.symm hd']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro d' _ hd'; simp [Ne.symm hd']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Element-level mode transformation for Olovsson et al. (`main.tex:700-703`):
any eigenmode `u` of `(K_e, M_e)` orthogonal to the three rigid-body translation modes
(`∑ i, u (d, i) = 0` for `d = 0, 1, 2`) is an eigenvector of `(M̄_e, M_e)` with eigenvalue
`Q_e(u) = 1 + (8 / 7) β`, so `(λ / (1 + (8 / 7) β), u)` is a generalized eigenpair of
`(K_e, M̄_e)`. -/
theorem olovsson_rigid_body_orth_scaled_eigenpair {β mₑ lam : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ)
    {Ke : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ} {u : Fin 3 × Fin 8 → ℝ}
    (heig : IsGenEigenpair Ke (olovssonMassElem mₑ) lam u)
    (horth : ∀ d : Fin 3, ∑ i : Fin 8, u (d, i) = 0) :
    IsGenEigenpair (olovssonScaledMassElem β mₑ) (olovssonMassElem mₑ) (1 + (8 / 7 : ℝ) * β) u ∧
      genRayleighQuotient (olovssonScaledMassElem β mₑ) (olovssonMassElem mₑ) u =
        1 + (8 / 7 : ℝ) * β ∧
      IsGenEigenpair Ke (olovssonScaledMassElem β mₑ) (lam / (1 + (8 / 7 : ℝ) * β)) u := by
  have hu0 : u ≠ 0 := ((isGenEigenpair_iff _ _ _ _).mp heig).1
  have hEu := olovssonScalingElem_mulVec_of_orth β mₑ horth
  have hMbar_eig : IsGenEigenpair (olovssonScaledMassElem β mₑ) (olovssonMassElem mₑ)
      (1 + (8 / 7 : ℝ) * β) u := by
    rw [isGenEigenpair_iff]
    refine ⟨hu0, ?_⟩
    rw [olovssonScaledMassElem_def, Matrix.add_mulVec, hEu, add_smul, one_smul]
  have hrec := common_eigenvector_inverse_rayleigh
    (olovssonMassElem_posDef hm) (olovssonScaledMassElem_posDef hβ hm) heig hMbar_eig
  rcases hrec with ⟨hQ, _, hKMbar⟩
  rw [← hQ] at hKMbar
  exact ⟨hMbar_eig, hQ.symm, hKMbar⟩

/-- Single-element critical time step ratio for the method of Olovsson et al. when `K_e ∈ 𝒮_{24}`,
`K_e ≠ 0`, and `K_e` annihilates the three rigid-body translation modes (`main.tex:574`):
`Δt̄_{c,e} / Δt_{c,e} = √(1 + (8 / 7) β)`. -/
theorem olovsson_elem_criticalTimeStep_ratio {β mₑ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ)
    {Ke : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ} (hKe : Ke.PosSemidef) (hKe_ne : Ke ≠ 0)
    (hrigid : ∀ d : Fin 3, Ke *ᵥ (fun p : Fin 3 × Fin 8 ↦ if p.1 = d then (1 : ℝ) else 0) = 0) :
    criticalTimeStep hKe.isHermitian (olovssonScaledMassElem_posDef hβ hm) /
      criticalTimeStep hKe.isHermitian (olovssonMassElem_posDef hm) =
      Real.sqrt (1 + (8 / 7 : ℝ) * β) := by
  set hM := olovssonMassElem_posDef hm
  set hMbar := olovssonScaledMassElem_posDef hβ hm
  set kmax : Fin (Fintype.card (Fin 3 × Fin 8)) :=
    ⟨Fintype.card (Fin 3 × Fin 8) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMax := genEigenvalues hKe.isHermitian hM kmax
  set lamMaxBar := genEigenvalues hKe.isHermitian hMbar kmax
  let c := 1 + (8 / 7 : ℝ) * β
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hKesym : Keᵀ = Ke := by simpa [Matrix.IsHermitian] using hKe.isHermitian.eq
  have hlam_pos : 0 < lamMax := by
    by_contra hle
    push Not at hle
    have hquad0 : ∀ z : Fin 3 × Fin 8 → ℝ, z ⬝ᵥ Ke *ᵥ z = 0 := fun z ↦ by
      by_cases hz : z = 0
      · subst hz; simp
      · have hq := genRayleighQuotient_le_genEigenvalues_last hKe.isHermitian hM hz
        have hle0 : genRayleighQuotient Ke (olovssonMassElem mₑ) z ≤ 0 := le_trans hq hle
        rw [genRayleighQuotient_def] at hle0
        have hden : 0 < z ⬝ᵥ olovssonMassElem mₑ *ᵥ z := by
          simpa using hM.dotProduct_mulVec_pos hz
        have hnum_le : z ⬝ᵥ Ke *ᵥ z ≤ 0 := by
          have := (div_le_iff₀ hden).mp hle0
          linarith
        have hnum_ge : 0 ≤ z ⬝ᵥ Ke *ᵥ z := by
          simpa using hKe.dotProduct_mulVec_nonneg z
        linarith
    have hbilin : ∀ x y : Fin 3 × Fin 8 → ℝ, x ⬝ᵥ Ke *ᵥ y = 0 := fun x y ↦ by
      have hxy := hquad0 (x + y)
      have hx := hquad0 x
      have hy := hquad0 y
      have hsym_xy : y ⬝ᵥ Ke *ᵥ x = x ⬝ᵥ Ke *ᵥ y := by
        calc y ⬝ᵥ Ke *ᵥ x = (Ke *ᵥ x) ⬝ᵥ y := dotProduct_comm _ _
          _ = (Keᵀ *ᵥ x) ⬝ᵥ y := by rw [hKesym]
          _ = (x ᵥ* Ke) ⬝ᵥ y := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
          _ = x ⬝ᵥ Ke *ᵥ y := (Matrix.dotProduct_mulVec x Ke y).symm
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hx, hy, hsym_xy]
        at hxy
      linarith
    apply hKe_ne
    ext i j
    have h := hbilin (Pi.single i 1) (Pi.single j 1)
    have hsingle : (Pi.single i (1 : ℝ) : Fin 3 × Fin 8 → ℝ) ⬝ᵥ
        Ke *ᵥ Pi.single j (1 : ℝ) = Ke i j := by
      simp only [dotProduct, Matrix.mulVec]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, one_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hk; exact absurd (Finset.mem_univ _) hk
      · intro k _ hk; simp [hk]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    rwa [hsingle] at h
  have hlo : lamMax / c ≤ lamMaxBar := by
    have h1 := (eig_bounds_first hKe hM hMbar kmax).2
    rw [olovsson_elem24_max_eig hβ hm] at h1
    exact (div_le_iff₀ hc_pos).mpr h1
  have hhi : lamMaxBar ≤ lamMax / c := by
    refine genEigenvalues_last_le_of_forall_le hKe.isHermitian hMbar fun x hx0 ↦ ?_
    let x₀ : Fin 3 × Fin 8 → ℝ := fun p ↦ (∑ j : Fin 8, x (p.1, j)) / 8
    let x₁ : Fin 3 × Fin 8 → ℝ := fun p ↦ x p - x₀ p
    have hx_split : x = x₀ + x₁ := by ext p; simp [x₁]
    have horth : ∀ d : Fin 3, ∑ i : Fin 8, x₁ (d, i) = 0 := fun d ↦ by
      simp only [x₁, x₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have hx₀_eq : x₀ = ∑ d : Fin 3, ((∑ j : Fin 8, x (d, j)) / 8) •
        (fun p : Fin 3 × Fin 8 ↦ if p.1 = d then (1 : ℝ) else 0) := by
      ext ⟨a, i⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x₀]
      rw [Finset.sum_eq_single a]
      · simp
      · intro d _ hd; simp [Ne.symm hd]
      · intro hd; exact absurd (Finset.mem_univ _) hd
    have hKx₀ : Ke *ᵥ x₀ = 0 := by
      rw [hx₀_eq]
      change Matrix.mulVecLin Ke _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      change Ke *ᵥ _ = 0
      rw [Matrix.mulVec_smul, hrigid d, smul_zero]
    have hKquad : x ⬝ᵥ Ke *ᵥ x = x₁ ⬝ᵥ Ke *ᵥ x₁ := by
      have h1 : x₁ ⬝ᵥ Ke *ᵥ x₀ = 0 := by rw [hKx₀, dotProduct_zero]
      have h2 : x₀ ⬝ᵥ Ke *ᵥ x₁ = 0 := by
        calc x₀ ⬝ᵥ Ke *ᵥ x₁ = (x₀ ᵥ* Ke) ⬝ᵥ x₁ := Matrix.dotProduct_mulVec x₀ Ke x₁
          _ = (Keᵀ *ᵥ x₀) ⬝ᵥ x₁ := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
          _ = (Ke *ᵥ x₀) ⬝ᵥ x₁ := by rw [hKesym]
          _ = 0 := by rw [hKx₀, zero_dotProduct]
      have h3 : x₀ ⬝ᵥ Ke *ᵥ x₀ = 0 := by rw [hKx₀, dotProduct_zero]
      rw [hx_split, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        h1, h2, h3, zero_add, zero_add, zero_add]
    have hEx₀ : olovssonScalingElem β mₑ *ᵥ x₀ = 0 := by
      ext ⟨a, i⟩
      simp only [Matrix.mulVec, dotProduct, olovssonScalingElem_def, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type, Pi.zero_apply, x₀]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, one_mul]
        have hrow := congrFun (olovssonScaling8_mulVec_ones β mₑ) i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one] at hrow
        calc ∑ j : Fin 8, olovssonScaling8 β mₑ i j * ((∑ j' : Fin 8, x (a, j')) / 8)
            = (∑ j : Fin 8, olovssonScaling8 β mₑ i j) * ((∑ j' : Fin 8, x (a, j')) / 8) := by
                rw [← Finset.sum_mul]
          _ = 0 := by rw [hrow, zero_mul]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    have hEx₁ : olovssonScalingElem β mₑ *ᵥ x₁ = ((8 / 7 : ℝ) * β) • (olovssonMassElem mₑ *ᵥ x₁) :=
      olovssonScalingElem_mulVec_of_orth β mₑ horth
    have hx₀₁_dot : x₀ ⬝ᵥ x₁ = 0 := by
      simp only [dotProduct, Fintype.sum_prod_type, x₀]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [← Finset.mul_sum, horth d, mul_zero]
    have hx₀M₁ : x₀ ⬝ᵥ olovssonMassElem mₑ *ᵥ x₁ = 0 := by
      rw [olovssonMassElem_eq_smul_one, Matrix.smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, hx₀₁_dot, mul_zero]
    have hx₁M₀ : x₁ ⬝ᵥ olovssonMassElem mₑ *ᵥ x₀ = 0 := by
      rw [olovssonMassElem_eq_smul_one, Matrix.smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, dotProduct_comm, hx₀₁_dot, mul_zero]
    have hMbar_quad : c * (x₁ ⬝ᵥ olovssonMassElem mₑ *ᵥ x₁) ≤
        x ⬝ᵥ olovssonScaledMassElem β mₑ *ᵥ x := by
      have hdecomp : x ⬝ᵥ olovssonScaledMassElem β mₑ *ᵥ x =
          x₀ ⬝ᵥ olovssonMassElem mₑ *ᵥ x₀ + c * (x₁ ⬝ᵥ olovssonMassElem mₑ *ᵥ x₁) := by
        have h1 : olovssonMassElem mₑ *ᵥ x₁ + ((8 / 7 : ℝ) * β) • (olovssonMassElem mₑ *ᵥ x₁) =
            c • (olovssonMassElem mₑ *ᵥ x₁) := by
          dsimp only [c]
          rw [add_smul, one_smul]
        have hvec : olovssonScaledMassElem β mₑ *ᵥ x =
            olovssonMassElem mₑ *ᵥ x₀ + c • (olovssonMassElem mₑ *ᵥ x₁) := by
          rw [hx_split, olovssonScaledMassElem_def, Matrix.add_mulVec, Matrix.mulVec_add,
            Matrix.mulVec_add, hEx₀, hEx₁, zero_add, add_assoc, h1]
        rw [hvec, hx_split, add_dotProduct, dotProduct_add, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx₀M₁, hx₁M₀]
        ring
      rw [hdecomp]
      have hx₀_nonneg : 0 ≤ x₀ ⬝ᵥ olovssonMassElem mₑ *ᵥ x₀ := by
        simpa using hM.posSemidef.dotProduct_mulVec_nonneg x₀
      linarith
    have hKx₁_le : x₁ ⬝ᵥ Ke *ᵥ x₁ ≤ lamMax * (x₁ ⬝ᵥ olovssonMassElem mₑ *ᵥ x₁) := by
      by_cases hx₁ : x₁ = 0
      · rw [hx₁, Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, mul_zero]
      · have hq := genRayleighQuotient_le_genEigenvalues_last hKe.isHermitian hM hx₁
        rw [genRayleighQuotient_def] at hq
        have hden : 0 < x₁ ⬝ᵥ olovssonMassElem mₑ *ᵥ x₁ := by
          simpa using hM.dotProduct_mulVec_pos hx₁
        exact (div_le_iff₀ hden).mp hq
    have hden_bar : 0 < x ⬝ᵥ olovssonScaledMassElem β mₑ *ᵥ x := by
      simpa using hMbar.dotProduct_mulVec_pos hx0
    rw [genRayleighQuotient_def, div_le_div_iff₀ hden_bar hc_pos]
    calc (x ⬝ᵥ Ke *ᵥ x) * c
        = c * (x₁ ⬝ᵥ Ke *ᵥ x₁) := by rw [hKquad, mul_comm]
      _ ≤ c * (lamMax * (x₁ ⬝ᵥ olovssonMassElem mₑ *ᵥ x₁)) :=
          mul_le_mul_of_nonneg_left hKx₁_le (le_of_lt hc_pos)
      _ = lamMax * (c * (x₁ ⬝ᵥ olovssonMassElem mₑ *ᵥ x₁)) := by ring
      _ ≤ lamMax * (x ⬝ᵥ olovssonScaledMassElem β mₑ *ᵥ x) :=
          mul_le_mul_of_nonneg_left hMbar_quad (le_of_lt hlam_pos)
  have hbar_eq : lamMaxBar = lamMax / c := le_antisymm hhi hlo
  have hbar_pos : 0 < lamMaxBar := by rw [hbar_eq]; exact div_pos hlam_pos hc_pos
  rw [criticalTimeStep_def, criticalTimeStep_def, eigenfreq_def, eigenfreq_def]
  change (2 / Real.sqrt lamMaxBar) / (2 / Real.sqrt lamMax) = Real.sqrt c
  have hsq1 : Real.sqrt lamMax ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam_pos)
  have hsq2 : Real.sqrt lamMaxBar ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hbar_pos)
  have hfrac : (2 / Real.sqrt lamMaxBar) / (2 / Real.sqrt lamMax) =
      Real.sqrt lamMax / Real.sqrt lamMaxBar := by field_simp [hsq1, hsq2]
  rw [hfrac, ← Real.sqrt_div (le_of_lt hlam_pos), hbar_eq,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ (ne_of_gt hlam_pos)]

/-- Concrete non-degenerate stiffness matrix witness `(I_3 ⊗ (I_8 - (1 / 8) 1 1ᵀ))` satisfying
the hypotheses and critical time step ratio identity of `olovsson_elem_criticalTimeStep_ratio`. -/
theorem olovsson_elem_criticalTimeStep_witness :
    ∃ (Ke : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ),
      Ke.PosSemidef ∧ Ke ≠ 0 ∧
      (∀ d : Fin 3, Ke *ᵥ (fun p : Fin 3 × Fin 8 ↦ if p.1 = d then (1 : ℝ) else 0) = 0) ∧
      ∃ (β mₑ : ℝ) (hβ : 0 ≤ β) (hm : 0 < mₑ) (hKe : Ke.PosSemidef),
        0 < β ∧
        criticalTimeStep hKe.isHermitian (olovssonScaledMassElem_posDef hβ hm) /
          criticalTimeStep hKe.isHermitian (olovssonMassElem_posDef hm) =
          Real.sqrt (1 + (8 / 7 : ℝ) * β) := by
  let Ke : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℝ :=
    (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ
      ((1 : Matrix (Fin 8) (Fin 8) ℝ) -
        (1 / 8 : ℝ) • Matrix.vecMulVec (fun _ : Fin 8 ↦ (1 : ℝ)) (fun _ : Fin 8 ↦ (1 : ℝ)))
  have hKe_eq : Ke = olovssonScalingElem 7 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Ke, olovssonScalingElem_def, Matrix.kroneckerMap_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one,
      olovssonScaling8_entry]
    by_cases hab : a = b
    · subst hab
      by_cases hij : i = j <;> simp [hij] <;> norm_num
    · simp [hab]
  have hKe_psd : Ke.PosSemidef := by
    rw [hKe_eq]
    exact olovssonScalingElem_posSemidef (by norm_num) (by norm_num)
  have hKe_ne : Ke ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp only [Ke, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, ↓reduceIte,
      smul_eq_mul, mul_one] at h00
    norm_num at h00
  have hrigid : ∀ d : Fin 3,
      Ke *ᵥ (fun p : Fin 3 × Fin 8 ↦ if p.1 = d then (1 : ℝ) else 0) = 0 := by
    intro d
    rw [hKe_eq]
    ext ⟨a, i⟩
    simp only [Matrix.mulVec, dotProduct, olovssonScalingElem_def, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Pi.zero_apply]
    by_cases ha : a = d
    · subst ha
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, one_mul, mul_one]
        have hrow := congrFun (olovssonScaling8_mulVec_ones 7 1) i
        simpa [Matrix.mulVec, dotProduct] using hrow
      · intro b _ hb; simp [Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb : b = d
      · subst hb; simp [ha]
      · simp [hb]
  refine ⟨Ke, hKe_psd, hKe_ne, hrigid, 1, 8, zero_le_one, by norm_num, hKe_psd, zero_lt_one, ?_⟩
  exact olovsson_elem_criticalTimeStep_ratio zero_le_one (by norm_num : (0 : ℝ) < 8)
    hKe_psd hKe_ne hrigid

/-- Conservation of linear momentum for the scalar Hoffmann scaling matrix `E_e`:
the all-ones vector lies in `ker(E_e)`. -/
theorem hoffmannScaling8_mulVec_ones (β mₑ : ℝ) :
    hoffmannScaling8 β mₑ *ᵥ (fun _ : Fin 2 × Fin 4 ↦ (1 : ℝ)) = 0 := by
  ext ⟨a, i⟩
  simp only [Matrix.mulVec, dotProduct, hoffmannScaling8_def, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, hoffmannA_apply, hoffmannG_apply, Fintype.sum_prod_type,
    mul_one, Pi.zero_apply, smul_eq_mul]
  fin_cases a <;> fin_cases i <;> simp [Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

private theorem hoffmannScalingElem_mulVec_ones (β mₑ : ℝ) :
    hoffmannScalingElem β mₑ *ᵥ (fun _ : Fin 3 × (Fin 2 × Fin 4) ↦ (1 : ℝ)) = 0 := by
  ext ⟨a, p⟩
  simp only [Matrix.mulVec, dotProduct, hoffmannScalingElem_def, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_one, Pi.zero_apply]
  rw [Finset.sum_eq_single a]
  · have hrow := congrFun (hoffmannScaling8_mulVec_ones β mₑ) p
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using hrow
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Global conservation of linear momentum under Hoffmann mass scaling: `M̄ 1 = M 1`. -/
theorem hoffmann_assembled_mulVec_ones {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    (φ : E → ((Fin 3 × (Fin 2 × Fin 4)) ↪ ι)) (me : E → ℝ) (β : ℝ) :
    assembleMatrix φ (fun e ↦ hoffmannScaledMassElem β (me e)) *ᵥ (fun _ : ι ↦ (1 : ℝ)) =
      assembleMatrix φ (fun e ↦ hoffmannMassElem (me e)) *ᵥ (fun _ : ι ↦ (1 : ℝ)) := by
  rw [assembleMatrix_def, assembleMatrix_def, Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hoffmannScaledMassElem_def, Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
  have hzero : ((elemExtract (φ e))ᵀ * hoffmannScalingElem β (me e) * elemExtract (φ e)) *ᵥ
      (fun _ : ι ↦ (1 : ℝ)) = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, elemExtract_mulVec]
    have hcomp : ((fun _ : ι ↦ (1 : ℝ)) ∘ φ e) =
        fun _ : Fin 3 × (Fin 2 × Fin 4) ↦ (1 : ℝ) := rfl
    rw [hcomp, hoffmannScalingElem_mulVec_ones, Matrix.mulVec_zero]
  rw [hzero, add_zero]

/-- For any generalized eigenpair `(μ, u)` of `(M̄_e, M_e)` under Hoffmann mass scaling, the
generalized Rayleigh quotient `Q_e(u)` equals `μ` and belongs to `{1, 1 + β/2, 1 + 3β/2, 1 + 9β/2}`
(`main.tex:704-708`). -/
theorem hoffmann_rayleigh_mem_element_eig {β mₑ μ : ℝ} (hβ : 0 ≤ β) (hm : 0 < mₑ)
    {u : Fin 3 × (Fin 2 × Fin 4) → ℝ}
    (heig : IsGenEigenpair (hoffmannScaledMassElem β mₑ) (hoffmannMassElem mₑ) μ u) :
    genRayleighQuotient (hoffmannScaledMassElem β mₑ) (hoffmannMassElem mₑ) u = μ ∧
      μ ∈ ({1, 1 + β / 2, 1 + 3 * β / 2, 1 + 9 * β / 2} : Set ℝ) := by
  obtain ⟨hu0, hueq⟩ := (isGenEigenpair_iff _ _ _ _).mp heig
  have hden : 0 < u ⬝ᵥ hoffmannMassElem mₑ *ᵥ u := by
    simpa using (hoffmannMassElem_posDef hm).dotProduct_mulVec_pos hu0
  have hQ : genRayleighQuotient (hoffmannScaledMassElem β mₑ) (hoffmannMassElem mₑ) u = μ := by
    rw [genRayleighQuotient_def, hueq, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ (ne_of_gt hden)]
  refine ⟨hQ, ?_⟩
  have hmem : μ ∈ genSpectrum (hoffmannScaledMassElem β mₑ) (hoffmannMassElem mₑ) :=
    mem_genSpectrum_iff.mpr ⟨u, heig⟩
  rw [hoffmannScaledMassElem_eq_kronecker, hoffmannMassElem_def,
    genSpectrum_kronecker_one_left,
    genSpectrum_eq_range_genEigenvalues (hoffmannScaledMass8_posDef hβ hm).isHermitian
      (hoffmannMass8_posDef hm)] at hmem
  rcases hmem with ⟨k, rfl⟩
  rw [hoffmann_element_eig hβ hm k]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs <;> simp

end OlovssonAndAssemblySupplements

end Papers.arxiv_2410_23816

end
