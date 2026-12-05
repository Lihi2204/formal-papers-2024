module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. I. Krivoruchenko, "Eigenvectors in terms
   of reduced complements of minor determinants", arXiv:2406.16340 (v1),
   https://arxiv.org/abs/2406.16340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2406_16340.DegenerateSpectrum
public import Papers.arxiv_2406_16340.TraceIdentities
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dirac.ThreeOne
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Polynomial

/-!
# Free Dirac Equation with Twofold Spin Degeneracy (Section 4.4, Example 3)

This module formalizes Section 4.4, Example 3 (L1099–1178) of M. I. Krivoruchenko,
*Eigenvectors in terms of reduced complements of minor determinants* (`arXiv:2406.16340v1`):
the free Dirac Hamiltonian $\mathbf{H} = \boldsymbol{\alpha}\cdot\mathbf{p} + \beta m$ in the
standard Dirac–Pauli representation (and its explicit unitary equivalence to `TauCeti.diracGamma`),
its characteristic matrix $\mathbf{C}(\lambda) = \gamma_0(\hat{p} - m)$, powers
$\mathbf{C}^l(\lambda_{\mathfrak{a}}) =
2^{l-1}\lambda_{\mathfrak{a}}^{l-1}\mathbf{C}(\lambda_{\mathfrak{a}})$,
traces $\mathrm{Tr}[\mathbf{C}^l(\lambda_{\mathfrak{a}})] = 2^{l+1}\lambda_{\mathfrak{a}}^l$,
the reduced order-one complement $\psi(2, \lambda_{\mathfrak{a}}) =
2\lambda_{\mathfrak{a}}(\hat{p} + m)\gamma_0$ via Theorem 4 / Corollary 2, the determinant
$(\lambda^2 - E_{\mathbf{p}}^2)^2$, resolvent $\mathbf{C}^{-1}(\lambda)$, vanishing of the
adjugate $\psi(1, \lambda_{\mathfrak{a}}) = 0$, the energy projection operator
$\Pi_{\mathbf{p}} = \frac{\hat{p} + m}{2m}$, positive- and negative-energy spinors
$u(\mathbf{p}, s)$ and $v(\mathbf{p}, s)$ with exact Dirac normalization $\bar{u}u = -\bar{v}v = 1$,
charge conjugation, and the counterexample for Formalization note 4.

## Main declarations

* `diracGammaStd`, `diracWeylToStdUnitary`, `diracWeylToStdUnitary_conj_diracGamma`:
  standard Dirac–Pauli $\gamma$-matrices and unitary equivalence to `TauCeti.diracGamma`.
* `diracAlpha`, `diracEnergy`, `diracHam`, `diracSlash`: Dirac Hamiltonian $\mathbf{H}$ and
  Feynman slash $\hat{p} = p_\mu \gamma^\mu$.
* `diracHam_charpoly`, `det_charMat_diracHam`, `algMult_diracHam_eig`, `rank_charMat_diracHam_eig`:
  characteristic polynomial $(\lambda^2 - E_{\mathbf{p}}^2)^2$, twofold eigenvalue degeneracy
  $s = 2$, and rank $\mathrm{rank}(\mathbf{C}(\lambda_{\mathfrak{a}})) = 2$.
* `charMat_diracHam_eig_pow_succ`, `trace_charMat_diracHam_eig_pow_succ`, `psiMat_diracHam_two`:
  power, trace, and reduced order-one complement identities (L1115–1128).
* `charMat_diracHam_inv`, `psiMat_diracHam_one_eq_zero`: resolvent and vanishing limit of
  $\mathbf{C}^{-1}(\lambda)\det\mathbf{C}(\lambda)$ (L1134–1144).
* `diracProj`, `diracNormFactor`, `diracSpinorU`, `diracSpinorV`, `diracChargeConjMatrix`:
  projection operator, boosted spinors, sharp normalization $\bar{u}u = -\bar{v}v = 1$, and
  charge conjugation (L1154–1174).
* `diracPrintedNorm_counterexample`: counterexample to the printed factor $\sqrt{m/(E+m)}$ at
  $\mathbf{p} = 0, m = 1$ (Formalization note 4).
* `diracHam_theorem2_instantiation`, `diracHam_theorem3_instantiation`: joint non-vacuity
  instantiations of Theorems 2 and 3 on the non-diagonal Dirac Hamiltonian.

## Source correspondence

* `main.tex` (`arXiv:2406.16340v1`):
  Section 4.4, Example 3 (L1099–1178).

## Formalization notes

* Section 4.4, Example 3 (`main.tex:1168–1169`) gives $N_{\mathbf{p}} = \sqrt{m / (E_{\mathbf{p}}
  + m)}$ for the normalization $\bar{u}(p, s) u(p, s) = -\bar{v}(p, s) v(p, s) = 1$, which yields
  $1/2$ instead of $1$; the exact factor is $\sqrt{2m / (E_{\mathbf{p}} + m)}$
  (`diracNormFactor`, `diracPrintedNorm_counterexample`).
-/

namespace Papers.arxiv_2406_16340

open Matrix Finset

private lemma pauli_sum_single (p : Fin 3 → ℝ) :
    ∑ k : Fin 3, (p k : ℂ) • TauCeti.pauli (Pi.single k 1) = TauCeti.pauli p := by
  have hp : p = ∑ k : Fin 3, p k • Pi.single k (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Complex.coe_smul]

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [← Complex.ofReal_mul, h]
  norm_num

private lemma pauli_basis_conj_u0 :
    let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let U₀ : Matrix (Fin 2) (Fin 2) ℂ := s • !![1, -Complex.I; 1, Complex.I]
    U₀ * star U₀ = 1 ∧
      U₀ * TauCeti.pauli (Pi.single 2 1) * star U₀ = TauCeti.pauli (Pi.single 0 1) ∧
      U₀ * TauCeti.pauli (Pi.single 0 1) * star U₀ = TauCeti.pauli (Pi.single 1 1) ∧
      U₀ * TauCeti.pauli (Pi.single 1 1) * star U₀ = TauCeti.pauli (Pi.single 2 1) := by
  intro s U₀
  have hs2 : s * s = (2 : ℂ)⁻¹ := inv_sqrt_two_mul_self
  have hstar : star U₀ = s • !![1, 1; Complex.I, -Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U₀, s, Matrix.star_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num [Complex.I_sq]
  · rw [hstar]
    dsimp only [U₀]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> norm_num [Complex.I_sq]
  · rw [hstar]
    dsimp only [U₀]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> norm_num [Complex.I_sq] <;>
      ring
  · rw [hstar]
    dsimp only [U₀]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> norm_num [Complex.I_sq]

private lemma star_real_mul_two_mul_inv (x y : ℝ) :
    star ((x : ℂ) * (2 * (y : ℂ))⁻¹) = (x : ℂ) * (2 * (y : ℂ))⁻¹ := by
  simp

private lemma dotProduct_self_nonneg (p : Fin 3 → ℝ) : 0 ≤ p ⬝ᵥ p :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (p i)

private lemma trace_fromBlocks {n m R : Type*} [Fintype n] [Fintype m] [AddCommMonoid R]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix m n R) (D : Matrix m m R) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag]

private lemma fromBlocks_sub {l m n o R : Type*} [Sub R]
    (A A' : Matrix n l R) (B B' : Matrix n m R) (C C' : Matrix o l R) (D D' : Matrix o m R) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> rfl

private lemma fromBlocks_mulVec_elim {α R : Type*} [Fintype α] [NonUnitalNonAssocSemiring R]
    (A B C D : Matrix α α R) (u v : α → R) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim u v =
      Sum.elim (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  ext (i | i) <;> simp [Matrix.mulVec, dotProduct]

private lemma elim_dotProduct_elim {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (u₁ u₂ : α → R) (v₁ v₂ : β → R) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct]

private lemma det_fromBlocks_zero12 {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] [CommRing R] (A : Matrix n n R) (C : Matrix m n R) (D : Matrix m m R) :
    (Matrix.fromBlocks A 0 C D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₁₂ A C D

private lemma det_fromBlocks_zero21 {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] [CommRing R] (A : Matrix n n R) (B : Matrix n m R) (D : Matrix m m R) :
    (Matrix.fromBlocks A B 0 D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₂₁ A B D

public section

/-! ### Standard Dirac–Pauli $\gamma$-matrices and unitary equivalence to `TauCeti.diracGamma` -/

/-- Standard Dirac–Pauli representation of the $4 \times 4$ $\gamma$-matrices on
$\mathbb{C}^2 \oplus \mathbb{C}^2$: $\gamma^0 = \begin{pmatrix} I & 0 \\ 0 & -I \end{pmatrix}$
and $\gamma^k = \begin{pmatrix} 0 & \sigma_k \\ -\sigma_k & 0 \end{pmatrix}$ ($k = 1, 2, 3$). -/
noncomputable def diracGammaStd (μ : Fin 4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  match μ with
  | 0 => Matrix.fromBlocks 1 0 0 (-1)
  | 1 => Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single 0 1))
      (-TauCeti.pauli (Pi.single 0 1)) 0
  | 2 => Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single 1 1))
      (-TauCeti.pauli (Pi.single 1 1)) 0
  | 3 => Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single 2 1))
      (-TauCeti.pauli (Pi.single 2 1)) 0

/-- Evaluational expansion of `diracGammaStd 0`. -/
@[simp]
theorem diracGammaStd_zero :
    diracGammaStd 0 = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (-1) := by
  unfold diracGammaStd; rfl

/-- Evaluational expansion of `diracGammaStd k.succ` for `k : Fin 3`. -/
@[simp]
theorem diracGammaStd_succ (k : Fin 3) :
    diracGammaStd k.succ =
      Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single k 1)) (-TauCeti.pauli (Pi.single k 1)) 0 := by
  fin_cases k <;> (unfold diracGammaStd; rfl)

/-- `diracGammaStd 0` is Hermitian. -/
theorem diracGammaStd_zero_isHermitian : (diracGammaStd 0).IsHermitian := by
  rw [diracGammaStd_zero, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
  simp

/-- `(diracGammaStd 0) ^ 2 = 1`. -/
theorem diracGammaStd_zero_sq : diracGammaStd 0 * diracGammaStd 0 = 1 := by
  rw [diracGammaStd_zero, Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

/-- Explicit unitary transformation mapping `TauCeti.diracGamma` (Weyl representation) to
`diracGammaStd` (standard Dirac–Pauli representation). -/
noncomputable def diracWeylToStdUnitary : Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let U₀ : Matrix (Fin 2) (Fin 2) ℂ := s • !![1, -Complex.I; 1, Complex.I]
  let W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := s • Matrix.fromBlocks U₀ U₀ U₀ (-U₀)
  ⟨W, by
    have hU := pauli_basis_conj_u0.1
    have hU' : star U₀ * U₀ = 1 := by
      have hunit : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
        (Matrix.mem_unitaryGroup_iff).mpr hU
      exact Matrix.mem_unitaryGroup_iff'.mp hunit
    have hs2 : s * s = (2 : ℂ)⁻¹ := inv_sqrt_two_mul_self
    have hstar : star W = s • Matrix.fromBlocks (star U₀) (star U₀) (star U₀) (-star U₀) := by
      change Wᴴ = _
      simp only [W, Matrix.conjTranspose_smul, Complex.star_def, Matrix.fromBlocks_conjTranspose,
        Matrix.conjTranspose_neg]
      dsimp only [s]
      rw [Complex.conj_ofReal]
      rfl
    rw [Matrix.mem_unitaryGroup_iff', hstar]
    simp only [W, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, Matrix.fromBlocks_multiply,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, hU']
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> norm_num⟩

/-- Conjugation by `diracWeylToStdUnitary` transforms `TauCeti.diracGamma μ` into
`diracGammaStd μ` for all `μ : Fin 4`. -/
theorem diracWeylToStdUnitary_conj_diracGamma (μ : Fin 4) :
    (diracWeylToStdUnitary : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
        TauCeti.diracGamma μ *
        star (diracWeylToStdUnitary : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      diracGammaStd μ := by
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let U₀ : Matrix (Fin 2) (Fin 2) ℂ := s • !![1, -Complex.I; 1, Complex.I]
  have hs2 : s * s = (2 : ℂ)⁻¹ := inv_sqrt_two_mul_self
  have hW : (diracWeylToStdUnitary : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      s • Matrix.fromBlocks U₀ U₀ U₀ (-U₀) := by
    unfold diracWeylToStdUnitary; rfl
  have hWs : star (diracWeylToStdUnitary : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      s • Matrix.fromBlocks (star U₀) (star U₀) (star U₀) (-star U₀) := by
    change (diracWeylToStdUnitary : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᴴ = _
    rw [hW, Matrix.conjTranspose_smul, Complex.star_def, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_neg]
    dsimp only [s]
    rw [Complex.conj_ofReal]
    rfl
  obtain ⟨hU, h31, h12, h23⟩ := pauli_basis_conj_u0
  rcases (by fin_cases μ <;> simp : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3) with rfl | rfl | rfl | rfl
  · rw [hWs, hW, TauCeti.diracGamma_zero, diracGammaStd_zero]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, Matrix.fromBlocks_multiply,
      Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul]
    have h2u : (2 : ℂ)⁻¹ • (U₀ * star U₀ + U₀ * star U₀) = 1 := by
      rw [hU, ← two_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), smul_smul]; norm_num
    have h2un : (2 : ℂ)⁻¹ • (-(U₀ * star U₀) + -(U₀ * star U₀)) = -1 := by
      rw [hU, ← neg_add, ← two_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), smul_neg, smul_smul]
      norm_num
    rw [Matrix.fromBlocks_smul, show (2 : ℂ)⁻¹ • (U₀ * star U₀ + -(U₀ * star U₀)) = 0 by
        simp,
      show (2 : ℂ)⁻¹ • (-(U₀ * star U₀) + U₀ * star U₀) = 0 by simp, h2u, h2un]
  · rw [hWs, hW, TauCeti.diracGamma_one, show (1 : Fin 4) = Fin.succ 0 from rfl,
      diracGammaStd_succ 0]
    have hsig : !![(1 : ℂ), 0; 0, -1] = TauCeti.pauli (Pi.single 2 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
    have hnsig : !![(-1 : ℂ), 0; 0, 1] = -TauCeti.pauli (Pi.single 2 1) := by
      rw [← hsig]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsig, hnsig]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [Matrix.fromBlocks_smul]
    congr 1 <;> [simp; (rw [← two_smul ℂ _, smul_smul]; norm_num; exact h31);
      (rw [← neg_add, ← two_smul ℂ _, smul_neg, smul_smul]; norm_num; rw [h31]); simp]
  · rw [hWs, hW, TauCeti.diracGamma_two, show (2 : Fin 4) = Fin.succ 1 from rfl,
      diracGammaStd_succ 1]
    have hsig : !![(0 : ℂ), 1; 1, 0] = TauCeti.pauli (Pi.single 0 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
    have hnsig : !![(0 : ℂ), -1; -1, 0] = -TauCeti.pauli (Pi.single 0 1) := by
      rw [← hsig]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsig, hnsig]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [Matrix.fromBlocks_smul]
    congr 1 <;> [simp; (rw [← two_smul ℂ _, smul_smul]; norm_num; exact h12);
      (rw [← neg_add, ← two_smul ℂ _, smul_neg, smul_smul]; norm_num; rw [h12]); simp]
  · rw [hWs, hW, TauCeti.diracGamma_three, show (3 : Fin 4) = Fin.succ 2 from rfl,
      diracGammaStd_succ 2]
    have hsig : !![(0 : ℂ), -Complex.I; Complex.I, 0] = TauCeti.pauli (Pi.single 1 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
    have hnsig : !![(0 : ℂ), Complex.I; -Complex.I, 0] = -TauCeti.pauli (Pi.single 1 1) := by
      rw [← hsig]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsig, hnsig]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [Matrix.fromBlocks_smul]
    congr 1 <;> [simp; (rw [← two_smul ℂ _, smul_smul]; norm_num; exact h23);
      (rw [← neg_add, ← two_smul ℂ _, smul_neg, smul_smul]; norm_num; rw [h23]); simp]

/-- Clifford anticommutation relations $\{\gamma^\mu, \gamma^\nu\} = 2 \eta^{\mu\nu} \mathbf{I}$
for the standard Dirac–Pauli matrices, derived by unitary conjugation from
`TauCeti.diracGamma_mul_add_mul_swap`. -/
theorem diracGammaStd_mul_add_mul_swap (μ ν : Fin 4) :
    diracGammaStd μ * diracGammaStd ν + diracGammaStd ν * diracGammaStd μ =
      (if μ = ν then 2 * (TauCeti.realCliffordWeight 1 3 μ : ℂ) else 0) • 1 := by
  let W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := diracWeylToStdUnitary
  have hWsW : star W * W = 1 := Unitary.coe_star_mul_self diracWeylToStdUnitary
  have hWWs : W * star W = 1 := Unitary.coe_mul_star_self diracWeylToStdUnitary
  rw [← diracWeylToStdUnitary_conj_diracGamma μ, ← diracWeylToStdUnitary_conj_diracGamma ν]
  change (W * TauCeti.diracGamma μ * star W) * (W * TauCeti.diracGamma ν * star W) +
      (W * TauCeti.diracGamma ν * star W) * (W * TauCeti.diracGamma μ * star W) = _
  have hfac :
      (W * TauCeti.diracGamma μ * star W) * (W * TauCeti.diracGamma ν * star W) +
        (W * TauCeti.diracGamma ν * star W) * (W * TauCeti.diracGamma μ * star W) =
      W * (TauCeti.diracGamma μ * TauCeti.diracGamma ν +
        TauCeti.diracGamma ν * TauCeti.diracGamma μ) * star W := by
    simp only [Matrix.mul_assoc]
    have h1 : W * (TauCeti.diracGamma μ * (star W * (W * (TauCeti.diracGamma ν * star W)))) =
        W * (TauCeti.diracGamma μ * TauCeti.diracGamma ν) * star W := by
      rw [← Matrix.mul_assoc (star W), hWsW, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    have h2 : W * (TauCeti.diracGamma ν * (star W * (W * (TauCeti.diracGamma μ * star W)))) =
        W * (TauCeti.diracGamma ν * TauCeti.diracGamma μ) * star W := by
      rw [← Matrix.mul_assoc (star W), hWsW, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.mul_assoc]
  rw [hfac, TauCeti.diracGamma_mul_add_mul_swap, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hWWs]

/-! ### Dirac Hamiltonian, relativistic energy, and Feynman slash (Section 4.4, Example 3) -/

/-- Dirac matrices $\alpha_k = \gamma_0 \gamma^k$ ($k = 1, 2, 3$) (L1108). -/
noncomputable def diracAlpha (k : Fin 3) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  diracGammaStd 0 * diracGammaStd k.succ

/-- Block formula $\alpha_k = \begin{pmatrix} 0 & \sigma_k \\ \sigma_k & 0 \end{pmatrix}$. -/
theorem diracAlpha_eq (k : Fin 3) :
    diracAlpha k = Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single k 1))
      (TauCeti.pauli (Pi.single k 1)) 0 := by
  rw [diracAlpha, diracGammaStd_zero, diracGammaStd_succ, Matrix.fromBlocks_multiply]
  simp

/-- Relativistic energy $E_{\mathbf{p}} = \sqrt{\mathbf{p}^2 + m^2}$ (L1110). -/
noncomputable def diracEnergy (p : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  Real.sqrt (p ⬝ᵥ p + m ^ 2)

/-- Definitional expansion of `diracEnergy`. -/
theorem diracEnergy_def (p : Fin 3 → ℝ) (m : ℝ) :
    diracEnergy p m = Real.sqrt (p ⬝ᵥ p + m ^ 2) := by
  unfold diracEnergy; rfl

/-- `diracEnergy p m` is nonnegative. -/
theorem diracEnergy_nonneg (p : Fin 3 → ℝ) (m : ℝ) : 0 ≤ diracEnergy p m :=
  Real.sqrt_nonneg _

/-- $E_{\mathbf{p}}^2 = \mathbf{p}^2 + m^2$. -/
theorem diracEnergy_sq (p : Fin 3 → ℝ) (m : ℝ) : diracEnergy p m ^ 2 = p ⬝ᵥ p + m ^ 2 := by
  rw [diracEnergy_def, Real.sq_sqrt (add_nonneg (dotProduct_self_nonneg p) (sq_nonneg m))]

/-- When $m > 0$, $E_{\mathbf{p}} > 0$. -/
theorem diracEnergy_pos_of_pos (p : Fin 3 → ℝ) {m : ℝ} (hm : 0 < m) : 0 < diracEnergy p m := by
  have hp : 0 ≤ p ⬝ᵥ p := dotProduct_self_nonneg p
  rw [diracEnergy_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- When $\mathbf{p} \ne 0$ or $m \ne 0$, $E_{\mathbf{p}} > 0$. -/
theorem diracEnergy_pos_of_ne_zero {p : Fin 3 → ℝ} {m : ℝ} (hpm : p ≠ 0 ∨ m ≠ 0) :
    0 < diracEnergy p m := by
  rw [diracEnergy_def, Real.sqrt_pos]
  have hp : 0 ≤ p ⬝ᵥ p := dotProduct_self_nonneg p
  rcases hpm with hpne | hmne
  · have hpos : 0 < p ⬝ᵥ p := by
      have hex : ∃ k : Fin 3, p k ≠ 0 := by
        by_contra hc; push Not at hc; exact hpne (funext hc)
      obtain ⟨k, hk⟩ := hex
      have hle : p k * p k ≤ p ⬝ᵥ p :=
        Finset.single_le_sum (f := fun i : Fin 3 ↦ p i * p i)
          (fun i _ ↦ mul_self_nonneg (p i)) (Finset.mem_univ k)
      exact lt_of_lt_of_le (mul_self_pos.mpr hk) hle
    linarith [sq_nonneg m]
  · linarith [sq_pos_of_ne_zero hmne]

/-- Free Dirac Hamiltonian $\mathbf{H} = \boldsymbol{\alpha}\cdot\mathbf{p} + \beta m$ with
$\beta = \gamma_0$ (Section 4.4, Example 3, L1107). -/
noncomputable def diracHam (p : Fin 3 → ℝ) (m : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  (∑ k : Fin 3, (p k : ℂ) • diracAlpha k) + (m : ℂ) • diracGammaStd 0

/-- Definitional expansion of `diracHam`. -/
theorem diracHam_def (p : Fin 3 → ℝ) (m : ℝ) :
    diracHam p m = (∑ k : Fin 3, (p k : ℂ) • diracAlpha k) + (m : ℂ) • diracGammaStd 0 := by
  unfold diracHam; rfl

/-- Block-matrix formula
$\mathbf{H} = \begin{pmatrix} m\mathbf{I} & \boldsymbol{\sigma}\cdot\mathbf{p} \\
\boldsymbol{\sigma}\cdot\mathbf{p} & -m\mathbf{I} \end{pmatrix}$. -/
theorem diracHam_eq_fromBlocks (p : Fin 3 → ℝ) (m : ℝ) :
    diracHam p m =
      Matrix.fromBlocks ((m : ℂ) • 1) (TauCeti.pauli p) (TauCeti.pauli p) (-(m : ℂ) • 1) := by
  rw [diracHam_def]
  have hsum : ∑ k : Fin 3, (p k : ℂ) • diracAlpha k =
      Matrix.fromBlocks 0 (TauCeti.pauli p) (TauCeti.pauli p) 0 := by
    simp_rw [diracAlpha_eq]
    trans Matrix.fromBlocks 0 (∑ k : Fin 3, (p k : ℂ) • TauCeti.pauli (Pi.single k 1))
        (∑ k : Fin 3, (p k : ℂ) • TauCeti.pauli (Pi.single k 1)) 0
    · ext (i | i) (j | j) <;>
        simp [Matrix.sum_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · rw [pauli_sum_single]
  rw [hsum, diracGammaStd_zero, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  simp [neg_smul]

/-- The free Dirac Hamiltonian `diracHam p m` is Hermitian. -/
theorem diracHam_isHermitian (p : Fin 3 → ℝ) (m : ℝ) : (diracHam p m).IsHermitian := by
  rw [diracHam_eq_fromBlocks, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
  simp [(TauCeti.isHermitian_pauli p).eq]

/-- $\mathrm{Tr}[\mathbf{H}] = 0$. -/
@[simp]
theorem diracHam_trace (p : Fin 3 → ℝ) (m : ℝ) : (diracHam p m).trace = 0 := by
  rw [diracHam_eq_fromBlocks, trace_fromBlocks]
  simp

/-- $\mathbf{H}^2 = E_{\mathbf{p}}^2 \mathbf{I}$. -/
theorem diracHam_sq (p : Fin 3 → ℝ) (m : ℝ) :
    diracHam p m ^ 2 = ((diracEnergy p m ^ 2 : ℝ) : ℂ) • 1 := by
  rw [sq, diracHam_eq_fromBlocks, Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, neg_smul,
    Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, TauCeti.pauli_mul_self, smul_smul]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  congr 1
  · rw [← sq, ← Complex.ofReal_pow, ← add_smul, ← Complex.ofReal_add, add_comm (m ^ 2),
      ← diracEnergy_sq]
  · simp
  · simp
  · rw [← sq, ← Complex.ofReal_pow, ← add_smul, ← Complex.ofReal_add, ← diracEnergy_sq]

/-- Feynman slash $\hat{p} = p_\mu \gamma^\mu = p_0 \gamma^0 - \mathbf{p}\cdot\boldsymbol{\gamma}$
(L1121). -/
noncomputable def diracSlash (p₀ : ℂ) (p : Fin 3 → ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  p₀ • diracGammaStd 0 - ∑ k : Fin 3, (p k : ℂ) • diracGammaStd k.succ

/-- Definitional expansion of `diracSlash`. -/
theorem diracSlash_def (p₀ : ℂ) (p : Fin 3 → ℝ) :
    diracSlash p₀ p = p₀ • diracGammaStd 0 - ∑ k : Fin 3, (p k : ℂ) • diracGammaStd k.succ := by
  unfold diracSlash; rfl

/-- Block-matrix formula for `diracSlash p₀ p`. -/
theorem diracSlash_eq_fromBlocks (p₀ : ℂ) (p : Fin 3 → ℝ) :
    diracSlash p₀ p =
      Matrix.fromBlocks (p₀ • 1) (-TauCeti.pauli p) (TauCeti.pauli p) (-p₀ • 1) := by
  rw [diracSlash_def, diracGammaStd_zero]
  have hsum : ∑ k : Fin 3, (p k : ℂ) • diracGammaStd k.succ =
      Matrix.fromBlocks 0 (TauCeti.pauli p) (-TauCeti.pauli p) 0 := by
    simp_rw [diracGammaStd_succ]
    trans Matrix.fromBlocks 0 (∑ k : Fin 3, (p k : ℂ) • TauCeti.pauli (Pi.single k 1))
        (-(∑ k : Fin 3, (p k : ℂ) • TauCeti.pauli (Pi.single k 1))) 0
    · ext (i | i) (j | j) <;>
        simp [Matrix.sum_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · rw [pauli_sum_single]
  rw [hsum, Matrix.fromBlocks_smul, fromBlocks_sub]
  simp [neg_smul]

/-- $\hat{p}^2 = (p_0^2 - \mathbf{p}^2) \mathbf{I}$. -/
theorem diracSlash_sq (p₀ : ℂ) (p : Fin 3 → ℝ) :
    diracSlash p₀ p ^ 2 = (p₀ ^ 2 - ((p ⬝ᵥ p : ℝ) : ℂ)) • 1 := by
  rw [sq, diracSlash_eq_fromBlocks, Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, neg_smul,
    Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, TauCeti.pauli_mul_self, smul_smul]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  congr 1
  · rw [← sq, ← neg_smul, ← add_smul, ← sub_eq_add_neg]
  · simp
  · simp
  · rw [← sq, ← neg_smul, ← add_smul, add_comm, ← sub_eq_add_neg]

/-- **Section 4.4, Example 3 (L1115)**: $\mathbf{C}(\lambda) = \gamma_0 (\hat{p} - m)$ where
$p_0 = \lambda$. -/
theorem charMat_diracHam_eq (p : Fin 3 → ℝ) (m : ℝ) (p₀ : ℂ) :
    charMat (diracHam p m) p₀ = diracGammaStd 0 * (diracSlash p₀ p - (m : ℂ) • 1) := by
  rw [charMat_def, diracHam_eq_fromBlocks, diracGammaStd_zero, diracSlash_eq_fromBlocks]
  conv_lhs => rw [← Matrix.fromBlocks_one]
  conv_rhs => rw [← Matrix.fromBlocks_one]
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, fromBlocks_sub, fromBlocks_sub,
    Matrix.fromBlocks_multiply]
  simp only [smul_zero, Matrix.one_mul, Matrix.zero_mul, zero_add, add_zero, Matrix.neg_mul,
    neg_smul]
  congr 1 <;> (ext i j; simp); ring

/-- Complementary product $(\hat{p} + m)\gamma_0 = \lambda \mathbf{I} + \mathbf{H}$
(L1125, L1136). -/
theorem diracSlash_add_mass_mul_gamma0 (p : Fin 3 → ℝ) (m : ℝ) (p₀ : ℂ) :
    (diracSlash p₀ p + (m : ℂ) • 1) * diracGammaStd 0 = p₀ • 1 + diracHam p m := by
  rw [diracHam_eq_fromBlocks, diracGammaStd_zero, diracSlash_eq_fromBlocks]
  conv_lhs => rw [← Matrix.fromBlocks_one]
  conv_rhs => rw [← Matrix.fromBlocks_one]
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
    Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
  simp only [smul_zero, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg,
    neg_smul]
  congr 1 <;> (ext i j; simp); ring

/-! ### Characteristic polynomial, determinant, degeneracy $s = 2$, and rank $2$ -/

private lemma det_charMat_diracHam_of_ne (p : Fin 3 → ℝ) (m : ℝ) {lam : ℂ} (hlam : lam ≠ m) :
    (charMat (diracHam p m) lam).det =
      (lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ)) ^ 2 := by
  set a : ℂ := lam - (m : ℂ)
  set d : ℂ := lam + (m : ℂ)
  have ha : a ≠ 0 := sub_ne_zero.mpr hlam
  let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    Matrix.fromBlocks 1 0 (a⁻¹ • TauCeti.pauli p) 1
  have hchar : charMat (diracHam p m) lam =
      Matrix.fromBlocks (a • 1) (-TauCeti.pauli p) (-TauCeti.pauli p) (d • 1) := by
    rw [charMat_def, diracHam_eq_fromBlocks, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      fromBlocks_sub]
    simp only [smul_zero, zero_sub, neg_smul, sub_neg_eq_add]
    ext (i | i) (j | j) <;>
      simp [a, d, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, sub_smul, add_smul]
  have hmul : L * charMat (diracHam p m) lam =
      Matrix.fromBlocks (a • 1) (-TauCeti.pauli p) 0
        ((d - a⁻¹ * ((p ⬝ᵥ p : ℝ) : ℂ)) • 1) := by
    rw [hchar, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp [smul_smul, mul_inv_cancel₀ ha]
    · simp [-Complex.coe_smul, TauCeti.pauli_mul_self, smul_smul, add_comm, sub_eq_add_neg,
        neg_smul, add_smul]
  have hLdet : L.det = 1 := by
    rw [det_fromBlocks_zero12, Matrix.det_one, mul_one]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hLdet, one_mul, det_fromBlocks_zero21, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_one, mul_one, mul_one, Fintype.card_fin] at hdet
  rw [hdet, ← mul_pow, mul_sub, ← mul_assoc, mul_inv_cancel₀ ha, one_mul,
    diracEnergy_sq, Complex.ofReal_add, Complex.ofReal_pow]
  congr 1
  dsimp only [a, d]
  ring

/-- **Section 4.4, Example 3 (L1135)**: The characteristic polynomial of `diracHam p m` is
$(\lambda^2 - E_{\mathbf{p}}^2)^2 = (\lambda - E_{\mathbf{p}})^2(\lambda + E_{\mathbf{p}})^2$. -/
theorem diracHam_charpoly (p : Fin 3 → ℝ) (m : ℝ) :
    (diracHam p m).charpoly =
      (Polynomial.X - Polynomial.C (diracEnergy p m : ℂ)) ^ 2 *
        (Polynomial.X + Polynomial.C (diracEnergy p m : ℂ)) ^ 2 := by
  let P : Polynomial ℂ := (diracHam p m).charpoly
  let Q : Polynomial ℂ :=
    (Polynomial.X - Polynomial.C (diracEnergy p m : ℂ)) ^ 2 *
      (Polynomial.X + Polynomial.C (diracEnergy p m : ℂ)) ^ 2
  change P = Q
  have hdegP : P.natDegree ≤ 4 := le_of_eq (by
    dsimp only [P]
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin])
  have hdegQ : Q.natDegree ≤ 4 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : ((Polynomial.X - Polynomial.C (diracEnergy p m : ℂ)) ^ 2).natDegree ≤ 2 :=
      le_trans Polynomial.natDegree_pow_le (by simp)
    have h2 : ((Polynomial.X + Polynomial.C (diracEnergy p m : ℂ)) ^ 2).natDegree ≤ 2 :=
      le_trans Polynomial.natDegree_pow_le (by simp)
    omega
  have heval : ∀ k : ℕ, P.eval ((m : ℂ) + (k + 1 : ℕ)) = Q.eval ((m : ℂ) + (k + 1 : ℕ)) := by
    intro k
    have hne : (m : ℂ) + (k + 1 : ℕ) ≠ (m : ℂ) := by
      intro h
      have hk : ((k + 1 : ℕ) : ℂ) = 0 := by linear_combination h
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) hk
    have hdet := det_charMat_diracHam_of_ne p m hne
    rw [charMat_det_eq_eval_charpoly] at hdet
    change P.eval ((m : ℂ) + (k + 1 : ℕ)) = _ at hdet
    rw [hdet]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Complex.ofReal_pow]
    ring
  by_contra hPQ
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  have hdeg : (P - Q).natDegree ≤ 4 :=
    le_trans (Polynomial.natDegree_sub_le P Q) (max_le hdegP hdegQ)
  have hroots : ∀ k : Fin 5, ((m : ℂ) + (k.1 + 1 : ℕ)) ∈ (P - Q).roots := fun k ↦ by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub, heval k.1, sub_self]
  let f : Fin 5 → ℂ := fun k ↦ (m : ℂ) + (k.1 + 1 : ℕ)
  have hfinj : Function.Injective f := fun a b hab ↦ by
    dsimp only [f] at hab
    have hnat : ((a.1 + 1 : ℕ) : ℂ) = ((b.1 + 1 : ℕ) : ℂ) := by linear_combination hab
    have heq := Nat.cast_injective (R := ℂ) hnat
    exact Fin.ext (by omega)
  have hsub_fin : Finset.univ.image f ⊆ (P - Q).roots.toFinset := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr (hroots k)
  have hcard : 5 ≤ (P - Q).roots.card := by
    have h1 := Finset.card_le_card hsub_fin
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at h1
    exact le_trans h1 (Multiset.toFinset_card_le (P - Q).roots)
  have hle_deg := Polynomial.card_roots' (P - Q)
  omega

/-- **Section 4.4, Example 3 (L1135)**: $\det \mathbf{C}(\lambda) =
(\lambda^2 - E_{\mathbf{p}}^2)^2$ for every $\lambda \in \mathbb{C}$. -/
theorem det_charMat_diracHam (p : Fin 3 → ℝ) (m : ℝ) (lam : ℂ) :
    (charMat (diracHam p m) lam).det =
      (lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ)) ^ 2 := by
  rw [charMat_det_eq_eval_charpoly, diracHam_charpoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Complex.ofReal_pow]
  ring

/-- Eigenvalues $\lambda_1 = \lambda_2 = E_{\mathbf{p}}$ and $\lambda_3 = \lambda_4 =
-E_{\mathbf{p}}$ of `diracHam p m` (L1110). -/
noncomputable def diracEigenvalue (p : Fin 3 → ℝ) (m : ℝ) (a : Fin 2 ⊕ Fin 2) : ℝ :=
  match a with
  | Sum.inl _ => diracEnergy p m
  | Sum.inr _ => -diracEnergy p m

/-- Each $\lambda_{\mathfrak{a}}$ is a root of $\det \mathbf{C}(\lambda) = 0$. -/
@[simp]
theorem det_charMat_diracHam_eig (p : Fin 3 → ℝ) (m : ℝ) (a : Fin 2 ⊕ Fin 2) :
    (charMat (diracHam p m) (diracEigenvalue p m a : ℂ)).det = 0 := by
  rw [det_charMat_diracHam]
  cases a <;> simp [diracEigenvalue]

/-- **Section 4.4, Example 3 (L1105)**: For $(\mathbf{p}, m) \ne (0, 0)$, every eigenvalue
$\lambda_{\mathfrak{a}} = \pm E_{\mathbf{p}}$ has algebraic multiplicity $s = 2$. -/
theorem algMult_diracHam_eig {p : Fin 3 → ℝ} {m : ℝ} (hpm : p ≠ 0 ∨ m ≠ 0) (a : Fin 2 ⊕ Fin 2) :
    algMult (diracHam p m) (diracEigenvalue p m a : ℂ) = 2 := by
  have hEpos : 0 < diracEnergy p m := diracEnergy_pos_of_ne_zero hpm
  have hEne : (diracEnergy p m : ℂ) ≠ -(diracEnergy p m : ℂ) := by
    intro h
    have hreal : diracEnergy p m = -diracEnergy p m :=
      Complex.ofReal_injective (by simpa using h)
    linarith
  rw [algMult_def, diracHam_charpoly]
  have hp1 : (Polynomial.X - Polynomial.C (diracEnergy p m : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)
  have hexp : Polynomial.X + Polynomial.C (diracEnergy p m : ℂ) =
      Polynomial.X - Polynomial.C (-(diracEnergy p m : ℂ)) := by
    rw [map_neg, sub_neg_eq_add]
  have hp2 : (Polynomial.X + Polynomial.C (diracEnergy p m : ℂ)) ^ 2 ≠ 0 := by
    rw [hexp]
    exact pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)
  have hrm0 : ∀ x y : ℂ, x ≠ y →
      Polynomial.rootMultiplicity x ((Polynomial.X - Polynomial.C y) ^ 2) = 0 := fun x y hxy ↦
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr ↦
      absurd (by simpa [sub_eq_zero] using hr) hxy
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hp1 hp2), hexp]
  cases a with
  | inl _ =>
    rw [show (diracEigenvalue p m (Sum.inl _) : ℂ) = (diracEnergy p m : ℂ) by rfl,
      Polynomial.rootMultiplicity_X_sub_C_pow, hrm0 _ _ hEne]
  | inr _ =>
    rw [show (diracEigenvalue p m (Sum.inr _) : ℂ) = -(diracEnergy p m : ℂ) by
        simp [diracEigenvalue],
      hrm0 _ _ hEne.symm, Polynomial.rootMultiplicity_X_sub_C_pow]

/-- **Section 4.4, Example 3 (L1112)**: For $(\mathbf{p}, m) \ne (0, 0)$,
$\mathrm{rank}(\mathbf{C}(\lambda_{\mathfrak{a}})) = 2$. -/
theorem rank_charMat_diracHam_eig {p : Fin 3 → ℝ} {m : ℝ} (hpm : p ≠ 0 ∨ m ≠ 0)
    (a : Fin 2 ⊕ Fin 2) :
    (charMat (diracHam p m) (diracEigenvalue p m a : ℂ)).rank = 2 := by
  rw [rank_charMat_eq_card_sub_algMult (diracHam_isHermitian p m),
    algMult_diracHam_eig hpm a, Fintype.card_sum, Fintype.card_fin]

/-! ### Powers, traces, reduced complement $\psi(2, \lambda_{\mathfrak{a}})$, and resolvent -/

/-- **Section 4.4, Example 3 (L1116)**: At $\lambda = \pm E_{\mathbf{p}}$,
$\mathbf{C}(\lambda)^{l + 1} = (2\lambda)^l \mathbf{C}(\lambda)$ for all $l \in \mathbb{N}$
(i.e. $\mathbf{C}^l(\lambda_{\mathfrak{a}}) = 2^{l-1} \lambda_{\mathfrak{a}}^{l-1}
\mathbf{C}(\lambda_{\mathfrak{a}})$ for $l \ge 1$). -/
theorem charMat_diracHam_eig_pow_succ (p : Fin 3 → ℝ) (m : ℝ) {lam : ℂ}
    (hlam : lam ^ 2 = ((diracEnergy p m ^ 2 : ℝ) : ℂ)) (l : ℕ) :
    charMat (diracHam p m) lam ^ (l + 1) = (2 * lam) ^ l • charMat (diracHam p m) lam := by
  have hsq : charMat (diracHam p m) lam ^ 2 = (2 * lam) • charMat (diracHam p m) lam := by
    rw [sq, charMat_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    rw [smul_sub, smul_smul, ← sq, ← sq, diracHam_sq, ← hlam]
    ext (i | i) (j | j) <;>
      simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
      ring
  induction l with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.smul_mul, ← sq, hsq, smul_smul, pow_succ']
    ring_nf

/-- **Section 4.4, Example 3 (L1118)**: At $\lambda = \pm E_{\mathbf{p}}$,
$\mathrm{Tr}[\mathbf{C}(\lambda)^{l + 1}] = 2^{l + 2} \lambda^{l + 1}$ for all $l \in \mathbb{N}$
(i.e. $\mathrm{Tr}[\mathbf{C}^l(\lambda_{\mathfrak{a}})] = 2^{l+1} \lambda_{\mathfrak{a}}^l$
for $l \ge 1$). -/
theorem trace_charMat_diracHam_eig_pow_succ (p : Fin 3 → ℝ) (m : ℝ) {lam : ℂ}
    (hlam : lam ^ 2 = ((diracEnergy p m ^ 2 : ℝ) : ℂ)) (l : ℕ) :
    (charMat (diracHam p m) lam ^ (l + 1)).trace = 2 ^ (l + 2) * lam ^ (l + 1) := by
  have htr1 : (charMat (diracHam p m) lam).trace = 4 * lam := by
    rw [charMat_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, diracHam_trace,
      Fintype.card_sum, Fintype.card_fin]
    simp [mul_comm]
  rw [charMat_diracHam_eig_pow_succ p m hlam l, Matrix.trace_smul, smul_eq_mul, htr1]
  ring

/-- **Section 4.4, Example 3 (L1125)**: Using the trace identity for $n - s = 4 - 2 = 2$
(`reducedComplement_one_matrix_of_sub_eq_two`),
$\psi(2, \lambda_{\mathfrak{a}}) = 2 \lambda_{\mathfrak{a}} (\hat{p} + m)\gamma_0$. -/
theorem psiMat_diracHam_two (p : Fin 3 → ℝ) (m : ℝ) {lam : ℂ}
    (hlam : lam ^ 2 = ((diracEnergy p m ^ 2 : ℝ) : ℂ)) :
    psiMat (diracHam p m) 2 lam =
      (2 * lam) • ((diracSlash lam p + (m : ℂ) • 1) * diracGammaStd 0) := by
  have hsub : Fintype.card (Fin 2 ⊕ Fin 2) - 2 = 2 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hmat : psiMat (diracHam p m) 2 lam =
      Matrix.of (fun j i ↦ reducedComplement (charMat (diracHam p m) lam) 2 ![j] ![i]) := by
    ext j i; rw [Matrix.of_apply, psiMat_apply]
  rw [hmat, reducedComplement_one_matrix_of_sub_eq_two (charMat (diracHam p m) lam) hsub]
  have htr1 : (charMat (diracHam p m) lam).trace = 4 * lam := by
    have h := trace_charMat_diracHam_eig_pow_succ p m hlam 0
    simpa [show (2 : ℂ) ^ 2 = 4 by norm_num] using h
  have hsq : charMat (diracHam p m) lam ^ 2 = (2 * lam) • charMat (diracHam p m) lam := by
    simpa using charMat_diracHam_eig_pow_succ p m hlam 1
  have htr2 : (charMat (diracHam p m) lam ^ 2).trace = 8 * lam ^ 2 := by
    have h := trace_charMat_diracHam_eig_pow_succ p m hlam 1
    norm_num at h
    simpa [pow_two] using h
  have hhalf : algebraMap ℚ ℂ (1 / 2) = (2 : ℂ)⁻¹ := by norm_num
  rw [htr1, htr2, hsq, hhalf, diracSlash_add_mass_mul_gamma0, charMat_def]
  ext (i | i) (j | j) <;>
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
    ring

/-- **Section 4.4, Example 3 (L1128–1131)**: Verification of Eq. `\label{4.8}`:
$\mathbf{C}(\lambda_{\mathfrak{a}})\psi(2, \lambda_{\mathfrak{a}}) = 0$, and hence every column of
$\psi(2, \lambda_{\mathfrak{a}})$ is an eigenvector of `diracHam p m`. -/
theorem charMat_mul_psiMat_diracHam_two (p : Fin 3 → ℝ) (m : ℝ) {lam : ℂ}
    (hlam : lam ^ 2 = ((diracEnergy p m ^ 2 : ℝ) : ℂ)) :
    charMat (diracHam p m) lam * psiMat (diracHam p m) 2 lam = 0 ∧
      ∀ i : Fin 2 ⊕ Fin 2,
        diracHam p m *ᵥ (fun j ↦ psiMat (diracHam p m) 2 lam j i) =
          lam • (fun j ↦ psiMat (diracHam p m) 2 lam j i) := by
  have hmul : charMat (diracHam p m) lam * psiMat (diracHam p m) 2 lam = 0 := by
    rw [psiMat_diracHam_two p m hlam, diracSlash_add_mass_mul_gamma0, charMat_def, Matrix.mul_smul]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    rw [← sq, diracHam_sq, ← hlam]
    ext (i | i) (j | j) <;>
      simp [-mul_eq_zero, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
      ring
  refine ⟨hmul, fun i ↦ ?_⟩
  rw [← charMat_mulVec_eq_zero_iff]
  ext j
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hmul j) i

/-- **Section 4.4, Example 3 (L1136)**: Explicit resolvent away from $\lambda = \pm E_{\mathbf{p}}$:
$\mathbf{C}^{-1}(\lambda) = \frac{\hat{p} + m}{\lambda^2 - E_{\mathbf{p}}^2} \gamma_0$. -/
theorem charMat_diracHam_inv (p : Fin 3 → ℝ) (m : ℝ) {lam : ℂ}
    (hlam : lam ^ 2 ≠ ((diracEnergy p m ^ 2 : ℝ) : ℂ)) :
    (charMat (diracHam p m) lam)⁻¹ =
      (lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ))⁻¹ •
        ((diracSlash lam p + (m : ℂ) • 1) * diracGammaStd 0) := by
  have hne : lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ) ≠ 0 := sub_ne_zero.mpr hlam
  have hprod :
      charMat (diracHam p m) lam *
        ((lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ))⁻¹ •
          ((diracSlash lam p + (m : ℂ) • 1) * diracGammaStd 0)) = 1 := by
    rw [Matrix.mul_smul, diracSlash_add_mass_mul_gamma0, charMat_def]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    rw [← sq, diracHam_sq]
    have hdiff : lam • (lam • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) - diracHam p m) +
        (lam • diracHam p m - ((diracEnergy p m ^ 2 : ℝ) : ℂ) • 1) =
        (lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ)) • 1 := by
      ext (i | i) (j | j) <;>
        simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
        ring
    rw [hdiff, smul_smul, inv_mul_cancel₀ hne, one_smul]
  exact Matrix.inv_eq_right_inv hprod

/-- **Section 4.4, Example 3 (L1141–1144)**: Identity $\mathbf{C}^{-1}(\lambda) \det
\mathbf{C}(\lambda) = (\lambda^2 - E_{\mathbf{p}}^2) (\hat{p} + m)\gamma_0$ away from
$\pm E_{\mathbf{p}}$, vanishing of the adjugate $\psi(1, \lambda_{\mathfrak{a}}) = 0$, and the
limit $\lim_{\lambda \to \lambda_{\mathfrak{a}}} \mathbf{C}^{-1}(\lambda) \det
\mathbf{C}(\lambda) = 0$. -/
theorem psiMat_diracHam_one_eq_zero {p : Fin 3 → ℝ} {m : ℝ} (hpm : p ≠ 0 ∨ m ≠ 0)
    (a : Fin 2 ⊕ Fin 2) :
    let lam₀ : ℂ := (diracEigenvalue p m a : ℂ)
    psiMat (diracHam p m) 1 lam₀ = 0 ∧
      (charMat (diracHam p m) lam₀).adjugate = 0 ∧
      Filter.Tendsto
        (fun lam : ℂ ↦ (charMat (diracHam p m) lam)⁻¹ *
          ((charMat (diracHam p m) lam).det • 1))
        (nhds lam₀) (nhds 0) := by
  intro lam₀
  have hlt : 1 < algMult (diracHam p m) lam₀ := by
    rw [algMult_diracHam_eig hpm a]; norm_num
  have hpsi1 : psiMat (diracHam p m) 1 lam₀ = 0 := by
    ext j i
    rw [psiMat_eq_psiTensor]
    exact psiTensor_lt_algMult_eq_zero_of_real (diracHam_isHermitian p m)
      (diracEigenvalue p m a) hlt ![j] ![i]
  have hadj : (charMat (diracHam p m) lam₀).adjugate = 0 := by
    rwa [← psiMat_one_eq_adjugate]
  have hformula : ∀ lam : ℂ,
      (charMat (diracHam p m) lam)⁻¹ * ((charMat (diracHam p m) lam).det • 1) =
        (lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ)) •
          ((diracSlash lam p + (m : ℂ) • 1) * diracGammaStd 0) := by
    intro lam
    by_cases hlam : lam ^ 2 = ((diracEnergy p m ^ 2 : ℝ) : ℂ)
    · rw [det_charMat_diracHam, hlam, sub_self, zero_pow two_ne_zero, zero_smul,
        Matrix.mul_zero, zero_smul]
    · rw [charMat_diracHam_inv p m hlam, det_charMat_diracHam, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul]
      have hne : lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ) ≠ 0 := sub_ne_zero.mpr hlam
      congr 1
      rw [pow_two (lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ)), ← mul_assoc, inv_mul_cancel₀ hne,
        one_mul]
  have hlam₀ : lam₀ ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ) = 0 := by
    cases a <;> simp [lam₀, diracEigenvalue]
  have htend : Filter.Tendsto
      (fun lam : ℂ ↦ (lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ)) •
        ((diracSlash lam p + (m : ℂ) • 1) * diracGammaStd 0))
      (nhds lam₀) (nhds 0) := by
    have hcont_c : Continuous fun lam : ℂ ↦ lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ) :=
      (continuous_id.pow 2).sub continuous_const
    have hcont_M : Continuous fun lam : ℂ ↦
        (diracSlash lam p + (m : ℂ) • 1) * diracGammaStd 0 := by
      simp_rw [diracSlash_add_mass_mul_gamma0]
      exact (continuous_id.smul continuous_const).add continuous_const
    have hten := (hcont_c.smul hcont_M).tendsto lam₀
    change Filter.Tendsto
        (fun lam : ℂ ↦ (lam ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ)) •
          ((diracSlash lam p + (m : ℂ) • 1) * diracGammaStd 0))
        (nhds lam₀)
        (nhds ((lam₀ ^ 2 - ((diracEnergy p m ^ 2 : ℝ) : ℂ)) •
          ((diracSlash lam₀ p + (m : ℂ) • 1) * diracGammaStd 0))) at hten
    rwa [hlam₀, zero_smul] at hten
  refine ⟨hpsi1, hadj, ?_⟩
  simpa only [hformula] using htend

/-! ### Projection operator, boosted bispinors, normalization, and Formalization note 4 -/

/-- Conventional energy projection operator $\Pi_{\mathbf{p}} = \frac{\hat{p} + m}{2m}$
(Section 4.4, Example 3, L1154). -/
noncomputable def diracProj (p₀ : ℂ) (p : Fin 3 → ℝ) (m : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  (2 * (m : ℂ))⁻¹ • (diracSlash p₀ p + (m : ℂ) • 1)

/-- Definitional expansion of `diracProj`. -/
theorem diracProj_def (p₀ : ℂ) (p : Fin 3 → ℝ) (m : ℝ) :
    diracProj p₀ p m = (2 * (m : ℂ))⁻¹ • (diracSlash p₀ p + (m : ℂ) • 1) := by
  unfold diracProj; rfl

/-- Proportionality $\psi(2, \lambda_{\mathfrak{a}}) = 4 m \lambda_{\mathfrak{a}}
\Pi_{\mathbf{p}} \gamma_0$ (L1149–1155). -/
theorem psiMat_diracHam_two_eq_smul_diracProj (p : Fin 3 → ℝ) {m : ℝ} (hm : m ≠ 0) {lam : ℂ}
    (hlam : lam ^ 2 = ((diracEnergy p m ^ 2 : ℝ) : ℂ)) :
    psiMat (diracHam p m) 2 lam =
      (4 * (m : ℂ) * lam) • (diracProj lam p m * diracGammaStd 0) := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [psiMat_diracHam_two p m hlam, diracProj_def, Matrix.smul_mul, smul_smul]
  congr 1
  field_simp [hmC]
  ring

/-- Every vector in the image of `diracProj lam p m` is an eigenvector of `diracHam p m` with
eigenvalue `lam` whenever $\lambda^2 = E_{\mathbf{p}}^2$ (L1156). -/
theorem diracProj_mulVec_isEigenvector (p : Fin 3 → ℝ) (m : ℝ) {lam : ℂ}
    (hlam : lam ^ 2 = ((diracEnergy p m ^ 2 : ℝ) : ℂ)) (w : Fin 2 ⊕ Fin 2 → ℂ) :
    diracHam p m *ᵥ (diracProj lam p m *ᵥ w) = lam • (diracProj lam p m *ᵥ w) := by
  rw [← charMat_mulVec_eq_zero_iff, diracProj_def, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, charMat_diracHam_eq, Matrix.mul_assoc]
  have hzero : (diracSlash lam p - (m : ℂ) • 1) * (diracSlash lam p + (m : ℂ) • 1) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, ← sq, diracSlash_sq, hlam, diracEnergy_sq]
    ext (i | i) (j | j) <;>
      simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
      ring
  rw [hzero, Matrix.mul_zero, Matrix.zero_mulVec, smul_zero]

/-- Rest-frame electron reference spinors: `0 ↦ (1, 0, 0, 0)ᵀ` ($\mathfrak{a} = 1$, $+e_z$)
and `1 ↦ (0, 1, 0, 0)ᵀ` ($\mathfrak{a} = 2$, $-e_z$) (L1160–1161). -/
def diracRestSpinorU (s : Fin 2) : Fin 2 ⊕ Fin 2 → ℂ :=
  Sum.elim (Pi.single s 1) 0

/-- Rest-frame negative-energy reference spinors: `0 ↦ (0, 0, 0, 1)ᵀ` ($\mathfrak{a} = 3$, $+e_z$)
and `1 ↦ (0, 0, 1, 0)ᵀ` ($\mathfrak{a} = 4$, $-e_z$) (L1166–1167). -/
def diracRestSpinorV (s : Fin 2) : Fin 2 ⊕ Fin 2 → ℂ :=
  Sum.elim 0 (if s = 0 then ![0, 1] else ![1, 0])

/-- Exact normalization factor $N_{\mathbf{p}} = \sqrt{\frac{2m}{E_{\mathbf{p}} + m}}$
giving $\bar{u}u = -\bar{v}v = 1$ (correcting the missing factor of $2$ in L1169). -/
noncomputable def diracNormFactor (p : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  Real.sqrt (2 * m / (diracEnergy p m + m))

/-- Printed normalization factor $N_{\mathbf{p}}^{\mathrm{printed}} =
\sqrt{\frac{m}{E_{\mathbf{p}} + m}}$ in `main.tex:1169` (used to demonstrate Formalization note 4).
-/
noncomputable def diracPrintedNormFactor (p : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  Real.sqrt (m / (diracEnergy p m + m))

/-- Boosted positive-energy electron bispinor $u(\mathbf{p}, s) = N_{\mathbf{p}}
\Pi_{\mathbf{p}} u(0, s)$ (L1159). -/
noncomputable def diracSpinorU (p : Fin 3 → ℝ) (m : ℝ) (s : Fin 2) : Fin 2 ⊕ Fin 2 → ℂ :=
  (diracNormFactor p m : ℂ) • (diracProj (diracEnergy p m : ℂ) p m *ᵥ diracRestSpinorU s)

/-- Boosted negative-energy bispinor $v(\mathbf{p}, s) = N_{\mathbf{p}}
\Pi_{\mathbf{p}} v(0, s)$ with $p_0 = -E_{\mathbf{p}}$ (L1165). -/
noncomputable def diracSpinorV (p : Fin 3 → ℝ) (m : ℝ) (s : Fin 2) : Fin 2 ⊕ Fin 2 → ℂ :=
  (diracNormFactor p m : ℂ) • (diracProj (-(diracEnergy p m : ℂ)) p m *ᵥ diracRestSpinorV s)

/-- Dirac conjugate inner product $\bar{\psi}_1 \psi_2 = \psi_1^\dagger \gamma^0 \psi_2$
(L1168). -/
noncomputable def diracBarInner (ψ₁ ψ₂ : Fin 2 ⊕ Fin 2 → ℂ) : ℂ :=
  star ψ₁ ⬝ᵥ (diracGammaStd 0 *ᵥ ψ₂)

/-- Positive-energy spinors `diracSpinorU p m s` are eigenvectors of `diracHam p m` with
eigenvalue $+E_{\mathbf{p}}$. -/
theorem diracSpinorU_isEigenvector (p : Fin 3 → ℝ) (m : ℝ) (s : Fin 2) :
    diracHam p m *ᵥ diracSpinorU p m s = (diracEnergy p m : ℂ) • diracSpinorU p m s := by
  rw [diracSpinorU, Matrix.mulVec_smul,
    diracProj_mulVec_isEigenvector p m (by rw [← Complex.ofReal_pow]), smul_comm]

/-- Negative-energy spinors `diracSpinorV p m s` are eigenvectors of `diracHam p m` with
eigenvalue $-E_{\mathbf{p}}$. -/
theorem diracSpinorV_isEigenvector (p : Fin 3 → ℝ) (m : ℝ) (s : Fin 2) :
    diracHam p m *ᵥ diracSpinorV p m s = (-(diracEnergy p m : ℂ)) • diracSpinorV p m s := by
  rw [diracSpinorV, Matrix.mulVec_smul,
    diracProj_mulVec_isEigenvector p m (by rw [neg_sq, ← Complex.ofReal_pow]), smul_comm]

private lemma diracNormFactor_sq_div {p : Fin 3 → ℝ} {m : ℝ} (hm : 0 < m) :
    (diracNormFactor p m : ℂ) ^ 2 * ((diracEnergy p m : ℂ) + (m : ℂ)) / (2 * (m : ℂ)) = 1 := by
  have hEpos : 0 < diracEnergy p m := diracEnergy_pos_of_pos p hm
  have hEm : 0 < diracEnergy p m + m := by linarith
  have hsq : diracNormFactor p m ^ 2 = 2 * m / (diracEnergy p m + m) := by
    rw [diracNormFactor, Real.sq_sqrt (div_nonneg (by positivity) hEm.le)]
  have hC : (diracNormFactor p m : ℂ) ^ 2 = 2 * (m : ℂ) / ((diracEnergy p m : ℂ) + (m : ℂ)) := by
    rw [← Complex.ofReal_pow, hsq]
    push_cast
    rfl
  have hEmC : (diracEnergy p m : ℂ) + (m : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hEm.ne'
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [hC]
  field_simp [hEmC, hmC]

private lemma diracProj_fromBlocks_mulVec_elim (p₀ : ℂ) (p : Fin 3 → ℝ) (m : ℝ)
    (u₀ u₁ : Fin 2 → ℂ) :
    diracProj p₀ p m *ᵥ Sum.elim u₀ u₁ =
      (2 * (m : ℂ))⁻¹ • Sum.elim
        ((p₀ + (m : ℂ)) • u₀ - TauCeti.pauli p *ᵥ u₁)
        (TauCeti.pauli p *ᵥ u₀ + ((m : ℂ) - p₀) • u₁) := by
  rw [diracProj_def, Matrix.smul_mulVec, diracSlash_eq_fromBlocks, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add, fromBlocks_mulVec_elim]
  congr 1
  ext (i | i) <;>
    simp [smul_zero, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg, add_smul, neg_smul, add_comm]

private lemma pauli_norm_mulVec (p : Fin 3 → ℝ) (u₁ u₂ : Fin 2 → ℂ) :
    (TauCeti.pauli p *ᵥ u₁) ⬝ᵥ (star (TauCeti.pauli p *ᵥ u₂)) =
      ((p ⬝ᵥ p : ℝ) : ℂ) * (u₁ ⬝ᵥ star u₂) := by
  have hstar : star (TauCeti.pauli p *ᵥ u₂) = (star u₂) ᵥ* TauCeti.pauli p := by
    rw [Matrix.star_mulVec, (TauCeti.isHermitian_pauli p).eq]
  rw [hstar, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    TauCeti.pauli_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (star u₂)]

private lemma star_sum_elim {α β R : Type*} [Star R] (f : α → R) (g : β → R) :
    star (Sum.elim f g) = Sum.elim (star f) (star g) := by
  ext (i | i) <;> rfl

private lemma star_diracEnergy_add_mass (p : Fin 3 → ℝ) (m : ℝ) :
    star ((diracEnergy p m : ℂ) + (m : ℂ)) = (diracEnergy p m : ℂ) + (m : ℂ) := by
  rw [← Complex.ofReal_add, Complex.star_def, Complex.conj_ofReal]

private lemma diracSpinorU_eq_elim (p : Fin 3 → ℝ) (m : ℝ) (s : Fin 2) :
    diracSpinorU p m s = ((diracNormFactor p m : ℂ) * (2 * (m : ℂ))⁻¹) •
      Sum.elim (((diracEnergy p m : ℂ) + (m : ℂ)) • Pi.single s (1 : ℂ))
        (TauCeti.pauli p *ᵥ Pi.single s (1 : ℂ)) := by
  rw [diracSpinorU, diracRestSpinorU, diracProj_fromBlocks_mulVec_elim, smul_smul]
  simp only [Matrix.mulVec_zero, sub_zero, smul_zero, add_zero]

private lemma diracSpinorV_eq_elim (p : Fin 3 → ℝ) (m : ℝ) (s : Fin 2) :
    diracSpinorV p m s = ((diracNormFactor p m : ℂ) * (2 * (m : ℂ))⁻¹) •
      Sum.elim (-(TauCeti.pauli p *ᵥ (if s = 0 then ![0, 1] else ![1, 0])))
        (((diracEnergy p m : ℂ) + (m : ℂ)) • (if s = 0 then ![0, 1] else ![1, 0])) := by
  rw [diracSpinorV, diracRestSpinorV, diracProj_fromBlocks_mulVec_elim, smul_smul]
  simp only [smul_zero, zero_sub, Matrix.mulVec_zero, zero_add, sub_neg_eq_add]
  rw [add_comm (m : ℂ)]

/-- **Section 4.4, Example 3 (L1168, sharp normalization)**:
$\bar{u}(\mathbf{p}, s_1) u(\mathbf{p}, s_2) = \delta_{s_1 s_2}$ for all $\mathbf{p} \in
\mathbb{R}^3$ and $m > 0$. -/
theorem diracSpinorU_barInner (p : Fin 3 → ℝ) {m : ℝ} (hm : 0 < m) (s₁ s₂ : Fin 2) :
    diracBarInner (diracSpinorU p m s₁) (diracSpinorU p m s₂) = if s₁ = s₂ then 1 else 0 := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hNsq := diracNormFactor_sq_div (p := p) hm
  have hEsq : (diracEnergy p m : ℂ) ^ 2 - ((p ⬝ᵥ p : ℝ) : ℂ) = (m : ℂ) ^ 2 := by
    have h := congrArg Complex.ofReal (diracEnergy_sq p m)
    push_cast at h
    linear_combination h
  rw [diracBarInner, diracSpinorU_eq_elim, diracSpinorU_eq_elim, Matrix.mulVec_smul,
    dotProduct_smul, star_smul, smul_dotProduct, star_real_mul_two_mul_inv, diracGammaStd_zero,
    star_sum_elim, fromBlocks_mulVec_elim]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, add_zero, zero_add,
    elim_dotProduct_elim, star_smul, smul_dotProduct, dotProduct_smul, dotProduct_neg,
    star_diracEnergy_add_mass, smul_eq_mul]
  have hlower :
      star (TauCeti.pauli p *ᵥ Pi.single s₁ (1 : ℂ)) ⬝ᵥ (TauCeti.pauli p *ᵥ Pi.single s₂ 1) =
        ((p ⬝ᵥ p : ℝ) : ℂ) * (star (Pi.single s₁ (1 : ℂ)) ⬝ᵥ Pi.single s₂ 1) := by
    have h := pauli_norm_mulVec p (Pi.single s₂ (1 : ℂ)) (Pi.single s₁ (1 : ℂ))
    rw [dotProduct_comm, h, dotProduct_comm (Pi.single s₂ (1 : ℂ))]
  have hdot : star (Pi.single s₁ (1 : ℂ)) ⬝ᵥ Pi.single s₂ (1 : ℂ) =
      if s₁ = s₂ then 1 else 0 := by
    fin_cases s₁ <;> fin_cases s₂ <;> simp [dotProduct, Fin.sum_univ_two]
  rw [hlower, hdot]
  set E : ℂ := (diracEnergy p m : ℂ)
  set N : ℂ := (diracNormFactor p m : ℂ)
  have hEmC : E + (m : ℂ) ≠ 0 := by
    dsimp only [E]
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [diracEnergy_pos_of_pos p hm])
  have hfact :
      (N * (2 * (m : ℂ))⁻¹) * (N * (2 * (m : ℂ))⁻¹) *
        ((E + (m : ℂ)) * ((E + (m : ℂ)) * (if s₁ = s₂ then (1 : ℂ) else 0)) +
          -(((p ⬝ᵥ p : ℝ) : ℂ) * (if s₁ = s₂ then (1 : ℂ) else 0))) =
      (N ^ 2 * (E + (m : ℂ)) / (2 * (m : ℂ))) *
        ((E ^ 2 - ((p ⬝ᵥ p : ℝ) : ℂ) + 2 * (m : ℂ) * E + (m : ℂ) ^ 2) /
          (2 * (m : ℂ) * (E + (m : ℂ)))) * (if s₁ = s₂ then (1 : ℂ) else 0) := by
    field_simp [hmC, hEmC]
    ring
  rw [← mul_assoc, hfact, hNsq, hEsq, one_mul]
  have h2m : (m : ℂ) ^ 2 + 2 * (m : ℂ) * E + (m : ℂ) ^ 2 = 2 * (m : ℂ) * (E + (m : ℂ)) := by ring
  rw [h2m, div_self (mul_ne_zero (mul_ne_zero two_ne_zero hmC) hEmC), one_mul]

/-- **Section 4.4, Example 3 (L1168, sharp normalization)**:
$\bar{v}(\mathbf{p}, s_1) v(\mathbf{p}, s_2) = -\delta_{s_1 s_2}$ for all $\mathbf{p} \in
\mathbb{R}^3$ and $m > 0$. -/
theorem diracSpinorV_barInner (p : Fin 3 → ℝ) {m : ℝ} (hm : 0 < m) (s₁ s₂ : Fin 2) :
    diracBarInner (diracSpinorV p m s₁) (diracSpinorV p m s₂) = if s₁ = s₂ then -1 else 0 := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hNsq := diracNormFactor_sq_div (p := p) hm
  have hEsq : (diracEnergy p m : ℂ) ^ 2 - ((p ⬝ᵥ p : ℝ) : ℂ) = (m : ℂ) ^ 2 := by
    have h := congrArg Complex.ofReal (diracEnergy_sq p m)
    push_cast at h
    linear_combination h
  let w : Fin 2 → Fin 2 → ℂ := fun s ↦ if s = 0 then ![0, 1] else ![1, 0]
  rw [diracBarInner, diracSpinorV_eq_elim, diracSpinorV_eq_elim, Matrix.mulVec_smul,
    dotProduct_smul, star_smul, smul_dotProduct, star_real_mul_two_mul_inv, diracGammaStd_zero,
    star_sum_elim, fromBlocks_mulVec_elim]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, add_zero, zero_add,
    elim_dotProduct_elim, star_neg, neg_dotProduct, dotProduct_neg, neg_neg, star_smul,
    smul_dotProduct, dotProduct_smul, star_diracEnergy_add_mass, smul_eq_mul]
  change ((diracNormFactor p m : ℂ) * (2 * (m : ℂ))⁻¹) *
    (((diracNormFactor p m : ℂ) * (2 * (m : ℂ))⁻¹) *
      (star (TauCeti.pauli p *ᵥ w s₁) ⬝ᵥ (TauCeti.pauli p *ᵥ w s₂) +
        -(((diracEnergy p m : ℂ) + (m : ℂ)) *
          (((diracEnergy p m : ℂ) + (m : ℂ)) * (star (w s₁) ⬝ᵥ w s₂))))) = _
  have hupper :
      star (TauCeti.pauli p *ᵥ w s₁) ⬝ᵥ (TauCeti.pauli p *ᵥ w s₂) =
        ((p ⬝ᵥ p : ℝ) : ℂ) * (star (w s₁) ⬝ᵥ w s₂) := by
    have h := pauli_norm_mulVec p (w s₂) (w s₁)
    rw [dotProduct_comm, h, dotProduct_comm (w s₂)]
  have hdot : star (w s₁) ⬝ᵥ w s₂ = if s₁ = s₂ then 1 else 0 := by
    fin_cases s₁ <;> fin_cases s₂ <;> simp [w, dotProduct, Fin.sum_univ_two]
  rw [hupper, hdot]
  set E : ℂ := (diracEnergy p m : ℂ)
  set N : ℂ := (diracNormFactor p m : ℂ)
  have hEmC : E + (m : ℂ) ≠ 0 := by
    dsimp only [E]
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [diracEnergy_pos_of_pos p hm])
  have hfact :
      (N * (2 * (m : ℂ))⁻¹) * (N * (2 * (m : ℂ))⁻¹) *
        (((p ⬝ᵥ p : ℝ) : ℂ) * (if s₁ = s₂ then (1 : ℂ) else 0) +
          -((E + (m : ℂ)) * ((E + (m : ℂ)) * (if s₁ = s₂ then (1 : ℂ) else 0)))) =
      -(N ^ 2 * (E + (m : ℂ)) / (2 * (m : ℂ))) *
        ((E ^ 2 - ((p ⬝ᵥ p : ℝ) : ℂ) + 2 * (m : ℂ) * E + (m : ℂ) ^ 2) /
          (2 * (m : ℂ) * (E + (m : ℂ)))) * (if s₁ = s₂ then (1 : ℂ) else 0) := by
    field_simp [hmC, hEmC]
    ring
  rw [← mul_assoc, hfact, hNsq, hEsq]
  have h2m : (m : ℂ) ^ 2 + 2 * (m : ℂ) * E + (m : ℂ) ^ 2 = 2 * (m : ℂ) * (E + (m : ℂ)) := by ring
  rw [h2m, div_self (mul_ne_zero (mul_ne_zero two_ne_zero hmC) hEmC)]
  simp

/-- Positive-energy spinors `diracSpinorU p m s₁` and negative-energy spinors
`diracSpinorV p m s₂` are mutually Hermitian-orthogonal. -/
theorem diracSpinorU_orthogonal_diracSpinorV (p : Fin 3 → ℝ) (m : ℝ) (s₁ s₂ : Fin 2) :
    star (diracSpinorU p m s₁) ⬝ᵥ diracSpinorV p m s₂ = 0 := by
  rw [diracSpinorU_eq_elim, diracSpinorV_eq_elim, dotProduct_smul, star_smul, smul_dotProduct,
    star_real_mul_two_mul_inv, star_sum_elim, elim_dotProduct_elim]
  simp only [star_smul, smul_dotProduct, dotProduct_neg, dotProduct_smul,
    star_diracEnergy_add_mass, smul_eq_mul]
  have h1 : star (Pi.single s₁ (1 : ℂ)) ⬝ᵥ
        (TauCeti.pauli p *ᵥ (if s₂ = 0 then ![0, 1] else ![1, 0])) =
      star (TauCeti.pauli p *ᵥ Pi.single s₁ (1 : ℂ)) ⬝ᵥ
        (if s₂ = 0 then ![0, 1] else ![1, 0]) := by
    rw [Matrix.star_mulVec, (TauCeti.isHermitian_pauli p).eq, Matrix.dotProduct_mulVec]
  rw [h1]
  ring

/-- Spin-up and spin-down positive-energy spinors are Hermitian-orthogonal. -/
theorem diracSpinorU_orthogonal (p : Fin 3 → ℝ) (m : ℝ) :
    star (diracSpinorU p m 0) ⬝ᵥ diracSpinorU p m 1 = 0 := by
  rw [diracSpinorU_eq_elim, diracSpinorU_eq_elim, dotProduct_smul, star_smul, smul_dotProduct,
    star_real_mul_two_mul_inv, star_sum_elim, elim_dotProduct_elim]
  simp only [star_smul, smul_dotProduct, dotProduct_smul, star_diracEnergy_add_mass, smul_eq_mul]
  have h1 : star (Pi.single (0 : Fin 2) (1 : ℂ)) ⬝ᵥ Pi.single (1 : Fin 2) (1 : ℂ) = 0 := by
    simp [dotProduct]
  have h2 : star (TauCeti.pauli p *ᵥ Pi.single (0 : Fin 2) (1 : ℂ)) ⬝ᵥ
      (TauCeti.pauli p *ᵥ Pi.single (1 : Fin 2) (1 : ℂ)) = 0 := by
    rw [dotProduct_comm, pauli_norm_mulVec, dotProduct_comm (Pi.single (1 : Fin 2) (1 : ℂ)), h1,
      mul_zero]
  rw [h1, h2]
  simp

/-- Spin-up and spin-down negative-energy spinors are Hermitian-orthogonal. -/
theorem diracSpinorV_orthogonal (p : Fin 3 → ℝ) (m : ℝ) :
    star (diracSpinorV p m 0) ⬝ᵥ diracSpinorV p m 1 = 0 := by
  rw [diracSpinorV_eq_elim, diracSpinorV_eq_elim, dotProduct_smul, star_smul, smul_dotProduct,
    star_real_mul_two_mul_inv, star_sum_elim, elim_dotProduct_elim]
  simp only [star_neg, neg_dotProduct, dotProduct_neg, neg_neg, star_smul, smul_dotProduct,
    dotProduct_smul, star_diracEnergy_add_mass, smul_eq_mul, Fin.isValue, ↓reduceIte, one_ne_zero]
  have h1 : star ![0, (1 : ℂ)] ⬝ᵥ ![1, (0 : ℂ)] = 0 := by simp [dotProduct, Fin.sum_univ_two]
  have h2 : star (TauCeti.pauli p *ᵥ ![0, (1 : ℂ)]) ⬝ᵥ (TauCeti.pauli p *ᵥ ![1, (0 : ℂ)]) = 0 := by
    rw [dotProduct_comm, pauli_norm_mulVec, dotProduct_comm ![1, (0 : ℂ)], h1, mul_zero]
  rw [h1, h2]
  simp

/-- Charge conjugation matrix $C = i \gamma^2 \gamma^0$ in the standard Dirac–Pauli
representation (L1171–1174). -/
noncomputable def diracChargeConjMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Complex.I • (diracGammaStd 2 * diracGammaStd 0)

/-- Charge conjugation maps `star (diracSpinorU p m 0)` to `diracSpinorV p m 0`, and
`star (diracSpinorU p m 1)` to `-diracSpinorV p m 1`. -/
theorem diracChargeConj_diracSpinorU (p : Fin 3 → ℝ) (m : ℝ) :
    diracChargeConjMatrix *ᵥ star (diracSpinorU p m 0) = diracSpinorV p m 0 ∧
      diracChargeConjMatrix *ᵥ star (diracSpinorU p m 1) = -diracSpinorV p m 1 := by
  have hC : diracChargeConjMatrix =
      Matrix.fromBlocks 0 !![(0 : ℂ), -1; 1, 0] !![(0 : ℂ), -1; 1, 0] 0 := by
    rw [diracChargeConjMatrix, show (2 : Fin 4) = Fin.succ 1 from rfl, diracGammaStd_succ 1,
      diracGammaStd_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
    simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one, Matrix.mul_neg, smul_zero]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
  have hConjPauli : ∀ u : Fin 2 → ℂ,
      !![(0 : ℂ), -1; 1, 0] *ᵥ star (TauCeti.pauli p *ᵥ u) =
        -(TauCeti.pauli p *ᵥ (!![(0 : ℂ), -1; 1, 0] *ᵥ star u)) := fun u ↦ by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply] <;>
      ring
  have hConjSpin0 : !![(0 : ℂ), -1; 1, 0] *ᵥ star (Pi.single (0 : Fin 2) (1 : ℂ)) = ![0, 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hConjSpin1 : !![(0 : ℂ), -1; 1, 0] *ᵥ star (Pi.single (1 : Fin 2) (1 : ℂ)) = -![1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hu : ∀ s : Fin 2, star (diracSpinorU p m s) =
      ((diracNormFactor p m : ℂ) * (2 * (m : ℂ))⁻¹) •
        Sum.elim (((diracEnergy p m : ℂ) + (m : ℂ)) • star (Pi.single s (1 : ℂ)))
          (star (TauCeti.pauli p *ᵥ Pi.single s (1 : ℂ))) := fun s ↦ by
    rw [diracSpinorU_eq_elim, star_smul, star_sum_elim, star_smul, star_real_mul_two_mul_inv,
      star_diracEnergy_add_mass]
  constructor
  · rw [hu 0, hC, Matrix.mulVec_smul, fromBlocks_mulVec_elim]
    simp only [Matrix.zero_mulVec, smul_zero, zero_add, add_zero, Matrix.mulVec_smul]
    rw [hConjPauli, hConjSpin0, diracSpinorV_eq_elim]
    simp only [↓reduceIte]
  · rw [hu 1, hC, Matrix.mulVec_smul, fromBlocks_mulVec_elim]
    simp only [Matrix.zero_mulVec, smul_zero, zero_add, add_zero, Matrix.mulVec_smul]
    rw [hConjPauli, hConjSpin1, Matrix.mulVec_neg, neg_neg, diracSpinorV_eq_elim, ← smul_neg]
    congr 1
    ext (i | i) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Fin.isValue, one_ne_zero, ↓reduceIte, neg_neg]
    ring

/-- Physical positron bispinor obtained by substituting $p_\mu \to -p_\mu$ and $s_\mu \to -s_\mu$
in the negative-energy formula (L1171–1174). -/
noncomputable def diracPositronSpinor (p : Fin 3 → ℝ) (m : ℝ) (s : Fin 2) :
    Fin 2 ⊕ Fin 2 → ℂ :=
  (diracNormFactor p m : ℂ) •
    (diracProj (-(diracEnergy p m : ℂ)) (-p) m *ᵥ diracRestSpinorV (1 - s))

/-- The positron bispinor solves $(\hat{p} + m) v(p, s) = 0$ with physical 4-momentum
$p_0 = +E_{\mathbf{p}}$. -/
theorem diracPositronSpinor_equation (p : Fin 3 → ℝ) (m : ℝ) (s : Fin 2) :
    (diracSlash (diracEnergy p m : ℂ) p + (m : ℂ) • 1) *ᵥ diracPositronSpinor p m s = 0 := by
  have hneg : diracSlash (-(diracEnergy p m : ℂ)) (-p) = -diracSlash (diracEnergy p m : ℂ) p := by
    rw [diracSlash_eq_fromBlocks, diracSlash_eq_fromBlocks, map_neg, neg_neg, Matrix.fromBlocks_neg]
    simp [neg_smul]
  rw [diracPositronSpinor, diracProj_def, Matrix.mulVec_smul, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hneg]
  have hprod : (diracSlash (diracEnergy p m : ℂ) p + (m : ℂ) • 1) *
      (-diracSlash (diracEnergy p m : ℂ) p + (m : ℂ) • 1) = 0 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← sq, diracSlash_sq]
    rw [← Complex.ofReal_pow, diracEnergy_sq]
    ext (i | i) (j | j) <;>
      simp [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] <;>
      ring
  rw [hprod, Matrix.zero_mulVec, smul_zero, smul_zero]

/-- **Formalization note 4 counterexample (`arXiv:2406.16340v1`, Section 4.4, Example 3,
L1168–1169)**: At rest ($\mathbf{p} = 0$) with $m = 1$ ($E_0 = 1$), the printed factor
$N_{\mathbf{p}}^{\mathrm{printed}} = \sqrt{m / (E_{\mathbf{p}} + m)} = 1/\sqrt{2}$ gives
$\bar{u}u = 1/2 \ne 1$ and $\bar{v}v = -1/2 \ne -1$, whereas the corrected factor
$N_{\mathbf{p}} = \sqrt{2m / (E_{\mathbf{p}} + m)} = 1$ yields $\bar{u}u = -\bar{v}v = 1$. -/
theorem diracPrintedNorm_counterexample :
    let p : Fin 3 → ℝ := 0
    let m : ℝ := 1
    let uPrint : Fin 2 ⊕ Fin 2 → ℂ :=
      (diracPrintedNormFactor p m : ℂ) •
        (diracProj (diracEnergy p m : ℂ) p m *ᵥ diracRestSpinorU 0)
    let vPrint : Fin 2 ⊕ Fin 2 → ℂ :=
      (diracPrintedNormFactor p m : ℂ) •
        (diracProj (-(diracEnergy p m : ℂ)) p m *ᵥ diracRestSpinorV 0)
    diracBarInner uPrint uPrint = (2 : ℂ)⁻¹ ∧
      diracBarInner uPrint uPrint ≠ 1 ∧
      diracBarInner vPrint vPrint = -(2 : ℂ)⁻¹ ∧
      diracBarInner vPrint vPrint ≠ -1 ∧
      diracBarInner (diracSpinorU p m 0) (diracSpinorU p m 0) = 1 ∧
      diracBarInner (diracSpinorV p m 0) (diracSpinorV p m 0) = -1 := by
  intro p m uPrint vPrint
  have hE : diracEnergy p m = 1 := by simp [diracEnergy, p, m]
  have hNsq : (diracPrintedNormFactor p m : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    have hreal : diracPrintedNormFactor p m ^ 2 = 2⁻¹ := by
      rw [diracPrintedNormFactor, hE]
      norm_num [m]
    rw [← Complex.ofReal_pow, hreal]
    norm_num
  have huEq : uPrint = (diracPrintedNormFactor p m : ℂ) • diracRestSpinorU 0 := by
    dsimp only [uPrint]
    rw [diracRestSpinorU, diracProj_fromBlocks_mulVec_elim]
    congr 1
    ext (i | i) <;> fin_cases i <;> simp [hE, m, p]; norm_num
  have hvEq : vPrint = (diracPrintedNormFactor p m : ℂ) • diracRestSpinorV 0 := by
    dsimp only [vPrint]
    rw [diracRestSpinorV, diracProj_fromBlocks_mulVec_elim]
    congr 1
    ext (i | i) <;> fin_cases i <;> simp [hE, m, p]; norm_num
  have hbu : diracBarInner uPrint uPrint = (2 : ℂ)⁻¹ := by
    rw [diracBarInner, huEq, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
      Complex.star_def, Complex.conj_ofReal]
    simp only [smul_eq_mul]
    rw [← mul_assoc, ← sq, hNsq]
    have hd : star (diracRestSpinorU 0) ⬝ᵥ (diracGammaStd 0 *ᵥ diracRestSpinorU 0) = 1 := by
      rw [diracRestSpinorU, diracGammaStd_zero, fromBlocks_mulVec_elim]
      simp [dotProduct, Fin.sum_univ_two]
    rw [hd, mul_one]
  have hbv : diracBarInner vPrint vPrint = -(2 : ℂ)⁻¹ := by
    rw [diracBarInner, hvEq, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
      Complex.star_def, Complex.conj_ofReal]
    simp only [smul_eq_mul]
    rw [← mul_assoc, ← sq, hNsq]
    have hd : star (diracRestSpinorV 0) ⬝ᵥ (diracGammaStd 0 *ᵥ diracRestSpinorV 0) = -1 := by
      rw [diracRestSpinorV, diracGammaStd_zero, fromBlocks_mulVec_elim]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hd, mul_neg_one]
  refine ⟨hbu, by rw [hbu]; norm_num, hbv, by rw [hbv]; norm_num, ?_, ?_⟩
  · simpa using diracSpinorU_barInner p zero_lt_one 0 0
  · simpa using diracSpinorV_barInner p zero_lt_one 0 0

/-- Joint non-vacuity instantiation of `theorem3_degenerate_eigenvectors` on the genuinely
non-diagonal Hermitian Dirac Hamiltonian `diracHam ![1, 2, 3] 1` ($n = 4, s = 2$). -/
theorem diracHam_theorem3_instantiation :
    let p : Fin 3 → ℝ := ![1, 2, 3]
    let m : ℝ := 1
    let H := diracHam p m
    let hH := diracHam_isHermitian p m
    ∃ d : Fin 2 ⊕ Fin 2, 1 < algMult H (hH.eigenvalues d : ℂ) ∧
      algMult H (hH.eigenvalues d : ℂ) = 2 ∧
      (psiMat H 2 (hH.eigenvalues d : ℂ)).rank = 2 := by
  intro p m H hH
  obtain ⟨d, hd⟩ : ∃ d : Fin 2 ⊕ Fin 2, hH.eigenvalues d = diracEnergy p m := by
    have hroot : (diracEnergy p m : ℂ) ∈ H.charpoly.roots := by
      rw [Polynomial.mem_roots (Matrix.charpoly_monic H).ne_zero, Polynomial.IsRoot.def,
        diracHam_charpoly]
      simp
    rw [hH.roots_charpoly_eq_eigenvalues] at hroot
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hroot
    obtain ⟨d, hd⟩ := hroot
    exact ⟨d, Complex.ofReal_injective hd⟩
  have hm : algMult H (hH.eigenvalues d : ℂ) = 2 := by
    rw [hd]
    exact algMult_diracHam_eig (Or.inr one_ne_zero) (Sum.inl 0)
  have hrank := psiMat_rank_eq_algMult hH d
  change (psiMat H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ)).rank = _ at hrank
  rw [hm] at hrank
  exact ⟨d, by omega, hm, hrank⟩

/-- Joint non-vacuity instantiation of `theorem2_degenerate_complements` and
`theorem3_degenerate_eigenvectors` on the genuinely non-diagonal Hermitian Dirac Hamiltonian
`diracHam ![1, 2, 3] 1` ($n = 4, s = 2$). -/
theorem diracHam_theorem2_instantiation :
    let p : Fin 3 → ℝ := ![1, 2, 3]
    let m : ℝ := 1
    let H := diracHam p m
    ∃ (hH : H.IsHermitian) (d : Fin 2 ⊕ Fin 2),
      H (Sum.inl 0) (Sum.inr 0) ≠ 0 ∧
      1 < algMult H (hH.eigenvalues d : ℂ) ∧
      algMult H (hH.eigenvalues d : ℂ) = 2 ∧
      (charMat H (hH.eigenvalues d : ℂ)).det = 0 ∧
      psiMat H 1 (hH.eigenvalues d : ℂ) = 0 ∧
      (∀ r q : ℕ, r < 2 → ∀ j i : Fin q → Fin 2 ⊕ Fin 2,
        psiTensor H r (hH.eigenvalues d : ℂ) j i = 0) ∧
      (psiMat H 2 (hH.eigenvalues d : ℂ)).rank = 2 := by
  intro p m H
  have hH : H.IsHermitian := diracHam_isHermitian p m
  have hnonDiag : H (Sum.inl 0) (Sum.inr 0) ≠ 0 := by
    simp only [H, diracHam_eq_fromBlocks, Matrix.fromBlocks_apply₁₂, TauCeti.pauli_apply, p,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Complex.ofReal_ofNat]
    norm_num
  obtain ⟨d, hd⟩ : ∃ d : Fin 2 ⊕ Fin 2, hH.eigenvalues d = diracEnergy p m := by
    have hroot : (diracEnergy p m : ℂ) ∈ H.charpoly.roots := by
      rw [Polynomial.mem_roots (Matrix.charpoly_monic H).ne_zero, Polynomial.IsRoot.def,
        diracHam_charpoly]
      simp
    rw [hH.roots_charpoly_eq_eigenvalues] at hroot
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hroot
    obtain ⟨d, hd⟩ := hroot
    exact ⟨d, Complex.ofReal_injective hd⟩
  have hm : algMult H (hH.eigenvalues d : ℂ) = 2 := by
    rw [hd]
    exact algMult_diracHam_eig (Or.inr one_ne_zero) (Sum.inl 0)
  have hm_gt : 1 < algMult H (hH.eigenvalues d : ℂ) := by omega
  have hthm2 := theorem2_degenerate_complements hH d hm_gt
  have hthm3 := theorem3_degenerate_eigenvectors hH d hm_gt
  have hrank : (psiMat H 2 (hH.eigenvalues d : ℂ)).rank = 2 := by
    have hr := hthm3.2.1.2.2.1
    change (psiMat H (algMult H (hH.eigenvalues d : ℂ)) (hH.eigenvalues d : ℂ)).rank =
      algMult H (hH.eigenvalues d : ℂ) at hr
    rwa [hm] at hr
  refine ⟨hH, d, hnonDiag, hm_gt, hm, hthm2.2.1, hthm2.2.2.1, ?_, hrank⟩
  intro r q hr j i
  exact hthm2.2.2.2 r q (hm.symm ▸ hr) j i

end

end Papers.arxiv_2406_16340
