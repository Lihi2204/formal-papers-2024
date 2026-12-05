module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eda Yilmaz, Georgii Oblapenko, Manuel
   Torrilhon, "On Nonlinear Closures for Moment Equations Based on Orthogonal Polynomials",
   arXiv:2407.05894, https://arxiv.org/abs/2407.05894, DOI: https://doi.org/10.1137/24m1679069.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05894.StructurePreserving
public import Papers.arxiv_2407_05894.Interlacing
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis

/-!
# Gramian Orthogonal Polynomials, Schur Reductions, and Moment-Gradient Identities

This module formalizes Section 4 and the orthogonal-polynomial, Schur-reduction, three-term
recurrence, moment-gradient, and Hermite identities used across Sections 5–7 and Appendix B of
Eda Yilmaz, Georgii Oblapenko, and Manuel Torrilhon, *On Nonlinear Closures for Moment Equations
Based on Orthogonal Polynomials* (`arXiv:2407.05894`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_05894.momentSlice`, `monomialVec`, `gramianOrthPoly`, `gramianDetMatrix`,
  `gramianDetPoly`, `gramianDetPoly_eq_gramianOrthPoly`, `eq_gramianOrthPoly_of_monic_of_orth`.
* `Papers.arxiv_2407_05894.sigmaDiag`, `sigmaSuper`, `sigmaSkip`, `tildeOrthPoly`,
  `sigmaDiag_pos_of_mem_realizableMoments`, `gramianOrthPoly_succ_eq_tildeOrthPoly_sub`.
* `Papers.arxiv_2407_05894.gramianThreeTermAlpha`, `gramianThreeTermBeta`,
  `gramianOrthPoly_eq_monicThreeTerm`, `exists_strictMono_roots_gramianOrthPoly`.
* `Papers.arxiv_2407_05894.momentGradPoly`, `momentGradPoly_dotProduct_gramianSubmatrix_inv`,
  `momentGradPoly_sigmaDiag`, `momentGradPoly_sigmaSuper`, `momentGradPoly_sigmaSkip`.
* `Papers.arxiv_2407_05894.hermiteℝ_comp_neg_X`, `gramianOrthPoly_stdGaussian_eq_hermiteℝ`,
  `sigmaDiag_stdGaussian`, `sigmaSuper_stdGaussian`, `sigmaSkip_stdGaussian`.

## Source correspondence

* Section 4 (`\label{subsec:OrthPoly}`, `\label{eq:orthopoly}`, `\label{eq:gram-representation}`,
  `\label{eq:pn-explicit}`): `momentSlice`, `gramianOrthPoly`, `gramianDetPoly`,
  `gramianDetPoly_eq_gramianOrthPoly`, `eq_gramianOrthPoly_of_monic_of_orth`.
* Sections 5–7 & Appendix B (`\label{eq:pn+1-explicit}`, `\label{eq:sigma_n,n}`,
  `\label{eq:sigma_n,n+1}`, `\label{eq:grad_sigma_nn+1}`, `\label{eq:grad_sigma_nn}`,
  `\label{eq:p_n+1-tilde}`, `\label{oddpn+1}`, `\label{eq:three-term-rec}`): `sigmaDiag`,
  `sigmaSuper`, `sigmaSkip`, `tildeOrthPoly`, `gramianThreeTermAlpha`, `gramianThreeTermBeta`,
  `momentGradPoly_sigmaDiag`, `momentGradPoly_sigmaSuper`, `momentGradPoly_sigmaSkip`.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Set Filter
open scoped Matrix Topology NNReal ENNReal

namespace Papers.arxiv_2407_05894

/-! ### Part 1: Moment Slices and Gramian Orthogonal Polynomials -/

private lemma snoc_castSucc_eq {M : ℕ} (u : Fin (M + 1) → ℝ) (x : ℝ) {k : ℕ} (hk : k < M + 1)
    (hk' : k < M + 2) : (Fin.snoc u x : Fin (M + 2) → ℝ) ⟨k, hk'⟩ = u ⟨k, hk⟩ := by
  rw [show (⟨k, hk'⟩ : Fin (M + 2)) = (⟨k, hk⟩ : Fin (M + 1)).castSucc from Fin.ext rfl,
    Fin.snoc_castSucc]

private lemma eval_sum_C_mul_X_pow (n : ℕ) (v : Fin n → ℝ) (c : ℝ) :
    (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).eval c =
      dotProduct (fun i : Fin n ↦ c ^ (i : ℕ)) v := by
  simp only [Polynomial.eval_finsetSum, dotProduct, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Contiguous slice $(u_{\mathrm{start}}, \dots, u_{\mathrm{start}+\mathrm{len}-1})$ of $u$. -/
def momentSlice {M : ℕ} (u : Fin (M + 1) → ℝ) (start len : ℕ) (h : start + len ≤ M + 1) :
    Fin len → ℝ := fun i ↦ u ⟨start + (i : ℕ), by omega⟩
/-- Definitional unfolding of `momentSlice`. -/
theorem momentSlice_def {M : ℕ} (u : Fin (M + 1) → ℝ) (start len : ℕ) (h : start + len ≤ M + 1) :
    momentSlice u start len h = fun i : Fin len ↦ u ⟨start + (i : ℕ), by omega⟩ := by rfl
/-- Coordinate evaluation of `momentSlice`. -/
@[simp, grind =] theorem momentSlice_apply {M : ℕ} (u : Fin (M + 1) → ℝ) (start len : ℕ)
    (h : start + len ≤ M + 1) (i : Fin len) :
    momentSlice u start len h i = u ⟨start + (i : ℕ), by omega⟩ := by rfl
/-- Congruence of `momentSlice` when two moment vectors agree on the sliced index range. -/
theorem momentSlice_congr {M₁ M₂ : ℕ} {u₁ : Fin (M₁ + 1) → ℝ} {u₂ : Fin (M₂ + 1) → ℝ}
    {start len : ℕ} (h₁ : start + len ≤ M₁ + 1) (h₂ : start + len ≤ M₂ + 1)
    (hu : ∀ k (hk : k < start + len), start ≤ k → u₁ ⟨k, by omega⟩ = u₂ ⟨k, by omega⟩) :
    momentSlice u₁ start len h₁ = momentSlice u₂ start len h₂ := by
  ext i; exact hu (start + (i : ℕ)) (by omega) (by omega)
/-- Appending an extra moment via `Fin.snoc` preserves `momentSlice` on the prefix. -/
@[simp, grind =] theorem momentSlice_snoc {M : ℕ} (u : Fin (M + 1) → ℝ) (x : ℝ) (start len : ℕ)
    (h : start + len ≤ M + 1) :
    momentSlice (Fin.snoc u x) start len (by omega) = momentSlice u start len h := by
  ext i; exact snoc_castSucc_eq u x (by omega) _

/-- Congruence of `gramianSubmatrix` when two moment vectors agree on indices `< 2 * m - 1`. -/
theorem gramianSubmatrix_congr {M₁ M₂ : ℕ} {u₁ : Fin (M₁ + 1) → ℝ} {u₂ : Fin (M₂ + 1) → ℝ}
    {m : ℕ} (hm₁ : 2 * m ≤ M₁ + 2) (hm₂ : 2 * m ≤ M₂ + 2)
    (hu : ∀ k (hk : k + 1 < 2 * m), u₁ ⟨k, by omega⟩ = u₂ ⟨k, by omega⟩) :
    gramianSubmatrix u₁ m hm₁ = gramianSubmatrix u₂ m hm₂ := by
  ext i j; simp only [gramianSubmatrix_apply]; exact hu ((i : ℕ) + (j : ℕ)) (by omega)
/-- Appending an extra moment via `Fin.snoc` preserves `gramianSubmatrix` on the prefix. -/
@[simp, grind =] theorem gramianSubmatrix_snoc {M : ℕ} (u : Fin (M + 1) → ℝ) (x : ℝ) (m : ℕ)
    (hm : 2 * m ≤ M + 2) :
    gramianSubmatrix (Fin.snoc u x) m (by omega) = gramianSubmatrix u m hm :=
  gramianSubmatrix_congr (by omega) hm fun _ _ ↦ snoc_castSucc_eq u x (by omega) _

/-- Vector of monomials $(1, X, \dots, X^{n-1}) \in \mathbb{R}[X]^n$. -/
noncomputable def monomialVec (n : ℕ) : Fin n → ℝ[X] := fun i ↦ Polynomial.X ^ (i : ℕ)
/-- Definitional unfolding of `monomialVec`. -/
theorem monomialVec_def (n : ℕ) : monomialVec n = fun i : Fin n ↦ Polynomial.X ^ (i : ℕ) := by rfl
/-- Entrywise formula for `monomialVec`. -/
@[simp, grind =] theorem monomialVec_apply (n : ℕ) (i : Fin n) :
    monomialVec n i = Polynomial.X ^ (i : ℕ) := by rfl

/-- Schur-complement Gramian orthogonal polynomial $p_n(X)$ for $2n \le M + 1$. -/
noncomputable def gramianOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ)
    (hn : 2 * n ≤ M + 1) : ℝ[X] :=
  let coeffVec := (gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega)
  Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (coeffVec i) * Polynomial.X ^ (i : ℕ)
/-- Definitional unfolding of `gramianOrthPoly`. -/
theorem gramianOrthPoly_def {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M + 1) :
    gramianOrthPoly u n hn = Polynomial.X ^ n - ∑ i : Fin n,
      Polynomial.C (((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega)) i) *
        Polynomial.X ^ (i : ℕ) := by rfl
/-- Pointwise evaluation of `gramianOrthPoly` at $c \in \mathbb{R}$. -/
theorem eval_gramianOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M + 1)
    (c : ℝ) : (gramianOrthPoly u n hn).eval c = c ^ n - dotProduct (fun i : Fin n ↦ c ^ (i : ℕ))
      ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega)) := by
  rw [gramianOrthPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    eval_sum_C_mul_X_pow]
/-- At order $n = 0$, `gramianOrthPoly` is the constant polynomial $1$. -/
@[simp, grind =] theorem gramianOrthPoly_zero {M : ℕ} (u : Fin (M + 1) → ℝ) (hn : 2 * 0 ≤ M + 1) :
    gramianOrthPoly u 0 hn = 1 := by simp [gramianOrthPoly_def]
/-- Congruence of `gramianOrthPoly` when two moment vectors agree on $u_0, \dots, u_{2n-1}$. -/
theorem gramianOrthPoly_congr {M₁ M₂ : ℕ} {u₁ : Fin (M₁ + 1) → ℝ} {u₂ : Fin (M₂ + 1) → ℝ}
    {n : ℕ} (hn₁ : 2 * n ≤ M₁ + 1) (hn₂ : 2 * n ≤ M₂ + 1)
    (hu : ∀ k (hk : k < 2 * n), u₁ ⟨k, by omega⟩ = u₂ ⟨k, by omega⟩) :
    gramianOrthPoly u₁ n hn₁ = gramianOrthPoly u₂ n hn₂ := by
  rw [gramianOrthPoly_def, gramianOrthPoly_def,
    gramianSubmatrix_congr (by omega) (by omega) (fun k _ ↦ hu k (by omega)),
    momentSlice_congr (by omega) (by omega) (fun k _ _ ↦ hu k (by omega))]
/-- Extending via `Fin.snoc` leaves `gramianOrthPoly` unchanged when $2n \le M + 1$. -/
@[simp, grind =] theorem gramianOrthPoly_snoc {M : ℕ} (u : Fin (M + 1) → ℝ) (x : ℝ) (n : ℕ)
    (hn : 2 * n ≤ M + 1) :
    gramianOrthPoly (Fin.snoc u x) n (by omega) = gramianOrthPoly u n hn :=
  gramianOrthPoly_congr (by omega) hn fun _ _ ↦ snoc_castSucc_eq u x (by omega) _

private lemma degree_sum_C_mul_X_pow_lt (n : ℕ) (v : Fin n → ℝ) :
    (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).degree < (n : WithBot ℕ) := by
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦
        (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (v i)).trans_lt (Nat.cast_lt.mpr i.isLt))

/-- Every `gramianOrthPoly u n hn` is monic. -/
theorem monic_gramianOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M + 1) :
    (gramianOrthPoly u n hn).Monic := by
  rw [gramianOrthPoly_def]; refine (Polynomial.monic_X_pow n).sub_of_left ?_
  rw [Polynomial.degree_X_pow]; exact degree_sum_C_mul_X_pow_lt n _
/-- Every `gramianOrthPoly u n hn` has `degree` equal to $n$. -/
@[simp, grind =] theorem degree_gramianOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ)
    (hn : 2 * n ≤ M + 1) : (gramianOrthPoly u n hn).degree = (n : WithBot ℕ) := by
  rw [gramianOrthPoly_def, Polynomial.degree_sub_eq_left_of_degree_lt, Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]; exact degree_sum_C_mul_X_pow_lt n _
/-- Every `gramianOrthPoly u n hn` has `natDegree` equal to $n$. -/
@[simp, grind =] theorem natDegree_gramianOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ)
    (hn : 2 * n ≤ M + 1) : (gramianOrthPoly u n hn).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_gramianOrthPoly u n hn)
/-- Lower coefficients of `gramianOrthPoly u n hn` for $j < n$. -/
theorem coeff_gramianOrthPoly_lt {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M + 1)
    (j : Fin n) : (gramianOrthPoly u n hn).coeff (j : ℕ) =
      -((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega)) j := by
  rw [gramianOrthPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right (Nat.ne_of_lt j.isLt), zero_sub, Polynomial.finsetSum_coeff]
  congr 1; rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hij (Fin.ext h.symm)]
  · simp

/-- Bordered $(n+1) \times (n+1)$ polynomial matrix over $\mathbb{R}[X]$ for `gramianDetPoly`. -/
noncomputable def gramianDetMatrix {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ)
    (hn : 2 * n ≤ M + 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] := Matrix.of fun i j ↦
  Fin.lastCases (Fin.lastCases (Polynomial.X ^ n) (fun j₀ ↦ Polynomial.X ^ (j₀ : ℕ)) j)
    (fun i₀ ↦ Fin.lastCases (Polynomial.C (momentSlice u n n (by omega) i₀))
      (fun j₀ ↦ Polynomial.C (gramianSubmatrix u n (by omega) i₀ j₀)) j) i
/-- Definitional unfolding of `gramianDetMatrix`. -/
theorem gramianDetMatrix_def {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M + 1) :
    gramianDetMatrix u n hn = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases (Polynomial.X ^ n) (fun j₀ ↦ Polynomial.X ^ (j₀ : ℕ)) j)
        (fun i₀ ↦ Fin.lastCases (Polynomial.C (momentSlice u n n (by omega) i₀))
          (fun j₀ ↦ Polynomial.C (gramianSubmatrix u n (by omega) i₀ j₀)) j) i := by rfl
/-- Determinantal Gramian orthogonal polynomial $(\det G_{n-1})^{-1} \det \widetilde{G}_n(X)$. -/
noncomputable def gramianDetPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ)
    (hn : 2 * n ≤ M + 1) : ℝ[X] :=
  Polynomial.C ((gramianSubmatrix u n (by omega)).det)⁻¹ * (gramianDetMatrix u n hn).det
/-- Definitional unfolding of `gramianDetPoly`. -/
theorem gramianDetPoly_def {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M + 1) :
    gramianDetPoly u n hn = Polynomial.C ((gramianSubmatrix u n (by omega)).det)⁻¹ *
      (gramianDetMatrix u n hn).det := by rfl
/-- Equivalence `gramianDetPoly u n hn = gramianOrthPoly u n hn` when $G_{n-1}$ is invertible. -/
theorem gramianDetPoly_eq_gramianOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ)
    (hn : 2 * n ≤ M + 1) (hG : IsUnit (gramianSubmatrix u n (by omega))) :
    gramianDetPoly u n hn = gramianOrthPoly u n hn := by
  apply Polynomial.funext; intro c; rw [gramianDetPoly_def, Polynomial.eval_mul,
    Polynomial.eval_C, eval_gramianOrthPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have hmap : (RingHom.mapMatrix (Polynomial.evalRingHom c)) (gramianDetMatrix u n hn) =
      borderedFinMatrix (gramianSubmatrix u n (by omega)) (momentSlice u n n (by omega))
        (fun j : Fin n ↦ c ^ (j : ℕ)) (c ^ n) := by
    ext i j; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;>
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp [gramianDetMatrix_def]
  rw [hmap, det_borderedFinMatrix_eq _ _ _ hG, ← mul_assoc,
    inv_mul_cancel₀ (((Matrix.isUnit_iff_isUnit_det _).mp hG).ne_zero), one_mul]

private lemma sum_apply_X_pow_mul_C_eq_mulVec {M : ℕ} {u : Fin (M + 1) → ℝ} {n : ℕ}
    (hn : 2 * n ≤ M + 1) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ k (hk : k < 2 * n), L (Polynomial.X ^ k) = u ⟨k, by omega⟩) (v : Fin n → ℝ)
    (j : Fin n) : (∑ i : Fin n,
      L (Polynomial.X ^ (j : ℕ) * (Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)))) =
      (gramianSubmatrix u n (by omega) *ᵥ v) j := by
  simp only [Matrix.mulVec, dotProduct, gramianSubmatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Polynomial.X ^ (j : ℕ) * (Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) =
      v i • Polynomial.X ^ ((j : ℕ) + (i : ℕ)) by rw [Polynomial.smul_eq_C_mul, pow_add]; ring,
    map_smul, smul_eq_mul, hL ((j : ℕ) + (i : ℕ)) (by omega), mul_comm]

/-- Formal monomial orthogonality $L(X^j p_n) = 0$ for $j < n$ when $G_{n-1}$ is invertible. -/
theorem apply_X_pow_mul_gramianOrthPoly {M : ℕ} {u : Fin (M + 1) → ℝ} {n : ℕ}
    (hn : 2 * n ≤ M + 1) (hG : IsUnit (gramianSubmatrix u n (by omega)))
    (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ k (hk : k < 2 * n), L (Polynomial.X ^ k) = u ⟨k, by omega⟩)
    {j : ℕ} (hj : j < n) : L (Polynomial.X ^ j * gramianOrthPoly u n hn) = 0 := by
  let G := gramianSubmatrix u n (by omega); let b := momentSlice u n n (by omega)
  rw [gramianOrthPoly_def, mul_sub, map_sub, ← pow_add, hL (j + n) (by omega), Finset.mul_sum,
    map_sum, sum_apply_X_pow_mul_C_eq_mulVec hn L hL (G⁻¹ *ᵥ b) ⟨j, hj⟩, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG), Matrix.one_mulVec]
  dsimp only [b]; rw [momentSlice_apply,
    show (⟨n + j, by omega⟩ : Fin (M + 1)) = ⟨j + n, by omega⟩ from Fin.ext (Nat.add_comm _ _),
    sub_self]
/-- Orthogonality $L(p_n q) = 0$ against any polynomial $q \in \mathbb{R}[X]$ of $\deg q < n$. -/
theorem apply_gramianOrthPoly_mul_of_degree_lt {M : ℕ} {u : Fin (M + 1) → ℝ} {n : ℕ}
    (hn : 2 * n ≤ M + 1) (hG : IsUnit (gramianSubmatrix u n (by omega)))
    (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ k (hk : k < 2 * n), L (Polynomial.X ^ k) = u ⟨k, by omega⟩)
    {q : ℝ[X]} (hq : q.degree < (n : WithBot ℕ)) : L (gramianOrthPoly u n hn * q) = 0 :=
  apply_mul_eq_zero_of_forall_lt_X_pow
    (fun _ hj ↦ apply_X_pow_mul_gramianOrthPoly hn hG L hL hj) hq

/-- Bridge from `∫ p(c) f(c) dc` to `formalMomentFunctional (distributionMoment f) p`. -/
theorem IsDistributionDensity.integral_eval_mul_eq_momentFunctional {f : ℝ → ℝ}
    (hf : IsDistributionDensity f) (p : ℝ[X]) :
    (∫ c : ℝ, p.eval c * f c) = formalMomentFunctional (distributionMoment f) p := by
  rw [hf.integral_eval_mul, formalMomentFunctional_apply]
  refine (Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) fun i _ hi ↦ ?_).symm
  rw [Polynomial.notMem_support_iff.mp hi, zero_mul]

private lemma integral_eval_mul_pow_eq {f : ℝ → ℝ} (hf : IsDistributionDensity f) (p : ℝ[X])
    (s : ℕ) : (∫ c : ℝ, p.eval c * c ^ s * f c) =
      formalMomentFunctional (distributionMoment f) (p * Polynomial.X ^ s) := by
  have heq : (fun c : ℝ ↦ p.eval c * c ^ s * f c) =
      fun c ↦ (p * Polynomial.X ^ s).eval c * f c := by ext c; simp
  rw [heq, hf.integral_eval_mul_eq_momentFunctional]

/-- Integral monomial orthogonality of `gramianOrthPoly` against any realizing density $f$. -/
theorem integral_pow_mul_gramianOrthPoly {M : ℕ} {u : Fin (M + 1) → ℝ} {f : ℝ → ℝ}
    (hf : IsDistributionDensity f) (hmom : ∀ k : Fin (M + 1), distributionMoment f k = u k)
    {n : ℕ} (hn : 2 * n ≤ M + 1) {j : ℕ} (hj : j < n) :
    (∫ c : ℝ, c ^ j * (gramianOrthPoly u n hn).eval c * f c) = 0 := by
  have heq : (fun c : ℝ ↦ c ^ j * (gramianOrthPoly u n hn).eval c * f c) =
      fun c ↦ (Polynomial.X ^ j * gramianOrthPoly u n hn).eval c * f c := by ext c; simp
  rw [heq, hf.integral_eval_mul_eq_momentFunctional]
  exact apply_X_pow_mul_gramianOrthPoly hn (posDef_gramianSubmatrix_of_mem_realizableMoments
    (mem_realizableMoments_iff.mpr ⟨f, hf, hmom⟩) n (by omega)).isUnit _
    (fun k _ ↦ by rw [formalMomentFunctional_X_pow]; exact hmom ⟨k, by omega⟩) hj
/-- Integral orthogonality of `gramianOrthPoly` against any polynomial $q$ of degree $< n$. -/
theorem integral_gramianOrthPoly_mul_of_degree_lt {M : ℕ} {u : Fin (M + 1) → ℝ} {f : ℝ → ℝ}
    (hf : IsDistributionDensity f) (hmom : ∀ k : Fin (M + 1), distributionMoment f k = u k)
    {n : ℕ} (hn : 2 * n ≤ M + 1) {q : ℝ[X]} (hq : q.degree < (n : WithBot ℕ)) :
    (∫ c : ℝ, (gramianOrthPoly u n hn).eval c * q.eval c * f c) = 0 := by
  have heq : (fun c : ℝ ↦ (gramianOrthPoly u n hn).eval c * q.eval c * f c) =
      fun c ↦ (gramianOrthPoly u n hn * q).eval c * f c := by ext c; simp
  rw [heq, hf.integral_eval_mul_eq_momentFunctional]
  exact apply_gramianOrthPoly_mul_of_degree_lt hn
    (posDef_gramianSubmatrix_of_mem_realizableMoments
      (mem_realizableMoments_iff.mpr ⟨f, hf, hmom⟩) n (by omega)).isUnit _
    (fun k _ ↦ by rw [formalMomentFunctional_X_pow]; exact hmom ⟨k, by omega⟩) hq

/-- Uniqueness of the monic degree-$n$ orthogonal polynomial when $G_{n-1}$ is invertible. -/
theorem eq_gramianOrthPoly_of_monic_of_orth {M : ℕ} {u : Fin (M + 1) → ℝ} {n : ℕ}
    (hn : 2 * n ≤ M + 1) (hG : IsUnit (gramianSubmatrix u n (by omega)))
    (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ k (hk : k < 2 * n), L (Polynomial.X ^ k) = u ⟨k, by omega⟩)
    {p : ℝ[X]} (hp_monic : p.Monic) (hp_deg : p.natDegree = n)
    (horth : ∀ j < n, L (Polynomial.X ^ j * p) = 0) : p = gramianOrthPoly u n hn := by
  let d : ℝ[X] := p - gramianOrthPoly u n hn; suffices hd0 : d = 0 from sub_eq_zero.mp hd0
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [d, Polynomial.eq_one_of_monic_natDegree_zero hp_monic hp_deg]
  · have hp_d : p.degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero, hp_deg]
    have hd_deg : d.degree < (n : WithBot ℕ) :=
      (Polynomial.degree_sub_lt_left (hp_d.trans (degree_gramianOrthPoly u n hn).symm)
        hp_monic.ne_zero
        (hp_monic.leadingCoeff.trans (monic_gramianOrthPoly u n hn).leadingCoeff.symm)).trans_eq
        hp_d
    let cVec : Fin n → ℝ := fun i ↦ d.coeff (i : ℕ)
    have hd_sum : d = ∑ i : Fin n, Polynomial.C (cVec i) * Polynomial.X ^ (i : ℕ) := by
      ext k; rw [Polynomial.finsetSum_coeff]; by_cases hk : k < n
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp [cVec]
        · intro i _ hi; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            show k ≠ (i : ℕ) from fun h ↦ hi (Fin.ext h.symm)]
        · simp
      · rw [Polynomial.coeff_eq_zero_of_degree_lt
          (hd_deg.trans_le (Nat.cast_le.mpr (not_lt.mp hk)))]
        exact (Finset.sum_eq_zero fun i _ ↦ by
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show k ≠ (i : ℕ) by omega]).symm
    have hGc : gramianSubmatrix u n (by omega) *ᵥ cVec = 0 := by
      ext j; have hj0 : L (Polynomial.X ^ (j : ℕ) * d) = 0 := by
        dsimp only [d]; rw [mul_sub, map_sub, horth (j : ℕ) j.isLt,
          apply_X_pow_mul_gramianOrthPoly hn hG L hL j.isLt, sub_self]
      rwa [hd_sum, Finset.mul_sum, map_sum, sum_apply_X_pow_mul_C_eq_mulVec hn L hL cVec j] at hj0
    have hinv := congrArg ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ ·) hGc
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv; rw [hd_sum, hinv]; simp

/-! ### Part 2: Residual Moment Scalars and Schur Polynomial Reductions -/

private lemma apply_gramianOrthPoly_mul_X_pow_aux {M : ℕ} (u : Fin (M + 1) → ℝ) (m s : ℕ)
    (hm : 2 * m ≤ M + 1) (hs : m + s ≤ M) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ j (hj : j ≤ m + s), L (Polynomial.X ^ j) = u ⟨j, by omega⟩) :
    L (gramianOrthPoly u m hm * Polynomial.X ^ s) = u ⟨m + s, by omega⟩ -
      dotProduct (momentSlice u s m (by omega))
        ((gramianSubmatrix u m (by omega))⁻¹ *ᵥ momentSlice u m m (by omega)) := by
  rw [gramianOrthPoly_def, sub_mul, map_sub, ← pow_add, hL (m + s) le_rfl, Finset.sum_mul,
    map_sum]
  congr 1; simp only [dotProduct, momentSlice_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  set ci := ((gramianSubmatrix u m (by omega))⁻¹ *ᵥ momentSlice u m m (by omega)) i
  rw [show Polynomial.C ci * Polynomial.X ^ (i : ℕ) * Polynomial.X ^ s =
      ci • Polynomial.X ^ (s + (i : ℕ)) by
        rw [Polynomial.smul_eq_C_mul, mul_assoc, ← pow_add, Nat.add_comm],
    map_smul, smul_eq_mul, hL (s + (i : ℕ)) (by omega), mul_comm]

/-- Diagonal residual moment scalar $\sigma_{k,k}$ for $2k \le M$. -/
noncomputable def sigmaDiag {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) (hk : 2 * k ≤ M) : ℝ :=
  u ⟨2 * k, by omega⟩ - dotProduct (momentSlice u k k (by omega))
    ((gramianSubmatrix u k (by omega))⁻¹ *ᵥ momentSlice u k k (by omega))
/-- Definitional unfolding of `sigmaDiag`. -/
theorem sigmaDiag_def {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) (hk : 2 * k ≤ M) :
    sigmaDiag u k hk = u ⟨2 * k, by omega⟩ - dotProduct (momentSlice u k k (by omega))
      ((gramianSubmatrix u k (by omega))⁻¹ *ᵥ momentSlice u k k (by omega)) := by rfl
/-- At $k = 0$, $\sigma_{0,0} = u_0$. -/
@[simp, grind =] theorem sigmaDiag_zero {M : ℕ} (u : Fin (M + 1) → ℝ) (hk : 2 * 0 ≤ M) :
    sigmaDiag u 0 hk = u 0 := by simp [sigmaDiag_def]
/-- Congruence of `sigmaDiag` when two moment vectors agree up to index $2k$. -/
theorem sigmaDiag_congr {M₁ M₂ : ℕ} {u₁ : Fin (M₁ + 1) → ℝ} {u₂ : Fin (M₂ + 1) → ℝ} {k : ℕ}
    (hk₁ : 2 * k ≤ M₁) (hk₂ : 2 * k ≤ M₂)
    (hu : ∀ j (hj : j ≤ 2 * k), u₁ ⟨j, by omega⟩ = u₂ ⟨j, by omega⟩) :
    sigmaDiag u₁ k hk₁ = sigmaDiag u₂ k hk₂ := by
  rw [sigmaDiag_def, sigmaDiag_def, hu (2 * k) le_rfl,
    gramianSubmatrix_congr (by omega) (by omega) (fun j _ ↦ hu j (by omega)),
    momentSlice_congr (by omega) (by omega) (fun j _ _ ↦ hu j (by omega))]
/-- Extending via `Fin.snoc` leaves `sigmaDiag` unchanged when $2k \le M$. -/
@[simp, grind =] theorem sigmaDiag_snoc {M : ℕ} (u : Fin (M + 1) → ℝ) (x : ℝ) (k : ℕ)
    (hk : 2 * k ≤ M) : sigmaDiag (Fin.snoc u x) k (by omega) = sigmaDiag u k hk :=
  sigmaDiag_congr (by omega) hk fun _ _ ↦ snoc_castSucc_eq u x (by omega) _

/-- Expressing $G_k$ as `borderedFinMatrix` of $G_{k-1}$, $u_{k,2k-1}$, and $u_{2k}$. -/
theorem gramianMatrix_eq_borderedFinMatrix {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ)
    (hk : 2 * k ≤ M) : gramianMatrix u k hk = borderedFinMatrix (gramianSubmatrix u k (by omega))
      (momentSlice u k k (by omega)) (momentSlice u k k (by omega)) (u ⟨2 * k, by omega⟩) := by
  ext i j; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simp [gramianMatrix_apply, Nat.two_mul]
  · simp [borderedFinMatrix_last_castSucc, gramianMatrix_apply, momentSlice_apply]
  · simp only [borderedFinMatrix_castSucc_last, gramianMatrix_apply, momentSlice_apply,
      Fin.val_last, Fin.val_castSucc]; congr 1; ext; simp [Nat.add_comm]
  · simp [gramianMatrix_apply]
/-- Schur determinant factorization $\det G_k = \det G_{k-1} \cdot \sigma_{k,k}$. -/
theorem det_gramianMatrix_eq_mul_sigmaDiag {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ)
    (hk : 2 * k ≤ M) (hG : IsUnit (gramianSubmatrix u k (by omega))) :
    (gramianMatrix u k hk).det = (gramianSubmatrix u k (by omega)).det * sigmaDiag u k hk := by
  rw [gramianMatrix_eq_borderedFinMatrix, det_borderedFinMatrix_eq _ _ _ hG, sigmaDiag_def]
/-- Positive-definiteness characterization of $G_k$ via $G_{k-1}$ and $\sigma_{k,k} > 0$. -/
theorem posDef_gramianMatrix_iff_sigmaDiag_pos {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ)
    (hk : 2 * k ≤ M) : (gramianMatrix u k hk).PosDef ↔
      (gramianSubmatrix u k (by omega)).PosDef ∧ 0 < sigmaDiag u k hk := by
  rw [gramianMatrix_eq_borderedFinMatrix, posDef_borderedFinMatrix_iff, sigmaDiag_def, sub_pos]
/-- For every realizable moment vector $u \in \mathcal{R}$ and $2k \le M$, $\sigma_{k,k} > 0$. -/
theorem sigmaDiag_pos_of_mem_realizableMoments {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : u ∈ realizableMoments M) (k : ℕ) (hk : 2 * k ≤ M) : 0 < sigmaDiag u k hk :=
  ((posDef_gramianMatrix_iff_sigmaDiag_pos u k hk).mp
    (posDef_gramianMatrix_of_mem_realizableMoments hu k hk)).2

/-- Representation $\sigma_{k,k} = L(p_k X^k)$ under any linear functional matching $u$. -/
theorem sigmaDiag_eq_apply_gramianOrthPoly_mul_X_pow {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ)
    (hk : 2 * k ≤ M) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ j (hj : j ≤ 2 * k), L (Polynomial.X ^ j) = u ⟨j, by omega⟩) :
    L (gramianOrthPoly u k (by omega) * Polynomial.X ^ k) = sigmaDiag u k hk := by
  rw [apply_gramianOrthPoly_mul_X_pow_aux u k k (by omega) (by omega) L
    (fun j hj ↦ hL j (by omega)), sigmaDiag_def]; congr 2; ext; simp [Nat.two_mul]
/-- When $G_{k-1}$ is invertible, $L(p_k^2) = \sigma_{k,k}$. -/
theorem sigmaDiag_eq_apply_gramianOrthPoly_sq {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ)
    (hk : 2 * k ≤ M) (hG : IsUnit (gramianSubmatrix u k (by omega)))
    (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ j (hj : j ≤ 2 * k), L (Polynomial.X ^ j) = u ⟨j, by omega⟩) :
    L (gramianOrthPoly u k (by omega) ^ 2) = sigmaDiag u k hk := by
  rw [sq]; nth_rw 2 [gramianOrthPoly_def]
  rw [mul_sub, map_sub, sigmaDiag_eq_apply_gramianOrthPoly_mul_X_pow u k hk L hL,
    apply_gramianOrthPoly_mul_of_degree_lt (by omega) hG L (fun j _ ↦ hL j (by omega))
      (degree_sum_C_mul_X_pow_lt k _), sub_zero]
/-- `formalMomentFunctional` representation $\sigma_{k,k} = L_\mu(p_k X^k)$. -/
theorem sigmaDiag_eq_momentFunctional {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) (hk : 2 * k ≤ M)
    (μ : ℕ → ℝ) (hμ : ∀ j (hj : j ≤ 2 * k), μ j = u ⟨j, by omega⟩) :
    formalMomentFunctional μ (gramianOrthPoly u k (by omega) * Polynomial.X ^ k) =
      sigmaDiag u k hk :=
  sigmaDiag_eq_apply_gramianOrthPoly_mul_X_pow u k hk (formalMomentFunctional μ)
    fun j hj ↦ by rw [formalMomentFunctional_X_pow]; exact hμ j hj
/-- `formalMomentFunctional` quadratic representation $\sigma_{k,k} = L_\mu(p_k^2)$. -/
theorem sigmaDiag_eq_momentFunctional_sq {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) (hk : 2 * k ≤ M)
    (hG : IsUnit (gramianSubmatrix u k (by omega))) (μ : ℕ → ℝ)
    (hμ : ∀ j (hj : j ≤ 2 * k), μ j = u ⟨j, by omega⟩) :
    formalMomentFunctional μ (gramianOrthPoly u k (by omega) ^ 2) = sigmaDiag u k hk :=
  sigmaDiag_eq_apply_gramianOrthPoly_sq u k hk hG (formalMomentFunctional μ)
    fun j hj ↦ by rw [formalMomentFunctional_X_pow]; exact hμ j hj
/-- Integral representation $\sigma_{k,k} = \int_{\mathbb{R}} p_k(c) c^k f(c)\,dc$. -/
theorem sigmaDiag_eq_integral {M : ℕ} {u : Fin (M + 1) → ℝ} {f : ℝ → ℝ}
    (hf : IsDistributionDensity f) (hmom : ∀ j : Fin (M + 1), distributionMoment f j = u j)
    (k : ℕ) (hk : 2 * k ≤ M) :
    (∫ c : ℝ, (gramianOrthPoly u k (by omega)).eval c * c ^ k * f c) = sigmaDiag u k hk :=
  (integral_eval_mul_pow_eq hf _ _).trans
    (sigmaDiag_eq_momentFunctional u k hk _ fun j _ ↦ hmom ⟨j, by omega⟩)

/-- Superdiagonal residual moment scalar $\sigma_{k,k+1}$ for $2k + 1 \le M$. -/
noncomputable def sigmaSuper {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) (hk : 2 * k + 1 ≤ M) : ℝ :=
  u ⟨2 * k + 1, by omega⟩ - dotProduct (momentSlice u (k + 1) k (by omega))
    ((gramianSubmatrix u k (by omega))⁻¹ *ᵥ momentSlice u k k (by omega))
/-- Definitional unfolding of `sigmaSuper`. -/
theorem sigmaSuper_def {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) (hk : 2 * k + 1 ≤ M) :
    sigmaSuper u k hk = u ⟨2 * k + 1, by omega⟩ - dotProduct (momentSlice u (k + 1) k (by omega))
      ((gramianSubmatrix u k (by omega))⁻¹ *ᵥ momentSlice u k k (by omega)) := by rfl
/-- At $k = 0$, $\sigma_{0,1} = u_1$. -/
@[simp, grind =] theorem sigmaSuper_zero {M : ℕ} (u : Fin (M + 1) → ℝ) (hk : 2 * 0 + 1 ≤ M) :
    sigmaSuper u 0 hk = u ⟨1, by omega⟩ := by simp [sigmaSuper_def]
/-- Congruence of `sigmaSuper` when two moment vectors agree up to index $2k + 1$. -/
theorem sigmaSuper_congr {M₁ M₂ : ℕ} {u₁ : Fin (M₁ + 1) → ℝ} {u₂ : Fin (M₂ + 1) → ℝ} {k : ℕ}
    (hk₁ : 2 * k + 1 ≤ M₁) (hk₂ : 2 * k + 1 ≤ M₂)
    (hu : ∀ j (hj : j ≤ 2 * k + 1), u₁ ⟨j, by omega⟩ = u₂ ⟨j, by omega⟩) :
    sigmaSuper u₁ k hk₁ = sigmaSuper u₂ k hk₂ := by
  rw [sigmaSuper_def, sigmaSuper_def, hu (2 * k + 1) le_rfl,
    gramianSubmatrix_congr (by omega) (by omega) (fun j _ ↦ hu j (by omega)),
    momentSlice_congr (by omega) (by omega) (fun j _ _ ↦ hu j (by omega)),
    momentSlice_congr (by omega) (by omega) (fun j _ _ ↦ hu j (by omega))]
/-- Extending via `Fin.snoc` leaves `sigmaSuper` unchanged when $2k + 1 \le M$. -/
@[simp, grind =] theorem sigmaSuper_snoc {M : ℕ} (u : Fin (M + 1) → ℝ) (x : ℝ) (k : ℕ)
    (hk : 2 * k + 1 ≤ M) : sigmaSuper (Fin.snoc u x) k (by omega) = sigmaSuper u k hk :=
  sigmaSuper_congr (by omega) hk fun _ _ ↦ snoc_castSucc_eq u x (by omega) _
/-- Representation $\sigma_{k,k+1} = L(p_k X^{k+1})$ under any linear functional matching $u$. -/
theorem sigmaSuper_eq_apply_gramianOrthPoly_mul_X_pow {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ)
    (hk : 2 * k + 1 ≤ M) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ j (hj : j ≤ 2 * k + 1), L (Polynomial.X ^ j) = u ⟨j, by omega⟩) :
    L (gramianOrthPoly u k (by omega) * Polynomial.X ^ (k + 1)) = sigmaSuper u k hk := by
  rw [apply_gramianOrthPoly_mul_X_pow_aux u k (k + 1) (by omega) (by omega) L
    (fun j hj ↦ hL j (by omega)), sigmaSuper_def]; congr 2; ext; simp; omega
/-- `formalMomentFunctional` representation $\sigma_{k,k+1} = L_\mu(p_k X^{k+1})$. -/
theorem sigmaSuper_eq_momentFunctional {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ)
    (hk : 2 * k + 1 ≤ M) (μ : ℕ → ℝ) (hμ : ∀ j (hj : j ≤ 2 * k + 1), μ j = u ⟨j, by omega⟩) :
    formalMomentFunctional μ (gramianOrthPoly u k (by omega) * Polynomial.X ^ (k + 1)) =
      sigmaSuper u k hk :=
  sigmaSuper_eq_apply_gramianOrthPoly_mul_X_pow u k hk (formalMomentFunctional μ)
    fun j hj ↦ by rw [formalMomentFunctional_X_pow]; exact hμ j hj
/-- Integral representation $\sigma_{k,k+1} = \int_{\mathbb{R}} p_k(c) c^{k+1} f(c)\,dc$. -/
theorem sigmaSuper_eq_integral {M : ℕ} {u : Fin (M + 1) → ℝ} {f : ℝ → ℝ}
    (hf : IsDistributionDensity f) (hmom : ∀ j : Fin (M + 1), distributionMoment f j = u j)
    (k : ℕ) (hk : 2 * k + 1 ≤ M) :
    (∫ c : ℝ, (gramianOrthPoly u k (by omega)).eval c * c ^ (k + 1) * f c) = sigmaSuper u k hk :=
  (integral_eval_mul_pow_eq hf _ _).trans
    (sigmaSuper_eq_momentFunctional u k hk _ fun j _ ↦ hmom ⟨j, by omega⟩)

/-- Two-step skip residual moment scalar $\sigma_{k-1,k+1}$ for $1 \le k$ and $2k \le M$. -/
noncomputable def sigmaSkip {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ M) : ℝ :=
  u ⟨2 * k, by omega⟩ - dotProduct (momentSlice u (k + 1) (k - 1) (by omega))
    ((gramianSubmatrix u (k - 1) (by omega))⁻¹ *ᵥ momentSlice u (k - 1) (k - 1) (by omega))
/-- Definitional unfolding of `sigmaSkip`. -/
theorem sigmaSkip_def {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk : 2 * k ≤ M) :
    sigmaSkip u k hk1 hk = u ⟨2 * k, by omega⟩ -
      dotProduct (momentSlice u (k + 1) (k - 1) (by omega))
        ((gramianSubmatrix u (k - 1) (by omega))⁻¹ *ᵥ
          momentSlice u (k - 1) (k - 1) (by omega)) := by rfl
/-- Congruence of `sigmaSkip` when two moment vectors agree up to index $2k$. -/
theorem sigmaSkip_congr {M₁ M₂ : ℕ} {u₁ : Fin (M₁ + 1) → ℝ} {u₂ : Fin (M₂ + 1) → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hk₁ : 2 * k ≤ M₁) (hk₂ : 2 * k ≤ M₂)
    (hu : ∀ j (hj : j ≤ 2 * k), u₁ ⟨j, by omega⟩ = u₂ ⟨j, by omega⟩) :
    sigmaSkip u₁ k hk1 hk₁ = sigmaSkip u₂ k hk1 hk₂ := by
  rw [sigmaSkip_def, sigmaSkip_def, hu (2 * k) le_rfl,
    gramianSubmatrix_congr (by omega) (by omega) (fun j _ ↦ hu j (by omega)),
    momentSlice_congr (by omega) (by omega) (fun j _ _ ↦ hu j (by omega)),
    momentSlice_congr (by omega) (by omega) (fun j _ _ ↦ hu j (by omega))]
/-- Representation $\sigma_{k-1,k+1} = L(p_{k-1} X^{k+1})$ for linear functionals matching $u$. -/
theorem sigmaSkip_eq_apply_gramianOrthPoly_mul_X_pow {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : 2 * k ≤ M) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ j (hj : j ≤ 2 * k), L (Polynomial.X ^ j) = u ⟨j, by omega⟩) :
    L (gramianOrthPoly u (k - 1) (by omega) * Polynomial.X ^ (k + 1)) = sigmaSkip u k hk1 hk := by
  rw [apply_gramianOrthPoly_mul_X_pow_aux u (k - 1) (k + 1) (by omega) (by omega) L
    (fun j hj ↦ hL j (by omega)), sigmaSkip_def]; congr 2; ext; simp; omega
/-- `formalMomentFunctional` representation $\sigma_{k-1,k+1} = L_\mu(p_{k-1} X^{k+1})$. -/
theorem sigmaSkip_eq_momentFunctional {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ M) (μ : ℕ → ℝ) (hμ : ∀ j (hj : j ≤ 2 * k), μ j = u ⟨j, by omega⟩) :
    formalMomentFunctional μ
        (gramianOrthPoly u (k - 1) (by omega) * Polynomial.X ^ (k + 1)) =
      sigmaSkip u k hk1 hk :=
  sigmaSkip_eq_apply_gramianOrthPoly_mul_X_pow u k hk1 hk (formalMomentFunctional μ)
    fun j hj ↦ by rw [formalMomentFunctional_X_pow]; exact hμ j hj
/-- Integral representation $\sigma_{k-1,k+1} = \int_{\mathbb{R}} p_{k-1}(c) c^{k+1} f(c)\,dc$. -/
theorem sigmaSkip_eq_integral {M : ℕ} {u : Fin (M + 1) → ℝ} {f : ℝ → ℝ}
    (hf : IsDistributionDensity f) (hmom : ∀ j : Fin (M + 1), distributionMoment f j = u j)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : 2 * k ≤ M) :
    (∫ c : ℝ, (gramianOrthPoly u (k - 1) (by omega)).eval c * c ^ (k + 1) * f c) =
      sigmaSkip u k hk1 hk :=
  (integral_eval_mul_pow_eq hf _ _).trans
    (sigmaSkip_eq_momentFunctional u k hk1 hk _ fun j _ ↦ hmom ⟨j, by omega⟩)

/-- Truncated $(n+1)$-st Gramian polynomial $\widetilde{p}_{n+1}(X)$ for $2n \le M$. -/
noncomputable def tildeOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M) : ℝ[X] :=
  let coeffVec := (gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u (n + 1) n (by omega)
  Polynomial.X ^ (n + 1) - ∑ i : Fin n, Polynomial.C (coeffVec i) * Polynomial.X ^ (i : ℕ)
/-- Definitional unfolding of `tildeOrthPoly`. -/
theorem tildeOrthPoly_def {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M) :
    tildeOrthPoly u n hn = Polynomial.X ^ (n + 1) - ∑ i : Fin n, Polynomial.C
      (((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u (n + 1) n (by omega)) i) *
      Polynomial.X ^ (i : ℕ) := by rfl
/-- Pointwise evaluation of `tildeOrthPoly` at $c \in \mathbb{R}$. -/
theorem eval_tildeOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M) (c : ℝ) :
    (tildeOrthPoly u n hn).eval c = c ^ (n + 1) - dotProduct (fun i : Fin n ↦ c ^ (i : ℕ))
      ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u (n + 1) n (by omega)) := by
  rw [tildeOrthPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    eval_sum_C_mul_X_pow]
/-- At $n = 0$, $\widetilde{p}_1(c) = X$. -/
@[simp, grind =] theorem tildeOrthPoly_zero {M : ℕ} (u : Fin (M + 1) → ℝ) (hn : 2 * 0 ≤ M) :
    tildeOrthPoly u 0 hn = Polynomial.X := by simp [tildeOrthPoly_def]
/-- Every `tildeOrthPoly u n hn` is monic. -/
theorem monic_tildeOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn : 2 * n ≤ M) :
    (tildeOrthPoly u n hn).Monic := by
  rw [tildeOrthPoly_def]; refine (Polynomial.monic_X_pow (n + 1)).sub_of_left ?_
  rw [Polynomial.degree_X_pow]
  exact (degree_sum_C_mul_X_pow_lt n _).trans (Nat.cast_lt.mpr (Nat.lt_succ_self n))
/-- Every `tildeOrthPoly u n hn` has `degree` equal to $n + 1$. -/
@[simp, grind =] theorem degree_tildeOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ)
    (hn : 2 * n ≤ M) : (tildeOrthPoly u n hn).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [tildeOrthPoly_def, Polynomial.degree_sub_eq_left_of_degree_lt, Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact (degree_sum_C_mul_X_pow_lt n _).trans (Nat.cast_lt.mpr (Nat.lt_succ_self n))
/-- Every `tildeOrthPoly u n hn` has `natDegree` equal to $n + 1$. -/
@[simp, grind =] theorem natDegree_tildeOrthPoly {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ)
    (hn : 2 * n ≤ M) : (tildeOrthPoly u n hn).natDegree = n + 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_tildeOrthPoly u n hn)
/-- Congruence of `tildeOrthPoly` when two moment vectors agree up to index $2n$. -/
theorem tildeOrthPoly_congr {M₁ M₂ : ℕ} {u₁ : Fin (M₁ + 1) → ℝ} {u₂ : Fin (M₂ + 1) → ℝ} {n : ℕ}
    (hn₁ : 2 * n ≤ M₁) (hn₂ : 2 * n ≤ M₂)
    (hu : ∀ j (hj : j ≤ 2 * n), u₁ ⟨j, by omega⟩ = u₂ ⟨j, by omega⟩) :
    tildeOrthPoly u₁ n hn₁ = tildeOrthPoly u₂ n hn₂ := by
  rw [tildeOrthPoly_def, tildeOrthPoly_def,
    gramianSubmatrix_congr (by omega) (by omega) (fun j _ ↦ hu j (by omega)),
    momentSlice_congr (by omega) (by omega) (fun j _ _ ↦ hu j (by omega))]
/-- Extending via `Fin.snoc` leaves `tildeOrthPoly` unchanged when $2n \le M$. -/
@[simp, grind =] theorem tildeOrthPoly_snoc {M : ℕ} (u : Fin (M + 1) → ℝ) (x : ℝ) (n : ℕ)
    (hn : 2 * n ≤ M) : tildeOrthPoly (Fin.snoc u x) n (by omega) = tildeOrthPoly u n hn :=
  tildeOrthPoly_congr (by omega) hn fun _ _ ↦ snoc_castSucc_eq u x (by omega) _

private lemma dotProduct_gramianSubmatrix_inv_comm {M : ℕ} (u : Fin (M + 1) → ℝ) (m : ℕ)
    (hm : 2 * m ≤ M + 2) (x y : Fin m → ℝ) : dotProduct x ((gramianSubmatrix u m hm)⁻¹ *ᵥ y) =
      dotProduct y ((gramianSubmatrix u m hm)⁻¹ *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv,
    (isSymm_gramianSubmatrix u m hm).eq, dotProduct_comm]

private lemma dotProduct_gramianSubmatrix_succ_inv {M : ℕ} (u : Fin (M + 1) → ℝ) (m start : ℕ)
    (hm : 2 * m ≤ M) (hs : start + m < M + 1) (hG : IsUnit (gramianSubmatrix u m (by omega)))
    (hσ : sigmaDiag u m hm ≠ 0) (c : ℝ) : dotProduct (fun i : Fin (m + 1) ↦ c ^ (i : ℕ))
      ((gramianSubmatrix u (m + 1) (by omega))⁻¹ *ᵥ momentSlice u start (m + 1) (by omega)) =
      dotProduct (fun i : Fin m ↦ c ^ (i : ℕ))
          ((gramianSubmatrix u m (by omega))⁻¹ *ᵥ momentSlice u start m (by omega)) +
        (gramianOrthPoly u m (by omega)).eval c *
          (u ⟨start + m, hs⟩ - dotProduct (momentSlice u start m (by omega))
            ((gramianSubmatrix u m (by omega))⁻¹ *ᵥ momentSlice u m m (by omega))) /
          sigmaDiag u m hm := by
  have hvc : (fun i : Fin (m + 1) ↦ c ^ (i : ℕ)) =
      Fin.snoc (fun i : Fin m ↦ c ^ (i : ℕ)) (c ^ m) := by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  have hw : momentSlice u start (m + 1) (by omega) =
      Fin.snoc (momentSlice u start m (by omega)) (u ⟨start + m, hs⟩) := by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [momentSlice_apply]
  rw [← gramianMatrix_def u m hm, gramianMatrix_eq_borderedFinMatrix u m hm, hvc, hw,
    dotProduct_borderedFinMatrix_inv_mulVec hG (by simpa [sigmaDiag_def] using hσ),
    (isSymm_gramianSubmatrix u m (by omega)).eq,
    dotProduct_gramianSubmatrix_inv_comm u m (by omega) (momentSlice u m m (by omega))
      (fun i : Fin m ↦ c ^ (i : ℕ)),
    dotProduct_gramianSubmatrix_inv_comm u m (by omega) (momentSlice u m m (by omega))
      (momentSlice u start m (by omega)), eval_gramianOrthPoly, ← sigmaDiag_def u m hm]

/-- Schur decomposition $p_{k+1} = \widetilde{p}_{k+1} - (\sigma_{k,k+1} / \sigma_{k,k}) p_k$. -/
theorem gramianOrthPoly_succ_eq_tildeOrthPoly_sub {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ)
    (hk : 2 * k + 1 ≤ M) (hG : IsUnit (gramianSubmatrix u k (by omega)))
    (hσ : sigmaDiag u k (by omega) ≠ 0) :
    gramianOrthPoly u (k + 1) (by omega) = tildeOrthPoly u k (by omega) -
      Polynomial.C (sigmaSuper u k hk / sigmaDiag u k (by omega)) *
        gramianOrthPoly u k (by omega) := by
  apply Polynomial.funext; intro c; rw [eval_gramianOrthPoly, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, eval_tildeOrthPoly,
    dotProduct_gramianSubmatrix_succ_inv u k (k + 1) (by omega) (by omega) hG hσ c,
    show (⟨k + 1 + k, by omega⟩ : Fin (M + 1)) = ⟨2 * k + 1, by omega⟩ by ext; simp; omega,
    ← sigmaSuper_def u k hk]; ring

/-- Second Schur decomposition of $\widetilde{p}_{n+1}$ via $\sigma_{n-1,n+1}$ and $p_{n-1}$. -/
theorem tildeOrthPoly_eq_sub_sigmaSkip {M : ℕ} (u : Fin (M + 1) → ℝ) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : 2 * n ≤ M) (hG : IsUnit (gramianSubmatrix u (n - 1) (by omega)))
    (hσ : sigmaDiag u (n - 1) (by omega) ≠ 0) : tildeOrthPoly u n hn =
      (Polynomial.X ^ (n + 1) - ∑ i : Fin (n - 1),
        Polynomial.C (((gramianSubmatrix u (n - 1) (by omega))⁻¹ *ᵥ
          momentSlice u (n + 1) (n - 1) (by omega)) i) * Polynomial.X ^ (i : ℕ)) -
      Polynomial.C (sigmaSkip u n hn1 hn / sigmaDiag u (n - 1) (by omega)) *
        gramianOrthPoly u (n - 1) (by omega) := by
  rcases n with _ | m
  · omega
  · have hG' : IsUnit (gramianSubmatrix u m (by omega)) := hG
    have hσ' : sigmaDiag u m (by omega) ≠ 0 := hσ
    change tildeOrthPoly u (m + 1) hn =
      (Polynomial.X ^ (m + 2) - ∑ i : Fin m, Polynomial.C (((gramianSubmatrix u m (by omega))⁻¹ *ᵥ
          momentSlice u (m + 2) m (by omega)) i) * Polynomial.X ^ (i : ℕ)) -
        Polynomial.C (sigmaSkip u (m + 1) hn1 hn / sigmaDiag u m (by omega)) *
          gramianOrthPoly u m (by omega)
    apply Polynomial.funext; intro c; rw [eval_tildeOrthPoly, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, eval_sum_C_mul_X_pow,
      dotProduct_gramianSubmatrix_succ_inv u m (m + 2) (by omega) (by omega) hG' hσ' c,
      show u ⟨m + 2 + m, by omega⟩ - dotProduct (momentSlice u (m + 2) m (by omega))
          ((gramianSubmatrix u m (by omega))⁻¹ *ᵥ momentSlice u m m (by omega)) =
        sigmaSkip u (m + 1) hn1 hn by simp only [sigmaSkip_def]; congr 2; ext; simp; omega]; ring

/-! ### Part 3: Three-Term Recurrence Bridge to `monicThreeTermPoly` -/

/-- Diagonal three-term recurrence coefficients $\alpha_k$ extracted from $u$. -/
noncomputable def gramianThreeTermAlpha {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : 2 * k + 1 ≤ M then if k = 0 then sigmaSuper u 0 (by omega) / sigmaDiag u 0 (by omega)
    else sigmaSuper u k hk / sigmaDiag u k (by omega) -
      sigmaSuper u (k - 1) (by omega) / sigmaDiag u (k - 1) (by omega) else 0
/-- Definitional unfolding of `gramianThreeTermAlpha`. -/
theorem gramianThreeTermAlpha_def {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) :
    gramianThreeTermAlpha u k = if hk : 2 * k + 1 ≤ M then
      if k = 0 then sigmaSuper u 0 (by omega) / sigmaDiag u 0 (by omega)
      else sigmaSuper u k hk / sigmaDiag u k (by omega) -
        sigmaSuper u (k - 1) (by omega) / sigmaDiag u (k - 1) (by omega) else 0 := by rfl
/-- Evaluation of `gramianThreeTermAlpha` at $k = 0$ when $1 \le M$. -/
@[simp, grind =] theorem gramianThreeTermAlpha_zero {M : ℕ} (u : Fin (M + 1) → ℝ) (hM : 1 ≤ M) :
    gramianThreeTermAlpha u 0 = sigmaSuper u 0 (by omega) / sigmaDiag u 0 (by omega) := by
  rw [gramianThreeTermAlpha_def, dite_eq_left (by omega), ite_eq_left rfl]
/-- Evaluation of `gramianThreeTermAlpha` for $1 \le k$ and $2k + 1 \le M$. -/
theorem gramianThreeTermAlpha_of_pos {M : ℕ} (u : Fin (M + 1) → ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 2 * k + 1 ≤ M) : gramianThreeTermAlpha u k =
      sigmaSuper u k hk / sigmaDiag u k (by omega) -
        sigmaSuper u (k - 1) (by omega) / sigmaDiag u (k - 1) (by omega) := by
  rw [gramianThreeTermAlpha_def, dite_eq_left hk, ite_eq_right (by omega)]

/-- Subdiagonal three-term recurrence coefficients $\beta_k = \sigma_{k,k} / \sigma_{k-1,k-1}$. -/
noncomputable def gramianThreeTermBeta {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ 2 * k ≤ M then sigmaDiag u k hk.2 / sigmaDiag u (k - 1) (by omega) else 0
/-- Definitional unfolding of `gramianThreeTermBeta`. -/
theorem gramianThreeTermBeta_def {M : ℕ} (u : Fin (M + 1) → ℝ) (k : ℕ) :
    gramianThreeTermBeta u k = if hk : 1 ≤ k ∧ 2 * k ≤ M then
      sigmaDiag u k hk.2 / sigmaDiag u (k - 1) (by omega) else 0 := by rfl
/-- Evaluation of `gramianThreeTermBeta` for $1 \le k$ and $2k \le M$. -/
@[simp, grind =] theorem gramianThreeTermBeta_of_le {M : ℕ} (u : Fin (M + 1) → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 2 * k ≤ M) :
    gramianThreeTermBeta u k = sigmaDiag u k hk / sigmaDiag u (k - 1) (by omega) := by
  rw [gramianThreeTermBeta_def, dite_eq_left ⟨hk1, hk⟩]

private lemma posDef_gramianMatrix_le {M : ℕ} {u : Fin (M + 1) → ℝ} {N m : ℕ} (hN : 2 * N ≤ M)
    (hpos : (gramianMatrix u N hN).PosDef) (hm : m ≤ N) :
    (gramianMatrix u m (by omega)).PosDef := by
  rw [show gramianMatrix u m (by omega) =
      (gramianMatrix u N hN).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) by
        ext; simp [gramianMatrix_apply]]; exact hpos.submatrix (Fin.castLE_injective _)

/-- Positivity $\beta_k > 0$ when $G_N$ is positive definite and $1 \le k \le N$. -/
theorem gramianThreeTermBeta_pos_of_posDef {M : ℕ} {u : Fin (M + 1) → ℝ} {N : ℕ}
    (hN : 2 * N ≤ M) (hpos : (gramianMatrix u N hN).PosDef) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k ≤ N) : 0 < gramianThreeTermBeta u k := by
  rw [gramianThreeTermBeta_of_le u hk1 (by omega)]; exact div_pos
    (((posDef_gramianMatrix_iff_sigmaDiag_pos u k (by omega)).mp
      (posDef_gramianMatrix_le hN hpos hkN)).2)
    (((posDef_gramianMatrix_iff_sigmaDiag_pos u (k - 1) (by omega)).mp
      (posDef_gramianMatrix_le hN hpos (by omega))).2)

/-- Three-term recurrence $p_{k+1} = (X - \alpha_k) p_k - \beta_k p_{k-1}$. -/
theorem gramianOrthPoly_succ_succ_eq_threeTerm {M : ℕ} (u : Fin (M + 1) → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 2 * k + 1 ≤ M)
    (hG_prev : IsUnit (gramianSubmatrix u (k - 1) (by omega)))
    (hG_cur : IsUnit (gramianSubmatrix u k (by omega)))
    (hσ_prev : sigmaDiag u (k - 1) (by omega) ≠ 0) (hσ_cur : sigmaDiag u k (by omega) ≠ 0) :
    gramianOrthPoly u (k + 1) (by omega) =
      (Polynomial.X - Polynomial.C (gramianThreeTermAlpha u k)) *
        gramianOrthPoly u k (by omega) -
      Polynomial.C (gramianThreeTermBeta u k) * gramianOrthPoly u (k - 1) (by omega) := by
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    formalMomentFunctional (fun j ↦ if hj : j < M + 1 then u ⟨j, hj⟩ else 0)
  have hL : ∀ j (hj : j ≤ 2 * k + 1), L (Polynomial.X ^ j) = u ⟨j, by omega⟩ := fun j hj ↦ by
    simp only [L, formalMomentFunctional_X_pow]; exact dite_eq_left (by omega)
  have hG_succ : IsUnit (gramianSubmatrix u (k + 1) (by omega)) := by
    rw [← gramianMatrix_def u k (by omega), Matrix.isUnit_iff_isUnit_det,
      det_gramianMatrix_eq_mul_sigmaDiag u k (by omega) hG_cur, isUnit_iff_ne_zero]
    exact mul_ne_zero (((Matrix.isUnit_iff_isUnit_det _).mp hG_cur).ne_zero) hσ_cur
  let α := gramianThreeTermAlpha u k; let β := gramianThreeTermBeta u k
  let pk := gramianOrthPoly u k (by omega); let pk1 := gramianOrthPoly u (k - 1) (by omega)
  have hm1 : ((Polynomial.X - Polynomial.C α) * pk).Monic :=
    (Polynomial.monic_X_sub_C α).mul (monic_gramianOrthPoly u k (by omega))
  have hd1 : ((Polynomial.X - Polynomial.C α) * pk).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_mul, Polynomial.degree_X_sub_C, degree_gramianOrthPoly]
    exact_mod_cast Nat.add_comm 1 k
  have hd2 : (Polynomial.C β * pk1).degree < ((Polynomial.X - Polynomial.C α) * pk).degree := by
    rw [hd1]; exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
      ((Polynomial.natDegree_C_mul_le β pk1).trans_lt (by rw [natDegree_gramianOrthPoly]; omega)))
  symm
  refine eq_gramianOrthPoly_of_monic_of_orth (by omega) hG_succ L (fun j _ ↦ hL j (by omega))
    (hm1.sub_of_left hd2) (Polynomial.natDegree_eq_of_degree_eq_some
      ((Polynomial.degree_sub_eq_left_of_degree_lt hd2).trans hd1)) fun j hj ↦ ?_
  rw [mul_sub, map_sub]; rcases lt_trichotomy j (k - 1) with hj_lt | rfl | hj_gt
  · have hq1 : (Polynomial.X ^ j * (Polynomial.X - Polynomial.C α)).degree < (k : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_X_sub_C]
      exact_mod_cast (by omega : j + 1 < k)
    rw [show Polynomial.X ^ j * ((Polynomial.X - Polynomial.C α) * pk) =
        pk * (Polynomial.X ^ j * (Polynomial.X - Polynomial.C α)) by ring,
      apply_gramianOrthPoly_mul_of_degree_lt (by omega) hG_cur L (fun r _ ↦ hL r (by omega)) hq1,
      show Polynomial.X ^ j * (Polynomial.C β * pk1) = β • (Polynomial.X ^ j * pk1) by
        rw [Polynomial.smul_eq_C_mul]; ring, map_smul,
      apply_X_pow_mul_gramianOrthPoly (by omega) hG_prev L (fun r _ ↦ hL r (by omega)) hj_lt,
      smul_zero, sub_zero]
  · rw [show Polynomial.X ^ (k - 1) * ((Polynomial.X - Polynomial.C α) * pk) =
        pk * Polynomial.X ^ k - α • (Polynomial.X ^ (k - 1) * pk) by
          rw [Polynomial.smul_eq_C_mul, show Polynomial.X ^ k = Polynomial.X ^ (k - 1) *
            Polynomial.X by rw [← pow_succ, Nat.sub_add_cancel hk1]]; ring, map_sub, map_smul,
      sigmaDiag_eq_apply_gramianOrthPoly_mul_X_pow u k (by omega) L (fun r _ ↦ hL r (by omega)),
      apply_X_pow_mul_gramianOrthPoly (by omega) hG_cur L (fun r _ ↦ hL r (by omega)) (by omega),
      smul_zero, sub_zero,
      show Polynomial.X ^ (k - 1) * (Polynomial.C β * pk1) = β • (pk1 * Polynomial.X ^ (k - 1)) by
        rw [Polynomial.smul_eq_C_mul]; ring, map_smul, smul_eq_mul,
      sigmaDiag_eq_apply_gramianOrthPoly_mul_X_pow u (k - 1) (by omega) L
        (fun r _ ↦ hL r (by omega))]; dsimp only [β]
    rw [gramianThreeTermBeta_of_le u hk1 (by omega), div_mul_cancel₀ _ hσ_prev, sub_self]
  · rw [show j = k by omega, show Polynomial.X ^ k * ((Polynomial.X - Polynomial.C α) * pk) =
        pk * Polynomial.X ^ (k + 1) - α • (pk * Polynomial.X ^ k) by
          rw [Polynomial.smul_eq_C_mul, pow_succ]; ring, map_sub, map_smul, smul_eq_mul,
      sigmaSuper_eq_apply_gramianOrthPoly_mul_X_pow u k hk L hL,
      sigmaDiag_eq_apply_gramianOrthPoly_mul_X_pow u k (by omega) L (fun r _ ↦ hL r (by omega)),
      show Polynomial.X ^ k * (Polynomial.C β * pk1) = β • (pk1 * Polynomial.X ^ (k - 1 + 1)) by
        rw [Polynomial.smul_eq_C_mul, show k - 1 + 1 = k by omega]; ring,
      map_smul, smul_eq_mul, sigmaSuper_eq_apply_gramianOrthPoly_mul_X_pow u (k - 1) (by omega)
        L (fun r _ ↦ hL r (by omega))]; dsimp only [α, β]
    rw [gramianThreeTermAlpha_of_pos u hk1 hk, gramianThreeTermBeta_of_le u hk1 (by omega)]
    field_simp [hσ_cur, hσ_prev]; ring

/-- Identification of `gramianOrthPoly` with `monicThreeTermPoly` for $k \le N + 1$. -/
theorem gramianOrthPoly_eq_monicThreeTerm {M : ℕ} (u : Fin (M + 1) → ℝ) {N : ℕ}
    (hN : 2 * N + 1 ≤ M) (hG : ∀ k (hk : k ≤ N), IsUnit (gramianSubmatrix u k (by omega)))
    (hσ : ∀ k (hk : k ≤ N), sigmaDiag u k (by omega) ≠ 0) :
    ∀ k (hk : k ≤ N + 1), gramianOrthPoly u k (by omega) =
      monicThreeTermPoly (gramianThreeTermAlpha u) (gramianThreeTermBeta u) k := by
  intro k; induction k using Nat.twoStepInduction with
  | zero => intro _; simp
  | one =>
    intro _; rw [gramianOrthPoly_succ_eq_tildeOrthPoly_sub u 0 (by omega) (hG 0 (Nat.zero_le N))
      (hσ 0 (Nat.zero_le N)), tildeOrthPoly_zero, gramianOrthPoly_zero, mul_one,
      monicThreeTermPoly_one, gramianThreeTermAlpha_zero u (by omega)]
  | more m ih0 ih1 =>
    intro hm
    have hsub : gramianOrthPoly u (m + 1 - 1) (by omega) = gramianOrthPoly u m (by omega) := rfl
    rw [gramianOrthPoly_succ_succ_eq_threeTerm (k := m + 1) u (by omega) (by omega)
      (hG m (by omega)) (hG (m + 1) (by omega)) (hσ m (by omega)) (hσ (m + 1) (by omega)),
      hsub, ih1 (by omega), ih0 (by omega), monicThreeTermPoly_add_two]
/-- Positive-definite specialization of `gramianOrthPoly_eq_monicThreeTerm`. -/
theorem gramianOrthPoly_eq_monicThreeTerm_of_posDef {M : ℕ} {u : Fin (M + 1) → ℝ} {N : ℕ}
    (hN : 2 * N + 1 ≤ M) (hpos : (gramianMatrix u N (by omega)).PosDef)
    {k : ℕ} (hk : k ≤ N + 1) : gramianOrthPoly u k (by omega) =
      monicThreeTermPoly (gramianThreeTermAlpha u) (gramianThreeTermBeta u) k := by
  refine gramianOrthPoly_eq_monicThreeTerm u hN (fun m hm ↦ ?_) (fun m hm ↦ ?_) k hk
  · rw [show gramianSubmatrix u m (by omega) =
        (gramianMatrix u N (by omega)).submatrix (fun i : Fin m ↦ ⟨i, by omega⟩)
          (fun i : Fin m ↦ ⟨i, by omega⟩) by ext; simp [gramianMatrix_apply]]
    exact (hpos.submatrix fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)).isUnit
  · exact (((posDef_gramianMatrix_iff_sigmaDiag_pos u m (by omega)).mp
      (posDef_gramianMatrix_le (by omega) hpos hm)).2).ne'
/-- For $u \in \mathcal{R}$, `gramianOrthPoly u n hn` has $n$ strictly increasing real roots. -/
theorem exists_strictMono_roots_gramianOrthPoly {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : u ∈ realizableMoments M) (n : ℕ) (hn : 2 * n ≤ M + 1) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ ∀ i : Fin n, (gramianOrthPoly u n hn).IsRoot (r i) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  · let w : Fin (M + 2) → ℝ := Fin.snoc u 0; let N : ℕ := n - 1
    have hw_pd : (gramianMatrix w N (by omega)).PosDef := by
      rw [gramianMatrix_def, gramianSubmatrix_snoc u 0 (N + 1) (by omega), ← gramianMatrix_def]
      exact posDef_gramianMatrix_of_mem_realizableMoments hu N (by omega)
    rw [← gramianOrthPoly_snoc u 0 n hn,
      gramianOrthPoly_eq_monicThreeTerm_of_posDef (N := N) (by omega) hw_pd (by omega)]
    exact exists_strictMono_roots_monicThreeTerm n fun k hk1 _ ↦
      gramianThreeTermBeta_pos_of_posDef (by omega) hw_pd hk1 (by omega)

/-! ### Part 4: Smoothness of Gramian Linear Solves and Moment-Gradient Operator Identities -/

private lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ ∏ i ∈ s, f i w) := by
  classical induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert a s has ih =>
    rw [funext fun _ ↦ Finset.prod_insert has]; exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_det_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j : Fin m, ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ A w i j)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ (A w).det) := by
  rw [show (fun w ↦ (A w).det) = fun w ↦ ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, A w (σ i) i by ext; simp [Matrix.det_apply']]
  exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul (contDiff_finset_prod Finset.univ fun i _ ↦ hA (σ i) i)

private lemma contDiff_adjugate_apply_of_entries {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j : Fin m, ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ A w i j)) (i j : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ (A w).adjugate i j) := by
  rw [funext fun w ↦ Matrix.adjugate_apply (A w) i j]
  refine contDiff_det_of_entries fun r s ↦ ?_; by_cases hr : r = j
  · subst hr; simp [contDiff_const]
  · simp [Matrix.updateRow_ne hr, hA r s]

/-- Entrywise $C^\infty$ smoothness of `w ↦ (gramianSubmatrix w m hm)⁻¹` where invertible. -/
theorem contDiffAt_gramianSubmatrix_inv_apply {N : ℕ} {w : Fin (N + 1) → ℝ} {m : ℕ}
    (hm : 2 * m ≤ N + 2) (hG : IsUnit (gramianSubmatrix w m hm)) (i j : Fin m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w' ↦ (gramianSubmatrix w' m hm)⁻¹ i j) w := by
  have hentry : ∀ r s : Fin m, ContDiff ℝ (⊤ : ℕ∞) (fun w' ↦ gramianSubmatrix w' m hm r s) :=
    fun r s ↦ by
      simp only [gramianSubmatrix_apply]
      exact contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℝ) ⟨(r : ℕ) + (s : ℕ), by omega⟩
  rw [show (fun w' ↦ (gramianSubmatrix w' m hm)⁻¹ i j) =
      fun w' ↦ ((gramianSubmatrix w' m hm).det)⁻¹ * (gramianSubmatrix w' m hm).adjugate i j by
        ext; simp [Matrix.inv_def]]
  exact ((contDiff_det_of_entries hentry).contDiffAt.inv
    (((Matrix.isUnit_iff_isUnit_det _).mp hG).ne_zero)).mul
    (contDiff_adjugate_apply_of_entries hentry i j).contDiffAt
/-- $C^\infty$ smoothness of `w ↦ (gramianSubmatrix w m hm)⁻¹ *ᵥ momentSlice w start m h`. -/
theorem contDiffAt_gramianSubmatrix_inv_mulVec {N : ℕ} {w : Fin (N + 1) → ℝ} {m start : ℕ}
    (hm : 2 * m ≤ N + 2) (h : start + m ≤ N + 1) (hG : IsUnit (gramianSubmatrix w m hm)) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w' ↦ (gramianSubmatrix w' m hm)⁻¹ *ᵥ momentSlice w' start m h) w := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, momentSlice_apply]
  exact ContDiffAt.sum fun j _ ↦ (contDiffAt_gramianSubmatrix_inv_apply hm hG i j).mul
    (contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℝ) ⟨start + (j : ℕ), by omega⟩).contDiffAt
/-- $C^\infty$ smoothness of the Gramian inverse bilinear form in `w`. -/
theorem contDiffAt_dotProduct_gramianSubmatrix_inv {N : ℕ} {w : Fin (N + 1) → ℝ} {m s₁ s₂ : ℕ}
    (hm : 2 * m ≤ N + 2) (h₁ : s₁ + m ≤ N + 1) (h₂ : s₂ + m ≤ N + 1)
    (hG : IsUnit (gramianSubmatrix w m hm)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w' ↦ dotProduct (momentSlice w' s₁ m h₁)
      ((gramianSubmatrix w' m hm)⁻¹ *ᵥ momentSlice w' s₂ m h₂)) w := by
  have hvec := contDiffAt_pi.mp (contDiffAt_gramianSubmatrix_inv_mulVec hm h₂ hG)
  simp only [dotProduct, momentSlice_apply]
  exact ContDiffAt.sum fun i _ ↦
    (contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℝ) ⟨s₁ + (i : ℕ), by omega⟩).contDiffAt.mul (hvec i)
/-- $C^\infty$ smoothness of `sigmaDiag` at any `w` with invertible $G_{k-1}$. -/
theorem contDiffAt_sigmaDiag {N : ℕ} {w : Fin (N + 1) → ℝ} {k : ℕ} (hk : 2 * k ≤ N)
    (hG : IsUnit (gramianSubmatrix w k (by omega))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w' ↦ sigmaDiag w' k hk) w := by
  rw [funext fun w' ↦ sigmaDiag_def w' k hk]
  exact (contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℝ) ⟨2 * k, by omega⟩).contDiffAt.sub
    (contDiffAt_dotProduct_gramianSubmatrix_inv (by omega) (by omega) (by omega) hG)
/-- $C^\infty$ smoothness of `sigmaSuper` at any `w` with invertible $G_{k-1}$. -/
theorem contDiffAt_sigmaSuper {N : ℕ} {w : Fin (N + 1) → ℝ} {k : ℕ} (hk : 2 * k + 1 ≤ N)
    (hG : IsUnit (gramianSubmatrix w k (by omega))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w' ↦ sigmaSuper w' k hk) w := by
  rw [funext fun w' ↦ sigmaSuper_def w' k hk]
  exact (contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℝ) ⟨2 * k + 1, by omega⟩).contDiffAt.sub
    (contDiffAt_dotProduct_gramianSubmatrix_inv (by omega) (by omega) (by omega) hG)
/-- $C^\infty$ smoothness of `sigmaSkip` at any `w` with invertible $G_{k-2}$. -/
theorem contDiffAt_sigmaSkip {N : ℕ} {w : Fin (N + 1) → ℝ} {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ N) (hG : IsUnit (gramianSubmatrix w (k - 1) (by omega))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w' ↦ sigmaSkip w' k hk1 hk) w := by
  rw [funext fun w' ↦ sigmaSkip_def w' k hk1 hk]
  exact (contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℝ) ⟨2 * k, by omega⟩).contDiffAt.sub
    (contDiffAt_dotProduct_gramianSubmatrix_inv (by omega) (by omega) (by omega) hG)

/-- Moment-gradient polynomial operator $\sum_{j=0}^N (\partial_{w_j} F(w)) X^j$. -/
noncomputable def momentGradPoly {N : ℕ} (F : (Fin (N + 1) → ℝ) → ℝ)
    (w : Fin (N + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (N + 1), Polynomial.C (fderiv ℝ F w (Pi.single j 1)) * Polynomial.X ^ (j : ℕ)
/-- Definitional unfolding of `momentGradPoly`. -/
theorem momentGradPoly_def {N : ℕ} (F : (Fin (N + 1) → ℝ) → ℝ) (w : Fin (N + 1) → ℝ) :
    momentGradPoly F w = ∑ j : Fin (N + 1),
      Polynomial.C (fderiv ℝ F w (Pi.single j 1)) * Polynomial.X ^ (j : ℕ) := by rfl
/-- Evaluating `momentGradPoly F w` at $c$ gives `fderiv ℝ F w` along $(1, c, \dots, c^N)$. -/
theorem eval_momentGradPoly_eq_fderiv {N : ℕ} (F : (Fin (N + 1) → ℝ) → ℝ)
    (w : Fin (N + 1) → ℝ) (c : ℝ) :
    (momentGradPoly F w).eval c = fderiv ℝ F w (fun j : Fin (N + 1) ↦ c ^ (j : ℕ)) := by
  let vc : Fin (N + 1) → ℝ := fun j ↦ c ^ (j : ℕ)
  rw [momentGradPoly_def, Polynomial.eval_finsetSum,
    show (fun j : Fin (N + 1) ↦ c ^ (j : ℕ)) = ∑ j : Fin (N + 1), vc j • Pi.single j (1 : ℝ) by
      ext; simp [vc, Pi.single_apply], map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_smul,
    smul_eq_mul, mul_comm]

private lemma hasDerivAt_vandermondeLine {N : ℕ} (w : Fin (N + 1) → ℝ) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ w + t • fun j : Fin (N + 1) ↦ c ^ (j : ℕ))
      (fun j : Fin (N + 1) ↦ c ^ (j : ℕ)) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (fun j : Fin (N + 1) ↦ c ^ (j : ℕ))).const_add w
  rwa [one_smul] at h
private lemma hasDerivAt_along_vandermonde {N : ℕ} {F : (Fin (N + 1) → ℝ) → ℝ}
    {w : Fin (N + 1) → ℝ} (hF : DifferentiableAt ℝ F w) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ F (w + t • fun j : Fin (N + 1) ↦ c ^ (j : ℕ)))
      ((momentGradPoly F w).eval c) 0 := by
  rw [eval_momentGradPoly_eq_fderiv F w c]
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_vandermondeLine w c) (by simp)
private lemma differentiableAt_coord {N : ℕ} (w : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    DifferentiableAt ℝ (fun w' : Fin (N + 1) → ℝ ↦ w' j) w :=
  (contDiff_apply (n := (⊤ : ℕ∞)) ℝ (fun _ : Fin (N + 1) ↦ ℝ) j).contDiffAt.differentiableAt
    (by simp)

/-- Moment-gradient polynomial of a single coordinate functional $w \mapsto w_j$. -/
theorem momentGradPoly_coord {N : ℕ} (w : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    momentGradPoly (fun w' ↦ w' j) w = Polynomial.X ^ (j : ℕ) := by
  apply Polynomial.funext; intro c
  have hd1 := hasDerivAt_along_vandermonde (differentiableAt_coord w j) c
  have hd2 : HasDerivAt (fun t : ℝ ↦ w j + t * c ^ (j : ℕ)) (c ^ (j : ℕ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (c ^ (j : ℕ))).const_add (w j)
    rwa [one_mul] at h
  rw [hd1.unique hd2, Polynomial.eval_pow, Polynomial.eval_X]
/-- Linearity (`add`) of `momentGradPoly`. -/
theorem momentGradPoly_add {N : ℕ} {F G : (Fin (N + 1) → ℝ) → ℝ} {w : Fin (N + 1) → ℝ}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    momentGradPoly (fun w' ↦ F w' + G w') w = momentGradPoly F w + momentGradPoly G w := by
  apply Polynomial.funext; intro c; rw [Polynomial.eval_add]
  exact (hasDerivAt_along_vandermonde (hF.add hG) c).unique
    ((hasDerivAt_along_vandermonde hF c).add (hasDerivAt_along_vandermonde hG c))
/-- Linearity (`sub`) of `momentGradPoly`. -/
theorem momentGradPoly_sub {N : ℕ} {F G : (Fin (N + 1) → ℝ) → ℝ} {w : Fin (N + 1) → ℝ}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    momentGradPoly (fun w' ↦ F w' - G w') w = momentGradPoly F w - momentGradPoly G w := by
  apply Polynomial.funext; intro c; rw [Polynomial.eval_sub]
  exact (hasDerivAt_along_vandermonde (hF.sub hG) c).unique
    ((hasDerivAt_along_vandermonde hF c).sub (hasDerivAt_along_vandermonde hG c))
/-- Scalar multiplication rule for `momentGradPoly`. -/
theorem momentGradPoly_const_mul {N : ℕ} (a : ℝ) {F : (Fin (N + 1) → ℝ) → ℝ}
    {w : Fin (N + 1) → ℝ} (hF : DifferentiableAt ℝ F w) :
    momentGradPoly (fun w' ↦ a * F w') w = Polynomial.C a * momentGradPoly F w := by
  apply Polynomial.funext; intro c; rw [Polynomial.eval_mul, Polynomial.eval_C]
  exact (hasDerivAt_along_vandermonde (hF.const_mul a) c).unique
    ((hasDerivAt_along_vandermonde hF c).const_mul a)
/-- Leibniz product rule for `momentGradPoly`. -/
theorem momentGradPoly_mul {N : ℕ} {F G : (Fin (N + 1) → ℝ) → ℝ} {w : Fin (N + 1) → ℝ}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    momentGradPoly (fun w' ↦ F w' * G w') w =
      Polynomial.C (G w) * momentGradPoly F w + Polynomial.C (F w) * momentGradPoly G w := by
  apply Polynomial.funext; intro c
  have h1 := hasDerivAt_along_vandermonde (hF.mul hG) c
  have h2 := (hasDerivAt_along_vandermonde hF c).mul (hasDerivAt_along_vandermonde hG c)
  simp only [zero_smul, add_zero] at h2; change (momentGradPoly (F * G) w).eval c = _
  rw [h1.unique h2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C]; ring
/-- Quotient rule for `momentGradPoly` when $G(w) \ne 0$. -/
theorem momentGradPoly_div {N : ℕ} {F G : (Fin (N + 1) → ℝ) → ℝ} {w : Fin (N + 1) → ℝ}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) (hGw : G w ≠ 0) :
    momentGradPoly (fun w' ↦ F w' / G w') w = Polynomial.C (G w ^ 2)⁻¹ *
      (Polynomial.C (G w) * momentGradPoly F w - Polynomial.C (F w) * momentGradPoly G w) := by
  apply Polynomial.funext; intro c
  have hG_inv : DifferentiableAt ℝ (fun w' ↦ (G w')⁻¹) w :=
    (((contDiffAt_id (n := (⊤ : ℕ∞)) (x := G w)).inv hGw).differentiableAt (by simp)).comp w hG
  have hFG : DifferentiableAt ℝ (fun w' ↦ F w' / G w') w := by
    simp_rw [div_eq_mul_inv]; exact hF.mul hG_inv
  have h1 := hasDerivAt_along_vandermonde hFG c
  have hw0 : (w + (0 : ℝ) • fun j : Fin (N + 1) ↦ c ^ (j : ℕ)) = w := by simp
  have h2 := (hasDerivAt_along_vandermonde hF c).div (hasDerivAt_along_vandermonde hG c)
    (by simpa [hw0] using hGw)
  simp only [hw0] at h2; change (momentGradPoly (fun w' ↦ F w' / G w') w).eval c = _
  rw [h1.unique h2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]; ring

private lemma hasDerivAt_fin_sum {m : ℕ} {f : Fin m → ℝ → ℝ} {f' : Fin m → ℝ} {t₀ : ℝ}
    (hf : ∀ j : Fin m, HasDerivAt (f j) (f' j) t₀) :
    HasDerivAt (fun t ↦ ∑ j : Fin m, f j t) (∑ j : Fin m, f' j) t₀ :=
  (HasDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun j _ ↦ hf j).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Master moment-gradient identity for Gramian inverse bilinear forms. -/
theorem momentGradPoly_dotProduct_gramianSubmatrix_inv {N : ℕ} {w : Fin (N + 1) → ℝ}
    {m s₁ s₂ : ℕ} (hm : 2 * m ≤ N + 2) (h₁ : s₁ + m ≤ N + 1) (h₂ : s₂ + m ≤ N + 1)
    (hG : IsUnit (gramianSubmatrix w m hm)) :
    let P₁ : ℝ[X] := ∑ i : Fin m,
      Polynomial.C (((gramianSubmatrix w m hm)⁻¹ *ᵥ momentSlice w s₁ m h₁) i) *
        Polynomial.X ^ (i : ℕ)
    let P₂ : ℝ[X] := ∑ i : Fin m,
      Polynomial.C (((gramianSubmatrix w m hm)⁻¹ *ᵥ momentSlice w s₂ m h₂) i) *
        Polynomial.X ^ (i : ℕ)
    momentGradPoly (fun w' ↦ dotProduct (momentSlice w' s₁ m h₁)
      ((gramianSubmatrix w' m hm)⁻¹ *ᵥ momentSlice w' s₂ m h₂)) w =
      Polynomial.X ^ s₁ * P₂ + Polynomial.X ^ s₂ * P₁ - P₁ * P₂ := by
  intro P₁ P₂; apply Polynomial.funext; intro c
  let vc : Fin (N + 1) → ℝ := fun j ↦ c ^ (j : ℕ); let γ := fun t : ℝ ↦ w + t • vc
  have hγ0 : γ 0 = w := by simp [γ]
  let x : ℝ → (Fin m → ℝ) := fun t ↦ (gramianSubmatrix (γ t) m hm)⁻¹ *ᵥ momentSlice (γ t) s₂ m h₂
  have hx_diff : DifferentiableAt ℝ x 0 :=
    (((contDiffAt_gramianSubmatrix_inv_mulVec hm h₂ hG).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_vandermondeLine w c)
      hγ0.symm).differentiableAt
  let x' : Fin m → ℝ := fun j ↦ deriv (fun t ↦ x t j) 0
  have hx_coord : ∀ j : Fin m, HasDerivAt (fun t ↦ x t j) (x' j) 0 := fun j ↦
    (differentiableAt_pi.mp hx_diff j).hasDerivAt
  have hdet_cont : Continuous (fun t : ℝ ↦ (gramianSubmatrix (γ t) m hm).det) :=
    (contDiff_det_of_entries fun i j ↦ by
      simp only [γ, gramianSubmatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact contDiff_const.add (contDiff_id.mul contDiff_const)).continuous
  have hdet0 : (gramianSubmatrix (γ 0) m hm).det ≠ 0 := by
    rw [hγ0]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hG).ne_zero
  have hev_eq : (fun t : ℝ ↦ gramianSubmatrix (γ t) m hm *ᵥ x t) =ᶠ[nhds 0]
      fun t : ℝ ↦ momentSlice (γ t) s₂ m h₂ :=
    Filter.Eventually.mono ((isOpen_ne.preimage hdet_cont).mem_nhds hdet0) fun t ht ↦ by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),
        Matrix.one_mulVec]
  have hlin_deriv : ∀ idx : Fin (N + 1),
      HasDerivAt (fun t : ℝ ↦ γ t idx) (c ^ (idx : ℕ)) 0 := fun idx ↦ by
    simp only [γ, vc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (c ^ (idx : ℕ))).const_add (w idx)
    rwa [one_mul] at h
  have hGx' : ∀ i : Fin m, (gramianSubmatrix w m hm *ᵥ x') i =
      c ^ (s₂ + (i : ℕ)) - ∑ j : Fin m, c ^ ((i : ℕ) + (j : ℕ)) * x 0 j := fun i ↦ by
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ momentSlice (γ t) s₂ m h₂ i)
        (c ^ (s₂ + (i : ℕ))) 0 := by
      simp only [momentSlice_apply]; exact hlin_deriv ⟨s₂ + (i : ℕ), by omega⟩
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin m, gramianSubmatrix (γ t) m hm i j * x t j)
        (∑ j : Fin m, (c ^ ((i : ℕ) + (j : ℕ)) * x 0 j +
          gramianSubmatrix w m hm i j * x' j)) 0 :=
      hasDerivAt_fin_sum fun j ↦ by
        have hAij : HasDerivAt (fun t : ℝ ↦ gramianSubmatrix (γ t) m hm i j)
            (c ^ ((i : ℕ) + (j : ℕ))) 0 := by
          simp only [gramianSubmatrix_apply]; exact hlin_deriv ⟨(i : ℕ) + (j : ℕ), by omega⟩
        have hmul := hAij.mul (hx_coord j); rwa [hγ0] at hmul
    have heq_d := (hd_lhs.congr_of_eventuallyEq
      (Filter.Eventually.mono hev_eq fun t ht ↦ (congrFun ht i).symm)).unique hd_rhs
    rw [Finset.sum_add_distrib] at heq_d; simp only [Matrix.mulVec, dotProduct]; linarith
  have hd_Q : HasDerivAt (fun t : ℝ ↦ dotProduct (momentSlice (γ t) s₁ m h₁) (x t))
      (∑ i : Fin m, (c ^ (s₁ + (i : ℕ)) * x 0 i + momentSlice w s₁ m h₁ i * x' i)) 0 := by
    simp only [dotProduct]; refine hasDerivAt_fin_sum fun i ↦ ?_
    have ha_i : HasDerivAt (fun t : ℝ ↦ momentSlice (γ t) s₁ m h₁ i)
        (c ^ (s₁ + (i : ℕ))) 0 := by
      simp only [momentSlice_apply]; exact hlin_deriv ⟨s₁ + (i : ℕ), by omega⟩
    have hmul := ha_i.mul (hx_coord i); rwa [hγ0] at hmul
  let y₀ : Fin m → ℝ := (gramianSubmatrix w m hm)⁻¹ *ᵥ momentSlice w s₁ m h₁
  have hx0 : x 0 = (gramianSubmatrix w m hm)⁻¹ *ᵥ momentSlice w s₂ m h₂ := by simp [x, hγ0]
  have hsymm_dot : (∑ i : Fin m, momentSlice w s₁ m h₁ i * x' i) =
      ∑ i : Fin m, y₀ i * (gramianSubmatrix w m hm *ᵥ x') i := by
    change dotProduct (momentSlice w s₁ m h₁) x' = dotProduct y₀ (gramianSubmatrix w m hm *ᵥ x')
    rw [show momentSlice w s₁ m h₁ = gramianSubmatrix w m hm *ᵥ y₀ by
        dsimp only [y₀]; rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.one_mulVec],
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_gramianSubmatrix w m hm).eq, dotProduct_comm]
  have hF_diff := (contDiffAt_dotProduct_gramianSubmatrix_inv hm h₁ h₂ hG).differentiableAt
    (by simp)
  rw [(hasDerivAt_along_vandermonde hF_diff c).unique hd_Q, Finset.sum_add_distrib, hsymm_dot]
  have hP1 : P₁.eval c = ∑ i : Fin m, y₀ i * c ^ (i : ℕ) := by
    simp [P₁, y₀, Polynomial.eval_finsetSum]
  have hP2 : P₂.eval c = ∑ j : Fin m, x 0 j * c ^ (j : ℕ) := by
    simp [P₂, hx0, Polynomial.eval_finsetSum]
  rw [show (∑ i : Fin m, c ^ (s₁ + (i : ℕ)) * x 0 i) = c ^ s₁ * P₂.eval c by
      rw [hP2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring,
    show (∑ i : Fin m, y₀ i * (gramianSubmatrix w m hm *ᵥ x') i) =
        c ^ s₂ * P₁.eval c - P₁.eval c * P₂.eval c by
      rw [show (∑ i : Fin m, y₀ i * (gramianSubmatrix w m hm *ᵥ x') i) =
          (∑ i : Fin m, y₀ i * c ^ (s₂ + (i : ℕ))) -
            ∑ i : Fin m, y₀ i * ∑ j : Fin m, c ^ ((i : ℕ) + (j : ℕ)) * x 0 j by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hGx' i, mul_sub], hP1, hP2]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma differentiableAt_gramianForm {N : ℕ} {w : Fin (N + 1) → ℝ} {m s₁ s₂ : ℕ}
    (hm : 2 * m ≤ N + 2) (h₁ : s₁ + m ≤ N + 1) (h₂ : s₂ + m ≤ N + 1)
    (hG : IsUnit (gramianSubmatrix w m hm)) :
    DifferentiableAt ℝ (fun w' ↦ dotProduct (momentSlice w' s₁ m h₁)
      ((gramianSubmatrix w' m hm)⁻¹ *ᵥ momentSlice w' s₂ m h₂)) w :=
  (contDiffAt_dotProduct_gramianSubmatrix_inv hm h₁ h₂ hG).differentiableAt (by simp)

/-- Moment-gradient identity $(1, \dots, X^N) \cdot \mathrm{grad}(\sigma_{k,k})(w) = p_k(X)^2$. -/
theorem momentGradPoly_sigmaDiag {N : ℕ} {w : Fin (N + 1) → ℝ} (k : ℕ) (hk : 2 * k ≤ N)
    (hG : IsUnit (gramianSubmatrix w k (by omega))) :
    momentGradPoly (fun w' ↦ sigmaDiag w' k hk) w =
      gramianOrthPoly w k (by omega) * gramianOrthPoly w k (by omega) := by
  rw [funext fun w' ↦ sigmaDiag_def w' k hk,
    momentGradPoly_sub (differentiableAt_coord w ⟨2 * k, by omega⟩)
      (differentiableAt_gramianForm (by omega) (by omega) (by omega) hG),
    momentGradPoly_coord w ⟨2 * k, by omega⟩,
    momentGradPoly_dotProduct_gramianSubmatrix_inv (by omega) (by omega) (by omega) hG,
    gramianOrthPoly_def]
  simp only [two_mul, pow_add]; ring
/-- Moment-gradient identity for $\sigma_{k,k+1}$ as $\widetilde{p}_{k+1}(X) p_k(X)$. -/
theorem momentGradPoly_sigmaSuper {N : ℕ} {w : Fin (N + 1) → ℝ} (k : ℕ) (hk : 2 * k + 1 ≤ N)
    (hG : IsUnit (gramianSubmatrix w k (by omega))) :
    momentGradPoly (fun w' ↦ sigmaSuper w' k hk) w =
      tildeOrthPoly w k (by omega) * gramianOrthPoly w k (by omega) := by
  rw [funext fun w' ↦ sigmaSuper_def w' k hk,
    momentGradPoly_sub (differentiableAt_coord w ⟨2 * k + 1, by omega⟩)
      (differentiableAt_gramianForm (by omega) (by omega) (by omega) hG),
    momentGradPoly_coord w ⟨2 * k + 1, by omega⟩,
    momentGradPoly_dotProduct_gramianSubmatrix_inv (by omega) (by omega) (by omega) hG,
    tildeOrthPoly_def, gramianOrthPoly_def]
  simp only [show 2 * k + 1 = (k + 1) + k by omega, pow_add]; ring
/-- Rewritten moment-gradient identity for $\sigma_{k,k+1}$ via $p_{k+1}$ and $p_k$. -/
theorem momentGradPoly_sigmaSuper_eq_add {N : ℕ} {w : Fin (N + 1) → ℝ} (k : ℕ)
    (hk : 2 * k + 1 ≤ N) (hG : IsUnit (gramianSubmatrix w k (by omega)))
    (hσ : sigmaDiag w k (by omega) ≠ 0) :
    momentGradPoly (fun w' ↦ sigmaSuper w' k hk) w =
      (gramianOrthPoly w (k + 1) (by omega) +
        Polynomial.C (sigmaSuper w k hk / sigmaDiag w k (by omega)) *
          gramianOrthPoly w k (by omega)) * gramianOrthPoly w k (by omega) := by
  rw [momentGradPoly_sigmaSuper k hk hG,
    gramianOrthPoly_succ_eq_tildeOrthPoly_sub w k hk hG hσ]; ring
/-- Moment-gradient identity for $\sigma_{k-1,k+1}$ when $G_{k-2}(w)$ is invertible. -/
theorem momentGradPoly_sigmaSkip {N : ℕ} {w : Fin (N + 1) → ℝ} (k : ℕ) (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ N) (hG : IsUnit (gramianSubmatrix w (k - 1) (by omega))) :
    momentGradPoly (fun w' ↦ sigmaSkip w' k hk1 hk) w =
      (Polynomial.X ^ (k + 1) - ∑ i : Fin (k - 1),
        Polynomial.C (((gramianSubmatrix w (k - 1) (by omega))⁻¹ *ᵥ
          momentSlice w (k + 1) (k - 1) (by omega)) i) * Polynomial.X ^ (i : ℕ)) *
        gramianOrthPoly w (k - 1) (by omega) := by
  rw [funext fun w' ↦ sigmaSkip_def w' k hk1 hk,
    momentGradPoly_sub (differentiableAt_coord w ⟨2 * k, by omega⟩)
      (differentiableAt_gramianForm (by omega) (by omega) (by omega) hG),
    momentGradPoly_coord w ⟨2 * k, by omega⟩,
    momentGradPoly_dotProduct_gramianSubmatrix_inv (by omega) (by omega) (by omega) hG,
    gramianOrthPoly_def]
  simp only [show 2 * k = (k + 1) + (k - 1) by omega, pow_add]; ring
/-- Rewritten moment-gradient identity for $\sigma_{k-1,k+1}$ via $\widetilde{p}_{k+1}$. -/
theorem momentGradPoly_sigmaSkip_eq_tildeOrthPoly_add {N : ℕ} {w : Fin (N + 1) → ℝ} (k : ℕ)
    (hk1 : 1 ≤ k) (hk : 2 * k ≤ N) (hG : IsUnit (gramianSubmatrix w (k - 1) (by omega)))
    (hσ : sigmaDiag w (k - 1) (by omega) ≠ 0) :
    momentGradPoly (fun w' ↦ sigmaSkip w' k hk1 hk) w =
      (tildeOrthPoly w k hk +
        Polynomial.C (sigmaSkip w k hk1 hk / sigmaDiag w (k - 1) (by omega)) *
          gramianOrthPoly w (k - 1) (by omega)) * gramianOrthPoly w (k - 1) (by omega) := by
  rw [momentGradPoly_sigmaSkip k hk1 hk hG, tildeOrthPoly_eq_sub_sigmaSkip w k hk1 hk hG hσ]; ring

/-! ### Part 5: Probabilists' Hermite Identification on Standard Gaussian Moments -/

/-- Explicit identification of `TauCeti.hermiteℝ n` as mapped `Polynomial.hermite n`. -/
theorem hermiteℝ_eq_map_hermite (n : ℕ) :
    TauCeti.hermiteℝ n = (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  apply Polynomial.funext; intro x
  rw [TauCeti.eval_hermiteℝ, Polynomial.eval_map, Polynomial.aeval_def]; rfl
/-- Every probabilists' Hermite polynomial `TauCeti.hermiteℝ n` is monic. -/
theorem monic_hermiteℝ (n : ℕ) : (TauCeti.hermiteℝ n).Monic := by
  rw [hermiteℝ_eq_map_hermite]
  exact Polynomial.Monic.map (Int.castRingHom ℝ) (Polynomial.leadingCoeff_hermite n)
/-- Exact `natDegree` of `TauCeti.hermiteℝ n`. -/
@[simp, grind =] theorem natDegree_hermiteℝ (n : ℕ) : (TauCeti.hermiteℝ n).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (TauCeti.degree_hermiteℝ n)
/-- Vanishing of opposite-parity coefficients of `TauCeti.hermiteℝ n`. -/
theorem coeff_hermiteℝ_of_not_even {n k : ℕ} (h : ¬ Even (n + k)) :
    (TauCeti.hermiteℝ n).coeff k = 0 := by
  rw [hermiteℝ_eq_map_hermite, Polynomial.coeff_map, Polynomial.coeff_hermite, ite_eq_right h,
    map_zero]
/-- Pointwise parity evaluation $\mathrm{He}_n(-c) = (-1)^n \mathrm{He}_n(c)$. -/
theorem eval_hermiteℝ_neg (n : ℕ) (c : ℝ) :
    (TauCeti.hermiteℝ n).eval (-c) = (-1 : ℝ) ^ n * (TauCeti.hermiteℝ n).eval c := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hev : Even (n + k)
  · have hpar : (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
      rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd k with hk | hk
      · rw [hn.neg_one_pow, hk.neg_one_pow]
      · exact absurd hev (Nat.not_even_iff_odd.mpr (hn.add_odd hk))
      · exact absurd hev (Nat.not_even_iff_odd.mpr (hn.add_even hk))
      · rw [hn.neg_one_pow, hk.neg_one_pow]
    rw [neg_pow, ← mul_assoc, mul_comm ((TauCeti.hermiteℝ n).coeff k), hpar, mul_assoc]
  · rw [coeff_hermiteℝ_of_not_even hev, zero_mul, zero_mul, mul_zero]
/-- Parity of probabilists' Hermite polynomials $\mathrm{He}_n(-X) = (-1)^n \mathrm{He}_n(X)$. -/
theorem hermiteℝ_comp_neg_X (n : ℕ) :
    (TauCeti.hermiteℝ n).comp (-Polynomial.X) = (-1 : ℝ[X]) ^ n * TauCeti.hermiteℝ n := by
  apply Polynomial.funext; intro c
  rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, eval_hermiteℝ_neg,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]

/-- The standard Gaussian density $\phi = \mathcal{N}(0, 1)$ is an `IsDistributionDensity`. -/
theorem isDistributionDensity_stdGaussian :
    IsDistributionDensity (ProbabilityTheory.gaussianPDFReal 0 1) := by
  refine isDistributionDensity_iff.mpr
    ⟨measurable_gaussianPDFReal 0 1, fun c ↦ gaussianPDFReal_nonneg 0 1 c, ?_, fun r ↦ ?_⟩
  · rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero]; exact zero_lt_one
  · have hpow : Integrable (fun z : ℝ ↦ z ^ r) (gaussianReal 0 1) :=
      integrable_pow_of_integrable_exp_mul (X := id) one_ne_zero
        (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1)) r
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hpow
    simpa [toReal_gaussianPDF, mul_comm] using hpow

private lemma momentFunctional_stdGaussian_hermiteℝ_mul (m n : ℕ) :
    formalMomentFunctional (distributionMoment (ProbabilityTheory.gaussianPDFReal 0 1))
      (TauCeti.hermiteℝ m * TauCeti.hermiteℝ n) = if m = n then (n.factorial : ℝ) else 0 := by
  rw [← isDistributionDensity_stdGaussian.integral_eval_mul_eq_momentFunctional]
  simpa [Polynomial.eval_mul, TauCeti.eval_hermiteℝ] using
    TauCeti.integral_hermite_mul_hermite_mul_gaussianPDFReal m n

private lemma integral_pow_mul_hermiteℝ_stdGaussian_of_lt {j n : ℕ} (hjn : j < n) :
    (∫ c : ℝ, c ^ j * (TauCeti.hermiteℝ n).eval c *
      ProbabilityTheory.gaussianPDFReal 0 1 c) = 0 := by
  let L :=
    formalMomentFunctional (distributionMoment (ProbabilityTheory.gaussianPDFReal 0 1))
  rw [show (fun c : ℝ ↦ c ^ j * (TauCeti.hermiteℝ n).eval c *
        ProbabilityTheory.gaussianPDFReal 0 1 c) =
      fun c ↦ (Polynomial.X ^ j * TauCeti.hermiteℝ n).eval c *
        ProbabilityTheory.gaussianPDFReal 0 1 c by ext; simp,
    isDistributionDensity_stdGaussian.integral_eval_mul_eq_momentFunctional]
  suffices hgen : ∀ d < n, ∀ q : ℝ[X], q.degree ≤ (d : WithBot ℕ) →
      L (q * TauCeti.hermiteℝ n) = 0 from hgen j hjn (Polynomial.X ^ j) (by simp)
  intro d hd; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hqd; by_cases hq0 : q = 0
    · simp [hq0]
    · let m := q.natDegree; let a := q.leadingCoeff
      have hmn : m < n := (Polynomial.natDegree_le_of_degree_le hqd).trans_lt hd
      let r := q - Polynomial.C a * TauCeti.hermiteℝ m
      rw [show q * TauCeti.hermiteℝ n =
          r * TauCeti.hermiteℝ n + a • (TauCeti.hermiteℝ m * TauCeti.hermiteℝ n) by
            simp only [r, Polynomial.smul_eq_C_mul]; ring,
        map_add, map_smul, smul_eq_mul,
        show L (TauCeti.hermiteℝ m * TauCeti.hermiteℝ n) = 0 by
          dsimp only [L]; rw [momentFunctional_stdGaussian_hermiteℝ_mul,
            ite_eq_right (Nat.ne_of_lt hmn)], mul_zero, add_zero]
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hdeg_eq : q.degree = (Polynomial.C a * TauCeti.hermiteℝ m).degree := by
          rw [Polynomial.degree_eq_natDegree hq0,
            Polynomial.degree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hq0),
            TauCeti.degree_hermiteℝ]
        have hlc : q.leadingCoeff = (Polynomial.C a * TauCeti.hermiteℝ m).leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            (monic_hermiteℝ m).leadingCoeff, mul_one]
        have hr_lt := (Polynomial.degree_sub_lt_left hdeg_eq hq0 hlc).trans_eq
          (Polynomial.degree_eq_natDegree hq0)
        rw [Polynomial.degree_eq_natDegree hr0] at hr_lt
        have hm_lt : r.natDegree < m := WithBot.coe_lt_coe.mp hr_lt
        have hmd : m ≤ d := Polynomial.natDegree_le_of_degree_le hqd
        exact ih (m - 1) (by omega) (by omega) r
          (Polynomial.degree_le_of_natDegree_le (by omega))

private lemma stdGaussian_hmom_and_isUnit {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : ∀ k : Fin (M + 1),
      u k = ∫ c : ℝ, c ^ (k : ℕ) * ProbabilityTheory.gaussianPDFReal 0 1 c)
    (m : ℕ) (hm : 2 * m ≤ M + 2) :
    (∀ k : Fin (M + 1), distributionMoment (ProbabilityTheory.gaussianPDFReal 0 1) k = u k) ∧
      IsUnit (gramianSubmatrix u m hm) := by
  have hmom : ∀ k : Fin (M + 1),
      distributionMoment (ProbabilityTheory.gaussianPDFReal 0 1) k = u k := fun k ↦ by
    rw [distributionMoment_def]; exact (hu k).symm
  exact ⟨hmom, (posDef_gramianSubmatrix_of_mem_realizableMoments
    (mem_realizableMoments_iff.mpr ⟨_, isDistributionDensity_stdGaussian, hmom⟩) m hm).isUnit⟩

/-- Identification `gramianOrthPoly u n hn = TauCeti.hermiteℝ n` on standard Gaussian moments. -/
theorem gramianOrthPoly_stdGaussian_eq_hermiteℝ {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : ∀ k : Fin (M + 1),
      u k = ∫ c : ℝ, c ^ (k : ℕ) * ProbabilityTheory.gaussianPDFReal 0 1 c)
    (n : ℕ) (hn : 2 * n ≤ M + 1) : gramianOrthPoly u n hn = TauCeti.hermiteℝ n := by
  obtain ⟨hmom, hG⟩ := stdGaussian_hmom_and_isUnit hu n (by omega)
  symm; refine eq_gramianOrthPoly_of_monic_of_orth hn hG
    (formalMomentFunctional (distributionMoment (ProbabilityTheory.gaussianPDFReal 0 1)))
    (fun k _ ↦ by rw [formalMomentFunctional_X_pow]; exact hmom ⟨k, by omega⟩)
    (monic_hermiteℝ n) (natDegree_hermiteℝ n) fun j hj ↦ ?_
  rw [← isDistributionDensity_stdGaussian.integral_eval_mul_eq_momentFunctional]
  simpa using integral_pow_mul_hermiteℝ_stdGaussian_of_lt hj
/-- Odd-parity vanishing $\int \mathrm{He}_n(c) c^m \phi(c)\,dc = 0$ for odd $n + m$. -/
theorem integral_hermiteℝ_mul_pow_stdGaussian_of_odd {n m : ℕ} (hodd : Odd (n + m)) :
    (∫ c : ℝ, (TauCeti.hermiteℝ n).eval c * c ^ m *
      ProbabilityTheory.gaussianPDFReal 0 1 c) = 0 := by
  let g : ℝ → ℝ := fun c ↦
    (TauCeti.hermiteℝ n).eval c * c ^ m * ProbabilityTheory.gaussianPDFReal 0 1 c
  have hg_neg : ∀ c : ℝ, g (-c) = -g c := fun c ↦ by
    have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 (-c) =
        ProbabilityTheory.gaussianPDFReal 0 1 c := by simp [ProbabilityTheory.gaussianPDFReal]
    dsimp only [g]
    rw [eval_hermiteℝ_neg, neg_pow c m, hpdf,
      show ((-1 : ℝ) ^ n * (TauCeti.hermiteℝ n).eval c) * ((-1 : ℝ) ^ m * c ^ m) *
        ProbabilityTheory.gaussianPDFReal 0 1 c = (-1 : ℝ) ^ (n + m) * g c by
          dsimp only [g]; rw [pow_add]; ring, hodd.neg_one_pow]
    ring
  have hcomp : (∫ c : ℝ, g (-c)) = ∫ c : ℝ, g c := MeasureTheory.integral_neg_eq_self g volume
  have hneg : (∫ c : ℝ, g (-c)) = -∫ c : ℝ, g c := by simp only [hg_neg, integral_neg]
  linarith
/-- On standard Gaussian moments, $\sigma_{k,k} = k!$. -/
theorem sigmaDiag_stdGaussian {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : ∀ j : Fin (M + 1),
      u j = ∫ c : ℝ, c ^ (j : ℕ) * ProbabilityTheory.gaussianPDFReal 0 1 c)
    (k : ℕ) (hk : 2 * k ≤ M) : sigmaDiag u k hk = (k.factorial : ℝ) := by
  obtain ⟨hmom, hG⟩ := stdGaussian_hmom_and_isUnit hu k (by omega)
  rw [← sigmaDiag_eq_momentFunctional_sq u k hk hG _ (fun j _ ↦ hmom ⟨j, by omega⟩),
    gramianOrthPoly_stdGaussian_eq_hermiteℝ hu k (by omega), sq,
    momentFunctional_stdGaussian_hermiteℝ_mul, ite_eq_left rfl]
/-- On standard Gaussian moments, $\sigma_{k,k+1} = 0$. -/
theorem sigmaSuper_stdGaussian {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : ∀ j : Fin (M + 1),
      u j = ∫ c : ℝ, c ^ (j : ℕ) * ProbabilityTheory.gaussianPDFReal 0 1 c)
    (k : ℕ) (hk : 2 * k + 1 ≤ M) : sigmaSuper u k hk = 0 := by
  obtain ⟨hmom, _⟩ := stdGaussian_hmom_and_isUnit hu 0 (by omega)
  rw [← sigmaSuper_eq_integral isDistributionDensity_stdGaussian hmom k hk,
    gramianOrthPoly_stdGaussian_eq_hermiteℝ hu k (by omega)]
  exact integral_hermiteℝ_mul_pow_stdGaussian_of_odd ⟨k, by omega⟩
/-- On standard Gaussian moments, $\sigma_{k-1,k+1} = (k + 1)! / 2$ for $1 \le k$. -/
theorem sigmaSkip_stdGaussian {M : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : ∀ j : Fin (M + 1),
      u j = ∫ c : ℝ, c ^ (j : ℕ) * ProbabilityTheory.gaussianPDFReal 0 1 c)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : 2 * k ≤ M) :
    sigmaSkip u k hk1 hk = ((k + 1).factorial : ℝ) / 2 := by
  obtain ⟨hmom, hG⟩ := stdGaussian_hmom_and_isUnit hu (k - 1) (by omega)
  let L :=
    formalMomentFunctional (distributionMoment (ProbabilityTheory.gaussianPDFReal 0 1))
  rw [← sigmaSkip_eq_momentFunctional u k hk1 hk _ (fun j _ ↦ hmom ⟨j, by omega⟩),
    gramianOrthPoly_stdGaussian_eq_hermiteℝ hu (k - 1) (by omega)]
  let c₂ : ℝ := (((k + 1).choose 2 : ℕ) : ℝ)
  let q : ℝ[X] := Polynomial.X ^ (k + 1) - TauCeti.hermiteℝ (k + 1) -
    Polynomial.C c₂ * TauCeti.hermiteℝ (k - 1)
  have hself : ∀ r : ℕ, (TauCeti.hermiteℝ r).coeff r = 1 := fun r ↦ by
    rw [hermiteℝ_eq_map_hermite, Polynomial.coeff_map, Polynomial.coeff_hermite_self, map_one]
  have hq_deg : q.degree < ((k - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm; dsimp only [q]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul]
    rcases lt_trichotomy m (k + 1) with hlt | rfl | hgt
    · rw [ite_eq_right (Nat.ne_of_lt hlt)]
      by_cases hmk : m = k
      · rw [hmk, coeff_hermiteℝ_of_not_even (by rw [Nat.not_even_iff_odd]; exact ⟨k, by omega⟩),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_hermiteℝ]; omega)]; ring
      · rw [show m = k - 1 by omega]
        have h2 : 2 * 1 + (k - 1) = k + 1 := by omega
        have hdf : (2 * 1 - 1).doubleFactorial = 1 := rfl
        have hch : (k + 1).choose (k - 1) = (k + 1).choose 2 := by
          rw [show k - 1 = k + 1 - 2 by omega, Nat.choose_symm (by omega)]
        rw [hermiteℝ_eq_map_hermite, Polynomial.coeff_map, ← h2,
          Polynomial.coeff_hermite_explicit 1 (k - 1), h2, hdf, hch, hself (k - 1)]
        simp [c₂]
    · simp [hself (k + 1), Polynomial.coeff_eq_zero_of_natDegree_lt
        (show (TauCeti.hermiteℝ (k - 1)).natDegree < k + 1 by rw [natDegree_hermiteℝ]; omega)]
    · rw [ite_eq_right (Nat.ne_of_gt hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_hermiteℝ]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_hermiteℝ]; omega)]; ring
  let p₀ := TauCeti.hermiteℝ (k - 1)
  change L (p₀ * Polynomial.X ^ (k + 1)) = _
  rw [show p₀ * Polynomial.X ^ (k + 1) = p₀ * q + p₀ * TauCeti.hermiteℝ (k + 1) + c₂ • (p₀ * p₀)
      by simp only [q, p₀, Polynomial.smul_eq_C_mul]; ring,
    map_add, map_add, map_smul, smul_eq_mul,
    show L (p₀ * q) = 0 by
      dsimp only [p₀, L]; rw [← gramianOrthPoly_stdGaussian_eq_hermiteℝ hu (k - 1) (by omega)]
      exact apply_gramianOrthPoly_mul_of_degree_lt (by omega) hG _
        (fun j _ ↦ by rw [formalMomentFunctional_X_pow]; exact hmom ⟨j, by omega⟩) hq_deg,
    show L (p₀ * TauCeti.hermiteℝ (k + 1)) = 0 by
      dsimp only [p₀, L]; rw [momentFunctional_stdGaussian_hermiteℝ_mul, ite_eq_right (by omega)],
    show L (p₀ * p₀) = ((k - 1).factorial : ℝ) by
      dsimp only [p₀, L]; rw [momentFunctional_stdGaussian_hermiteℝ_mul, ite_eq_left rfl],
    zero_add, zero_add]
  rcases k with _ | m
  · omega
  · simp only [c₂, Nat.add_sub_cancel, Nat.choose_two_right,
      show m + 1 + 1 - 1 = m + 1 by omega, Nat.factorial_succ]
    rcases (show Even ((m + 1 + 1) * (m + 1)) by
      rcases Nat.even_or_odd m with hm | hm
      · exact (hm.add_one.add_one).mul_right _
      · exact (hm.add_odd odd_one).mul_left _) with ⟨r, hr⟩
    have hr2 : (m + 1 + 1) * (m + 1) = 2 * r := by omega
    rw [hr2, Nat.mul_div_cancel_left r (by omega)]; push_cast
    have hr_cast : ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1) = 2 * (r : ℝ) := by exact_mod_cast hr2
    linarith [congrArg (· * (m.factorial : ℝ) / 2) hr_cast]

end Papers.arxiv_2407_05894
