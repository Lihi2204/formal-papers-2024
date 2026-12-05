module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Vidal Alegría, Ove Edfors, "Channel
   Orthogonalization in Panel-Based LIS", arXiv:2405.01919 (v1),
   https://arxiv.org/abs/2405.01919v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01919.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Riemannian Stationarity and Stiefel Critical-Point Characterization

This module formalizes Section IV.B (Part 1) of Juan Vidal Alegría and Ove Edfors,
*"Channel Orthogonalization in Panel-Based LIS"*, `arXiv:2405.01919v1`, under standard Lean axioms.

It establishes the Riemannian gradient on the unitary group $\mathcal{U}(n)$, the Stiefel manifold
projection $\widetilde{\boldsymbol{U}} = \boldsymbol{U} \begin{bmatrix} \mathbf{I}_K \\ \mathbf{0}
\end{bmatrix}$ and its surjectivity onto `Matrix.semiUnitarySet (Fin n) (Fin K)`, the
differential-geometric and variational derivation of the first-order stationarity condition along
matrix-exponential geodesics on $\mathcal{U}(n)$ and $\mathcal{S}(n, K)$, compactness of
$\mathcal{S}(n, K)$, and the complete characterization of all stationary points on
$\mathcal{S}(n, K)$ for positive-definite Hermitian matrices with distinct eigenvalues (both on
explicit eigendecompositions and on canonical `Matrix.PosDef` matrices).

## Main declarations

- `Papers.arxiv_2405_01919.riemannianGrad`,
  `Papers.arxiv_2405_01919.riemannianGrad_skewHermitian_tangent`,
  `Papers.arxiv_2405_01919.stiefelProj_mem_semiUnitarySet`,
  `Papers.arxiv_2405_01919.exists_mem_unitaryGroup_stiefelProj_eq`, and
  `Papers.arxiv_2405_01919.riemannianGrad_eq_zero_iff_stat_pt`: Riemannian gradient on
  $\mathcal{U}(n)$, tangent-space membership, surjectivity of the Stiefel projection onto
  `Matrix.semiUnitarySet`, and reduction to the Stiefel stationarity condition.
- `Papers.arxiv_2405_01919.exp_smul_mem_unitaryGroup_of_skewHermitian`,
  `Papers.arxiv_2405_01919.hasDerivAt_trace_objective_add`,
  `Papers.arxiv_2405_01919.hasDerivAt_trace_objective_left_exp`, and
  `Papers.arxiv_2405_01919.hasDerivAt_trace_objective_unitary_geodesic`: Variational derivatives
  along Euclidean lines, left unitary geodesics, and right unitary geodesics.
- `Papers.arxiv_2405_01919.isStationaryStiefel_of_isLocalMin`,
  `Papers.arxiv_2405_01919.isStationaryStiefel_of_isLocalMinOn`, and
  `Papers.arxiv_2405_01919.isCompact_stiefel`: Fermat's necessary condition for local minima on
  $\mathcal{S}(n, K)$ and compactness of `Matrix.semiUnitarySet`.
- `Papers.arxiv_2405_01919.stationarySolution`,
  `Papers.arxiv_2405_01919.stationarySolution_mem_semiUnitarySet`,
  `Papers.arxiv_2405_01919.isStationaryStiefel_iff_exists_stationarySolution`, and
  `Papers.arxiv_2405_01919.isStationaryStiefel_iff_exists_stationarySolution_of_posDef`:
  Closed-form stationary family and characterization of all Stiefel stationary points.
-/

public section

open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Frobenius ComplexOrder

namespace Papers.arxiv_2405_01919

/-! ### Part 1: Riemannian Gradient, Stiefel Projection, and Stationarity Equation -/

/-- Riemannian gradient $\tilde{\nabla}\mathcal{J}(\boldsymbol{U}) =
\boldsymbol{\Gamma}_{\mathcal{J}}(\boldsymbol{U}) -
\boldsymbol{U} \boldsymbol{\Gamma}_{\mathcal{J}}^{\mathrm{H}}(\boldsymbol{U}) \boldsymbol{U}$ on
the unitary group $\mathcal{U}(n)$. -/
def riemannianGrad {n : ℕ} (U Gamma : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Gamma - U * Gammaᴴ * U

/-- Definitional unfolding lemma for `riemannianGrad`. -/
theorem riemannianGrad_def {n : ℕ} (U Gamma : Matrix (Fin n) (Fin n) ℂ) :
    riemannianGrad U Gamma = Gamma - U * Gammaᴴ * U := by rfl

/-- For $\boldsymbol{U} \in \mathcal{U}(n)$, the pulled-back Riemannian gradient
$\boldsymbol{U}^{\mathrm{H}} \tilde{\nabla}\mathcal{J}(\boldsymbol{U})$ is skew-Hermitian,
confirming $\tilde{\nabla}\mathcal{J}(\boldsymbol{U}) \in T_{\boldsymbol{U}}\mathcal{U}(n)$. -/
theorem riemannianGrad_skewHermitian_tangent {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (Gamma : Matrix (Fin n) (Fin n) ℂ) :
    (Uᴴ * riemannianGrad U Gamma)ᴴ = -(Uᴴ * riemannianGrad U Gamma) := by
  rw [riemannianGrad_def, Matrix.mul_sub, Matrix.mul_assoc U Gammaᴴ U, ← Matrix.mul_assoc Uᴴ U,
    unitaryGroup_conjTranspose_mul_self hU, Matrix.one_mul]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, neg_sub]

/-- For a unitary matrix $\boldsymbol{U} \in \mathcal{U}(n)$, the Riemannian gradient vanishes if
and only if $\boldsymbol{\Gamma}_{\mathcal{J}}(\boldsymbol{U}) \boldsymbol{U}^{\mathrm{H}} =
\boldsymbol{U} \boldsymbol{\Gamma}_{\mathcal{J}}^{\mathrm{H}}(\boldsymbol{U})$. -/
theorem riemannianGrad_eq_zero_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (Gamma : Matrix (Fin n) (Fin n) ℂ) :
    riemannianGrad U Gamma = 0 ↔ Gamma * Uᴴ = U * Gammaᴴ := by
  rw [riemannianGrad_def, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc Gamma * Uᴴ = (U * Gammaᴴ * U) * Uᴴ := congrArg (· * Uᴴ) h
      _ = U * Gammaᴴ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = U * Gammaᴴ := by rw [unitaryGroup_mul_conjTranspose_self hU, Matrix.mul_one]
  · calc Gamma = Gamma * (Uᴴ * U) := by rw [unitaryGroup_conjTranspose_mul_self hU, Matrix.mul_one]
      _ = (Gamma * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = U * Gammaᴴ * U := congrArg (· * U) h

/-- Stiefel projection $\widetilde{\boldsymbol{U}} =
\boldsymbol{U} \begin{bmatrix} \mathbf{I}_K \\ \mathbf{0}_{(n-K) \times K} \end{bmatrix}$
extracting the first $K$ columns of $\boldsymbol{U} \in \mathcal{U}(n)$. -/
def stiefelProj {n K : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin K) ℂ :=
  U * stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ)

/-- Definitional unfolding lemma for `stiefelProj`. -/
theorem stiefelProj_def {n K : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    stiefelProj (K := K) U =
      U * stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) := by rfl

/-- For $K \le n$, the Stiefel projection of a unitary matrix $\boldsymbol{U} \in \mathcal{U}(n)$
belongs to the complex Stiefel manifold $\mathcal{S}(n, K)$. -/
theorem stiefelProj_mem_semiUnitarySet {n K : ℕ} (hKn : K ≤ n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    stiefelProj (K := K) U ∈ Matrix.semiUnitarySet (Fin n) (Fin K) :=
  mul_mem_semiUnitarySet_left_of_mem_unitaryGroup hU (stackVert_one_zero_mem_semiUnitarySet hKn)

/-- Surjectivity of the Stiefel projection: for $K \le n$, every semi-unitary matrix
$\widetilde{\boldsymbol{U}} \in \mathcal{S}(n, K)$ is the projection
$\widetilde{\boldsymbol{U}} = \boldsymbol{U} \begin{bmatrix} \mathbf{I}_K \\ \mathbf{0}
\end{bmatrix}$ of some unitary matrix $\boldsymbol{U} \in \mathcal{U}(n)$. -/
theorem exists_mem_unitaryGroup_stiefelProj_eq {n K : ℕ} (hKn : K ≤ n)
    {U_tilde : Matrix (Fin n) (Fin K) ℂ}
    (hUt : U_tilde ∈ Matrix.semiUnitarySet (Fin n) (Fin K)) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, stiefelProj (K := K) U = U_tilde := by
  let s : Set (Fin n) := {i : Fin n | i.val < K}
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i ↦
    if h : i.val < K then WithLp.toLp 2 (fun r : Fin n ↦ U_tilde r ⟨i.val, h⟩) else 0
  have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i.val < K := hi
    have hj' : j.val < K := hj
    simp only [Set.domRestrict_apply, v, hi', hj', ↓reduceDIte]
    have hinner :
        inner ℂ (WithLp.toLp 2 fun r : Fin n ↦ U_tilde r ⟨i.val, hi'⟩)
          (WithLp.toLp 2 fun r : Fin n ↦ U_tilde r ⟨j.val, hj'⟩) =
          (U_tildeᴴ * U_tilde) ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Matrix.conjTranspose_apply, mul_comm]
    rw [hinner, Matrix.mem_semiUnitarySet_iff.mp hUt]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne_k : (⟨i.val, hi'⟩ : Fin K) ≠ ⟨j.val, hj'⟩ := fun h ↦
        hij (Fin.ext (congrArg (Fin.val : Fin K → ℕ) h))
      have hsub_ne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h ↦
        hij (congrArg Subtype.val h)
      simp [Matrix.one_apply_ne hne_k, hsub_ne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (Fin n) (Fin n) ℂ :=
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hU_apply : ∀ (r c : Fin n), U r c = b c r := fun _ _ ↦ rfl
  refine ⟨U, hU, ?_⟩
  ext r k
  rw [stiefelProj_def, Matrix.mul_apply]
  let c₀ : Fin n := ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKn⟩
  rw [Finset.sum_eq_single c₀]
  · rw [stackVert_apply_top _ _ c₀ k k.isLt]
    have hk_eq : (⟨c₀.val, k.isLt⟩ : Fin K) = k := by ext; rfl
    rw [hk_eq, Matrix.one_apply_eq, mul_one, hU_apply]
    have hb_eq : b c₀ = v c₀ := hb c₀ k.isLt
    rw [hb_eq]
    simp [v, c₀, k.isLt]
  · intro c _ hc
    by_cases hlt : c.val < K
    · have hne : (⟨c.val, hlt⟩ : Fin K) ≠ k := fun h ↦
        hc (Fin.ext (by simpa [c₀] using congrArg Fin.val h))
      rw [stackVert_apply_top _ _ c k hlt, Matrix.one_apply_ne hne, mul_zero]
    · rw [stackVert_apply_bot _ _ c k hlt, Matrix.zero_apply, mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_univ c₀) hnot

/-- When the Euclidean gradient on $\mathcal{U}(n)$ is supported on its first $K$ columns,
right-multiplication by $\boldsymbol{U}^{\mathrm{H}}$ reduces to
$\boldsymbol{\Gamma}_{\mathcal{J}}(\widetilde{\boldsymbol{U}})
\widetilde{\boldsymbol{U}}^{\mathrm{H}}$. -/
theorem mul_conjTranspose_eq_stiefelProj {n K : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (Gamma_tilde : Matrix (Fin n) (Fin K) ℂ) :
    (Gamma_tilde *
      (stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ))ᴴ) *
      Uᴴ = Gamma_tilde * (stiefelProj U)ᴴ := by
  rw [stiefelProj_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Reduction of the unitary-group stationarity condition
$\tilde{\nabla}\mathcal{J}(\boldsymbol{U}) = \mathbf{0}$ to the Stiefel stationarity equation
$\boldsymbol{\Gamma}_{\mathcal{J}}(\widetilde{\boldsymbol{U}})
\widetilde{\boldsymbol{U}}^{\mathrm{H}} = \widetilde{\boldsymbol{U}}
\boldsymbol{\Gamma}_{\mathcal{J}}^{\mathrm{H}}(\widetilde{\boldsymbol{U}})$. -/
theorem riemannianGrad_eq_zero_iff_stat_pt {n K : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (Gamma_tilde : Matrix (Fin n) (Fin K) ℂ) :
    riemannianGrad U (Gamma_tilde *
      (stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ))ᴴ) = 0 ↔
      Gamma_tilde * (stiefelProj U)ᴴ = stiefelProj U * Gamma_tildeᴴ := by
  rw [riemannianGrad_eq_zero_iff hU, mul_conjTranspose_eq_stiefelProj]
  have hRHS : U * (Gamma_tilde *
      (stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ))ᴴ)ᴴ =
      stiefelProj U * Gamma_tildeᴴ := by
    rw [stiefelProj_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hRHS]

/-- Euclidean gradient $\boldsymbol{\Gamma}_{\mathcal{J}}(\widetilde{\boldsymbol{U}}) =
\widecheck{\boldsymbol{G}}_1 \widetilde{\boldsymbol{U}} \widecheck{\boldsymbol{G}}_2$ of the trace
objective $\mathcal{J}(\widetilde{\boldsymbol{U}})$. -/
def euclideanGradJ {n K : ℕ} (G1 : Matrix (Fin n) (Fin n) ℂ) (G2 : Matrix (Fin K) (Fin K) ℂ)
    (U_tilde : Matrix (Fin n) (Fin K) ℂ) : Matrix (Fin n) (Fin K) ℂ :=
  G1 * U_tilde * G2

/-- Definitional unfolding lemma for `euclideanGradJ`. -/
theorem euclideanGradJ_def {n K : ℕ} (G1 : Matrix (Fin n) (Fin n) ℂ)
    (G2 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin n) (Fin K) ℂ) :
    euclideanGradJ G1 G2 U_tilde = G1 * U_tilde * G2 := by rfl

/-- Exact Taylor perturbation identity for the trace objective
$\mathcal{J}(\widetilde{\boldsymbol{U}}) = \mathrm{tr}(\widecheck{\boldsymbol{G}}_1
\widetilde{\boldsymbol{U}} \widecheck{\boldsymbol{G}}_2 \widetilde{\boldsymbol{U}}^{\mathrm{H}})$
under Hermitian $\widecheck{\boldsymbol{G}}_1$ and $\widecheck{\boldsymbol{G}}_2$. -/
theorem trace_perturbed_objective_expansion {n K : ℕ}
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    (hG1 : G1.IsHermitian) (hG2 : G2.IsHermitian)
    (U_tilde Delta : Matrix (Fin n) (Fin K) ℂ) :
    Matrix.trace (G1 * (U_tilde + Delta) * G2 * (U_tilde + Delta)ᴴ) =
      Matrix.trace (G1 * U_tilde * G2 * U_tildeᴴ) +
        Matrix.trace ((euclideanGradJ G1 G2 U_tilde)ᴴ * Delta) +
        Matrix.trace (Deltaᴴ * euclideanGradJ G1 G2 U_tilde) +
        Matrix.trace (G1 * Delta * G2 * Deltaᴴ) := by
  have h1 : Matrix.trace (G1 * Delta * G2 * U_tildeᴴ) =
      Matrix.trace ((euclideanGradJ G1 G2 U_tilde)ᴴ * Delta) := by
    rw [euclideanGradJ_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hG1.eq, hG2.eq,
      ← Matrix.mul_assoc G2 U_tildeᴴ G1]
    calc Matrix.trace (G1 * Delta * G2 * U_tildeᴴ)
      _ = Matrix.trace ((G1 * Delta) * (G2 * U_tildeᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((G2 * U_tildeᴴ) * (G1 * Delta)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (G2 * U_tildeᴴ * G1 * Delta) := by simp only [Matrix.mul_assoc]
  have h2 : Matrix.trace (G1 * U_tilde * G2 * Deltaᴴ) =
      Matrix.trace (Deltaᴴ * euclideanGradJ G1 G2 U_tilde) :=
    Matrix.trace_mul_comm (G1 * U_tilde * G2) Deltaᴴ
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add, Matrix.trace_add]
  rw [h1, h2]; ring

/-- Stiefel manifold stationarity matrix equation
$\widecheck{\boldsymbol{G}}_1 \widetilde{\boldsymbol{U}} \widecheck{\boldsymbol{G}}_2
\widetilde{\boldsymbol{U}}^{\mathrm{H}} =
\widetilde{\boldsymbol{U}} \widecheck{\boldsymbol{G}}_2^{\mathrm{H}}
\widetilde{\boldsymbol{U}}^{\mathrm{H}} \widecheck{\boldsymbol{G}}_1^{\mathrm{H}}$. -/
def IsStationaryStiefel {n K : ℕ} (G1 : Matrix (Fin n) (Fin n) ℂ)
    (G2 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin n) (Fin K) ℂ) : Prop :=
  G1 * U_tilde * G2 * U_tildeᴴ = U_tilde * G2ᴴ * U_tildeᴴ * G1ᴴ

/-- Unfolding equivalence for `IsStationaryStiefel`. -/
@[simp, grind =]
theorem isStationaryStiefel_iff {n K : ℕ} (G1 : Matrix (Fin n) (Fin n) ℂ)
    (G2 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin n) (Fin K) ℂ) :
    IsStationaryStiefel G1 G2 U_tilde ↔
      G1 * U_tilde * G2 * U_tildeᴴ = U_tilde * G2ᴴ * U_tildeᴴ * G1ᴴ := by rfl

/-- Definitional equation for `IsStationaryStiefel`. -/
theorem isStationaryStiefel_def {n K : ℕ} (G1 : Matrix (Fin n) (Fin n) ℂ)
    (G2 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin n) (Fin K) ℂ) :
    IsStationaryStiefel G1 G2 U_tilde =
      (G1 * U_tilde * G2 * U_tildeᴴ = U_tilde * G2ᴴ * U_tildeᴴ * G1ᴴ) := by rfl

/-- Equivalence between `IsStationaryStiefel` and the Euclidean-gradient stationarity condition
$\boldsymbol{\Gamma}_{\mathcal{J}}(\widetilde{\boldsymbol{U}})
\widetilde{\boldsymbol{U}}^{\mathrm{H}} = \widetilde{\boldsymbol{U}}
\boldsymbol{\Gamma}_{\mathcal{J}}^{\mathrm{H}}(\widetilde{\boldsymbol{U}})$. -/
theorem isStationaryStiefel_iff_stat_pt {n K : ℕ} (G1 : Matrix (Fin n) (Fin n) ℂ)
    (G2 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin n) (Fin K) ℂ) :
    IsStationaryStiefel G1 G2 U_tilde ↔
      euclideanGradJ G1 G2 U_tilde * U_tildeᴴ =
        U_tilde * (euclideanGradJ G1 G2 U_tilde)ᴴ := by
  rw [isStationaryStiefel_iff, euclideanGradJ_def]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ### Part 2: Differential-Geometric & Variational Derivation on $\mathcal{U}(n)$ and
$\mathcal{S}(n, K)$ -/

/-- For any skew-Hermitian matrix $\boldsymbol{\Omega}$ ($\boldsymbol{\Omega}^{\mathrm{H}} =
-\boldsymbol{\Omega}$) and real $t \in \mathbb{R}$, the matrix exponential
$\exp(t \boldsymbol{\Omega})$ lies in the unitary group $\mathcal{U}(n)$. -/
theorem exp_smul_mem_unitaryGroup_of_skewHermitian {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) ℂ} (hΩ : Ωᴴ = -Ω) (t : ℝ) :
    NormedSpace.exp (t • Ω) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hstar : (NormedSpace.exp (t • Ω))ᴴ = NormedSpace.exp (-(t • Ω)) := by
    rw [← Matrix.star_eq_conjTranspose, NormedSpace.star_exp, star_smul, star_trivial,
      Matrix.star_eq_conjTranspose, hΩ, smul_neg]
  have hmul := (NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl (t • Ω)))).symm
  rw [add_neg_cancel, NormedSpace.exp_zero] at hmul
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hstar]
  exact hmul

private theorem re_trace_conjTranspose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) :
    (Matrix.trace (Aᴴ * B)).re = (Matrix.trace (Bᴴ * A)).re := by
  have h : Matrix.trace (Aᴴ * B) = star (Matrix.trace (Bᴴ * A)) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

/-- First-order directional derivative of the real trace objective
$t \mapsto \mathrm{Re}\,\mathrm{tr}(\widecheck{\boldsymbol{G}}_1
(\widetilde{\boldsymbol{U}} + t \boldsymbol{\Delta}) \widecheck{\boldsymbol{G}}_2
(\widetilde{\boldsymbol{U}} + t \boldsymbol{\Delta})^{\mathrm{H}})$ at $t = 0$. -/
theorem hasDerivAt_trace_objective_add {n K : ℕ}
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    (hG1 : G1.IsHermitian) (hG2 : G2.IsHermitian)
    (U_tilde Delta : Matrix (Fin n) (Fin K) ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ (Matrix.trace (G1 * (U_tilde + (t : ℂ) • Delta) * G2 *
        (U_tilde + (t : ℂ) • Delta)ᴴ)).re)
      (2 * (Matrix.trace (Deltaᴴ * euclideanGradJ G1 G2 U_tilde)).re) 0 := by
  let c0 : ℝ := (Matrix.trace (G1 * U_tilde * G2 * U_tildeᴴ)).re
  let c1 : ℝ := 2 * (Matrix.trace (Deltaᴴ * euclideanGradJ G1 G2 U_tilde)).re
  let c2 : ℝ := (Matrix.trace (G1 * Delta * G2 * Deltaᴴ)).re
  have hEq : (fun t : ℝ ↦ (Matrix.trace (G1 * (U_tilde + (t : ℂ) • Delta) * G2 *
      (U_tilde + (t : ℂ) • Delta)ᴴ)).re) =
      fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ 2 := by
    funext t
    rw [trace_perturbed_objective_expansion hG1 hG2 U_tilde ((t : ℂ) • Delta)]
    simp only [Complex.add_re, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [re_trace_conjTranspose_eq (euclideanGradJ G1 G2 U_tilde) Delta]
    dsimp [c0, c1, c2]
    ring
  rw [hEq]
  have hPoly : HasDerivAt (fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ 2)
      (0 + c1 * 1 + c2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 := by
    exact ((hasDerivAt_const 0 c0).add ((hasDerivAt_id 0).const_mul c1)).add
      ((hasDerivAt_pow 2 0).const_mul c2)
  simpa using hPoly

private noncomputable def reTraceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (Complex.reLm.comp ((Matrix.traceLinearMap (Fin n) ℂ ℂ).restrictScalars ℝ))

private theorem reTraceCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    reTraceCLM n A = (Matrix.trace A).re := rfl

/-- First-order derivative of the real trace objective along the left unitary geodesic
$t \mapsto \exp(t \boldsymbol{\Omega}) \widetilde{\boldsymbol{U}}$ on $\mathcal{S}(n, K)$ for
skew-Hermitian $\boldsymbol{\Omega}$. -/
theorem hasDerivAt_trace_objective_left_exp {n K : ℕ}
    (G1 : Matrix (Fin n) (Fin n) ℂ) (G2 : Matrix (Fin K) (Fin K) ℂ)
    (U_tilde : Matrix (Fin n) (Fin K) ℂ)
    {Ω : Matrix (Fin n) (Fin n) ℂ} (hΩ : Ωᴴ = -Ω) :
    HasDerivAt
      (fun t : ℝ ↦ (Matrix.trace (G1 * (NormedSpace.exp (t • Ω) * U_tilde) * G2 *
        (NormedSpace.exp (t • Ω) * U_tilde)ᴴ)).re)
      (Matrix.trace (Ω * (U_tilde * G2 * U_tildeᴴ * G1 - G1 * U_tilde * G2 * U_tildeᴴ))).re 0 := by
  let B : Matrix (Fin n) (Fin n) ℂ := U_tilde * G2 * U_tildeᴴ
  have hEq : (fun t : ℝ ↦ (Matrix.trace (G1 * (NormedSpace.exp (t • Ω) * U_tilde) * G2 *
      (NormedSpace.exp (t • Ω) * U_tilde)ᴴ)).re) =
      fun t : ℝ ↦ reTraceCLM n (G1 * NormedSpace.exp (t • Ω) * B *
        NormedSpace.exp (t • (-Ω))) := by
    funext t
    have hstar : (NormedSpace.exp (t • Ω))ᴴ = NormedSpace.exp (t • (-Ω)) := by
      rw [← Matrix.star_eq_conjTranspose, NormedSpace.star_exp, star_smul, star_trivial,
        Matrix.star_eq_conjTranspose, hΩ]
    rw [reTraceCLM_apply, Matrix.conjTranspose_mul, hstar]
    dsimp [B]
    simp only [Matrix.mul_assoc]
  rw [hEq]
  have hf0 := hasDerivAt_exp_smul_const Ω (0 : ℝ)
  have hf0_neg := hasDerivAt_exp_smul_const (-Ω) (0 : ℝ)
  have hf1 := hf0.const_mul G1
  have hf2 := hf1.mul_const B
  have hf3 := hf2.mul hf0_neg
  have hcomp := (reTraceCLM n).hasFDerivAt.comp_hasDerivAt 0 hf3
  have hval : reTraceCLM n (G1 * (NormedSpace.exp ((0 : ℝ) • Ω) * Ω) * B *
        NormedSpace.exp ((0 : ℝ) • (-Ω)) +
      G1 * NormedSpace.exp ((0 : ℝ) • Ω) * B * (NormedSpace.exp ((0 : ℝ) • (-Ω)) * (-Ω))) =
      (Matrix.trace (Ω * (U_tilde * G2 * U_tildeᴴ * G1 - G1 * U_tilde * G2 * U_tildeᴴ))).re := by
    rw [zero_smul, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, reTraceCLM_apply, Matrix.mul_neg, Matrix.trace_add,
      Matrix.trace_neg]
    have htr1 : Matrix.trace (G1 * Ω * B) = Matrix.trace (Ω * (B * G1)) := by
      calc Matrix.trace (G1 * Ω * B)
        _ = Matrix.trace (G1 * (Ω * B)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Ω * B) * G1) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Ω * (B * G1)) := by simp only [Matrix.mul_assoc]
    have htr2 : Matrix.trace (G1 * B * Ω) = Matrix.trace (Ω * (G1 * B)) :=
      Matrix.trace_mul_comm (G1 * B) Ω
    rw [htr1, htr2, Matrix.mul_sub, Matrix.trace_sub]
    dsimp [B]
    simp only [sub_eq_add_neg, Matrix.mul_assoc]
  rw [← hval]
  exact hcomp

/-- Under Hermitian $\widecheck{\boldsymbol{G}}_1$ and $\widecheck{\boldsymbol{G}}_2$, the left
unitary geodesic derivative agrees with the Wirtinger Euclidean-gradient inner product
$2\,\mathrm{Re}\,\mathrm{tr}((\boldsymbol{\Omega}\widetilde{\boldsymbol{U}})^{\mathrm{H}}
\boldsymbol{\Gamma}_{\mathcal{J}}(\widetilde{\boldsymbol{U}}))$. -/
theorem hasDerivAt_trace_objective_left_exp_euclideanGrad {n K : ℕ}
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    (hG1 : G1.IsHermitian) (hG2 : G2.IsHermitian)
    (U_tilde : Matrix (Fin n) (Fin K) ℂ)
    {Ω : Matrix (Fin n) (Fin n) ℂ} (hΩ : Ωᴴ = -Ω) :
    HasDerivAt
      (fun t : ℝ ↦ (Matrix.trace (G1 * (NormedSpace.exp (t • Ω) * U_tilde) * G2 *
        (NormedSpace.exp (t • Ω) * U_tilde)ᴴ)).re)
      (2 * (Matrix.trace ((Ω * U_tilde)ᴴ * euclideanGradJ G1 G2 U_tilde)).re) 0 := by
  have h := hasDerivAt_trace_objective_left_exp G1 G2 U_tilde hΩ
  have heq :
      (Matrix.trace (Ω * (U_tilde * G2 * U_tildeᴴ * G1 - G1 * U_tilde * G2 * U_tildeᴴ))).re =
        2 * (Matrix.trace ((Ω * U_tilde)ᴴ * euclideanGradJ G1 G2 U_tilde)).re := by
    have h1 : Matrix.trace ((Ω * U_tilde)ᴴ * euclideanGradJ G1 G2 U_tilde) =
        -Matrix.trace (Ω * (G1 * U_tilde * G2 * U_tildeᴴ)) := by
      rw [euclideanGradJ_def, Matrix.conjTranspose_mul, hΩ, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.trace_neg]
      congr 1
      calc Matrix.trace (U_tildeᴴ * Ω * (G1 * U_tilde * G2))
        _ = Matrix.trace (U_tildeᴴ * (Ω * G1 * U_tilde * G2)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Ω * G1 * U_tilde * G2) * U_tildeᴴ) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Ω * (G1 * U_tilde * G2 * U_tildeᴴ)) := by simp only [Matrix.mul_assoc]
    have h2 : Matrix.trace (Ω * (U_tilde * G2 * U_tildeᴴ * G1)) =
        star (-Matrix.trace (Ω * (G1 * U_tilde * G2 * U_tildeᴴ))) := by
      rw [star_neg, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hΩ, hG1.eq, hG2.eq, Matrix.mul_neg, Matrix.trace_neg,
        neg_neg]
      calc Matrix.trace (Ω * (U_tilde * G2 * U_tildeᴴ * G1))
        _ = Matrix.trace ((U_tilde * G2 * U_tildeᴴ * G1) * Ω) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (U_tilde * (G2 * (U_tildeᴴ * G1)) * Ω) := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2, Complex.sub_re, Complex.star_def,
      Complex.conj_re, Complex.neg_re]
    ring
  rwa [heq] at h

/-- First-order derivative of the real trace objective along the unitary-group geodesic
$t \mapsto \boldsymbol{U} \exp(t \boldsymbol{\Omega})$ at $t = 0$, recovering the inner product
with the Riemannian gradient $\tilde{\nabla}\mathcal{J}(\boldsymbol{U})$. -/
theorem hasDerivAt_trace_objective_unitary_geodesic {n K : ℕ}
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    (hG1 : G1.IsHermitian) (hG2 : G2.IsHermitian)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {Ω : Matrix (Fin n) (Fin n) ℂ} (hΩ : Ωᴴ = -Ω) :
    let P : Matrix (Fin n) (Fin K) ℂ :=
      stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ)
    let Gamma_U : Matrix (Fin n) (Fin n) ℂ := euclideanGradJ G1 G2 (stiefelProj U) * Pᴴ
    HasDerivAt
      (fun t : ℝ ↦ (Matrix.trace (G1 * stiefelProj (K := K) (U * NormedSpace.exp (t • Ω)) * G2 *
        (stiefelProj (K := K) (U * NormedSpace.exp (t • Ω)))ᴴ)).re)
      (Matrix.trace (riemannianGrad U Gamma_U * (U * Ω)ᴴ)).re 0 := by
  intro P Gamma_U
  let B : Matrix (Fin n) (Fin n) ℂ := P * G2 * Pᴴ
  have hEq : (fun t : ℝ ↦ (Matrix.trace (G1 * stiefelProj (K := K) (U * NormedSpace.exp (t • Ω)) *
      G2 * (stiefelProj (K := K) (U * NormedSpace.exp (t • Ω)))ᴴ)).re) =
      fun t : ℝ ↦ reTraceCLM n (G1 * U * NormedSpace.exp (t • Ω) * B *
        NormedSpace.exp (t • (-Ω)) * Uᴴ) := by
    funext t
    have hstar : (NormedSpace.exp (t • Ω))ᴴ = NormedSpace.exp (t • (-Ω)) := by
      rw [← Matrix.star_eq_conjTranspose, NormedSpace.star_exp, star_smul, star_trivial,
        Matrix.star_eq_conjTranspose, hΩ]
    rw [reTraceCLM_apply, stiefelProj_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hstar]
    dsimp [P, B]
    simp only [Matrix.mul_assoc]
  rw [hEq]
  have hf0 := hasDerivAt_exp_smul_const Ω (0 : ℝ)
  have hf0_neg := hasDerivAt_exp_smul_const (-Ω) (0 : ℝ)
  have hf1 := hf0.const_mul (G1 * U)
  have hf2 := hf1.mul_const B
  have hf3 := hf2.mul hf0_neg
  have hf4 := hf3.mul_const Uᴴ
  have hcomp := (reTraceCLM n).hasFDerivAt.comp_hasDerivAt 0 hf4
  have hval : reTraceCLM n ((G1 * U * (NormedSpace.exp ((0 : ℝ) • Ω) * Ω) * B *
        NormedSpace.exp ((0 : ℝ) • (-Ω)) +
      G1 * U * NormedSpace.exp ((0 : ℝ) • Ω) * B *
        (NormedSpace.exp ((0 : ℝ) • (-Ω)) * (-Ω))) * Uᴴ) =
      (Matrix.trace (riemannianGrad U Gamma_U * (U * Ω)ᴴ)).re := by
    rw [zero_smul, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, reTraceCLM_apply]
    congr 1
    have hTr1 : Matrix.trace (G1 * U * Ω * B * Uᴴ) =
        Matrix.trace (U * Gamma_Uᴴ * U * Ω * Uᴴ) := by
      have hGU : U * Gamma_Uᴴ = U * B * Uᴴ * G1 := by
        dsimp [Gamma_U, B, P]
        rw [euclideanGradJ_def, stiefelProj_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hG1.eq, hG2.eq]
        simp only [Matrix.mul_assoc]
      calc Matrix.trace (G1 * U * Ω * B * Uᴴ)
        _ = Matrix.trace (G1 * (U * Ω * B * Uᴴ)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((U * Ω * B * Uᴴ) * G1) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((U * Ω) * (B * Uᴴ * G1)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((B * Uᴴ * G1) * (U * Ω)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Uᴴ * U) * B * Uᴴ * G1 * U * Ω) := by
          rw [unitaryGroup_conjTranspose_mul_self hU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Uᴴ * (U * B * Uᴴ * G1 * U * Ω)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((U * B * Uᴴ * G1 * U * Ω) * Uᴴ) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((U * B * Uᴴ * G1) * U * Ω * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (U * Gamma_Uᴴ * U * Ω * Uᴴ) := by rw [← hGU]
    have hTr2 : Matrix.trace (G1 * U * B * Ω * Uᴴ) = Matrix.trace (Gamma_U * Ω * Uᴴ) := by
      have hG : Gamma_U = G1 * U * B := by
        dsimp [Gamma_U, B, P]
        rw [euclideanGradJ_def, stiefelProj_def]
        simp only [Matrix.mul_assoc]
      rw [hG]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg,
      hTr1, hTr2, riemannianGrad_def, Matrix.conjTranspose_mul U Ω, hΩ, Matrix.neg_mul,
      Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_neg, sub_neg_eq_add, Matrix.trace_add,
      Matrix.trace_neg]
    simp only [Matrix.mul_assoc, add_comm]
  rw [← hval]
  exact hcomp

/-- Fermat's necessary optimality condition on the complex Stiefel manifold $\mathcal{S}(n, K)$:
every local minimizer of the real trace objective on $\mathcal{S}(n, K)$ satisfies the Stiefel
stationarity equation `IsStationaryStiefel G1 G2 U_tilde`. -/
theorem isStationaryStiefel_of_isLocalMin {n K : ℕ}
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    (hG1 : G1.IsHermitian) (hG2 : G2.IsHermitian)
    {U_tilde : Matrix (Fin n) (Fin K) ℂ}
    (hU : U_tilde ∈ Matrix.semiUnitarySet (Fin n) (Fin K))
    (hmin : IsLocalMin
      (fun X : {X : Matrix (Fin n) (Fin K) ℂ // X ∈ Matrix.semiUnitarySet (Fin n) (Fin K)} ↦
        (Matrix.trace (G1 * X.1 * G2 * X.1ᴴ)).re)
      ⟨U_tilde, hU⟩) :
    IsStationaryStiefel G1 G2 U_tilde := by
  let D : Matrix (Fin n) (Fin n) ℂ :=
    U_tilde * G2 * U_tildeᴴ * G1 - G1 * U_tilde * G2 * U_tildeᴴ
  have hD_skew : Dᴴ = -D := by
    dsimp [D]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hG1.eq, hG2.eq, Matrix.mul_assoc, neg_sub]
  let Ω : Matrix (Fin n) (Fin n) ℂ := Dᴴ
  have hΩ : Ωᴴ = -Ω := by dsimp [Ω]; rw [Matrix.conjTranspose_conjTranspose, hD_skew, neg_neg]
  let γ : ℝ → {X : Matrix (Fin n) (Fin K) ℂ // X ∈ Matrix.semiUnitarySet (Fin n) (Fin K)} :=
    fun t ↦ ⟨NormedSpace.exp (t • Ω) * U_tilde,
      mul_mem_semiUnitarySet_left_of_mem_unitaryGroup
        (exp_smul_mem_unitaryGroup_of_skewHermitian hΩ t) hU⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp (t • Ω) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact hexp.matrix_mul continuous_const
  have hγ0 : γ 0 = ⟨U_tilde, hU⟩ := by
    apply Subtype.ext
    simp [γ, zero_smul, NormedSpace.exp_zero]
  have hmin_comp : IsLocalMin
      (fun t : ℝ ↦ (Matrix.trace (G1 * (NormedSpace.exp (t • Ω) * U_tilde) * G2 *
        (NormedSpace.exp (t • Ω) * U_tilde)ᴴ)).re) 0 := by
    have hmin' : IsLocalMin
        (fun X : {X : Matrix (Fin n) (Fin K) ℂ // X ∈ Matrix.semiUnitarySet (Fin n) (Fin K)} ↦
          (Matrix.trace (G1 * X.1 * G2 * X.1ᴴ)).re) (γ 0) := by
      rwa [hγ0]
    exact hmin'.comp_continuous hγ_cont.continuousAt
  have hderiv := hasDerivAt_trace_objective_left_exp G1 G2 U_tilde hΩ
  have hzero : (Matrix.trace (Dᴴ * D)).re = 0 := hmin_comp.hasDerivAt_eq_zero hderiv
  have hnorm_sq : ‖D‖ ^ 2 = 0 := by
    rw [frobenius_norm_sq_eq_re_trace]
    exact hzero
  have hD_zero : D = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  rw [isStationaryStiefel_iff, hG1.eq, hG2.eq]
  exact (sub_eq_zero.mp hD_zero).symm

/-- Equivalent `IsLocalMinOn` form of Fermat's necessary optimality condition on the complex Stiefel
manifold $\mathcal{S}(n, K)$. -/
theorem isStationaryStiefel_of_isLocalMinOn {n K : ℕ}
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    (hG1 : G1.IsHermitian) (hG2 : G2.IsHermitian)
    {U_tilde : Matrix (Fin n) (Fin K) ℂ}
    (hU : U_tilde ∈ Matrix.semiUnitarySet (Fin n) (Fin K))
    (hmin : IsLocalMinOn
      (fun X : Matrix (Fin n) (Fin K) ℂ ↦ (Matrix.trace (G1 * X * G2 * Xᴴ)).re)
      (Matrix.semiUnitarySet (Fin n) (Fin K)) U_tilde) :
    IsStationaryStiefel G1 G2 U_tilde := by
  refine isStationaryStiefel_of_isLocalMin hG1 hG2 hU ?_
  have ht : Filter.Tendsto
      (Subtype.val :
        {X : Matrix (Fin n) (Fin K) ℂ // X ∈ Matrix.semiUnitarySet (Fin n) (Fin K)} →
        Matrix (Fin n) (Fin K) ℂ)
      (nhds ⟨U_tilde, hU⟩) (nhdsWithin U_tilde (Matrix.semiUnitarySet (Fin n) (Fin K))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_subtype_val.continuousAt (Filter.Eventually.of_forall fun x ↦ x.2)
  exact ht.eventually hmin

/-- The complex Stiefel manifold $\mathcal{S}(n, K) =
\{\boldsymbol{U} \in \mathbb{C}^{n \times K} : \boldsymbol{U}^{\mathrm{H}} \boldsymbol{U} =
\mathbf{I}_K\}$ is compact. -/
theorem isCompact_stiefel (n K : ℕ) : IsCompact (Matrix.semiUnitarySet (Fin n) (Fin K)) :=
  Matrix.isCompact_semiUnitarySet (Fin n) (Fin K)

/-! ### Part 3: Unit-Modulus Phase Matrices, Stationary Family, and Stiefel Characterization -/

/-- Predicate stating that $\boldsymbol{\varphi} \in \mathbb{C}^K$ consists of unit-modulus complex
numbers ($|\varphi_j|^2 = 1$ for all $j$). -/
def IsUnitPhaseVec {K : ℕ} (φ : Fin K → ℂ) : Prop :=
  ∀ j : Fin K, Complex.normSq (φ j) = 1

/-- Unfolding equivalence for `IsUnitPhaseVec`. -/
@[simp, grind =]
theorem isUnitPhaseVec_iff {K : ℕ} (φ : Fin K → ℂ) :
    IsUnitPhaseVec φ ↔ ∀ j : Fin K, Complex.normSq (φ j) = 1 := by rfl

/-- Definitional equation for `IsUnitPhaseVec`. -/
theorem isUnitPhaseVec_def {K : ℕ} (φ : Fin K → ℂ) :
    IsUnitPhaseVec φ = ∀ j : Fin K, Complex.normSq (φ j) = 1 := by rfl

/-- The all-ones vector has unit-modulus entries. -/
theorem isUnitPhaseVec_one (K : ℕ) : IsUnitPhaseVec (fun _ : Fin K ↦ (1 : ℂ)) :=
  fun _ ↦ Complex.normSq_one

/-- Diagonal phase matrix $\boldsymbol{\Lambda}_{\boldsymbol{\varphi}} =
\mathrm{diag}(\varphi_1, \dots, \varphi_K)$. -/
def phaseDiag {K : ℕ} (φ : Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal φ

/-- Definitional unfolding lemma for `phaseDiag`. -/
theorem phaseDiag_def {K : ℕ} (φ : Fin K → ℂ) :
    phaseDiag φ = Matrix.diagonal φ := by rfl

/-- The diagonal phase matrix of the all-ones vector is the identity matrix. -/
@[simp]
theorem phaseDiag_one (K : ℕ) : phaseDiag (fun _ : Fin K ↦ (1 : ℂ)) = 1 :=
  Matrix.diagonal_one

/-- Left unitary identity $\boldsymbol{\Lambda}_{\boldsymbol{\varphi}}^{\mathrm{H}}
\boldsymbol{\Lambda}_{\boldsymbol{\varphi}} = \mathbf{I}_K$ for a unit-modulus phase vector. -/
theorem IsUnitPhaseVec.conjTranspose_phaseDiag_mul_self {K : ℕ} {φ : Fin K → ℂ}
    (hφ : IsUnitPhaseVec φ) : (phaseDiag φ)ᴴ * phaseDiag φ = 1 := by
  rw [phaseDiag_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hφ i, Complex.ofReal_one]
  · simp [h]

/-- Right unitary identity $\boldsymbol{\Lambda}_{\boldsymbol{\varphi}}
\boldsymbol{\Lambda}_{\boldsymbol{\varphi}}^{\mathrm{H}} = \mathbf{I}_K$ for a unit-modulus phase
vector. -/
theorem IsUnitPhaseVec.phaseDiag_mul_conjTranspose_self {K : ℕ} {φ : Fin K → ℂ}
    (hφ : IsUnitPhaseVec φ) : phaseDiag φ * (phaseDiag φ)ᴴ = 1 := by
  rw [phaseDiag_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq,
      Complex.star_def, mul_comm (φ i), ← Complex.normSq_eq_conj_mul_self,
      hφ i, Complex.ofReal_one]
  · simp [h]

/-- If $\boldsymbol{\varphi}$ has unit-modulus entries, then
$\boldsymbol{\Lambda}_{\boldsymbol{\varphi}} \in \mathcal{U}(K)$. -/
theorem IsUnitPhaseVec.phaseDiag_mem_unitaryGroup {K : ℕ} {φ : Fin K → ℂ}
    (hφ : IsUnitPhaseVec φ) : phaseDiag φ ∈ Matrix.unitaryGroup (Fin K) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact hφ.phaseDiag_mul_conjTranspose_self

/-- Conjugating a real diagonal matrix by a unit-modulus diagonal phase matrix leaves it invariant:
$\boldsymbol{\Lambda}_{\boldsymbol{\varphi}} \mathrm{diag}(d)
\boldsymbol{\Lambda}_{\boldsymbol{\varphi}}^{\mathrm{H}} = \mathrm{diag}(d)$. -/
theorem IsUnitPhaseVec.phaseDiag_mul_realDiag_mul_conjTranspose {K : ℕ} {φ : Fin K → ℂ}
    (hφ : IsUnitPhaseVec φ) (d : Fin K → ℝ) :
    phaseDiag φ * realDiag d * (phaseDiag φ)ᴴ = realDiag d := by
  rw [phaseDiag_def, realDiag_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext j; simp only [Pi.star_apply]
  calc φ j * (d j : ℂ) * star (φ j)
    _ = (star (φ j) * φ j) * (d j : ℂ) := by ring
    _ = (d j : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hφ j, Complex.ofReal_one, one_mul]

/-- Reverse conjugation of a real diagonal matrix by a unit-modulus diagonal phase matrix leaves
it invariant:
$\boldsymbol{\Lambda}_{\boldsymbol{\varphi}}^{\mathrm{H}} \mathrm{diag}(d)
\boldsymbol{\Lambda}_{\boldsymbol{\varphi}} = \mathrm{diag}(d)$. -/
theorem IsUnitPhaseVec.conjTranspose_phaseDiag_mul_realDiag_mul {K : ℕ} {φ : Fin K → ℂ}
    (hφ : IsUnitPhaseVec φ) (d : Fin K → ℝ) :
    (phaseDiag φ)ᴴ * realDiag d * phaseDiag φ = realDiag d := by
  rw [phaseDiag_def, realDiag_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext j; simp only [Pi.star_apply]
  calc star (φ j) * (d j : ℂ) * φ j
    _ = (star (φ j) * φ j) * (d j : ℂ) := by ring
    _ = (d j : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hφ j, Complex.ofReal_one, one_mul]

/-- Closed-form family of semi-unitary stationary points
$\widetilde{\boldsymbol{U}} = \widecheck{\boldsymbol{U}}_1 \boldsymbol{\Pi}_1
\begin{bmatrix} \boldsymbol{\Lambda}_{\boldsymbol{\varphi}} \\ \mathbf{0} \end{bmatrix}
\boldsymbol{\Pi}_2 \widecheck{\boldsymbol{U}}_2^{\mathrm{H}}$ solving the Stiefel stationarity
equation, parameterized by Mathlib permutation matrices `(π1⁻¹).permMatrix ℂ` and
`π2.permMatrix ℂ`. -/
def stationarySolution {n K : ℕ}
    (U1 : Matrix (Fin n) (Fin n) ℂ) (U2 : Matrix (Fin K) (Fin K) ℂ)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K)) (φ : Fin K → ℂ) :
    Matrix (Fin n) (Fin K) ℂ :=
  U1 * (π1⁻¹).permMatrix ℂ * stackVert (phaseDiag φ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) *
    π2.permMatrix ℂ * U2ᴴ

/-- Definitional unfolding lemma for `stationarySolution`. -/
theorem stationarySolution_def {n K : ℕ}
    (U1 : Matrix (Fin n) (Fin n) ℂ) (U2 : Matrix (Fin K) (Fin K) ℂ)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K)) (φ : Fin K → ℂ) :
    stationarySolution U1 U2 π1 π2 φ =
      U1 * (π1⁻¹).permMatrix ℂ * stackVert (phaseDiag φ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) *
        π2.permMatrix ℂ * U2ᴴ := by rfl

/-- Entrywise evaluation of the padded phase block
$\begin{bmatrix} \boldsymbol{\Lambda}_{\boldsymbol{\varphi}} \\ \mathbf{0}_{(n-K) \times K}
\end{bmatrix}$ for $K \le n$. -/
theorem stackVert_phaseDiag_zero_apply {n K : ℕ} (hKn : K ≤ n)
    (φ : Fin K → ℂ) (i : Fin n) (j : Fin K) :
    stackVert (phaseDiag φ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) i j =
      if i = Fin.castLE hKn j then φ j else 0 := by
  by_cases hi : i.val < K
  · rw [stackVert_apply_top _ _ i j hi]
    by_cases hij : i = Fin.castLE hKn j
    · subst hij; simp [phaseDiag_def]
    · have hne : (⟨i.val, hi⟩ : Fin K) ≠ j := fun h ↦
        hij (Fin.ext (congrArg (Fin.val : Fin K → ℕ) h))
      simp [phaseDiag_def, hne, hij]
  · rw [stackVert_apply_bot _ _ i j hi]
    have hij : i ≠ Fin.castLE hKn j := fun h ↦ hi (h ▸ j.isLt)
    simp [hij]

/-- For $K \le n$, left-multiplying a vertically stacked matrix $\begin{bmatrix} \boldsymbol{A} \\
\mathbf{0} \end{bmatrix}$ by $\mathrm{diag}(d)$ restricts $\mathrm{diag}(d)$ to its top $K$
diagonal entries. -/
theorem realDiag_mul_stackVert_zero {n K p : ℕ} (hKn : K ≤ n) (d : Fin n → ℝ)
    (A : Matrix (Fin K) (Fin p) ℂ) :
    realDiag d * stackVert A (0 : Matrix (Fin (n - K)) (Fin p) ℂ) =
      stackVert (realDiag (fun k : Fin K ↦ d (Fin.castLE hKn k)) * A)
        (0 : Matrix (Fin (n - K)) (Fin p) ℂ) := by
  ext i j; simp only [realDiag_def]; rw [Matrix.diagonal_mul]
  by_cases hi : i.val < K
  · rw [stackVert_apply_top _ _ i j hi, stackVert_apply_top _ _ i j hi, Matrix.diagonal_mul]; rfl
  · rw [stackVert_apply_bot _ _ i j hi, stackVert_apply_bot _ _ i j hi]; simp

/-- For $K \le n$, the top-block embedding $P = \begin{bmatrix} \mathbf{I}_K \\ \mathbf{0}
\end{bmatrix}$ intertwines $\mathrm{diag}(d)$ with its top-$K$ restriction. -/
theorem realDiag_mul_stackVert_one_zero {n K : ℕ} (hKn : K ≤ n) (d : Fin n → ℝ) :
    realDiag d * stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) =
      stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) *
        realDiag (fun k : Fin K ↦ d (Fin.castLE hKn k)) := by
  rw [realDiag_mul_stackVert_zero hKn, Matrix.mul_one, stackVert_one_zero_mul]

/-- For $K \le n$ and a unit-modulus phase vector $\boldsymbol{\varphi}$, the padded phase matrix
$\begin{bmatrix} \boldsymbol{\Lambda}_{\boldsymbol{\varphi}} \\ \mathbf{0} \end{bmatrix}$ is
semi-unitary. -/
theorem IsUnitPhaseVec.stackVert_phaseDiag_zero_mem_semiUnitarySet {n K : ℕ} (hKn : K ≤ n)
    {φ : Fin K → ℂ} (hφ : IsUnitPhaseVec φ) :
    stackVert (phaseDiag φ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) ∈
      Matrix.semiUnitarySet (Fin n) (Fin K) := by
  rw [← stackVert_one_zero_mul (phaseDiag φ)]
  exact mul_mem_semiUnitarySet_right_of_mem_unitaryGroup
    (stackVert_one_zero_mem_semiUnitarySet hKn) hφ.phaseDiag_mem_unitaryGroup

/-- Any matrix of the closed-form family `stationarySolution U1 U2 π1 π2 φ` with $K \le n$,
unitary $\widecheck{\boldsymbol{U}}_1, \widecheck{\boldsymbol{U}}_2$, and unit-modulus phases
$\boldsymbol{\varphi}$ is semi-unitary ($\widetilde{\boldsymbol{U}} \in \mathcal{S}(n, K)$). -/
theorem stationarySolution_mem_semiUnitarySet {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K))
    {φ : Fin K → ℂ} (hφ : IsUnitPhaseVec φ) :
    stationarySolution U1 U2 π1 π2 φ ∈ Matrix.semiUnitarySet (Fin n) (Fin K) := by
  rw [stationarySolution_def]
  exact mul_mem_semiUnitarySet_right_of_mem_unitaryGroup
    (mul_mem_semiUnitarySet_right_of_mem_unitaryGroup
      (Matrix.mul_mem_semiUnitarySet
        (mul_mem_semiUnitarySet_left_of_mem_unitaryGroup hU1
          (mem_semiUnitarySet_of_mem_unitaryGroup (permMatrix_mem_unitary π1⁻¹)))
        (hφ.stackVert_phaseDiag_zero_mem_semiUnitarySet hKn))
      (permMatrix_mem_unitary π2))
    (conjTranspose_mem_unitaryGroup hU2)

private theorem realDiag_mul_permMatrix_inv {n : ℕ} (d : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    realDiag d * (π⁻¹).permMatrix ℂ = (π⁻¹).permMatrix ℂ * realDiag (d ∘ π) := by
  calc realDiag d * (π⁻¹).permMatrix ℂ
    _ = ((π⁻¹).permMatrix ℂ * π.permMatrix ℂ) * realDiag d * (π⁻¹).permMatrix ℂ := by
      rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, Matrix.one_mul]
    _ = (π⁻¹).permMatrix ℂ * (π.permMatrix ℂ * realDiag d * (π.permMatrix ℂ)ᴴ) := by
      rw [Matrix.conjTranspose_permMatrix]
      simp only [Matrix.mul_assoc]
    _ = (π⁻¹).permMatrix ℂ * realDiag (d ∘ π) := by
      rw [permMatrix_mul_realDiag_mul_conjTranspose]

/-- Conjugating $\widecheck{\boldsymbol{G}}_2$ by `stationarySolution U1 U2 π1 π2 φ` yields a
unitarily conjugated padded diagonal matrix independent of the phase vector
$\boldsymbol{\varphi}$. -/
theorem stationarySolution_mul_G2_mul_conjTranspose {n K : ℕ}
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G2 : Matrix (Fin K) (Fin K) ℂ} {lambda2 : Fin K → ℝ}
    (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K))
    {φ : Fin K → ℂ} (hφ : IsUnitPhaseVec φ) :
    stationarySolution U1 U2 π1 π2 φ * G2 * (stationarySolution U1 U2 π1 π2 φ)ᴴ =
      U1 * (π1⁻¹).permMatrix ℂ *
        stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) *
        realDiag (lambda2 ∘ π2) *
        (stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ))ᴴ *
        ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ := by
  let P : Matrix (Fin n) (Fin K) ℂ :=
    stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ)
  have hStack : stackVert (phaseDiag φ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) = P * phaseDiag φ :=
    (stackVert_one_zero_mul (phaseDiag φ)).symm
  have hMid : π2.permMatrix ℂ * U2ᴴ * G2 * U2 * (π2.permMatrix ℂ)ᴴ = realDiag (lambda2 ∘ π2) := by
    calc π2.permMatrix ℂ * U2ᴴ * G2 * U2 * (π2.permMatrix ℂ)ᴴ
      _ = π2.permMatrix ℂ * (U2ᴴ * U2) * realDiag lambda2 * (U2ᴴ * U2) * (π2.permMatrix ℂ)ᴴ := by
        rw [hG2]; simp only [Matrix.mul_assoc]
      _ = π2.permMatrix ℂ * realDiag lambda2 * (π2.permMatrix ℂ)ᴴ := by
        rw [unitaryGroup_conjTranspose_mul_self hU2, Matrix.mul_one, Matrix.mul_one]
      _ = realDiag (lambda2 ∘ π2) := permMatrix_mul_realDiag_mul_conjTranspose π2 lambda2
  calc stationarySolution U1 U2 π1 π2 φ * G2 * (stationarySolution U1 U2 π1 π2 φ)ᴴ
    _ = U1 * (π1⁻¹).permMatrix ℂ * P *
          (phaseDiag φ * (π2.permMatrix ℂ * U2ᴴ * G2 * U2 * (π2.permMatrix ℂ)ᴴ) *
            (phaseDiag φ)ᴴ) *
          Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ := by
      rw [stationarySolution_def, hStack]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = U1 * (π1⁻¹).permMatrix ℂ * P * realDiag (lambda2 ∘ π2) * Pᴴ *
          ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ := by
      rw [hMid, hφ.phaseDiag_mul_realDiag_mul_conjTranspose]

/-- Explicit spectral factorization of
$\widecheck{\boldsymbol{G}}_1 \widetilde{\boldsymbol{U}} \widecheck{\boldsymbol{G}}_2
\widetilde{\boldsymbol{U}}^{\mathrm{H}}$ at `stationarySolution U1 U2 π1 π2 φ`. -/
theorem G1_mul_stationarySolution_mul_G2_mul_conjTranspose {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : G1 = U1 * realDiag lambda1 * U1ᴴ) (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K))
    {φ : Fin K → ℂ} (hφ : IsUnitPhaseVec φ) :
    G1 * stationarySolution U1 U2 π1 π2 φ * G2 * (stationarySolution U1 U2 π1 π2 φ)ᴴ =
      U1 * (π1⁻¹).permMatrix ℂ *
        stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) *
        (realDiag (fun k : Fin K ↦ lambda1 (π1 (Fin.castLE hKn k))) * realDiag (lambda2 ∘ π2)) *
        (stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ))ᴴ *
        ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ := by
  let P : Matrix (Fin n) (Fin K) ℂ :=
    stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ)
  calc G1 * stationarySolution U1 U2 π1 π2 φ * G2 * (stationarySolution U1 U2 π1 π2 φ)ᴴ
    _ = G1 * (stationarySolution U1 U2 π1 π2 φ * G2 * (stationarySolution U1 U2 π1 π2 φ)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = U1 * realDiag lambda1 * (U1ᴴ * U1) * (π1⁻¹).permMatrix ℂ * P * realDiag (lambda2 ∘ π2) *
          Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ := by
      rw [stationarySolution_mul_G2_mul_conjTranspose hU2 hG2 π1 π2 hφ, hG1]
      dsimp [P]; simp only [Matrix.mul_assoc]
    _ = U1 * (realDiag lambda1 * (π1⁻¹).permMatrix ℂ) * P * realDiag (lambda2 ∘ π2) *
          Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ := by
      rw [unitaryGroup_conjTranspose_mul_self hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U1 * (π1⁻¹).permMatrix ℂ * (realDiag (lambda1 ∘ π1) * P) * realDiag (lambda2 ∘ π2) *
          Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ := by
      rw [realDiag_mul_permMatrix_inv]; simp only [Matrix.mul_assoc]
    _ = U1 * (π1⁻¹).permMatrix ℂ * P *
          (realDiag (fun k : Fin K ↦ lambda1 (π1 (Fin.castLE hKn k))) * realDiag (lambda2 ∘ π2)) *
          Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ := by
      dsimp [P]; rw [realDiag_mul_stackVert_one_zero hKn (lambda1 ∘ π1)]
      simp only [Function.comp_apply, Matrix.mul_assoc]

/-- Sufficiency direction of the stationary point characterization: every matrix of the form
`stationarySolution U1 U2 π1 π2 φ` with $K \le n$, unitary $\widecheck{\boldsymbol{U}}_1,
\widecheck{\boldsymbol{U}}_2$, and unit-modulus phases $\boldsymbol{\varphi}$ satisfies the Stiefel
stationarity equation `IsStationaryStiefel G1 G2`. -/
theorem stationarySolution_isStationaryStiefel {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : G1 = U1 * realDiag lambda1 * U1ᴴ) (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ)
    (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K))
    {φ : Fin K → ℂ} (hφ : IsUnitPhaseVec φ) :
    IsStationaryStiefel G1 G2 (stationarySolution U1 U2 π1 π2 φ) := by
  let P : Matrix (Fin n) (Fin K) ℂ :=
    stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ)
  let D1 : Matrix (Fin K) (Fin K) ℂ :=
    realDiag (fun k : Fin K ↦ lambda1 (π1 (Fin.castLE hKn k)))
  let D2 : Matrix (Fin K) (Fin K) ℂ := realDiag (lambda2 ∘ π2)
  have hG1_herm : G1ᴴ = G1 := by rw [hG1]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hG2_herm : G2ᴴ = G2 := by rw [hG2]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [isStationaryStiefel_iff, hG1_herm, hG2_herm]
  have hD_comm : D2 * D1 = D1 * D2 := by
    dsimp [D1, D2]
    rw [realDiag_def, realDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; exact mul_comm _ _
  have hRHS :
      stationarySolution U1 U2 π1 π2 φ * G2 * (stationarySolution U1 U2 π1 π2 φ)ᴴ * G1 =
        (G1 * stationarySolution U1 U2 π1 π2 φ * G2 * (stationarySolution U1 U2 π1 π2 φ)ᴴ)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG1_herm, hG2_herm, Matrix.mul_assoc]
  have hLHS :
      G1 * stationarySolution U1 U2 π1 π2 φ * G2 * (stationarySolution U1 U2 π1 π2 φ)ᴴ =
        U1 * (π1⁻¹).permMatrix ℂ * P * (D1 * D2) * Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ :=
    G1_mul_stationarySolution_mul_G2_mul_conjTranspose hKn hU1 hU2 hG1 hG2 π1 π2 hφ
  rw [hRHS, hLHS]
  have hD : (D1 * D2)ᴴ = D1 * D2 := by
    rw [Matrix.conjTranspose_mul, realDiag_conjTranspose, realDiag_conjTranspose, hD_comm]
  calc U1 * (π1⁻¹).permMatrix ℂ * P * (D1 * D2) * Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ
    _ = U1 * ((π1⁻¹).permMatrix ℂ * (P * ((D1 * D2)ᴴ *
          (Pᴴ * (((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ))))) := by
      rw [hD]; simp only [Matrix.mul_assoc]
    _ = (U1 * (π1⁻¹).permMatrix ℂ * P * (D1 * D2) * Pᴴ * ((π1⁻¹).permMatrix ℂ)ᴴ * U1ᴴ)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem exists_perm_extending_fin {n : ℕ} :
    ∀ {K : ℕ} (hKn : K ≤ n) (σ : Fin K → Fin n), Function.Injective σ →
      ∃ π : Equiv.Perm (Fin n), ∀ j : Fin K, π (Fin.castLE hKn j) = σ j
  | 0, _, _, _ => ⟨1, fun j ↦ Fin.elim0 j⟩
  | K + 1, hKn, σ, hσ => by
    have hKn' : K ≤ n := Nat.le_of_succ_le hKn
    obtain ⟨π₀, hπ₀⟩ := exists_perm_extending_fin hKn' (fun j ↦ σ (Fin.castSucc j))
      (fun _ _ h ↦ Fin.castSucc_inj.mp (hσ h))
    let a : Fin n := Fin.castLE hKn (Fin.last K)
    let b : Fin n := π₀.symm (σ (Fin.last K))
    refine ⟨π₀ * Equiv.swap a b, fun j ↦ Fin.lastCases (by simp [a, b]) (fun j₀ ↦ ?_) j⟩
    let x : Fin n := Fin.castLE hKn (Fin.castSucc j₀)
    have hx_eq : x = Fin.castLE hKn' j₀ := rfl
    have hxa : x ≠ a := fun h ↦ Nat.ne_of_lt j₀.isLt (congrArg Fin.val h)
    have hxb : x ≠ b := fun h ↦ by
      have h1 : π₀ x = σ (Fin.last K) := by rw [h, Equiv.apply_symm_apply]
      have h2 : π₀ x = σ (Fin.castSucc j₀) := by rw [hx_eq, hπ₀ j₀]
      exact Fin.castSucc_ne_last j₀ (hσ (h2.symm.trans h1))
    change π₀ (Equiv.swap a b x) = σ (Fin.castSucc j₀)
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, hx_eq, hπ₀ j₀]

private theorem exists_ne_zero_col_of_mem_semiUnitarySet {n K : ℕ}
    {W : Matrix (Fin n) (Fin K) ℂ} (hW : W ∈ Matrix.semiUnitarySet (Fin n) (Fin K)) (j : Fin K) :
    ∃ i : Fin n, W i j ≠ 0 := by
  by_contra! hzero
  have hsum := sum_normSq_col_of_mem_semiUnitarySet hW j
  simp [hzero] at hsum

/-- Necessity and sufficiency characterization of all semi-unitary stationary points on the
Stiefel manifold $\mathcal{S}(n, K)$ when the positive-definite Hermitian matrices
$\widecheck{\boldsymbol{G}}_1 = \widecheck{\boldsymbol{U}}_1 \widecheck{\boldsymbol{\Lambda}}_1
\widecheck{\boldsymbol{U}}_1^{\mathrm{H}}$ and $\widecheck{\boldsymbol{G}}_2 =
\widecheck{\boldsymbol{U}}_2 \widecheck{\boldsymbol{\Lambda}}_2
\widecheck{\boldsymbol{U}}_2^{\mathrm{H}}$ have distinct positive eigenvalues. -/
theorem isStationaryStiefel_iff_exists_stationarySolution {n K : ℕ} (hKn : K ≤ n)
    {U1 : Matrix (Fin n) (Fin n) ℂ} {U2 : Matrix (Fin K) (Fin K) ℂ}
    (hU1 : U1 ∈ Matrix.unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    {lambda1 : Fin n → ℝ} {lambda2 : Fin K → ℝ}
    (hG1 : G1 = U1 * realDiag lambda1 * U1ᴴ) (hG2 : G2 = U2 * realDiag lambda2 * U2ᴴ)
    (hpos1 : ∀ i : Fin n, 0 < lambda1 i) (hpos2 : ∀ j : Fin K, 0 < lambda2 j)
    (hinj1 : Function.Injective lambda1) (hinj2 : Function.Injective lambda2)
    (U_tilde : Matrix (Fin n) (Fin K) ℂ) :
    U_tilde ∈ Matrix.semiUnitarySet (Fin n) (Fin K) ∧ IsStationaryStiefel G1 G2 U_tilde ↔
      ∃ (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K)) (φ : Fin K → ℂ),
        IsUnitPhaseVec φ ∧ U_tilde = stationarySolution U1 U2 π1 π2 φ := by
  constructor
  · rintro ⟨hSemi, hStat⟩
    let W : Matrix (Fin n) (Fin K) ℂ := U1ᴴ * U_tilde * U2
    have hW : W ∈ Matrix.semiUnitarySet (Fin n) (Fin K) :=
      mul_mem_semiUnitarySet_right_of_mem_unitaryGroup
        (mul_mem_semiUnitarySet_left_of_mem_unitaryGroup
          (conjTranspose_mem_unitaryGroup hU1) hSemi) hU2
    have hU_tilde_eq : U_tilde = U1 * W * U2ᴴ := by
      dsimp [W]
      calc U_tilde = (U1 * U1ᴴ) * U_tilde * (U2 * U2ᴴ) := by
            rw [unitaryGroup_mul_conjTranspose_self hU1, unitaryGroup_mul_conjTranspose_self hU2,
              Matrix.one_mul, Matrix.mul_one]
        _ = U1 * (U1ᴴ * U_tilde * U2) * U2ᴴ := by simp only [Matrix.mul_assoc]
    let M : Matrix (Fin n) (Fin n) ℂ := W * realDiag lambda2 * Wᴴ
    have hG1_herm : G1ᴴ = G1 := by rw [hG1]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hG2_herm : G2ᴴ = G2 := by rw [hG2]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hStat' : G1 * U_tilde * G2 * U_tildeᴴ = U_tilde * G2 * U_tildeᴴ * G1 := by
      have h := hStat; rwa [isStationaryStiefel_iff, hG1_herm, hG2_herm] at h
    have hComm : realDiag lambda1 * M = M * realDiag lambda1 := by
      have hL : U1ᴴ * (G1 * U_tilde * G2 * U_tildeᴴ) * U1 = realDiag lambda1 * M := by
        dsimp [M]
        calc U1ᴴ * (G1 * U_tilde * G2 * U_tildeᴴ) * U1
          _ = (U1ᴴ * U1) * realDiag lambda1 * (U1ᴴ * U1) * W * (U2ᴴ * U2) *
                realDiag lambda2 * (U2ᴴ * U2) * Wᴴ * (U1ᴴ * U1) := by
            rw [hG1, hG2, hU_tilde_eq]
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
          _ = realDiag lambda1 * (W * realDiag lambda2 * Wᴴ) := by
            rw [unitaryGroup_conjTranspose_mul_self hU1, unitaryGroup_conjTranspose_mul_self hU2]
            simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      have hR : U1ᴴ * (U_tilde * G2 * U_tildeᴴ * G1) * U1 = M * realDiag lambda1 := by
        dsimp [M]
        calc U1ᴴ * (U_tilde * G2 * U_tildeᴴ * G1) * U1
          _ = (U1ᴴ * U1) * W * (U2ᴴ * U2) * realDiag lambda2 * (U2ᴴ * U2) * Wᴴ *
                (U1ᴴ * U1) * realDiag lambda1 * (U1ᴴ * U1) := by
            rw [hG1, hG2, hU_tilde_eq]
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
          _ = W * realDiag lambda2 * Wᴴ * realDiag lambda1 := by
            rw [unitaryGroup_conjTranspose_mul_self hU1, unitaryGroup_conjTranspose_mul_self hU2]
            simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [← hL, ← hR, hStat']
    have hM_offdiag : ∀ i i' : Fin n, i ≠ i' → M i i' = 0 := by
      intro i i' hne
      have hEntry := congrFun (congrFun hComm i) i'
      rw [realDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal] at hEntry
      have hSub : ((lambda1 i : ℂ) - (lambda1 i' : ℂ)) * M i i' = 0 := by
        calc ((lambda1 i : ℂ) - (lambda1 i' : ℂ)) * M i i'
          _ = (lambda1 i : ℂ) * M i i' - M i i' * (lambda1 i' : ℂ) := by ring
          _ = 0 := sub_eq_zero.mpr hEntry
      have hLamNe : (lambda1 i : ℂ) - (lambda1 i' : ℂ) ≠ 0 := by
        rw [sub_ne_zero]; exact fun h ↦ hne (hinj1 (Complex.ofReal_inj.mp h))
      exact (mul_eq_zero.mp hSub).resolve_left hLamNe
    have hMW : realDiag lambda1 * W * realDiag lambda2 = M * realDiag lambda1 * W := by
      calc realDiag lambda1 * W * realDiag lambda2
        _ = realDiag lambda1 * W * realDiag lambda2 * (Wᴴ * W) := by
          rw [Matrix.mem_semiUnitarySet_iff.mp hW, Matrix.mul_one]
        _ = (realDiag lambda1 * M) * W := by dsimp [M]; simp only [Matrix.mul_assoc]
        _ = M * realDiag lambda1 * W := by rw [hComm]
    have hM_diag_eq : ∀ (i : Fin n) (j : Fin K), W i j ≠ 0 → M i i = (lambda2 j : ℂ) := by
      intro i j hWij
      have hEntry := congrFun (congrFun hMW i) j
      have hLHS : (realDiag lambda1 * W * realDiag lambda2) i j =
          ((lambda1 i : ℂ) * W i j) * (lambda2 j : ℂ) := by
        rw [realDiag_def, realDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hRHS : (M * realDiag lambda1 * W) i j = ((lambda1 i : ℂ) * W i j) * M i i := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [realDiag_def, Matrix.diagonal_mul]; ring
        · intro i' _ hi'; rw [hM_offdiag i i' (Ne.symm hi'), zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hLHS, hRHS] at hEntry
      have hLam1_ne : (lambda1 i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos1 i))
      exact (mul_left_cancel₀ (mul_ne_zero hLam1_ne hWij) hEntry).symm
    have hRow_unique : ∀ (i : Fin n) (j₁ j₂ : Fin K), W i j₁ ≠ 0 → W i j₂ ≠ 0 → j₁ = j₂ :=
      fun i j₁ j₂ h₁ h₂ ↦
        hinj2 (Complex.ofReal_inj.mp ((hM_diag_eq i j₁ h₁).symm.trans (hM_diag_eq i j₂ h₂)))
    have hNormSq_one : ∀ (i : Fin n) (j : Fin K), W i j ≠ 0 → Complex.normSq (W i j) = 1 := by
      intro i j hWij
      have hMii : M i i = (Complex.normSq (W i j) : ℂ) * (lambda2 j : ℂ) := by
        dsimp [M]; rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [realDiag_def, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
          calc W i j * (lambda2 j : ℂ) * star (W i j)
            _ = (star (W i j) * W i j) * (lambda2 j : ℂ) := by ring
            _ = (Complex.normSq (W i j) : ℂ) * (lambda2 j : ℂ) := by
              rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
        · intro j' _ hj'
          have hzero : W i j' = 0 := by by_contra hne; exact hj' (hRow_unique i j' j hne hWij)
          simp [Matrix.conjTranspose_apply, hzero]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      have hEq : (Complex.normSq (W i j) : ℂ) * (lambda2 j : ℂ) = 1 * (lambda2 j : ℂ) := by
        rw [one_mul, ← hMii, hM_diag_eq i j hWij]
      have hLam2_ne : (lambda2 j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos2 j))
      exact Complex.ofReal_inj.mp (mul_right_cancel₀ hLam2_ne hEq)
    have hCol_unique : ∀ (j : Fin K) (i₁ i₂ : Fin n), W i₁ j ≠ 0 → W i₂ j ≠ 0 → i₁ = i₂ := by
      intro j i₁ i₂ h₁ h₂
      by_contra hne
      have hsum := sum_normSq_col_of_mem_semiUnitarySet hW j
      have hpair := (Finset.sum_pair (f := fun i ↦ Complex.normSq (W i j)) hne).symm
      have hle : Complex.normSq (W i₁ j) + Complex.normSq (W i₂ j) ≤
          ∑ i : Fin n, Complex.normSq (W i j) := by
        rw [hpair]
        exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ Complex.normSq_nonneg (W i j)
      rw [hNormSq_one i₁ j h₁, hNormSq_one i₂ j h₂, hsum] at hle; linarith
    let σ : Fin K → Fin n :=
      fun j ↦ Classical.choose (exists_ne_zero_col_of_mem_semiUnitarySet hW j)
    have hσ_ne : ∀ j : Fin K, W (σ j) j ≠ 0 :=
      fun j ↦ Classical.choose_spec (exists_ne_zero_col_of_mem_semiUnitarySet hW j)
    have hσ_inj : Function.Injective σ := fun j₁ j₂ hEq ↦
      hRow_unique (σ j₁) j₁ j₂ (hσ_ne j₁) (hEq ▸ hσ_ne j₂)
    let φ : Fin K → ℂ := fun j ↦ W (σ j) j
    have hφ : IsUnitPhaseVec φ := fun j ↦ hNormSq_one (σ j) j (hσ_ne j)
    have hW_entry : ∀ (i : Fin n) (j : Fin K), W i j = if i = σ j then φ j else 0 := by
      intro i j; by_cases hi : i = σ j
      · subst hi; simp [φ]
      · simp only [hi, ↓reduceIte]; by_contra hne; exact hi (hCol_unique j i (σ j) hne (hσ_ne j))
    obtain ⟨π1, hπ1⟩ := exists_perm_extending_fin hKn σ hσ_inj
    refine ⟨π1, 1, φ, hφ, ?_⟩
    have hW_eq : W = (π1⁻¹).permMatrix ℂ *
        stackVert (phaseDiag φ) (0 : Matrix (Fin (n - K)) (Fin K) ℂ) *
        (1 : Equiv.Perm (Fin K)).permMatrix ℂ := by
      rw [Matrix.permMatrix_one, Matrix.mul_one]
      ext i j; rw [hW_entry i j, Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hKn j)]
      · rw [permMatrix_apply_eq_ite, stackVert_phaseDiag_zero_apply hKn]
        have hiff : Fin.castLE hKn j = π1⁻¹ i ↔ i = σ j := by
          rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, hπ1 j, eq_comm]
        simp only [↓reduceIte, hiff]
        by_cases h : i = σ j <;> simp [h]
      · intro k _ hk; rw [stackVert_phaseDiag_zero_apply hKn]; simp [hk]
      · intro hnot; exact absurd (Finset.mem_univ (Fin.castLE hKn j)) hnot
    rw [hU_tilde_eq, hW_eq, stationarySolution_def]; simp only [Matrix.mul_assoc]
  · rintro ⟨π1, π2, φ, hφ, rfl⟩
    exact ⟨stationarySolution_mem_semiUnitarySet hKn hU1 hU2 π1 π2 hφ,
      stationarySolution_isStationaryStiefel hKn hU1 hU2 hG1 hG2 π1 π2 hφ⟩

/-- Canonical `Matrix.PosDef` characterization of all semi-unitary stationary points on the
Stiefel manifold $\mathcal{S}(n, K)$ for positive-definite matrices $\widecheck{\boldsymbol{G}}_1$
and $\widecheck{\boldsymbol{G}}_2$ with distinct eigenvalues. -/
theorem isStationaryStiefel_iff_exists_stationarySolution_of_posDef {n K : ℕ} (hKn : K ≤ n)
    {G1 : Matrix (Fin n) (Fin n) ℂ} {G2 : Matrix (Fin K) (Fin K) ℂ}
    (hG1 : G1.PosDef) (hG2 : G2.PosDef)
    (hinj1 : Function.Injective (orderedEigenvalues hG1.isHermitian))
    (hinj2 : Function.Injective (orderedEigenvalues hG2.isHermitian))
    (U_tilde : Matrix (Fin n) (Fin K) ℂ) :
    U_tilde ∈ Matrix.semiUnitarySet (Fin n) (Fin K) ∧ IsStationaryStiefel G1 G2 U_tilde ↔
      ∃ (π1 : Equiv.Perm (Fin n)) (π2 : Equiv.Perm (Fin K)) (φ : Fin K → ℂ),
        IsUnitPhaseVec φ ∧
          U_tilde = stationarySolution (orderedEigenvectorUnitary hG1.isHermitian)
            (orderedEigenvectorUnitary hG2.isHermitian) π1 π2 φ :=
  isStationaryStiefel_iff_exists_stationarySolution hKn
    (orderedEigenvectorUnitary_mem_unitaryGroup hG1.isHermitian)
    (orderedEigenvectorUnitary_mem_unitaryGroup hG2.isHermitian)
    (spectral_theorem_antitone hG1.isHermitian)
    (spectral_theorem_antitone hG2.isHermitian)
    (orderedEigenvalues_pos_of_posDef hG1)
    (orderedEigenvalues_pos_of_posDef hG2)
    hinj1 hinj2 U_tilde

end Papers.arxiv_2405_01919
