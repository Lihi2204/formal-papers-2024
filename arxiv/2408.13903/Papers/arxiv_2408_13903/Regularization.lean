module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghafouri, George Biros, "Inverse
   Problem Regularization for 3D Multi-Species Tumor Growth Models", arXiv:2408.13903 (v1),
   https://arxiv.org/abs/2408.13903v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2408_13903.ForwardPDE
public import Papers.arxiv_2408_13903.Model
public import Papers.arxiv_2408_13903.PeriodicCalculus
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-!
# Hessian-Spectrum Regularization and 3D Linearized Tikhonov Surrogate

Formalizes the Hessian-spectrum regularization operator `U_R = U Σ⁻¹` (Algorithm 1), the 3D
regularized inversion objective (Section 2.5.3, Eqs. (23)–(24)), and the well-posedness and
Tikhonov bridge for its linearized surrogate in Ghafouri and Biros (`arXiv:2408.13903v1`).

## Main declarations

* `ModelParams.toVec`: embedding of `ModelParams` into `EuclideanSpace ℝ (Fin 10)`.
* `weightedEigenStack`, `leftSingularBasis`, `invSingularValue`, `illPosedRegMap`,
  `illPosedRegTranspose`: eigen-weighted Hessian stack `D`, orthonormal left singular basis `u_k`,
  guarded inverse singular values `σ_k⁻¹`, regularization operator `U_R = U Σ⁻¹`, penalty
  monotonicity in `σ_k⁻¹`, and full-rank coercivity bounds.
* `boxL2NormSq`, `boxL2Norm`, `regularizedObjective3D`: spatial `L²(Ω)` norm on `omegaBox` and
  the 3D regularized inversion objective.
* `linearizedSurrogateObjective`, `linearizedSurrogateBilin`, `linearizedSurrogateMinimizer`,
  `existsUnique_forall_le_linearizedSurrogateObjective`: strict convexity, Lax--Milgram
  coercivity, bridge to `ContinuousLinearMap.tikhonovFunctional`, and existence/uniqueness of the
  global minimizer, accompanied by a concrete 10D ill-posed Hessian witness.

## Source correspondence

* `methods.tex` (Algorithm 1 `alg:reg`, Section 2.5.3 Eqs. (23)–(24) 3D regularized objective).

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_13903

open Filter InnerProductSpace MeasureTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

/-! ### Parameter Vector Embedding into `EuclideanSpace ℝ (Fin 10)` -/

namespace ModelParams

/-- Coordinate tuple `(ρ, κ, α₀, β₀, γ₀, δ_c, δ_s, o_h, o_i, i_e)` for `ModelParams`. -/
def toCoord (q : ModelParams) : Fin 10 → ℝ
  | 0 => q.ρ
  | 1 => q.κ
  | 2 => q.α₀
  | 3 => q.β₀
  | 4 => q.γ₀
  | 5 => q.δc
  | 6 => q.δs
  | 7 => q.ohyp
  | 8 => q.oinv
  | 9 => q.iₑ

/-- Embed `ModelParams` as a parameter vector `q ∈ EuclideanSpace ℝ (Fin 10)`. -/
def toVec (q : ModelParams) : EuclideanSpace ℝ (Fin 10) :=
  (WithLp.equiv 2 (Fin 10 → ℝ)).symm q.toCoord

theorem toVec_def (q : ModelParams) :
    q.toVec = (WithLp.equiv 2 (Fin 10 → ℝ)).symm q.toCoord := rfl

@[simp, grind =]
theorem toVec_apply (q : ModelParams) (j : Fin 10) : q.toVec j = q.toCoord j := rfl

theorem toVec_injective : Function.Injective toVec := by
  intro q₁ q₂ h
  have hc : ∀ j : Fin 10, q₁.toCoord j = q₂.toCoord j := fun j ↦ by
    simpa [toVec_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 10) ↦ v j) h
  ext <;> first
    | exact hc 0 | exact hc 1 | exact hc 2 | exact hc 3 | exact hc 4
    | exact hc 5 | exact hc 6 | exact hc 7 | exact hc 8 | exact hc 9

@[simp]
theorem toVec_inj {q₁ q₂ : ModelParams} : q₁.toVec = q₂.toVec ↔ q₁ = q₂ :=
  toVec_injective.eq_iff

theorem toVec_ne_zero_of_isPhysical {q : ModelParams} (hq : q.IsPhysical) (j : Fin 10) :
    q.toVec j ≠ 0 := by
  rcases hq.pos_all with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  fin_cases j <;> exact ne_of_gt (by assumption)

end ModelParams

/-! ### Hessian Eigen-Stack and Inverse-Singular-Value Regularization (`alg:reg`) -/

private lemma coord_eq_inner_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    v k = ⟪EuclideanSpace.single k 1, v⟫_ℝ := by
  rw [← EuclideanSpace.basisFun_apply (ι := Fin d) (𝕜 := ℝ) k, EuclideanSpace.basisFun_inner]

/-- Weighted eigenvector stack `D` constructed from eigenvalues `Λ` and eigenvector families `Q`,
mapping `EuclideanSpace ℝ (Fin (d * n))` into `EuclideanSpace ℝ (Fin d)` by sending the `(j, i)`
coordinate to `√(max (Λ i j) 0) • Q i j`. -/
def weightedEigenStackFromDecomp {d n : ℕ} (Λ : Fin n → Fin d → ℝ)
    (Q : Fin n → Fin d → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := ∑ i : Fin n, ∑ j : Fin d,
    (x (finProdFinEquiv (j, i)) * Real.sqrt (max (Λ i j) 0)) • Q i j
  map_add' x y := by simp only [PiLp.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← smul_smul,
      ← Finset.smul_sum]

theorem weightedEigenStackFromDecomp_apply {d n : ℕ} (Λ : Fin n → Fin d → ℝ)
    (Q : Fin n → Fin d → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin (d * n))) :
    weightedEigenStackFromDecomp Λ Q x =
      ∑ i : Fin n, ∑ j : Fin d,
        (x (finProdFinEquiv (j, i)) * Real.sqrt (max (Λ i j) 0)) • Q i j := rfl

@[simp]
theorem weightedEigenStackFromDecomp_apply_single {d n : ℕ} (Λ : Fin n → Fin d → ℝ)
    (Q : Fin n → Fin d → EuclideanSpace ℝ (Fin d)) (j₀ : Fin d) (i₀ : Fin n) :
    weightedEigenStackFromDecomp Λ Q
        (EuclideanSpace.single (finProdFinEquiv (j₀, i₀)) 1) =
      Real.sqrt (max (Λ i₀ j₀) 0) • Q i₀ j₀ := by
  classical
  rw [weightedEigenStackFromDecomp_apply, Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      have hne : finProdFinEquiv (j, i₀) ≠ finProdFinEquiv (j₀, i₀) :=
        fun h ↦ hj (congrArg Prod.fst (finProdFinEquiv.injective h))
      simp [hne]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : finProdFinEquiv (j, i) ≠ finProdFinEquiv (j₀, i₀) :=
      fun h ↦ hi (congrArg Prod.snd (finProdFinEquiv.injective h))
    simp [hne]
  · simp

theorem adjoint_weightedEigenStackFromDecomp_apply {d n : ℕ} (Λ : Fin n → Fin d → ℝ)
    (Q : Fin n → Fin d → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))
    (k : Fin (d * n)) :
    LinearMap.adjoint (weightedEigenStackFromDecomp Λ Q) v k =
      Real.sqrt (max (Λ (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1) 0) *
        ⟪Q (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1, v⟫_ℝ := by
  set p := finProdFinEquiv.symm k
  have hk : finProdFinEquiv (p.1, p.2) = k := finProdFinEquiv.apply_symm_apply k
  rw [coord_eq_inner_single, LinearMap.adjoint_inner_right, ← hk,
    weightedEigenStackFromDecomp_apply_single, real_inner_smul_left]

/-- Every eigenvalue of a positive-semidefinite symmetric endomorphism is nonnegative. -/
theorem eigenvalues_nonneg_of_isSymmetric_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hpsd : ∀ v : E, 0 ≤ ⟪v, T v⟫_ℝ) {d : ℕ} (hd : Module.finrank ℝ E = d) (j : Fin d) :
    0 ≤ hT.eigenvalues hd j := by
  let q := hT.eigenvectorBasis hd j
  have hv := hpsd q
  rw [hT.apply_eigenvectorBasis hd j, real_inner_smul_right, real_inner_self_eq_norm_sq,
    (hT.eigenvectorBasis hd).norm_eq_one j, one_pow, mul_one] at hv
  exact hv

/-- Weighted eigenvector stack `D : EuclideanSpace ℝ (Fin (d * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)`
of `n` sampled symmetric Hessians `H`, accumulating `Λ^{1/2} Q` across samples. -/
def weightedEigenStack {d n : ℕ}
    (H : Fin n → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hH : ∀ i, (H i).IsSymmetric) :
    EuclideanSpace ℝ (Fin (d * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  weightedEigenStackFromDecomp
    (fun i ↦ (hH i).eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)))
    (fun i j ↦ (hH i).eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) j)

theorem weightedEigenStack_def {d n : ℕ}
    (H : Fin n → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hH : ∀ i, (H i).IsSymmetric) :
    weightedEigenStack H hH =
      weightedEigenStackFromDecomp
        (fun i ↦ (hH i).eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)))
        (fun i j ↦ (hH i).eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) j) :=
  rfl

/-- For positive-semidefinite symmetric Hessians `H i`, `D ∘ₗ D† = ∑ i, H i`. -/
theorem weightedEigenStack_comp_adjoint_eq_sum {d n : ℕ}
    (H : Fin n → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hH : ∀ i, (H i).IsSymmetric)
    (hpsd : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin d)), 0 ≤ ⟪v, H i v⟫_ℝ) :
    weightedEigenStack H hH ∘ₗ LinearMap.adjoint (weightedEigenStack H hH) =
      ∑ i : Fin n, H i := by
  let D := weightedEigenStack H hH
  refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_right, LinearMap.sum_apply, sum_inner,
    PiLp.inner_apply]
  change ∑ k : Fin (d * n),
      ⟪LinearMap.adjoint D v k, LinearMap.adjoint D w k⟫_ℝ = ∑ i : Fin n, ⟪H i v, w⟫_ℝ
  simp_rw [RCLike.inner_apply, conj_trivial]
  let term : Fin d × Fin n → ℝ := fun p ↦
    (Real.sqrt (max ((hH p.2).eigenvalues finrank_euclideanSpace_fin p.1) 0) *
        ⟪(hH p.2).eigenvectorBasis finrank_euclideanSpace_fin p.1, w⟫_ℝ) *
      (Real.sqrt (max ((hH p.2).eigenvalues finrank_euclideanSpace_fin p.1) 0) *
        ⟪(hH p.2).eigenvectorBasis finrank_euclideanSpace_fin p.1, v⟫_ℝ)
  have heq : ∑ k : Fin (d * n), LinearMap.adjoint D w k * LinearMap.adjoint D v k =
      ∑ p : Fin d × Fin n, term p :=
    Fintype.sum_equiv finProdFinEquiv.symm _ term fun k ↦ by
      simp only [D, weightedEigenStack_def, adjoint_weightedEigenStackFromDecomp_apply, term]
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let b := (hH i).eigenvectorBasis finrank_euclideanSpace_fin
  let lam := (hH i).eigenvalues finrank_euclideanSpace_fin
  have hlam : ∀ j : Fin d, 0 ≤ lam j :=
    fun j ↦ eigenvalues_nonneg_of_isSymmetric_nonneg (hH i) (hpsd i) _ j
  have hterm : ∀ j : Fin d, term (j, i) = lam j * ⟪b j, v⟫_ℝ * ⟪b j, w⟫_ℝ := fun j ↦ by
    dsimp only [term, b, lam]
    rw [max_eq_left (hlam j)]
    have hsq : Real.sqrt (lam j) * Real.sqrt (lam j) = lam j := Real.mul_self_sqrt (hlam j)
    calc (Real.sqrt (lam j) * ⟪b j, w⟫_ℝ) * (Real.sqrt (lam j) * ⟪b j, v⟫_ℝ)
        = (Real.sqrt (lam j) * Real.sqrt (lam j)) * ⟪b j, v⟫_ℝ * ⟪b j, w⟫_ℝ := by ring
      _ = lam j * ⟪b j, v⟫_ℝ * ⟪b j, w⟫_ℝ := by rw [hsq]
  simp_rw [hterm]
  conv_rhs => rw [← b.sum_repr' v, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, (hH i).apply_eigenvectorBasis finrank_euclideanSpace_fin j, smul_smul,
    real_inner_smul_left]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- Quadratic form identity `‖D† q‖² = ∑ i, ⟪q, H i q⟫` for PSD symmetric Hessians `H i`. -/
theorem norm_sq_adjoint_weightedEigenStack {d n : ℕ}
    (H : Fin n → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hH : ∀ i, (H i).IsSymmetric)
    (hpsd : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin d)), 0 ≤ ⟪v, H i v⟫_ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    ‖LinearMap.adjoint (weightedEigenStack H hH) q‖ ^ 2 = ∑ i : Fin n, ⟪q, H i q⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left, ← LinearMap.comp_apply,
    weightedEigenStack_comp_adjoint_eq_sum H hH hpsd, LinearMap.sum_apply, inner_sum]

/-- Complete orthonormal basis `(u_k)_{k < d}` of left singular vectors of `D`, obtained as the
right singular basis of `D†`. -/
def leftSingularBasis {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  ((LinearMap.adjoint D).rightSingularBasis).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)))

theorem leftSingularBasis_def {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    leftSingularBasis D =
      ((LinearMap.adjoint D).rightSingularBasis).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))) := rfl

theorem leftSingularBasis_orthonormal {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Orthonormal ℝ (leftSingularBasis D) :=
  (leftSingularBasis D).orthonormal

theorem norm_adjoint_leftSingularBasis {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ‖LinearMap.adjoint D (leftSingularBasis D k)‖ = D.singularValues k := by
  rw [leftSingularBasis_def, OrthonormalBasis.reindex_apply,
    LinearMap.norm_apply_rightSingularBasis, LinearMap.singularValues_adjoint]
  rfl

theorem self_comp_adjoint_leftSingularBasis {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (D ∘ₗ LinearMap.adjoint D) (leftSingularBasis D k) =
      (D.singularValues k ^ 2) • leftSingularBasis D k := by
  have h := (LinearMap.adjoint D).adjoint_comp_self_rightSingularBasis
    ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))).symm k)
  rw [LinearMap.adjoint_adjoint, LinearMap.singularValues_adjoint] at h
  simpa only [leftSingularBasis_def, OrthonormalBasis.reindex_apply, RelIso.apply_symm_apply,
    finCongr_symm_apply, Fin.val_cast, RCLike.ofReal_real_eq_id, id_eq, RingHom.id_apply] using h

private lemma parseval_leftSingularBasis {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, ⟪leftSingularBasis D k, q⟫_ℝ ^ 2 = ‖q‖ ^ 2 := by
  rw [← (leftSingularBasis D).repr.norm_map q, PiLp.norm_sq_eq_of_L2]
  simp [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]

/-- Guarded inverse singular value `σ_k⁻¹` (returning `0` when `σ_k = 0`). -/
def invSingularValue {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) : ℝ :=
  if 0 < D.singularValues k then (D.singularValues k)⁻¹ else 0

theorem invSingularValue_def {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    invSingularValue D k =
      if 0 < D.singularValues k then (D.singularValues k)⁻¹ else 0 := rfl

theorem invSingularValue_nonneg {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    0 ≤ invSingularValue D k := by
  rw [invSingularValue_def]
  split_ifs with hk
  · exact inv_nonneg.mpr hk.le
  · exact le_rfl

theorem invSingularValue_eq_inv {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    invSingularValue D k = (D.singularValues k)⁻¹ := by
  rw [invSingularValue_def]
  split_ifs with hk
  · rfl
  · have h0 : D.singularValues k = 0 := le_antisymm (not_lt.mp hk) (D.singularValues_nonneg k)
    simp [h0]

theorem invSingularValue_pos_iff {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    0 < invSingularValue D k ↔ 0 < D.singularValues k := by
  rw [invSingularValue_def]
  split_ifs with hk
  · exact iff_of_true (inv_pos.mpr hk) hk
  · exact iff_of_false (lt_irrefl 0) hk

/-- Inverse-singular-value regularization operator `U_R = U Σ⁻¹`, mapping `e_k` to
`σ_k⁻¹ u_k`. -/
def illPosedRegMap {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := ∑ k : Fin d, (invSingularValue D k * x k) • leftSingularBasis D k
  map_add' x y := by simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; ring

theorem illPosedRegMap_def {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    illPosedRegMap D x =
      ∑ k : Fin d, (invSingularValue D k * x k) • leftSingularBasis D k := rfl

@[simp]
theorem illPosedRegMap_apply_single {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    illPosedRegMap D (EuclideanSpace.single k 1) =
      invSingularValue D k • leftSingularBasis D k := by
  classical
  rw [illPosedRegMap_def, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- Transposed regularization operator `U_R^T = Σ⁻¹ U^T` in the penalty `‖U_R^T q‖²`. -/
def illPosedRegTranspose {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun q := ∑ k : Fin d,
    (invSingularValue D k * ⟪leftSingularBasis D k, q⟫_ℝ) • EuclideanSpace.single k 1
  map_add' q₁ q₂ := by simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c q := by
    simp only [real_inner_smul_right, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; ring

theorem illPosedRegTranspose_def {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    illPosedRegTranspose D q =
      ∑ k : Fin d,
        (invSingularValue D k * ⟪leftSingularBasis D k, q⟫_ℝ) • EuclideanSpace.single k 1 :=
  rfl

@[simp, grind =]
theorem illPosedRegTranspose_apply {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    illPosedRegTranspose D q k = invSingularValue D k * ⟪leftSingularBasis D k, q⟫_ℝ := by
  classical
  rw [illPosedRegTranspose_def, coord_eq_inner_single, inner_sum, Finset.sum_eq_single k]
  · rw [real_inner_smul_right, ← coord_eq_inner_single, PiLp.single_apply]; simp
  · intro j _ hj
    rw [real_inner_smul_right, ← coord_eq_inner_single, PiLp.single_apply]
    split_ifs with h
    · exact absurd h.symm hj
    · ring
  · simp

/-- `illPosedRegTranspose D` is the Hilbert-space adjoint of `illPosedRegMap D`. -/
theorem illPosedRegTranspose_eq_adjoint {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    illPosedRegTranspose D = LinearMap.adjoint (illPosedRegMap D) := by
  refine LinearMap.ext fun q ↦ ext_inner_right ℝ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_left, illPosedRegMap_def, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [illPosedRegTranspose_apply, RCLike.inner_apply, conj_trivial, real_inner_smul_right,
    real_inner_comm q (leftSingularBasis D k)]
  ring

@[simp]
theorem illPosedRegTranspose_leftSingularBasis {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    illPosedRegTranspose D (leftSingularBasis D k) =
      invSingularValue D k • EuclideanSpace.single k 1 := by
  ext j
  rw [illPosedRegTranspose_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    orthonormal_iff_ite.mp (leftSingularBasis_orthonormal D) j k]
  split_ifs with h <;> simp [h]

/-- Spectral norm-square identity `‖U_R^T q‖² = ∑_{k < d} (σ_k⁻¹ ⟪u_k, q⟫)²`. -/
theorem norm_sq_illPosedRegTranspose {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    ‖illPosedRegTranspose D q‖ ^ 2 =
      ∑ k : Fin d, (invSingularValue D k * ⟪leftSingularBasis D k, q⟫_ℝ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [illPosedRegTranspose_apply, RCLike.inner_apply, conj_trivial, sq]

/-- Positive-singular-value form `‖U_R^T q‖² = ∑_{k : 0 < σ_k} (⟪u_k, q⟫ / σ_k)²`. -/
theorem norm_sq_illPosedRegTranspose_eq_filter {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) :
    ‖illPosedRegTranspose D q‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < D.singularValues k),
        (⟪leftSingularBasis D k, q⟫_ℝ / D.singularValues k) ^ 2 := by
  rw [norm_sq_illPosedRegTranspose, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [invSingularValue_def]
  split_ifs with hk
  · rw [div_eq_mul_inv, mul_comm]
  · simp

theorem norm_illPosedRegTranspose_leftSingularBasis {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ‖illPosedRegTranspose D (leftSingularBasis D k)‖ = invSingularValue D k := by
  rw [illPosedRegTranspose_leftSingularBasis, norm_smul, Real.norm_of_nonneg
    (invSingularValue_nonneg D k), ← EuclideanSpace.basisFun_apply (ι := Fin d) (𝕜 := ℝ) k,
    (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one k, mul_one]

theorem norm_sq_illPosedRegTranspose_leftSingularBasis {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ‖illPosedRegTranspose D (leftSingularBasis D k)‖ ^ 2 = invSingularValue D k ^ 2 := by
  rw [norm_illPosedRegTranspose_leftSingularBasis]

/-- Smaller positive singular values receive at least as large a penalty `‖U_R^T u_k‖`. -/
theorem illPosedReg_monotone_of_singularValues_le {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) {j k : Fin d}
    (hj : 0 < D.singularValues j) (hjk : D.singularValues j ≤ D.singularValues k) :
    ‖illPosedRegTranspose D (leftSingularBasis D k)‖ ≤
      ‖illPosedRegTranspose D (leftSingularBasis D j)‖ := by
  rw [norm_illPosedRegTranspose_leftSingularBasis, norm_illPosedRegTranspose_leftSingularBasis,
    invSingularValue_eq_inv, invSingularValue_eq_inv]
  exact inv_anti₀ hj hjk

/-- Strictly smaller positive singular values receive strictly larger penalty `‖U_R^T u_k‖`. -/
theorem illPosedReg_strictMono_of_singularValues_lt {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) {j k : Fin d}
    (hj : 0 < D.singularValues j) (hjk : D.singularValues j < D.singularValues k) :
    ‖illPosedRegTranspose D (leftSingularBasis D k)‖ <
      ‖illPosedRegTranspose D (leftSingularBasis D j)‖ := by
  rw [norm_illPosedRegTranspose_leftSingularBasis, norm_illPosedRegTranspose_leftSingularBasis,
    invSingularValue_eq_inv, invSingularValue_eq_inv]
  exact inv_strictAnti₀ hj hjk

/-- Equivalence between positivity of the `d` singular values and full target rank `d`. -/
theorem fullRank_iff_singularValues_pos {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (∀ k : Fin d, 0 < D.singularValues k) ↔
      Module.finrank ℝ (LinearMap.range D) = d := by
  have hle : Module.finrank ℝ (LinearMap.range D) ≤ d :=
    (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  constructor
  · intro hpos
    by_contra hne
    have hlt : Module.finrank ℝ (LinearMap.range D) < d := lt_of_le_of_ne hle hne
    exact (hpos ⟨Module.finrank ℝ (LinearMap.range D), hlt⟩).ne'
      ((D.singularValues_eq_zero_iff_le_finrank_range).mpr le_rfl)
  · intro hrank k
    have hne0 : D.singularValues k ≠ 0 := by
      rw [ne_eq, D.singularValues_eq_zero_iff_le_finrank_range, hrank]
      exact not_le.mpr k.isLt
    exact lt_of_le_of_ne (D.singularValues_nonneg k) hne0.symm

/-- Full-rank coercivity lower bound `(σ_0⁻¹)² ‖q‖² ≤ ‖U_R^T q‖²`. -/
theorem norm_sq_illPosedRegTranspose_ge {d N : ℕ} (hd : 0 < d)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k) (q : EuclideanSpace ℝ (Fin d)) :
    (D.singularValues 0)⁻¹ ^ 2 * ‖q‖ ^ 2 ≤ ‖illPosedRegTranspose D q‖ ^ 2 := by
  have h0_pos : 0 < D.singularValues 0 := hpos ⟨0, hd⟩
  rw [norm_sq_illPosedRegTranspose, ← parseval_leftSingularBasis D q, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hinv_le : (D.singularValues 0)⁻¹ ≤ invSingularValue D k := by
    rw [invSingularValue_eq_inv]
    exact inv_anti₀ (hpos k) (D.singularValues_antitone (Nat.zero_le k.1))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr h0_pos.le) hinv_le 2) (sq_nonneg _)

/-- Full-rank coercivity bound in norm `(σ_0⁻¹) ‖q‖ ≤ ‖U_R^T q‖`. -/
theorem norm_illPosedRegTranspose_ge {d N : ℕ} (hd : 0 < d)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k) (q : EuclideanSpace ℝ (Fin d)) :
    (D.singularValues 0)⁻¹ * ‖q‖ ≤ ‖illPosedRegTranspose D q‖ := by
  have h0_pos : 0 < D.singularValues 0 := hpos ⟨0, hd⟩
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow]
  exact norm_sq_illPosedRegTranspose_ge hd D hpos q

/-- Full-rank upper bound `‖U_R^T q‖² ≤ (σ_{d-1}⁻¹)² ‖q‖²`. -/
theorem norm_sq_illPosedRegTranspose_le {d N : ℕ} (hd : 0 < d)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k) (q : EuclideanSpace ℝ (Fin d)) :
    ‖illPosedRegTranspose D q‖ ^ 2 ≤
      (D.singularValues (d - 1))⁻¹ ^ 2 * ‖q‖ ^ 2 := by
  have hlast_pos : 0 < D.singularValues (d - 1) := hpos ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  rw [norm_sq_illPosedRegTranspose, ← parseval_leftSingularBasis D q, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hinv_le : invSingularValue D k ≤ (D.singularValues (d - 1))⁻¹ := by
    rw [invSingularValue_eq_inv]
    exact inv_anti₀ hlast_pos (D.singularValues_antitone (Nat.le_sub_one_of_lt k.isLt))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (invSingularValue_nonneg D k) hinv_le 2) (sq_nonneg _)

/-- Full-rank norm upper bound `‖U_R^T q‖ ≤ (σ_{d-1}⁻¹) ‖q‖`. -/
theorem norm_illPosedRegTranspose_le {d N : ℕ} (hd : 0 < d)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k) (q : EuclideanSpace ℝ (Fin d)) :
    ‖illPosedRegTranspose D q‖ ≤ (D.singularValues (d - 1))⁻¹ * ‖q‖ := by
  have hlast_pos : 0 < D.singularValues (d - 1) := hpos ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow]
  exact norm_sq_illPosedRegTranspose_le hd D hpos q

/-- Injectivity of `illPosedRegTranspose D` whenever all `d` singular values are positive. -/
theorem injective_illPosedRegTranspose_of_singularValues_pos {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k) :
    Function.Injective (illPosedRegTranspose D) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro q₁ q₂ _; ext j; exact j.elim0
  · rw [injective_iff_map_eq_zero]
    intro q hq
    have hge := norm_illPosedRegTranspose_ge hd D hpos q
    rw [hq, norm_zero] at hge
    have h0_pos : 0 < (D.singularValues 0)⁻¹ := inv_pos.mpr (hpos ⟨0, hd⟩)
    exact norm_le_zero_iff.mp (by nlinarith)

/-- Continuous linear equivalence induced by `U_R^T` when all `d` singular values are positive. -/
def illPosedRegTransposeEquiv {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let hinj := injective_illPosedRegTranspose_of_singularValues_pos D hpos
  (LinearEquiv.ofBijective (illPosedRegTranspose D)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

@[simp]
theorem illPosedRegTransposeEquiv_apply {d N : ℕ}
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k) (q : EuclideanSpace ℝ (Fin d)) :
    illPosedRegTransposeEquiv D hpos q = illPosedRegTranspose D q := rfl

/-! ### 3D Regularized Objective and Linearized Tikhonov Surrogate (`methods.tex:334-337`) -/

/-- Squared `L²(Ω)` integral `∫_{Ω} u(x)² dx` on the periodic box `omegaBox d`. -/
def boxL2NormSq (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in omegaBox d, (u x) ^ 2

theorem boxL2NormSq_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    boxL2NormSq d u = ∫ x in omegaBox d, (u x) ^ 2 := rfl

theorem boxL2NormSq_nonneg (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ boxL2NormSq d u :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Spatial `L²(Ω)` norm `‖u‖_{L²(Ω)} = √(∫_{Ω} u(x)² dx)` on `omegaBox d`. -/
def boxL2Norm (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (boxL2NormSq d u)

theorem boxL2Norm_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    boxL2Norm d u = Real.sqrt (boxL2NormSq d u) := rfl

theorem boxL2Norm_nonneg (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ boxL2Norm d u :=
  Real.sqrt_nonneg _

theorem sq_boxL2Norm (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    boxL2Norm d u ^ 2 = boxL2NormSq d u :=
  Real.sq_sqrt (boxL2NormSq_nonneg d u)

/-- For a continuous function on `omegaBox d`, `‖u‖_{L²(Ω)} = 0` iff `u` vanishes on
`omegaBox d`. -/
theorem boxL2Norm_eq_zero_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (omegaBox d)) :
    boxL2Norm d u = 0 ↔ ∀ x ∈ omegaBox d, u x = 0 := by
  constructor
  · intro hzero x hx
    have hsq0 : boxL2NormSq d u = 0 := by
      rw [← sq_boxL2Norm d u, hzero, zero_pow two_ne_zero]
    by_contra hne
    have hu_sq : ContinuousOn (fun y ↦ (u y) ^ 2) (omegaBox d) := hu.pow 2
    have hnhds : {y | 0 < (u y) ^ 2} ∈ 𝓝[omegaBox d] x :=
      (hu_sq x hx).preimage_mem_nhdsWithin (Ioi_mem_nhds (sq_pos_of_ne_zero hne))
    rw [mem_nhdsWithin] at hnhds
    obtain ⟨U, hU_open, hxU, hU_pos⟩ := hnhds
    have hx_cl : x ∈ closure (interior (omegaBox d)) := by
      rw [omegaBox_def, PaperLib.Analysis.PDE.closure_interior_euclideanBox (omegaBox_zero_lt d)]
      exact hx
    obtain ⟨y, hyU, hy_int⟩ := mem_closure_iff.mp hx_cl U hU_open hxU
    have hW_meas : 0 < volume (U ∩ interior (omegaBox d)) :=
      (hU_open.inter isOpen_interior).measure_pos volume ⟨y, hyU, hy_int⟩
    have hW_sub : U ∩ interior (omegaBox d) ⊆
        Function.support (fun z ↦ (u z) ^ 2) ∩ omegaBox d := by
      rintro z ⟨hzU, hz_int⟩
      exact ⟨(hU_pos ⟨hzU, interior_subset hz_int⟩).ne', interior_subset hz_int⟩
    have hpos_int : 0 < ∫ z in omegaBox d, (u z) ^ 2 :=
      (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hu_sq.integrableOn_compact (isCompact_omegaBox d))).mpr
        (lt_of_lt_of_le hW_meas (measure_mono hW_sub))
    exact hpos_int.ne' hsq0
  · intro hz
    have hsq0 : boxL2NormSq d u = 0 := by
      rw [boxL2NormSq_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hz x hx]
    rw [boxL2Norm_def, hsq0, Real.sqrt_zero]

/-- Regularized 3D parameter-inversion objective functional:
`J(q) = 1/2 ‖O_p - p_d‖²_{L²} + 1/2 ‖O_n - n_d‖²_{L²} + 1/2 ‖O_l - l_d‖²_{L²} + (λ/2) ‖U_R^T q‖²`.
-/
def regularizedObjective3D {n : ℕ}
    (D : EuclideanSpace ℝ (Fin (10 * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10))
    (lam : ℝ) (pData nData lData : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : ForwardState3D) (q : ModelParams) : ℝ :=
  (1 / 2 : ℝ) * boxL2NormSq 3 (fun x ↦
      obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) - pData x) +
    (1 / 2 : ℝ) * boxL2NormSq 3 (fun x ↦
      obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) - nData x) +
    (1 / 2 : ℝ) * boxL2NormSq 3 (fun x ↦
      obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) q.iₑ - lData x) +
    (lam / 2 : ℝ) * ‖illPosedRegTranspose D q.toVec‖ ^ 2

theorem regularizedObjective3D_def {n : ℕ}
    (D : EuclideanSpace ℝ (Fin (10 * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10))
    (lam : ℝ) (pData nData lData : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : ForwardState3D) (q : ModelParams) :
    regularizedObjective3D D lam pData nData lData s q =
      (1 / 2 : ℝ) * boxL2NormSq 3 (fun x ↦
          obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) - pData x) +
        (1 / 2 : ℝ) * boxL2NormSq 3 (fun x ↦
          obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) - nData x) +
        (1 / 2 : ℝ) * boxL2NormSq 3 (fun x ↦
          obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) q.iₑ - lData x) +
        (lam / 2 : ℝ) * ‖illPosedRegTranspose D q.toVec‖ ^ 2 := rfl

theorem regularizedObjective3D_nonneg {n : ℕ}
    (D : EuclideanSpace ℝ (Fin (10 * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10))
    {lam : ℝ} (hlam : 0 ≤ lam) (pData nData lData : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : ForwardState3D) (q : ModelParams) :
    0 ≤ regularizedObjective3D D lam pData nData lData s q := by
  rw [regularizedObjective3D_def]
  have hp := boxL2NormSq_nonneg 3 (fun x ↦
    obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) - pData x)
  have hn := boxL2NormSq_nonneg 3 (fun x ↦
    obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) - nData x)
  have hl := boxL2NormSq_nonneg 3 (fun x ↦
    obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) q.iₑ - lData x)
  positivity

theorem regularizedObjective3D_zero_lam {n : ℕ}
    (D : EuclideanSpace ℝ (Fin (10 * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10))
    (pData nData lData : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : ForwardState3D) (q : ModelParams) :
    regularizedObjective3D D 0 pData nData lData s q =
      (1 / 2 : ℝ) * boxL2NormSq 3 (fun x ↦
          obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) - pData x) +
        (1 / 2 : ℝ) * boxL2NormSq 3 (fun x ↦
          obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) - nData x) +
        (1 / 2 : ℝ) * boxL2NormSq 3 (fun x ↦
          obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) (s.g 1 x) (s.f 1 x) q.iₑ - lData x) := by
  simp [regularizedObjective3D_def]

/-- Linearized Tikhonov surrogate objective
`J_lin(q) = 1/2 ‖L q - y‖² + (λ/2) ‖U_R^T q‖²`. -/
def linearizedSurrogateObjective {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (y : K) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖L q - y‖ ^ 2 + (lam / 2 : ℝ) * ‖illPosedRegTranspose D q‖ ^ 2

theorem linearizedSurrogateObjective_def {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (y : K) (q : EuclideanSpace ℝ (Fin d)) :
    linearizedSurrogateObjective L D lam y q =
      (1 / 2 : ℝ) * ‖L q - y‖ ^ 2 + (lam / 2 : ℝ) * ‖illPosedRegTranspose D q‖ ^ 2 := rfl

theorem linearizedSurrogateObjective_nonneg {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 ≤ lam) (y : K) (q : EuclideanSpace ℝ (Fin d)) :
    0 ≤ linearizedSurrogateObjective L D lam y q := by
  rw [linearizedSurrogateObjective_def]; positivity

/-- Under full target rank `∀ k, 0 < D.singularValues k`, the linearized surrogate reduces via
`E_R = illPosedRegTransposeEquiv D hpos` to `ContinuousLinearMap.tikhonovFunctional`. -/
theorem linearizedSurrogateObjective_eq_tikhonov {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k)
    (lam : ℝ) (y : K) (q : EuclideanSpace ℝ (Fin d)) :
    linearizedSurrogateObjective L D lam y q =
      (1 / 2 : ℝ) *
        (L.comp (illPosedRegTransposeEquiv D hpos).symm.toContinuousLinearMap).tikhonovFunctional
          y 0 lam (illPosedRegTransposeEquiv D hpos q) := by
  rw [linearizedSurrogateObjective_def, ContinuousLinearMap.tikhonovFunctional_def]
  simp only [ContinuousLinearMap.comp_apply]
  change (1 / 2 : ℝ) * ‖L q - y‖ ^ 2 + (lam / 2 : ℝ) * ‖illPosedRegTranspose D q‖ ^ 2 =
    (1 / 2 : ℝ) *
      (‖L ((illPosedRegTransposeEquiv D hpos).symm (illPosedRegTransposeEquiv D hpos q)) - y‖ ^ 2 +
        lam * ‖illPosedRegTransposeEquiv D hpos q - 0‖ ^ 2)
  rw [ContinuousLinearEquiv.symm_apply_apply, sub_zero, illPosedRegTransposeEquiv_apply]
  ring

/-- Continuous symmetric bilinear form `B(u, v) = ⟪L u, L v⟫ + λ ⟪U_R^T u, U_R^T v⟫`. -/
def linearizedSurrogateBilin {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (lam : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  let U := (illPosedRegTranspose D).toContinuousLinearMap
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun u v : EuclideanSpace ℝ (Fin d) ↦ ⟪L u, L v⟫_ℝ + lam * ⟪U u, U v⟫_ℝ)
      (fun _ _ _ ↦ by rw [map_add, map_add, inner_add_left, inner_add_left]; ring)
      (fun _ _ _ ↦ by
        rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_left]
        simp only [smul_eq_mul]; ring)
      (fun _ _ _ ↦ by rw [map_add, map_add, inner_add_right, inner_add_right]; ring)
      (fun _ _ _ ↦ by
        rw [map_smul, map_smul, real_inner_smul_right, real_inner_smul_right]
        simp only [smul_eq_mul]; ring))
    (‖L‖ ^ 2 + |lam| * ‖U‖ ^ 2)
    fun u v ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]
      have h1 : |⟪L u, L v⟫_ℝ| ≤ ‖L‖ ^ 2 * ‖u‖ * ‖v‖ := by
        calc |⟪L u, L v⟫_ℝ| ≤ ‖L u‖ * ‖L v‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖L‖ * ‖u‖) * (‖L‖ * ‖v‖) :=
              mul_le_mul (L.le_opNorm u) (L.le_opNorm v) (norm_nonneg _) (by positivity)
          _ = ‖L‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
      have h2 : |lam * ⟪U u, U v⟫_ℝ| ≤ |lam| * ‖U‖ ^ 2 * ‖u‖ * ‖v‖ := by
        rw [abs_mul]
        have hU : |⟪U u, U v⟫_ℝ| ≤ ‖U‖ ^ 2 * ‖u‖ * ‖v‖ := by
          calc |⟪U u, U v⟫_ℝ| ≤ ‖U u‖ * ‖U v‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖U‖ * ‖u‖) * (‖U‖ * ‖v‖) :=
                mul_le_mul (U.le_opNorm u) (U.le_opNorm v) (norm_nonneg _) (by positivity)
            _ = ‖U‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
        calc |lam| * |⟪U u, U v⟫_ℝ| ≤ |lam| * (‖U‖ ^ 2 * ‖u‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left hU (abs_nonneg lam)
          _ = |lam| * ‖U‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
      calc |⟪L u, L v⟫_ℝ + lam * ⟪U u, U v⟫_ℝ| ≤ |⟪L u, L v⟫_ℝ| + |lam * ⟪U u, U v⟫_ℝ| :=
            abs_add_le _ _
        _ ≤ ‖L‖ ^ 2 * ‖u‖ * ‖v‖ + |lam| * ‖U‖ ^ 2 * ‖u‖ * ‖v‖ := add_le_add h1 h2
        _ = (‖L‖ ^ 2 + |lam| * ‖U‖ ^ 2) * ‖u‖ * ‖v‖ := by ring

@[simp, grind =]
theorem linearizedSurrogateBilin_apply {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    linearizedSurrogateBilin L D lam u v =
      ⟪L u, L v⟫_ℝ + lam * ⟪illPosedRegTranspose D u, illPosedRegTranspose D v⟫_ℝ := rfl

theorem linearizedSurrogateBilin_symm {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    linearizedSurrogateBilin L D lam u v = linearizedSurrogateBilin L D lam v u := by
  simp only [linearizedSurrogateBilin_apply, real_inner_comm]

private lemma quad_pos_of_trivial_joint_kernel {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ≠ 0) :
    0 < ‖L q‖ ^ 2 + lam * ‖illPosedRegTranspose D q‖ ^ 2 := by
  have hnn : 0 ≤ ‖L q‖ ^ 2 + lam * ‖illPosedRegTranspose D q‖ ^ 2 := by positivity
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hL0 : L q = 0 := by
    have h1 : 0 ≤ lam * ‖illPosedRegTranspose D q‖ ^ 2 := by positivity
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hU0 : illPosedRegTranspose D q = 0 := by
    have hsq : lam * ‖illPosedRegTranspose D q‖ ^ 2 = 0 := by
      rw [hL0, norm_zero, zero_pow two_ne_zero, zero_add] at h0; exact h0.symm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hlam.ne'))
  exact hq (hker q hL0 hU0)

/-- Explicit Lax--Milgram coercivity with constant `λ (σ_0⁻¹)²` when `0 < d`, `0 < λ`, and all
`d` singular values are positive. -/
theorem isCoercive_linearizedSurrogateBilin_of_fullRank {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (hd : 0 < d) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k) {lam : ℝ} (hlam : 0 < lam) :
    _root_.IsCoercive (linearizedSurrogateBilin L D lam) := by
  refine ⟨lam * (D.singularValues 0)⁻¹ ^ 2, by positivity [hpos ⟨0, hd⟩], fun q ↦ ?_⟩
  rw [linearizedSurrogateBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    mul_assoc, ← sq]
  have hge := mul_le_mul_of_nonneg_left (norm_sq_illPosedRegTranspose_ge hd D hpos q) hlam.le
  nlinarith [sq_nonneg ‖L q‖]

/-- Lax--Milgram coercivity under `0 < λ` and trivial joint kernel `ker L ∩ ker U_R^T = ⊥`. -/
theorem isCoercive_linearizedSurrogateBilin {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0) :
    _root_.IsCoercive (linearizedSurrogateBilin L D lam) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun q ↦ ?_⟩
    have hq0 : q = 0 := by ext j; exact j.elim0
    simp [hq0]
  · let f : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ ‖L q‖ ^ 2 + lam * ‖illPosedRegTranspose D q‖ ^ 2
    have hf_cont : Continuous f := by
      have hU : Continuous (illPosedRegTranspose D) :=
        (illPosedRegTranspose D).continuous_of_finiteDimensional
      exact ((L.continuous.norm.pow 2).add (continuous_const.mul (hU.norm.pow 2)))
    have hs_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right,
        ← EuclideanSpace.basisFun_apply (ι := Fin d) (𝕜 := ℝ) ⟨0, hd⟩,
        (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one ⟨0, hd⟩]
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hs_ne hf_cont.continuousOn
    have hq₀_norm : ‖q₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hq₀_mem
    have hq₀_ne : q₀ ≠ 0 := fun h ↦ by simp [h] at hq₀_norm
    refine ⟨f q₀, quad_pos_of_trivial_joint_kernel L D hlam hker hq₀_ne, fun q ↦ ?_⟩
    rw [linearizedSurrogateBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      mul_assoc, ← sq]
    change f q₀ * ‖q‖ ^ 2 ≤ f q
    rcases eq_or_ne q 0 with rfl | hq_ne
    · simp [f]
    · have hunit_mem : (‖q‖⁻¹ • q) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq_ne)]
      have hmin : f q₀ ≤ f (‖q‖⁻¹ • q) := hq₀_min hunit_mem
      have hscale : f (‖q‖⁻¹ • q) = (‖q‖⁻¹) ^ 2 * f q := by
        dsimp [f]
        rw [map_smul, map_smul, norm_smul, norm_smul, norm_inv, norm_norm, mul_pow, mul_pow]
        ring
      rw [hscale] at hmin
      have hqn_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq_ne)
      have hmul := mul_le_mul_of_nonneg_right hmin hqn_pos.le
      have hinv : (‖q‖⁻¹) ^ 2 * f q * ‖q‖ ^ 2 = f q := by
        rw [inv_pow]; field_simp [hqn_pos.ne']
      rwa [hinv] at hmul

private lemma norm_sq_convex_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  have hsplit : a • u + (1 - a) • v = v + a • (u - v) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have husplit : u = v + (u - v) := by abel
  have huv : v + (u - v) - v = u - v := by abel
  rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  conv_rhs => rw [husplit, norm_add_sq_real, huv]
  ring

/-- Strict convexity of `linearizedSurrogateObjective` when `0 < λ` and `ker L ∩ ker U_R^T = ⊥`. -/
theorem linearizedSurrogateObjective_strictConvexOn {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : K)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0) :
    StrictConvexOn ℝ Set.univ (linearizedSurrogateObjective L D lam y) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ hne a b ha hb hab ↦ ?_⟩
  have hy : y = a • y + b • y := by rw [← add_smul, hab, one_smul]
  have hL : L (a • q₁ + b • q₂) - y = a • (L q₁ - y) + b • (L q₂ - y) := by
    rw [map_add, map_smul, map_smul]
    conv_lhs => rw [hy]
    rw [smul_sub, smul_sub]
    abel
  have hU : illPosedRegTranspose D (a • q₁ + b • q₂) =
      a • illPosedRegTranspose D q₁ + b • illPosedRegTranspose D q₂ := by
    rw [map_add, map_smul, map_smul]
  have hidL := norm_sq_convex_comb (L q₁ - y) (L q₂ - y) hab
  have hidU := norm_sq_convex_comb (illPosedRegTranspose D q₁) (illPosedRegTranspose D q₂) hab
  have hdiffL : (L q₁ - y) - (L q₂ - y) = L (q₁ - q₂) := by rw [map_sub]; abel
  have hdiffU : illPosedRegTranspose D q₁ - illPosedRegTranspose D q₂ =
      illPosedRegTranspose D (q₁ - q₂) := (map_sub _ q₁ q₂).symm
  rw [hdiffL] at hidL
  rw [hdiffU] at hidU
  have hpos_diff := quad_pos_of_trivial_joint_kernel L D hlam hker (sub_ne_zero.mpr hne)
  have hdrop : 0 < (a * b / 2) *
      (‖L (q₁ - q₂)‖ ^ 2 + lam * ‖illPosedRegTranspose D (q₁ - q₂)‖ ^ 2) := by positivity
  simp only [linearizedSurrogateObjective_def, smul_eq_mul]
  rw [hL, hU, hidL, hidU]
  linarith

/-- Unique global minimizer of `linearizedSurrogateObjective L D lam y` via Lax--Milgram. -/
def linearizedSurrogateMinimizer {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : K)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0) :
    EuclideanSpace ℝ (Fin d) :=
  (isCoercive_linearizedSurrogateBilin L D hlam hker).solutionOfFunctional
    ((innerSL ℝ y).comp L)

theorem linearizedSurrogateMinimizer_def {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : K)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0) :
    linearizedSurrogateMinimizer L D hlam y hker =
      (isCoercive_linearizedSurrogateBilin L D hlam hker).solutionOfFunctional
        ((innerSL ℝ y).comp L) := rfl

/-- Variational equation `⟪L q_* - y, L v⟫ + λ ⟪U_R^T q_*, U_R^T v⟫ = 0`. -/
theorem linearizedSurrogateMinimizer_variational {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : K)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪L (linearizedSurrogateMinimizer L D hlam y hker) - y, L v⟫_ℝ +
      lam * ⟪illPosedRegTranspose D (linearizedSurrogateMinimizer L D hlam y hker),
        illPosedRegTranspose D v⟫_ℝ = 0 := by
  have h := (isCoercive_linearizedSurrogateBilin L D hlam hker).apply_solutionOfFunctional_eq
    ((innerSL ℝ y).comp L) v
  change linearizedSurrogateBilin L D lam (linearizedSurrogateMinimizer L D hlam y hker) v =
    ((innerSL ℝ y).comp L) v at h
  rw [linearizedSurrogateBilin_apply] at h
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  rw [inner_sub_left]
  linarith

theorem eq_linearizedSurrogateMinimizer_of_variational {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : K)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0)
    {q : EuclideanSpace ℝ (Fin d)}
    (hq : ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪L q - y, L v⟫_ℝ + lam * ⟪illPosedRegTranspose D q, illPosedRegTranspose D v⟫_ℝ = 0) :
    q = linearizedSurrogateMinimizer L D hlam y hker := by
  rw [linearizedSurrogateMinimizer_def]
  refine (isCoercive_linearizedSurrogateBilin L D hlam hker).eq_solutionOfFunctional fun v ↦ ?_
  rw [linearizedSurrogateBilin_apply]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hv := hq v
  rw [inner_sub_left] at hv
  linarith

/-- Normal equation `L† (L q_*) + λ U_R (U_R^T q_*) = L† y`. -/
theorem linearizedSurrogateMinimizer_normal_eq {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : K)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0) :
    L.adjoint (L (linearizedSurrogateMinimizer L D hlam y hker)) +
        lam • illPosedRegMap D
          (illPosedRegTranspose D (linearizedSurrogateMinimizer L D hlam y hker)) =
      L.adjoint y := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_add_left, real_inner_smul_left, L.adjoint_inner_left, L.adjoint_inner_left]
  have hU : ⟪illPosedRegMap D
        (illPosedRegTranspose D (linearizedSurrogateMinimizer L D hlam y hker)), v⟫_ℝ =
      ⟪illPosedRegTranspose D (linearizedSurrogateMinimizer L D hlam y hker),
        illPosedRegTranspose D v⟫_ℝ := by
    rw [illPosedRegTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hU]
  have hv := linearizedSurrogateMinimizer_variational L D hlam y hker v
  rw [inner_sub_left] at hv
  linarith

/-- Under full target rank, `linearizedSurrogateMinimizer` equals
`E_R⁻¹ ((L ∘ E_R⁻¹).tikhonovMinimizer hlam y 0)`. -/
theorem linearizedSurrogateMinimizer_eq_tikhonovMinimizer {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k)
    {lam : ℝ} (hlam : 0 < lam) (y : K) :
    let hker : ∀ q : EuclideanSpace ℝ (Fin d),
        L q = 0 → illPosedRegTranspose D q = 0 → q = 0 :=
      fun _ _ hU ↦ (injective_illPosedRegTranspose_of_singularValues_pos D hpos)
        (by simpa using hU)
    let E_R := illPosedRegTransposeEquiv D hpos
    linearizedSurrogateMinimizer L D hlam y hker =
      E_R.symm ((L.comp E_R.symm.toContinuousLinearMap).tikhonovMinimizer hlam y 0) := by
  intro hker E_R
  symm
  refine eq_linearizedSurrogateMinimizer_of_variational L D hlam y hker fun v ↦ ?_
  have hv := (L.comp E_R.symm.toContinuousLinearMap).tikhonovMinimizer_variational hlam y 0 (E_R v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, sub_zero] at hv
  dsimp only [E_R] at hv ⊢
  have h1 : illPosedRegTranspose D ((illPosedRegTransposeEquiv D hpos).symm
      ((L.comp (illPosedRegTransposeEquiv D hpos).symm.toContinuousLinearMap).tikhonovMinimizer
        hlam y 0)) =
      (L.comp (illPosedRegTransposeEquiv D hpos).symm.toContinuousLinearMap).tikhonovMinimizer
        hlam y 0 :=
    (illPosedRegTransposeEquiv D hpos).apply_symm_apply _
  simpa only [illPosedRegTransposeEquiv_apply, h1] using hv

/-- Exact quadratic excess identity
`J_lin(q) - J_lin(q_*) = 1/2 ‖L (q - q_*)‖² + (λ/2) ‖U_R^T (q - q_*)‖²`. -/
theorem linearizedSurrogateObjective_sub_minimizer {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : K)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0)
    (q : EuclideanSpace ℝ (Fin d)) :
    let qStar := linearizedSurrogateMinimizer L D hlam y hker
    linearizedSurrogateObjective L D lam y q - linearizedSurrogateObjective L D lam y qStar =
      (1 / 2 : ℝ) * ‖L (q - qStar)‖ ^ 2 +
        (lam / 2 : ℝ) * ‖illPosedRegTranspose D (q - qStar)‖ ^ 2 := by
  intro qStar
  have h1 : ‖L q - y‖ ^ 2 =
      ‖L qStar - y‖ ^ 2 + 2 * ⟪L qStar - y, L (q - qStar)⟫_ℝ + ‖L (q - qStar)‖ ^ 2 := by
    have hsplit : L q - y = (L qStar - y) + L (q - qStar) := by rw [map_sub]; abel
    rw [hsplit, norm_add_sq_real]
  have h2 : ‖illPosedRegTranspose D q‖ ^ 2 =
      ‖illPosedRegTranspose D qStar‖ ^ 2 +
        2 * ⟪illPosedRegTranspose D qStar, illPosedRegTranspose D (q - qStar)⟫_ℝ +
        ‖illPosedRegTranspose D (q - qStar)‖ ^ 2 := by
    have hsplit : illPosedRegTranspose D q =
        illPosedRegTranspose D qStar + illPosedRegTranspose D (q - qStar) := by
      rw [← map_add]; congr 1; abel
    rw [hsplit, norm_add_sq_real]
  have horth := linearizedSurrogateMinimizer_variational L D hlam y hker (q - qStar)
  rw [linearizedSurrogateObjective_def, linearizedSurrogateObjective_def, h1, h2]
  linarith

theorem linearizedSurrogateObjective_minimizer_le {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : K)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0)
    (q : EuclideanSpace ℝ (Fin d)) :
    linearizedSurrogateObjective L D lam y (linearizedSurrogateMinimizer L D hlam y hker) ≤
      linearizedSurrogateObjective L D lam y q := by
  have hid := linearizedSurrogateObjective_sub_minimizer L D hlam y hker q
  dsimp only at hid
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖L (q - linearizedSurrogateMinimizer L D hlam y hker)‖ ^ 2 +
      (lam / 2 : ℝ) *
        ‖illPosedRegTranspose D (q - linearizedSurrogateMinimizer L D hlam y hker)‖ ^ 2 := by
    positivity
  linarith

theorem linearizedSurrogateObjective_lt_of_ne_minimizer {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : K)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0)
    {q : EuclideanSpace ℝ (Fin d)}
    (hne : q ≠ linearizedSurrogateMinimizer L D hlam y hker) :
    linearizedSurrogateObjective L D lam y (linearizedSurrogateMinimizer L D hlam y hker) <
      linearizedSurrogateObjective L D lam y q := by
  have hid := linearizedSurrogateObjective_sub_minimizer L D hlam y hker q
  dsimp only at hid
  have hpos := quad_pos_of_trivial_joint_kernel L D hlam hker (sub_ne_zero.mpr hne)
  linarith

/-- Existence and uniqueness of the global minimizer of `linearizedSurrogateObjective` under `0 < λ`
and `ker L ∩ ker U_R^T = ⊥`. -/
theorem existsUnique_forall_le_linearizedSurrogateObjective {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (y : K)
    (hker : ∀ q : EuclideanSpace ℝ (Fin d),
      L q = 0 → illPosedRegTranspose D q = 0 → q = 0) :
    ∃! qStar : EuclideanSpace ℝ (Fin d), ∀ q : EuclideanSpace ℝ (Fin d),
      linearizedSurrogateObjective L D lam y qStar ≤ linearizedSurrogateObjective L D lam y q := by
  refine ⟨linearizedSurrogateMinimizer L D hlam y hker,
    linearizedSurrogateObjective_minimizer_le L D hlam y hker, fun q hq ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge (hq (linearizedSurrogateMinimizer L D hlam y hker))
    (linearizedSurrogateObjective_lt_of_ne_minimizer L D hlam y hker hne)

/-- Existence and uniqueness of the global minimizer of `linearizedSurrogateObjective` when `0 < λ`
and `rank D = d`. -/
theorem existsUnique_forall_le_linearizedSurrogateObjective_of_fullRank {d N : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] K)
    (D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hpos : ∀ k : Fin d, 0 < D.singularValues k) {lam : ℝ} (hlam : 0 < lam) (y : K) :
    ∃! qStar : EuclideanSpace ℝ (Fin d), ∀ q : EuclideanSpace ℝ (Fin d),
      linearizedSurrogateObjective L D lam y qStar ≤ linearizedSurrogateObjective L D lam y q :=
  existsUnique_forall_le_linearizedSurrogateObjective L D hlam y
    fun _ _ hU ↦ (injective_illPosedRegTranspose_of_singularValues_pos D hpos) (by simpa using hU)

/-! ### Concrete 10D Ill-Posed Hessian Stack Witness -/

/-- Diagonal curvature weights `(100, …, 100, 1/100)` on `ℝ¹⁰`. -/
def diagWeights10 (j : Fin 10) : ℝ :=
  if j.val = 9 then (1 / 100 : ℝ) else 100

theorem diagWeights10_pos (j : Fin 10) : 0 < diagWeights10 j := by
  rw [diagWeights10]; split_ifs <;> norm_num

theorem diagWeights10_antitone : Antitone diagWeights10 := by
  intro j k hjk
  have hjv : j.val ≤ k.val := hjk
  have hkv : k.val ≤ 9 := Nat.lt_succ_iff.mp k.isLt
  dsimp only [diagWeights10]
  by_cases hj : j.val = 9 <;> by_cases hk : k.val = 9
  · simp [hj, hk]
  · omega
  · simp [hj, hk]; norm_num
  · simp [hj, hk]

/-- Concrete 10D symmetric positive-definite Hessian operator `diag(100, …, 100, 1/100)`. -/
def sampleIllPosedHessian10 :
    EuclideanSpace ℝ (Fin 10) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10) where
  toFun q := ∑ j : Fin 10, (diagWeights10 j * q j) • EuclideanSpace.single j 1
  map_add' _ _ := by simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [smul_smul]; congr 1; ring

@[simp]
theorem sampleIllPosedHessian10_apply (q : EuclideanSpace ℝ (Fin 10)) (j : Fin 10) :
    sampleIllPosedHessian10 q j = diagWeights10 j * q j := by
  classical
  change (∑ k : Fin 10, (diagWeights10 k * q k) • EuclideanSpace.single k 1) j =
    diagWeights10 j * q j
  rw [coord_eq_inner_single, inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_right, ← coord_eq_inner_single, PiLp.single_apply]; simp
  · intro k _ hk
    rw [real_inner_smul_right, ← coord_eq_inner_single, PiLp.single_apply]
    split_ifs with h
    · exact absurd h.symm hk
    · ring
  · simp

theorem sampleIllPosedHessian10_isSymmetric : sampleIllPosedHessian10.IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sampleIllPosedHessian10_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem sampleIllPosedHessian10_psd (v : EuclideanSpace ℝ (Fin 10)) :
    0 ≤ ⟪v, sampleIllPosedHessian10 v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sampleIllPosedHessian10_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [show (diagWeights10 j * v j) * v j = diagWeights10 j * (v j) ^ 2 by ring]
  exact mul_nonneg (diagWeights10_pos j).le (sq_nonneg _)

/-- Single-sample Hessian family `i ↦ sampleIllPosedHessian10` (`n = 1`). -/
def sampleHessianFamily10 :
    Fin 1 → (EuclideanSpace ℝ (Fin 10) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10)) :=
  fun _ ↦ sampleIllPosedHessian10

/-- Weighted eigenvector stack `D` for `sampleHessianFamily10`. -/
def sampleHessianStack10 :
    EuclideanSpace ℝ (Fin (10 * 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10) :=
  weightedEigenStack sampleHessianFamily10 fun _ ↦ sampleIllPosedHessian10_isSymmetric

private lemma sampleHessianStack10_gram :
    sampleHessianStack10 ∘ₗ LinearMap.adjoint sampleHessianStack10 = sampleIllPosedHessian10 := by
  rw [sampleHessianStack10, weightedEigenStack_comp_adjoint_eq_sum sampleHessianFamily10
    (fun _ ↦ sampleIllPosedHessian10_isSymmetric) (fun _ v ↦ sampleIllPosedHessian10_psd v)]
  simp [sampleHessianFamily10]

/-- Exact singular values of `sampleHessianStack10`: `10` on the first 9 modes and `1/10` on the
ill-posed 10th mode. -/
theorem singularValues_sampleHessianStack10 (k : Fin 10) :
    sampleHessianStack10.singularValues k = if k.val = 9 then (1 / 10 : ℝ) else 10 := by
  have hgram : (LinearMap.adjoint (LinearMap.adjoint sampleHessianStack10) ∘ₗ
      LinearMap.adjoint sampleHessianStack10) = sampleIllPosedHessian10 := by
    rw [LinearMap.adjoint_adjoint]; exact sampleHessianStack10_gram
  have heig : ∀ j : Fin 10,
      (LinearMap.adjoint (LinearMap.adjoint sampleHessianStack10) ∘ₗ
        LinearMap.adjoint sampleHessianStack10) (EuclideanSpace.basisFun (Fin 10) ℝ j) =
        (diagWeights10 j : ℝ) • EuclideanSpace.basisFun (Fin 10) ℝ j := fun j ↦ by
    rw [hgram, EuclideanSpace.basisFun_apply]
    ext m
    rw [sampleIllPosedHessian10_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hm : m = j <;> simp [hm]
  have hsq : sampleHessianStack10.singularValues k ^ 2 = diagWeights10 k := by
    rw [← LinearMap.singularValues_adjoint sampleHessianStack10]
    exact LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (LinearMap.adjoint sampleHessianStack10)
      (EuclideanSpace.basisFun (Fin 10) ℝ) diagWeights10_antitone heig k
  have hnn : 0 ≤ sampleHessianStack10.singularValues k :=
    sampleHessianStack10.singularValues_nonneg k
  rw [diagWeights10] at hsq
  by_cases hk : k.val = 9
  · have h1 : (if k.val = 9 then (1 / 100 : ℝ) else 100) = 1 / 100 := by split_ifs; rfl
    have h2 : (if k.val = 9 then (1 / 10 : ℝ) else 10) = 1 / 10 := by split_ifs; rfl
    rw [h1] at hsq; rw [h2]; nlinarith
  · have h1 : (if k.val = 9 then (1 / 100 : ℝ) else 100) = 100 := by split_ifs; rfl
    have h2 : (if k.val = 9 then (1 / 10 : ℝ) else 10) = 10 := by split_ifs; rfl
    rw [h1] at hsq; rw [h2]; nlinarith

theorem singularValues_sampleHessianStack10_pos (k : Fin 10) :
    0 < sampleHessianStack10.singularValues k := by
  rw [singularValues_sampleHessianStack10]; split_ifs <;> norm_num

/-- On `sampleHessianStack10`, `‖U_R^T e_9‖² = 100` while `‖U_R^T e_0‖² = 1/100`. -/
theorem illPosedReg_sampleHessianStack10_basis :
    ‖illPosedRegTranspose sampleHessianStack10 (EuclideanSpace.single 9 1)‖ ^ 2 = 100 ∧
      ‖illPosedRegTranspose sampleHessianStack10 (EuclideanSpace.single 0 1)‖ ^ 2 =
        (1 / 100 : ℝ) := by
  have hH_single : ∀ j : Fin 10,
      (sampleHessianStack10 ∘ₗ LinearMap.adjoint sampleHessianStack10)
        (EuclideanSpace.single j 1) = diagWeights10 j • EuclideanSpace.single j 1 := fun j ↦ by
    rw [sampleHessianStack10_gram]
    ext m
    rw [sampleIllPosedHessian10_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hm : m = j <;> simp [hm]
  have horth_diff : ∀ (k j : Fin 10),
      sampleHessianStack10.singularValues k ^ 2 ≠ diagWeights10 j →
        ⟪leftSingularBasis sampleHessianStack10 k, EuclideanSpace.single j 1⟫_ℝ = 0 := by
    intro k j hne
    have h1 : ⟪(sampleHessianStack10 ∘ₗ LinearMap.adjoint sampleHessianStack10)
          (leftSingularBasis sampleHessianStack10 k), EuclideanSpace.single j 1⟫_ℝ =
        sampleHessianStack10.singularValues k ^ 2 *
          ⟪leftSingularBasis sampleHessianStack10 k, EuclideanSpace.single j 1⟫_ℝ := by
      rw [self_comp_adjoint_leftSingularBasis, real_inner_smul_left]
    have h2 : ⟪(sampleHessianStack10 ∘ₗ LinearMap.adjoint sampleHessianStack10)
          (leftSingularBasis sampleHessianStack10 k), EuclideanSpace.single j 1⟫_ℝ =
        diagWeights10 j *
          ⟪leftSingularBasis sampleHessianStack10 k, EuclideanSpace.single j 1⟫_ℝ := by
      rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left,
        ← LinearMap.comp_apply, hH_single j, real_inner_smul_right]
    have hmul : (sampleHessianStack10.singularValues k ^ 2 - diagWeights10 j) *
        ⟪leftSingularBasis sampleHessianStack10 k, EuclideanSpace.single j 1⟫_ℝ = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hparseval : ∀ j : Fin 10,
      ∑ k : Fin 10,
        ⟪leftSingularBasis sampleHessianStack10 k, EuclideanSpace.single j 1⟫_ℝ ^ 2 = 1 := by
    intro j
    rw [parseval_leftSingularBasis,
      ← EuclideanSpace.basisFun_apply (ι := Fin 10) (𝕜 := ℝ) j,
      (EuclideanSpace.basisFun (Fin 10) ℝ).norm_eq_one j, one_pow]
  constructor
  · have hk_lt : ∀ k : Fin 10, k ≠ 9 →
        ⟪leftSingularBasis sampleHessianStack10 k, EuclideanSpace.single 9 1⟫_ℝ = 0 := by
      intro k hk
      refine horth_diff k 9 ?_
      rw [singularValues_sampleHessianStack10, diagWeights10]
      have hkv : k.val ≠ 9 := fun h ↦ hk (Fin.ext h)
      have h9v : (9 : Fin 10).val = 9 := rfl
      simp only [hkv, h9v, ↓reduceIte]
      norm_num
    have h9sq :
        ⟪leftSingularBasis sampleHessianStack10 9, EuclideanSpace.single 9 1⟫_ℝ ^ 2 = 1 := by
      have hp := hparseval 9
      rwa [Finset.sum_eq_single 9 (fun k _ hk ↦ by simp [hk_lt k hk]) (by simp)] at hp
    rw [norm_sq_illPosedRegTranspose, Finset.sum_eq_single 9]
    · have hinv9 : invSingularValue sampleHessianStack10 9 = 10 := by
        rw [invSingularValue_def, singularValues_sampleHessianStack10]; norm_num
      rw [hinv9, mul_pow, h9sq]; norm_num
    · intro k _ hk; simp [hk_lt k hk]
    · simp
  · have h90 : ⟪leftSingularBasis sampleHessianStack10 9, EuclideanSpace.single 0 1⟫_ℝ = 0 := by
      refine horth_diff 9 0 ?_
      rw [singularValues_sampleHessianStack10, diagWeights10]; norm_num
    have hsum_lt : ∑ k : Fin 10,
        (if k = 9 then 0 else
          ⟪leftSingularBasis sampleHessianStack10 k, EuclideanSpace.single 0 1⟫_ℝ ^ 2) = 1 := by
      conv_rhs => rw [← hparseval 0]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · subst hk; simp [h90]
      · rfl
    rw [norm_sq_illPosedRegTranspose]
    have hterm : ∀ k : Fin 10,
        (invSingularValue sampleHessianStack10 k *
          ⟪leftSingularBasis sampleHessianStack10 k, EuclideanSpace.single 0 1⟫_ℝ) ^ 2 =
          (1 / 100 : ℝ) * (if k = 9 then 0 else
            ⟪leftSingularBasis sampleHessianStack10 k, EuclideanSpace.single 0 1⟫_ℝ ^ 2) := by
      intro k
      split_ifs with hk
      · subst hk; simp [h90]
      · have hkv : k.val ≠ 9 := fun h ↦ hk (Fin.ext h)
        have hinv : invSingularValue sampleHessianStack10 k = (1 / 10 : ℝ) := by
          rw [invSingularValue_def, singularValues_sampleHessianStack10]
          simp only [hkv, ↓reduceIte]
          norm_num
        rw [hinv]; ring
    simp_rw [hterm, ← Finset.mul_sum, hsum_lt, mul_one]

/-- Non-injective projection `q ↦ (q 0, …, q 8)` annihilating the 10th direction `e_9`. -/
def dropTenthCoordProj : EuclideanSpace ℝ (Fin 10) →L[ℝ] EuclideanSpace ℝ (Fin 9) :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ (WithLp.equiv 2 (Fin 9 → ℝ)).symm fun j ↦ q j.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun q ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      change ∑ j : Fin 9, ‖q j.castSucc‖ ^ 2 ≤ ∑ k : Fin 10, ‖q k‖ ^ 2
      conv_rhs => rw [Fin.sum_univ_castSucc]
      linarith [sq_nonneg ‖q (Fin.last 9)‖]

/-- Concrete 10D witness: `dropTenthCoordProj` is non-injective (`e_9 ∈ ker`), yet the
regularized surrogate with `sampleHessianStack10` and `λ = 1` admits a unique global minimizer. -/
theorem exists_nontrivial_10D_regularized_minimizer (y : EuclideanSpace ℝ (Fin 9)) :
    ¬ Function.Injective dropTenthCoordProj ∧
      ∃! qStar : EuclideanSpace ℝ (Fin 10), ∀ q : EuclideanSpace ℝ (Fin 10),
        linearizedSurrogateObjective dropTenthCoordProj sampleHessianStack10 1 y qStar ≤
          linearizedSurrogateObjective dropTenthCoordProj sampleHessianStack10 1 y q := by
  constructor
  · intro hinj
    have hEq : dropTenthCoordProj (EuclideanSpace.single 9 1) = dropTenthCoordProj 0 := by
      ext j
      change (EuclideanSpace.single (9 : Fin 10) (1 : ℝ)) j.castSucc = (0 : ℝ)
      rw [PiLp.single_apply]
      have hne : j.castSucc ≠ 9 := Fin.ne_of_lt j.isLt
      simp [hne]
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 10) ↦ v 9) (hinj hEq)
    simp at hval
  · exact existsUnique_forall_le_linearizedSurrogateObjective_of_fullRank
      dropTenthCoordProj sampleHessianStack10 singularValues_sampleHessianStack10_pos
      zero_lt_one y

end

end Papers.arxiv_2408_13903
