module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, David J. W. Simpson,
   "Robust chaos in $\mathbb{R}^n$", arXiv:2410.22563 (v1), https://arxiv.org/abs/2410.22563.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22563.CharPoly
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Observable Canonical Form and Near-Identity Manifold Linearization

This module develops the linear-algebraic reduction of a piecewise-linear normal-form pair to
observable companion form together with the near-identity `C¹` switching-manifold linearization
used to reduce general piecewise-`C¹` maps with border-collision bifurcations to the
`n`-dimensional border-collision normal form (`arXiv:2410.22563v1`). All results are proved under
standard Lean axioms.

## Main declarations

* `exists_rankOne_sub_of_eq_on_ker`: matrices agreeing on a hyperplane differ by a rank-one
  outer product `ξ σᵀ`.
* `observabilityMatrix`, `isUnit_det_observabilityMatrix`: the observability matrix `O(A, σ)` and
  the Popov-Belevitch-Hautus (PBH) observability criterion.
* `charPolyCoeffsVec`, `bcnfCharPoly_charPolyCoeffsVec`, `lowerToeplitz`, `det_lowerToeplitz`,
  `observableTransform`, `isUnit_det_observableTransform`, `observableTransform_firstRow`,
  `firstCoord_matVec_observableTransform`, `observableTransform_mul_left`,
  `observableTransform_mul_right`, `charpoly_eq_of_mul_eq`,
  `isSingleUnstableEigenvalue_of_similar`, `hasOneUnstableDirection_of_similar`: the similarity
  transformation `P₀ = L_a O(A_L, σ)` bringing `(A_L, A_R)` simultaneously into BCNF companion
  form while mapping the switching hyperplane `{σᵀ z = 0}` to `{x₁ = 0}`.
* `shiftElimVec`, `firstCoord_shiftElimVec`, `shiftElimScalar`, `bcnfMatrix_shiftElimVec`,
  `shiftElimScalar_eq_bcnfDelta_mul`: translation vector `γ` and scalar `c` reducing the constant
  shift vector to `c e₁` and expressing `c` in terms of `Δ_R` and `σᵀ (I - A_R)⁻¹ b̂`.
* `linearizeManifold`, `linearizeManifold_zero`, `sum_mul_linearizeManifold`,
  `contDiff_linearizeManifold`, `hasStrictFDerivAt_linearizeManifold_zero`,
  `exists_localInverse_linearizeManifold`, `fderiv_eq_on_ker_of_eq_on_zeroSet`: near-identity
  `C¹` diffeomorphism straightening `{h(y) = 0}` onto `{σᵀ z = 0}` and hyperplane derivative
  agreement for piecewise-`C¹` continuous maps.
-/

public section

open scoped BigOperators Topology
open Polynomial

namespace Papers.arxiv_2410_22563

/-! ### Rank-One Difference from Agreement on a Hyperplane -/

private lemma matVec_sub_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVec (A - B) x = matVec A x - matVec B x := by
  ext i
  simp [matVec_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- If two `n × n` real matrices agree on the hyperplane `{w | ∑ i, σ i * w i = 0}` for a nonzero
normal vector `σ`, then their difference is a rank-one matrix `ξ σᵀ`. -/
lemma exists_rankOne_sub_of_eq_on_ker {n : ℕ} (AL AR : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) (hσ : σ ≠ 0)
    (heq : ∀ w : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, σ i * w i = 0) → matVec AL w = matVec AR w) :
    ∃ ξ : EuclideanSpace ℝ (Fin n), ∀ i j : Fin n, AR i j = AL i j + ξ i * σ j := by
  let s : ℝ := ∑ k : Fin n, σ k ^ 2
  have hs_eq : s = ‖σ‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq σ).symm
  have hs_ne : s ≠ 0 := by
    rw [hs_eq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hσ)
  let ξ : EuclideanSpace ℝ (Fin n) := s⁻¹ • matVec (AR - AL) σ
  refine ⟨ξ, fun i j ↦ ?_⟩
  let ejFun : Fin n → ℝ := Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)
  let ej : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ejFun
  let w : EuclideanSpace ℝ (Fin n) := ej - (σ j / s) • σ
  have hw_ker : ∑ k : Fin n, σ k * w k = 0 := by
    have h1 :
        ∑ k : Fin n, σ k * w k =
          (∑ k : Fin n, σ k * ejFun k) - (σ j / s) * ∑ k : Fin n, σ k ^ 2 := by
      have hterm : ∀ k : Fin n,
          σ k * w k = σ k * ejFun k - (σ j / s) * σ k ^ 2 := by
        intro k
        change σ k * (ejFun k - (σ j / s) * σ k) = _
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ k : Fin n, σ k * ejFun k = σ j := by
      simp [ejFun, Pi.single_apply]
    rw [h1, h2]
    change σ j - (σ j / s) * s = 0
    rw [div_mul_cancel₀ _ hs_ne, sub_self]
  have hw_zero : matVec (AR - AL) w = 0 := by
    rw [matVec_sub_matrix, sub_eq_zero]
    exact (heq w hw_ker).symm
  have hej_decomp : ej = w + (σ j / s) • σ := by
    simp [w]
  have hmul : matVec (AR - AL) ej = σ j • ξ := by
    rw [hej_decomp, matVec_add, hw_zero, zero_add, matVec_smul]
    simp only [ξ, smul_smul, div_eq_mul_inv]
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hmul
  have hlhs : matVec (AR - AL) ej i = AR i j - AL i j := by
    rw [matVec_apply]
    change ∑ k : Fin n, (AR i k - AL i k) * ejFun k = AR i j - AL i j
    simp [ejFun, Pi.single_apply]
  rw [hlhs] at hi
  change AR i j - AL i j = σ j * ξ i at hi
  linarith

/-! ### Characteristic Polynomial Expansion and PBH Observability Test -/

private lemma charpoly_eq_X_pow_add_sum {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (M : Matrix (Fin n) (Fin n) K) :
    M.charpoly = X ^ n + ∑ d : Fin n, C (M.charpoly.coeff d.val) * X ^ d.val := by
  have hdeg : M.charpoly.natDegree = n := by
    simp [Fintype.card_fin]
  have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
  ext k
  have hsum_coeff :
      (∑ d : Fin n, C (M.charpoly.coeff d.val) * X ^ d.val).coeff k =
        ∑ d : Fin n, (C (M.charpoly.coeff d.val) * X ^ d.val).coeff k :=
    map_sum (Polynomial.lcoeff K k) _ _
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hkn : k = n
  · subst hkn
    have hlead : M.charpoly.coeff k = 1 := by
      simpa [Polynomial.leadingCoeff, hdeg] using hmonic.leadingCoeff
    have hsum0 : ∑ d : Fin k, (if k = d.val then M.charpoly.coeff d.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hne : k ≠ d.val := Nat.ne_of_gt d.isLt
      simp [hne]
    simp [hlead, hsum0]
  · by_cases hlt : k < n
    · have hsum :
          ∑ d : Fin n, (if k = d.val then M.charpoly.coeff d.val else 0) =
            M.charpoly.coeff k := by
        rw [Finset.sum_eq_single (⟨k, hlt⟩ : Fin n)]
        · simp
        · intro d _ hd
          have hne : k ≠ d.val := fun h ↦ hd (Fin.ext h.symm)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      simp [hkn, hsum]
    · have hgt : M.charpoly.natDegree < k := by omega
      have hzero : M.charpoly.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      have hsum0 : ∑ d : Fin n, (if k = d.val then M.charpoly.coeff d.val else 0) = 0 := by
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        have := d.isLt
        have hne : k ≠ d.val := by omega
        simp [hne]
      simp [hkn, hzero, hsum0]

private lemma pow_add_sum_charpoly_eq_zero {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (M : Matrix (Fin n) (Fin n) K) :
    M ^ n + ∑ d : Fin n, M.charpoly.coeff d.val • M ^ d.val = 0 := by
  have hch := Matrix.aeval_self_charpoly M
  rw [charpoly_eq_X_pow_add_sum M, map_add, map_pow, Polynomial.aeval_X, map_sum] at hch
  have hterms :
      ∑ d : Fin n, Polynomial.aeval M (C (M.charpoly.coeff d.val) * X ^ d.val) =
        ∑ d : Fin n, M.charpoly.coeff d.val • M ^ d.val := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  rwa [hterms] at hch

private lemma map_pow_algebraMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, (A ^ k).map (algebraMap ℝ ℂ) = (A.map (algebraMap ℝ ℂ)) ^ k
  | 0 => by simp [Matrix.map_one]
  | k + 1 => by
    rw [pow_succ, pow_succ, Matrix.map_mul, map_pow_algebraMap A k]

/-- The observability matrix `O(A, σ)` whose `k`-th row is `σᵀ A^k`. -/
def observabilityMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦ ∑ m : Fin n, σ m * (A ^ k.val) m j

lemma observabilityMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) :
    observabilityMatrix A σ =
      Matrix.of fun k j ↦ ∑ m : Fin n, σ m * (A ^ k.val) m j := by
  rfl

@[simp]
lemma observabilityMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) (k j : Fin n) :
    observabilityMatrix A σ k j = ∑ m : Fin n, σ m * (A ^ k.val) m j := by
  rfl

/-- Popov-Belevitch-Hautus observability test: if no complex eigenvector of `A` is orthogonal to
`σ`, then the observability matrix `O(A, σ)` has invertible determinant. -/
theorem isUnit_det_observabilityMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n))
    (hpbh : ∀ (lam : ℂ) (v : Fin n → ℂ), v ≠ 0 →
      (A.map (algebraMap ℝ ℂ)).mulVec v = lam • v → ∑ i : Fin n, (σ i : ℂ) * v i ≠ 0) :
    IsUnit (observabilityMatrix A σ).det := by
  by_contra hnot
  have hdetR : (observabilityMatrix A σ).det = 0 := by
    simpa [isUnit_iff_ne_zero] using hnot
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  let Oℂ : Matrix (Fin n) (Fin n) ℂ := (observabilityMatrix A σ).map (algebraMap ℝ ℂ)
  have hdetC : Oℂ.det = 0 := by
    simpa [Oℂ, hdetR] using (RingHom.map_det (algebraMap ℝ ℂ) (observabilityMatrix A σ)).symm
  have hO_mulVec : ∀ (v : Fin n → ℂ) (k : Fin n),
      (Oℂ.mulVec v) k = ∑ m : Fin n, (σ m : ℂ) * ((Aℂ ^ k.val).mulVec v) m := by
    intro v k
    calc
      (Oℂ.mulVec v) k = ∑ j : Fin n, Oℂ k j * v j := rfl
      _ = ∑ j : Fin n, (∑ m : Fin n, (σ m : ℂ) * (Aℂ ^ k.val) m j) * v j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        change algebraMap ℝ ℂ (∑ m : Fin n, σ m * (A ^ k.val) m j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_mul]
        congr 1
        have hpow := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M m j)
          (map_pow_algebraMap A k.val)
        simpa [Aℂ] using hpow
      _ = ∑ j : Fin n, ∑ m : Fin n, (σ m : ℂ) * ((Aℂ ^ k.val) m j * v j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ m : Fin n, ∑ j : Fin n, (σ m : ℂ) * ((Aℂ ^ k.val) m j * v j) :=
        Finset.sum_comm
      _ = ∑ m : Fin n, (σ m : ℂ) * ((Aℂ ^ k.val).mulVec v) m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.mul_sum]
        rfl
  let W : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (Matrix.mulVecLin Oℂ)
  obtain ⟨v₀, hv₀_ne, hv₀_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetC
  have hv₀_mem : v₀ ∈ W := by
    change Oℂ.mulVec v₀ = 0
    exact hv₀_mul
  have : Nontrivial W := ⟨⟨⟨v₀, hv₀_mem⟩, 0, fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩⟩
  have hWinv : ∀ v ∈ W, Matrix.mulVecLin Aℂ v ∈ W := by
    intro v hv
    have hv0 : Oℂ.mulVec v = 0 := hv
    change Oℂ.mulVec (Aℂ.mulVec v) = 0
    ext k
    rw [hO_mulVec (Aℂ.mulVec v) k, Pi.zero_apply]
    have hstep : ∀ m : Fin n,
        ((Aℂ ^ k.val).mulVec (Aℂ.mulVec v)) m = ((Aℂ ^ (k.val + 1)).mulVec v) m := by
      intro m
      rw [Matrix.mulVec_mulVec, ← pow_succ]
    simp_rw [hstep]
    by_cases hk : k.val + 1 < n
    · have hk0 := congrFun hv0 ⟨k.val + 1, hk⟩
      rw [hO_mulVec v ⟨k.val + 1, hk⟩, Pi.zero_apply] at hk0
      exact hk0
    · have hkn : k.val + 1 = n := by
        have := k.isLt
        omega
      rw [hkn]
      have hch := pow_add_sum_charpoly_eq_zero Aℂ
      have hpow_n : Aℂ ^ n = -∑ d : Fin n, Aℂ.charpoly.coeff d.val • Aℂ ^ d.val :=
        eq_neg_of_add_eq_zero_left hch
      have hmv :
          (Aℂ ^ n).mulVec v =
            -∑ d : Fin n, Aℂ.charpoly.coeff d.val • ((Aℂ ^ d.val).mulVec v) := by
        rw [hpow_n, Matrix.neg_mulVec]
        congr 1
        ext m
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hmv]
      have hcalc :
          ∑ m : Fin n, (σ m : ℂ) *
              (-∑ d : Fin n, Aℂ.charpoly.coeff d.val • ((Aℂ ^ d.val).mulVec v)) m =
            -∑ d : Fin n, Aℂ.charpoly.coeff d.val * (Oℂ.mulVec v) d := by
        simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
          Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hO_mulVec v d, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hcalc]
      simp [hv0]
  let g : Module.End ℂ W := LinearMap.restrict (Matrix.mulVecLin Aℂ) hWinv
  obtain ⟨lam, hlam⟩ := g.exists_eigenvalue
  obtain ⟨u, hu_vec⟩ := hlam.exists_hasEigenvector
  let v : Fin n → ℂ := u.val
  have hv_ne : v ≠ 0 := fun h ↦ hu_vec.2 (Subtype.ext h)
  have hv_eig : Aℂ.mulVec v = lam • v := by
    have hgu : g u = lam • u := hu_vec.apply_eq_smul
    exact congrArg Subtype.val hgu
  have hv_mem : Oℂ.mulVec v = 0 := u.property
  have hne_idx : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  rcases hne_idx with ⟨i₀, _⟩
  have hn : 0 < n := Nat.zero_lt_of_lt i₀.isLt
  have hrow0 := congrFun hv_mem ⟨0, hn⟩
  rw [hO_mulVec v ⟨0, hn⟩, Pi.zero_apply] at hrow0
  have hrow0' : ∑ m : Fin n, (σ m : ℂ) * v m = 0 := by
    simpa using hrow0
  exact hpbh lam v hv_ne hv_eig hrow0'

/-! ### Observable Canonical Form Similarity Transform -/

/-- Characteristic polynomial coefficient vector `a_i = coeff_{n - 1 - i}(charpoly A)` matching
the BCNF companion-matrix indexing. -/
noncomputable def charPolyCoeffsVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ A.charpoly.coeff (n - 1 - i.val)

lemma charPolyCoeffsVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    charPolyCoeffsVec A = fun i ↦ A.charpoly.coeff (n - 1 - i.val) := by
  rfl

@[simp]
lemma charPolyCoeffsVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    charPolyCoeffsVec A i = A.charpoly.coeff (n - 1 - i.val) := by
  rfl

/-- The BCNF characteristic polynomial associated with `charPolyCoeffsVec A` recovers
`A.charpoly`. -/
lemma bcnfCharPoly_charPolyCoeffsVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bcnfCharPoly (charPolyCoeffsVec A) = A.charpoly := by
  rw [bcnfCharPoly_def, charpoly_eq_X_pow_add_sum A]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  have hi : n - 1 - i.val = n - (i.val + 1) := by omega
  simp [charPolyCoeffsVec_apply, Fin.revPerm, Fin.val_rev, hi]

/-- Unit lower-triangular Toeplitz matrix `L_a` with `1` on the diagonal and `a_{i - j - 1}` below
the diagonal. -/
def lowerToeplitz {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j.val = i.val then 1
    else if j.val < i.val then a ⟨i.val - j.val - 1, by omega⟩
    else 0

lemma lowerToeplitz_def {n : ℕ} (a : Fin n → ℝ) :
    lowerToeplitz a =
      Matrix.of fun i j ↦
        if j.val = i.val then 1
        else if j.val < i.val then a ⟨i.val - j.val - 1, by omega⟩
        else 0 := by
  rfl

@[simp]
lemma lowerToeplitz_apply {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    lowerToeplitz a i j =
      if j.val = i.val then 1
      else if j.val < i.val then a ⟨i.val - j.val - 1, by omega⟩
      else 0 := by
  rfl

/-- The unit lower-triangular Toeplitz matrix `L_a` has determinant `1`. -/
lemma det_lowerToeplitz {n : ℕ} (a : Fin n → ℝ) :
    (lowerToeplitz a).det = 1 := by
  have htri : (lowerToeplitz a).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hne : j.val ≠ i.val := Nat.ne_of_gt hij'
    have hnotlt : ¬ j.val < i.val := Nat.not_lt.mpr hij'.le
    simp [lowerToeplitz_apply, hne, hnotlt]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp [lowerToeplitz_apply]

/-- The observable canonical form similarity transform `P₀ = L_a * O(A_L, σ)`. -/
noncomputable def observableTransform {n : ℕ} (AL : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  lowerToeplitz (charPolyCoeffsVec AL) * observabilityMatrix AL σ

lemma observableTransform_def {n : ℕ} (AL : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) :
    observableTransform AL σ =
      lowerToeplitz (charPolyCoeffsVec AL) * observabilityMatrix AL σ := by
  rfl

/-- The observable canonical form transform `P₀` is invertible whenever the observability matrix
is invertible. -/
lemma isUnit_det_observableTransform {n : ℕ} (AL : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n))
    (hO : IsUnit (observabilityMatrix AL σ).det) :
    IsUnit (observableTransform AL σ).det := by
  rw [observableTransform_def, Matrix.det_mul, det_lowerToeplitz, one_mul]
  exact hO

/-- For `0 < n`, the first row of `observableTransform AL σ` equals `σ`. -/
lemma observableTransform_firstRow {n : ℕ} (AL : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) (hn : 0 < n) (j : Fin n) :
    observableTransform AL σ ⟨0, hn⟩ j = σ j := by
  rw [observableTransform_def, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [lowerToeplitz_apply, observabilityMatrix_apply, Matrix.one_apply]
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [lowerToeplitz_apply, hk0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- For `0 < n`, the first coordinate of `P₀ z` equals the inner product `∑ j, σ j * z j`. -/
lemma firstCoord_matVec_observableTransform {n : ℕ} (AL : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) :
    firstCoord (matVec (observableTransform AL σ) z) = ∑ j : Fin n, σ j * z j := by
  rw [firstCoord_eq_apply _ hn, matVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [observableTransform_firstRow AL σ hn j]

private lemma observabilityMatrix_mul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) (k j : Fin n) :
    (observabilityMatrix A σ * A) k j = ∑ m : Fin n, σ m * (A ^ (k.val + 1)) m j := by
  rw [Matrix.mul_apply]
  calc
    ∑ l : Fin n, (∑ m : Fin n, σ m * (A ^ k.val) m l) * A l j
      = ∑ l : Fin n, ∑ m : Fin n, σ m * ((A ^ k.val) m l * A l j) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ m : Fin n, ∑ l : Fin n, σ m * ((A ^ k.val) m l * A l j) := Finset.sum_comm
    _ = ∑ m : Fin n, σ m * (A ^ (k.val + 1)) m j := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.mul_sum, pow_succ, Matrix.mul_apply]

/-- The observable canonical form transform `P₀` intertwines `A_L` with the BCNF companion matrix
determined by the characteristic polynomial coefficients of `A_L`. -/
theorem observableTransform_mul_left {n : ℕ} (AL : Matrix (Fin n) (Fin n) ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) :
    observableTransform AL σ * AL =
      bcnfMatrix (charPolyCoeffsVec AL) * observableTransform AL σ := by
  ext i j
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let a : Fin (m + 1) → ℝ := charPolyCoeffsVec AL
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := lowerToeplitz a
  let O : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := observabilityMatrix AL σ
  let P₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := L * O
  change (P₀ * AL) i j = (bcnfMatrix a * P₀) i j
  have hrow0 : P₀ 0 j = σ j := observableTransform_firstRow AL σ hn j
  have hrhs_col :
      (bcnfMatrix a * P₀) i j =
        -a i * P₀ 0 j + if h : i.val + 1 < m + 1 then P₀ ⟨i.val + 1, h⟩ j else 0 := by
    have hmv := matVec_bcnfMatrix_apply a (WithLp.toLp 2 fun k ↦ P₀ k j) hn i
    simpa [Matrix.mul_apply, matVec_apply] using hmv
  rw [hrhs_col]
  by_cases hi : i.val + 1 < m + 1
  · simp only [hi, ↓reduceDIte]
    let i' : Fin (m + 1) := ⟨i.val + 1, hi⟩
    have hP₀_i' :
        P₀ i' j = a i * P₀ 0 j + ∑ l : Fin m, L i' l.succ * O l.succ j := by
      change (L * O) i' j = _
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      congr 1
      have hLi'0 : L i' 0 = a i := by
        have hlt : (0 : ℕ) < i.val + 1 := Nat.succ_pos _
        simp [L, i', lowerToeplitz_apply, hlt]
      have hO0 : O 0 j = P₀ 0 j := by
        rw [hrow0]
        simp [O, observabilityMatrix_apply, Matrix.one_apply]
      rw [hLi'0, hO0]
    rw [hP₀_i']
    have hcancel :
        -a i * P₀ 0 j + (a i * P₀ 0 j + ∑ l : Fin m, L i' l.succ * O l.succ j) =
          ∑ l : Fin m, L i' l.succ * O l.succ j := by
      ring
    rw [hcancel]
    have hlhs_assoc : (P₀ * AL) i j = (L * (O * AL)) i j := by rw [Matrix.mul_assoc]
    rw [hlhs_assoc, Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast_zero : L i (Fin.last m) * (O * AL) (Fin.last m) j = 0 := by
      have hne : m ≠ i.val := by omega
      have hnotlt : ¬ m < i.val := by omega
      simp [L, lowerToeplitz_apply, hne, hnotlt]
    rw [hlast_zero, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hL_eq : L i l.castSucc = L i' l.succ := by
      simp only [L, i', lowerToeplitz_apply, Fin.val_castSucc, Fin.val_succ]
      by_cases h1 : l.val = i.val
      · simp [h1]
      · by_cases h2 : l.val < i.val
        · have hidx : (⟨i.val - l.val - 1, by omega⟩ : Fin (m + 1)) =
              ⟨i.val + 1 - (l.val + 1) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp [h1, h2, hidx]
        · simp [h1, h2]
    have hO_eq : (O * AL) l.castSucc j = O l.succ j := by
      simpa [O, observabilityMatrix_apply] using observabilityMatrix_mul_apply AL σ l.castSucc j
    rw [hL_eq, hO_eq]
  · simp only [hi, ↓reduceDIte, add_zero]
    have hi_eq : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
    have hlhs_assoc : (P₀ * AL) i j = (L * (O * AL)) i j := by rw [Matrix.mul_assoc]
    rw [hlhs_assoc, Matrix.mul_apply]
    have hswap :
        ∑ k : Fin (m + 1), L i k * (O * AL) k j =
          ∑ p : Fin (m + 1), σ p * ∑ k : Fin (m + 1), L i k * (AL ^ (k.val + 1)) p j := by
      calc
        ∑ k : Fin (m + 1), L i k * (O * AL) k j
          = ∑ k : Fin (m + 1), ∑ p : Fin (m + 1), σ p * (L i k * (AL ^ (k.val + 1)) p j) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [observabilityMatrix_mul_apply AL σ k j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p : Fin (m + 1), ∑ k : Fin (m + 1), σ p * (L i k * (AL ^ (k.val + 1)) p j) :=
            Finset.sum_comm
        _ = ∑ p : Fin (m + 1), σ p * ∑ k : Fin (m + 1), L i k * (AL ^ (k.val + 1)) p j := by
            refine Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum ..).symm
    rw [hswap]
    have hch_entry : ∀ p : Fin (m + 1),
        ∑ k : Fin (m + 1), L i k * (AL ^ (k.val + 1)) p j =
          -a i * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) p j := by
      intro p
      have hch := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M p j)
        (pow_add_sum_charpoly_eq_zero AL)
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hch
      rw [Fin.sum_univ_succ] at hch
      simp only [Fin.val_zero, pow_zero, Fin.val_succ] at hch
      rw [Fin.sum_univ_castSucc]
      have hlast : L i (Fin.last m) * (AL ^ ((Fin.last m).val + 1)) p j = (AL ^ (m + 1)) p j := by
        rw [hi_eq]
        simp [L, lowerToeplitz_apply]
      have htail :
          ∑ l : Fin m, L i l.castSucc * (AL ^ (l.castSucc.val + 1)) p j =
            ∑ l : Fin m, AL.charpoly.coeff (l.val + 1) * (AL ^ (l.val + 1)) p j := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hlt : l.val < m := l.isLt
        have hne : l.val ≠ m := Nat.ne_of_lt hlt
        have hdeg : m - (m - l.val - 1) = l.val + 1 := by omega
        have hLik : L i l.castSucc = AL.charpoly.coeff (l.val + 1) := by
          rw [hi_eq]
          simp [L, a, lowerToeplitz_apply, charPolyCoeffsVec_apply, hne, hlt, hdeg]
        simp [hLik]
      have hai : a i = AL.charpoly.coeff 0 := by
        rw [hi_eq]
        simp [a, charPolyCoeffsVec_apply]
      rw [hlast, htail, hai]
      linarith
    simp_rw [hch_entry]
    rw [hrow0]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring

/-- When `A_R = A_L + ξ σᵀ` differs from `A_L` by a rank-one outer product with `σ`, the same
observable transform `P₀` brings `A_R` into BCNF companion form. -/
theorem observableTransform_mul_right {n : ℕ} (AL AR : Matrix (Fin n) (Fin n) ℝ)
    (σ ξ : EuclideanSpace ℝ (Fin n)) (hn : 0 < n)
    (hdiff : ∀ i j : Fin n, AR i j = AL i j + ξ i * σ j) :
    ∃ aR : Fin n → ℝ,
      observableTransform AL σ * AR = bcnfMatrix aR * observableTransform AL σ := by
  let P₀ : Matrix (Fin n) (Fin n) ℝ := observableTransform AL σ
  let aL : Fin n → ℝ := charPolyCoeffsVec AL
  let aR : Fin n → ℝ := fun i ↦ aL i - matVec P₀ ξ i
  refine ⟨aR, ?_⟩
  have hL : P₀ * AL = bcnfMatrix aL * P₀ := observableTransform_mul_left AL σ
  ext i j
  have hAR_mul :
      (P₀ * AR) i j = (P₀ * AL) i j + matVec P₀ ξ i * σ j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, matVec_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdiff k j]
    ring
  have hR_mul :
      (bcnfMatrix aR * P₀) i j = (bcnfMatrix aL * P₀) i j + matVec P₀ ξ i * σ j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    have hrest :
        ∑ k ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, bcnfMatrix aR i k * P₀ k j =
          ∑ k ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, bcnfMatrix aL i k * P₀ k j := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      simp [bcnfMatrix_apply, hk0]
    have hP₀0 : P₀ ⟨0, hn⟩ j = σ j := observableTransform_firstRow AL σ hn j
    rw [hrest, hP₀0]
    simp only [bcnfMatrix_apply, ↓reduceIte, aR]
    ring
  rw [hAR_mul, hR_mul, hL]

/-- Matrices intertwined by an invertible matrix `P` have identical characteristic polynomials. -/
lemma charpoly_eq_of_mul_eq {n : ℕ} {P A B : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (h : P * A = B * P) :
    A.charpoly = B.charpoly := by
  have hA : A = (P⁻¹ * B) * P := by
    calc
      A = 1 * A := (one_mul A).symm
      _ = (P⁻¹ * P) * A := by rw [Matrix.nonsing_inv_mul P hP]
      _ = P⁻¹ * (P * A) := by rw [Matrix.mul_assoc]
      _ = P⁻¹ * (B * P) := by rw [h]
      _ = (P⁻¹ * B) * P := by rw [Matrix.mul_assoc]
  calc
    A.charpoly = ((P⁻¹ * B) * P).charpoly := by rw [hA]
    _ = (P * (P⁻¹ * B)).charpoly := Matrix.charpoly_mul_comm (P⁻¹ * B) P
    _ = ((P * P⁻¹) * B).charpoly := by rw [Matrix.mul_assoc]
    _ = (1 * B).charpoly := by rw [Matrix.mul_nonsing_inv P hP]
    _ = B.charpoly := by rw [one_mul]

/-- The single-unstable-eigenvalue property is preserved under matrix similarity. -/
lemma isSingleUnstableEigenvalue_of_similar {n : ℕ} {P A B : Matrix (Fin n) (Fin n) ℝ}
    {μ r : ℝ} {lam : Fin (n - 1) → ℂ}
    (hP : IsUnit P.det) (h : P * A = B * P)
    (hA : IsSingleUnstableEigenvalue A μ r lam) :
    IsSingleUnstableEigenvalue B μ r lam := by
  rw [isSingleUnstableEigenvalue_def] at hA ⊢
  rw [Matrix.charpoly_map, ← charpoly_eq_of_mul_eq hP h, ← Matrix.charpoly_map]
  exact hA

/-- The one-direction-of-expansion condition is preserved under simultaneous similarity of `(A_L,
A_R)`. -/
lemma hasOneUnstableDirection_of_similar {n : ℕ} {P AL AR BL BR : Matrix (Fin n) (Fin n) ℝ}
    {α β r : ℝ} (hP : IsUnit P.det) (hL : P * AL = BL * P) (hR : P * AR = BR * P)
    (h : HasOneUnstableDirection AL AR α β r) :
    HasOneUnstableDirection BL BR α β r := by
  rw [hasOneUnstableDirection_def] at h ⊢
  rcases h with ⟨hn, hα, hβ, hr0, hr1, ⟨lamL, hlamL⟩, ⟨lamR, hlamR⟩⟩
  exact ⟨hn, hα, hβ, hr0, hr1,
    ⟨lamL, isSingleUnstableEigenvalue_of_similar hP hL hlamL⟩,
    ⟨lamR, isSingleUnstableEigenvalue_of_similar hP hR hlamR⟩⟩

/-! ### Shift Elimination Vector and Scalar Factor -/

/-- Translation vector `γ` eliminating coordinates `2, …, n` of the constant shift `b̃` while
preserving the switching hyperplane `{x₁ = 0}`. -/
def shiftElimVec {n : ℕ} (bTil : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if i.val = 0 then 0 else ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), bTil j

lemma shiftElimVec_def {n : ℕ} (bTil : EuclideanSpace ℝ (Fin n)) :
    shiftElimVec bTil =
      WithLp.toLp 2 fun i ↦
        if i.val = 0 then 0 else ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), bTil j := by
  rfl

@[simp]
lemma shiftElimVec_apply {n : ℕ} (bTil : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    shiftElimVec bTil i =
      if i.val = 0 then 0 else ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), bTil j := by
  rfl

/-- The shift elimination vector `γ` lies in the switching hyperplane `{x₁ = 0}`. -/
lemma firstCoord_shiftElimVec {n : ℕ} (bTil : EuclideanSpace ℝ (Fin n)) :
    firstCoord (shiftElimVec bTil) = 0 := by
  by_cases hn : 0 < n <;> simp [firstCoord_def, hn]

/-- Scalar shift coefficient `c = ∑_j b̃_j` remaining in the first coordinate after translating by
`shiftElimVec bTil`. -/
def shiftElimScalar {n : ℕ} (bTil : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, bTil j

lemma shiftElimScalar_def {n : ℕ} (bTil : EuclideanSpace ℝ (Fin n)) :
    shiftElimScalar bTil = ∑ j : Fin n, bTil j := by
  rfl

/-- Translating a BCNF companion-matrix affine piece by `shiftElimVec bTil` reduces the constant
vector `b̃` to `(shiftElimScalar bTil) • bcnfVec n`, uniformly for every companion parameter `a`. -/
lemma bcnfMatrix_shiftElimVec {n : ℕ} (a : Fin n → ℝ)
    (bTil : EuclideanSpace ℝ (Fin n)) (hn : 0 < n) :
    matVec (bcnfMatrix a) (shiftElimVec bTil) - shiftElimVec bTil + bTil =
      shiftElimScalar bTil • bcnfVec n := by
  ext i
  change matVec (bcnfMatrix a) (shiftElimVec bTil) i - shiftElimVec bTil i + bTil i =
    shiftElimScalar bTil * bcnfVec n i
  rw [matVec_bcnfMatrix_apply a (shiftElimVec bTil) hn i]
  have hγ0 : shiftElimVec bTil ⟨0, hn⟩ = 0 := by simp
  rw [hγ0, mul_zero, zero_add]
  have htail :
      (if h : i.val + 1 < n then shiftElimVec bTil ⟨i.val + 1, h⟩ else 0) =
        if h : i.val + 1 < n then
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (⟨i.val + 1, h⟩ : Fin n) ≤ j), bTil j
        else 0 := by
    by_cases h : i.val + 1 < n
    · simp [h]
    · simp [h]
  rw [htail]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
    subst hi_eq
    have hall :
        Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn⟩ : Fin n) ≤ j) = Finset.univ := by
      ext j
      simp [Fin.le_iff_val_le_val]
    have hsplit := sum_filter_ge_split (fun j : Fin n ↦ bTil j) ⟨0, hn⟩
    rw [hall] at hsplit
    simp only [shiftElimVec_apply, bcnfVec_apply, ↓reduceIte, sub_zero, mul_one,
      shiftElimScalar_def]
    linarith
  · have hsplit := sum_filter_ge_split (fun j : Fin n ↦ bTil j) i
    simp only [shiftElimVec_apply, bcnfVec_apply, hi0, ↓reduceIte, mul_zero]
    linarith

/-- Formula expressing the reduced shift scalar `c = shiftElimScalar (P₀ b̂)` as
`Δ_R · σᵀ (I - A_R)⁻¹ b̂`. -/
lemma shiftElimScalar_eq_bcnfDelta_mul {n : ℕ} {P₀ AR : Matrix (Fin n) (Fin n) ℝ}
    {aR : Fin n → ℝ} {σ bHat : EuclideanSpace ℝ (Fin n)} (hn : 0 < n)
    (hP₀ : IsUnit P₀.det) (hsim : P₀ * AR = bcnfMatrix aR * P₀)
    (hrow : ∀ j : Fin n, P₀ ⟨0, hn⟩ j = σ j) (hinv : IsUnit (1 - AR).det) :
    shiftElimScalar (matVec P₀ bHat) =
      bcnfDelta aR * (∑ i : Fin n, σ i * matVec (1 - AR)⁻¹ bHat i) := by
  let bTil : EuclideanSpace ℝ (Fin n) := matVec P₀ bHat
  let c : ℝ := shiftElimScalar bTil
  let γ : EuclideanSpace ℝ (Fin n) := shiftElimVec bTil
  have hsim1 : P₀ * (1 - AR) = (1 - bcnfMatrix aR) * P₀ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hsim]
  have hdet_eq : (1 - bcnfMatrix aR).det = (1 - AR).det := by
    have h1 := congrArg Matrix.det hsim1
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    exact mul_right_cancel₀ hP₀.ne_zero (by linarith)
  have hinv_bcnf : IsUnit (1 - bcnfMatrix aR).det := hdet_eq ▸ hinv
  have hΔ_ne : bcnfDelta aR ≠ 0 := by
    rw [← det_one_sub_bcnfMatrix aR]
    exact hinv_bcnf.ne_zero
  have hX : matVec (1 - bcnfMatrix aR) (fixedPointY aR) = bcnfVec n :=
    matVec_one_sub_bcnfMatrix_fixedPointY hn hΔ_ne
  have hγ_eq : matVec (1 - bcnfMatrix aR) γ = bTil - c • bcnfVec n := by
    have hshift := bcnfMatrix_shiftElimVec aR bTil hn
    rw [matVec_sub_matrix, matVec_one]
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hshift
    change γ i - matVec (bcnfMatrix aR) γ i = bTil i - c * bcnfVec n i
    change matVec (bcnfMatrix aR) γ i - γ i + bTil i = c * bcnfVec n i at hi
    linarith
  have hlhs_img : matVec (1 - bcnfMatrix aR) (c • fixedPointY aR + γ) = bTil := by
    rw [matVec_add, matVec_smul, hX, hγ_eq, add_sub_cancel]
  let z : EuclideanSpace ℝ (Fin n) := matVec (1 - AR)⁻¹ bHat
  have hrhs_img : matVec (1 - bcnfMatrix aR) (matVec P₀ z) = bTil := by
    calc
      matVec (1 - bcnfMatrix aR) (matVec P₀ z)
        = matVec ((1 - bcnfMatrix aR) * P₀) z := (matVec_mul _ _ _).symm
      _ = matVec (P₀ * (1 - AR)) z := by rw [← hsim1]
      _ = matVec P₀ (matVec (1 - AR) (matVec (1 - AR)⁻¹ bHat)) := by
          rw [matVec_mul P₀ (1 - AR)]
      _ = matVec P₀ (matVec ((1 - AR) * (1 - AR)⁻¹) bHat) := by
          rw [← matVec_mul (1 - AR) (1 - AR)⁻¹]
      _ = matVec P₀ (matVec 1 bHat) := by rw [Matrix.mul_nonsing_inv (1 - AR) hinv]
      _ = bTil := by rw [matVec_one]
  have hvec_eq : c • fixedPointY aR + γ = matVec P₀ z := by
    have hmul := congrArg (matVec (1 - bcnfMatrix aR)⁻¹) (hlhs_img.trans hrhs_img.symm)
    rw [← matVec_mul, ← matVec_mul, Matrix.nonsing_inv_mul _ hinv_bcnf, matVec_one, matVec_one]
      at hmul
    exact hmul
  have hfc := congrArg firstCoord hvec_eq
  rw [firstCoord_add, firstCoord_smul, firstCoord_shiftElimVec, add_zero,
    firstCoord_eq_apply (fixedPointY aR) hn, fixedPointY_apply,
    firstCoord_eq_apply (matVec P₀ z) hn, matVec_apply] at hfc
  simp only [↓reduceIte] at hfc
  have hsum_eq : ∑ i : Fin n, P₀ ⟨0, hn⟩ i * z i = ∑ i : Fin n, σ i * z i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrow i]
  rw [hsum_eq] at hfc
  change c = bcnfDelta aR * ∑ i : Fin n, σ i * z i
  calc
    c = bcnfDelta aR * (c * (1 / bcnfDelta aR)) := by
      field_simp [hΔ_ne]
    _ = bcnfDelta aR * ∑ i : Fin n, σ i * z i := by rw [hfc]

/-! ### Near-Identity `C¹` Manifold Linearization and Hyperplane Derivative Agreement -/

private def dotCLM {n : ℕ} (σ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  { toFun := fun v ↦ ∑ i : Fin n, σ i * v i
    map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c x ↦ by simp [Finset.mul_sum, mul_left_comm]
    cont := by fun_prop }

/-- Near-identity manifold-linearizing transformation
`ψ(y) = y + ((h(y) - σᵀ y) / ‖σ‖²) • σ`, which sends `{h(y) = 0}` into `{σᵀ z = 0}`. -/
noncomputable def linearizeManifold {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  y + ((h y - ∑ i : Fin n, σ i * y i) / ‖σ‖ ^ 2) • σ

lemma linearizeManifold_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    linearizeManifold h σ y = y + ((h y - ∑ i : Fin n, σ i * y i) / ‖σ‖ ^ 2) • σ := by
  rfl

/-- If `h(0) = 0`, then `linearizeManifold h σ` fixes the origin. -/
lemma linearizeManifold_zero {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ : EuclideanSpace ℝ (Fin n)} (h0 : h 0 = 0) :
    linearizeManifold h σ 0 = 0 := by
  simp [linearizeManifold_def, h0]

/-- For nonzero `σ`, the linear functional `σᵀ (linearizeManifold h σ y)` equals `h(y)`. -/
lemma sum_mul_linearizeManifold {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, σ i * linearizeManifold h σ y i = h y := by
  have hnorm_sq : ∑ i : Fin n, σ i ^ 2 = ‖σ‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq σ).symm
  have hnorm_ne : ‖σ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hσ)
  let c : ℝ := (h y - ∑ i : Fin n, σ i * y i) / ‖σ‖ ^ 2
  have hcalc :
      ∑ i : Fin n, σ i * linearizeManifold h σ y i =
        (∑ i : Fin n, σ i * y i) + c * ∑ i : Fin n, σ i ^ 2 := by
    have hterm : ∀ i : Fin n,
        σ i * linearizeManifold h σ y i = σ i * y i + c * σ i ^ 2 := by
      intro i
      rw [linearizeManifold_def]
      change σ i * (y i + c * σ i) = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcalc, hnorm_sq]
  simp only [c]
  rw [div_mul_cancel₀ _ hnorm_ne]
  ring

/-- If `h` is `C¹`, then `linearizeManifold h σ` is `C¹`. -/
lemma contDiff_linearizeManifold {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (σ : EuclideanSpace ℝ (Fin n)) (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (linearizeManifold h σ) := by
  have hfun :
      linearizeManifold h σ =
        fun y ↦ y + ((h y - dotCLM σ y) / ‖σ‖ ^ 2) • σ := by
    funext y
    rfl
  rw [hfun]
  have hlin : ContDiff ℝ 1 (dotCLM σ) := (dotCLM σ).contDiff
  have hscalar : ContDiff ℝ 1 (fun y ↦ (h y - dotCLM σ y) / ‖σ‖ ^ 2) :=
    (hh.sub hlin).div_const (‖σ‖ ^ 2)
  exact contDiff_id.add (hscalar.smul contDiff_const)

/-- When `h` is `C¹` with derivative `σᵀ` at `0`, `linearizeManifold h σ` has strict Fréchet
derivative equal to the identity map at `0`. -/
lemma hasStrictFDerivAt_linearizeManifold_zero {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {σ : EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 1 h)
    (hderiv : ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ h 0 v = ∑ i : Fin n, σ i * v i) :
    HasStrictFDerivAt (linearizeManifold h σ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 := by
  have hfun :
      linearizeManifold h σ =
        fun y ↦ y + ((h y - dotCLM σ y) / ‖σ‖ ^ 2) • σ := by
    funext y
    rfl
  rw [hfun]
  have hfh : HasStrictFDerivAt h (dotCLM σ) 0 := by
    have h0 := hh.hasStrictFDerivAt (x := (0 : EuclideanSpace ℝ (Fin n))) one_ne_zero
    have heq : fderiv ℝ h 0 = dotCLM σ := ContinuousLinearMap.ext hderiv
    rwa [heq] at h0
  have hsub :
      HasStrictFDerivAt (fun y ↦ h y - dotCLM σ y)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have h1 := hfh.fun_sub (dotCLM σ).hasStrictFDerivAt
    rwa [sub_self] at h1
  have hdiv :
      HasStrictFDerivAt (fun y ↦ (h y - dotCLM σ y) / ‖σ‖ ^ 2)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    simpa [div_eq_mul_inv] using hsub.mul_const (‖σ‖ ^ 2)⁻¹
  have hsmul :
      HasStrictFDerivAt (fun y ↦ ((h y - dotCLM σ y) / ‖σ‖ ^ 2) • σ)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) 0 := by
    simpa using hdiv.smul_const σ
  have hadd := (hasStrictFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).fun_add hsmul
  rwa [add_zero] at hadd

/-- Under `h(0) = 0`, `σ ≠ 0`, and `Dh(0) = σᵀ`, `linearizeManifold h σ` restricts to a local
`C¹` diffeomorphism around `0` whose inverse is `C¹` on its target, has strict derivative `id`
at `0`, and satisfies `h(φ⁻¹(z)) = σᵀ z`. -/
theorem exists_localInverse_linearizeManifold {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {σ : EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 1 h) (h0 : h 0 = 0) (hσ : σ ≠ 0)
    (hderiv : ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ h 0 v = ∑ i : Fin n, σ i * v i) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      0 ∈ φ.source ∧
      0 ∈ φ.target ∧
      (∀ y ∈ φ.source, φ y = linearizeManifold h σ y) ∧
      φ 0 = 0 ∧
      φ.symm 0 = 0 ∧
      ContDiffOn ℝ 1 φ.symm φ.target ∧
      HasStrictFDerivAt φ.symm (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 ∧
      (∀ z ∈ φ.target, h (φ.symm z) = ∑ i : Fin n, σ i * z i) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))
  have hstrict :
      HasStrictFDerivAt (linearizeManifold h σ)
        (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) 0 :=
    hasStrictFDerivAt_linearizeManifold_zero hh hderiv
  have hcd : ContDiffAt ℝ 1 (linearizeManifold h σ) 0 :=
    (contDiff_linearizeManifold σ hh).contDiffAt
  have hψ0 : linearizeManifold h σ 0 = 0 := linearizeManifold_zero h0
  let φ₀ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    hcd.toOpenPartialHomeomorph (linearizeManifold h σ) hstrict.hasFDerivAt one_ne_zero
  have h0t₀ : 0 ∈ φ₀.target := by
    rw [← hψ0]
    exact hcd.image_mem_toOpenPartialHomeomorph_target hstrict.hasFDerivAt one_ne_zero
  have hsymm0 : φ₀.symm 0 = 0 := by
    conv_lhs => rw [← hψ0]
    exact hcd.localInverse_apply_image hstrict.hasFDerivAt one_ne_zero
  have hcd_symm : ContDiffAt ℝ 1 φ₀.symm 0 := by
    have hinv := hcd.to_localInverse hstrict.hasFDerivAt one_ne_zero
    rwa [hψ0] at hinv
  rcases hcd_symm.contDiffOn' le_rfl (by simp) with ⟨u, hu_open, h0u, hu_cd⟩
  let φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    (φ₀.symm.restrOpen u hu_open).symm
  have hφ_coe : (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      linearizeManifold h σ := rfl
  have hφ_symm_coe : (φ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      φ₀.symm := rfl
  have h0t : 0 ∈ φ.target := ⟨h0t₀, h0u⟩
  have h0s : 0 ∈ φ.source := by
    have hmap := φ.map_target h0t
    rwa [hφ_symm_coe, hsymm0] at hmap
  have hstrict_symm :
      HasStrictFDerivAt φ.symm
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 := by
    have hinv := hstrict.to_localInverse
    rw [hψ0] at hinv
    exact hinv
  refine ⟨φ, h0s, h0t, fun _ _ ↦ rfl, hψ0, hsymm0,
    hu_cd.mono (fun _ hz ↦ ⟨by simp, hz.2⟩), hstrict_symm, fun z hz ↦ ?_⟩
  have hright : linearizeManifold h σ (φ.symm z) = z := by
    simpa [hφ_coe] using φ.right_inv hz
  conv_rhs => rw [← hright]
  exact (sum_mul_linearizeManifold h hσ (φ.symm z)).symm

/-- If two `C¹` maps `g_L, g_R : ℝ^n × ℝ → ℝ^n` agree on `{h(y) = 0} × ℝ` where `h` is `C¹` with
`h(0) = 0` and nonzero gradient `Dh(0) = σᵀ`, then their spatial derivatives at `(0, 0)` agree on
the tangent hyperplane `{σᵀ w = 0}` and their parameter derivatives at `(0, 0)` coincide. -/
theorem fderiv_eq_on_ker_of_eq_on_zeroSet {n : ℕ}
    {gL gR : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {σ : EuclideanSpace ℝ (Fin n)}
    (hgL : ContDiff ℝ 1 gL) (hgR : ContDiff ℝ 1 gR) (hh : ContDiff ℝ 1 h)
    (h0 : h 0 = 0) (hσ : σ ≠ 0)
    (hderiv : ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ h 0 v = ∑ i : Fin n, σ i * v i)
    (heq : ∀ (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ), h y = 0 → gL (y, ν) = gR (y, ν)) :
    (∀ w : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin n, σ i * w i = 0) →
      fderiv ℝ (fun y ↦ gL (y, 0)) 0 w = fderiv ℝ (fun y ↦ gR (y, 0)) 0 w) ∧
    fderiv ℝ (fun ν ↦ gL (0, ν)) 0 = fderiv ℝ (fun ν ↦ gR (0, ν)) 0 := by
  refine ⟨?_, ?_⟩
  · intro w hw
    rcases exists_localInverse_linearizeManifold hh h0 hσ hderiv with
      ⟨φ, _, h0t, _, _, hsymm0, _, hstrict_symm, hzero⟩
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ φ.symm (t • w)
    have hγ0 : γ 0 = 0 := by simp [γ, hsymm0]
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • w ∈ φ.target := by
      have hcont : Continuous fun t : ℝ ↦ t • w := continuous_id.smul continuous_const
      have h0mem : (0 : ℝ) • w ∈ φ.target := by simpa using h0t
      exact hcont.continuousAt.eventually (φ.open_target.mem_nhds h0mem)
    have hev : (fun t : ℝ ↦ gL (γ t, 0)) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ gR (γ t, 0)) := by
      filter_upwards [hmem] with t ht
      have hh0 : h (γ t) = 0 := by
        rw [hzero (t • w) ht]
        calc
          ∑ i : Fin n, σ i * (t • w) i = t * ∑ i : Fin n, σ i * w i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change σ i * (t * w i) = t * (σ i * w i)
            ring
          _ = 0 := by rw [hw, mul_zero]
      exact heq (γ t) 0 hh0
    have hline : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have hγ_deriv : HasDerivAt γ w 0 := by
      have h0' : HasFDerivAt φ.symm
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ((0 : ℝ) • w) := by
        simpa using hstrict_symm.hasFDerivAt
      have hcomp := h0'.comp_hasDerivAt (0 : ℝ) hline
      rw [ContinuousLinearMap.id_apply] at hcomp
      exact hcomp
    have hdiffL : DifferentiableAt ℝ (fun y ↦ gL (y, 0)) 0 :=
      (hgL.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero 0
    have hdiffR : DifferentiableAt ℝ (fun y ↦ gR (y, 0)) 0 :=
      (hgR.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero 0
    have hdL : HasDerivAt (fun t : ℝ ↦ gL (γ t, 0)) (fderiv ℝ (fun y ↦ gL (y, 0)) 0 w) 0 := by
      have h1 : HasFDerivAt (fun y ↦ gL (y, 0)) (fderiv ℝ (fun y ↦ gL (y, 0)) 0) (γ 0) := by
        rw [hγ0]
        exact hdiffL.hasFDerivAt
      exact h1.comp_hasDerivAt 0 hγ_deriv
    have hdR : HasDerivAt (fun t : ℝ ↦ gR (γ t, 0)) (fderiv ℝ (fun y ↦ gR (y, 0)) 0 w) 0 := by
      have h1 : HasFDerivAt (fun y ↦ gR (y, 0)) (fderiv ℝ (fun y ↦ gR (y, 0)) 0) (γ 0) := by
        rw [hγ0]
        exact hdiffR.hasFDerivAt
      exact h1.comp_hasDerivAt 0 hγ_deriv
    exact hdL.unique (hdR.congr_of_eventuallyEq hev)
  · have hfun : (fun ν : ℝ ↦ gL (0, ν)) = (fun ν : ℝ ↦ gR (0, ν)) :=
      funext fun ν ↦ heq 0 ν h0
    rw [hfun]

end Papers.arxiv_2410_22563
