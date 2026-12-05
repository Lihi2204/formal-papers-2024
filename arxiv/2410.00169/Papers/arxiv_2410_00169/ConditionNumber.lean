module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Daniel Haider, Peter Balazs,
   "(Almost) Smooth Sailing: Towards Numerical Stability of Neural Networks Through
   Differentiable Regularization of the Condition Number", arXiv:2410.00169 (v1),
   https://arxiv.org/abs/2410.00169. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitarilyInvariantConvex
public import PaperLib.Analysis.Matrix.SimultaneousSVD
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Condition Number, Regularizer, and Approximation Bound

Formalization of Section 1 (Equation (1.1)), Section 2 (Equations (2.1)–(2.2),
Theorem 2.1, Theorem 2.2), and Appendix A (Example A.1) of Nenov, Haider, and Balazs
(`arXiv:2410.00169v1`).

We keep `Matrix.Norms.Frobenius` as the ambient matrix norm throughout and express the Euclidean
operator norm of a real matrix `S : Matrix m n ℝ` explicitly as
`‖S.toEuclideanLin.toContinuousLinearMap‖` so that Frobenius and spectral norms coexist cleanly
without norm-instance diamonds.
-/

open scoped Matrix Matrix.Norms.Frobenius
open Filter Topology

public section

namespace Papers.arxiv_2410_00169

section Definitions

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The generalized (Moore–Penrose) condition number `\kappa(S) = \|S\|_2 \|S^\dagger\|_2`
from Equation (1.1) of Nenov–Haider–Balazs (`arXiv:2410.00169v1`), stated on the
canonical `Matrix.pinv` and Euclidean operator norm. -/
noncomputable def matCondNumber [DecidableEq m] [DecidableEq n] (S : Matrix m n ℝ) : ℝ :=
  ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖S.pinv.toEuclideanLin.toContinuousLinearMap‖

/-- The proposed smooth condition-number regularizer
`r(S) = \frac{1}{2}\|S\|_2^2 - \frac{1}{2\nu}\|S\|_F^2` with `\nu = \min(|m|, |n|)`
from Equation (2.1) of Nenov–Haider–Balazs (`arXiv:2410.00169v1`). -/
noncomputable def condRegularizer [DecidableEq n] (S : Matrix m n ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖S.toEuclideanLin.toContinuousLinearMap‖ ^ 2 -
    (1 / (2 * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ))) * ‖S‖ ^ 2

@[simp]
theorem matCondNumber_zero [DecidableEq m] [DecidableEq n] :
    matCondNumber (0 : Matrix m n ℝ) = 0 := by
  simp [matCondNumber, Matrix.pinv_zero]

@[simp]
theorem condRegularizer_zero [DecidableEq n] :
    condRegularizer (0 : Matrix m n ℝ) = 0 := by
  simp [condRegularizer]

end Definitions

/-- Relation between `S.rank` and `Module.finrank ℝ (LinearMap.range S.toEuclideanLin)`. -/
private lemma rank_eq_finrank_range_toEuclideanLin {m n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix m n ℝ) :
    S.rank = Module.finrank ℝ (LinearMap.range S.toEuclideanLin) := by
  unfold Matrix.rank
  have h : LinearMap.range S.toEuclideanLin =
      Submodule.map ((WithLp.linearEquiv 2 ℝ (m → ℝ)).symm : (m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ m)
        (LinearMap.range S.mulVecLin) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨S.mulVec x.ofLp, ⟨x.ofLp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 x, rfl⟩
  rw [h, LinearEquiv.finrank_map_eq]

/-- Every nonzero real matrix has positive rank (`0 < S.rank`). -/
theorem rank_pos_of_ne_zero {m n : Type*} [Finite m] [Fintype n] {S : Matrix m n ℝ} (hS : S ≠ 0) :
    0 < S.rank := by
  classical
  cases nonempty_fintype m
  have hmin_pos : 0 < S.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.2 hS
  by_contra hr0
  have h0 : S.rank = 0 := Nat.eq_zero_of_not_pos hr0
  have hzero : S.minPosSingularValue = 0 := by
    rw [Matrix.minPosSingularValue_def, h0]
    simp [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin, h0]
  linarith

section SpectralAndPseudoinverse

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Helper: `S.toEuclideanLin.singularValues` vanishes for indices `≥ min |m| |n|`. -/
private lemma singularValues_eq_zero_of_ge_min [DecidableEq n] (S : Matrix m n ℝ) {k : ℕ}
    (hk : min (Fintype.card m) (Fintype.card n) ≤ k) :
    S.toEuclideanLin.singularValues k = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
  have hr : Module.finrank ℝ (LinearMap.range S.toEuclideanLin) ≤
      min (Fintype.card m) (Fintype.card n) := by
    refine le_min ?_ ?_
    · calc Module.finrank ℝ (LinearMap.range S.toEuclideanLin)
          ≤ Module.finrank ℝ (EuclideanSpace ℝ m) := Submodule.finrank_le _
        _ = Fintype.card m := finrank_euclideanSpace
    · calc Module.finrank ℝ (LinearMap.range S.toEuclideanLin)
          ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := LinearMap.finrank_range_le _
        _ = Fintype.card n := finrank_euclideanSpace
  exact hr.trans hk

/-- The matrix rank is at most `min |m| |n|`. -/
theorem rank_le_min_card (S : Matrix m n ℝ) :
    S.rank ≤ min (Fintype.card m) (Fintype.card n) := by
  classical
  rw [rank_eq_finrank_range_toEuclideanLin]
  refine le_min ?_ ?_
  · calc Module.finrank ℝ (LinearMap.range S.toEuclideanLin)
        ≤ Module.finrank ℝ (EuclideanSpace ℝ m) := Submodule.finrank_le _
      _ = Fintype.card m := finrank_euclideanSpace
  · calc Module.finrank ℝ (LinearMap.range S.toEuclideanLin)
        ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := LinearMap.finrank_range_le _
      _ = Fintype.card n := finrank_euclideanSpace

/-- Helper: `S.minPosSingularValue ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖`. -/
private lemma minPosSingularValue_le_opNorm_toEuclideanLin [DecidableEq n] (S : Matrix m n ℝ) :
    S.minPosSingularValue ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
  simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, LinearEquiv.coe_coe] using
    @Matrix.minPosSingularValue_le_opNorm m n ℝ _ _ _ _ S

/-- The squared Frobenius norm equals the sum of squares of the `min |m| |n|` singular values
(`\|S\|_F^2 = \sum_{i=1}^\nu \sigma_i(S)^2`). -/
theorem frobenius_norm_sq_eq_sum_singularValuesVec_sq [DecidableEq n] (S : Matrix m n ℝ) :
    ‖S‖ ^ 2 = ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
      S.singularValuesVec i ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_sq_singularValues]
  let q := min (Fintype.card m) (Fintype.card n)
  have hq : q ≤ Fintype.card n := min_le_right _ _
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (Fin.castLE hq) Finset.univ))]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hq hab)]
    rfl
  · intro i _ hi
    have hge : q ≤ (i : ℕ) := by
      by_contra hlt
      exact hi (Finset.mem_image.2
        ⟨⟨i, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [singularValues_eq_zero_of_ge_min S hge, zero_pow two_ne_zero]

/-- The Euclidean operator norm equals the top singular value when `0 < min |m| |n|`. -/
theorem opNorm_toEuclideanLin_eq_singularValuesVec_zero [DecidableEq n] (S : Matrix m n ℝ)
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) :
    ‖S.toEuclideanLin.toContinuousLinearMap‖ = S.singularValuesVec ⟨0, hν⟩ := by
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  rfl

/-- Helper: `diagRect m n x` has Moore–Penrose inverse `diagRect n m (fun i ↦ (x i)⁻¹)`. -/
private lemma pinv_diagRect
    (x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :
    (Matrix.diagRect m n x).pinv =
      Matrix.diagRect n m (WithLp.toLp 2 fun i : Fin (min (Fintype.card n) (Fintype.card m)) ↦
        (x (Fin.cast (Nat.min_comm (Fintype.card n) (Fintype.card m)) i))⁻¹) := by
  classical
  let q := min (Fintype.card m) (Fintype.card n)
  let eM := Fintype.equivFin m
  let eN := Fintype.equivFin n
  let y : EuclideanSpace ℝ (Fin (min (Fintype.card n) (Fintype.card m))) :=
    WithLp.toLp 2 fun i ↦ (x (Fin.cast (Nat.min_comm (Fintype.card n) (Fintype.card m)) i))⁻¹
  let A := Matrix.diagRect m n x
  let G := Matrix.diagRect n m y
  have hAG : A * G = Matrix.diagonal fun i : m ↦
      if hi : (eM i : ℕ) < q then
        if x ⟨eM i, hi⟩ = 0 then (0 : ℝ) else 1
      else 0 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hi : (eM i : ℕ) < q
    · let c₀ : n := eN.symm ⟨eM i, hi.trans_le (min_le_right _ _)⟩
      rw [Finset.sum_eq_single c₀]
      · have h1 : (eM i : ℕ) = (eN c₀ : ℕ) := by simp [c₀, eN]
        have hAi : A i c₀ = x ⟨eM i, hi⟩ := by
          simp [A, Matrix.diagRect_apply, eM, eN, c₀]
        by_cases hii' : i = i'
        · subst hii'
          have hGi : G c₀ i = (x ⟨eM i, hi⟩)⁻¹ := by
            simp [G, y, Matrix.diagRect_apply, eM, eN, c₀]
          rw [hAi, hGi]
          simp only [↓reduceIte, hi, ↓reduceDIte]
          by_cases hx0 : x ⟨eM i, hi⟩ = 0
          · simp [hx0]
          · simp [hx0]
        · have hne : (eN c₀ : ℕ) ≠ (eM i' : ℕ) := fun h ↦
            hii' (eM.injective (Fin.ext (h1.trans h)))
          have hGi : G c₀ i' = 0 := by
            simp [G, Matrix.diagRect_apply, eM, eN, hne]
          simp [hGi, hii']
      · intro c _ hc
        have hne : (eM i : ℕ) ≠ (eN c : ℕ) := fun h ↦ by
          apply hc; apply eN.injective; apply Fin.ext; simpa [c₀, eN] using h.symm
        simp [A, Matrix.diagRect_apply, eM, eN, hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [Finset.sum_eq_zero]
      · by_cases hii' : i = i'
        · subst hii'; simp [hi]
        · simp [hii']
      · intro c _
        have hne : (eM i : ℕ) ≠ (eN c : ℕ) := fun h ↦
          hi (Nat.lt_min.2 ⟨(eM i).2, h ▸ (eN c).2⟩)
        simp [A, Matrix.diagRect_apply, eM, eN, hne]
  have hGA : G * A = Matrix.diagonal fun j : n ↦
      if hj : (eN j : ℕ) < q then
        if x ⟨eN j, hj⟩ = 0 then (0 : ℝ) else 1
      else 0 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hj : (eN j : ℕ) < q
    · let r₀ : m := eM.symm ⟨eN j, hj.trans_le (min_le_left _ _)⟩
      rw [Finset.sum_eq_single r₀]
      · have h1 : (eN j : ℕ) = (eM r₀ : ℕ) := by simp [r₀, eM]
        have hGj : G j r₀ = (x ⟨eN j, hj⟩)⁻¹ := by
          simp [G, y, Matrix.diagRect_apply, eM, eN, r₀]
        by_cases hjj' : j = j'
        · subst hjj'
          have hAj : A r₀ j = x ⟨eN j, hj⟩ := by
            simp [A, Matrix.diagRect_apply, eM, eN, r₀]
          rw [hGj, hAj]
          simp only [↓reduceIte, hj, ↓reduceDIte]
          by_cases hx0 : x ⟨eN j, hj⟩ = 0
          · simp [hx0]
          · simp [hx0]
        · have hne : (eM r₀ : ℕ) ≠ (eN j' : ℕ) := fun h ↦
            hjj' (eN.injective (Fin.ext (h1.trans h)))
          have hAj : A r₀ j' = 0 := by
            simp [A, Matrix.diagRect_apply, eM, eN, hne]
          simp [hAj, hjj']
      · intro r _ hr
        have hne : (eN j : ℕ) ≠ (eM r : ℕ) := fun h ↦ by
          apply hr; apply eM.injective; apply Fin.ext; simpa [r₀, eM] using h.symm
        simp [G, Matrix.diagRect_apply, eM, eN, hne]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    · rw [Finset.sum_eq_zero]
      · by_cases hjj' : j = j'
        · subst hjj'; simp [hj]
        · simp [hjj']
      · intro r _
        have hne : (eN j : ℕ) ≠ (eM r : ℕ) := fun h ↦
          hj (Nat.lt_min.2 ⟨h ▸ (eM r).2, (eN j).2⟩)
        simp [G, Matrix.diagRect_apply, eM, eN, hne]
  have hMP : Matrix.IsMoorePenroseInverse A G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAG]
      ext i j
      rw [Matrix.diagonal_mul]
      simp only [A, Matrix.diagRect_apply, eM]
      by_cases heq : (Fintype.equivFin m i : ℕ) = (Fintype.equivFin n j : ℕ)
      · have hj : (Fintype.equivFin n j : ℕ) < q :=
          Nat.lt_min.2 ⟨heq ▸ (Fintype.equivFin m i).2, (Fintype.equivFin n j).2⟩
        simp only [heq, hj, ↓reduceDIte]
        by_cases hx0 : x ⟨(Fintype.equivFin n j : ℕ), hj⟩ = 0
        · simp [hx0]
        · simp [hx0]
      · simp [heq]
    · rw [hGA]
      ext j i
      rw [Matrix.diagonal_mul]
      simp only [G, y, Matrix.diagRect_apply, eN]
      by_cases heq : (Fintype.equivFin n j : ℕ) = (Fintype.equivFin m i : ℕ)
      · have hi : (Fintype.equivFin m i : ℕ) < q :=
          Nat.lt_min.2 ⟨(Fintype.equivFin m i).2, heq ▸ (Fintype.equivFin n j).2⟩
        simp only [heq, hi, ↓reduceDIte, Fin.cast_mk]
        by_cases hx0 : x ⟨(Fintype.equivFin m i : ℕ), hi⟩ = 0
        · simp [hx0]
        · simp [hx0]
      · simp [heq]
    · rw [hAG]; exact Matrix.diagonal_conjTranspose _
    · rw [hGA]; exact Matrix.diagonal_conjTranspose _
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.2 hMP

/-- Orthogonal equivariance of the Moore–Penrose inverse:
`(U * A * Vᵀ)† = V * A† * Uᵀ` for `U ∈ O(m)`, `V ∈ O(n)`. -/
theorem pinv_orthogonal_mul [DecidableEq m] [DecidableEq n]
    (U : Matrix.orthogonalGroup m ℝ) (A : Matrix m n ℝ) (V : Matrix.orthogonalGroup n ℝ) :
    ((U : Matrix m m ℝ) * A * (V : Matrix n n ℝ)ᵀ).pinv =
      (V : Matrix n n ℝ) * A.pinv * (U : Matrix m m ℝ)ᵀ := by
  have hUl : (U : Matrix m m ℝ)ᵀ * (U : Matrix m m ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.2
  have hVl : (V : Matrix n n ℝ)ᵀ * (V : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp V.2
  obtain ⟨h1, h2, h3, h4⟩ := Matrix.isMoorePenroseInverse_pinv A
  have hMP : Matrix.IsMoorePenroseInverse
      ((U : Matrix m m ℝ) * A * (V : Matrix n n ℝ)ᵀ)
      ((V : Matrix n n ℝ) * A.pinv * (U : Matrix m m ℝ)ᵀ) := by
    have hprod1 : ((U : Matrix m m ℝ) * A * (V : Matrix n n ℝ)ᵀ) *
        ((V : Matrix n n ℝ) * A.pinv * (U : Matrix m m ℝ)ᵀ) =
        (U : Matrix m m ℝ) * (A * A.pinv) * (U : Matrix m m ℝ)ᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (V : Matrix n n ℝ)ᵀ, hVl, Matrix.one_mul]
    have hprod2 : ((V : Matrix n n ℝ) * A.pinv * (U : Matrix m m ℝ)ᵀ) *
        ((U : Matrix m m ℝ) * A * (V : Matrix n n ℝ)ᵀ) =
        (V : Matrix n n ℝ) * (A.pinv * A) * (V : Matrix n n ℝ)ᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix m m ℝ)ᵀ, hUl, Matrix.one_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hprod1]
      calc (U : Matrix m m ℝ) * (A * A.pinv) * (U : Matrix m m ℝ)ᵀ *
            ((U : Matrix m m ℝ) * A * (V : Matrix n n ℝ)ᵀ)
          = (U : Matrix m m ℝ) * (A * A.pinv) * ((U : Matrix m m ℝ)ᵀ * (U : Matrix m m ℝ)) *
              A * (V : Matrix n n ℝ)ᵀ := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix m m ℝ) * (A * A.pinv * A) * (V : Matrix n n ℝ)ᵀ := by
            rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U : Matrix m m ℝ) * A * (V : Matrix n n ℝ)ᵀ := by rw [h1]
    · rw [hprod2]
      calc (V : Matrix n n ℝ) * (A.pinv * A) * (V : Matrix n n ℝ)ᵀ *
            ((V : Matrix n n ℝ) * A.pinv * (U : Matrix m m ℝ)ᵀ)
          = (V : Matrix n n ℝ) * (A.pinv * A) * ((V : Matrix n n ℝ)ᵀ * (V : Matrix n n ℝ)) *
              A.pinv * (U : Matrix m m ℝ)ᵀ := by simp only [Matrix.mul_assoc]
        _ = (V : Matrix n n ℝ) * (A.pinv * A * A.pinv) * (U : Matrix m m ℝ)ᵀ := by
            rw [hVl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (V : Matrix n n ℝ) * A.pinv * (U : Matrix m m ℝ)ᵀ := by rw [h2]
    · rw [hprod1]
      have h3' : (A * A.pinv)ᵀ = A * A.pinv := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h3.eq
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h3']
      simp only [Matrix.mul_assoc]
    · rw [hprod2]
      have h4' : (A.pinv * A)ᵀ = A.pinv * A := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h4.eq
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h4']
      simp only [Matrix.mul_assoc]
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.2 hMP

/-- **Golub–Van Loan pseudoinverse norm identity**
(`Section 2`, `\|S^\dagger\|_2 = \sigma_{\min>0}(S)^{-1}`):
for any real matrix `S`, the Euclidean operator norm of the Moore–Penrose pseudoinverse `S.pinv`
equals `(S.minPosSingularValue)⁻¹` (including `S = 0`, where both sides are `0`). -/
theorem opNorm_pinv_eq_inv_minPosSingularValue [DecidableEq m] [DecidableEq n] (S : Matrix m n ℝ) :
    ‖S.pinv.toEuclideanLin.toContinuousLinearMap‖ = S.minPosSingularValue⁻¹ := by
  by_cases hS : S = 0
  · subst hS
    simp [Matrix.pinv_zero, Matrix.minPosSingularValue_zero]
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_svd_diagRect S
  let y : EuclideanSpace ℝ (Fin (min (Fintype.card n) (Fintype.card m))) :=
    WithLp.toLp 2 fun i ↦
      (S.singularValuesVec (Fin.cast (Nat.min_comm (Fintype.card n) (Fintype.card m)) i))⁻¹
  have hPinv : S.pinv = (V : Matrix n n ℝ) * Matrix.diagRect n m y * (U : Matrix m m ℝ)ᵀ := by
    conv_lhs => rw [hSVD]
    rw [pinv_orthogonal_mul, pinv_diagRect]
  have hUt_mem : (U : Matrix m m ℝ)ᵀ ∈ Matrix.orthogonalGroup m ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.2
  have hmin_pos : 0 < S.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.2 hS
  have hrank_pos : 0 < S.rank := rank_pos_of_ne_zero hS
  have hq_pos : 0 < min (Fintype.card n) (Fintype.card m) := by
    rw [Nat.min_comm]
    exact lt_of_lt_of_le hrank_pos (rank_le_min_card S)
  have hnorm_pinv : ‖S.pinv.toEuclideanLin.toContinuousLinearMap‖ =
      (Matrix.diagRect n m y).singularValuesVec ⟨0, hq_pos⟩ := by
    rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    change S.pinv.singularValuesVec ⟨0, hq_pos⟩ = _
    rw [hPinv, Matrix.singularValuesVec_orthogonal_mul V _ ⟨(U : Matrix m m ℝ)ᵀ, hUt_mem⟩]
  rw [hnorm_pinv]
  obtain ⟨τ, hτ⟩ := Matrix.exists_perm_singularValuesVec_diagRect (m := n) (n := m) y
  have hrank_sub_lt : S.rank - 1 < min (Fintype.card m) (Fintype.card n) :=
    lt_of_lt_of_le (Nat.sub_lt hrank_pos Nat.one_pos) (rank_le_min_card S)
  have hmin_eq : S.minPosSingularValue = S.singularValuesVec ⟨S.rank - 1, hrank_sub_lt⟩ := by
    rw [Matrix.minPosSingularValue_def]; rfl
  refine le_antisymm ?_ ?_
  · rw [hτ ⟨0, hq_pos⟩]
    let j : Fin (min (Fintype.card m) (Fintype.card n)) :=
      Fin.cast (Nat.min_comm (Fintype.card n) (Fintype.card m)) (τ ⟨0, hq_pos⟩)
    have hyj : y.ofLp (τ ⟨0, hq_pos⟩) = (S.singularValuesVec j)⁻¹ := rfl
    rw [hyj]
    have hnonneg : 0 ≤ S.singularValuesVec j := Matrix.singularValuesVec_nonneg S j
    by_cases hj0 : S.singularValuesVec j = 0
    · rw [hj0, inv_zero, abs_zero]
      exact inv_nonneg.2 hmin_pos.le
    · have hjpos : 0 < S.singularValuesVec j := lt_of_le_of_ne hnonneg (Ne.symm hj0)
      have hj_ge : S.minPosSingularValue ≤ S.singularValuesVec j := by
        have hleast := Matrix.isLeast_minPosSingularValue hS
        exact hleast.2 ⟨⟨j.1, rfl⟩, hjpos⟩
      rw [abs_of_nonneg (inv_nonneg.2 hjpos.le)]
      exact inv_anti₀ hmin_pos hj_ge
  · let k₀ : Fin (min (Fintype.card n) (Fintype.card m)) :=
      Fin.cast (Nat.min_comm (Fintype.card m) (Fintype.card n)) ⟨S.rank - 1, hrank_sub_lt⟩
    have hle : (Matrix.diagRect n m y).singularValuesVec (τ.symm k₀) ≤
        (Matrix.diagRect n m y).singularValuesVec ⟨0, hq_pos⟩ :=
      Matrix.singularValuesVec_antitone _ (Nat.zero_le _)
    refine le_trans ?_ hle
    rw [hτ (τ.symm k₀), Equiv.apply_symm_apply]
    have hyk : y.ofLp k₀ = (S.singularValuesVec ⟨S.rank - 1, hrank_sub_lt⟩)⁻¹ := rfl
    rw [hyk, ← hmin_eq, abs_of_nonneg (inv_nonneg.2 hmin_pos.le)]

/-- Ratio formula for the generalized condition number (`Section 2`):
for any nonzero matrix `S` (`0 < min |m| |n|`),
`\kappa(S) = \sigma_{\max}(S) / \sigma_{\min>0}(S)`. -/
theorem matCondNumber_eq_div [DecidableEq m] [DecidableEq n] (S : Matrix m n ℝ)
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) :
    matCondNumber S = S.singularValuesVec ⟨0, hν⟩ / S.minPosSingularValue := by
  rw [matCondNumber, opNorm_toEuclideanLin_eq_singularValuesVec_zero S hν,
    opNorm_pinv_eq_inv_minPosSingularValue, div_eq_mul_inv]

/-- For every nonzero matrix `S`, `\kappa(S) \ge 1`. -/
theorem one_le_matCondNumber [DecidableEq m] [DecidableEq n] {S : Matrix m n ℝ} (hS : S ≠ 0) :
    1 ≤ matCondNumber S := by
  have hmin_pos : 0 < S.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.2 hS
  rw [matCondNumber, opNorm_pinv_eq_inv_minPosSingularValue, ← div_eq_mul_inv, one_le_div hmin_pos]
  exact minPosSingularValue_le_opNorm_toEuclideanLin S

end SpectralAndPseudoinverse

section RegularizerProperties

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Equation (2.2)** (spectral expansion of the regularizer):
`2 r(S) = \sigma_{\max}(S)^2 - \frac{1}{\nu} \sum_{i=1}^\nu \sigma_i(S)^2`. -/
theorem two_mul_condRegularizer_eq [DecidableEq n] (S : Matrix m n ℝ)
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) :
    2 * condRegularizer S =
      S.singularValuesVec ⟨0, hν⟩ ^ 2 -
        ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (min (Fintype.card m) (Fintype.card n)), S.singularValuesVec i ^ 2 := by
  rw [condRegularizer, opNorm_toEuclideanLin_eq_singularValuesVec_zero S hν,
    frobenius_norm_sq_eq_sum_singularValuesVec_sq S]
  ring

/-- **Theorem 2.1 (Part 1)**: the condition regularizer `r(S)` is non-negative for
every real matrix `S : Matrix m n ℝ`. -/
theorem condRegularizer_nonneg [DecidableEq n] (S : Matrix m n ℝ) :
    0 ≤ condRegularizer S := by
  by_cases hν : min (Fintype.card m) (Fintype.card n) = 0
  · simp [condRegularizer, hν]
  have hνpos : 0 < min (Fintype.card m) (Fintype.card n) := Nat.pos_of_ne_zero hν
  have hνR : (0 : ℝ) < ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) := Nat.cast_pos.2 hνpos
  suffices h : 0 ≤ 2 * condRegularizer S by linarith
  rw [two_mul_condRegularizer_eq S hνpos]
  have hsum : ∑ i : Fin (min (Fintype.card m) (Fintype.card n)), S.singularValuesVec i ^ 2 ≤
      ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) * S.singularValuesVec ⟨0, hνpos⟩ ^ 2 := by
    calc ∑ i : Fin (min (Fintype.card m) (Fintype.card n)), S.singularValuesVec i ^ 2
        ≤ ∑ _i : Fin (min (Fintype.card m) (Fintype.card n)),
            S.singularValuesVec ⟨0, hνpos⟩ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (Matrix.singularValuesVec_nonneg S i)
            (Matrix.singularValuesVec_antitone S (Nat.zero_le _)) 2
      _ = ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) *
            S.singularValuesVec ⟨0, hνpos⟩ ^ 2 := by
          simp
  have hmul : ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (min (Fintype.card m) (Fintype.card n)), S.singularValuesVec i ^ 2 ≤
      S.singularValuesVec ⟨0, hνpos⟩ ^ 2 := by
    rw [inv_mul_le_iff₀ hνR]
    exact hsum
  linarith

/-- **Theorem 2.1 (Part 2)**: for any nonzero real matrix `S`, `r(S) = 0` if and
only if `S` has full rank (`S.rank = min |m| |n|`) and optimal condition number `\kappa(S) = 1`. -/
theorem condRegularizer_eq_zero_iff [DecidableEq m] [DecidableEq n] {S : Matrix m n ℝ}
    (hS : S ≠ 0) :
    condRegularizer S = 0 ↔
      S.rank = min (Fintype.card m) (Fintype.card n) ∧ matCondNumber S = 1 := by
  have hmin_pos : 0 < S.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.2 hS
  have hrank_pos : 0 < S.rank := rank_pos_of_ne_zero hS
  have hνpos : 0 < min (Fintype.card m) (Fintype.card n) :=
    lt_of_lt_of_le hrank_pos (rank_le_min_card S)
  have hνR : (0 : ℝ) < ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) := Nat.cast_pos.2 hνpos
  have hσ0_pos : 0 < S.singularValuesVec ⟨0, hνpos⟩ := by
    rw [← opNorm_toEuclideanLin_eq_singularValuesVec_zero S hνpos]
    exact lt_of_lt_of_le hmin_pos (minPosSingularValue_le_opNorm_toEuclideanLin S)
  constructor
  · intro hr0
    have h2 : 2 * condRegularizer S = 0 := by rw [hr0, mul_zero]
    rw [two_mul_condRegularizer_eq S hνpos] at h2
    have hsum_eq : ∑ i : Fin (min (Fintype.card m) (Fintype.card n)),
        (S.singularValuesVec ⟨0, hνpos⟩ ^ 2 - S.singularValuesVec i ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have h' : ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (min (Fintype.card m) (Fintype.card n)), S.singularValuesVec i ^ 2 =
          S.singularValuesVec ⟨0, hνpos⟩ ^ 2 := by linarith
      have h'' := congrArg (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) * ·) h'
      rw [← mul_assoc, mul_inv_cancel₀ hνR.ne', one_mul] at h''
      linarith
    have hall : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
        S.singularValuesVec i = S.singularValuesVec ⟨0, hνpos⟩ := by
      intro i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.2
        (pow_le_pow_left₀ (Matrix.singularValuesVec_nonneg S j)
          (Matrix.singularValuesVec_antitone S (Nat.zero_le _)) 2)).1 hsum_eq i (Finset.mem_univ i)
      have hsq : S.singularValuesVec i ^ 2 = S.singularValuesVec ⟨0, hνpos⟩ ^ 2 := by linarith
      exact (sq_eq_sq₀ (Matrix.singularValuesVec_nonneg S i)
        (Matrix.singularValuesVec_nonneg S ⟨0, hνpos⟩)).1 hsq
    have hfull : S.rank = min (Fintype.card m) (Fintype.card n) := by
      refine le_antisymm (rank_le_min_card S) ?_
      have hlast : 0 <
          S.toEuclideanLin.singularValues (min (Fintype.card m) (Fintype.card n) - 1) := by
        have hlt : min (Fintype.card m) (Fintype.card n) - 1 <
            min (Fintype.card m) (Fintype.card n) := Nat.sub_lt hνpos Nat.one_pos
        change 0 < S.singularValuesVec ⟨min (Fintype.card m) (Fintype.card n) - 1, hlt⟩
        rw [hall]; exact hσ0_pos
      rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin] at hlast
      omega
    have hκ : matCondNumber S = 1 := by
      rw [matCondNumber_eq_div S hνpos, div_eq_one_iff_eq hmin_pos.ne']
      have hlt : S.rank - 1 < min (Fintype.card m) (Fintype.card n) := by omega
      have hmin_eq : S.minPosSingularValue = S.singularValuesVec ⟨S.rank - 1, hlt⟩ := by
        rw [Matrix.minPosSingularValue_def]; rfl
      rw [hmin_eq, hall ⟨S.rank - 1, hlt⟩]
    exact ⟨hfull, hκ⟩
  · rintro ⟨hfull, hκ⟩
    rw [matCondNumber_eq_div S hνpos, div_eq_one_iff_eq hmin_pos.ne'] at hκ
    have hlast_lt : min (Fintype.card m) (Fintype.card n) - 1 <
        min (Fintype.card m) (Fintype.card n) := Nat.sub_lt hνpos Nat.one_pos
    have hmin_eq : S.minPosSingularValue =
        S.singularValuesVec ⟨min (Fintype.card m) (Fintype.card n) - 1, hlast_lt⟩ := by
      rw [Matrix.minPosSingularValue_def, hfull]; rfl
    have hall : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
        S.singularValuesVec i = S.singularValuesVec ⟨0, hνpos⟩ := by
      intro i
      refine le_antisymm (Matrix.singularValuesVec_antitone S (Nat.zero_le _)) ?_
      rw [hκ, hmin_eq]
      exact Matrix.singularValuesVec_antitone S (show i ≤ ⟨_, hlast_lt⟩ from by
        change i.1 ≤ min (Fintype.card m) (Fintype.card n) - 1; omega)
    suffices h2 : 2 * condRegularizer S = 0 by linarith
    rw [two_mul_condRegularizer_eq S hνpos]
    simp_rw [hall]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hνR.ne', one_mul, sub_self]

/-- **Theorem 2.2**: for every real matrix `S : Matrix m n ℝ`,
`\kappa(S) \le \exp(\nu \cdot \sigma_{\min>0}(S)^{-2} \cdot r(S))`, where `\nu = \min(|m|, |n|)`.
Note: the bound holds unconditionally, including `S = 0` (where `\kappa(0) = 0 \le 1 = e^0`). -/
theorem matCondNumber_le_exp_condRegularizer [DecidableEq m] [DecidableEq n] (S : Matrix m n ℝ) :
    matCondNumber S ≤
      Real.exp (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) *
        (S.minPosSingularValue ^ 2)⁻¹ * condRegularizer S) := by
  by_cases hS : S = 0
  · subst hS
    simp only [matCondNumber_zero, condRegularizer_zero, mul_zero, Real.exp_zero]
    linarith
  have hmin_pos : 0 < S.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.2 hS
  have hrank_pos : 0 < S.rank := rank_pos_of_ne_zero hS
  have hνpos : 0 < min (Fintype.card m) (Fintype.card n) :=
    lt_of_lt_of_le hrank_pos (rank_le_min_card S)
  have hνR : (0 : ℝ) < ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) := Nat.cast_pos.2 hνpos
  let ν := min (Fintype.card m) (Fintype.card n)
  let σ₁ : ℝ := S.singularValuesVec ⟨0, hνpos⟩
  let σₖ : ℝ := S.minPosSingularValue
  have hrank_le : S.rank ≤ ν := rank_le_min_card S
  have hk_lt : S.rank - 1 < ν := lt_of_lt_of_le (Nat.sub_lt hrank_pos Nat.one_pos) hrank_le
  have hσₖ_eq : σₖ = S.singularValuesVec ⟨S.rank - 1, hk_lt⟩ := by
    dsimp [σₖ]; rw [Matrix.minPosSingularValue_def]
  have hσₖ_le_σ₁ : σₖ ≤ σ₁ := by
    rw [hσₖ_eq]
    exact Matrix.singularValuesVec_antitone S (Nat.zero_le _)
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le hmin_pos hσₖ_le_σ₁
  have hκ_eq : matCondNumber S = σ₁ / σₖ := matCondNumber_eq_div S hνpos
  have hκ_pos : 0 < matCondNumber S := by rw [hκ_eq]; exact div_pos hσ₁_pos hmin_pos
  -- Step 1 (Mean Value Theorem for log, lines 713–717 of paper):
  -- 2 * log(κ(S)) = log(σ₁²) - log(σₖ²) ≤ (σ₁² - σₖ²) / σₖ².
  have hlog_bound : 2 * Real.log (matCondNumber S) ≤ (σ₁ ^ 2 - σₖ ^ 2) / σₖ ^ 2 := by
    have hlog2 : 2 * Real.log (matCondNumber S) = Real.log (σ₁ ^ 2) - Real.log (σₖ ^ 2) := by
      rw [hκ_eq, Real.log_div hσ₁_pos.ne' hmin_pos.ne', Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog2]
    rcases eq_or_lt_of_le (pow_le_pow_left₀ hmin_pos.le hσₖ_le_σ₁ 2) with heq | hlt
    · rw [heq, sub_self, sub_self, zero_div]
    · have hcont : ContinuousOn Real.log (Set.Icc (σₖ ^ 2) (σ₁ ^ 2)) :=
        Real.continuousOn_log.mono fun x hx ↦
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hmin_pos) hx.1)
      have hderiv : ∀ x ∈ Set.Ioo (σₖ ^ 2) (σ₁ ^ 2), HasDerivAt Real.log x⁻¹ x := fun x hx ↦
        Real.hasDerivAt_log (ne_of_gt (lt_trans (sq_pos_of_pos hmin_pos) hx.1))
      obtain ⟨c, ⟨hc1, _hc2⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.log (fun x ↦ x⁻¹) hlt hcont
        hderiv
      have hdiff_pos : 0 < σ₁ ^ 2 - σₖ ^ 2 := sub_pos.2 hlt
      have hslope : Real.log (σ₁ ^ 2) - Real.log (σₖ ^ 2) = c⁻¹ * (σ₁ ^ 2 - σₖ ^ 2) := by
        have h := congrArg (· * (σ₁ ^ 2 - σₖ ^ 2)) hc_eq
        rw [div_mul_cancel₀ _ hdiff_pos.ne'] at h
        exact h.symm
      rw [hslope, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hmin_pos) hc1.le) hdiff_pos.le
  -- Step 2 (Regularizer lower bound, lines 718–724 of paper):
  -- 2 * r(S) ≥ (1 / ν) * (σ₁² - σₖ²).
  have hreg_bound : (ν : ℝ)⁻¹ * (σ₁ ^ 2 - σₖ ^ 2) ≤ 2 * condRegularizer S := by
    rw [two_mul_condRegularizer_eq S hνpos]
    let kFin : Fin ν := ⟨S.rank - 1, hk_lt⟩
    have hsum_le : ∑ i : Fin ν, S.singularValuesVec i ^ 2 ≤
        ((ν : ℝ) - 1) * σ₁ ^ 2 + σₖ ^ 2 := by
      have hsplit : ∑ i : Fin ν, S.singularValuesVec i ^ 2 =
          S.singularValuesVec kFin ^ 2 +
            ∑ i ∈ Finset.univ.erase kFin, S.singularValuesVec i ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ S.singularValuesVec i ^ 2)
          (Finset.mem_univ kFin)).symm
      rw [hsplit, ← hσₖ_eq]
      have herase : ∑ i ∈ Finset.univ.erase kFin, S.singularValuesVec i ^ 2 ≤
          ((ν : ℝ) - 1) * σ₁ ^ 2 := by
        calc ∑ i ∈ Finset.univ.erase kFin, S.singularValuesVec i ^ 2
            ≤ ∑ _i ∈ Finset.univ.erase kFin, σ₁ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact pow_le_pow_left₀ (Matrix.singularValuesVec_nonneg S i)
                (Matrix.singularValuesVec_antitone S (Nat.zero_le _)) 2
          _ = ((Finset.univ.erase kFin).card : ℝ) * σ₁ ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((ν : ℝ) - 1) * σ₁ ^ 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ kFin), Finset.card_univ,
                Fintype.card_fin, Nat.cast_sub (Nat.succ_le_of_lt hνpos), Nat.cast_one]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hνR.le)
    have hν_ne : (ν : ℝ) ≠ 0 := hνR.ne'
    have hid : σ₁ ^ 2 - (ν : ℝ)⁻¹ * (((ν : ℝ) - 1) * σ₁ ^ 2 + σₖ ^ 2) =
        (ν : ℝ)⁻¹ * (σ₁ ^ 2 - σₖ ^ 2) := by
      apply mul_left_cancel₀ hν_ne
      calc (ν : ℝ) * (σ₁ ^ 2 - (ν : ℝ)⁻¹ * (((ν : ℝ) - 1) * σ₁ ^ 2 + σₖ ^ 2))
          = (ν : ℝ) * σ₁ ^ 2 - ((ν : ℝ) * (ν : ℝ)⁻¹) * (((ν : ℝ) - 1) * σ₁ ^ 2 + σₖ ^ 2) := by
            ring
        _ = (ν : ℝ) * σ₁ ^ 2 - 1 * (((ν : ℝ) - 1) * σ₁ ^ 2 + σₖ ^ 2) := by
            rw [mul_inv_cancel₀ hν_ne]
        _ = σ₁ ^ 2 - σₖ ^ 2 := by ring
        _ = ((ν : ℝ) * (ν : ℝ)⁻¹) * (σ₁ ^ 2 - σₖ ^ 2) := by rw [mul_inv_cancel₀ hν_ne, one_mul]
        _ = (ν : ℝ) * ((ν : ℝ)⁻¹ * (σ₁ ^ 2 - σₖ ^ 2)) := by ring
    change (ν : ℝ)⁻¹ * (σ₁ ^ 2 - σₖ ^ 2) ≤
      σ₁ ^ 2 - (ν : ℝ)⁻¹ * ∑ i : Fin ν, S.singularValuesVec i ^ 2
    linarith
  -- Step 3 (Combine Steps 1 and 2, lines 725–729 of paper):
  have hlog_final : Real.log (matCondNumber S) ≤
      (ν : ℝ) * (σₖ ^ 2)⁻¹ * condRegularizer S := by
    have hσ₁_sub : σ₁ ^ 2 - σₖ ^ 2 ≤ 2 * (ν : ℝ) * condRegularizer S := by
      have h := mul_le_mul_of_nonneg_left hreg_bound hνR.le
      rw [← mul_assoc, mul_inv_cancel₀ hνR.ne', one_mul] at h
      linarith
    have hcomb : 2 * Real.log (matCondNumber S) ≤
        (2 * (ν : ℝ) * condRegularizer S) / σₖ ^ 2 :=
      hlog_bound.trans (div_le_div_of_nonneg_right hσ₁_sub (sq_nonneg σₖ))
    have heq : (2 * (ν : ℝ) * condRegularizer S) / σₖ ^ 2 =
        2 * ((ν : ℝ) * (σₖ ^ 2)⁻¹ * condRegularizer S) := by
      rw [div_eq_mul_inv]; ring
    rw [heq] at hcomb
    linarith
  calc matCondNumber S = Real.exp (Real.log (matCondNumber S)) := (Real.exp_log hκ_pos).symm
    _ ≤ Real.exp ((ν : ℝ) * (σₖ ^ 2)⁻¹ * condRegularizer S) := Real.exp_le_exp.2 hlog_final

end RegularizerProperties

section DiscontinuityExample

/-- The rank-1 matrix `A = diag(1, 0)` from Appendix A (Example A.1). -/
def exMatA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]

/-- The rank-1 perturbation matrix `E = diag(0, 1)` from Appendix A (Example A.1). -/
def exMatE : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]

/-- Exact formula for `A + ε E` as a diagonal matrix `diag(1, ε)`. -/
theorem exMatA_add_smul_exMatE (ε : ℝ) :
    exMatA + ε • exMatE = Matrix.diagonal ![1, ε] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exMatA, exMatE]

/-- For `ε ≠ 0`, the Moore–Penrose inverse of `A + ε E` is `diag(1, ε⁻¹)`
(Example A.1). -/
theorem pinv_exMatA_add_smul_exMatE {ε : ℝ} (hε : ε ≠ 0) :
    (exMatA + ε • exMatE).pinv = Matrix.diagonal ![1, ε⁻¹] := by
  rw [exMatA_add_smul_exMatE]
  have hMP : Matrix.IsMoorePenroseInverse (Matrix.diagonal (![1, ε] : Fin 2 → ℝ))
      (Matrix.diagonal (![1, ε⁻¹] : Fin 2 → ℝ)) := by
    have hprod : Matrix.diagonal (![1, ε] : Fin 2 → ℝ) *
        Matrix.diagonal (![1, ε⁻¹] : Fin 2 → ℝ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ hε]
    have hprod' : Matrix.diagonal (![1, ε⁻¹] : Fin 2 → ℝ) *
        Matrix.diagonal (![1, ε] : Fin 2 → ℝ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [inv_mul_cancel₀ hε]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hprod, Matrix.one_mul]
    · rw [hprod', Matrix.one_mul]
    · rw [hprod]; exact Matrix.conjTranspose_one
    · rw [hprod']; exact Matrix.conjTranspose_one
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.2 hMP

/-- For `A = diag(1, 0)`, its Moore–Penrose inverse is `A` itself. -/
theorem pinv_exMatA : exMatA.pinv = exMatA := by
  have hMP : Matrix.IsMoorePenroseInverse exMatA exMatA := by
    have hsq : exMatA * exMatA = exMatA := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [exMatA]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsq, hsq]
    · rw [hsq, hsq]
    · rw [hsq]; exact Matrix.diagonal_conjTranspose _
    · rw [hsq]; exact Matrix.diagonal_conjTranspose _
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.2 hMP

/-- Helper: Euclidean operator norm of a `2 × 2` real diagonal matrix `diag(a, b)` equals
`max |a| |b|`. -/
private lemma opNorm_diagonal_fin2 (a b : ℝ) :
    ‖(Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap‖ =
      max |a| |b| := by
  have h :
      ‖(Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap‖ =
        ‖(![a, b] : Fin 2 → ℝ)‖ := by
    simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, LinearEquiv.coe_coe] using
      Matrix.l2_opNorm_diagonal (![a, b] : Fin 2 → ℝ)
  rw [h, Pi.norm_def]
  simp [Fin.univ_succ, Real.norm_eq_abs, NNReal.coe_max]

/-- `\kappa(A) = 1` for `A = diag(1, 0)` (Example A.1). -/
theorem matCondNumber_exMatA : matCondNumber exMatA = 1 := by
  rw [matCondNumber, pinv_exMatA, exMatA, opNorm_diagonal_fin2]
  norm_num

/-- For `0 < ε < 1`, `\kappa(A + ε E) = ε⁻¹` (Example A.1). -/
theorem matCondNumber_exMatA_add_smul_exMatE {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    matCondNumber (exMatA + ε • exMatE) = ε⁻¹ := by
  rw [matCondNumber, pinv_exMatA_add_smul_exMatE h0.ne', exMatA_add_smul_exMatE,
    opNorm_diagonal_fin2, opNorm_diagonal_fin2]
  have hε1 : max |(1 : ℝ)| |ε| = 1 := by
    rw [abs_one, abs_of_pos h0, max_eq_left h1.le]
  have hε2 : max |(1 : ℝ)| |ε⁻¹| = ε⁻¹ := by
    have hge : 1 ≤ ε⁻¹ := (one_le_inv₀ h0).2 h1.le
    rw [abs_one, abs_of_pos (inv_pos.2 h0), max_eq_right hge]
  rw [hε1, hε2, one_mul]

/-- **Appendix A, Example A.1**: `A + ε E → A` as `ε → 0⁺`. -/
theorem tendsto_exMatA_add_smul_exMatE :
    Tendsto (fun ε : ℝ ↦ exMatA + ε • exMatE) (𝓝[>] (0 : ℝ)) (𝓝 exMatA) := by
  have hc : Continuous (fun ε : ℝ ↦ exMatA + ε • exMatE) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht :
      Tendsto (fun ε : ℝ ↦ exMatA + ε • exMatE) (𝓝 (0 : ℝ)) (𝓝 (exMatA + (0 : ℝ) • exMatE)) :=
    hc.continuousAt.tendsto
  rw [zero_smul, add_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- **Appendix A, Example A.1**: `\kappa(A + ε E) → +∞` as `ε → 0⁺`. -/
theorem tendsto_matCondNumber_exMatA_atTop :
    Tendsto (fun ε : ℝ ↦ matCondNumber (exMatA + ε • exMatE)) (𝓝[>] (0 : ℝ)) atTop := by
  have heq : (fun ε : ℝ ↦ matCondNumber (exMatA + ε • exMatE)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ε⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact matCondNumber_exMatA_add_smul_exMatE hε.1 hε.2
  exact tendsto_inv_nhdsGT_zero.congr' heq.symm

/-- **Appendix A, Example A.1**: `\kappa : Matrix (Fin 2) (Fin 2) ℝ → ℝ` is
discontinuous at `A = diag(1, 0)`. -/
theorem not_continuousAt_matCondNumber_exMatA :
    ¬ ContinuousAt (matCondNumber : Matrix (Fin 2) (Fin 2) ℝ → ℝ) exMatA := by
  intro hcont
  have hlim : Tendsto (fun ε : ℝ ↦ matCondNumber (exMatA + ε • exMatE))
      (𝓝[>] (0 : ℝ)) (𝓝 (matCondNumber exMatA)) :=
    hcont.tendsto.comp tendsto_exMatA_add_smul_exMatE
  exact not_tendsto_atTop_of_tendsto_nhds hlim tendsto_matCondNumber_exMatA_atTop

end DiscontinuityExample

end Papers.arxiv_2410_00169

end
