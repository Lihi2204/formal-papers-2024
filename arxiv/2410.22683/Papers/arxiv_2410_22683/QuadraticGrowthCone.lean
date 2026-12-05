module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22683.ExactPenaltyEquivalence

import PaperLib.Geometry.Convex.Epigraph.Recession
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Cone Quadratic Growth, Sublevel Compactness, and Residual Boundedness

This module formalizes Appendix C.1–C.2 (`eq:trace-bound`, `eq:sdp-distance`,
`lemma:GQ-indicator`, `appendix:exact-penalty-function-growth`), the cone growth lemma
(`lemma:general-growth-g(x)`), and the convex sublevel compactness / residual boundedness
characterizations (`[Liao2023, Lemma D.1]`, `[Rockafellar 1976, p. 110]`) of Liao–Ding–Zheng
(`arXiv:2410.22683v1`):

1. **Block PSD trace–operator inequality (`eq:trace-bound`)**:
   `psd_fromBlocks_l2_opNorm_mul_trace_ge_norm_sq`.
2. **Polar normal-cone projection and block distance (`eq:sdp-distance`)**: `posCompression`,
   `posZeroCross`, `infDist_convexNormalCone_polar_psdCone_eq_norm_sub`, and
   `infDist_convexNormalCone_polar_psdCone_sq_eq`.
3. **Indicator quadratic growth on `S^n_+` (`lemma:GQ-indicator`)**:
   `inner_pos_quadratic_growth_normalCone`.
4. **Unified cone growth for indicator and exact penalty (`lemma:general-growth-g(x)`)**:
   `cone_general_growth_indicator` and `cone_general_growth_exactPenalty`.
5. **Sublevel compactness and residual boundedness (`[Liao2023, Lemma D.1]`,
   `[Rockafellar 1976, p. 110]`)**: `isCompact_sublevel_of_isCompact_minSet`,
   `isCompact_primalPenalizedSublevel_of_isCompact`,
   `isCompact_dualPenalizedSublevel_of_isCompact`,
   `isBounded_primalResidualSublevel_iff_isBounded_primalSolSet`, and
   `isBounded_dualResidualSublevel_iff_isBounded_dualSolSet`.
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped BigOperators Pointwise

namespace Papers.arxiv_2410_22683

/-! ### Block PSD Trace–Operator Bound (`eq:trace-bound`) -/

section BlockTraceBound

private lemma fromBlocks_dotProduct_mulVec {m k : Type*} [Fintype m] [Fintype k]
    {A : Matrix m m ℝ} {B : Matrix m k ℝ} {D : Matrix k k ℝ} (x : m → ℝ) (y : k → ℝ) :
    Sum.elim x y ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D) *ᵥ Sum.elim x y =
      x ⬝ᵥ (A *ᵥ x) + 2 * (x ⬝ᵥ (B *ᵥ y)) + y ⬝ᵥ (D *ᵥ y) := by
  have hBt : y ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot : ∀ (u₁ u₂ : m → ℝ) (v₁ v₂ : k → ℝ),
      Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := fun u₁ u₂ v₁ v₂ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [Matrix.fromBlocks_mulVec, hdot]; change x ⬝ᵥ (A *ᵥ x + B *ᵥ y) + y ⬝ᵥ (Bᵀ *ᵥ x + D *ᵥ y) = _
  rw [dotProduct_add, dotProduct_add, hBt]; ring

open scoped Matrix.Norms.Frobenius in
private lemma psd_fromBlocks_aux {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] [Nonempty k]
    {A : Matrix m m ℝ} {B : Matrix m k ℝ} {D : Matrix k k ℝ}
    (hPSD : (Matrix.fromBlocks A B Bᵀ D).PosSemidef) :
    ‖B‖ ^ 2 ≤ @Norm.norm (Matrix k k ℝ)
      (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ) (m := k) (n := k)).toNorm D * A.trace := by
  classical
  have hquad : ∀ (x : m → ℝ) (y : k → ℝ),
      0 ≤ x ⬝ᵥ (A *ᵥ x) + 2 * (x ⬝ᵥ (B *ᵥ y)) + y ⬝ᵥ (D *ᵥ y) := fun x y ↦ by
    rw [← fromBlocks_dotProduct_mulVec]
    simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg (Sum.elim x y)
  have hA_diag : ∀ i : m, 0 ≤ A i i := fun i ↦ by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hquad (Pi.single i 1) 0
  have hD_herm : D.IsHermitian := by
    ext i j; simpa using congrFun (congrFun hPSD.isHermitian.eq (.inr i)) (.inr j)
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hD_herm fun y ↦ by
    simpa using hquad 0 y
  let dNorm : ℝ := @Norm.norm (Matrix k k ℝ)
    (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ) (m := k) (n := k)).toNorm D
  have hd_eq : dNorm = hD_psd.isHermitian.maxEigenvalue :=
    Matrix.PosSemidef.l2_opNorm_eq_maxEigenvalue hD_psd
  have hd_nonneg : 0 ≤ dNorm := hd_eq ▸
    (hD_psd.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hD_psd).trans
      hD_psd.isHermitian.minEigenvalue_le_maxEigenvalue
  have hD_upper : ∀ y : k → ℝ, y ⬝ᵥ (D *ᵥ y) ≤ dNorm * (y ⬝ᵥ y) := fun y ↦ by
    rw [hd_eq]; exact hD_psd.isHermitian.dotProduct_le_maxEigenvalue_mul y
  have hrow_le : ∀ i : m, (∑ j : k, B i j ^ 2) ≤ dNorm * A i i := fun i ↦ by
    let w : k → ℝ := fun j ↦ B i j; let s : ℝ := w ⬝ᵥ w
    have hs_eq : s = ∑ j : k, B i j ^ 2 := by simp [s, w, dotProduct, sq]
    have hs_nn : 0 ≤ s := hs_eq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * A i i - 2 * t * s + dNorm * s := fun t ↦ by
      have hq := hquad (Pi.single i t) (-w)
      have hAx : (Pi.single i t) ⬝ᵥ (A *ᵥ Pi.single i t) = t ^ 2 * A i i := by
        simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]; ring
      have hBx : (Pi.single i t) ⬝ᵥ (B *ᵥ (-w)) = -t * s := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply, s, w]
      have hDy : (-w) ⬝ᵥ (D *ᵥ (-w)) ≤ dNorm * s := by
        simpa [s, Matrix.mulVec_neg] using hD_upper w
      linarith
    rw [← hs_eq]
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0]; exact mul_nonneg hd_nonneg (hA_diag i)
    · rcases eq_or_lt_of_le (hA_diag i) with hA0 | hA_pos
      · have h1 := hpoly ((dNorm * s + 1) / (2 * s))
        rw [← hA0, mul_zero, zero_sub] at h1
        have h2 : 2 * ((dNorm * s + 1) / (2 * s)) * s = dNorm * s + 1 := by field_simp [hs_pos.ne']
        linarith
      · have hmul := mul_le_mul_of_nonneg_left (hpoly (s / A i i)) hA_pos.le
        have h2 : A i i * ((s / A i i) ^ 2 * A i i - 2 * (s / A i i) * s + dNorm * s) =
            -(s ^ 2) + A i i * (dNorm * s) := by field_simp [hA_pos.ne']; ring
        rw [mul_zero, h2] at hmul
        exact le_of_mul_le_mul_right (show s * s ≤ (dNorm * A i i) * s by nlinarith) hs_pos
  have hnorm_sq : ‖B‖ ^ 2 = ∑ i : m, ∑ j : k, B i j ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_comm
  rw [hnorm_sq]; change ∑ i : m, ∑ j : k, B i j ^ 2 ≤ dNorm * ∑ i : m, A i i
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hrow_le i

open scoped Matrix.Norms.Frobenius in
/-- **Block PSD trace–operator norm bound** (`eq:trace-bound`): if
`fromBlocks A B Bᵀ D` is positive semidefinite, then `‖B‖_F ^ 2 ≤ ‖D‖_op * tr(A)`. -/
theorem psd_fromBlocks_l2_opNorm_mul_trace_ge_norm_sq
    {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} {B : Matrix m k ℝ} {D : Matrix k k ℝ}
    (hPSD : (Matrix.fromBlocks A B Bᵀ D).PosSemidef) :
    ‖B‖ ^ 2 ≤ @Norm.norm (Matrix k k ℝ)
      (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ) (m := k) (n := k)).toNorm D * A.trace := by
  rcases isEmpty_or_nonempty m with hm | _
  · have hB0 : B = 0 := by ext i; exact hm.elim i
    simp [hB0]
  · rcases isEmpty_or_nonempty k with hk | _
    · have hB0 : B = 0 := by ext _ j; exact hk.elim j
      have hD0 : D = 0 := by ext i; exact hk.elim i
      have hz : @Norm.norm (Matrix k k ℝ)
          (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ) (m := k) (n := k)).toNorm 0 = 0 :=
        @norm_zero (Matrix k k ℝ)
          (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ) (m := k) (n := k)
            ).toSeminormedAddCommGroup.toSeminormedAddGroup
      rw [hB0, hD0, norm_zero, hz, zero_pow two_ne_zero, zero_mul]
    · exact psd_fromBlocks_aux hPSD

end BlockTraceBound

/-! ### Polar Normal-Cone Projection and Block Distance (`eq:sdp-distance`) -/

section PolarNormalDistance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complementary block compression `P₁ᵀ X P₁` onto the nonzero-eigenvalue subspace
`PosEigIdx Zbar` of `Zbar`. -/
noncomputable def posCompression (Zbar X : Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius (PosEigIdx Zbar) :=
  Matrix.SymmFrobenius.ofIsSymm ((posEigBasisMat Zbar)ᵀ * X.toMatrix * posEigBasisMat Zbar)
    (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        X.transpose_toMatrix, Matrix.mul_assoc])

@[simp] lemma toMatrix_posCompression (Zbar X : Matrix.SymmFrobenius n) :
    (posCompression Zbar X).toMatrix =
      (posEigBasisMat Zbar)ᵀ * X.toMatrix * posEigBasisMat Zbar := rfl

/-- Cross-eigenvalue block `P₁ᵀ X P₂` between `PosEigIdx Zbar` and `ZeroEigIdx Zbar`. -/
noncomputable def posZeroCross (Zbar X : Matrix.SymmFrobenius n) :
    Matrix (PosEigIdx Zbar) (ZeroEigIdx Zbar) ℝ :=
  (posEigBasisMat Zbar)ᵀ * X.toMatrix * zeroEigBasisMat Zbar

lemma posZeroCross_def (Zbar X : Matrix.SymmFrobenius n) :
    posZeroCross Zbar X = (posEigBasisMat Zbar)ᵀ * X.toMatrix * zeroEigBasisMat Zbar := rfl

private noncomputable def fullEigBasisMat (Z : Matrix.SymmFrobenius n) :
    Matrix n (PosEigIdx Z ⊕ ZeroEigIdx Z) ℝ :=
  Matrix.of fun i q ↦ match q with
    | .inl p => posEigBasisMat Z i p
    | .inr p => zeroEigBasisMat Z i p

private lemma fullEigBasisMat_mul_transpose (Z : Matrix.SymmFrobenius n) :
    fullEigBasisMat Z * (fullEigBasisMat Z)ᵀ = 1 := by
  let b := Z.isHermitian_toMatrix.eigenvectorBasis
  let e : n ≃ PosEigIdx Z ⊕ ZeroEigIdx Z :=
    { toFun k :=
        if hk : Z.isHermitian_toMatrix.eigenvalues k = 0 then .inr ⟨k, hk⟩ else .inl ⟨k, hk⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv k := by by_cases hk : Z.isHermitian_toMatrix.eigenvalues k = 0 <;> simp [hk]
      right_inv q := by rcases q with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp [hk] }
  have hzero (x : n) (p : ZeroEigIdx Z) : zeroEigBasisMat Z x p = (b p.1).ofLp x := rfl
  have hpos (x : n) (p : PosEigIdx Z) : posEigBasisMat Z x p = (b p.1).ofLp x := rfl
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ q : PosEigIdx Z ⊕ ZeroEigIdx Z,
      fullEigBasisMat Z i q * (fullEigBasisMat Z)ᵀ q j) =
      ∑ k : n, (b k).ofLp j * (b k).ofLp i := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : Z.isHermitian_toMatrix.eigenvalues k = 0 <;>
      simp [e, hk, fullEigBasisMat, hzero, hpos, mul_comm]
  rw [hsum]
  have hcoord := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i)
    (b.sum_repr' (EuclideanSpace.single j (1 : ℝ)))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply] at hcoord
  refine Eq.trans ?_ hcoord
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.inner_apply]; simp [PiLp.single_apply]

private lemma transpose_fullEigBasisMat_mul_toMatrix_mul (Z X : Matrix.SymmFrobenius n) :
    (fullEigBasisMat Z)ᵀ * X.toMatrix * fullEigBasisMat Z =
      Matrix.fromBlocks (posCompression Z X).toMatrix (posZeroCross Z X)
        (posZeroCross Z X)ᵀ (eigCompressionAdjoint Z X).toMatrix := by
  have htr : (posZeroCross Z X)ᵀ = (zeroEigBasisMat Z)ᵀ * X.toMatrix * posEigBasisMat Z := by
    rw [posZeroCross_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      X.transpose_toMatrix, Matrix.mul_assoc]
  ext q₁ q₂
  rcases q₁ with p₁ | p₁ <;> rcases q₂ with p₂ | p₂
  · simp only [Matrix.fromBlocks_apply₁₁, toMatrix_posCompression, Matrix.mul_apply,
      Matrix.transpose_apply, fullEigBasisMat, Matrix.of_apply]
  · simp only [Matrix.fromBlocks_apply₁₂, posZeroCross_def, Matrix.mul_apply,
      Matrix.transpose_apply, fullEigBasisMat, Matrix.of_apply]
  · rw [Matrix.fromBlocks_apply₂₁, htr]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, fullEigBasisMat, Matrix.of_apply]
  · simp only [Matrix.fromBlocks_apply₂₂, toMatrix_eigCompressionAdjoint, Matrix.mul_apply,
      Matrix.transpose_apply, fullEigBasisMat, Matrix.of_apply]

open scoped Matrix.Norms.Frobenius in
private lemma norm_sq_eq_sum_blocks (Z M : Matrix.SymmFrobenius n) :
    ‖M‖ ^ 2 =
      ‖posCompression Z M‖ ^ 2 + 2 * ‖posZeroCross Z M‖ ^ 2 + ‖eigCompressionAdjoint Z M‖ ^ 2 := by
  set P := fullEigBasisMat Z; set Q := Pᵀ * M.toMatrix * P
  have hPPt : P * Pᵀ = 1 := fullEigBasisMat_mul_transpose Z
  have hQ_tr : (Q * Q).trace = (M.toMatrix * M.toMatrix).trace := by
    calc (Q * Q).trace
        = (Pᵀ * (M.toMatrix * ((P * Pᵀ) * (M.toMatrix * P)))).trace := by
            simp only [Q, Matrix.mul_assoc]
      _ = (Pᵀ * (M.toMatrix * (M.toMatrix * P))).trace := by rw [hPPt, Matrix.one_mul]
      _ = ((M.toMatrix * (M.toMatrix * P)) * Pᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (M.toMatrix * (M.toMatrix * (P * Pᵀ))).trace := by simp only [Matrix.mul_assoc]
      _ = (M.toMatrix * M.toMatrix).trace := by rw [hPPt, Matrix.mul_one]
  have hQ_symm : Q.IsSymm := by
    dsimp only [Q]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      M.transpose_toMatrix, Matrix.mul_assoc]
  have hQ_sq : (Q * Q).trace = ∑ q₁, ∑ q₂, Q q₁ q₂ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    have hq : Q q₂ q₁ = Q q₁ q₂ := congrFun (congrFun hQ_symm q₁) q₂
    rw [hq, sq]
  have hA := Matrix.SymmFrobenius.norm_sq_eq_sum_sq (posCompression Z M)
  have hD := Matrix.SymmFrobenius.norm_sq_eq_sum_sq (eigCompressionAdjoint Z M)
  have hB : ‖posZeroCross Z M‖ ^ 2 = ∑ p₁, ∑ p₂, posZeroCross Z M p₁ p₂ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_comm
  have hBt : (∑ p₁ : ZeroEigIdx Z, ∑ p₂ : PosEigIdx Z, (posZeroCross Z M)ᵀ p₁ p₂ ^ 2) =
      ‖posZeroCross Z M‖ ^ 2 := by rw [hB, Finset.sum_comm]; rfl
  rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, ← hQ_tr, hQ_sq]
  dsimp only [Q, P]; rw [transpose_fullEigBasisMat_mul_toMatrix_mul]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  rw [← hA, ← hB, ← hBt, ← hD]; ring

open scoped Matrix.Norms.Frobenius in
private lemma norm_posCompression_le (Z M : Matrix.SymmFrobenius n) :
    ‖posCompression Z M‖ ≤ ‖M‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h := norm_sq_eq_sum_blocks Z M
    linarith [sq_nonneg ‖posZeroCross Z M‖, sq_nonneg ‖eigCompressionAdjoint Z M‖]

open scoped Matrix.Norms.Frobenius in
private lemma norm_eigCompressionAdjoint_le (Z M : Matrix.SymmFrobenius n) :
    ‖eigCompressionAdjoint Z M‖ ≤ ‖M‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h := norm_sq_eq_sum_blocks Z M
    linarith [sq_nonneg ‖posCompression Z M‖, sq_nonneg ‖posZeroCross Z M‖]

private lemma inner_eigCompressionMap_eq_inner_adjoint (Z : Matrix.SymmFrobenius n)
    (B : Matrix.SymmFrobenius (ZeroEigIdx Z)) (A : Matrix.SymmFrobenius n) :
    inner ℝ (eigCompressionMap Z B) A = inner ℝ B (eigCompressionAdjoint Z A) := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul,
    toMatrix_eigCompressionMap, toMatrix_eigCompressionAdjoint]
  simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm (zeroEigBasisMat Z) _]
  simp only [Matrix.mul_assoc]

private lemma posCompression_sub (Z X Y : Matrix.SymmFrobenius n) :
    posCompression Z (X - Y) = posCompression Z X - posCompression Z Y :=
  Matrix.SymmFrobenius.toMatrix_injective <| by simp [map_sub, Matrix.mul_sub, Matrix.sub_mul]

private lemma posZeroCross_sub (Z X Y : Matrix.SymmFrobenius n) :
    posZeroCross Z (X - Y) = posZeroCross Z X - posZeroCross Z Y := by
  simp [posZeroCross_def, map_sub, Matrix.mul_sub, Matrix.sub_mul]

private lemma posCompression_eigCompressionMap (Z : Matrix.SymmFrobenius n)
    (B : Matrix.SymmFrobenius (ZeroEigIdx Z)) :
    posCompression Z (eigCompressionMap Z B) = 0 :=
  Matrix.SymmFrobenius.toMatrix_injective <| by
    rw [toMatrix_posCompression, toMatrix_eigCompressionMap, map_zero]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (posEigBasisMat Z)ᵀ (zeroEigBasisMat Z),
      transpose_posEigBasisMat_mul_zero, Matrix.zero_mul]

private lemma posZeroCross_eigCompressionMap (Z : Matrix.SymmFrobenius n)
    (B : Matrix.SymmFrobenius (ZeroEigIdx Z)) :
    posZeroCross Z (eigCompressionMap Z B) = 0 := by
  rw [posZeroCross_def, toMatrix_eigCompressionMap]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (posEigBasisMat Z)ᵀ (zeroEigBasisMat Z),
    transpose_posEigBasisMat_mul_zero, Matrix.zero_mul]

/-- Nearest-point distance formula (`eq:sdp-distance`): for `Zbar, X ∈ S^n_+`,
`Y = Φ(Φ*(X))` minimizes `dist X Y` over `N_{(S^n_+)°}(-Zbar)`. -/
theorem infDist_convexNormalCone_polar_psdCone_eq_norm_sub
    {Zbar X : Matrix.SymmFrobenius n}
    (hZ : Zbar ∈ ProperCone.psdCone n) (hX : X ∈ ProperCone.psdCone n) :
    Metric.infDist X
        (VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Zbar)) =
      ‖X - eigCompressionMap Zbar (eigCompressionAdjoint Zbar X)‖ := by
  set N := VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Zbar)
  set Y := eigCompressionMap Zbar (eigCompressionAdjoint Zbar X)
  have hAdj_psd : eigCompressionAdjoint Zbar X ∈ ProperCone.psdCone (ZeroEigIdx Zbar) := by
    rw [ProperCone.mem_psdCone_iff, toMatrix_eigCompressionAdjoint]
    have hmul := (ProperCone.mem_psdCone_iff.mp hX).mul_mul_conjTranspose_same
      (zeroEigBasisMat Zbar)ᵀ
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hmul
  have hY_mem : Y ∈ N := by
    dsimp only [N]; rw [← image_eigCompressionMap_psdCone_eq hZ]
    exact ⟨eigCompressionAdjoint Zbar X, hAdj_psd, rfl⟩
  refine le_antisymm ?_ ((Metric.le_infDist ⟨Y, hY_mem⟩).mpr fun V hV ↦ ?_)
  · rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hY_mem
  · dsimp only [N] at hV; rw [← image_eigCompressionMap_psdCone_eq hZ] at hV
    obtain ⟨B, _, rfl⟩ := hV
    have hdiff : eigCompressionMap Zbar B - Y =
        eigCompressionMap Zbar (B - eigCompressionAdjoint Zbar X) := by simp [Y, map_sub]
    have horth : inner ℝ (X - Y) (eigCompressionMap Zbar B - Y) = 0 := by
      rw [hdiff, real_inner_comm, inner_eigCompressionMap_eq_inner_adjoint]
      have h0 : eigCompressionAdjoint Zbar (X - Y) = 0 := by
        simp [Y, map_sub, eigCompressionAdjoint_comp_eigCompressionMap]
      rw [h0, inner_zero_right]
    have hsq : ‖X - Y‖ ^ 2 ≤ ‖X - eigCompressionMap Zbar B‖ ^ 2 := by
      have hsplit : X - eigCompressionMap Zbar B = (X - Y) - (eigCompressionMap Zbar B - Y) := by
        abel
      conv_rhs => rw [hsplit, norm_sub_sq_real, horth, mul_zero, sub_zero]
      linarith [sq_nonneg ‖eigCompressionMap Zbar B - Y‖]
    rw [dist_eq_norm]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

open scoped Matrix.Norms.Frobenius in
/-- Exact block formula for `dist^2(X, N_{(S^n_+)°}(-Zbar))` (`eq:sdp-distance`). -/
theorem infDist_convexNormalCone_polar_psdCone_sq_eq
    {Zbar X : Matrix.SymmFrobenius n}
    (hZ : Zbar ∈ ProperCone.psdCone n) (hX : X ∈ ProperCone.psdCone n) :
    Metric.infDist X
        (VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Zbar)) ^ 2 =
      ‖posCompression Zbar X‖ ^ 2 + 2 * ‖posZeroCross Zbar X‖ ^ 2 := by
  rw [infDist_convexNormalCone_polar_psdCone_eq_norm_sub hZ hX]
  set Y := eigCompressionMap Zbar (eigCompressionAdjoint Zbar X)
  have hsq := norm_sq_eq_sum_blocks Zbar (X - Y)
  have hpos : posCompression Zbar (X - Y) = posCompression Zbar X := by
    rw [posCompression_sub]; dsimp only [Y]; rw [posCompression_eigCompressionMap, sub_zero]
  have hcross : posZeroCross Zbar (X - Y) = posZeroCross Zbar X := by
    rw [posZeroCross_sub]; dsimp only [Y]; rw [posZeroCross_eigCompressionMap, sub_zero]
  have hadj : eigCompressionAdjoint Zbar (X - Y) = 0 := by
    simp [Y, map_sub, eigCompressionAdjoint_comp_eigCompressionMap]
  rw [hpos, hcross, hadj, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
  exact hsq

end PolarNormalDistance

/-! ### Indicator Quadratic Growth on `S^n_+` (`lemma:GQ-indicator`) -/

section IndicatorQuadraticGrowth

open scoped Matrix.Norms.Frobenius in
private lemma norm_toMatrix_frobenius_eq {n : Type*} [Fintype n] (A : Matrix.SymmFrobenius n) :
    ‖A.toMatrix‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, A.transpose_toMatrix,
    Matrix.SymmFrobenius.norm_sq_eq_trace_sq]

private lemma toMatrix_eq_posEigBasisMat_mul {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix.SymmFrobenius n) :
    Z.toMatrix = posEigBasisMat Z * (posCompression Z Z).toMatrix * (posEigBasisMat Z)ᵀ := by
  have hPZ : Z.toMatrix * zeroEigBasisMat Z = 0 := by
    ext i p; exact congrFun (mulVec_zeroEigBasisMat Z p) i
  have hPtZ : (zeroEigBasisMat Z)ᵀ * Z.toMatrix = 0 := by
    have ht := congrArg Matrix.transpose hPZ
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, Z.transpose_toMatrix] at ht
  have hcross : posZeroCross Z Z = 0 := by
    rw [posZeroCross_def, Matrix.mul_assoc, hPZ, Matrix.mul_zero]
  have hadj : (eigCompressionAdjoint Z Z).toMatrix = 0 := by
    rw [toMatrix_eigCompressionAdjoint, hPtZ, Matrix.zero_mul]
  have hblock := transpose_fullEigBasisMat_mul_toMatrix_mul Z Z
  rw [hcross, Matrix.transpose_zero, hadj] at hblock
  have hid : fullEigBasisMat Z * ((fullEigBasisMat Z)ᵀ * Z.toMatrix * fullEigBasisMat Z) *
      (fullEigBasisMat Z)ᵀ = Z.toMatrix := by
    calc _ = (fullEigBasisMat Z * (fullEigBasisMat Z)ᵀ) * Z.toMatrix *
          (fullEigBasisMat Z * (fullEigBasisMat Z)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Z.toMatrix := by rw [fullEigBasisMat_mul_transpose Z, Matrix.one_mul, Matrix.mul_one]
  nth_rw 1 [← hid]; rw [hblock]; ext i j
  simp only [fullEigBasisMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fintype.sum_sum_type, Matrix.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Finset.sum_mul]

private lemma toMatrix_posCompression_self {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix.SymmFrobenius n) :
    (posCompression Z Z).toMatrix =
      Matrix.diagonal (fun p : PosEigIdx Z ↦ Z.isHermitian_toMatrix.eigenvalues p.1) := by
  rw [toMatrix_posCompression]
  have hZP : Z.toMatrix * posEigBasisMat Z =
      posEigBasisMat Z *
        Matrix.diagonal (fun p : PosEigIdx Z ↦ Z.isHermitian_toMatrix.eigenvalues p.1) := by
    ext i q; rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using
      congrFun (mulVec_posEigBasisMat Z q) i
  rw [Matrix.mul_assoc, hZP, ← Matrix.mul_assoc, transpose_posEigBasisMat_mul, Matrix.one_mul]

open scoped Matrix.Norms.Frobenius in
/-- **Quadratic growth of linear complementarity on `S^n_+`** (`lemma:GQ-indicator`):
for `Xbar, Zbar ∈ S^n_+` with `⟪Xbar, Zbar⟫ = 0` and `μ > 0`, there exists `κ > 0` such that
`κ * dist^2(X, N_{(S^n_+)°}(-Zbar)) ≤ ⟪Zbar, X⟫` for all `X ∈ S^n_+ ∩ B(Xbar, μ)`. -/
theorem inner_pos_quadratic_growth_normalCone {n : Type*} [Fintype n]
    {Xbar Zbar : Matrix.SymmFrobenius n}
    (hXbar : Xbar ∈ ProperCone.psdCone n) (hZbar : Zbar ∈ ProperCone.psdCone n)
    (hXZ : inner ℝ Xbar Zbar = 0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ κ > 0, ∀ X ∈ (ProperCone.psdCone n : Set _) ∩ Metric.closedBall Xbar μ,
      κ * Metric.infDist X
        (VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Zbar)) ^ 2 ≤
        inner ℝ Zbar X := by
  classical
  rcases eq_or_ne Zbar 0 with rfl | hZne
  · refine ⟨1, zero_lt_one, fun X ⟨hX, _⟩ ↦ ?_⟩
    rw [convexNormalCone_polar_psdCone_eq hZbar]
    have hset : {X' : Matrix.SymmFrobenius n |
        X' ∈ ProperCone.psdCone n ∧ inner ℝ X' 0 = 0} = (ProperCone.psdCone n : Set _) := by
      ext X'; simp
    rw [hset, Metric.infDist_zero_of_mem hX]; simp
  · have hn1 : Nonempty (PosEigIdx Zbar) := by
      by_contra hEmp; rw [not_nonempty_iff] at hEmp
      have hev0 : Zbar.isHermitian_toMatrix.eigenvalues = 0 := by
        ext i; by_contra hi; exact hEmp.elim ⟨i, hi⟩
      exact hZne (Matrix.SymmFrobenius.toMatrix_eq_zero_iff.mp
        (Zbar.isHermitian_toMatrix.eigenvalues_eq_zero_iff.mp hev0))
    let d : PosEigIdx Zbar → ℝ := fun p ↦ Zbar.isHermitian_toMatrix.eigenvalues p.1
    have hd_pos : ∀ p : PosEigIdx Zbar, 0 < d p := fun p ↦
      lt_of_le_of_ne ((Zbar.isHermitian_toMatrix.posSemidef_iff_eigenvalues_nonneg.mp hZbar) p.1)
        (Ne.symm p.2)
    have hΛ1_pd : (posCompression Zbar Zbar).toMatrix.PosDef := by
      rw [toMatrix_posCompression_self]; exact Matrix.PosDef.diagonal hd_pos
    let lamMin : ℝ := (posCompression Zbar Zbar).isHermitian_toMatrix.minEigenvalue
    have hden_pos : 0 < 3 * μ + 2 * ‖Xbar‖ := by positivity
    let κ : ℝ := lamMin / (3 * μ + 2 * ‖Xbar‖)
    have hκ_pos : 0 < κ := div_pos hΛ1_pd.minEigenvalue_pos hden_pos
    have hXbar_mul : Xbar.toMatrix * Zbar.toMatrix = 0 :=
      (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hXbar hZbar).mp hXZ
    have hXbar_pos : posCompression Zbar Xbar = 0 := by
      apply Matrix.SymmFrobenius.toMatrix_injective
      rw [toMatrix_posCompression, map_zero]
      have hXP1 : Xbar.toMatrix * posEigBasisMat Zbar = 0 := by
        ext i p
        have hv := Zbar.isHermitian_toMatrix.mulVec_eigenvectorBasis p.1
        have h1 : Xbar.toMatrix *ᵥ
            (Zbar.toMatrix *ᵥ (Zbar.isHermitian_toMatrix.eigenvectorBasis p.1).ofLp) = 0 := by
          rw [Matrix.mulVec_mulVec, hXbar_mul, Matrix.zero_mulVec]
        rw [hv, Matrix.mulVec_smul, smul_eq_zero] at h1; exact congrFun (h1.resolve_left p.2) i
      rw [Matrix.mul_assoc, hXP1, Matrix.mul_zero]
    refine ⟨κ, hκ_pos, fun X ⟨hX, hball⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have hA_norm_le : ‖posCompression Zbar X‖ ≤ μ := by
      rw [show posCompression Zbar X = posCompression Zbar (X - Xbar) by
        rw [posCompression_sub, hXbar_pos, sub_zero]]
      exact (norm_posCompression_le Zbar (X - Xbar)).trans hball
    have hA_psd : posCompression Zbar X ∈ ProperCone.psdCone (PosEigIdx Zbar) := by
      rw [ProperCone.mem_psdCone_iff, toMatrix_posCompression]
      have hmul := (ProperCone.mem_psdCone_iff.mp hX).mul_mul_conjTranspose_same
        (posEigBasisMat Zbar)ᵀ
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose] using hmul
    have hA_sq_le : ‖posCompression Zbar X‖ ^ 2 ≤ μ * (posCompression Zbar X).toMatrix.trace := by
      have h1 :=
        Matrix.frobeniusNorm_sq_le_l2_opNorm_mul_nuclearNorm (posCompression Zbar X).toMatrix
      have h2 : @Norm.norm (Matrix (PosEigIdx Zbar) (PosEigIdx Zbar) ℝ)
          (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ)).toNorm (posCompression Zbar X).toMatrix ≤
          μ := (Matrix.l2_opNorm_le_frobeniusNorm _).trans <| by
        rw [norm_toMatrix_frobenius_eq]; exact hA_norm_le
      rw [norm_toMatrix_frobenius_eq, Matrix.nuclearNorm_of_posSemidef hA_psd] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (trace_nonneg_of_mem_psdCone hA_psd))
    have hB_sq_le :
        ‖posZeroCross Zbar X‖ ^ 2 ≤ (μ + ‖Xbar‖) * (posCompression Zbar X).toMatrix.trace := by
      have hblock_psd : (Matrix.fromBlocks (posCompression Zbar X).toMatrix (posZeroCross Zbar X)
          (posZeroCross Zbar X)ᵀ (eigCompressionAdjoint Zbar X).toMatrix).PosSemidef := by
        rw [← transpose_fullEigBasisMat_mul_toMatrix_mul]
        have hmul := (ProperCone.mem_psdCone_iff.mp hX).mul_mul_conjTranspose_same
          (fullEigBasisMat Zbar)ᵀ
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
          hmul
      have hD_norm : @Norm.norm (Matrix (ZeroEigIdx Zbar) (ZeroEigIdx Zbar) ℝ)
          (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ)).toNorm
          (eigCompressionAdjoint Zbar X).toMatrix ≤ μ + ‖Xbar‖ := by
        have h1 := (Matrix.l2_opNorm_le_frobeniusNorm
          (eigCompressionAdjoint Zbar X).toMatrix).trans_eq (norm_toMatrix_frobenius_eq _)
        have hsplit : eigCompressionAdjoint Zbar X =
            eigCompressionAdjoint Zbar (X - Xbar) + eigCompressionAdjoint Zbar Xbar := by
          rw [← map_add, sub_add_cancel]
        have h2 : ‖eigCompressionAdjoint Zbar X‖ ≤ μ + ‖Xbar‖ :=
          (hsplit ▸ norm_add_le _ _).trans
            ((add_le_add (norm_eigCompressionAdjoint_le _ _)
              (norm_eigCompressionAdjoint_le _ _)).trans (add_le_add hball le_rfl))
        exact h1.trans h2
      exact (psd_fromBlocks_l2_opNorm_mul_trace_ge_norm_sq hblock_psd).trans
        (mul_le_mul_of_nonneg_right hD_norm (trace_nonneg_of_mem_psdCone hA_psd))
    have hinner_eq : inner ℝ Zbar X =
        inner ℝ (posCompression Zbar Zbar) (posCompression Zbar X) := by
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul]
      conv_lhs => rw [toMatrix_eq_posEigBasisMat_mul Zbar]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (posEigBasisMat Zbar)]
      simp only [toMatrix_posCompression, Matrix.mul_assoc]
    have hinner_lb : lamMin * (posCompression Zbar X).toMatrix.trace ≤ inner ℝ Zbar X := by
      rw [hinner_eq, Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_posCompression_self]
      simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      simp only [Matrix.diagonal_mul]
      have hlam_p : lamMin ≤ d p := by
        have hmin := (posCompression Zbar Zbar).isHermitian_toMatrix.minEigenvalue_mul_dotProduct_le
          (Pi.single p (1 : ℝ))
        have hd1 : (Pi.single p (1 : ℝ) ⬝ᵥ Pi.single p (1 : ℝ)) = 1 := by
          simp [dotProduct, Pi.single_apply]
        have hd2 : (Pi.single p (1 : ℝ) ⬝ᵥ
            (posCompression Zbar Zbar).toMatrix *ᵥ Pi.single p (1 : ℝ)) = d p := by
          rw [toMatrix_posCompression_self]
          simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, d]
        rwa [hd1, mul_one, hd2] at hmin
      have hApp_nn : 0 ≤ (posCompression Zbar X).toMatrix p p := by
        simpa [dotProduct, Matrix.mulVec_single, star_trivial, Pi.single_apply] using
          (ProperCone.mem_psdCone_iff.mp hA_psd).dotProduct_mulVec_nonneg (Pi.single p (1 : ℝ))
      exact mul_le_mul_of_nonneg_right hlam_p hApp_nn
    have hdist_sq := infDist_convexNormalCone_polar_psdCone_sq_eq hZbar hX
    have hsum_bd : ‖posCompression Zbar X‖ ^ 2 + 2 * ‖posZeroCross Zbar X‖ ^ 2 ≤
        (3 * μ + 2 * ‖Xbar‖) * (posCompression Zbar X).toMatrix.trace := by linarith
    have hκ_eq : κ * (3 * μ + 2 * ‖Xbar‖) = lamMin := div_mul_cancel₀ _ hden_pos.ne'
    calc κ * Metric.infDist X (VariationalAnalysis.convexNormalCone
            ((ProperCone.psdCone n).polar : Set _) (-Zbar)) ^ 2
        = κ * (‖posCompression Zbar X‖ ^ 2 + 2 * ‖posZeroCross Zbar X‖ ^ 2) := by rw [hdist_sq]
      _ ≤ κ * ((3 * μ + 2 * ‖Xbar‖) * (posCompression Zbar X).toMatrix.trace) :=
            mul_le_mul_of_nonneg_left hsum_bd hκ_pos.le
      _ = lamMin * (posCompression Zbar X).toMatrix.trace := by rw [← mul_assoc, hκ_eq]
      _ ≤ inner ℝ Zbar X := hinner_lb

end IndicatorQuadraticGrowth

/-! ### Unified Growth Property for Indicator and Exact Penalty (`lemma:general-growth-g(x)`) -/

section GeneralConeGrowth

private lemma inner_pos_sub_proj_le_trace_mul_nonnegNegMaxEig {n : Type*} [Fintype n]
    {Z : Matrix.SymmFrobenius n} (hZ : Z ∈ ProperCone.psdCone n) (X : Matrix.SymmFrobenius n) :
    inner ℝ Z ((ProperCone.psdCone n).proj X - X) ≤ Z.toMatrix.trace * nonnegNegMaxEig X := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · have hZ0 : Z = 0 := Subsingleton.elim Z 0; simp [hZ0]
  · have hop_le : (-X.negPart).isHermitian_toMatrix.maxEigenvalue ≤ nonnegNegMaxEig X := by
      let hH := (-X.negPart).isHermitian_toMatrix
      set μ₀ : ℝ := hH.maxEigenvalue
      rcases le_or_gt μ₀ 0 with hle | hpos
      · exact hle.trans (nonnegNegMaxEig_nonneg X)
      · obtain ⟨i₀, hi₀⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
        let v : EuclideanSpace ℝ n := hH.eigenvectorBasis i₀
        have hv_eig : (-X.negPart).toMatrix *ᵥ v.ofLp = μ₀ • v.ofLp := by
          have h := hH.mulVec_eigenvectorBasis i₀
          change (-X.negPart).toMatrix *ᵥ v.ofLp = hH.eigenvalues i₀ • v.ofLp at h; rwa [hi₀] at h
        have hpos_v : X.posPart.toMatrix *ᵥ v.ofLp = 0 := by
          have hmul : X.posPart.toMatrix * (-X.negPart).toMatrix = 0 := by
            rw [map_neg, Matrix.mul_neg, X.toMatrix_posPart_mul_toMatrix_negPart, neg_zero]
          have h1 : X.posPart.toMatrix *ᵥ ((-X.negPart).toMatrix *ᵥ v.ofLp) = 0 := by
            rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
          rw [hv_eig, Matrix.mulVec_smul, smul_eq_zero] at h1; exact h1.resolve_left hpos.ne'
        have hneg_v : (-X).toMatrix *ᵥ v.ofLp = μ₀ • v.ofLp := by
          have hsplit : (-X).toMatrix = -X.posPart.toMatrix + (-X.negPart).toMatrix := by
            calc (-X).toMatrix = (-X.posPart + -X.negPart).toMatrix := by
                  rw [← neg_add, X.posPart_add_negPart]
              _ = -X.posPart.toMatrix + (-X.negPart).toMatrix := by rw [map_add, map_neg]
          rw [hsplit, Matrix.add_mulVec, Matrix.neg_mulVec, hpos_v, neg_zero, zero_add, hv_eig]
        have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
          have hnorm := real_inner_self_eq_norm_sq v
          rwa [hH.eigenvectorBasis.norm_eq_one i₀, one_pow,
            EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hnorm
        have hray : μ₀ ≤ (-X).isHermitian_toMatrix.maxEigenvalue := by
          have h1 := (-X).isHermitian_toMatrix.dotProduct_le_maxEigenvalue_mul v.ofLp
          simp only [hneg_v, dotProduct_smul, smul_eq_mul, hv_dot, mul_one] at h1; exact h1
        exact hray.trans
          (by simp only [nonnegNegMaxEig_def, hn, ↓reduceDIte]; exact le_max_right _ _)
    have hdiff_psd :
        (nonnegNegMaxEig X • (1 : Matrix n n ℝ) - (-X.negPart).toMatrix).PosSemidef := by
      have hherm :
          (nonnegNegMaxEig X • (1 : Matrix n n ℝ) - (-X.negPart).toMatrix).IsHermitian :=
        ((Matrix.isHermitian_one (n := n) (α := ℝ)).smul
          (isSelfAdjoint_iff.mpr rfl)).sub (-X.negPart).isHermitian_toMatrix
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun u ↦ ?_
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have h1 := ((-X.negPart).isHermitian_toMatrix.dotProduct_le_maxEigenvalue_mul u).trans
        (mul_le_mul_of_nonneg_right hop_le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)))
      linarith
    have htr_nn := hdiff_psd.trace_mul_nonneg hZ
    have hproj_sub : (ProperCone.psdCone n).proj X - X = -X.negPart := by
      rw [ProperCone.psdCone_proj_eq_posPart, sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq,
        X.posPart_add_negPart]
    rw [hproj_sub, Matrix.SymmFrobenius.inner_eq_trace_mul]
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm] at htr_nn
    linarith

open scoped Matrix.Norms.Frobenius in
private lemma nonnegNegMaxEig_le_of_mem_closedBall {n : Type*} [Fintype n] [Nonempty n]
    {Xbar X : Matrix.SymmFrobenius n} {μ : ℝ} (hXbar : Xbar ∈ ProperCone.psdCone n)
    (hX : X ∈ Metric.closedBall Xbar μ) (hμ : 0 < μ) :
    nonnegNegMaxEig X ≤ μ := by
  classical
  have hneg : (-X).isHermitian_toMatrix.maxEigenvalue = -X.isHermitian_toMatrix.minEigenvalue := by
    simpa using X.isHermitian_toMatrix.maxEigenvalue_neg
  simp only [nonnegNegMaxEig_def, ‹Nonempty n›, ↓reduceDIte, hneg]
  refine max_le hμ.le ?_
  have hbar_nn : 0 ≤ Xbar.isHermitian_toMatrix.minEigenvalue :=
    Xbar.isHermitian_toMatrix.posSemidef_iff_minEigenvalue_nonneg.mp hXbar
  have hweyl := X.isHermitian_toMatrix.abs_minEigenvalue_sub_le_l2_opNorm Xbar.isHermitian_toMatrix
  have hop_le : @Norm.norm (Matrix n n ℝ) (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ)).toNorm
      (X.toMatrix - Xbar.toMatrix) ≤ μ := (Matrix.l2_opNorm_le_frobeniusNorm _).trans <| by
    rw [← map_sub, norm_toMatrix_frobenius_eq]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hX
  have habs := abs_le.mp (hweyl.trans hop_le)
  linarith

private lemma infDist_le_dist_add_infDist {α : Type*} [PseudoMetricSpace α]
    {s : Set α} (hs : s.Nonempty) (x y : α) :
    Metric.infDist x s ≤ dist x y + Metric.infDist y s := by
  have h : Metric.infDist x s - dist x y ≤ Metric.infDist y s :=
    (Metric.le_infDist hs).mpr fun z hz ↦
      sub_le_iff_le_add'.mpr ((Metric.infDist_le_dist_of_mem hz).trans (dist_triangle x y z))
  linarith

/-- **Cone growth for the PSD indicator** (`lemma:general-growth-g(x)` for `l = δ_{S^n_+}`):
`(∂δ_{S^n_+})⁻¹(-Zbar) = N_{(S^n_+)°}(-Zbar)` and quadratic growth holds on every bounded
ball `B(Xbar, μ)` (both in real form on `S^n_+ ∩ B(Xbar, μ)` and in `EReal` form on `B(Xbar, μ)`).
-/
theorem cone_general_growth_indicator {n : Type*} [Fintype n]
    {Xbar Zbar : Matrix.SymmFrobenius n}
    (hXbar : Xbar ∈ ProperCone.psdCone n) (hZbar : Zbar ∈ ProperCone.psdCone n)
    (hXZ : inner ℝ Xbar Zbar = 0) :
    let l : Matrix.SymmFrobenius n → EReal :=
      MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)
    {X' : Matrix.SymmFrobenius n |
        -Zbar ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n)) l X'} =
      VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Zbar) ∧
      ∀ {μ : ℝ}, 0 < μ →
        ∃ κ > 0,
          (∀ X ∈ (ProperCone.psdCone n : Set _) ∩ Metric.closedBall Xbar μ,
            inner ℝ (-Zbar) (X - Xbar) +
              κ * Metric.infDist X
                {X' : Matrix.SymmFrobenius n |
                  -Zbar ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n)) l X'} ^ 2 ≤ 0) ∧
          (∀ X ∈ Metric.closedBall Xbar μ,
            l Xbar + (inner ℝ (-Zbar) (X - Xbar) : EReal) +
              ((κ * Metric.infDist X
                {X' : Matrix.SymmFrobenius n |
                  -Zbar ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n)) l X'} ^ 2 :
                  ℝ) : EReal) ≤ l X) := by
  intro l
  have hZX : inner ℝ Zbar Xbar = 0 := by rwa [real_inner_comm]
  have hpre : {X' : Matrix.SymmFrobenius n |
      -Zbar ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n)) l X'} =
      VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Zbar) := by
    rw [MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
      convexNormalCone_polar_psdCone_eq hZbar]
    ext X'; exact neg_mem_convexNormalCone_psdCone_iff hZbar
  refine ⟨hpre, fun {μ} hμ ↦ ?_⟩
  obtain ⟨κ, hκ, hgrowth⟩ := inner_pos_quadratic_growth_normalCone hXbar hZbar hXZ hμ
  have hinner : ∀ X, inner ℝ (-Zbar) (X - Xbar) = -inner ℝ Zbar X := fun X ↦ by
    rw [inner_neg_left, inner_sub_right, hZX, sub_zero]
  refine ⟨κ, hκ, fun X hX ↦ by rw [hpre, hinner]; linarith [hgrowth X hX], fun X hX ↦ ?_⟩
  by_cases hXK : X ∈ ProperCone.psdCone n
  · dsimp only [l]
    rw [MonotoneOperator.indicatorEReal_of_mem hXbar, MonotoneOperator.indicatorEReal_of_mem hXK,
      zero_add, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, hpre, hinner]
    linarith [hgrowth X ⟨hXK, hX⟩]
  · dsimp only [l]; rw [MonotoneOperator.indicatorEReal_of_notMem hXK]; exact le_top

/-- **Cone growth for the exact penalty function** (`lemma:general-growth-g(x)` for
`l(X) = ρ max(0, λ_max(-X))`, Appendix C.2): for `Xbar, Zbar ∈ S^n_+` with `⟪Xbar, Zbar⟫ = 0` and
`ρ > tr(Zbar)`, `(∂l)⁻¹(-Zbar) = N_{(S^n_+)°}(-Zbar)` and quadratic growth holds on every closed
ball `B(Xbar, μ)`. -/
theorem cone_general_growth_exactPenalty {n : Type*} [Fintype n]
    {Xbar Zbar : Matrix.SymmFrobenius n} {ρ : ℝ}
    (hXbar : Xbar ∈ ProperCone.psdCone n) (hZbar : Zbar ∈ ProperCone.psdCone n)
    (hXZ : inner ℝ Xbar Zbar = 0) (hρ : Zbar.toMatrix.trace < ρ) :
    let l : Matrix.SymmFrobenius n → EReal := fun Y ↦ (exactPenalty ρ Y : EReal)
    {X' : Matrix.SymmFrobenius n |
        -Zbar ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n)) l X'} =
      VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Zbar) ∧
      ∀ {μ : ℝ}, 0 < μ →
        ∃ κ > 0, ∀ X ∈ Metric.closedBall Xbar μ,
          exactPenalty ρ Xbar + inner ℝ (-Zbar) (X - Xbar) +
            κ * Metric.infDist X
              {X' : Matrix.SymmFrobenius n |
                -Zbar ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n)) l X'} ^ 2 ≤
            exactPenalty ρ X := by
  intro l
  have hZX : inner ℝ Zbar Xbar = 0 := by rwa [real_inner_comm]
  have hpre_all := preimage_subdifferential_exactPenalty_eq hZbar hρ
  have hpre : {X' : Matrix.SymmFrobenius n |
      -Zbar ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n)) l X'} =
      VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Zbar) :=
    hpre_all.1.trans hpre_all.2
  refine ⟨hpre, fun {μ} hμ ↦ ?_⟩
  rw [hpre]
  set N := VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Zbar)
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨1, zero_lt_one, fun X _ ↦ ?_⟩
    have hX0 : X = 0 := Subsingleton.elim X 0
    have hXbar0 : Xbar = 0 := Subsingleton.elim Xbar 0
    have hZbar0 : Zbar = 0 := Subsingleton.elim Zbar 0
    subst hX0 hXbar0 hZbar0
    have h0_mem : (0 : Matrix.SymmFrobenius n) ∈ N := by
      dsimp only [N]; rw [convexNormalCone_polar_psdCone_eq hZbar]; exact ⟨hXbar, by simp⟩
    rw [Metric.infDist_zero_of_mem h0_mem]; simp [exactPenalty_def]
  · have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hXbar_pen : exactPenalty ρ Xbar = 0 := exactPenalty_of_mem_psdCone ρ hXbar
    have hN_ne : N.Nonempty := by
      dsimp only [N]; rw [convexNormalCone_polar_psdCone_eq hZbar]; exact ⟨Xbar, hXbar, hXZ⟩
    have hproj_sq : ∀ X ∈ Metric.closedBall Xbar μ,
        ‖X - (ProperCone.psdCone n).proj X‖ ^ 2 ≤
          (Fintype.card n : ℝ) * μ * nonnegNegMaxEig X := fun X hX ↦
      (norm_sub_psdCone_proj_sq_le X).trans <| by
        rw [mul_assoc, sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (nonnegNegMaxEig_le_of_mem_closedBall hXbar hX hμ) (nonnegNegMaxEig_nonneg X))
          (Nat.cast_nonneg _)
    rcases eq_or_ne Zbar 0 with rfl | hZne
    · have hρ_pos : 0 < ρ := by simpa using hρ
      let κ : ℝ := ρ / ((Fintype.card n : ℝ) * μ)
      refine ⟨κ, div_pos hρ_pos (mul_pos hn_pos hμ), fun X hX ↦ ?_⟩
      have hN_eq : N = (ProperCone.psdCone n : Set _) := by
        dsimp only [N]; rw [convexNormalCone_polar_psdCone_eq hZbar]; ext X'; simp
      have hdist_le : Metric.infDist X N ≤ ‖X - (ProperCone.psdCone n).proj X‖ := by
        rw [hN_eq, ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem ((ProperCone.psdCone n).proj_mem X)
      have hsq := (pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2).trans (hproj_sq X hX)
      have hmul := mul_le_mul_of_nonneg_left hsq (div_pos hρ_pos (mul_pos hn_pos hμ)).le
      have hκ_eq : κ * ((Fintype.card n : ℝ) * μ) = ρ := div_mul_cancel₀ _ (mul_pos hn_pos hμ).ne'
      rw [hXbar_pen, zero_add, neg_zero, inner_zero_left, zero_add, exactPenalty_def]
      exact hmul.trans_eq (by rw [← mul_assoc, hκ_eq])
    · obtain ⟨κ', hκ'_pos, hgrowth⟩ :=
        inner_pos_quadratic_growth_normalCone hXbar hZbar hXZ hμ
      let δ : ℝ := ρ - Zbar.toMatrix.trace
      have hδ_pos : 0 < δ := sub_pos.mpr hρ
      let κ : ℝ := min (δ / (2 * (Fintype.card n : ℝ) * μ)) (κ' / 2)
      have hκ_pos : 0 < κ := lt_min (div_pos hδ_pos (by positivity)) (half_pos hκ'_pos)
      refine ⟨κ, hκ_pos, fun X hX ↦ ?_⟩
      set PX := (ProperCone.psdCone n).proj X
      have hPX_mem : PX ∈ ProperCone.psdCone n := (ProperCone.psdCone n).proj_mem X
      have hPX_ball : PX ∈ Metric.closedBall Xbar μ := by
        rw [Metric.mem_closedBall, ← ProperCone.proj_of_mem hXbar]
        exact ((ProperCone.psdCone n).lipschitzWith_one_proj.dist_le_mul X Xbar).trans <| by
          simpa [Metric.mem_closedBall] using hX
      have hR1 : inner ℝ (-Zbar) (X - Xbar) ≤
          Zbar.toMatrix.trace * nonnegNegMaxEig X - inner ℝ Zbar PX := by
        have hid : inner ℝ (-Zbar) (X - Xbar) = inner ℝ Zbar (PX - X) - inner ℝ Zbar PX := by
          rw [inner_neg_left, inner_sub_right, hZX, sub_zero, inner_sub_right]; ring
        exact hid ▸ sub_le_sub_right (inner_pos_sub_proj_le_trace_mul_nonnegNegMaxEig hZbar X) _
      have htri : Metric.infDist X N ≤ ‖X - PX‖ + Metric.infDist PX N := by
        simpa only [dist_eq_norm] using infDist_le_dist_add_infDist hN_ne X PX
      have hsq_tri : Metric.infDist X N ^ 2 ≤ 2 * ‖X - PX‖ ^ 2 + 2 * Metric.infDist PX N ^ 2 := by
        have hpow := pow_le_pow_left₀ Metric.infDist_nonneg htri 2
        nlinarith [sq_nonneg (‖X - PX‖ - Metric.infDist PX N)]
      have hκ_proj : κ * (2 * ‖X - PX‖ ^ 2) ≤ δ * nonnegNegMaxEig X := by
        have hden : 0 < 2 * (Fintype.card n : ℝ) * μ := by positivity
        have h1 : κ * (2 * (Fintype.card n : ℝ) * μ) ≤ δ :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hden.le).trans_eq
            (div_mul_cancel₀ _ hden.ne')
        calc κ * (2 * ‖X - PX‖ ^ 2)
            ≤ κ * (2 * ((Fintype.card n : ℝ) * μ * nonnegNegMaxEig X)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hproj_sq X hX) zero_le_two)
                  hκ_pos.le
          _ = (κ * (2 * (Fintype.card n : ℝ) * μ)) * nonnegNegMaxEig X := by ring
          _ ≤ δ * nonnegNegMaxEig X := mul_le_mul_of_nonneg_right h1 (nonnegNegMaxEig_nonneg X)
      have hκ_dist : κ * (2 * Metric.infDist PX N ^ 2) ≤ inner ℝ Zbar PX := by
        have h1 : 2 * κ ≤ κ' := by
          linarith [min_le_right (δ / (2 * (Fintype.card n : ℝ) * μ)) (κ' / 2)]
        rw [show κ * (2 * Metric.infDist PX N ^ 2) = (2 * κ) * Metric.infDist PX N ^ 2 by ring]
        exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (hgrowth PX ⟨hPX_mem, hPX_ball⟩)
      have hR2 : κ * Metric.infDist X N ^ 2 ≤ δ * nonnegNegMaxEig X + inner ℝ Zbar PX :=
        (mul_le_mul_of_nonneg_left hsq_tri hκ_pos.le).trans
          (by rw [mul_add]; exact add_le_add hκ_proj hκ_dist)
      rw [hXbar_pen, zero_add, exactPenalty_def]
      dsimp only [δ] at hR2; linarith

end GeneralConeGrowth

/-! ### Sublevel Compactness and Residual Boundedness (`[Liao2023]`, `[Rockafellar 1976]`) -/

section SublevelCompactness

private lemma absurd_ray_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hbdd : Bornology.IsBounded S) {x₀ d : E} (hd : d ≠ 0)
    (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ S) : False := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖d‖
  have ht : 0 ≤ t := div_nonneg (by positivity) hd_pos.le
  have hnorm := hR _ (hray t ht)
  have htri : ‖t • d‖ ≤ ‖x₀ + t • d‖ + ‖-x₀‖ := by
    simpa [add_assoc] using norm_add_le (x₀ + t • d) (-x₀)
  rw [norm_neg, norm_smul, Real.norm_of_nonneg ht] at htri
  have hmul : t * ‖d‖ = max R 0 + ‖x₀‖ + 1 := div_mul_cancel₀ _ hd_pos.ne'
  linarith [le_max_left R 0]

/-- **Convex sublevel compactness (`[Liao2023, Lemma D.1]`)**: for a proper lower semicontinuous
convex functional `f : E → EReal` on a finite-dimensional real inner product space `E`, if the set
of minimizers `{x | f x ≠ ⊤ ∧ ∀ y, f x ≤ f y}` is nonempty and compact, then every sublevel set
`{x | f x ≤ (β : EReal)}` is compact. -/
theorem isCompact_sublevel_of_isCompact_minSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hS_ne : {x : E | f x ≠ ⊤ ∧ ∀ y, f x ≤ f y}.Nonempty)
    (hS_comp : IsCompact {x : E | f x ≠ ⊤ ∧ ∀ y, f x ≤ f y}) (β : ℝ) :
    IsCompact {x : E | f x ≤ (β : EReal)} := by
  let L : Set E := {x : E | f x ≤ (β : EReal)}
  let S : Set E := {x : E | f x ≠ ⊤ ∧ ∀ y, f x ≤ f y}
  have hL_closed : IsClosed L := (lowerSemicontinuous_iff_isClosed_preimage.mp hf_lsc) (β : EReal)
  have hL_conv : Convex ℝ L := fun x hx y hy a b ha hb hab ↦ by
    simpa [L, smul_eq_mul, ← add_mul, hab] using
      hf_conv (x := (x, β)) (y := (y, β)) hx hy ha hb hab
  rcases L.eq_empty_or_nonempty with hL_emp | hL_ne
  · change IsCompact L; rw [hL_emp]; exact isCompact_empty
  · refine Metric.isCompact_of_isClosed_isBounded hL_closed ?_
    by_contra hunbdd
    obtain ⟨d, hd_rec, hd_ne⟩ :=
      Convex.exists_nonzero_mem_recessionCone_of_not_isBounded hL_conv hL_closed hL_ne hunbdd
    obtain ⟨x₀, hx₀_top, hx₀_min⟩ := hS_ne; obtain ⟨z, hzL⟩ := hL_ne
    have hray_S : ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ S := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simpa using ⟨hx₀_top, hx₀_min⟩
      · have hle_x₀ : f (x₀ + t • d) ≤ f x₀ := by
          by_contra hgt; push Not at hgt
          rw [← EReal.coe_toReal hx₀_top (hf_bot x₀)] at hgt
          obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hgt
          have hr_gt' : (f x₀).toReal < r := EReal.coe_lt_coe_iff.mp hr_gt
          let β' : ℝ := max β (f x₀).toReal
          let denom : ℝ := β' - (f x₀).toReal + 1
          have hdenom_pos : 0 < denom := by linarith [le_max_right β (f x₀).toReal]
          let θ₀ : ℝ := min (1 / 2) ((r - (f x₀).toReal) / (2 * denom))
          have hθ₀_pos : 0 < θ₀ :=
            lt_min (by norm_num) (div_pos (sub_pos.mpr hr_gt') (by positivity))
          have hsub_closed : IsClosed {x : E | f x ≤ (r : EReal)} :=
            (lowerSemicontinuous_iff_isClosed_preimage.mp hf_lsc) (r : EReal)
          have h_ev : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
              (x₀ + t • d) + θ • (z - x₀) ∈ {x : E | f x ≤ (r : EReal)} := by
            filter_upwards [Ioo_mem_nhdsGT hθ₀_pos] with θ hθ
            have hθ_lt_one : θ < 1 := by linarith [hθ.2.trans_le (min_le_left _ _)]
            have hz_ray : z + (t / θ) • d ∈ L :=
              Set.mem_recessionCone.mp hd_rec z hzL (t / θ) (div_nonneg ht_pos.le hθ.1.le)
            have hz_top : f (z + (t / θ) • d) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top β) hz_ray
            have hz_real : (f (z + (t / θ) • d)).toReal ≤ β' := by
              have hle : f (z + (t / θ) • d) ≤ (β : EReal) := hz_ray
              rw [← EReal.coe_toReal hz_top (hf_bot _), EReal.coe_le_coe_iff] at hle
              exact hle.trans (le_max_left _ _)
            have hcomb_eq : (1 - θ) • x₀ + θ • (z + (t / θ) • d) =
                (x₀ + t • d) + θ • (z - x₀) := by
              rw [smul_add, smul_smul, mul_div_cancel₀ _ hθ.1.ne', sub_smul, one_smul, smul_sub]
              abel
            have hconv_val := TauCeti.le_coe_of_convex_epigraph hf_conv hx₀_top hz_top
              (sub_nonneg.mpr hθ_lt_one.le) hθ.1.le (sub_add_cancel 1 θ)
            have h2 : θ * (2 * denom) ≤ r - (f x₀).toReal :=
              (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * denom)).mp
                (hθ.2.le.trans (min_le_right _ _))
            have h3 : θ * (β' - (f x₀).toReal) ≤ θ * denom :=
              mul_le_mul_of_nonneg_left (by dsimp only [denom]; linarith) hθ.1.le
            have hθ_bd : θ * (β' - (f x₀).toReal) < r - (f x₀).toReal := by
              nlinarith [mul_pos hθ.1 hdenom_pos]
            have hreal_le : (1 - θ) * (f x₀).toReal + θ * (f (z + (t / θ) • d)).toReal ≤ r := by
              linarith [add_le_add_left (mul_le_mul_of_nonneg_left hz_real hθ.1.le)
                ((1 - θ) * (f x₀).toReal)]
            exact (hcomb_eq ▸ hconv_val).trans (EReal.coe_le_coe_iff.mpr hreal_le)
          have htend : Tendsto (fun θ : ℝ ↦ (x₀ + t • d) + θ • (z - x₀))
              (𝓝[>] (0 : ℝ)) (𝓝 (x₀ + t • d)) := by
            have hc : Continuous (fun θ : ℝ ↦ (x₀ + t • d) + θ • (z - x₀)) :=
              continuous_const.add (continuous_id.smul continuous_const)
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          exact (not_le_of_gt hr_lt) (hsub_closed.mem_of_tendsto htend h_ev)
        exact ⟨ne_top_of_le_ne_top hx₀_top hle_x₀, fun y ↦ hle_x₀.trans (hx₀_min y)⟩
    exact absurd_ray_of_isBounded hS_comp.isBounded hd_ne hray_S

private lemma lowerSemicontinuous_indicatorEReal_of_isClosed {E : Type*} [TopologicalSpace E]
    {C : Set E} (hC : IsClosed C) : LowerSemicontinuous (MonotoneOperator.indicatorEReal C) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  rcases eq_top_or_lt_top y with rfl | hy_top
  · simp
  · rcases lt_or_ge y 0 with hy_neg | hy_nn
    · have hemp : MonotoneOperator.indicatorEReal C ⁻¹' Set.Iic y = ∅ := by
        ext x; by_cases hx : x ∈ C <;> simp [hx, not_le_of_gt hy_neg, hy_top.ne]
      rw [hemp]; exact isClosed_empty
    · have hEq : MonotoneOperator.indicatorEReal C ⁻¹' Set.Iic y = C := by
        ext x; by_cases hx : x ∈ C <;> simp [hx, hy_nn, hy_top.ne]
      rw [hEq]; exact hC

private lemma convex_epigraph_indicatorEReal {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) :
    Convex ℝ {p : E × ℝ | MonotoneOperator.indicatorEReal C p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hmem : ∀ z (u : ℝ), MonotoneOperator.indicatorEReal C z ≤ (u : EReal) → z ∈ C ∧ 0 ≤ u := by
    intro z u hz
    have hzC : z ∈ C := by
      by_contra hnot
      rw [MonotoneOperator.indicatorEReal_of_notMem hnot, top_le_iff] at hz
      exact EReal.coe_ne_top u hz
    rw [MonotoneOperator.indicatorEReal_of_mem hzC, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hz
    exact ⟨hzC, hz⟩
  obtain ⟨hxC, hs0⟩ := hmem x s hx; obtain ⟨hyC, ht0⟩ := hmem y t hy
  change MonotoneOperator.indicatorEReal C (a • x + b • y) ≤ ((a * s + b * t : ℝ) : EReal)
  rw [MonotoneOperator.indicatorEReal_of_mem (hC hxC hyC ha hb hab), ← EReal.coe_zero,
    EReal.coe_le_coe_iff]
  exact add_nonneg (mul_nonneg ha hs0) (mul_nonneg hb ht0)

private lemma add_affine_indicator_le_coe_iff {E G : Type*}
    {ℓ : E → ℝ} {L : E → G} {c : G} {g : E → EReal} (hg_bot : ∀ x, g x ≠ ⊥) (x : E) (t : ℝ) :
    ((ℓ x : EReal) + g x + MonotoneOperator.indicatorEReal {y | L y = c} x ≤ (t : EReal)) ↔
      L x = c ∧ g x ≤ ((t - ℓ x : ℝ) : EReal) := by
  by_cases hx : L x = c
  · rw [MonotoneOperator.indicatorEReal_of_mem (C := {y | L y = c}) hx, add_zero, hx]
    simp only [true_and]
    induction hgx : g x with
    | bot => exact absurd hgx (hg_bot x)
    | top => simp only [EReal.coe_add_top, top_le_iff, EReal.coe_ne_top]
    | coe u =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hne_bot : (ℓ x : EReal) + g x ≠ ⊥ := by
      rw [ne_eq, EReal.add_eq_bot_iff]; push Not; exact ⟨EReal.coe_ne_bot _, hg_bot x⟩
    rw [MonotoneOperator.indicatorEReal_of_notMem (C := {y | L y = c}) hx,
      EReal.add_top_of_ne_bot hne_bot]
    simp [hx]

private lemma isCompact_add_affine_indicator_sublevel {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ℓ : E →L[ℝ] ℝ) (L : E →L[ℝ] G) (c : G) {g : E → EReal}
    (hg_bot : ∀ x, g x ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) {S : Set E}
    (hS_def : S = {x : E | L x = c ∧ (ℓ x : EReal) + g x ≠ ⊤ ∧
      ∀ y : E, L y = c → (ℓ x : EReal) + g x ≤ (ℓ y : EReal) + g y})
    (hne : S.Nonempty) (hcomp : IsCompact S) (β : ℝ) :
    IsCompact {x : E | (ℓ x : EReal) + g x ≤ (β : EReal) ∧ L x = c} := by
  let f : E → EReal := fun x ↦ (ℓ x : EReal) + g x + MonotoneOperator.indicatorEReal {y | L y = c} x
  have hadd_bot : ∀ x, (ℓ x : EReal) + g x ≠ ⊥ := fun x ↦ by
    rw [ne_eq, EReal.add_eq_bot_iff]; push Not; exact ⟨EReal.coe_ne_bot _, hg_bot x⟩
  have hf_mem : ∀ {x}, L x = c → f x = (ℓ x : EReal) + g x := fun {x} hx ↦ by
    dsimp only [f]; rw [MonotoneOperator.indicatorEReal_of_mem (C := {y | L y = c}) hx, add_zero]
  have hf_notMem : ∀ {x}, L x ≠ c → f x = ⊤ := fun {x} hx ↦ by
    dsimp only [f]
    rw [MonotoneOperator.indicatorEReal_of_notMem (C := {y | L y = c}) hx,
      EReal.add_top_of_ne_bot (hadd_bot x)]
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ by
    by_cases hLx : L x = c
    · rw [hf_mem hLx]; exact hadd_bot x
    · rw [hf_notMem hLx]; simp
  have hf_lsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
    rcases eq_top_or_lt_top y with rfl | hy_top
    · simp
    · rcases eq_bot_or_bot_lt y with rfl | hy_bot
      · have hemp : f ⁻¹' Set.Iic ⊥ = ∅ := by
          ext x; simp [hf_bot x]
        rw [hemp]; exact isClosed_empty
      · lift y to ℝ using ⟨hy_top.ne, hy_bot.ne'⟩
        have hset : f ⁻¹' Set.Iic (y : EReal) = {x : E | L x = c} ∩
            (fun x : E ↦ (x, y - ℓ x)) ⁻¹' {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
          ext x; exact add_affine_indicator_le_coe_iff hg_bot x y
        have hgepi : IsClosed {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} :=
          (lowerSemicontinuous_iff_isClosed_epigraph.mp hg_lsc).preimage
            (continuous_fst.prodMk
              ((EReal.continuous_coe_iff.mpr continuous_id).comp continuous_snd))
        rw [hset]
        exact (isClosed_singleton.preimage L.continuous).inter
          (hgepi.preimage (continuous_id.prodMk (continuous_const.sub ℓ.continuous)))
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    let T : E × ℝ →ₗ[ℝ] E × ℝ :=
      { toFun p := (p.1, p.2 - ℓ p.1)
        map_add' _ _ := Prod.ext rfl (by dsimp; rw [map_add]; ring)
        map_smul' _ _ := Prod.ext rfl (by dsimp; simp [smul_eq_mul]; ring) }
    have hEq : {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} =
        {p : E × ℝ | L p.1 = c} ∩ T ⁻¹' {q : E × ℝ | g q.1 ≤ (q.2 : EReal)} := by
      ext ⟨x, t⟩; exact add_affine_indicator_le_coe_iff hg_bot x t
    have haff : Convex ℝ {p : E × ℝ | L p.1 = c} := by
      rintro ⟨x₁, t₁⟩ hx₁ ⟨x₂, t₂⟩ hx₂ a b _ _ hab
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst] at hx₁ hx₂ ⊢
      rw [map_add, map_smul, map_smul, hx₁, hx₂, ← add_smul, hab, one_smul]
    rw [hEq]; exact haff.inter (hg_conv.linear_preimage T)
  have hS_eq : {x : E | f x ≠ ⊤ ∧ ∀ y, f x ≤ f y} = S := by
    rw [hS_def]; ext x; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨hnt, hmin⟩
      have hLx : L x = c := by by_contra hnot; exact hnt (hf_notMem hnot)
      refine ⟨hLx, (hf_mem hLx) ▸ hnt, fun y hLy ↦ ?_⟩
      simpa only [hf_mem hLx, hf_mem hLy] using hmin y
    · rintro ⟨hLx, hnt, hmin⟩
      refine ⟨(hf_mem hLx).symm ▸ hnt, fun y ↦ ?_⟩
      by_cases hLy : L y = c
      · rw [hf_mem hLx, hf_mem hLy]; exact hmin y hLy
      · rw [hf_notMem hLy]; exact le_top
  have hsub_eq : {x : E | f x ≤ (β : EReal)} =
      {x : E | (ℓ x : EReal) + g x ≤ (β : EReal) ∧ L x = c} := by
    ext x; simp only [Set.mem_ofPred_eq]
    by_cases hLx : L x = c
    · rw [hf_mem hLx]; simp [hLx]
    · rw [hf_notMem hLx]; simp [hLx]
  rw [← hsub_eq]
  exact isCompact_sublevel_of_isCompact_minSet hf_bot hf_lsc hf_conv (hS_eq ▸ hne) (hS_eq ▸ hcomp) β

private lemma indicator_psd_bot_lsc_conv {n : Type*} [Fintype n] :
    let g : Matrix.SymmFrobenius n → EReal :=
      MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)
    (∀ X, g X ≠ ⊥) ∧ LowerSemicontinuous g ∧
      Convex ℝ {p : Matrix.SymmFrobenius n × ℝ | g p.1 ≤ (p.2 : EReal)} := by
  refine ⟨fun X ↦ ?_,
    lowerSemicontinuous_indicatorEReal_of_isClosed (ProperCone.psdCone n).isClosed,
    convex_epigraph_indicatorEReal (ProperCone.psdCone n).convex⟩
  by_cases hX : X ∈ ProperCone.psdCone n
  · simp [MonotoneOperator.indicatorEReal_of_mem hX]
  · simp [MonotoneOperator.indicatorEReal_of_notMem hX]

private lemma exactPenalty_bot_lsc_conv {n : Type*} [Fintype n] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let g : Matrix.SymmFrobenius n → EReal := fun Y ↦ (exactPenalty ρ Y : EReal)
    (∀ X, g X ≠ ⊥) ∧ LowerSemicontinuous g ∧
      Convex ℝ {p : Matrix.SymmFrobenius n × ℝ | g p.1 ≤ (p.2 : EReal)} :=
  ⟨fun _ ↦ EReal.coe_ne_bot _,
    (EReal.continuous_coe_iff.mpr (continuous_exactPenalty ρ)).lowerSemicontinuous,
    by simpa [EReal.coe_le_coe_iff] using (convexOn_exactPenalty (n := n) hρ).convex_epigraph⟩

/-- Sublevel-set compactness for the general penalized primal program `(P_g)` (`[Liao2023,
Lemma D.1]`): if `g` is lower semicontinuous, convex, and never `⊥`, and `Ω_{P_g}` is nonempty and
compact, then every sublevel set `{X | f_P(X) ≤ β, A X = b}` is compact. -/
theorem isCompact_primalPenalizedSublevel_of_isCompact
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    {g : Matrix.SymmFrobenius n → EReal}
    (hg_bot : ∀ X, g X ≠ ⊥) (hg_lsc : LowerSemicontinuous g)
    (hg_conv : Convex ℝ {p : Matrix.SymmFrobenius n × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hne : (primalPenalizedSolSet A b C g).Nonempty)
    (hcomp : IsCompact (primalPenalizedSolSet A b C g)) (β : ℝ) :
    IsCompact {X : Matrix.SymmFrobenius n | primalPenalizedObj C g X ≤ (β : EReal) ∧ A X = b} := by
  have hS : primalPenalizedSolSet A b C g = {X : Matrix.SymmFrobenius n | A X = b ∧
      (innerSL ℝ C X : EReal) + g X ≠ ⊤ ∧
      ∀ Y, A Y = b → (innerSL ℝ C X : EReal) + g X ≤ (innerSL ℝ C Y : EReal) + g Y} := by
    ext X; exact mem_primalPenalizedSolSet_iff
  have hsub : {X : Matrix.SymmFrobenius n | primalPenalizedObj C g X ≤ (β : EReal) ∧ A X = b} =
      {X : Matrix.SymmFrobenius n | (innerSL ℝ C X : EReal) + g X ≤ (β : EReal) ∧ A X = b} := rfl
  rw [hsub]
  exact isCompact_add_affine_indicator_sublevel (innerSL ℝ C) A b hg_bot hg_lsc hg_conv hS hne
    hcomp β

/-- Sublevel-set compactness for the indicator primal program `(P_{δ})` (`[Liao2023,
Lemma D.1]`). -/
theorem isCompact_primalPenalizedSublevel_indicator_of_isCompact
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hne : (primalSolSet A b C).Nonempty) (hcomp : IsCompact (primalSolSet A b C)) (β : ℝ) :
    IsCompact {X : Matrix.SymmFrobenius n |
      primalPenalizedObj C (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) X ≤
        (β : EReal) ∧ A X = b} :=
  let ⟨hb, hl, hc⟩ := indicator_psd_bot_lsc_conv (n := n)
  let heq := (primalPenalized_indicator_eq A b C).2
  isCompact_primalPenalizedSublevel_of_isCompact hb hl hc (heq ▸ hne) (heq ▸ hcomp) β

/-- Sublevel-set compactness for the exact-penalty primal program `(P_l)` for any `ρ ≥ 0`
(`Theorem 1` / `[Liao2023, Lemma D.1]`). -/
theorem isCompact_primalPenalizedSublevel_exactPenalty_of_isCompact
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hne : (primalPenalizedSolSet A b C (fun Y ↦ (exactPenalty ρ Y : EReal))).Nonempty)
    (hcomp : IsCompact (primalPenalizedSolSet A b C (fun Y ↦ (exactPenalty ρ Y : EReal))))
    (β : ℝ) :
    IsCompact {X : Matrix.SymmFrobenius n |
      primalPenalizedObj C (fun Y ↦ (exactPenalty ρ Y : EReal)) X ≤ (β : EReal) ∧ A X = b} :=
  let ⟨hb, hl, hc⟩ := exactPenalty_bot_lsc_conv (n := n) hρ
  isCompact_primalPenalizedSublevel_of_isCompact hb hl hc hne hcomp β

/-- Under strong duality and `ρ > tr(Z★)`, compactness of `Ω_P` gives compactness of all
sublevel sets of `(P_l)`. -/
theorem isCompact_primalPenalizedSublevel_exactPenalty_of_isCompact_primalSolSet
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    {w : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hw : w ∈ dualSolSet A b C)
    (hρ : w.snd.toMatrix.trace < ρ)
    (hne : (primalSolSet A b C).Nonempty) (hcomp : IsCompact (primalSolSet A b C)) (β : ℝ) :
    IsCompact {X : Matrix.SymmFrobenius n |
      primalPenalizedObj C (fun Y ↦ (exactPenalty ρ Y : EReal)) X ≤ (β : EReal) ∧ A X = b} :=
  have hρ_nn : 0 ≤ ρ := (trace_nonneg_of_mem_psdCone (mem_dualSolSet_iff_val.mp hw).1).trans hρ.le
  let heq := (primalPenalized_exactPenalty_eq hsd hw hρ).2.1
  isCompact_primalPenalizedSublevel_exactPenalty_of_isCompact hρ_nn (heq ▸ hne) (heq ▸ hcomp) β

/-- Sublevel-set compactness for the general penalized dual program `(D_h)` (`[Liao2023,
Lemma D.1]`): if `h` is lower semicontinuous, convex, and never `⊥`, and `Ω_{D_h}` is nonempty and
compact, then every sublevel set `{w | f_D(w) ≤ β, A*(w.1) + w.2 = C}` is compact. -/
theorem isCompact_dualPenalizedSublevel_of_isCompact
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    {h : Matrix.SymmFrobenius n → EReal}
    (hh_bot : ∀ Z, h Z ≠ ⊥) (hh_lsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : Matrix.SymmFrobenius n × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hne : (dualPenalizedSolSet A b C h).Nonempty)
    (hcomp : IsCompact (dualPenalizedSolSet A b C h)) (β : ℝ) :
    IsCompact {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
      dualPenalizedObj b h w ≤ (β : EReal) ∧ A.adjoint w.fst + w.snd = C} := by
  let W := WithLp 2 (F × Matrix.SymmFrobenius n)
  let fstL := WithLp.fstL 2 ℝ F (Matrix.SymmFrobenius n)
  let sndL := WithLp.sndL 2 ℝ F (Matrix.SymmFrobenius n)
  let ℓ : W →L[ℝ] ℝ := (innerSL ℝ (-b)).comp fstL
  let L : W →L[ℝ] Matrix.SymmFrobenius n := A.adjoint.comp fstL + sndL
  let S : W × ℝ →ₗ[ℝ] Matrix.SymmFrobenius n × ℝ :=
    { toFun p := (sndL p.1, p.2)
      map_add' p q := Prod.ext (map_add sndL p.1 q.1) rfl
      map_smul' a p := Prod.ext (map_smul sndL a p.1) rfl }
  have hS : dualPenalizedSolSet A b C h = {w : W | L w = C ∧ (ℓ w : EReal) + h (sndL w) ≠ ⊤ ∧
      ∀ w' : W, L w' = C → (ℓ w : EReal) + h (sndL w) ≤ (ℓ w' : EReal) + h (sndL w')} := by
    ext w; exact mem_dualPenalizedSolSet_iff
  exact isCompact_add_affine_indicator_sublevel ℓ L C (fun w ↦ hh_bot (sndL w))
    (hh_lsc.comp sndL.continuous) (hh_conv.linear_preimage S) hS hne hcomp β

/-- Sublevel-set compactness for the indicator dual program `(D_δ)` (`[Liao2023, Lemma D.1]`).
-/
theorem isCompact_dualPenalizedSublevel_indicator_of_isCompact
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hne : (dualSolSet A b C).Nonempty) (hcomp : IsCompact (dualSolSet A b C)) (β : ℝ) :
    IsCompact {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
      dualPenalizedObj b (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) w ≤
        (β : EReal) ∧ A.adjoint w.fst + w.snd = C} :=
  let ⟨hb, hl, hc⟩ := indicator_psd_bot_lsc_conv (n := n)
  let heq := (dualPenalized_indicator_eq A b C).2
  isCompact_dualPenalizedSublevel_of_isCompact hb hl hc (heq ▸ hne) (heq ▸ hcomp) β

/-- Sublevel-set compactness for the exact-penalty dual program `(D_l)` for any `ρ ≥ 0`
(`Theorem 2` / `[Liao2023, Lemma D.1]`). -/
theorem isCompact_dualPenalizedSublevel_exactPenalty_of_isCompact
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hne : (dualPenalizedSolSet A b C (fun Z ↦ (exactPenalty ρ Z : EReal))).Nonempty)
    (hcomp : IsCompact (dualPenalizedSolSet A b C (fun Z ↦ (exactPenalty ρ Z : EReal))))
    (β : ℝ) :
    IsCompact {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
      dualPenalizedObj b (fun Z ↦ (exactPenalty ρ Z : EReal)) w ≤ (β : EReal) ∧
        A.adjoint w.fst + w.snd = C} :=
  let ⟨hb, hl, hc⟩ := exactPenalty_bot_lsc_conv (n := n) hρ
  isCompact_dualPenalizedSublevel_of_isCompact hb hl hc hne hcomp β

/-- Under strong duality and `ρ > tr(X★)`, compactness of `Ω_D` gives compactness of all
sublevel sets of `(D_l)`. -/
theorem isCompact_dualPenalizedSublevel_exactPenalty_of_isCompact_dualSolSet
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C X : Matrix.SymmFrobenius n} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hX : X ∈ primalSolSet A b C)
    (hρ : X.toMatrix.trace < ρ)
    (hne : (dualSolSet A b C).Nonempty) (hcomp : IsCompact (dualSolSet A b C)) (β : ℝ) :
    IsCompact {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
      dualPenalizedObj b (fun Z ↦ (exactPenalty ρ Z : EReal)) w ≤ (β : EReal) ∧
        A.adjoint w.fst + w.snd = C} :=
  have hρ_nn : 0 ≤ ρ := (trace_nonneg_of_mem_psdCone hX.1.1).trans hρ.le
  let heq := (dualPenalized_exactPenalty_eq hsd hX hρ).2
  isCompact_dualPenalizedSublevel_exactPenalty_of_isCompact hρ_nn (heq ▸ hne) (heq ▸ hcomp) β

private lemma convex_infDist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : ProperCone ℝ E) (γ : ℝ) :
    Convex ℝ {x : E | Metric.infDist x (K : Set E) ≤ γ} := by
  rcases lt_or_ge γ 0 with hγ | hγ
  · have hemp : {x : E | Metric.infDist x (K : Set E) ≤ γ} = ∅ := by
      ext x; simp [not_le.mpr (lt_of_lt_of_le hγ Metric.infDist_nonneg)]
    rw [hemp]; exact convex_empty
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hdist : ∀ z : E, Metric.infDist z (K : Set E) = ‖z - K.proj z‖ := fun z ↦ by
      rw [Metric.infDist_eq_iInf]; simp_rw [dist_eq_norm]; rw [← K.norm_sub_proj_eq_iInf z]
    have h1 := Metric.infDist_le_dist_of_mem
      (K.convex (K.proj_mem x) (K.proj_mem y) ha hb hab) (x := a • x + b • y)
    rw [dist_eq_norm, show a • x + b • y - (a • K.proj x + b • K.proj y) =
        a • (x - K.proj x) + b • (y - K.proj y) by module] at h1
    have h2 : ‖a • (x - K.proj x) + b • (y - K.proj y)‖ ≤
        a * Metric.infDist x (K : Set E) + b * Metric.infDist y (K : Set E) :=
      (norm_add_le _ _).trans <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← hdist, ← hdist]
    have ha1 := mul_le_mul_of_nonneg_left hx ha; have hb1 := mul_le_mul_of_nonneg_left hy hb
    have hsum : a * γ + b * γ = γ := by rw [← add_mul, hab, one_mul]
    exact (h1.trans h2).trans (by linarith)

private lemma convex_norm_affine_le {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) (c : G) (γ : ℝ) :
    Convex ℝ {x : E | ‖L x - c‖ ≤ γ} := by
  intro x hx y hy u v hu hv huv
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hc : u • L x + v • L y - c = u • (L x - c) + v • (L y - c) := by
    have h1 : (u + v) • c = c := by rw [huv, one_smul]
    calc u • L x + v • L y - c = u • L x + v • L y - (u + v) • c := by rw [h1]
      _ = u • (L x - c) + v • (L y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [map_add, map_smul, map_smul, hc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
  have h1 := mul_le_mul_of_nonneg_left hx hu; have h2 := mul_le_mul_of_nonneg_left hy hv
  have hsum : u * γ + v * γ = γ := by rw [← add_mul, huv, one_mul]
  linarith

private lemma mem_properCone_of_forall_infDist_add_smul_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : ProperCone ℝ E) {x₁ d : E} {γ : ℝ}
    (hray : ∀ t : ℝ, 0 ≤ t → Metric.infDist (x₁ + t • d) (K : Set E) ≤ γ) : d ∈ K := by
  let seq : ℕ → E := fun k ↦ (((k : ℝ) + 1)⁻¹) • K.proj (x₁ + ((k : ℝ) + 1) • d)
  have htend : Tendsto seq atTop (𝓝 d) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((max γ 0 + ‖x₁‖) / ε)
    refine ⟨N, fun k hk ↦ ?_⟩
    let t : ℝ := (k : ℝ) + 1
    have ht_pos : 0 < t := by positivity
    have hdist_eq : Metric.infDist (x₁ + t • d) (K : Set E) =
        ‖(x₁ + t • d) - K.proj (x₁ + t • d)‖ := by
      rw [Metric.infDist_eq_iInf]; simp_rw [dist_eq_norm]; rw [← K.norm_sub_proj_eq_iInf]
    have hproj : ‖K.proj (x₁ + t • d) - (x₁ + t • d)‖ ≤ γ := by
      rw [norm_sub_rev, ← hdist_eq]; exact hray t ht_pos.le
    have hdiff : seq k - d = t⁻¹ • (K.proj (x₁ + t • d) - (x₁ + t • d)) + t⁻¹ • x₁ := by
      dsimp only [seq, t]; rw [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
      abel
    have hnorm : dist (seq k) d ≤ (max γ 0 + ‖x₁‖) / t := by
      rw [dist_eq_norm, hdiff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      have h1 := mul_le_mul_of_nonneg_left (hproj.trans (le_max_left γ 0))
        (inv_nonneg.mpr ht_pos.le)
      linarith [show t⁻¹ * max γ 0 + t⁻¹ * ‖x₁‖ = (max γ 0 + ‖x₁‖) / t by ring]
    have ht_gt : (max γ 0 + ‖x₁‖) / ε < t := by
      have h1 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      dsimp only [t]; linarith
    exact hnorm.trans_lt ((div_lt_iff₀ ht_pos).mpr (by rw [div_lt_iff₀ hε] at ht_gt; linarith))
  exact K.isClosed.mem_of_tendsto htend
    (Eventually.of_forall fun k ↦ K.smul_mem (K.proj_mem _) (inv_nonneg.mpr (by positivity)))

private lemma linear_eq_zero_of_forall_norm_add_smul_le {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) {x₁ d : E} {c : G} {γ : ℝ}
    (hray : ∀ t : ℝ, 0 ≤ t → ‖L (x₁ + t • d) - c‖ ≤ γ) : L d = 0 := by
  by_contra hd0
  refine absurd_ray_of_isBounded (Metric.isBounded_closedBall (x := (0 : G)) (r := max γ 0))
    (x₀ := L x₁ - c) hd0 fun t ht ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hEq : (L x₁ - c) + t • L d = L (x₁ + t • d) - c := by rw [map_add, map_smul]; abel
  exact hEq ▸ (hray t ht).trans (le_max_left γ 0)

private lemma linear_le_zero_of_forall_add_smul_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v x₁ d : E) {p γ : ℝ}
    (hray : ∀ t : ℝ, 0 ≤ t → inner ℝ v (x₁ + t • d) - p ≤ γ) : inner ℝ v d ≤ 0 := by
  by_contra hpos; push Not at hpos
  let t : ℝ := (max (γ + p - inner ℝ v x₁) 0 + 1) / inner ℝ v d
  have h1 := hray t (div_nonneg (by positivity) hpos.le)
  rw [inner_add_right, real_inner_smul_right] at h1
  have h2 : t * inner ℝ v d = max (γ + p - inner ℝ v x₁) 0 + 1 := div_mul_cancel₀ _ hpos.ne'
  linarith [le_max_left (γ + p - inner ℝ v x₁) 0]

/-- **Primal residual boundedness equivalence (`[Rockafellar 1976, p. 110]`)**: when `Ω_P ≠ ∅`,
`Ω_P` is bounded iff every primal feasibility/suboptimality residual sublevel set is bounded. -/
theorem isBounded_primalResidualSublevel_iff_isBounded_primalSolSet
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hne : (primalSolSet A b C).Nonempty) :
    Bornology.IsBounded (primalSolSet A b C) ↔
      ∀ γ₁ γ₂ γ₃ : ℝ, Bornology.IsBounded {X : Matrix.SymmFrobenius n |
        Metric.infDist X (ProperCone.psdCone n : Set _) ≤ γ₁ ∧
          ‖A X - b‖ ≤ γ₂ ∧
          inner ℝ C X - ((ProperCone.psdCone n).primalOptVal A b C).toReal ≤ γ₃} := by
  obtain ⟨X₀, hX₀⟩ := hne
  obtain ⟨hX₀K, hAX₀, hval₀⟩ := mem_primalSolSet_iff_val.mp hX₀
  have hp_real : ((ProperCone.psdCone n).primalOptVal A b C).toReal = inner ℝ C X₀ := by
    rw [hval₀, EReal.toReal_coe]
  constructor
  · intro hbdd γ₁ γ₂ γ₃
    let T : Set (Matrix.SymmFrobenius n) := {X |
      Metric.infDist X (ProperCone.psdCone n : Set _) ≤ γ₁ ∧
        ‖A X - b‖ ≤ γ₂ ∧ inner ℝ C X - ((ProperCone.psdCone n).primalOptVal A b C).toReal ≤ γ₃}
    rcases T.eq_empty_or_nonempty with hT_emp | hT_ne
    · change Bornology.IsBounded T; rw [hT_emp]; exact Bornology.isBounded_empty
    · have hT_eq : T = {X : Matrix.SymmFrobenius n |
          Metric.infDist X (ProperCone.psdCone n : Set _) ≤ γ₁} ∩
          ({X | ‖A X - b‖ ≤ γ₂} ∩
            {X | inner ℝ C X - ((ProperCone.psdCone n).primalOptVal A b C).toReal ≤ γ₃}) := rfl
      have hT_closed : IsClosed T := by
        rw [hT_eq]
        exact (isClosed_Iic.preimage (Metric.continuous_infDist_pt _)).inter
          ((isClosed_Iic.preimage (A.continuous.sub continuous_const).norm).inter
            (isClosed_Iic.preimage ((innerSL ℝ C).continuous.sub continuous_const)))
      have hT_conv : Convex ℝ T := by
        rw [hT_eq]
        exact (convex_infDist_le (ProperCone.psdCone n) γ₁).inter
          ((convex_norm_affine_le A b γ₂).inter fun X hX Y hY u v hu hv huv ↦ by
            change inner ℝ C X - _ ≤ γ₃ at hX; change inner ℝ C Y - _ ≤ γ₃ at hY
            change inner ℝ C (u • X + v • Y) - _ ≤ γ₃
            have h1 := mul_le_mul_of_nonneg_left hX hu
            have h2 := mul_le_mul_of_nonneg_left hY hv
            have hp : u * ((ProperCone.psdCone n).primalOptVal A b C).toReal +
                v * ((ProperCone.psdCone n).primalOptVal A b C).toReal =
                ((ProperCone.psdCone n).primalOptVal A b C).toReal := by
              rw [← add_mul, huv, one_mul]
            have hγ : u * γ₃ + v * γ₃ = γ₃ := by rw [← add_mul, huv, one_mul]
            rw [mul_sub] at h1 h2
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
            linarith)
      by_contra hunbdd
      obtain ⟨D, hD_rec, hD_ne⟩ :=
        Convex.exists_nonzero_mem_recessionCone_of_not_isBounded hT_conv hT_closed hT_ne hunbdd
      obtain ⟨X₁, hX₁⟩ := hT_ne
      have hD_K : D ∈ ProperCone.psdCone n :=
        mem_properCone_of_forall_infDist_add_smul_le (ProperCone.psdCone n) fun t ht ↦
          (Set.mem_recessionCone.mp hD_rec X₁ hX₁ t ht).1
      have hD_A : A D = 0 := linear_eq_zero_of_forall_norm_add_smul_le A fun t ht ↦
        (Set.mem_recessionCone.mp hD_rec X₁ hX₁ t ht).2.1
      have hD_C : inner ℝ C D ≤ 0 := linear_le_zero_of_forall_add_smul_le C X₁ D fun t ht ↦
        (Set.mem_recessionCone.mp hD_rec X₁ hX₁ t ht).2.2
      refine absurd_ray_of_isBounded hbdd (x₀ := X₀) hD_ne fun t ht ↦ ?_
      rw [mem_primalSolSet_iff_val]
      have hK_t : X₀ + t • D ∈ ProperCone.psdCone n :=
        (ProperCone.psdCone n).add_mem hX₀K ((ProperCone.psdCone n).smul_mem hD_K ht)
      have hA_t : A (X₀ + t • D) = b := by
        rw [map_add, map_smul, hAX₀, hD_A, smul_zero, add_zero]
      have hopt := (mem_primalSolSet_iff.mp hX₀).2 (X₀ + t • D) ⟨hK_t, hA_t⟩
      change inner ℝ C X₀ ≤ inner ℝ C (X₀ + t • D) at hopt
      rw [inner_add_right, real_inner_smul_right] at hopt
      have hCD0 : t * inner ℝ C D = 0 :=
        le_antisymm (mul_nonpos_of_nonneg_of_nonpos ht hD_C) (by linarith)
      refine ⟨hK_t, hA_t, ?_⟩
      rw [hval₀, EReal.coe_eq_coe_iff, inner_add_right, real_inner_smul_right, hCD0, add_zero]
  · intro h
    refine (h 0 0 0).subset fun X hX ↦ ?_
    obtain ⟨hXK, hAX, hval⟩ := mem_primalSolSet_iff_val.mp hX
    have hinner : inner ℝ C X = inner ℝ C X₀ := EReal.coe_injective (hval.symm.trans hval₀)
    exact ⟨by rw [Metric.infDist_zero_of_mem hXK], by simp [hAX], by rw [hp_real, hinner, sub_self]⟩

/-- **Dual residual boundedness equivalence (`[Rockafellar 1976, p. 110]`)**: when `Ω_D ≠ ∅`,
`Ω_D` is bounded iff every dual feasibility/suboptimality residual sublevel set is bounded. -/
theorem isBounded_dualResidualSublevel_iff_isBounded_dualSolSet
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hne : (dualSolSet A b C).Nonempty) :
    Bornology.IsBounded (dualSolSet A b C) ↔
      ∀ γ₁ γ₂ γ₃ : ℝ, Bornology.IsBounded {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
        ((ProperCone.psdCone n).dualOptVal A b C).toReal - inner ℝ b w.fst ≤ γ₁ ∧
          Metric.infDist w.snd (ProperCone.psdCone n : Set _) ≤ γ₂ ∧
          ‖C - A.adjoint w.fst - w.snd‖ ≤ γ₃} := by
  let W := WithLp 2 (F × Matrix.SymmFrobenius n)
  let fstL : W →L[ℝ] F := WithLp.fstL 2 ℝ F (Matrix.SymmFrobenius n)
  let sndL : W →L[ℝ] Matrix.SymmFrobenius n := WithLp.sndL 2 ℝ F (Matrix.SymmFrobenius n)
  let L : W →L[ℝ] Matrix.SymmFrobenius n := A.adjoint.comp fstL + sndL
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨hw₀Z, hw₀Eq, hw₀Val⟩ := mem_dualSolSet_iff_val.mp hw₀
  have hd_real : ((ProperCone.psdCone n).dualOptVal A b C).toReal = inner ℝ b w₀.fst := by
    rw [hw₀Val, EReal.toReal_coe]
  constructor
  · intro hbdd γ₁ γ₂ γ₃
    let T : Set W := {w |
      ((ProperCone.psdCone n).dualOptVal A b C).toReal - inner ℝ b w.fst ≤ γ₁ ∧
        Metric.infDist w.snd (ProperCone.psdCone n : Set _) ≤ γ₂ ∧
        ‖C - A.adjoint w.fst - w.snd‖ ≤ γ₃}
    rcases T.eq_empty_or_nonempty with hT_emp | hT_ne
    · change Bornology.IsBounded T; rw [hT_emp]; exact Bornology.isBounded_empty
    · have hL_sub : ∀ w : W, C - A.adjoint w.fst - w.snd = C - L w := fun w ↦ by
        change C - A.adjoint w.fst - w.snd = C - (A.adjoint w.fst + w.snd); abel
      have hT_eq : T = {w : W |
          ((ProperCone.psdCone n).dualOptVal A b C).toReal - inner ℝ b (fstL w) ≤ γ₁} ∩
          ({w : W | Metric.infDist (sndL w) (ProperCone.psdCone n : Set _) ≤ γ₂} ∩
            {w : W | ‖C - L w‖ ≤ γ₃}) := by
        ext w; simp only [T, Set.mem_inter_iff, Set.mem_ofPred_eq, ← hL_sub w]; rfl
      have hT_closed : IsClosed T := by
        rw [hT_eq]
        exact (isClosed_Iic.preimage
            (continuous_const.sub ((innerSL ℝ b).continuous.comp fstL.continuous))).inter
          (((isClosed_Iic.preimage (Metric.continuous_infDist_pt _)).preimage
            sndL.continuous).inter (isClosed_Iic.preimage (continuous_const.sub L.continuous).norm))
      have hT_conv : Convex ℝ T := by
        rw [hT_eq]
        have h1 : Convex ℝ {w : W |
            ((ProperCone.psdCone n).dualOptVal A b C).toReal - inner ℝ b (fstL w) ≤ γ₁} := by
          intro w₁ hw₁ w₂ hw₂ u v hu hv huv
          change _ - inner ℝ b (fstL w₁) ≤ γ₁ at hw₁
          change _ - inner ℝ b (fstL w₂) ≤ γ₁ at hw₂
          change _ - inner ℝ b (fstL (u • w₁ + v • w₂)) ≤ γ₁
          have ha := mul_le_mul_of_nonneg_left hw₁ hu
          have hb := mul_le_mul_of_nonneg_left hw₂ hv
          have hp : u * ((ProperCone.psdCone n).dualOptVal A b C).toReal +
              v * ((ProperCone.psdCone n).dualOptVal A b C).toReal =
              ((ProperCone.psdCone n).dualOptVal A b C).toReal := by
            rw [← add_mul, huv, one_mul]
          have hγ : u * γ₁ + v * γ₁ = γ₁ := by rw [← add_mul, huv, one_mul]
          rw [mul_sub] at ha hb
          rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
            real_inner_smul_right]
          linarith
        have h2 := (convex_infDist_le (ProperCone.psdCone n) γ₂).linear_preimage sndL.toLinearMap
        have h3 : Convex ℝ {w : W | ‖C - L w‖ ≤ γ₃} := by
          have heq : {w : W | ‖C - L w‖ ≤ γ₃} = {w : W | ‖L w - C‖ ≤ γ₃} := by
            ext w; change ‖C - L w‖ ≤ γ₃ ↔ ‖L w - C‖ ≤ γ₃; rw [norm_sub_rev]
          rw [heq]; exact convex_norm_affine_le L C γ₃
        exact h1.inter (h2.inter h3)
      by_contra hunbdd
      obtain ⟨d, hd_rec, hd_ne⟩ :=
        Convex.exists_nonzero_mem_recessionCone_of_not_isBounded hT_conv hT_closed hT_ne hunbdd
      obtain ⟨w₁, hw₁⟩ := hT_ne
      have hd_b : 0 ≤ inner ℝ b d.fst := by
        have h := linear_le_zero_of_forall_add_smul_le (WithLp.toLp 2 (-b, 0)) w₁ d
          (p := -((ProperCone.psdCone n).dualOptVal A b C).toReal) (γ := γ₁) fun t ht ↦ by
          have hmem := (Set.mem_recessionCone.mp hd_rec w₁ hw₁ t ht).1
          have hval : inner ℝ (WithLp.toLp 2 (-b, (0 : Matrix.SymmFrobenius n))) (w₁ + t • d) =
              -inner ℝ b (w₁ + t • d).fst := by
            rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp]; simp [inner_neg_left]
          rw [hval]; linarith
        have h' : -inner ℝ b d.fst ≤ 0 := by
          simpa [WithLp.prod_inner_apply, inner_neg_left] using h
        linarith
      have hd_Z : d.snd ∈ ProperCone.psdCone n :=
        mem_properCone_of_forall_infDist_add_smul_le (ProperCone.psdCone n) fun t ht ↦ by
          have hmem := (Set.mem_recessionCone.mp hd_rec w₁ hw₁ t ht).2.1
          rwa [WithLp.add_snd, WithLp.smul_snd] at hmem
      have hd_L : A.adjoint d.fst + d.snd = 0 :=
        linear_eq_zero_of_forall_norm_add_smul_le L (x₁ := w₁) (d := d) (c := C) (γ := γ₃)
          fun t ht ↦ by
          have hmem := (Set.mem_recessionCone.mp hd_rec w₁ hw₁ t ht).2.2
          rwa [← norm_neg (L (w₁ + t • d) - C), neg_sub, ← hL_sub]
      refine absurd_ray_of_isBounded hbdd (x₀ := w₀) hd_ne fun t ht ↦ ?_
      rw [mem_dualSolSet_iff_val]
      have hZ_t : (w₀ + t • d).snd ∈ ProperCone.psdCone n := by
        rw [WithLp.add_snd, WithLp.smul_snd]
        exact (ProperCone.psdCone n).add_mem hw₀Z ((ProperCone.psdCone n).smul_mem hd_Z ht)
      have hEq_t : A.adjoint (w₀ + t • d).fst + (w₀ + t • d).snd = C := by
        rw [WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd, map_add, map_smul]
        calc A.adjoint w₀.fst + t • A.adjoint d.fst + (w₀.snd + t • d.snd)
            = (A.adjoint w₀.fst + w₀.snd) + t • (A.adjoint d.fst + d.snd) := by
                rw [smul_add]; abel
          _ = C := by rw [hw₀Eq, hd_L, smul_zero, add_zero]
      have hy_feas : (w₀ + t • d).fst ∈ (ProperCone.psdCone n).dualFeasible A C := by
        rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff]
        rwa [sub_eq_of_eq_add' hEq_t.symm]
      have hopt := (mem_dualSolSet_iff.mp hw₀).1.2 (w₀ + t • d).fst hy_feas
      change inner ℝ b (w₀ + t • d).fst ≤ inner ℝ b w₀.fst at hopt
      rw [WithLp.add_fst, WithLp.smul_fst, inner_add_right, real_inner_smul_right] at hopt
      have hbd0 : t * inner ℝ b d.fst = 0 :=
        le_antisymm (by linarith) (mul_nonneg ht hd_b)
      refine ⟨hZ_t, hEq_t, ?_⟩
      rw [hw₀Val, EReal.coe_eq_coe_iff, WithLp.add_fst, WithLp.smul_fst, inner_add_right,
        real_inner_smul_right, hbd0, add_zero]
  · intro h
    refine (h 0 0 0).subset fun w hw ↦ ?_
    obtain ⟨hZK, heq, hval⟩ := mem_dualSolSet_iff_val.mp hw
    have hinner : inner ℝ b w.fst = inner ℝ b w₀.fst := EReal.coe_injective (hval.symm.trans hw₀Val)
    exact ⟨by rw [hd_real, hinner, sub_self], by rw [Metric.infDist_zero_of_mem hZK],
      by have h0 : C - A.adjoint w.fst - w.snd = 0 := by rw [← heq]; abel
         simp [h0]⟩

end SublevelCompactness

end Papers.arxiv_2410_22683
