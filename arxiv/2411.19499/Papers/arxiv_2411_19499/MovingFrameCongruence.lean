module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19499.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lorentzian Rigid-Motion Invariance, Homothety Scaling & Moving-Frame Congruence

Foundational rigid-motion invariance under `O(2, 1)`, homothety scaling of intrinsic rotational
surfaces with twist, and moving-frame congruence uniqueness (`intrinsicRotational_congruence`
and `intrinsicRotational_congruence_of_shapeOp`) in Lorentz–Minkowski three-space
$\mathbb{E}_1^3$, supporting the Section 3 classification theorems.

## Main declarations

- **Lorentzian orthogonal group `O(2, 1)`**: `minkowski3MetricMat`, `IsLorentzOrthogonal`,
  `isLorentzOrthogonal_iff_matrix`, `IsLorentzOrthogonal.det_sq_eq_one`,
  `IsLorentzOrthogonal.left_inv`, `IsLorentzOrthogonal.right_inv`,
  `IsLorentzOrthogonal.mul_metric_mul_transpose`, `IsLorentzOrthogonal.one`,
  `IsLorentzOrthogonal.mul`, `IsLorentzOrthogonal.lorentzCross_mulVec`.
- **Rigid motions & normal reflection**: `rigidMotion_coordPartial`, `rigidMotion_secondPartial`,
  `rigidMotion_invariants`, `rigidMotion_isIntrinsicRotationalOn`, `rigidMotion_hasTwistOn`,
  `HasTwistOn.neg_normal`.
- **Homothety scaling**: `homothety_invariants`, `HasTwistOn.homothety`.
- **Moving-frame congruence uniqueness**: `frameMat`, `frameSignMat`, `frameMat_ortho`,
  `intrinsicRotational_congruence`, `intrinsicRotational_congruence_of_shapeOp`,
  `hasTwistOn_congruence`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 3: homothety normalization (p. 9, reducing `b ≠ 0` to `b = 1` in `\label{r3}`–
  `\label{r4}`) and moving-frame congruence uniqueness (Bonnet rigidity for intrinsic rotational
  surfaces used in Theorems `\label{t33}`, and `\label{t51}`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2411_19499

/-! ### 1. Lorentzian Orthogonal Group `O(2, 1)` -/

section LorentzOrthogonal

/-- Diagonal Minkowski metric matrix `J = diag(1, 1, -1)` on `ℝ³`. -/
def minkowski3MetricMat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal minkowski3Sign

/-- Definitional unfolding of `minkowski3MetricMat`. -/
theorem minkowski3MetricMat_def :
    minkowski3MetricMat = Matrix.diagonal minkowski3Sign := by rw [minkowski3MetricMat]

/-- `minkowski3MetricMat` is symmetric. -/
theorem minkowski3MetricMat_transpose : minkowski3MetricMatᵀ = minkowski3MetricMat := by
  rw [minkowski3MetricMat_def, Matrix.diagonal_transpose]

/-- `minkowski3MetricMat` squares to the identity matrix. -/
theorem minkowski3MetricMat_mul_self : minkowski3MetricMat * minkowski3MetricMat = 1 := by
  ext i j
  rw [minkowski3MetricMat_def, Matrix.diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp

/-- `minkowski3MetricMat` has determinant `-1`. -/
theorem minkowski3MetricMat_det : minkowski3MetricMat.det = -1 := by
  rw [minkowski3MetricMat_def, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- `lorentzInner u v` written as the bilinear form `u ⬝ᵥ (J *ᵥ v)`. -/
theorem lorentzInner_eq_dotProduct_metricMat (u v : Fin 3 → ℝ) :
    lorentzInner u v = u ⬝ᵥ minkowski3MetricMat.mulVec v := by
  rw [lorentzInner_apply, dotProduct, Fin.sum_univ_three]
  simp [minkowski3MetricMat_def, Matrix.mulVec_diagonal]; ring

/-- A `3 × 3` real matrix `Q` is Lorentz-orthogonal (`Q ∈ O(2, 1)`) if `Q.mulVec` preserves
`lorentzInner` on `ℝ³`. -/
def IsLorentzOrthogonal (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ u v : Fin 3 → ℝ, lorentzInner (Q.mulVec u) (Q.mulVec v) = lorentzInner u v

/-- Definitional unfolding of `IsLorentzOrthogonal`. -/
theorem isLorentzOrthogonal_def (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    IsLorentzOrthogonal Q =
      (∀ u v : Fin 3 → ℝ, lorentzInner (Q.mulVec u) (Q.mulVec v) = lorentzInner u v) := by
  rw [IsLorentzOrthogonal]

@[simp, grind =] theorem isLorentzOrthogonal_iff {Q : Matrix (Fin 3) (Fin 3) ℝ} :
    IsLorentzOrthogonal Q ↔
      ∀ u v : Fin 3 → ℝ, lorentzInner (Q.mulVec u) (Q.mulVec v) = lorentzInner u v := Iff.rfl

private lemma dotProduct_mulVec_mulVec (Q M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    Q.mulVec u ⬝ᵥ M.mulVec (Q.mulVec v) = u ⬝ᵥ (Qᵀ * M * Q).mulVec v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Matrix characterization `Q ∈ O(2, 1) ↔ Qᵀ * J * Q = J`. -/
theorem isLorentzOrthogonal_iff_matrix {Q : Matrix (Fin 3) (Fin 3) ℝ} :
    IsLorentzOrthogonal Q ↔ Qᵀ * minkowski3MetricMat * Q = minkowski3MetricMat := by
  constructor
  · intro hQ
    ext i j
    have h1 := hQ (Pi.single i 1) (Pi.single j 1)
    rw [lorentzInner_eq_dotProduct_metricMat, lorentzInner_eq_dotProduct_metricMat,
      dotProduct_mulVec_mulVec] at h1
    simpa [Matrix.mulVec_single_one] using h1
  · intro hM u v
    rw [lorentzInner_eq_dotProduct_metricMat, lorentzInner_eq_dotProduct_metricMat,
      dotProduct_mulVec_mulVec, hM]

/-- Every `Q ∈ O(2, 1)` satisfies `det Q ^ 2 = 1`. -/
theorem IsLorentzOrthogonal.det_sq_eq_one {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : IsLorentzOrthogonal Q) : Q.det ^ 2 = 1 := by
  have hM := congr_arg Matrix.det (isLorentzOrthogonal_iff_matrix.mp hQ)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, minkowski3MetricMat_det] at hM
  linarith [show Q.det * -1 * Q.det = -(Q.det ^ 2) by ring]

/-- Every `Q ∈ O(2, 1)` is invertible with `Q⁻¹ = J * Qᵀ * J`. -/
theorem IsLorentzOrthogonal.left_inv {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : IsLorentzOrthogonal Q) :
    (minkowski3MetricMat * Qᵀ * minkowski3MetricMat) * Q = 1 := by
  calc (minkowski3MetricMat * Qᵀ * minkowski3MetricMat) * Q
      = minkowski3MetricMat * (Qᵀ * minkowski3MetricMat * Q) := by simp [Matrix.mul_assoc]
    _ = minkowski3MetricMat * minkowski3MetricMat := by rw [isLorentzOrthogonal_iff_matrix.mp hQ]
    _ = 1 := minkowski3MetricMat_mul_self

/-- Right inverse `Q * (J * Qᵀ * J) = 1` for `Q ∈ O(2, 1)`. -/
theorem IsLorentzOrthogonal.right_inv {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : IsLorentzOrthogonal Q) :
    Q * (minkowski3MetricMat * Qᵀ * minkowski3MetricMat) = 1 :=
  mul_eq_one_comm.mp hQ.left_inv

/-- `Q * J * Qᵀ = J` for `Q ∈ O(2, 1)`. -/
theorem IsLorentzOrthogonal.mul_metric_mul_transpose {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : IsLorentzOrthogonal Q) : Q * minkowski3MetricMat * Qᵀ = minkowski3MetricMat := by
  have h1 := congr_arg (fun M ↦ M * minkowski3MetricMat) hQ.right_inv
  simp only [Matrix.mul_assoc, minkowski3MetricMat_mul_self, Matrix.mul_one, Matrix.one_mul] at h1
  simpa [Matrix.mul_assoc] using h1

/-- Identity matrix is Lorentz-orthogonal. -/
theorem IsLorentzOrthogonal.one : IsLorentzOrthogonal (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [isLorentzOrthogonal_iff_matrix]; simp

/-- `O(2, 1)` is closed under matrix multiplication. -/
theorem IsLorentzOrthogonal.mul {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h₁ : IsLorentzOrthogonal Q₁) (h₂ : IsLorentzOrthogonal Q₂) :
    IsLorentzOrthogonal (Q₁ * Q₂) := fun u v ↦ by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h₁, h₂]

/-- `Q.mulVec` preserves `lorentzCross` up to `Q.det`:
`lorentzCross (Q *ᵥ u) (Q *ᵥ v) = Q.det • Q.mulVec (lorentzCross u v)`. -/
theorem IsLorentzOrthogonal.lorentzCross_mulVec {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : IsLorentzOrthogonal Q) (u v : Fin 3 → ℝ) :
    lorentzCross (Q.mulVec u) (Q.mulVec v) = Q.det • Q.mulVec (lorentzCross u v) := by
  have hinner : ∀ w : Fin 3 → ℝ,
      lorentzInner (lorentzCross (Q.mulVec u) (Q.mulVec v)) w =
        lorentzInner (Q.det • Q.mulVec (lorentzCross u v)) w := fun w ↦ by
    set w₀ := (minkowski3MetricMat * Qᵀ * minkowski3MetricMat).mulVec w
    have hw : Q.mulVec w₀ = w := by
      simp [w₀, Matrix.mulVec_mulVec, hQ.right_inv]
    rw [← hw, lorentzInner_smul_left, hQ, lorentzInner_lorentzCross_eq_det,
      lorentzInner_lorentzCross_eq_det]
    have hmat : Matrix.of ![Q.mulVec u, Q.mulVec v, Q.mulVec w₀] =
        Matrix.of ![u, v, w₀] * Qᵀ := by
      ext i j; fin_cases i <;>
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    change (Matrix.of ![Q.mulVec u, Q.mulVec v, Q.mulVec w₀]).det =
      Q.det * (Matrix.of ![u, v, w₀]).det
    rw [hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  ext i
  have hi := hinner (Pi.single i 1)
  have hval : ∀ x : Fin 3 → ℝ, lorentzInner x (Pi.single i 1) = minkowski3Sign i * x i := fun x ↦ by
    rw [lorentzInner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
    fin_cases i <;> simp
  rw [hval, hval] at hi
  have hsi : minkowski3Sign i ≠ 0 := by fin_cases i <;> norm_num
  exact mul_left_cancel₀ hsi hi

end LorentzOrthogonal

/-! ### 2. Rigid-Motion, Normal-Reflection, and Homothety Invariance -/

section RigidMotionAndHomothety

private lemma mulVec_continuousLinearMap (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ), ∀ v, L v = Q.mulVec v :=
  ⟨(Matrix.toLin' Q).toContinuousLinearMap, fun _ ↦ rfl⟩

/-- `coordPartial i` commutes with Lorentzian affine motions `p ↦ Q *ᵥ X p + c₀`. -/
theorem rigidMotion_coordPartial {Q : Matrix (Fin 3) (Fin 3) ℝ} (c₀ : Fin 3 → ℝ)
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ} (i : Fin 2)
    (hX : DifferentiableAt ℝ (fun t ↦ X (Function.update p i t)) (p i)) :
    PseudoEuclidean.coordPartial i (fun q ↦ Q.mulVec (X q) + c₀) p =
      Q.mulVec (PseudoEuclidean.coordPartial i X p) := by
  obtain ⟨L, hL⟩ := mulVec_continuousLinearMap Q
  have h1 : HasDerivAt (fun t ↦ L (X (Function.update p i t)) + c₀)
      (L (deriv (fun t ↦ X (Function.update p i t)) (p i))) (p i) :=
    (L.hasFDerivAt.comp_hasDerivAt (p i) hX.hasDerivAt).add_const c₀
  have h2 : HasDerivAt (fun t ↦ Q.mulVec (X (Function.update p i t)) + c₀)
      (Q.mulVec (PseudoEuclidean.coordPartial i X p)) (p i) := by
    simpa [hL, PseudoEuclidean.coordPartial_def] using h1
  exact h2.coordPartial_eq

/-- `secondPartial i j` commutes with Lorentzian affine motions `p ↦ Q *ᵥ X p + c₀` on an open
set `U` where `X` is `C²`. -/
theorem rigidMotion_secondPartial {Q : Matrix (Fin 3) (Fin 3) ℝ} (c₀ : Fin 3 → ℝ)
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) {X : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hX : ContDiffOn ℝ 2 X U) {p : Fin 2 → ℝ} (hp : p ∈ U) (i j : Fin 2) :
    PseudoEuclidean.secondPartial i j (fun q ↦ Q.mulVec (X q) + c₀) p =
      Q.mulVec (PseudoEuclidean.secondPartial i j X p) := by
  have hslice_diff : ∀ q ∈ U, DifferentiableAt ℝ (fun t ↦ X (Function.update q j t)) (q j) := by
    intro q hq
    have hdiff := (hX.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    have hupd : HasDerivAt (fun t : ℝ ↦ Function.update q j t) (Pi.single j 1) (q j) := by
      rw [hasDerivAt_pi]; intro k; by_cases hk : k = j
      · subst hk; simpa using hasDerivAt_id' (q k)
      · simpa [hk] using hasDerivAt_const (q j) (q k)
    have hf' : HasFDerivAt X (fderiv ℝ X q) (Function.update q j (q j)) := by
      simpa [Function.update_eq_self] using hdiff.hasFDerivAt
    exact (hf'.comp_hasDerivAt (q j) hupd).differentiableAt
  have hev : PseudoEuclidean.coordPartial j (fun q ↦ Q.mulVec (X q) + c₀) =ᶠ[nhds p]
      fun q ↦ Q.mulVec (PseudoEuclidean.coordPartial j X q) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact rigidMotion_coordPartial c₀ j (hslice_diff q hq)
  have hj_c1 : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial j X) U := by
    have heq : ∀ q ∈ U, PseudoEuclidean.coordPartial j X q =
        fderivWithin ℝ X U q (Pi.single j 1) := fun q hq ↦ by
      have hdiff := (hX.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
      rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hq) hdiff]
      have hupd : HasDerivAt (fun t : ℝ ↦ Function.update q j t) (Pi.single j 1) (q j) := by
        rw [hasDerivAt_pi]; intro k; by_cases hk : k = j
        · subst hk; simpa using hasDerivAt_id' (q k)
        · simpa [hk] using hasDerivAt_const (q j) (q k)
      have hf' : HasFDerivAt X (fderiv ℝ X q) (Function.update q j (q j)) := by
        simpa [Function.update_eq_self] using hdiff.hasFDerivAt
      exact (hf'.comp_hasDerivAt (q j) hupd).coordPartial_eq
    exact ((hX.fderivWithin hU.uniqueDiffOn (m := 1) (by decide)).clm_apply
      contDiffOn_const).congr heq
  have hdiff_j : DifferentiableAt ℝ (fun t ↦ PseudoEuclidean.coordPartial j X
      (Function.update p i t)) (p i) := by
    have hdiff := (hj_c1.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hupd : HasDerivAt (fun t : ℝ ↦ Function.update p i t) (Pi.single i 1) (p i) := by
      rw [hasDerivAt_pi]; intro k; by_cases hk : k = i
      · subst hk; simpa using hasDerivAt_id' (p k)
      · simpa [hk] using hasDerivAt_const (p i) (p k)
    have hf' : HasFDerivAt (PseudoEuclidean.coordPartial j X)
        (fderiv ℝ (PseudoEuclidean.coordPartial j X) p) (Function.update p i (p i)) := by
      simpa [Function.update_eq_self] using hdiff.hasFDerivAt
    exact (hf'.comp_hasDerivAt (p i) hupd).differentiableAt
  rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_congr_of_nhds hev]
  simpa [PseudoEuclidean.secondPartial_def] using
    rigidMotion_coordPartial (Q := Q) (0 : Fin 3 → ℝ) (X := PseudoEuclidean.coordPartial j X) i
      hdiff_j

/-- Lorentzian rigid motions preserve `firstFundForm`, `secondFundForm`, `shapeOp`, `meanCurv`,
and `IsUnitNormalAt` on an open set `U` where `X` is `C²`. -/
theorem rigidMotion_invariants {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsLorentzOrthogonal Q)
    (c₀ : Fin 3 → ℝ) {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hX : ContDiffOn ℝ 2 X U) {p : Fin 2 → ℝ} (hp : p ∈ U) :
    let Y : (Fin 2 → ℝ) → Fin 3 → ℝ := fun q ↦ Q.mulVec (X q) + c₀
    let M : (Fin 2 → ℝ) → Fin 3 → ℝ := fun q ↦ Q.mulVec (N q)
    PseudoEuclidean.firstFundForm minkowski3Sign Y p =
        PseudoEuclidean.firstFundForm minkowski3Sign X p ∧
      PseudoEuclidean.secondFundForm minkowski3Sign Y M p =
        PseudoEuclidean.secondFundForm minkowski3Sign X N p ∧
      PseudoEuclidean.shapeOp minkowski3Sign Y M p =
        PseudoEuclidean.shapeOp minkowski3Sign X N p ∧
      PseudoEuclidean.meanCurv minkowski3Sign Y M p =
        PseudoEuclidean.meanCurv minkowski3Sign X N p := by
  intro Y M
  have hdiff_i : ∀ i : Fin 2, DifferentiableAt ℝ (fun t ↦ X (Function.update p i t)) (p i) := by
    intro i
    have hdiff := (hX.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hupd : HasDerivAt (fun t : ℝ ↦ Function.update p i t) (Pi.single i 1) (p i) := by
      rw [hasDerivAt_pi]; intro k; by_cases hk : k = i
      · subst hk; simpa using hasDerivAt_id' (p k)
      · simpa [hk] using hasDerivAt_const (p i) (p k)
    have hf' : HasFDerivAt X (fderiv ℝ X p) (Function.update p i (p i)) := by
      simpa [Function.update_eq_self] using hdiff.hasFDerivAt
    exact (hf'.comp_hasDerivAt (p i) hupd).differentiableAt
  have hI : PseudoEuclidean.firstFundForm minkowski3Sign Y p =
      PseudoEuclidean.firstFundForm minkowski3Sign X p := by
    ext i j
    dsimp only [Y]
    rw [PseudoEuclidean.firstFundForm_apply, PseudoEuclidean.firstFundForm_apply,
      ← lorentzInner_def, ← lorentzInner_def,
      rigidMotion_coordPartial c₀ i (hdiff_i i), rigidMotion_coordPartial c₀ j (hdiff_i j), hQ]
  have hII : PseudoEuclidean.secondFundForm minkowski3Sign Y M p =
      PseudoEuclidean.secondFundForm minkowski3Sign X N p := by
    ext i j
    dsimp only [Y, M]
    rw [PseudoEuclidean.secondFundForm_apply, PseudoEuclidean.secondFundForm_apply,
      ← lorentzInner_def, ← lorentzInner_def, rigidMotion_secondPartial c₀ hU hX hp i j, hQ]
  have hS : PseudoEuclidean.shapeOp minkowski3Sign Y M p =
      PseudoEuclidean.shapeOp minkowski3Sign X N p := by
    rw [PseudoEuclidean.shapeOp_def, PseudoEuclidean.shapeOp_def, hI, hII]
  have hH : PseudoEuclidean.meanCurv minkowski3Sign Y M p =
      PseudoEuclidean.meanCurv minkowski3Sign X N p := by
    rw [PseudoEuclidean.meanCurv_def, PseudoEuclidean.meanCurv_def, hS, ← lorentzInner_def,
      ← lorentzInner_def, hQ]
  exact ⟨hI, hII, hS, hH⟩

/-- Lorentzian rigid motions preserve `IsIntrinsicRotationalOn`. -/
theorem rigidMotion_isIntrinsicRotationalOn {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : IsLorentzOrthogonal Q) (c₀ : Fin 3 → ℝ) {X : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ} (h : IsIntrinsicRotationalOn X I J ρ δ ε) :
    IsIntrinsicRotationalOn (fun p ↦ Q.mulVec (X p) + c₀) I J ρ δ ε := by
  obtain ⟨L, hL⟩ := mulVec_continuousLinearMap Q
  have hY3 : ContDiffOn ℝ 3 (fun p ↦ Q.mulVec (X p) + c₀) (rectDomain I J) :=
    ((L.contDiff.comp_contDiffOn h.contDiffOn_X).add (contDiffOn_const (c := c₀))).congr
      fun p _ ↦ by simp [hL]
  refine ⟨h.isOpenInterval_left, h.isOpenInterval_right, hY3, h.contDiffOn_rho,
    fun u hu ↦ h.rho_pos hu, h.delta_sq_eq_one, h.eps_sq_eq_one, h.not_both_neg_one,
    fun p hp ↦ ?_⟩
  rw [(rigidMotion_invariants hQ c₀ h.isOpen_rectDomain (h.contDiffOn_X.of_le (by decide)) hp
    (N := fun _ ↦ 0)).1, h.firstFundForm_eq hp]

/-- Lorentzian rigid motions preserve `HasTwistOn`. -/
theorem rigidMotion_hasTwistOn {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsLorentzOrthogonal Q)
    (c₀ : Fin 3 → ℝ) {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ}
    {δ ε : ℝ} (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) :
    HasTwistOn (fun p ↦ Q.mulVec (X p) + c₀) (fun p ↦ Q.mulVec (N p)) I J ρ δ ε α lam1 lam2 := by
  obtain ⟨L, hL⟩ := mulVec_continuousLinearMap Q
  have hM2 : ContDiffOn ℝ 2 (fun p ↦ Q.mulVec (N p)) (rectDomain I J) :=
    (L.contDiff.comp_contDiffOn h.contDiffOn_N).congr fun p _ ↦ by simp [hL]
  have hX2 : ContDiffOn ℝ 2 X (rectDomain I J) :=
    h.isIntrinsicRotational.contDiffOn_X.of_le (by decide)
  have hU := h.isIntrinsicRotational.isOpen_rectDomain
  refine ⟨rigidMotion_isIntrinsicRotationalOn hQ c₀ h.isIntrinsicRotational, fun p hp ↦ ?_,
    hM2, h.contDiff_alpha, fun p hp ↦ ?_⟩
  · have hNp := h.isUnitNormalAt hp
    refine ⟨by rw [← lorentzInner_def, hQ]; exact hNp.signedInner_sq_eq_one, fun i ↦ ?_⟩
    have hdiff_i : DifferentiableAt ℝ (fun t ↦ X (Function.update p i t)) (p i) := by
      have hdiff := (hX2.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
      have hupd : HasDerivAt (fun t : ℝ ↦ Function.update p i t) (Pi.single i 1) (p i) := by
        rw [hasDerivAt_pi]; intro k; by_cases hk : k = i
        · subst hk; simpa using hasDerivAt_id' (p k)
        · simpa [hk] using hasDerivAt_const (p i) (p k)
      have hf' : HasFDerivAt X (fderiv ℝ X p) (Function.update p i (p i)) := by
        simpa [Function.update_eq_self] using hdiff.hasFDerivAt
      exact (hf'.comp_hasDerivAt (p i) hupd).differentiableAt
    rw [← lorentzInner_def, rigidMotion_coordPartial c₀ i hdiff_i, hQ, lorentzInner_def]
    exact hNp.orthogonal i
  · rw [(rigidMotion_invariants hQ c₀ hU hX2 hp (N := N)).2.2.1, h.shapeOp_eq hp]

/-- Reflecting the normal field `N ↦ -N` preserves `HasTwistOn` while negating principal
curvatures `(λ₁, λ₂) ↦ (-λ₁, -λ₂)`. -/
theorem HasTwistOn.neg_normal {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ α lam1 lam2 : ℝ → ℝ} {δ ε : ℝ} (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) :
    HasTwistOn X (-N) I J ρ δ ε α (fun u ↦ -lam1 u) (fun u ↦ -lam2 u) := by
  refine ⟨h.isIntrinsicRotational,
    fun p hp ↦ PseudoEuclidean.isUnitNormalAt_neg.mpr (h.isUnitNormalAt hp),
    h.contDiffOn_N.neg, h.contDiff_alpha, fun p hp ↦ ?_⟩
  rw [PseudoEuclidean.shapeOp_neg, h.shapeOp_eq hp]
  have hdiag : Matrix.diagonal ![-lam1 (p 0), -lam2 (p 0)] =
      -Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  split_ifs <;> rw [hdiag, Matrix.mul_neg, Matrix.neg_mul]

/-- Homothety scaling `X ↦ s • X` (`s > 0`) scales `firstFundForm` by `s²`, `secondFundForm` by
`s`, `shapeOp` by `s⁻¹`, and `meanCurv` by `s⁻¹`. -/
theorem homothety_invariants {s : ℝ} (hs : s ≠ 0) {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (p : Fin 2 → ℝ) :
    PseudoEuclidean.firstFundForm minkowski3Sign (fun q ↦ s • X q) p =
        s ^ 2 • PseudoEuclidean.firstFundForm minkowski3Sign X p ∧
      PseudoEuclidean.secondFundForm minkowski3Sign (fun q ↦ s • X q) N p =
        s • PseudoEuclidean.secondFundForm minkowski3Sign X N p ∧
      PseudoEuclidean.shapeOp minkowski3Sign (fun q ↦ s • X q) N p =
        s⁻¹ • PseudoEuclidean.shapeOp minkowski3Sign X N p ∧
      PseudoEuclidean.meanCurv minkowski3Sign (fun q ↦ s • X q) N p =
        s⁻¹ * PseudoEuclidean.meanCurv minkowski3Sign X N p := by
  have hcp : ∀ i : Fin 2, PseudoEuclidean.coordPartial i (fun q ↦ s • X q) p =
      s • PseudoEuclidean.coordPartial i X p := fun i ↦ PseudoEuclidean.coordPartial_smul i s X p
  have hsp : ∀ i j : Fin 2, PseudoEuclidean.secondPartial i j (fun q ↦ s • X q) p =
      s • PseudoEuclidean.secondPartial i j X p := fun i j ↦ by
    have heq : PseudoEuclidean.coordPartial j (fun q ↦ s • X q) =
        fun q ↦ s • PseudoEuclidean.coordPartial j X q := by
      ext q a; exact congr_fun (PseudoEuclidean.coordPartial_smul j s X q) a
    rw [PseudoEuclidean.secondPartial_def, heq, PseudoEuclidean.coordPartial_smul,
      ← PseudoEuclidean.secondPartial_def]
  have hI : PseudoEuclidean.firstFundForm minkowski3Sign (fun q ↦ s • X q) p =
      s ^ 2 • PseudoEuclidean.firstFundForm minkowski3Sign X p := by
    ext i j
    simp only [PseudoEuclidean.firstFundForm_apply, Matrix.smul_apply, smul_eq_mul,
      ← lorentzInner_def, hcp, lorentzInner_smul_left, lorentzInner_smul_right]; ring
  have hII : PseudoEuclidean.secondFundForm minkowski3Sign (fun q ↦ s • X q) N p =
      s • PseudoEuclidean.secondFundForm minkowski3Sign X N p := by
    ext i j
    simp only [PseudoEuclidean.secondFundForm_apply, Matrix.smul_apply, smul_eq_mul,
      ← lorentzInner_def, hsp, lorentzInner_smul_left]
  have hS : PseudoEuclidean.shapeOp minkowski3Sign (fun q ↦ s • X q) N p =
      s⁻¹ • PseudoEuclidean.shapeOp minkowski3Sign X N p := by
    have hinv : (s ^ 2 • PseudoEuclidean.firstFundForm minkowski3Sign X p)⁻¹ =
        (s ^ 2)⁻¹ • (PseudoEuclidean.firstFundForm minkowski3Sign X p)⁻¹ := by
      rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, Matrix.adjugate_smul, Fintype.card_fin]
      simp only [Nat.reduceSub, pow_one, Ring.inverse_eq_inv', _root_.mul_inv_rev, smul_smul]
      congr 1; field_simp [hs]
    rw [PseudoEuclidean.shapeOp_def, PseudoEuclidean.shapeOp_def, hI, hII, hinv,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; field_simp [hs]
  have hH : PseudoEuclidean.meanCurv minkowski3Sign (fun q ↦ s • X q) N p =
      s⁻¹ * PseudoEuclidean.meanCurv minkowski3Sign X N p := by
    rw [PseudoEuclidean.meanCurv_def, PseudoEuclidean.meanCurv_def, hS, Matrix.trace_smul,
      smul_eq_mul]; ring
  exact ⟨hI, hII, hS, hH⟩

/-- Homothety scaling (`s > 0`) preserves `HasTwistOn`, scaling `ρ ↦ s * ρ` and
`(λ₁, λ₂) ↦ (s⁻¹ * λ₁, s⁻¹ * λ₂)`. -/
theorem HasTwistOn.homothety {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ α lam1 lam2 : ℝ → ℝ} {δ ε : ℝ} (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    {s : ℝ} (hs : 0 < s) :
    HasTwistOn (fun p ↦ s • X p) N I J (fun u ↦ s * ρ u) δ ε α
      (fun u ↦ s⁻¹ * lam1 u) (fun u ↦ s⁻¹ * lam2 u) := by
  have hsne : s ≠ 0 := hs.ne'
  refine ⟨⟨h.isIntrinsicRotational.isOpenInterval_left,
      h.isIntrinsicRotational.isOpenInterval_right,
      h.isIntrinsicRotational.contDiffOn_X.const_smul s,
      contDiffOn_const.mul h.isIntrinsicRotational.contDiffOn_rho,
      fun u hu ↦ mul_pos hs (h.isIntrinsicRotational.rho_pos hu),
      h.isIntrinsicRotational.delta_sq_eq_one, h.isIntrinsicRotational.eps_sq_eq_one,
      h.isIntrinsicRotational.not_both_neg_one, fun p hp ↦ ?_⟩,
    fun p hp ↦ ?_, h.contDiffOn_N, h.contDiff_alpha, fun p hp ↦ ?_⟩
  · rw [(homothety_invariants hsne p (X := X) (N := N)).1,
      h.isIntrinsicRotational.firstFundForm_eq hp, smul_smul]; congr 1; ring
  · have hNp := h.isUnitNormalAt hp
    refine ⟨hNp.signedInner_sq_eq_one, fun i ↦ ?_⟩
    rw [PseudoEuclidean.coordPartial_smul, PseudoEuclidean.signedInner_smul_left,
      hNp.orthogonal i, mul_zero]
  · rw [(homothety_invariants hsne p (X := X) (N := N)).2.2.1, h.shapeOp_eq hp]
    have hdiag : Matrix.diagonal ![s⁻¹ * lam1 (p 0), s⁻¹ * lam2 (p 0)] =
        s⁻¹ • Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    split_ifs <;> simp [hdiag]

end RigidMotionAndHomothety

/-! ### 3. Moving-Frame Congruence Uniqueness (Bonnet Rigidity) -/

section MovingFrameCongruence

/-- Column moving-frame matrix `[U(p) | V(p) | N(p)] : Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def frameMat (X N : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match c with
    | 0 => unitFrameU X ρ p r
    | 1 => unitFrameV X ρ p r
    | 2 => N p r

/-- Definitional unfolding of `frameMat`. -/
theorem frameMat_def (X N : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    frameMat X N ρ p = Matrix.of fun r c ↦ match c with
      | 0 => unitFrameU X ρ p r
      | 1 => unitFrameV X ρ p r
      | 2 => N p r := by unfold frameMat; rfl

/-- Column `0` of `frameMat` is `unitFrameU`. -/
theorem frameMat_mulVec_e0 (X N : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    (frameMat X N ρ p).mulVec (Pi.single 0 1) = unitFrameU X ρ p := by
  ext r; simp [frameMat_def]

/-- Column `1` of `frameMat` is `unitFrameV`. -/
theorem frameMat_mulVec_e1 (X N : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    (frameMat X N ρ p).mulVec (Pi.single 1 1) = unitFrameV X ρ p := by
  ext r; simp [frameMat_def]

/-- Column `2` of `frameMat` is `N p`. -/
theorem frameMat_mulVec_e2 (X N : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    (frameMat X N ρ p).mulVec (Pi.single 2 1) = N p := by
  ext r; simp [frameMat_def]

/-- Diagonal frame-signature matrix `D_η = diag(δ, ε, -(δ * ε))`. -/
def frameSignMat (δ ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![δ, ε, -(δ * ε)]

/-- Definitional unfolding of `frameSignMat`. -/
theorem frameSignMat_def (δ ε : ℝ) :
    frameSignMat δ ε = Matrix.diagonal ![δ, ε, -(δ * ε)] := by rw [frameSignMat]

private lemma frameSignMat_mul_self {δ ε : ℝ} (hδ : δ ^ 2 = 1) (hε : ε ^ 2 = 1) :
    frameSignMat δ ε * frameSignMat δ ε = 1 := by
  ext i j
  rw [frameSignMat_def, Matrix.diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [← sq, hδ, hε, mul_pow]

/-- Pseudo-orthogonality of the moving-frame matrix: `Fᵀ * J * F = diag(δ, ε, -(δ * ε))`. -/
theorem frameMat_ortho {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ}
    (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J)
    (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p) :
    (frameMat X N ρ p)ᵀ * minkowski3MetricMat * frameMat X N ρ p = frameSignMat δ ε := by
  obtain ⟨hU, hUV, hV⟩ := h.unitFrame_inner hp
  have hNN := h.isUnitNormalAt_lorentzInner_self hp hN
  have hUN : lorentzInner (unitFrameU X ρ p) (N p) = 0 := by
    rw [unitFrameU_def, lorentzInner_smul_left, lorentzInner_def, hN.orthogonal 0, mul_zero]
  have hVN : lorentzInner (unitFrameV X ρ p) (N p) = 0 := by
    rw [unitFrameV_def, lorentzInner_smul_left, lorentzInner_def, hN.orthogonal 1, mul_zero]
  ext a b
  have hentry : ((frameMat X N ρ p)ᵀ * minkowski3MetricMat * frameMat X N ρ p) a b =
      lorentzInner (fun r ↦ frameMat X N ρ p r a) (fun r ↦ frameMat X N ρ p r b) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three, lorentzInner_apply]
    simp [Matrix.mul_apply, minkowski3MetricMat_def, Matrix.diagonal_apply]
    ring
  rw [hentry, frameSignMat_def]
  fin_cases a <;> fin_cases b
  · simpa [frameMat_def] using hU
  · simpa [frameMat_def] using hUV
  · simpa [frameMat_def] using hUN
  · rw [lorentzInner_comm]; simpa [frameMat_def] using hUV
  · simpa [frameMat_def] using hV
  · simpa [frameMat_def] using hVN
  · rw [lorentzInner_comm]; simpa [frameMat_def] using hUN
  · rw [lorentzInner_comm]; simpa [frameMat_def] using hVN
  · simpa [frameMat_def] using hNN

private lemma frameMat_left_inv {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ}
    {δ ε : ℝ} (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p) :
    (frameSignMat δ ε * (frameMat X N ρ p)ᵀ * minkowski3MetricMat) * frameMat X N ρ p = 1 := by
  calc (frameSignMat δ ε * (frameMat X N ρ p)ᵀ * minkowski3MetricMat) * frameMat X N ρ p
      = frameSignMat δ ε * ((frameMat X N ρ p)ᵀ * minkowski3MetricMat * frameMat X N ρ p) := by
        simp [Matrix.mul_assoc]
    _ = frameSignMat δ ε * frameSignMat δ ε := by rw [frameMat_ortho h hp hN]
    _ = 1 := frameSignMat_mul_self h.delta_sq_eq_one h.eps_sq_eq_one

private lemma frameMat_right_inv {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ}
    {δ ε : ℝ} (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p) :
    frameMat X N ρ p * (frameSignMat δ ε * (frameMat X N ρ p)ᵀ * minkowski3MetricMat) = 1 :=
  mul_eq_one_comm.mp (frameMat_left_inv h hp hN)

/-- Connection 1-form matrix `P_0` along coordinate `0` (`u`) in the basis `{U, V, N}`:
`∂_0 F = F * P_0`. -/
private noncomputable def frameConnMat0 (ρ : ℝ → ℝ) (δ ε : ℝ)
    (hII : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![0, 0, -(δ / ρ u * hII 0 0)],
    ![0, 0, -(ε / ρ u * hII 1 0)],
    ![-(δ * ε * hII 0 0 / ρ u), -(δ * ε * hII 0 1 / ρ u), 0]]

/-- Connection 1-form matrix `P_1` along coordinate `1` (`v`) in the basis `{U, V, N}`:
`∂_1 F = F * P_1`. -/
private noncomputable def frameConnMat1 (ρ : ℝ → ℝ) (δ ε : ℝ)
    (hII : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![0, -(δ * ε * (deriv ρ u / ρ u)), -(δ / ρ u * hII 0 1)],
    ![deriv ρ u / ρ u, 0, -(ε / ρ u * hII 1 1)],
    ![-(δ * ε * hII 1 0 / ρ u), -(δ * ε * hII 1 1 / ρ u), 0]]

private lemma frameConnMat0_skew {ρ : ℝ → ℝ} {δ ε : ℝ} {hII : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : hII 1 0 = hII 0 1) (u : ℝ) :
    frameConnMat0 ρ δ ε hII u * frameSignMat δ ε +
      frameSignMat δ ε * (frameConnMat0 ρ δ ε hII u)ᵀ = 0 := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    frameSignMat_def, frameConnMat0]
  fin_cases i <;> fin_cases j <;> simp [hsym] <;> ring

private lemma frameConnMat1_skew {ρ : ℝ → ℝ} {δ ε : ℝ} {hII : Matrix (Fin 2) (Fin 2) ℝ}
    (hε : ε ^ 2 = 1) (hsym : hII 1 0 = hII 0 1) (u : ℝ) :
    frameConnMat1 ρ δ ε hII u * frameSignMat δ ε +
      frameSignMat δ ε * (frameConnMat1 ρ δ ε hII u)ᵀ = 0 := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    frameSignMat_def, frameConnMat1]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, Nat.succ_eq_add_one, Nat.reduceAdd, ne_eq, zero_ne_one, one_ne_zero,
      Fin.reduceEq, not_false_eq_true, Matrix.diagonal_apply_ne, Matrix.diagonal_apply_eq,
      Matrix.transpose_apply, Matrix.zero_apply, hsym, mul_zero, zero_mul, add_zero, zero_add,
      neg_mul, mul_neg, neg_zero, neg_neg] <;>
    first | (ring; done) | linear_combination -(deriv ρ u / ρ u * δ) * hε

private lemma hasDerivAt_frameMat_entry {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ : ℝ → ℝ} {δ ε : ℝ} (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ q ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N q)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J)
    (k : Fin 2) (r c : Fin 3) :
    HasDerivAt (fun t ↦ frameMat X N ρ (Function.update p k t) r c)
      ((frameMat X N ρ p *
        if k = 0 then
          frameConnMat0 ρ δ ε (PseudoEuclidean.secondFundForm minkowski3Sign X N p) (p 0)
        else
          frameConnMat1 ρ δ ε (PseudoEuclidean.secondFundForm minkowski3Sign X N p) (p 0)) r c)
      (p k) := by
  have hU := h.isOpen_rectDomain
  have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  have hρp : ContDiffOn ℝ 2 (fun q : Fin 2 → ℝ ↦ ρ (q 0)) (rectDomain I J) :=
    h.contDiffOn_rho.comp (contDiff_fin2_proj 0).contDiffOn fun q hq ↦ hq.1
  have hinv : ContDiffOn ℝ 2 (fun q : Fin 2 → ℝ ↦ 1 / ρ (q 0)) (rectDomain I J) :=
    contDiffOn_const.div hρp fun q hq ↦ (h.rho_pos hq.1).ne'
  have hU_c2 : ContDiffOn ℝ 2 (unitFrameU X ρ) (rectDomain I J) :=
    (hinv.smul (h.coordPartial_contDiffOn 0)).congr fun _ _ ↦ unitFrameU_def _ _ _
  have hV_c2 : ContDiffOn ℝ 2 (unitFrameV X ρ) (rectDomain I J) :=
    (hinv.smul (h.coordPartial_contDiffOn 1)).congr fun _ _ ↦ unitFrameV_def _ _ _
  have hslice_col : ∀ f : (Fin 2 → ℝ) → Fin 3 → ℝ, ContDiffOn ℝ 2 f (rectDomain I J) →
      HasDerivAt (fun t ↦ f (Function.update p k t) r) (PseudoEuclidean.coordPartial k f p r)
        (p k) := fun f hf ↦ by
    have hdiff := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hupd : HasDerivAt (fun t : ℝ ↦ Function.update p k t) (Pi.single k 1) (p k) := by
      rw [hasDerivAt_pi]; intro j; by_cases hj : j = k
      · subst hj; simpa using hasDerivAt_id' (p j)
      · simpa [hj] using hasDerivAt_const (p k) (p j)
    have hf' : HasFDerivAt f (fderiv ℝ f p) (Function.update p k (p k)) := by
      simpa [Function.update_eq_self] using hdiff.hasFDerivAt
    have h1 := hf'.comp_hasDerivAt (p k) hupd
    rw [← h1.coordPartial_eq] at h1
    exact (hasDerivAt_pi.mp h1) r
  obtain ⟨hg00, hg01, hg10, hg11⟩ := h.coordPartial_unitFrame_gauss hp (hN p hp)
  have hN0 := coordPartial_zero_normal h hN hNdiff hp
  have hN1 := coordPartial_one_normal h hN hNdiff hp
  obtain ⟨hS00, hS01, hS10, hS11⟩ := h.shapeOp_entries (N := N) hp
  have hX0 : PseudoEuclidean.coordPartial 0 X p = ρ (p 0) • unitFrameU X ρ p := by
    rw [unitFrameU_def, smul_smul, mul_one_div_cancel hρ, one_smul]
  have hX1 : PseudoEuclidean.coordPartial 1 X p = ρ (p 0) • unitFrameV X ρ p := by
    rw [unitFrameV_def, smul_smul, mul_one_div_cancel hρ, one_smul]
  have hcol0 : (fun t ↦ frameMat X N ρ (Function.update p k t) r 0) =
      fun t ↦ unitFrameU X ρ (Function.update p k t) r := funext fun t ↦ by simp [frameMat_def]
  have hcol1 : (fun t ↦ frameMat X N ρ (Function.update p k t) r 1) =
      fun t ↦ unitFrameV X ρ (Function.update p k t) r := funext fun t ↦ by simp [frameMat_def]
  have hcol2 : (fun t ↦ frameMat X N ρ (Function.update p k t) r 2) =
      fun t ↦ N (Function.update p k t) r := funext fun t ↦ by simp [frameMat_def]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
    · rw [hcol0]; refine (hslice_col (unitFrameU X ρ) hU_c2).congr_deriv ?_
      rw [hg00, Matrix.mul_apply, Fin.sum_univ_three]; simp [frameMat_def, frameConnMat0]; ring
    · rw [hcol1]; refine (hslice_col (unitFrameV X ρ) hV_c2).congr_deriv ?_
      rw [hg01, Matrix.mul_apply, Fin.sum_univ_three]; simp [frameMat_def, frameConnMat0]; ring
    · rw [hcol2]; refine (hslice_col N hNdiff).congr_deriv ?_
      rw [hN0, hS00, hS10, hX0, hX1, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [frameMat_def, frameConnMat0, Matrix.of_apply, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, ↓reduceIte]
      field_simp [hρ]; ring
  · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
    · rw [hcol0]; refine (hslice_col (unitFrameU X ρ) hU_c2).congr_deriv ?_
      rw [hg10, Matrix.mul_apply, Fin.sum_univ_three]
      simp [frameMat_def, frameConnMat1, sub_eq_add_neg]; ring
    · rw [hcol1]; refine (hslice_col (unitFrameV X ρ) hV_c2).congr_deriv ?_
      rw [hg11, Matrix.mul_apply, Fin.sum_univ_three]
      simp [frameMat_def, frameConnMat1, sub_eq_add_neg]; ring
    · rw [hcol2]; refine (hslice_col N hNdiff).congr_deriv ?_
      rw [hN1, hS01, hS11, hX0, hX1, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [frameMat_def, frameConnMat1, Matrix.of_apply, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      field_simp [hρ]; ring

private lemma is_const_scalar_on_openInterval {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hf : ∀ u ∈ I, HasDerivAt f 0 u) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) : f u₁ = f u₂ := by
  refine hI.convex.is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_) hu₁ hu₂
  rw [fderivWithin_eq_fderiv (hI.isOpen.uniqueDiffWithinAt hx) (hf x hx).differentiableAt]
  ext
  have h1 : fderiv ℝ f x 1 = deriv f x := rfl
  simp [h1, (hf x hx).deriv]

private lemma mul4_transpose_apply (A B C D : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (A * B * Cᵀ * D) i j =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (A i a * B a b) * (C c b * D c j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- Moving-frame congruence uniqueness (Bonnet rigidity for intrinsic rotational surfaces):
If `(X, N)` and `(Y, M)` are intrinsic rotational surfaces on `rectDomain I J` with the same
conformal factor `ρ`, signs `(δ, ε)`, and second fundamental form `II_X = II_Y`, then there exist
`Q ∈ O(2, 1)` and `c₀ ∈ ℝ³` such that `Y = Q *ᵥ X + c₀` and `M = Q *ᵥ N` on `rectDomain I J`. -/
theorem intrinsicRotational_congruence {X N Y M : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ : ℝ → ℝ} {δ ε : ℝ} (hX : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hY : IsIntrinsicRotationalOn Y I J ρ δ ε)
    (hN : ∀ p ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p)
    (hM : ∀ p ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign Y M p)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) (hMdiff : ContDiffOn ℝ 2 M (rectDomain I J))
    (hII : ∀ p ∈ rectDomain I J,
      PseudoEuclidean.secondFundForm minkowski3Sign X N p =
        PseudoEuclidean.secondFundForm minkowski3Sign Y M p) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ), IsLorentzOrthogonal Q ∧
      (∀ p ∈ rectDomain I J, Y p = Q.mulVec (X p) + c₀) ∧
      (∀ p ∈ rectDomain I J, M p = Q.mulVec (N p)) := by
  have hI := hX.isOpenInterval_left; have hJ := hX.isOpenInterval_right
  set D := frameSignMat δ ε
  set R : (Fin 2 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun p ↦ frameMat Y M ρ p * D * (frameMat X N ρ p)ᵀ * minkowski3MetricMat
  have hR_deriv : ∀ p ∈ rectDomain I J, ∀ (k : Fin 2) (i j : Fin 3),
      HasDerivAt (fun t ↦ R (Function.update p k t) i j) 0 (p k) := by
    intro p hp k i j
    set P : Matrix (Fin 3) (Fin 3) ℝ :=
      if k = 0 then
        frameConnMat0 ρ δ ε (PseudoEuclidean.secondFundForm minkowski3Sign X N p) (p 0)
      else
        frameConnMat1 ρ δ ε (PseudoEuclidean.secondFundForm minkowski3Sign X N p) (p 0)
    have hP_skew : P * D + D * Pᵀ = 0 := by
      have hsym := (shapeOp_offDiag_relation (N := N) hX hp).1
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · exact frameConnMat0_skew hsym (p 0)
      · exact frameConnMat1_skew hX.eps_sq_eq_one hsym (p 0)
    have hdX : ∀ r c : Fin 3, HasDerivAt (fun t ↦ frameMat X N ρ (Function.update p k t) r c)
        ((frameMat X N ρ p * P) r c) (p k) :=
      fun r c ↦ hasDerivAt_frameMat_entry hX hN hNdiff hp k r c
    have hdY : ∀ r c : Fin 3, HasDerivAt (fun t ↦ frameMat Y M ρ (Function.update p k t) r c)
        ((frameMat Y M ρ p * P) r c) (p k) := fun r c ↦ by
      have h1 := hasDerivAt_frameMat_entry hY hM hMdiff hp k r c
      rwa [← hII p hp] at h1
    have hR_eq : ∀ q : Fin 2 → ℝ, R q i j =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (frameMat Y M ρ q i a * D a b) * (frameMat X N ρ q c b * minkowski3MetricMat c j) :=
      fun q ↦ mul4_transpose_apply (frameMat Y M ρ q) D (frameMat X N ρ q) minkowski3MetricMat i j
    have hsum : HasDerivAt (fun t ↦ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (frameMat Y M ρ (Function.update p k t) i a * D a b) *
          (frameMat X N ρ (Function.update p k t) c b * minkowski3MetricMat c j))
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (((frameMat Y M ρ p * P) i a * D a b) *
              (frameMat X N ρ p c b * minkowski3MetricMat c j) +
            (frameMat Y M ρ p i a * D a b) *
              ((frameMat X N ρ p * P) c b * minkowski3MetricMat c j))) (p k) := by
      refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
        HasDerivAt.fun_sum fun c _ ↦ ?_
      have h1 := ((hdY i a).mul_const (D a b)).fun_mul
        ((hdX c b).mul_const (minkowski3MetricMat c j))
      simpa [Function.update_eq_self] using h1
    have hzero : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (((frameMat Y M ρ p * P) i a * D a b) *
            (frameMat X N ρ p c b * minkowski3MetricMat c j) +
          (frameMat Y M ρ p i a * D a b) *
            ((frameMat X N ρ p * P) c b * minkowski3MetricMat c j))) = 0 := by
      have hmat_id : (frameMat Y M ρ p * (P * D + D * Pᵀ) * (frameMat X N ρ p)ᵀ *
          minkowski3MetricMat) i j = 0 := by
        rw [hP_skew, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply]
      rw [← hmat_id, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_apply]
      have hterm1 : (frameMat Y M ρ p * (P * D) * (frameMat X N ρ p)ᵀ *
          minkowski3MetricMat) i j =
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            ((frameMat Y M ρ p * P) i a * D a b) *
              (frameMat X N ρ p c b * minkowski3MetricMat c j) := by
        rw [show frameMat Y M ρ p * (P * D) = (frameMat Y M ρ p * P) * D by
          simp [Matrix.mul_assoc]]
        exact mul4_transpose_apply (frameMat Y M ρ p * P) D (frameMat X N ρ p)
          minkowski3MetricMat i j
      have hterm2 : (frameMat Y M ρ p * (D * Pᵀ) * (frameMat X N ρ p)ᵀ *
          minkowski3MetricMat) i j =
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            (frameMat Y M ρ p i a * D a b) *
              ((frameMat X N ρ p * P) c b * minkowski3MetricMat c j) := by
        rw [show frameMat Y M ρ p * (D * Pᵀ) * (frameMat X N ρ p)ᵀ =
            (frameMat Y M ρ p * D) * (frameMat X N ρ p * P)ᵀ by
          simp [Matrix.mul_assoc, Matrix.transpose_mul]]
        exact mul4_transpose_apply (frameMat Y M ρ p) D (frameMat X N ρ p * P)
          minkowski3MetricMat i j
      rw [hterm1, hterm2]
      simp only [Finset.sum_add_distrib]
    rw [hzero] at hsum
    convert hsum using 1; ext t; exact hR_eq (Function.update p k t)
  obtain ⟨u₀, hu₀⟩ := hI.nonempty
  obtain ⟨v₀, hv₀⟩ := hJ.nonempty
  have hp0 : uvVec u₀ v₀ ∈ rectDomain I J := by simp [hu₀, hv₀]
  set Q : Matrix (Fin 3) (Fin 3) ℝ := R (uvVec u₀ v₀)
  have hR_const : ∀ p ∈ rectDomain I J, R p = Q := fun p hp ↦ by
    ext i j
    have h1 : R p i j = R (uvVec u₀ (p 1)) i j := by
      have hconst := is_const_scalar_on_openInterval hI (f := fun t ↦ R (uvVec t (p 1)) i j)
        (fun t ht ↦ by
          have hhd := hR_deriv (uvVec t (p 1)) (by simp [ht, hp.2]) 0 i j
          simpa [update_uvVec_zero, uvVec_zero] using hhd) hp.1 hu₀
      simpa [uvVec_eq] using hconst
    have h2 : R (uvVec u₀ (p 1)) i j = R (uvVec u₀ v₀) i j :=
      is_const_scalar_on_openInterval hJ (f := fun t ↦ R (uvVec u₀ t) i j)
        (fun t ht ↦ by
          have hhd := hR_deriv (uvVec u₀ t) (by simp [hu₀, ht]) 1 i j
          simpa [update_uvVec_one, uvVec_one] using hhd) hp.2 hv₀
    exact h1.trans h2
  have hQ_ortho : IsLorentzOrthogonal Q := by
    rw [isLorentzOrthogonal_iff_matrix]
    have hD_sym : Dᵀ = D := by simp [D, frameSignMat_def]
    have hY_o : (frameMat Y M ρ (uvVec u₀ v₀))ᵀ * minkowski3MetricMat *
        frameMat Y M ρ (uvVec u₀ v₀) = D := frameMat_ortho hY hp0 (hM _ hp0)
    have hFX_r : frameMat X N ρ (uvVec u₀ v₀) *
        (D * (frameMat X N ρ (uvVec u₀ v₀))ᵀ * minkowski3MetricMat) = 1 :=
      frameMat_right_inv hX hp0 (hN _ hp0)
    have hD2 : D * D = 1 := frameSignMat_mul_self hX.delta_sq_eq_one hX.eps_sq_eq_one
    have hQT : Qᵀ = minkowski3MetricMat * frameMat X N ρ (uvVec u₀ v₀) * D *
        (frameMat Y M ρ (uvVec u₀ v₀))ᵀ := by
      simp only [Q, R, Matrix.transpose_mul, Matrix.transpose_transpose,
        minkowski3MetricMat_transpose, hD_sym, Matrix.mul_assoc]
    calc Qᵀ * minkowski3MetricMat * Q
        = minkowski3MetricMat * frameMat X N ρ (uvVec u₀ v₀) * D *
            ((frameMat Y M ρ (uvVec u₀ v₀))ᵀ * minkowski3MetricMat *
              frameMat Y M ρ (uvVec u₀ v₀)) *
            D * (frameMat X N ρ (uvVec u₀ v₀))ᵀ * minkowski3MetricMat := by
          rw [hQT]; simp only [Q, R, Matrix.mul_assoc]
      _ = minkowski3MetricMat * frameMat X N ρ (uvVec u₀ v₀) * (D * D * D) *
            (frameMat X N ρ (uvVec u₀ v₀))ᵀ * minkowski3MetricMat := by
          rw [hY_o]; simp only [Matrix.mul_assoc]
      _ = minkowski3MetricMat * (frameMat X N ρ (uvVec u₀ v₀) *
            (D * (frameMat X N ρ (uvVec u₀ v₀))ᵀ * minkowski3MetricMat)) := by
          rw [show D * D * D = D by rw [hD2, Matrix.one_mul]]; simp only [Matrix.mul_assoc]
      _ = minkowski3MetricMat := by rw [hFX_r, Matrix.mul_one]
  have hF_eq : ∀ p ∈ rectDomain I J, frameMat Y M ρ p = Q * frameMat X N ρ p := fun p hp ↦ by
    rw [← hR_const p hp]
    calc frameMat Y M ρ p = frameMat Y M ρ p * 1 := (Matrix.mul_one _).symm
      _ = frameMat Y M ρ p * ((D * (frameMat X N ρ p)ᵀ * minkowski3MetricMat) *
            frameMat X N ρ p) := by rw [frameMat_left_inv hX hp (hN p hp)]
      _ = R p * frameMat X N ρ p := by simp [R, Matrix.mul_assoc]
  have hM_eq : ∀ p ∈ rectDomain I J, M p = Q.mulVec (N p) := fun p hp ↦ by
    rw [← frameMat_mulVec_e2 Y M ρ p, hF_eq p hp, ← Matrix.mulVec_mulVec, frameMat_mulVec_e2]
  have hX_deriv_eq : ∀ p ∈ rectDomain I J, ∀ (k : Fin 2) (r : Fin 3),
      HasDerivAt (fun t ↦ (Y (Function.update p k t) - Q.mulVec (X (Function.update p k t))) r)
        0 (p k) := by
    intro p hp k r
    have hρ : ρ (p 0) ≠ 0 := (hX.rho_pos hp.1).ne'
    have hslice_eq : ∀ (Z : (Fin 2 → ℝ) → Fin 3 → ℝ), ContDiffOn ℝ 3 Z (rectDomain I J) →
        HasDerivAt (fun t ↦ Z (Function.update p k t)) (PseudoEuclidean.coordPartial k Z p)
          (p k) := fun Z hZ ↦ by
      have hdiff := (hZ.contDiffAt (hX.isOpen_rectDomain.mem_nhds hp)).differentiableAt (by simp)
      have hupd : HasDerivAt (fun t : ℝ ↦ Function.update p k t) (Pi.single k 1) (p k) := by
        rw [hasDerivAt_pi]; intro j; by_cases hj : j = k
        · subst hj; simpa using hasDerivAt_id' (p j)
        · simpa [hj] using hasDerivAt_const (p k) (p j)
      have hf' : HasFDerivAt Z (fderiv ℝ Z p) (Function.update p k (p k)) := by
        simpa [Function.update_eq_self] using hdiff.hasFDerivAt
      have h1 := hf'.comp_hasDerivAt (p k) hupd
      rwa [← h1.coordPartial_eq] at h1
    obtain ⟨L, hL⟩ := mulVec_continuousLinearMap Q
    have hYd := hslice_eq Y hY.contDiffOn_X
    have hXd := L.hasFDerivAt.comp_hasDerivAt (p k) (hslice_eq X hX.contDiffOn_X)
    have hdiff := (hasDerivAt_pi.mp (hYd.sub hXd)) r
    have hEq : PseudoEuclidean.coordPartial k Y p =
        Q.mulVec (PseudoEuclidean.coordPartial k X p) := by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · have h0 : unitFrameU Y ρ p = Q.mulVec (unitFrameU X ρ p) := by
          rw [← frameMat_mulVec_e0 Y M ρ p, hF_eq p hp, ← Matrix.mulVec_mulVec, frameMat_mulVec_e0]
        rw [unitFrameU_def, unitFrameU_def, Matrix.mulVec_smul] at h0
        have h1 := congr_arg (fun v : Fin 3 → ℝ ↦ ρ (p 0) • v) h0
        simpa [smul_smul, mul_inv_cancel₀ hρ] using h1
      · have h0 : unitFrameV Y ρ p = Q.mulVec (unitFrameV X ρ p) := by
          rw [← frameMat_mulVec_e1 Y M ρ p, hF_eq p hp, ← Matrix.mulVec_mulVec, frameMat_mulVec_e1]
        rw [unitFrameV_def, unitFrameV_def, Matrix.mulVec_smul] at h0
        have h1 := congr_arg (fun v : Fin 3 → ℝ ↦ ρ (p 0) • v) h0
        simpa [smul_smul, mul_inv_cancel₀ hρ] using h1
    simpa [hL, hEq] using hdiff
  set c₀ : Fin 3 → ℝ := Y (uvVec u₀ v₀) - Q.mulVec (X (uvVec u₀ v₀))
  have hY_eq : ∀ p ∈ rectDomain I J, Y p = Q.mulVec (X p) + c₀ := fun p hp ↦ by
    have hsub : Y p - Q.mulVec (X p) = c₀ := by
      ext r
      have h1 : (Y p - Q.mulVec (X p)) r =
          (Y (uvVec u₀ (p 1)) - Q.mulVec (X (uvVec u₀ (p 1)))) r := by
        have hc := is_const_scalar_on_openInterval hI
          (f := fun t ↦ (Y (uvVec t (p 1)) - Q.mulVec (X (uvVec t (p 1)))) r)
          (fun t ht ↦ by
            simpa [update_uvVec_zero, uvVec_zero] using hX_deriv_eq (uvVec t (p 1))
              (by simp [ht, hp.2]) 0 r) hp.1 hu₀
        simpa [uvVec_eq] using hc
      have h2 : (Y (uvVec u₀ (p 1)) - Q.mulVec (X (uvVec u₀ (p 1)))) r = c₀ r :=
        is_const_scalar_on_openInterval hJ
          (f := fun t ↦ (Y (uvVec u₀ t) - Q.mulVec (X (uvVec u₀ t))) r)
          (fun t ht ↦ by
            simpa [update_uvVec_one, uvVec_one] using hX_deriv_eq (uvVec u₀ t)
              (by simp [hu₀, ht]) 1 r) hp.2 hv₀
      exact h1.trans h2
    ext r; have hr := congr_fun hsub r; simp only [Pi.sub_apply, Pi.add_apply] at hr ⊢; linarith
  exact ⟨Q, c₀, hQ_ortho, hY_eq, hM_eq⟩

/-- Congruence uniqueness from equality of shape operators `shapeOp X N = shapeOp Y M`. -/
theorem intrinsicRotational_congruence_of_shapeOp {X N Y M : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ} (hX : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hY : IsIntrinsicRotationalOn Y I J ρ δ ε)
    (hN : ∀ p ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p)
    (hM : ∀ p ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign Y M p)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) (hMdiff : ContDiffOn ℝ 2 M (rectDomain I J))
    (hS : ∀ p ∈ rectDomain I J,
      PseudoEuclidean.shapeOp minkowski3Sign X N p =
        PseudoEuclidean.shapeOp minkowski3Sign Y M p) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ), IsLorentzOrthogonal Q ∧
      (∀ p ∈ rectDomain I J, Y p = Q.mulVec (X p) + c₀) ∧
      (∀ p ∈ rectDomain I J, M p = Q.mulVec (N p)) := by
  refine intrinsicRotational_congruence hX hY hN hM hNdiff hMdiff fun p hp ↦ ?_
  rw [← PseudoEuclidean.firstFundForm_mul_shapeOp (hX.isNonDegenerateAt hp),
    ← PseudoEuclidean.firstFundForm_mul_shapeOp (hY.isNonDegenerateAt hp),
    hX.firstFundForm_eq hp, hY.firstFundForm_eq hp, hS p hp]

/-- Congruence uniqueness for two `HasTwistOn` surfaces sharing `(ρ, δ, ε, α, λ₁, λ₂)`. -/
theorem hasTwistOn_congruence {X N Y M : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ α lam1 lam2 : ℝ → ℝ} {δ ε : ℝ}
    (hX : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (hY : HasTwistOn Y M I J ρ δ ε α lam1 lam2) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ), IsLorentzOrthogonal Q ∧
      (∀ p ∈ rectDomain I J, Y p = Q.mulVec (X p) + c₀) ∧
      (∀ p ∈ rectDomain I J, M p = Q.mulVec (N p)) :=
  intrinsicRotational_congruence_of_shapeOp hX.isIntrinsicRotational hY.isIntrinsicRotational
    (fun _ hp ↦ hX.isUnitNormalAt hp) (fun _ hp ↦ hY.isUnitNormalAt hp) hX.contDiffOn_N
    hY.contDiffOn_N fun _ hp ↦ (hX.shapeOp_eq hp).trans (hY.shapeOp_eq hp).symm

end MovingFrameCongruence

end Papers.arxiv_2411_19499
