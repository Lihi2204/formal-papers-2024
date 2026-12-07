module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Gao, Jinxin Xiong, Akang Wang, Qihong
   Duan, Jiang Xue, Qingjiang Shi, "IPM-LSTM: A Learning-Based Interior Point Method for Solving
   Nonlinear Programs", arXiv:2410.15731 (arXiv:2410.15731v1), https://arxiv.org/abs/2410.15731.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15731.BoundedNLP
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benchmark Problem Formulations: Convex QPs, Convex QCQPs, and Non-Convex Programs

Formalization of the optimization problem formulations used in Section 4.2 and Appendix C.1–C.4 of
Gao et al., "IPM-LSTM: A Learning-Based Interior Point Method for Solving Nonlinear Programs"
(`arXiv:2410.15731`, `arXiv:2410.15731v1`, `main.tex`,
lines 410–420, 476–487, 541–545, 577–579, 1049–1073, and 1114–1122):

1. **Quadratic Programs (`QPInstance`, Section 4.2 `eq:QP`, and Indefinite Non-Convex QPs,
   Appendix C.2)**:
   Models $\min \{ \tfrac{1}{2} x^\top Q_0 x + p_0^\top x \mid p_j^\top x \le q_j,\
   p_k^\top x = q_k,\ x_i^L \le x_i \le x_i^U \}$ via `Optimization.qpObj` and `BoundedNLP`,
   establishing `IsC2`, exact gradients and constant Hessian `Q₀`, `ConvexOn` / `StrictConvexOn`
   under `Q₀.PosSemidef` / `Q₀.PosDef`, convexity of `feasiblePrimalSet`, minimizer uniqueness
   under `Q₀.PosDef`, an unconstrained-bound bridge to `Optimization.IsQPFeasible` /
   `Optimization.IsQPPrimalOpt`, and concrete `Fin 2` witnesses for both strictly convex and
   symmetric indefinite non-convex QPs.
2. **Quadratically Constrained Quadratic Programs (`QCQPInstance`, Section 4.2 `eq:QCQP`,
   Appendix C.3)**:
   Models $\min \{ \tfrac{1}{2} x^\top Q_0 x + p_0^\top x \mid x^\top Q_j x + p_j^\top x \le q_j,\
   p_k^\top x = q_k,\ x_i^L \le x_i \le x_i^U \}$ via `BoundedNLP`, proving `IsC2`, exact
   constraint gradients `2 Q_j x + p_j`, constraint Hessians `2 • Q j`, the exact Lagrangian
   Hessian `Q₀ + ∑ j, eta_j • (2 • Q j)`, convexity of objective and quadratic constraints under
   `PosSemidef`, convex feasible sets, strict-convexity uniqueness, and a concrete `Fin 2` witness
   with a genuine positive-definite quadratic inequality constraint.
3. **Simple Non-Convex Programs (`SinProgramInstance`, Section 4.2, Appendix C.4
   `eq:nonconvex_programs`)**:
   Models $\min \{ \tfrac{1}{2} x^\top Q_0 x + p_0^\top \sin(x) \mid p_j^\top x \le q_j,\
   p_k^\top x = q_k,\ x_i^L \le x_i \le x_i^U \}$ via `BoundedNLP`, proving `IsC2`, exact gradient
   `Q₀ *ᵥ x + (fun i ↦ p₀_i cos(x_i))`, exact Lagrangian Hessian
   `Q₀ - diagonal (fun i ↦ p₀_i sin(x_i))`, convex feasible set, and a concrete `Fin 2` witness
   with `Q₀ = 1` (positive definite) whose objective fails global convexity due to `p₀ᵀ sin(x)`.

## Main declarations

- `QPInstance`, `QPInstance.obj`, `QPInstance.toBoundedNLP`, `QPInstance.feasiblePrimalSet`,
  `QPInstance.toBoundedNLP_isC2`, `QPInstance.gradient_obj_of_isSymm`,
  `QPInstance.hessianMatrix_obj_of_isSymm`, `QPInstance.boundedKKTLagrangianHessian_toBoundedNLP`,
  `QPInstance.convexOn_obj_of_posSemidef`, `QPInstance.strictConvexOn_obj_of_posDef`,
  `QPInstance.convex_feasiblePrimalSet`, `QPInstance.eq_of_isMinOn_of_posDef`,
  `convexQPWitness`, `convexQPWitness_properties`, `nonconvexQPWitness`,
  `nonconvexQPWitness_properties`.
- `QCQPInstance`, `QCQPInstance.obj`, `QCQPInstance.toBoundedNLP`,
  `QCQPInstance.feasiblePrimalSet`, `QCQPInstance.toBoundedNLP_isC2`,
  `QCQPInstance.hessianMatrix_ineqCon_coord_of_isSymm`,
  `QCQPInstance.boundedKKTLagrangianHessian_toBoundedNLP`,
  `QCQPInstance.convexOn_ineqCon_coord_of_posSemidef`, `QCQPInstance.convex_feasiblePrimalSet`,
  `QCQPInstance.eq_of_isMinOn_of_posDef`, `convexQCQPWitness`, `convexQCQPWitness_properties`.
- `SinProgramInstance`, `SinProgramInstance.obj`, `SinProgramInstance.toBoundedNLP`,
  `SinProgramInstance.feasiblePrimalSet`, `SinProgramInstance.toBoundedNLP_isC2`,
  `SinProgramInstance.hasGradientAt_obj`, `SinProgramInstance.hessianMatrix_obj_of_isSymm`,
  `SinProgramInstance.boundedKKTLagrangianHessian_toBoundedNLP`,
  `SinProgramInstance.convex_feasiblePrimalSet`, `simpleNonconvexWitness`,
  `simpleNonconvexWitness_properties`.

## Source correspondence

- Convex QPs (`eq:QP`, lines 410–420) and non-convex QPs (lines 541–545, Appendix C.2
  lines 1049–1073): `QPInstance`, `convexQPWitness`, `nonconvexQPWitness`.
- Convex QCQPs (`eq:QCQP`, lines 476–487, Appendix C.3): `QCQPInstance`, `convexQCQPWitness`.
- Simple non-convex programs (`eq:nonconvex_programs`, lines 577–579 and 1114–1122):
  `SinProgramInstance`, `simpleNonconvexWitness`.

## Formalization Notes

None for the benchmark problem formulations in Section 4.2 and Appendix C.1–C.4. Empirical tables
(Tables 1–8) and training plots in Section 4 and Appendix C report solver experiments outside
deductive formalization.

-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2410_15731

/-! ### 1. Shared Euclidean Quadratic and Linear Calculus Helpers -/

section SharedCalculus

private lemma euclidean_inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma contDiff_dotProduct_left {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (q : ℝ) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ p.ofLp ⬝ᵥ x.ofLp - q) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ p.ofLp ⬝ᵥ x.ofLp - q) =
      fun x ↦ (∑ i : Fin n, p.ofLp i * EuclideanSpace.proj (𝕜 := ℝ) i x) - q := by
    ext x; rfl
  rw [heq]
  exact (ContDiff.sum fun i _ ↦
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const

private lemma contDiff_qpObj_euc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ Optimization.qpObj Q p.ofLp x.ofLp) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ Optimization.qpObj Q p.ofLp x.ofLp) =
      fun x ↦ (∑ i : Fin n, p.ofLp i * EuclideanSpace.proj (𝕜 := ℝ) i x) +
        (1 / 2 : ℝ) * ∑ i : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) i x) *
          ∑ j : Fin n, Q i j * EuclideanSpace.proj (𝕜 := ℝ) j x := by
    ext x; rw [Optimization.qpObj_def]; rfl
  rw [heq]
  refine (ContDiff.sum fun i _ ↦
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).add ?_
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)

private lemma contDiff_linear_vec {n m : ℕ} (pVec : Fin m → EuclideanSpace ℝ (Fin n))
    (qVec : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun j : Fin m ↦ (pVec j).ofLp ⬝ᵥ x.ofLp - qVec.ofLp j) := by
  refine (contDiff_piLp (p := 2)).2 fun j ↦ ?_
  simpa using contDiff_dotProduct_left (pVec j) (qVec.ofLp j)

private lemma hasGradientAt_linear_sub {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ p.ofLp ⬝ᵥ y.ofLp - q) p x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ p.ofLp ⬝ᵥ y.ofLp - q) =
      fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p) y - q := by
    ext y; simp [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_dotProduct]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p).hasFDerivAt
    (x := x)).sub_const q

private lemma hasGradientAt_half_quad {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))) (WithLp.toLp 2 (Q *ᵥ x.ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp))) =
      fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        ((1 / 2 : ℝ) * Q i j) * (y.ofLp i * y.ofLp j) := by
    ext y; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).fun_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x))).const_mul
          ((1 / 2 : ℝ) * Q i j)
  refine hsum.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_dotProduct,
    sum_apply, add_apply, smul_apply, smul_eq_mul]
  change ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 : ℝ) * Q i j) *
      (x.ofLp i * v.ofLp j + x.ofLp j * v.ofLp i) = (Q *ᵥ x.ofLp) ⬝ᵥ v.ofLp
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, ((1 / 2 : ℝ) * Q i j) *
        (x.ofLp i * v.ofLp j + x.ofLp j * v.ofLp i)) =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j * x.ofLp i * v.ofLp j) +
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j * x.ofLp j * v.ofLp i) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsym_sum : (∑ i : Fin n, ∑ j : Fin n, Q i j * x.ofLp i * v.ofLp j) =
      ∑ i : Fin n, ∑ j : Fin n, Q i j * x.ofLp j * v.ofLp i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hQ.apply i j]
  rw [hsplit, hsym_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  have hhalf : (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j * x.ofLp j * v.ofLp i) +
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q i j * x.ofLp j * v.ofLp i) =
      ∑ i : Fin n, ∑ j : Fin n, Q i j * x.ofLp j * v.ofLp i := by ring
  rw [hhalf]

private lemma hasGradientAt_fun_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.fun_add hg.hasFDerivAt

private lemma hasGradientAt_qpObj_euc {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (p x : EuclideanSpace ℝ (Fin n)) (q : ℝ) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      Optimization.qpObj Q p.ofLp y.ofLp - q) (WithLp.toLp 2 (Q *ᵥ x.ofLp + p.ofLp)) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ Optimization.qpObj Q p.ofLp y.ofLp - q) =
      fun y ↦ (p.ofLp ⬝ᵥ y.ofLp - q) + (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) := by
    ext y; rw [Optimization.qpObj_def]; ring
  rw [heq]
  have hsum := hasGradientAt_fun_add (hasGradientAt_linear_sub p q x) (hasGradientAt_half_quad hQ x)
  have hvec : p + WithLp.toLp 2 (Q *ᵥ x.ofLp) = WithLp.toLp 2 (Q *ᵥ x.ofLp + p.ofLp) := by
    ext i; simp [add_comm]
  exact hvec ▸ hsum

private lemma hessianMatrix_qpObj_euc {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (p x : EuclideanSpace ℝ (Fin n)) (q : ℝ) :
    Optimization.hessianMatrix
      (fun y : EuclideanSpace ℝ (Fin n) ↦ Optimization.qpObj Q p.ofLp y.ofLp - q) x = Q := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ Optimization.qpObj Q p.ofLp y.ofLp - q
  have hcd : ContDiff ℝ 2 φ := (contDiff_qpObj_euc Q p).sub contDiff_const
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hgrad : ∇ φ = fun y : EuclideanSpace ℝ (Fin n) ↦
      (Matrix.toEuclideanLin Q).toContinuousLinearMap y + p := by
    ext y i
    rw [(hasGradientAt_qpObj_euc hQ p y q).gradient]
    rfl
  have hd : HasFDerivAt (∇ φ) (Matrix.toEuclideanLin Q).toContinuousLinearMap x := by
    rw [hgrad]
    exact (Matrix.toEuclideanLin Q).toContinuousLinearMap.hasFDerivAt.add_const p
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hd.fderiv]
  change (Q *ᵥ (Pi.single j (1 : ℝ))) k = Q j k
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, hQ.apply j k]

private lemma hessianMatrix_linear_sub {n : ℕ} (p x : EuclideanSpace ℝ (Fin n)) (q : ℝ) :
    Optimization.hessianMatrix
      (fun y : EuclideanSpace ℝ (Fin n) ↦ p.ofLp ⬝ᵥ y.ofLp - q) x = 0 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ p.ofLp ⬝ᵥ y.ofLp - q) =
      fun y ↦ Optimization.qpObj (0 : Matrix (Fin n) (Fin n) ℝ) p.ofLp y.ofLp - q := by
    ext y; simp
  rw [heq]
  exact hessianMatrix_qpObj_euc Matrix.isSymm_zero p x q

private lemma convexOn_qpObj_euc_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (p : EuclideanSpace ℝ (Fin n)) (q : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦
      Optimization.qpObj Q p.ofLp x.ofLp - q) := by
  have hconv := Optimization.convexOn_qpObj_of_posSemidef hQ p.ofLp
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hconv.2 (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) ha hb hab
  change Optimization.qpObj Q p.ofLp (a • x.ofLp + b • y.ofLp) ≤
    a * Optimization.qpObj Q p.ofLp x.ofLp + b * Optimization.qpObj Q p.ofLp y.ofLp at h
  change Optimization.qpObj Q p.ofLp (a • x + b • y).ofLp - q ≤
    a • (Optimization.qpObj Q p.ofLp x.ofLp - q) +
      b • (Optimization.qpObj Q p.ofLp y.ofLp - q)
  simp only [smul_eq_mul]
  have hlin : a * (Optimization.qpObj Q p.ofLp x.ofLp - q) +
      b * (Optimization.qpObj Q p.ofLp y.ofLp - q) =
      (a * Optimization.qpObj Q p.ofLp x.ofLp + b * Optimization.qpObj Q p.ofLp y.ofLp) -
        (a + b) * q := by ring
  rw [hlin, hab, one_mul]
  exact sub_le_sub_right h q

private lemma strictConvexOn_qpObj_euc_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (p : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦
      Optimization.qpObj Q p.ofLp x.ofLp) := by
  have hconv := Optimization.strictConvexOn_qpObj_of_posDef hQ p.ofLp
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hxy' : x.ofLp ≠ y.ofLp := fun h ↦ hxy (WithLp.ofLp_injective 2 h)
  simpa only [smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul] using
    hconv.2 (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) hxy' ha hb hab

private lemma convex_linear_box_set {n mIneq mEq : ℕ}
    (pIneq : Fin mIneq → EuclideanSpace ℝ (Fin n)) (qIneq : EuclideanSpace ℝ (Fin mIneq))
    (pEq : Fin mEq → EuclideanSpace ℝ (Fin n)) (qEq : EuclideanSpace ℝ (Fin mEq))
    (lb ub : Fin n → Option ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) |
      (∀ j, (pIneq j).ofLp ⬝ᵥ x.ofLp ≤ qIneq.ofLp j) ∧
      (∀ k, (pEq k).ofLp ⬝ᵥ x.ofLp = qEq.ofLp k) ∧
      (∀ i : {i : Fin n // (lb i).isSome}, (lb i.1).get i.2 ≤ x.ofLp i.1) ∧
      (∀ i : {i : Fin n // (ub i).isSome}, x.ofLp i.1 ≤ (ub i.1).get i.2)} := by
  rintro x ⟨hxi, hxe, hxl, hxu⟩ y ⟨hyi, hye, hyl, hyu⟩ a b ha hb hab
  refine ⟨fun j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hdot : (pIneq j).ofLp ⬝ᵥ (a • x + b • y).ofLp =
        a * ((pIneq j).ofLp ⬝ᵥ x.ofLp) + b * ((pIneq j).ofLp ⬝ᵥ y.ofLp) := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hdot]
    calc a * ((pIneq j).ofLp ⬝ᵥ x.ofLp) + b * ((pIneq j).ofLp ⬝ᵥ y.ofLp)
        ≤ a * qIneq.ofLp j + b * qIneq.ofLp j :=
          add_le_add (mul_le_mul_of_nonneg_left (hxi j) ha) (mul_le_mul_of_nonneg_left (hyi j) hb)
      _ = qIneq.ofLp j := by rw [← add_mul, hab, one_mul]
  · have hdot : (pEq k).ofLp ⬝ᵥ (a • x + b • y).ofLp =
        a * ((pEq k).ofLp ⬝ᵥ x.ofLp) + b * ((pEq k).ofLp ⬝ᵥ y.ofLp) := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hdot, hxe k, hye k, ← add_mul, hab, one_mul]
  · change (lb i.1).get i.2 ≤ a * x.ofLp i.1 + b * y.ofLp i.1
    calc (lb i.1).get i.2 = a * (lb i.1).get i.2 + b * (lb i.1).get i.2 := by
          rw [← add_mul, hab, one_mul]
      _ ≤ a * x.ofLp i.1 + b * y.ofLp i.1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hxl i) ha) (mul_le_mul_of_nonneg_left (hyl i) hb)
  · change a * x.ofLp i.1 + b * y.ofLp i.1 ≤ (ub i.1).get i.2
    calc a * x.ofLp i.1 + b * y.ofLp i.1
        ≤ a * (ub i.1).get i.2 + b * (ub i.1).get i.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hxu i) ha) (mul_le_mul_of_nonneg_left (hyu i) hb)
      _ = (ub i.1).get i.2 := by rw [← add_mul, hab, one_mul]

private lemma eq_of_isMinOn_strictConvex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S) (hf : StrictConvexOn ℝ Set.univ f)
    {x y : EuclideanSpace ℝ (Fin n)} (hxS : x ∈ S) (hyS : y ∈ S)
    (hxMin : IsMinOn f S x) (hyMin : IsMinOn f S y) : x = y := by
  by_contra hne
  have hm_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
    hS hxS hyS (by norm_num) (by norm_num) (by norm_num)
  have hlt : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y := by
    simpa [smul_eq_mul] using hf.2 (Set.mem_univ x) (Set.mem_univ y) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ : f x ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hxMin hm_mem
  have hxy_eq : f x = f y := le_antisymm (hxMin hyS) (hyMin hxS)
  linarith

end SharedCalculus

/-! ### 2. Convex and Non-Convex Quadratic Programs (`eq:QP`) -/

section QPBenchmarks

/-- Quadratic program benchmark instance (`eq:QP`):
`min (1/2) xᵀ Q₀ x + p₀ᵀ x` subject to `p_jᵀ x ≤ q_j`, `p_kᵀ x = q_k`, `lb ≤ x ≤ ub`. -/
@[ext]
structure QPInstance (n mIneq mEq : ℕ) where
  /-- Quadratic objective matrix `Q₀ ∈ ℝ^{n × n}`. -/
  Q₀ : Matrix (Fin n) (Fin n) ℝ
  /-- Linear objective vector `p₀ ∈ ℝ^n`. -/
  p₀ : EuclideanSpace ℝ (Fin n)
  /-- Inequality constraint normal vectors `p_j ∈ ℝ^n`. -/
  pIneq : Fin mIneq → EuclideanSpace ℝ (Fin n)
  /-- Inequality constraint right-hand sides `q_j ∈ ℝ`. -/
  qIneq : EuclideanSpace ℝ (Fin mIneq)
  /-- Equality constraint normal vectors `p_k ∈ ℝ^n`. -/
  pEq : Fin mEq → EuclideanSpace ℝ (Fin n)
  /-- Equality constraint right-hand sides `q_k ∈ ℝ`. -/
  qEq : EuclideanSpace ℝ (Fin mEq)
  /-- Optional coordinatewise lower bounds (`none = -∞`). -/
  lb : Fin n → Option ℝ
  /-- Optional coordinatewise upper bounds (`none = +∞`). -/
  ub : Fin n → Option ℝ

namespace QPInstance
variable {n mIneq mEq : ℕ}

/-- Objective `(1 / 2) xᵀ Q₀ x + p₀ᵀ x` evaluated via `Optimization.qpObj`. -/
@[expose] noncomputable def obj (P : QPInstance n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.qpObj P.Q₀ P.p₀.ofLp x.ofLp

theorem obj_def (P : QPInstance n mIneq mEq) (x : EuclideanSpace ℝ (Fin n)) :
    P.obj x = Optimization.qpObj P.Q₀ P.p₀.ofLp x.ofLp := rfl

@[simp, grind =] theorem obj_apply (P : QPInstance n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.obj x = P.p₀.ofLp ⬝ᵥ x.ofLp + (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (P.Q₀ *ᵥ x.ofLp)) := by
  rw [obj_def, Optimization.qpObj_def]

/-- Embedding of `QPInstance` into the general `BoundedNLP` carrier. -/
@[expose] noncomputable def toBoundedNLP (P : QPInstance n mIneq mEq) :
    BoundedNLP n mIneq mEq where
  obj := P.obj
  ineqCon := fun x ↦ WithLp.toLp 2 fun j ↦ (P.pIneq j).ofLp ⬝ᵥ x.ofLp - P.qIneq.ofLp j
  eqCon := fun x ↦ WithLp.toLp 2 fun k ↦ (P.pEq k).ofLp ⬝ᵥ x.ofLp - P.qEq.ofLp k
  lb := P.lb
  ub := P.ub

theorem toBoundedNLP_def (P : QPInstance n mIneq mEq) :
    P.toBoundedNLP = {
      obj := P.obj
      ineqCon := fun x ↦ WithLp.toLp 2 fun j ↦ (P.pIneq j).ofLp ⬝ᵥ x.ofLp - P.qIneq.ofLp j
      eqCon := fun x ↦ WithLp.toLp 2 fun k ↦ (P.pEq k).ofLp ⬝ᵥ x.ofLp - P.qEq.ofLp k
      lb := P.lb
      ub := P.ub } := rfl

/-- Primal feasible set `{x | ∃ s, P.toBoundedNLP.IsFeasible x s}` of `P`. -/
def feasiblePrimalSet (P : QPInstance n mIneq mEq) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ s, P.toBoundedNLP.IsFeasible x s}

theorem toBoundedNLP_isFeasible_iff (P : QPInstance n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin mIneq)) :
    P.toBoundedNLP.IsFeasible x s ↔
      (∀ j, (P.pIneq j).ofLp ⬝ᵥ x.ofLp + s.ofLp j = P.qIneq.ofLp j) ∧
      (∀ k, (P.pEq k).ofLp ⬝ᵥ x.ofLp = P.qEq.ofLp k) ∧
      (∀ j, 0 ≤ s.ofLp j) ∧
      (∀ i : P.toBoundedNLP.LowerIdx, P.toBoundedNLP.lbVal i ≤ x.ofLp i.1) ∧
      (∀ i : P.toBoundedNLP.UpperIdx, x.ofLp i.1 ≤ P.toBoundedNLP.ubVal i) := by
  rw [BoundedNLP.isFeasible_iff]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · simp only [toBoundedNLP, PiLp.ext_iff, PiLp.add_apply, PiLp.zero_apply]
    exact forall_congr' fun j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp only [toBoundedNLP, PiLp.ext_iff, PiLp.zero_apply]
    exact forall_congr' fun k ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[grind =] theorem mem_feasiblePrimalSet_iff (P : QPInstance n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasiblePrimalSet ↔
      (∀ j, (P.pIneq j).ofLp ⬝ᵥ x.ofLp ≤ P.qIneq.ofLp j) ∧
      (∀ k, (P.pEq k).ofLp ⬝ᵥ x.ofLp = P.qEq.ofLp k) ∧
      (∀ i : P.toBoundedNLP.LowerIdx, P.toBoundedNLP.lbVal i ≤ x.ofLp i.1) ∧
      (∀ i : P.toBoundedNLP.UpperIdx, x.ofLp i.1 ≤ P.toBoundedNLP.ubVal i) := by
  constructor
  · rintro ⟨s, hs⟩
    rw [P.toBoundedNLP_isFeasible_iff] at hs
    refine ⟨fun j ↦ ?_, hs.2.1, hs.2.2.2⟩
    linarith [hs.1 j, hs.2.2.1 j]
  · rintro ⟨hineq, heq, hL, hU⟩
    refine ⟨WithLp.toLp 2 fun j ↦ P.qIneq.ofLp j - (P.pIneq j).ofLp ⬝ᵥ x.ofLp, ?_⟩
    rw [P.toBoundedNLP_isFeasible_iff]
    refine ⟨fun j ↦ ?_, heq, fun j ↦ ?_, hL, hU⟩
    · simp
    · simp [hineq j]

/-- Every `QPInstance` induces a twice continuously differentiable `BoundedNLP`. -/
theorem toBoundedNLP_isC2 (P : QPInstance n mIneq mEq) : P.toBoundedNLP.IsC2 := by
  rw [BoundedNLP.isC2_iff]
  exact ⟨contDiff_qpObj_euc P.Q₀ P.p₀, contDiff_linear_vec P.pIneq P.qIneq,
    contDiff_linear_vec P.pEq P.qEq⟩

/-- Exact gradient `Q₀ x + p₀` for symmetric `Q₀`. -/
theorem gradient_obj_of_isSymm (P : QPInstance n mIneq mEq) (hQ : P.Q₀.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ P.obj x = WithLp.toLp 2 (P.Q₀ *ᵥ x.ofLp + P.p₀.ofLp) := by
  have heq : P.obj = fun y ↦ Optimization.qpObj P.Q₀ P.p₀.ofLp y.ofLp - 0 := by
    funext y; rw [obj_def, sub_zero]
  rw [heq]
  exact (hasGradientAt_qpObj_euc hQ P.p₀ x 0).gradient

/-- Exact objective Hessian `Q₀` for symmetric `Q₀`. -/
theorem hessianMatrix_obj_of_isSymm (P : QPInstance n mIneq mEq) (hQ : P.Q₀.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix P.obj x = P.Q₀ := by
  have heq : P.obj = fun y ↦ Optimization.qpObj P.Q₀ P.p₀.ofLp y.ofLp - 0 := by
    funext y; rw [obj_def, sub_zero]
  rw [heq]
  exact hessianMatrix_qpObj_euc hQ P.p₀ x 0

/-- Since every constraint in a `QPInstance` is affine, the KKT Lagrangian Hessian equals `Q₀`. -/
theorem boundedKKTLagrangianHessian_toBoundedNLP (P : QPInstance n mIneq mEq) (hQ : P.Q₀.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) (eta : EuclideanSpace ℝ (Fin mIneq))
    (lam : EuclideanSpace ℝ (Fin mEq)) :
    P.toBoundedNLP.boundedKKTLagrangianHessian x eta lam = P.Q₀ := by
  have hobj : Optimization.hessianMatrix P.toBoundedNLP.obj x = P.Q₀ :=
    P.hessianMatrix_obj_of_isSymm hQ x
  have hg : ∀ j : Fin mIneq,
      Optimization.hessianMatrix (fun y ↦ (P.toBoundedNLP.ineqCon y).ofLp j) x = 0 := fun j ↦
    hessianMatrix_linear_sub (P.pIneq j) x (P.qIneq.ofLp j)
  have hh : ∀ k : Fin mEq,
      Optimization.hessianMatrix (fun y ↦ (P.toBoundedNLP.eqCon y).ofLp k) x = 0 := fun k ↦
    hessianMatrix_linear_sub (P.pEq k) x (P.qEq.ofLp k)
  rw [BoundedNLP.boundedKKTLagrangianHessian_def, hobj]
  simp_rw [hg, hh, smul_zero, Finset.sum_const_zero, add_zero]

/-- Objective convexity for convex QPs (`Q₀.PosSemidef`). -/
theorem convexOn_obj_of_posSemidef (P : QPInstance n mIneq mEq) (hQ : P.Q₀.PosSemidef) :
    ConvexOn ℝ Set.univ P.obj := by
  have heq : P.obj = fun y ↦ Optimization.qpObj P.Q₀ P.p₀.ofLp y.ofLp - 0 := by
    funext y; rw [obj_def, sub_zero]
  rw [heq]
  exact convexOn_qpObj_euc_of_posSemidef hQ P.p₀ 0

/-- Strict objective convexity when `Q₀.PosDef`. -/
theorem strictConvexOn_obj_of_posDef (P : QPInstance n mIneq mEq) (hQ : P.Q₀.PosDef) :
    StrictConvexOn ℝ Set.univ P.obj := strictConvexOn_qpObj_euc_of_posDef hQ P.p₀

/-- The primal feasible set of any `QPInstance` is convex. -/
theorem convex_feasiblePrimalSet (P : QPInstance n mIneq mEq) : Convex ℝ P.feasiblePrimalSet := by
  have heq : P.feasiblePrimalSet =
      {x : EuclideanSpace ℝ (Fin n) |
        (∀ j, (P.pIneq j).ofLp ⬝ᵥ x.ofLp ≤ P.qIneq.ofLp j) ∧
        (∀ k, (P.pEq k).ofLp ⬝ᵥ x.ofLp = P.qEq.ofLp k) ∧
        (∀ i : P.toBoundedNLP.LowerIdx, P.toBoundedNLP.lbVal i ≤ x.ofLp i.1) ∧
        (∀ i : P.toBoundedNLP.UpperIdx, x.ofLp i.1 ≤ P.toBoundedNLP.ubVal i)} := by
    ext x; exact P.mem_feasiblePrimalSet_iff x
  rw [heq]
  change Convex ℝ {x : EuclideanSpace ℝ (Fin n) |
    (∀ j, (P.pIneq j).ofLp ⬝ᵥ x.ofLp ≤ P.qIneq.ofLp j) ∧
    (∀ k, (P.pEq k).ofLp ⬝ᵥ x.ofLp = P.qEq.ofLp k) ∧
    (∀ i : {i : Fin n // (P.lb i).isSome}, (P.lb i.1).get i.2 ≤ x.ofLp i.1) ∧
    (∀ i : {i : Fin n // (P.ub i).isSome}, x.ofLp i.1 ≤ (P.ub i.1).get i.2)}
  exact convex_linear_box_set P.pIneq P.qIneq P.pEq P.qEq P.lb P.ub

/-- Uniqueness of the primal global minimizer for a strictly convex QP (`Q₀.PosDef`). -/
theorem eq_of_isMinOn_of_posDef (P : QPInstance n mIneq mEq) (hQ : P.Q₀.PosDef)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.feasiblePrimalSet) (hy : y ∈ P.feasiblePrimalSet)
    (hxMin : IsMinOn P.obj P.feasiblePrimalSet x)
    (hyMin : IsMinOn P.obj P.feasiblePrimalSet y) : x = y :=
  eq_of_isMinOn_strictConvex P.convex_feasiblePrimalSet (P.strictConvexOn_obj_of_posDef hQ)
    hx hy hxMin hyMin

/-- Matrix of inequality constraint rows `j ↦ P.pIneq j`. -/
def ineqMatrix (P : QPInstance n mIneq mEq) : Matrix (Fin mIneq) (Fin n) ℝ :=
  Matrix.of fun j i ↦ (P.pIneq j).ofLp i

/-- Direct bridge to `Optimization.IsQPFeasible` when there are no equality constraints or
coordinate box bounds. -/
theorem mem_feasiblePrimalSet_iff_isQPFeasible (P : QPInstance n mIneq 0)
    (hlb : ∀ i, P.lb i = none) (hub : ∀ i, P.ub i = none) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasiblePrimalSet ↔ Optimization.IsQPFeasible P.ineqMatrix P.qIneq.ofLp x.ofLp := by
  rw [P.mem_feasiblePrimalSet_iff, Optimization.isQPFeasible_iff]
  constructor
  · intro ⟨hineq, _, _, _⟩ j; exact hineq j
  · intro h
    refine ⟨h, fun k ↦ Fin.elim0 k, fun ⟨i, hi⟩ ↦ by simp [toBoundedNLP, hlb i] at hi,
      fun ⟨i, hi⟩ ↦ by simp [toBoundedNLP, hub i] at hi⟩

/-- Direct bridge to `Optimization.IsQPPrimalOpt` when there are no equality constraints or
coordinate box bounds. -/
theorem isMinOn_iff_isQPPrimalOpt (P : QPInstance n mIneq 0)
    (hlb : ∀ i, P.lb i = none) (hub : ∀ i, P.ub i = none) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasiblePrimalSet ∧ IsMinOn P.obj P.feasiblePrimalSet x ↔
      Optimization.IsQPPrimalOpt P.Q₀ P.p₀.ofLp P.ineqMatrix P.qIneq.ofLp x.ofLp := by
  rw [Optimization.isQPPrimalOpt_iff, P.mem_feasiblePrimalSet_iff_isQPFeasible hlb hub x]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h y hy ↦ ?_⟩
  · have hy : WithLp.toLp 2 q ∈ P.feasiblePrimalSet :=
      (P.mem_feasiblePrimalSet_iff_isQPFeasible hlb hub (WithLp.toLp 2 q)).2 hq
    exact h hy
  · rw [P.mem_feasiblePrimalSet_iff_isQPFeasible hlb hub y] at hy
    exact h y.ofLp hy

end QPInstance

/-- Concrete non-degenerate `Fin 2` strictly convex QP instance (`Q₀.PosDef`, 1 inequality, 1
equality, finite box bounds `0 ≤ x₀ ≤ 2`, `0 ≤ x₁ ≤ 3`). -/
noncomputable def convexQPWitness : QPInstance 2 1 1 where
  Q₀ := Matrix.of ![![2, 1], ![1, 2]]
  p₀ := WithLp.toLp 2 ![-3, -3]
  pIneq := fun _ ↦ WithLp.toLp 2 ![1, 2]
  qIneq := WithLp.toLp 2 ![4]
  pEq := fun _ ↦ WithLp.toLp 2 ![1, 1]
  qEq := WithLp.toLp 2 ![2]
  lb := ![some 0, some 0]
  ub := ![some 2, some 3]

/-- Verified properties of `convexQPWitness`: `Q₀.PosDef`, `IsC2`, `StrictConvexOn`, convex
feasible set, feasibility at `(1, 1)`, strict interior initialization, and exact Hessian. -/
theorem convexQPWitness_properties :
    convexQPWitness.Q₀.PosDef ∧
      convexQPWitness.toBoundedNLP.IsC2 ∧
      StrictConvexOn ℝ Set.univ convexQPWitness.obj ∧
      Convex ℝ convexQPWitness.feasiblePrimalSet ∧
      WithLp.toLp 2 ![(1 : ℝ), 1] ∈ convexQPWitness.feasiblePrimalSet ∧
      convexQPWitness.toBoundedNLP.repairedInitPrimal = WithLp.toLp 2 ![(1 : ℝ), 3 / 2] ∧
      (∀ i : convexQPWitness.toBoundedNLP.LowerIdx,
        convexQPWitness.toBoundedNLP.lbVal i <
          convexQPWitness.toBoundedNLP.repairedInitPoint.x.ofLp i.1) ∧
      (∀ i : convexQPWitness.toBoundedNLP.UpperIdx,
        convexQPWitness.toBoundedNLP.repairedInitPoint.x.ofLp i.1 <
          convexQPWitness.toBoundedNLP.ubVal i) ∧
      (∀ x eta lam, convexQPWitness.toBoundedNLP.boundedKKTLagrangianHessian x eta lam =
        convexQPWitness.Q₀) := by
  have hsym : convexQPWitness.Q₀.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [convexQPWitness]
  have hpd : convexQPWitness.Q₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym)
      fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (convexQPWitness.Q₀ *ᵥ x) =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [convexQPWitness, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_contra hle; push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hfeas : WithLp.toLp 2 ![(1 : ℝ), 1] ∈ convexQPWitness.feasiblePrimalSet := by
    rw [convexQPWitness.mem_feasiblePrimalSet_iff]
    refine ⟨fun j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j; simp [convexQPWitness, dotProduct, Fin.sum_univ_two]; norm_num
    · fin_cases k; simp [convexQPWitness, dotProduct, Fin.sum_univ_two]; norm_num
    · rcases i with ⟨k, hk⟩; fin_cases k <;>
        [rw [convexQPWitness.toBoundedNLP.lbVal_eq_of_eq_some (l := 0) rfl];
         rw [convexQPWitness.toBoundedNLP.lbVal_eq_of_eq_some (l := 0) rfl]] <;> norm_num
    · rcases i with ⟨k, hk⟩; fin_cases k <;>
        [rw [convexQPWitness.toBoundedNLP.ubVal_eq_of_eq_some (u := 2) rfl];
         rw [convexQPWitness.toBoundedNLP.ubVal_eq_of_eq_some (u := 3) rfl]] <;> norm_num
  have hprimal : convexQPWitness.toBoundedNLP.repairedInitPrimal =
      WithLp.toLp 2 ![(1 : ℝ), 3 / 2] := by
    ext i; fin_cases i <;>
      norm_num [BoundedNLP.repairedInitPrimal_def, QPInstance.toBoundedNLP_def, convexQPWitness]
  have hstrict : ∀ i l u, convexQPWitness.toBoundedNLP.lb i = some l →
      convexQPWitness.toBoundedNLP.ub i = some u → l < u := by
    intro i l u hl hu; fin_cases i <;> simp [QPInstance.toBoundedNLP_def, convexQPWitness] at hl hu
    · linarith
    · linarith
  have hinit := convexQPWitness.toBoundedNLP.repairedInitPoint_strictInterior hstrict
  exact ⟨hpd, convexQPWitness.toBoundedNLP_isC2, convexQPWitness.strictConvexOn_obj_of_posDef hpd,
    convexQPWitness.convex_feasiblePrimalSet, hfeas, hprimal, hinit.1, hinit.2.1,
    fun x eta lam ↦ convexQPWitness.boundedKKTLagrangianHessian_toBoundedNLP hsym x eta lam⟩

/-- Concrete non-degenerate `Fin 2` indefinite non-convex QP (`Q₀ = diagonal ![1, -2]`, §4.2 and
Appendix C.2) with symmetric indefinite Hessian and non-convex objective. -/
noncomputable def nonconvexQPWitness : QPInstance 2 1 1 where
  Q₀ := Matrix.diagonal ![1, -2]
  p₀ := WithLp.toLp 2 ![0, 1]
  pIneq := fun _ ↦ WithLp.toLp 2 ![1, 1]
  qIneq := WithLp.toLp 2 ![3]
  pEq := fun _ ↦ WithLp.toLp 2 ![1, -1]
  qEq := WithLp.toLp 2 ![0]
  lb := ![some 0, some 0]
  ub := ![some 2, some 2]

/-- Verified properties of `nonconvexQPWitness`: symmetric indefinite `Q₀`, failure of
`ConvexOn ℝ Set.univ`, `IsC2`, feasibility at `(1, 1)`, strict interior initialization, and exact
Hessian. -/
theorem nonconvexQPWitness_properties :
    nonconvexQPWitness.Q₀.IsSymm ∧
      ¬ nonconvexQPWitness.Q₀.PosSemidef ∧
      ¬ ConvexOn ℝ Set.univ nonconvexQPWitness.obj ∧
      nonconvexQPWitness.toBoundedNLP.IsC2 ∧
      WithLp.toLp 2 ![(1 : ℝ), 1] ∈ nonconvexQPWitness.feasiblePrimalSet ∧
      (∀ i : nonconvexQPWitness.toBoundedNLP.LowerIdx,
        nonconvexQPWitness.toBoundedNLP.lbVal i <
          nonconvexQPWitness.toBoundedNLP.repairedInitPoint.x.ofLp i.1) ∧
      (∀ i : nonconvexQPWitness.toBoundedNLP.UpperIdx,
        nonconvexQPWitness.toBoundedNLP.repairedInitPoint.x.ofLp i.1 <
          nonconvexQPWitness.toBoundedNLP.ubVal i) ∧
      (∀ x eta lam, nonconvexQPWitness.toBoundedNLP.boundedKKTLagrangianHessian x eta lam =
        nonconvexQPWitness.Q₀) := by
  have hsym : nonconvexQPWitness.Q₀.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nonconvexQPWitness]
  have hnot_psd : ¬ nonconvexQPWitness.Q₀.PosSemidef := by
    intro hpsd
    have hnn := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    simp [nonconvexQPWitness, dotProduct, mulVec, Fin.sum_univ_two] at hnn
    norm_num at hnn
  have hnot_conv : ¬ ConvexOn ℝ Set.univ nonconvexQPWitness.obj := by
    intro hconv
    have h := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (Set.mem_univ (WithLp.toLp 2 ![(0 : ℝ), 2]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ) • WithLp.toLp 2 ![(0 : ℝ), 2] = WithLp.toLp 2 ![(0 : ℝ), 1] := by
      ext i; fin_cases i <;> simp
    rw [hmid] at h
    simp only [QPInstance.obj_apply, nonconvexQPWitness, dotProduct, mulVec, Fin.sum_univ_two,
      smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, Matrix.diagonal_apply] at h
    norm_num at h
  have hfeas : WithLp.toLp 2 ![(1 : ℝ), 1] ∈ nonconvexQPWitness.feasiblePrimalSet := by
    rw [nonconvexQPWitness.mem_feasiblePrimalSet_iff]
    refine ⟨fun j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j; simp [nonconvexQPWitness, dotProduct, Fin.sum_univ_two]; norm_num
    · fin_cases k; simp [nonconvexQPWitness, dotProduct, Fin.sum_univ_two]
    · rcases i with ⟨k, hk⟩; fin_cases k <;>
        [rw [nonconvexQPWitness.toBoundedNLP.lbVal_eq_of_eq_some (l := 0) rfl];
         rw [nonconvexQPWitness.toBoundedNLP.lbVal_eq_of_eq_some (l := 0) rfl]] <;> norm_num
    · rcases i with ⟨k, hk⟩; fin_cases k <;>
        [rw [nonconvexQPWitness.toBoundedNLP.ubVal_eq_of_eq_some (u := 2) rfl];
         rw [nonconvexQPWitness.toBoundedNLP.ubVal_eq_of_eq_some (u := 2) rfl]] <;> norm_num
  have hstrict : ∀ i l u, nonconvexQPWitness.toBoundedNLP.lb i = some l →
      nonconvexQPWitness.toBoundedNLP.ub i = some u → l < u := by
    intro i l u hl hu
    fin_cases i <;> simp [QPInstance.toBoundedNLP_def, nonconvexQPWitness] at hl hu
    · linarith
    · linarith
  have hinit := nonconvexQPWitness.toBoundedNLP.repairedInitPoint_strictInterior hstrict
  exact ⟨hsym, hnot_psd, hnot_conv, nonconvexQPWitness.toBoundedNLP_isC2, hfeas, hinit.1, hinit.2.1,
    fun x eta lam ↦ nonconvexQPWitness.boundedKKTLagrangianHessian_toBoundedNLP hsym x eta lam⟩

end QPBenchmarks

/-! ### 3. Convex Quadratically Constrained Quadratic Programs (`eq:QCQP`) -/

section QCQPBenchmarks

/-- Quadratically constrained quadratic program benchmark instance (`eq:QCQP`):
`min (1/2) xᵀ Q₀ x + p₀ᵀ x` subject to `xᵀ Q_j x + p_jᵀ x ≤ q_j`, `p_kᵀ x = q_k`,
and `lb ≤ x ≤ ub`. -/
@[ext]
structure QCQPInstance (n mIneq mEq : ℕ) where
  /-- Objective quadratic matrix `Q₀ ∈ ℝ^{n × n}`. -/
  Q₀ : Matrix (Fin n) (Fin n) ℝ
  /-- Objective linear vector `p₀ ∈ ℝ^n`. -/
  p₀ : EuclideanSpace ℝ (Fin n)
  /-- Inequality quadratic matrices `Q_j ∈ ℝ^{n × n}`. -/
  Q : Fin mIneq → Matrix (Fin n) (Fin n) ℝ
  /-- Inequality linear vectors `p_j ∈ ℝ^n`. -/
  pIneq : Fin mIneq → EuclideanSpace ℝ (Fin n)
  /-- Inequality right-hand sides `q_j ∈ ℝ`. -/
  qIneq : EuclideanSpace ℝ (Fin mIneq)
  /-- Equality normal vectors `p_k ∈ ℝ^n`. -/
  pEq : Fin mEq → EuclideanSpace ℝ (Fin n)
  /-- Equality right-hand sides `q_k ∈ ℝ`. -/
  qEq : EuclideanSpace ℝ (Fin mEq)
  /-- Optional coordinatewise lower bounds (`none = -∞`). -/
  lb : Fin n → Option ℝ
  /-- Optional coordinatewise upper bounds (`none = +∞`). -/
  ub : Fin n → Option ℝ

namespace QCQPInstance
variable {n mIneq mEq : ℕ}

/-- Objective `(1 / 2) xᵀ Q₀ x + p₀ᵀ x` evaluated via `Optimization.qpObj`. -/
@[expose] noncomputable def obj (P : QCQPInstance n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.qpObj P.Q₀ P.p₀.ofLp x.ofLp

theorem obj_def (P : QCQPInstance n mIneq mEq) (x : EuclideanSpace ℝ (Fin n)) :
    P.obj x = Optimization.qpObj P.Q₀ P.p₀.ofLp x.ofLp := rfl

@[simp, grind =] theorem obj_apply (P : QCQPInstance n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.obj x = P.p₀.ofLp ⬝ᵥ x.ofLp + (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (P.Q₀ *ᵥ x.ofLp)) := by
  rw [obj_def, Optimization.qpObj_def]

/-- Embedding of `QCQPInstance` into `BoundedNLP` (`g_j(x) = xᵀ Q_j x + p_jᵀ x - q_j`). -/
@[expose] noncomputable def toBoundedNLP (P : QCQPInstance n mIneq mEq) :
    BoundedNLP n mIneq mEq where
  obj := P.obj
  ineqCon := fun x ↦ WithLp.toLp 2 fun j ↦
    x.ofLp ⬝ᵥ (P.Q j *ᵥ x.ofLp) + (P.pIneq j).ofLp ⬝ᵥ x.ofLp - P.qIneq.ofLp j
  eqCon := fun x ↦ WithLp.toLp 2 fun k ↦ (P.pEq k).ofLp ⬝ᵥ x.ofLp - P.qEq.ofLp k
  lb := P.lb
  ub := P.ub

theorem toBoundedNLP_def (P : QCQPInstance n mIneq mEq) :
    P.toBoundedNLP = {
      obj := P.obj
      ineqCon := fun x ↦ WithLp.toLp 2 fun j ↦
        x.ofLp ⬝ᵥ (P.Q j *ᵥ x.ofLp) + (P.pIneq j).ofLp ⬝ᵥ x.ofLp - P.qIneq.ofLp j
      eqCon := fun x ↦ WithLp.toLp 2 fun k ↦ (P.pEq k).ofLp ⬝ᵥ x.ofLp - P.qEq.ofLp k
      lb := P.lb
      ub := P.ub } := rfl

/-- Primal feasible set `{x | ∃ s, P.toBoundedNLP.IsFeasible x s}` of `P`. -/
def feasiblePrimalSet (P : QCQPInstance n mIneq mEq) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ s, P.toBoundedNLP.IsFeasible x s}

theorem toBoundedNLP_isFeasible_iff (P : QCQPInstance n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin mIneq)) :
    P.toBoundedNLP.IsFeasible x s ↔
      (∀ j, x.ofLp ⬝ᵥ (P.Q j *ᵥ x.ofLp) + (P.pIneq j).ofLp ⬝ᵥ x.ofLp + s.ofLp j =
        P.qIneq.ofLp j) ∧
      (∀ k, (P.pEq k).ofLp ⬝ᵥ x.ofLp = P.qEq.ofLp k) ∧
      (∀ j, 0 ≤ s.ofLp j) ∧
      (∀ i : P.toBoundedNLP.LowerIdx, P.toBoundedNLP.lbVal i ≤ x.ofLp i.1) ∧
      (∀ i : P.toBoundedNLP.UpperIdx, x.ofLp i.1 ≤ P.toBoundedNLP.ubVal i) := by
  rw [BoundedNLP.isFeasible_iff]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · simp only [toBoundedNLP, PiLp.ext_iff, PiLp.add_apply, PiLp.zero_apply]
    exact forall_congr' fun j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp only [toBoundedNLP, PiLp.ext_iff, PiLp.zero_apply]
    exact forall_congr' fun k ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[grind =] theorem mem_feasiblePrimalSet_iff (P : QCQPInstance n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasiblePrimalSet ↔
      (∀ j, x.ofLp ⬝ᵥ (P.Q j *ᵥ x.ofLp) + (P.pIneq j).ofLp ⬝ᵥ x.ofLp ≤ P.qIneq.ofLp j) ∧
      (∀ k, (P.pEq k).ofLp ⬝ᵥ x.ofLp = P.qEq.ofLp k) ∧
      (∀ i : P.toBoundedNLP.LowerIdx, P.toBoundedNLP.lbVal i ≤ x.ofLp i.1) ∧
      (∀ i : P.toBoundedNLP.UpperIdx, x.ofLp i.1 ≤ P.toBoundedNLP.ubVal i) := by
  constructor
  · rintro ⟨s, hs⟩
    rw [P.toBoundedNLP_isFeasible_iff] at hs
    refine ⟨fun j ↦ ?_, hs.2.1, hs.2.2.2⟩
    linarith [hs.1 j, hs.2.2.1 j]
  · rintro ⟨hineq, heq, hL, hU⟩
    refine ⟨WithLp.toLp 2 fun j ↦
        P.qIneq.ofLp j - (x.ofLp ⬝ᵥ (P.Q j *ᵥ x.ofLp) + (P.pIneq j).ofLp ⬝ᵥ x.ofLp), ?_⟩
    rw [P.toBoundedNLP_isFeasible_iff]
    refine ⟨fun j ↦ ?_, heq, fun j ↦ ?_, hL, hU⟩
    · simp
    · simp [hineq j]

private lemma ineqCoord_eq_qpObj (P : QCQPInstance n mIneq mEq) (j : Fin mIneq) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ (P.toBoundedNLP.ineqCon x).ofLp j) =
      fun x ↦ Optimization.qpObj ((2 : ℝ) • P.Q j) (P.pIneq j).ofLp x.ofLp -
        P.qIneq.ofLp j := by
  ext x
  rw [Optimization.qpObj_def]
  simp only [toBoundedNLP_def, WithLp.ofLp_toLp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- Every `QCQPInstance` induces a twice continuously differentiable `BoundedNLP`. -/
theorem toBoundedNLP_isC2 (P : QCQPInstance n mIneq mEq) : P.toBoundedNLP.IsC2 := by
  rw [BoundedNLP.isC2_iff]
  refine ⟨contDiff_qpObj_euc P.Q₀ P.p₀, (contDiff_piLp (p := 2)).2 fun j ↦ ?_,
    contDiff_linear_vec P.pEq P.qEq⟩
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      x.ofLp ⬝ᵥ (P.Q j *ᵥ x.ofLp) + (P.pIneq j).ofLp ⬝ᵥ x.ofLp - P.qIneq.ofLp j) =
      fun x ↦ Optimization.qpObj ((2 : ℝ) • P.Q j) (P.pIneq j).ofLp x.ofLp -
        P.qIneq.ofLp j := by
    ext x; rw [Optimization.qpObj_def]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  change ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦
    x.ofLp ⬝ᵥ (P.Q j *ᵥ x.ofLp) + (P.pIneq j).ofLp ⬝ᵥ x.ofLp - P.qIneq.ofLp j)
  rw [heq]
  exact (contDiff_qpObj_euc ((2 : ℝ) • P.Q j) (P.pIneq j)).sub contDiff_const

/-- Exact Hessian `2 • Q_j` of the quadratic inequality `xᵀ Q_j x + p_jᵀ x - q_j` when `Q_j`
is symmetric. -/
theorem hessianMatrix_ineqCon_coord_of_isSymm (P : QCQPInstance n mIneq mEq) {j : Fin mIneq}
    (hQj : (P.Q j).IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (fun y ↦ (P.toBoundedNLP.ineqCon y).ofLp j) x =
      (2 : ℝ) • P.Q j := by
  rw [P.ineqCoord_eq_qpObj j]
  exact hessianMatrix_qpObj_euc (hQj.smul (2 : ℝ)) (P.pIneq j) x (P.qIneq.ofLp j)

/-- Exact KKT Lagrangian Hessian `Q₀ + ∑ j, η_j • (2 • Q_j)` for symmetric `Q₀` and `Q_j`. -/
theorem boundedKKTLagrangianHessian_toBoundedNLP (P : QCQPInstance n mIneq mEq)
    (hQ₀ : P.Q₀.IsSymm) (hQ : ∀ j, (P.Q j).IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) (eta : EuclideanSpace ℝ (Fin mIneq))
    (lam : EuclideanSpace ℝ (Fin mEq)) :
    P.toBoundedNLP.boundedKKTLagrangianHessian x eta lam =
      P.Q₀ + ∑ j : Fin mIneq, eta.ofLp j • ((2 : ℝ) • P.Q j) := by
  have hobj : Optimization.hessianMatrix P.toBoundedNLP.obj x = P.Q₀ := by
    have heq : P.obj = fun y ↦ Optimization.qpObj P.Q₀ P.p₀.ofLp y.ofLp - 0 := by
      funext y; rw [obj_def, sub_zero]
    change Optimization.hessianMatrix P.obj x = P.Q₀
    rw [heq]; exact hessianMatrix_qpObj_euc hQ₀ P.p₀ x 0
  have hh : ∀ k : Fin mEq,
      Optimization.hessianMatrix (fun y ↦ (P.toBoundedNLP.eqCon y).ofLp k) x = 0 := fun k ↦
    hessianMatrix_linear_sub (P.pEq k) x (P.qEq.ofLp k)
  rw [BoundedNLP.boundedKKTLagrangianHessian_def, hobj]
  simp_rw [hh, smul_zero, Finset.sum_const_zero, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [P.hessianMatrix_ineqCon_coord_of_isSymm (hQ j) x]

/-- Objective convexity for convex QCQPs (`Q₀.PosSemidef`). -/
theorem convexOn_obj_of_posSemidef (P : QCQPInstance n mIneq mEq) (hQ₀ : P.Q₀.PosSemidef) :
    ConvexOn ℝ Set.univ P.obj := by
  have heq : P.obj = fun y ↦ Optimization.qpObj P.Q₀ P.p₀.ofLp y.ofLp - 0 := by
    funext y; rw [obj_def, sub_zero]
  rw [heq]
  exact convexOn_qpObj_euc_of_posSemidef hQ₀ P.p₀ 0

/-- Strict objective convexity when `Q₀.PosDef`. -/
theorem strictConvexOn_obj_of_posDef (P : QCQPInstance n mIneq mEq) (hQ₀ : P.Q₀.PosDef) :
    StrictConvexOn ℝ Set.univ P.obj := strictConvexOn_qpObj_euc_of_posDef hQ₀ P.p₀

/-- Every quadratic inequality constraint `xᵀ Q_j x + p_jᵀ x - q_j` is convex on `Set.univ`
when `(Q j).PosSemidef`. -/
theorem convexOn_ineqCon_coord_of_posSemidef (P : QCQPInstance n mIneq mEq) {j : Fin mIneq}
    (hQj : (P.Q j).PosSemidef) :
    ConvexOn ℝ Set.univ (fun x ↦ (P.toBoundedNLP.ineqCon x).ofLp j) := by
  rw [P.ineqCoord_eq_qpObj j]
  exact convexOn_qpObj_euc_of_posSemidef (hQj.smul (by norm_num : (0 : ℝ) ≤ 2))
    (P.pIneq j) (P.qIneq.ofLp j)

/-- The primal feasible set of a convex QCQP (`∀ j, (Q j).PosSemidef`) is convex. -/
theorem convex_feasiblePrimalSet (P : QCQPInstance n mIneq mEq)
    (hQ : ∀ j, (P.Q j).PosSemidef) : Convex ℝ P.feasiblePrimalSet := by
  rintro x hx y hy a b ha hb hab
  rw [P.mem_feasiblePrimalSet_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hc := (P.convexOn_ineqCon_coord_of_posSemidef (hQ j)).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [toBoundedNLP_def, WithLp.ofLp_toLp, smul_eq_mul] at hc
    have hle : a * (x.ofLp ⬝ᵥ (P.Q j *ᵥ x.ofLp) + (P.pIneq j).ofLp ⬝ᵥ x.ofLp - P.qIneq.ofLp j) +
        b * (y.ofLp ⬝ᵥ (P.Q j *ᵥ y.ofLp) + (P.pIneq j).ofLp ⬝ᵥ y.ofLp - P.qIneq.ofLp j) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr (hx.1 j)))
        (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (hy.1 j)))
    linarith
  · have hdot : (P.pEq k).ofLp ⬝ᵥ (a • x + b • y).ofLp =
        a * ((P.pEq k).ofLp ⬝ᵥ x.ofLp) + b * ((P.pEq k).ofLp ⬝ᵥ y.ofLp) := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hdot, hx.2.1 k, hy.2.1 k, ← add_mul, hab, one_mul]
  · change P.toBoundedNLP.lbVal i ≤ a * x.ofLp i.1 + b * y.ofLp i.1
    calc P.toBoundedNLP.lbVal i
        = a * P.toBoundedNLP.lbVal i + b * P.toBoundedNLP.lbVal i := by
          rw [← add_mul, hab, one_mul]
      _ ≤ a * x.ofLp i.1 + b * y.ofLp i.1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.1 i) ha)
            (mul_le_mul_of_nonneg_left (hy.2.2.1 i) hb)
  · change a * x.ofLp i.1 + b * y.ofLp i.1 ≤ P.toBoundedNLP.ubVal i
    calc a * x.ofLp i.1 + b * y.ofLp i.1
        ≤ a * P.toBoundedNLP.ubVal i + b * P.toBoundedNLP.ubVal i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.2 i) ha)
            (mul_le_mul_of_nonneg_left (hy.2.2.2 i) hb)
      _ = P.toBoundedNLP.ubVal i := by rw [← add_mul, hab, one_mul]

/-- Uniqueness of the primal global minimizer for a strictly convex QCQP (`Q₀.PosDef` and
`∀ j, (Q j).PosSemidef`). -/
theorem eq_of_isMinOn_of_posDef (P : QCQPInstance n mIneq mEq) (hQ₀ : P.Q₀.PosDef)
    (hQ : ∀ j, (P.Q j).PosSemidef) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ P.feasiblePrimalSet) (hy : y ∈ P.feasiblePrimalSet)
    (hxMin : IsMinOn P.obj P.feasiblePrimalSet x)
    (hyMin : IsMinOn P.obj P.feasiblePrimalSet y) : x = y :=
  eq_of_isMinOn_strictConvex (P.convex_feasiblePrimalSet hQ) (P.strictConvexOn_obj_of_posDef hQ₀)
    hx hy hxMin hyMin

end QCQPInstance

/-- Concrete non-degenerate `Fin 2` convex QCQP (`Q₀ = !![2, 1; 1, 2]`, quadratic inequality
`x₀² + x₁² - x₀ - x₁ ≤ 4`, linear equality `x₀ + x₁ = 2`, box bounds `0 ≤ x₀ ≤ 2, 0 ≤ x₁ ≤ 3`). -/
noncomputable def convexQCQPWitness : QCQPInstance 2 1 1 where
  Q₀ := Matrix.of ![![2, 1], ![1, 2]]
  p₀ := WithLp.toLp 2 ![-3, -3]
  Q := fun _ ↦ 1
  pIneq := fun _ ↦ WithLp.toLp 2 ![-1, -1]
  qIneq := WithLp.toLp 2 ![4]
  pEq := fun _ ↦ WithLp.toLp 2 ![1, 1]
  qEq := WithLp.toLp 2 ![2]
  lb := ![some 0, some 0]
  ub := ![some 2, some 3]

/-- Verified properties of `convexQCQPWitness`: `Q₀.PosDef`, `(Q 0).PosSemidef`, `IsC2`, convex
feasible set, feasibility at `(1, 1)`, strict interior initialization, and exact Lagrangian
Hessian `Q₀ + (2 * η₀) • 1`. -/
theorem convexQCQPWitness_properties :
    convexQCQPWitness.Q₀.PosDef ∧
      (∀ j, (convexQCQPWitness.Q j).PosSemidef) ∧
      convexQCQPWitness.toBoundedNLP.IsC2 ∧
      Convex ℝ convexQCQPWitness.feasiblePrimalSet ∧
      WithLp.toLp 2 ![(1 : ℝ), 1] ∈ convexQCQPWitness.feasiblePrimalSet ∧
      (∀ i : convexQCQPWitness.toBoundedNLP.LowerIdx,
        convexQCQPWitness.toBoundedNLP.lbVal i <
          convexQCQPWitness.toBoundedNLP.repairedInitPoint.x.ofLp i.1) ∧
      (∀ i : convexQCQPWitness.toBoundedNLP.UpperIdx,
        convexQCQPWitness.toBoundedNLP.repairedInitPoint.x.ofLp i.1 <
          convexQCQPWitness.toBoundedNLP.ubVal i) ∧
      (∀ x eta lam, convexQCQPWitness.toBoundedNLP.boundedKKTLagrangianHessian x eta lam =
        convexQCQPWitness.Q₀ + eta.ofLp 0 • ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hQ₀ : convexQCQPWitness.Q₀.PosDef := convexQPWitness_properties.1
  have hsym₀ : convexQCQPWitness.Q₀.IsSymm := hQ₀.isHermitian.isSymm
  have hQpsd : ∀ j : Fin 1, (convexQCQPWitness.Q j).PosSemidef := fun _ ↦
    Matrix.PosSemidef.one
  have hQsym : ∀ j : Fin 1, (convexQCQPWitness.Q j).IsSymm := fun _ ↦ Matrix.isSymm_one
  have hfeas : WithLp.toLp 2 ![(1 : ℝ), 1] ∈ convexQCQPWitness.feasiblePrimalSet := by
    rw [convexQCQPWitness.mem_feasiblePrimalSet_iff]
    refine ⟨fun j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j; simp [convexQCQPWitness, dotProduct, mulVec, Fin.sum_univ_two]
    · fin_cases k; simp [convexQCQPWitness, dotProduct, Fin.sum_univ_two]; norm_num
    · rcases i with ⟨k, hk⟩; fin_cases k <;>
        [rw [convexQCQPWitness.toBoundedNLP.lbVal_eq_of_eq_some (l := 0) rfl];
         rw [convexQCQPWitness.toBoundedNLP.lbVal_eq_of_eq_some (l := 0) rfl]] <;> norm_num
    · rcases i with ⟨k, hk⟩; fin_cases k <;>
        [rw [convexQCQPWitness.toBoundedNLP.ubVal_eq_of_eq_some (u := 2) rfl];
         rw [convexQCQPWitness.toBoundedNLP.ubVal_eq_of_eq_some (u := 3) rfl]] <;> norm_num
  have hstrict : ∀ i l u, convexQCQPWitness.toBoundedNLP.lb i = some l →
      convexQCQPWitness.toBoundedNLP.ub i = some u → l < u := by
    intro i l u hl hu; fin_cases i <;>
      simp [QCQPInstance.toBoundedNLP_def, convexQCQPWitness] at hl hu
    · linarith
    · linarith
  have hinit := convexQCQPWitness.toBoundedNLP.repairedInitPoint_strictInterior hstrict
  refine ⟨hQ₀, hQpsd, convexQCQPWitness.toBoundedNLP_isC2,
    convexQCQPWitness.convex_feasiblePrimalSet hQpsd, hfeas, hinit.1, hinit.2.1,
    fun x eta lam ↦ ?_⟩
  rw [convexQCQPWitness.boundedKKTLagrangianHessian_toBoundedNLP hsym₀ hQsym x eta lam]
  simp [convexQCQPWitness]

end QCQPBenchmarks

/-! ### 4. Simple Non-Convex Programs (`eq:nonconvex_programs`) -/

section SinProgramBenchmarks

/-- Simple non-convex program benchmark instance (`eq:nonconvex_programs`, Appendix C.4):
`min (1/2) xᵀ Q₀ x + p₀ᵀ sin(x)` subject to `p_jᵀ x ≤ q_j`, `p_kᵀ x = q_k`, `lb ≤ x ≤ ub`. -/
@[ext]
structure SinProgramInstance (n mIneq mEq : ℕ) where
  /-- Quadratic objective matrix `Q₀ ∈ ℝ^{n × n}`. -/
  Q₀ : Matrix (Fin n) (Fin n) ℝ
  /-- Trigonometric objective weight vector `p₀ ∈ ℝ^n`. -/
  p₀ : EuclideanSpace ℝ (Fin n)
  /-- Inequality constraint normal vectors `p_j ∈ ℝ^n`. -/
  pIneq : Fin mIneq → EuclideanSpace ℝ (Fin n)
  /-- Inequality constraint right-hand sides `q_j ∈ ℝ`. -/
  qIneq : EuclideanSpace ℝ (Fin mIneq)
  /-- Equality constraint normal vectors `p_k ∈ ℝ^n`. -/
  pEq : Fin mEq → EuclideanSpace ℝ (Fin n)
  /-- Equality constraint right-hand sides `q_k ∈ ℝ`. -/
  qEq : EuclideanSpace ℝ (Fin mEq)
  /-- Optional coordinatewise lower bounds (`none = -∞`). -/
  lb : Fin n → Option ℝ
  /-- Optional coordinatewise upper bounds (`none = +∞`). -/
  ub : Fin n → Option ℝ

namespace SinProgramInstance
variable {n mIneq mEq : ℕ}

/-- Objective `(1 / 2) xᵀ Q₀ x + p₀ᵀ sin(x)` evaluated coordinatewise. -/
@[expose] noncomputable def obj (P : SinProgramInstance n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (P.Q₀ *ᵥ x.ofLp)) + P.p₀.ofLp ⬝ᵥ (fun i ↦ Real.sin (x.ofLp i))

theorem obj_def (P : SinProgramInstance n mIneq mEq) (x : EuclideanSpace ℝ (Fin n)) :
    P.obj x =
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (P.Q₀ *ᵥ x.ofLp)) +
        P.p₀.ofLp ⬝ᵥ (fun i ↦ Real.sin (x.ofLp i)) := rfl

/-- Embedding of `SinProgramInstance` into the general `BoundedNLP` carrier. -/
@[expose] noncomputable def toBoundedNLP (P : SinProgramInstance n mIneq mEq) :
    BoundedNLP n mIneq mEq where
  obj := P.obj
  ineqCon := fun x ↦ WithLp.toLp 2 fun j ↦ (P.pIneq j).ofLp ⬝ᵥ x.ofLp - P.qIneq.ofLp j
  eqCon := fun x ↦ WithLp.toLp 2 fun k ↦ (P.pEq k).ofLp ⬝ᵥ x.ofLp - P.qEq.ofLp k
  lb := P.lb
  ub := P.ub

theorem toBoundedNLP_def (P : SinProgramInstance n mIneq mEq) :
    P.toBoundedNLP = {
      obj := P.obj
      ineqCon := fun x ↦ WithLp.toLp 2 fun j ↦ (P.pIneq j).ofLp ⬝ᵥ x.ofLp - P.qIneq.ofLp j
      eqCon := fun x ↦ WithLp.toLp 2 fun k ↦ (P.pEq k).ofLp ⬝ᵥ x.ofLp - P.qEq.ofLp k
      lb := P.lb
      ub := P.ub } := rfl

/-- Primal feasible set `{x | ∃ s, P.toBoundedNLP.IsFeasible x s}` of `P`. -/
def feasiblePrimalSet (P : SinProgramInstance n mIneq mEq) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ s, P.toBoundedNLP.IsFeasible x s}

@[grind =] theorem mem_feasiblePrimalSet_iff (P : SinProgramInstance n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasiblePrimalSet ↔
      (∀ j, (P.pIneq j).ofLp ⬝ᵥ x.ofLp ≤ P.qIneq.ofLp j) ∧
      (∀ k, (P.pEq k).ofLp ⬝ᵥ x.ofLp = P.qEq.ofLp k) ∧
      (∀ i : P.toBoundedNLP.LowerIdx, P.toBoundedNLP.lbVal i ≤ x.ofLp i.1) ∧
      (∀ i : P.toBoundedNLP.UpperIdx, x.ofLp i.1 ≤ P.toBoundedNLP.ubVal i) := by
  let Pqp : QPInstance n mIneq mEq :=
    { Q₀ := P.Q₀, p₀ := 0, pIneq := P.pIneq, qIneq := P.qIneq, pEq := P.pEq, qEq := P.qEq,
      lb := P.lb, ub := P.ub }
  have heq : P.toBoundedNLP.ineqCon = Pqp.toBoundedNLP.ineqCon ∧
      P.toBoundedNLP.eqCon = Pqp.toBoundedNLP.eqCon ∧
      P.toBoundedNLP.lb = Pqp.toBoundedNLP.lb ∧
      P.toBoundedNLP.ub = Pqp.toBoundedNLP.ub := ⟨rfl, rfl, rfl, rfl⟩
  change (∃ s, P.toBoundedNLP.IsFeasible x s) ↔ _
  have hiff : (∃ s, P.toBoundedNLP.IsFeasible x s) ↔ x ∈ Pqp.feasiblePrimalSet := by
    refine exists_congr fun s ↦ ?_
    rw [BoundedNLP.isFeasible_iff, BoundedNLP.isFeasible_iff, heq.1, heq.2.1]
    rfl
  rw [hiff, Pqp.mem_feasiblePrimalSet_iff]
  rfl

/-- Every `SinProgramInstance` induces a twice continuously differentiable `BoundedNLP`. -/
theorem toBoundedNLP_isC2 (P : SinProgramInstance n mIneq mEq) : P.toBoundedNLP.IsC2 := by
  rw [BoundedNLP.isC2_iff]
  refine ⟨?_, contDiff_linear_vec P.pIneq P.qIneq, contDiff_linear_vec P.pEq P.qEq⟩
  have heq : P.obj = fun x : EuclideanSpace ℝ (Fin n) ↦
      Optimization.qpObj P.Q₀ 0 x.ofLp +
        ∑ i : Fin n, P.p₀.ofLp i * Real.sin (EuclideanSpace.proj (𝕜 := ℝ) i x) := by
    ext x; rw [obj_def, Optimization.qpObj_zero_grad]; rfl
  change ContDiff ℝ 2 P.obj
  rw [heq]
  refine (contDiff_qpObj_euc P.Q₀ 0).add (ContDiff.sum fun i _ ↦ contDiff_const.mul ?_)
  exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Exact gradient `Q₀ x + (fun i ↦ p₀_i cos(x_i))` for symmetric `Q₀`. -/
theorem hasGradientAt_obj (P : SinProgramInstance n mIneq mEq) (hQ : P.Q₀.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt P.obj (WithLp.toLp 2 (P.Q₀ *ᵥ x.ofLp +
      fun i ↦ P.p₀.ofLp i * Real.cos (x.ofLp i))) x := by
  have heq : P.obj = fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (P.Q₀ *ᵥ y.ofLp)) +
        ∑ i : Fin n, P.p₀.ofLp i * Real.sin (EuclideanSpace.proj (𝕜 := ℝ) i y) := by
    ext y; rfl
  rw [heq]
  have hsin : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, P.p₀.ofLp i * Real.sin (EuclideanSpace.proj (𝕜 := ℝ) i y))
      (WithLp.toLp 2 fun i ↦ P.p₀.ofLp i * Real.cos (x.ofLp i)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((Real.hasDerivAt_sin (x.ofLp i)).comp_hasFDerivAt x
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x))).const_mul (P.p₀.ofLp i)
    refine hsum.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_dotProduct,
      sum_apply, smul_apply, smul_eq_mul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change P.p₀.ofLp i * (Real.cos (x.ofLp i) * v.ofLp i) =
      (P.p₀.ofLp i * Real.cos (x.ofLp i)) * v.ofLp i
    ring
  have hvec : WithLp.toLp 2 (P.Q₀ *ᵥ x.ofLp) +
      WithLp.toLp 2 (fun i ↦ P.p₀.ofLp i * Real.cos (x.ofLp i)) =
      WithLp.toLp 2 (P.Q₀ *ᵥ x.ofLp + fun i ↦ P.p₀.ofLp i * Real.cos (x.ofLp i)) := by
    ext i; rfl
  exact hvec ▸ hasGradientAt_fun_add (hasGradientAt_half_quad hQ x) hsin

/-- Exact objective Hessian `Q₀ - diagonal (fun i ↦ p₀_i sin(x_i))` for symmetric `Q₀`. -/
theorem hessianMatrix_obj_of_isSymm (P : SinProgramInstance n mIneq mEq) (hQ : P.Q₀.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix P.obj x =
      P.Q₀ - Matrix.diagonal (fun i ↦ P.p₀.ofLp i * Real.sin (x.ofLp i)) := by
  have hcd : ContDiff ℝ 2 P.obj := P.toBoundedNLP_isC2.contDiff_obj
  have hdiff : DifferentiableAt ℝ (fderiv ℝ P.obj) x :=
    ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hgrad : ∇ P.obj = fun y : EuclideanSpace ℝ (Fin n) ↦
      (Matrix.toEuclideanLin P.Q₀).toContinuousLinearMap y +
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
          (fun i ↦ P.p₀.ofLp i * Real.cos (EuclideanSpace.proj (𝕜 := ℝ) i y)) := by
    ext y i
    rw [(P.hasGradientAt_obj hQ y).gradient]
    rfl
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hcos : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        fun i ↦ P.p₀.ofLp i * Real.cos (EuclideanSpace.proj (𝕜 := ℝ) i y))
      (ContinuousLinearMap.pi fun i ↦
        (-(P.p₀.ofLp i * Real.sin (x.ofLp i))) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    rw [hasFDerivAt_pi]
    intro i
    have hd := ((Real.hasDerivAt_cos (x.ofLp i)).comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x))).const_mul (P.p₀.ofLp i)
    refine hd.congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hgrad_fd : HasFDerivAt (∇ P.obj)
      ((Matrix.toEuclideanLin P.Q₀).toContinuousLinearMap +
        E.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i ↦
          (-(P.p₀.ofLp i * Real.sin (x.ofLp i))) • EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
    rw [hgrad]
    exact (Matrix.toEuclideanLin P.Q₀).toContinuousLinearMap.hasFDerivAt.add
      (E.symm.toContinuousLinearMap.hasFDerivAt.comp x hcos)
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hgrad_fd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply,
    Matrix.sub_apply, Matrix.diagonal_apply]
  have h1 : ((Matrix.toEuclideanLin P.Q₀).toContinuousLinearMap
      (EuclideanSpace.single j (1 : ℝ))).ofLp k = P.Q₀ j k := by
    change (P.Q₀ *ᵥ Pi.single j (1 : ℝ)) k = P.Q₀ j k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hQ.apply j k]
  have h2 : (E.symm.toContinuousLinearMap ((ContinuousLinearMap.pi fun i ↦
      (-(P.p₀.ofLp i * Real.sin (x.ofLp i))) • EuclideanSpace.proj (𝕜 := ℝ) i)
      (EuclideanSpace.single j (1 : ℝ)))).ofLp k =
      -(if j = k then P.p₀.ofLp j * Real.sin (x.ofLp j) else 0) := by
    change ((ContinuousLinearMap.pi fun i ↦
        (-(P.p₀.ofLp i * Real.sin (x.ofLp i))) • EuclideanSpace.proj (𝕜 := ℝ) i)
        (EuclideanSpace.single j (1 : ℝ))) k = _
    rw [ContinuousLinearMap.pi_apply]
    change -(P.p₀.ofLp k * Real.sin (x.ofLp k)) *
        (EuclideanSpace.single j (1 : ℝ)).ofLp k = _
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [h1, h2]; ring

/-- Exact KKT Lagrangian Hessian for `SinProgramInstance` (all constraints are affine). -/
theorem boundedKKTLagrangianHessian_toBoundedNLP (P : SinProgramInstance n mIneq mEq)
    (hQ : P.Q₀.IsSymm) (x : EuclideanSpace ℝ (Fin n)) (eta : EuclideanSpace ℝ (Fin mIneq))
    (lam : EuclideanSpace ℝ (Fin mEq)) :
    P.toBoundedNLP.boundedKKTLagrangianHessian x eta lam =
      P.Q₀ - Matrix.diagonal (fun i ↦ P.p₀.ofLp i * Real.sin (x.ofLp i)) := by
  have hobj : Optimization.hessianMatrix P.toBoundedNLP.obj x =
      P.Q₀ - Matrix.diagonal (fun i ↦ P.p₀.ofLp i * Real.sin (x.ofLp i)) :=
    P.hessianMatrix_obj_of_isSymm hQ x
  have hg : ∀ j : Fin mIneq,
      Optimization.hessianMatrix (fun y ↦ (P.toBoundedNLP.ineqCon y).ofLp j) x = 0 := fun j ↦
    hessianMatrix_linear_sub (P.pIneq j) x (P.qIneq.ofLp j)
  have hh : ∀ k : Fin mEq,
      Optimization.hessianMatrix (fun y ↦ (P.toBoundedNLP.eqCon y).ofLp k) x = 0 := fun k ↦
    hessianMatrix_linear_sub (P.pEq k) x (P.qEq.ofLp k)
  rw [BoundedNLP.boundedKKTLagrangianHessian_def, hobj]
  simp_rw [hg, hh, smul_zero, Finset.sum_const_zero, add_zero]

/-- The primal feasible set of any `SinProgramInstance` is convex. -/
theorem convex_feasiblePrimalSet (P : SinProgramInstance n mIneq mEq) :
    Convex ℝ P.feasiblePrimalSet := by
  have heq : P.feasiblePrimalSet =
      {x : EuclideanSpace ℝ (Fin n) |
        (∀ j, (P.pIneq j).ofLp ⬝ᵥ x.ofLp ≤ P.qIneq.ofLp j) ∧
        (∀ k, (P.pEq k).ofLp ⬝ᵥ x.ofLp = P.qEq.ofLp k) ∧
        (∀ i : P.toBoundedNLP.LowerIdx, P.toBoundedNLP.lbVal i ≤ x.ofLp i.1) ∧
        (∀ i : P.toBoundedNLP.UpperIdx, x.ofLp i.1 ≤ P.toBoundedNLP.ubVal i)} := by
    ext x; exact P.mem_feasiblePrimalSet_iff x
  rw [heq]
  change Convex ℝ {x : EuclideanSpace ℝ (Fin n) |
    (∀ j, (P.pIneq j).ofLp ⬝ᵥ x.ofLp ≤ P.qIneq.ofLp j) ∧
    (∀ k, (P.pEq k).ofLp ⬝ᵥ x.ofLp = P.qEq.ofLp k) ∧
    (∀ i : {i : Fin n // (P.lb i).isSome}, (P.lb i.1).get i.2 ≤ x.ofLp i.1) ∧
    (∀ i : {i : Fin n // (P.ub i).isSome}, x.ofLp i.1 ≤ (P.ub i.1).get i.2)}
  exact convex_linear_box_set P.pIneq P.qIneq P.pEq P.qEq P.lb P.ub

end SinProgramInstance

/-- Concrete non-degenerate `Fin 2` simple non-convex program (`Q₀ = 1`, `p₀ = ![4, 0]`,
Appendix C.4 `eq:nonconvex_programs`) where `Q₀.PosDef` and the constraints are convex, yet the
`p₀ᵀ sin(x)` term breaks global convexity of the objective. -/
noncomputable def simpleNonconvexWitness : SinProgramInstance 2 1 1 where
  Q₀ := 1
  p₀ := WithLp.toLp 2 ![4, 0]
  pIneq := fun _ ↦ WithLp.toLp 2 ![1, 2]
  qIneq := WithLp.toLp 2 ![4]
  pEq := fun _ ↦ WithLp.toLp 2 ![1, 1]
  qEq := WithLp.toLp 2 ![2]
  lb := ![some 0, some 0]
  ub := ![some 4, some 4]

/-- Verified properties of `simpleNonconvexWitness`: `Q₀.PosDef`, `IsC2`, failure of
`ConvexOn ℝ Set.univ`, convex feasible set, feasibility at `(1, 1)`, strict interior
initialization, and exact Lagrangian Hessian `1 - diagonal ![4 sin(x₀), 0]`. -/
theorem simpleNonconvexWitness_properties :
    simpleNonconvexWitness.Q₀.PosDef ∧
      simpleNonconvexWitness.toBoundedNLP.IsC2 ∧
      ¬ ConvexOn ℝ Set.univ simpleNonconvexWitness.obj ∧
      Convex ℝ simpleNonconvexWitness.feasiblePrimalSet ∧
      WithLp.toLp 2 ![(1 : ℝ), 1] ∈ simpleNonconvexWitness.feasiblePrimalSet ∧
      (∀ i : simpleNonconvexWitness.toBoundedNLP.LowerIdx,
        simpleNonconvexWitness.toBoundedNLP.lbVal i <
          simpleNonconvexWitness.toBoundedNLP.repairedInitPoint.x.ofLp i.1) ∧
      (∀ i : simpleNonconvexWitness.toBoundedNLP.UpperIdx,
        simpleNonconvexWitness.toBoundedNLP.repairedInitPoint.x.ofLp i.1 <
          simpleNonconvexWitness.toBoundedNLP.ubVal i) ∧
      (∀ x eta lam, simpleNonconvexWitness.toBoundedNLP.boundedKKTLagrangianHessian x eta lam =
        1 - Matrix.diagonal (fun i ↦ simpleNonconvexWitness.p₀.ofLp i * Real.sin (x.ofLp i))) := by
  have hQ₀ : simpleNonconvexWitness.Q₀.PosDef := Matrix.PosDef.one
  have hnot_conv : ¬ ConvexOn ℝ Set.univ simpleNonconvexWitness.obj := by
    intro hconv
    have h := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (Set.mem_univ (WithLp.toLp 2 ![Real.pi, 0]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ) • WithLp.toLp 2 ![Real.pi, 0] = WithLp.toLp 2 ![Real.pi / 2, 0] := by
      ext i; fin_cases i <;> simp [div_eq_inv_mul]
    rw [hmid] at h
    simp only [SinProgramInstance.obj_def, simpleNonconvexWitness, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_two, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two] at h
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hfeas : WithLp.toLp 2 ![(1 : ℝ), 1] ∈ simpleNonconvexWitness.feasiblePrimalSet := by
    rw [simpleNonconvexWitness.mem_feasiblePrimalSet_iff]
    refine ⟨fun j ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j; simp [simpleNonconvexWitness, dotProduct, Fin.sum_univ_two]; norm_num
    · fin_cases k; simp [simpleNonconvexWitness, dotProduct, Fin.sum_univ_two]; norm_num
    · rcases i with ⟨k, hk⟩; fin_cases k <;>
        [rw [simpleNonconvexWitness.toBoundedNLP.lbVal_eq_of_eq_some (l := 0) rfl];
         rw [simpleNonconvexWitness.toBoundedNLP.lbVal_eq_of_eq_some (l := 0) rfl]] <;> norm_num
    · rcases i with ⟨k, hk⟩; fin_cases k <;>
        [rw [simpleNonconvexWitness.toBoundedNLP.ubVal_eq_of_eq_some (u := 4) rfl];
         rw [simpleNonconvexWitness.toBoundedNLP.ubVal_eq_of_eq_some (u := 4) rfl]] <;> norm_num
  have hstrict : ∀ i l u, simpleNonconvexWitness.toBoundedNLP.lb i = some l →
      simpleNonconvexWitness.toBoundedNLP.ub i = some u → l < u := by
    intro i l u hl hu; fin_cases i <;>
      simp [SinProgramInstance.toBoundedNLP_def, simpleNonconvexWitness] at hl hu <;> linarith
  have hinit := simpleNonconvexWitness.toBoundedNLP.repairedInitPoint_strictInterior hstrict
  exact ⟨hQ₀, simpleNonconvexWitness.toBoundedNLP_isC2, hnot_conv,
    simpleNonconvexWitness.convex_feasiblePrimalSet, hfeas, hinit.1, hinit.2.1, fun x eta lam ↦
      simpleNonconvexWitness.boundedKKTLagrangianHessian_toBoundedNLP
        Matrix.isSymm_one x eta lam⟩

end SinProgramBenchmarks

end Papers.arxiv_2410_15731
