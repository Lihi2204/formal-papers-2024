module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14758.NonvacuityWitness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Formal Source Discrepancies Families and Counterexamples #1–#4 (`arxiv-2404.14758`)

Constructs reusable `FiniteSumProblem` families (`constQuadCosProblem`, `stdQuadProblem`,
`twoTypeQuadProblem`) satisfying all standing assumptions of `arXiv:2404.14758`, together with
compiling formal counterexamples for Errata #1–#4 (companion counterexamples #5–#9 live in
`ErrataWitnesses.lean`):

1. `erratum1_paperNeighborhood_loewner_fails` (`Convergence_analysis.tex:11-15`, Definition 3,
   `\ref{d:neighborhood}`): quadratic radius `‖x - x*‖_H² < (μ^{3/2}/L) r` fails the Hessian
   Loewner stability bound `∇²f(x) ≤ (1 + r) • ∇²f(x*)` under problem rescaling.
2. `erratum2_lemma3_missing_delta_log_bounds` (`Convergence_analysis.tex:46-56`, Lemma 3,
   `\ref{lma3}`): the stated `∀ δ > 0` quantifier fails at `δ = 2` (`n = 2, b = 1`), where
   `ln(n / (b δ)) = 0` gives success probability `0 < 1 - δ (b / n)² = 1 / 2`.
3. `erratum3_lemma4_missing_eta_bound` (`Convergence_analysis.tex:62-67`, Lemma 4, `\ref{MVT}`):
   omitting `η ≤ 1 / (4 √α)` admits large `η` (`η = 20000`) inside the neighborhood where
   `‖Ĥ⁻¹ g_t‖_H > 2 √α ‖Δ_t‖_H`.
4. `erratum4_remark2b_from_T_to_L_fails` (`Convergence_analysis.tex:234-237`, Remark 2(b),
   `\eqref{from_T_to_L}`): a high-variance batch at step `T_0` can jump directly from
   `< (κ α² γ / n) ‖Δ̃‖_H²` above `e² ‖Δ̃‖_H²` without triggering `L_1`, refuting probability `1`.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2404_14758

section ConstQuadCosHelpers

/-- Constant-component `FiniteSumProblem (Fin d) n` built from `quadCosSum a b`. -/
noncomputable def constQuadCosProblem {d : ℕ} [NeZero d] (n : ℕ) [NeZero n]
    (a b : Fin d → ℝ) (mu lam L : ℝ) (hmu_pos : 0 < mu) (hlam_nn : 0 ≤ lam) (hL_pos : 0 < L)
    (hconv : ∀ i : Fin d, |b i| ≤ 2 * a i)
    (hstrong : ∀ i : Fin d, mu ≤ 2 * a i - |b i|)
    (hlip : ∀ i : Fin d, 2 * |a i| + |b i| ≤ lam)
    (hhess : ∀ i : Fin d, |b i| ≤ L) : FiniteSumProblem (Fin d) n where
  ψ := fun _ ↦ quadCosSum a b
  lam := lam
  mu := mu
  L := L
  hlam_nn := hlam_nn
  hmu_pos := hmu_pos
  hL_pos := hL_pos
  ψ_convex := fun _ ↦ convexOn_quadCosSum hconv
  ψ_smooth := fun _ ↦ hasLipschitzGrad_quadCosSum hlam_nn hlip
  f_contDiff := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (n : ℝ)⁻¹ * ∑ _i : Fin n, quadCosSum a b x) = quadCosSum a b := by
      ext x
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      simp [Finset.sum_const, nsmul_eq_mul, hn0]
    rw [heq]
    exact contDiff_quadCosSum a b
  f_strongConvex := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (n : ℝ)⁻¹ * ∑ _i : Fin n, quadCosSum a b x) = quadCosSum a b := by
      ext x
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      simp [Finset.sum_const, nsmul_eq_mul, hn0]
    rw [heq]
    exact strongConvexOn_quadCosSum hstrong
  hessian_lip := fun x y ↦ by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
        (n : ℝ)⁻¹ * ∑ _i : Fin n, quadCosSum a b z) = quadCosSum a b := by
      ext z
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      simp [Finset.sum_const, nsmul_eq_mul, hn0]
    rw [heq]
    exact hessian_lip_quadCosSum hL_pos.le hhess x y

/-- Objective equality `(constQuadCosProblem ...).obj = quadCosSum a b`. -/
lemma constQuadCosProblem_obj {d : ℕ} [NeZero d] (n : ℕ) [NeZero n]
    (a b : Fin d → ℝ) (mu lam L : ℝ) {hmu_pos : 0 < mu} {hlam_nn : 0 ≤ lam} {hL_pos : 0 < L}
    {hconv : ∀ i : Fin d, |b i| ≤ 2 * a i}
    {hstrong : ∀ i : Fin d, mu ≤ 2 * a i - |b i|}
    {hlip : ∀ i : Fin d, 2 * |a i| + |b i| ≤ lam}
    {hhess : ∀ i : Fin d, |b i| ≤ L} :
    (constQuadCosProblem n a b mu lam L hmu_pos hlam_nn hL_pos hconv hstrong hlip hhess).obj =
      quadCosSum a b := by
  ext x
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [FiniteSumProblem.obj_def]
  simp [constQuadCosProblem, Finset.sum_const, nsmul_eq_mul, hn0]

/-- Standard 1D quadratic finite-sum problem `f(x) = x₀² / 2` (`μ = λ = L = 1`). -/
noncomputable def stdQuadProblem (n : ℕ) [NeZero n] : FiniteSumProblem (Fin 1) n :=
  constQuadCosProblem n ![1 / 2] ![0] 1 1 1
    (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ by fin_cases i; norm_num)
    (fun i ↦ by fin_cases i; norm_num)
    (fun i ↦ by fin_cases i; norm_num)
    (fun i ↦ by fin_cases i; norm_num)

/-- Objective equality `(stdQuadProblem n).obj = quadCosSum ![1 / 2] ![0]`. -/
lemma stdQuadProblem_obj (n : ℕ) [NeZero n] :
    (stdQuadProblem n).obj = quadCosSum ![1 / 2] ![0] :=
  constQuadCosProblem_obj n _ _ _ _ _

/-- Condition number `(stdQuadProblem n).kappa = 1`. -/
lemma stdQuadProblem_kappa (n : ℕ) [NeZero n] : (stdQuadProblem n).kappa = 1 := by
  rw [FiniteSumProblem.kappa_def]
  simp [stdQuadProblem, constQuadCosProblem]

/-- Membership characterization for `paperNeighborhood` on `Fin d`. -/
lemma mem_paperNeighborhood_iff_loc {d n : ℕ} [NeZero d] [NeZero n]
    (P : FiniteSumProblem (Fin d) n) (xStar x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    x ∈ paperNeighborhood P xStar r ↔
      P.localNorm xStar (x - xStar) ^ 2 < (P.mu ^ ((3 : ℝ) / 2) / P.L) * r :=
  Iff.rfl

/-- `(0, 0)` entry of `Optimization.hessianMat (quadCosSum ![a0] ![b0]) x`. -/
lemma hessianMat_quadCosSum_fin1_zero_zero (a0 b0 : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMat (quadCosSum ![a0] ![b0]) x 0 0 =
      2 * a0 + b0 * Real.cos (x 0) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have h1 : e0.ofLp ⬝ᵥ (Optimization.hessianMat (quadCosSum ![a0] ![b0]) x *ᵥ e0.ofLp) =
      Optimization.hessianMat (quadCosSum ![a0] ![b0]) x 0 0 := by
    simp [e0, dotProduct, Matrix.mulVec]
  have h2 := Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator
    (quadCosSum ![a0] ![b0]) x e0 e0
  rw [h1, hessianOperator_quadCosSum] at h2
  rw [h2, PiLp.inner_apply, Fin.sum_univ_one]
  simp [e0, hessQuadCosSum_apply]

private lemma not_le_of_entry00_lt {M N : Matrix (Fin 1) (Fin 1) ℝ} (h : M 0 0 < N 0 0) :
    ¬ (N ≤ M) := by
  intro hle
  let u : Fin 1 → ℝ := fun _ ↦ 1
  have hpsd : (M - N).PosSemidef := Matrix.le_iff.mp hle
  have hquad := hpsd.dotProduct_mulVec_nonneg u
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Fin.sum_univ_one, u,
    mul_one, one_mul, sub_nonneg] at hquad
  linarith

/-- Any `1 × 1` matrix with `(0, 0)` entry `c` equals `c • 1`. -/
lemma smul_one_eq_of_entry00 {M : Matrix (Fin 1) (Fin 1) ℝ} {c : ℝ}
    (hc : M 0 0 = c) : M = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simpa using hc

/-- Explicit 1D local Mahalanobis norm `√c * |v 0|` when `P.hess x 0 0 = c`. -/
lemma localNorm_fin1_of_hess00 {n : ℕ} [NeZero n] {P : FiniteSumProblem (Fin 1) n}
    (x v : EuclideanSpace ℝ (Fin 1)) {c : ℝ} (hc0 : 0 ≤ c) (hc : P.hess x 0 0 = c) :
    P.localNorm x v = Real.sqrt c * |v 0| := by
  rw [FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_def,
    ← FiniteSumProblem.hess_def, smul_one_eq_of_entry00 hc]
  have hdot : v.ofLp ⬝ᵥ ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v.ofLp) = c * (v 0) ^ 2 := by
    simp [dotProduct, Matrix.mulVec]
    ring
  rw [hdot, Real.sqrt_mul hc0, Real.sqrt_sq_eq_abs]

private lemma twoTypeQuad_avg {d n : ℕ} [NeZero n] (a0 a1 : Fin d → ℝ)
    (havg : ∀ j, a0 j + ((n - 1 : ℕ) : ℝ) * a1 j = (n : ℝ) * (1 / 2)) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, (if i = 0 then quadCosSum a0 0 else quadCosSum a1 0) x) =
      quadCosSum (fun _ ↦ 1 / 2) 0 := by
  ext x
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum_i : ∑ i : Fin n, (if i = 0 then quadCosSum a0 0 else quadCosSum a1 0) x =
      quadCosSum a0 0 x + ((n - 1 : ℕ) : ℝ) * quadCosSum a1 0 x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
    simp only [↓reduceIte]
    have her : ∑ i ∈ Finset.univ.erase (0 : Fin n),
        (if i = 0 then quadCosSum a0 0 else quadCosSum a1 0) x =
        ∑ _i ∈ Finset.univ.erase (0 : Fin n), quadCosSum a1 0 x :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      nsmul_eq_mul]
  rw [hsum_i, quadCosSum_def, quadCosSum_def, quadCosSum_def, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [quadCos1D_def, Pi.zero_apply, zero_mul, add_zero]
  calc
    (n : ℝ)⁻¹ * (a0 j * x j ^ 2 + (n - 1 : ℕ) * (a1 j * x j ^ 2))
        = (n : ℝ)⁻¹ * ((a0 j + (n - 1 : ℕ) * a1 j) * x j ^ 2) := by ring
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 2) * x j ^ 2) := by rw [havg j]
    _ = 1 / 2 * x j ^ 2 := by field_simp [hn0]

/-- Heterogeneous two-type quadratic `FiniteSumProblem (Fin d) n` whose empirical average is the
isotropic quadratic `∑ j, x_j² / 2` (`μ = 1, L = 1`). -/
noncomputable def twoTypeQuadProblem {d : ℕ} [NeZero d] (n : ℕ) [NeZero n]
    (a0 a1 : Fin d → ℝ) (lam : ℝ) (hlam_nn : 0 ≤ lam)
    (ha0_nn : ∀ j, 0 ≤ a0 j) (ha0_le : ∀ j, 2 * a0 j ≤ lam)
    (ha1_nn : ∀ j, 0 ≤ a1 j) (ha1_le : ∀ j, 2 * a1 j ≤ lam)
    (havg : ∀ j, a0 j + ((n - 1 : ℕ) : ℝ) * a1 j = (n : ℝ) * (1 / 2)) :
    FiniteSumProblem (Fin d) n where
  ψ := fun i ↦ if i = 0 then quadCosSum a0 0 else quadCosSum a1 0
  lam := lam
  mu := 1
  L := 1
  hlam_nn := hlam_nn
  hmu_pos := by norm_num
  hL_pos := by norm_num
  ψ_convex := fun i ↦ by
    split_ifs <;> refine convexOn_quadCosSum fun j ↦ ?_ <;> simp [ha0_nn j, ha1_nn j]
  ψ_smooth := fun i ↦ by
    split_ifs
    · exact hasLipschitzGrad_quadCosSum hlam_nn fun j ↦ by
        simp [abs_of_nonneg (ha0_nn j), ha0_le j]
    · exact hasLipschitzGrad_quadCosSum hlam_nn fun j ↦ by
        simp [abs_of_nonneg (ha1_nn j), ha1_le j]
  f_contDiff := by rw [twoTypeQuad_avg a0 a1 havg]; exact contDiff_quadCosSum _ _
  f_strongConvex := by
    rw [twoTypeQuad_avg a0 a1 havg]
    exact strongConvexOn_quadCosSum fun _ ↦ by simp
  hessian_lip := fun x y ↦ by
    rw [twoTypeQuad_avg a0 a1 havg]
    exact hessian_lip_quadCosSum (by norm_num) (fun _ ↦ by simp) x y

/-- Objective equality `(twoTypeQuadProblem ...).obj = quadCosSum (fun _ ↦ 1 / 2) 0`. -/
lemma twoTypeQuadProblem_obj {d n : ℕ} [NeZero d] [NeZero n]
    (a0 a1 : Fin d → ℝ) (lam : ℝ) {hlam_nn : 0 ≤ lam}
    {ha0_nn : ∀ j, 0 ≤ a0 j} {ha0_le : ∀ j, 2 * a0 j ≤ lam}
    {ha1_nn : ∀ j, 0 ≤ a1 j} {ha1_le : ∀ j, 2 * a1 j ≤ lam}
    {havg : ∀ j, a0 j + ((n - 1 : ℕ) : ℝ) * a1 j = (n : ℝ) * (1 / 2)} :
    (twoTypeQuadProblem n a0 a1 lam hlam_nn ha0_nn ha0_le ha1_nn ha1_le havg).obj =
      quadCosSum (fun _ ↦ 1 / 2) 0 := by
  ext x
  rw [FiniteSumProblem.obj_def]
  exact congrFun (twoTypeQuad_avg a0 a1 havg) x

/-- Identity Hessian `(twoTypeQuadProblem ...).hess x = 1`. -/
lemma twoTypeQuadProblem_hess {d n : ℕ} [NeZero d] [NeZero n]
    (a0 a1 : Fin d → ℝ) (lam : ℝ) {hlam_nn : 0 ≤ lam}
    {ha0_nn : ∀ j, 0 ≤ a0 j} {ha0_le : ∀ j, 2 * a0 j ≤ lam}
    {ha1_nn : ∀ j, 0 ≤ a1 j} {ha1_le : ∀ j, 2 * a1 j ≤ lam}
    {havg : ∀ j, a0 j + ((n - 1 : ℕ) : ℝ) * a1 j = (n : ℝ) * (1 / 2)}
    (x : EuclideanSpace ℝ (Fin d)) :
    (twoTypeQuadProblem n a0 a1 lam hlam_nn ha0_nn ha0_le ha1_nn ha1_le havg).hess x = 1 := by
  rw [FiniteSumProblem.hess_def, twoTypeQuadProblem_obj]
  ext i j
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have h1 : ei.ofLp ⬝ᵥ
      (Optimization.hessianMat (quadCosSum (fun _ ↦ (1 / 2 : ℝ)) 0) x *ᵥ ej.ofLp) =
      Optimization.hessianMat (quadCosSum (fun _ ↦ (1 / 2 : ℝ)) 0) x i j := by
    simp [ei, ej, dotProduct, Matrix.mulVec]
  have h2 := Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator
    (quadCosSum (fun _ : Fin d ↦ (1 / 2 : ℝ)) 0) x ei ej
  rw [h1, hessianOperator_quadCosSum] at h2
  rw [h2, PiLp.inner_apply]
  simp [ei, ej, hessQuadCosSum_apply, Matrix.one_apply, eq_comm]

/-- Squared local Mahalanobis norm on `twoTypeQuadProblem` equals `∑ j, v j ^ 2`. -/
lemma twoTypeQuadProblem_localNorm_sq {d n : ℕ} [NeZero d] [NeZero n]
    (a0 a1 : Fin d → ℝ) (lam : ℝ) {hlam_nn : 0 ≤ lam}
    {ha0_nn : ∀ j, 0 ≤ a0 j} {ha0_le : ∀ j, 2 * a0 j ≤ lam}
    {ha1_nn : ∀ j, 0 ≤ a1 j} {ha1_le : ∀ j, 2 * a1 j ≤ lam}
    {havg : ∀ j, a0 j + ((n - 1 : ℕ) : ℝ) * a1 j = (n : ℝ) * (1 / 2)}
    (x v : EuclideanSpace ℝ (Fin d)) :
    (twoTypeQuadProblem n a0 a1 lam hlam_nn ha0_nn ha0_le ha1_nn ha1_le havg).localNorm x v ^ 2 =
      ∑ j : Fin d, v j ^ 2 := by
  rw [FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_def,
    ← FiniteSumProblem.hess_def, twoTypeQuadProblem_hess, Matrix.one_mulVec]
  have hdot : v.ofLp ⬝ᵥ v.ofLp = ∑ j : Fin d, v j ^ 2 := by
    simp [dotProduct, sq]
  rw [hdot, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]

/-- Exact gradient `(twoTypeQuadProblem ...).grad x = x`. -/
lemma twoTypeQuadProblem_grad {d n : ℕ} [NeZero d] [NeZero n]
    (a0 a1 : Fin d → ℝ) (lam : ℝ) {hlam_nn : 0 ≤ lam}
    {ha0_nn : ∀ j, 0 ≤ a0 j} {ha0_le : ∀ j, 2 * a0 j ≤ lam}
    {ha1_nn : ∀ j, 0 ≤ a1 j} {ha1_le : ∀ j, 2 * a1 j ≤ lam}
    {havg : ∀ j, a0 j + ((n - 1 : ℕ) : ℝ) * a1 j = (n : ℝ) * (1 / 2)}
    (x : EuclideanSpace ℝ (Fin d)) :
    (twoTypeQuadProblem n a0 a1 lam hlam_nn ha0_nn ha0_le ha1_nn ha1_le havg).grad x = x := by
  rw [FiniteSumProblem.grad_def, twoTypeQuadProblem_obj, gradient_quadCosSum]
  ext j
  simp [gradQuadCosSum_apply]

/-- Condition number `(twoTypeQuadProblem ...).kappa = lam`. -/
lemma twoTypeQuadProblem_kappa {d n : ℕ} [NeZero d] [NeZero n]
    (a0 a1 : Fin d → ℝ) (lam : ℝ) {hlam_nn : 0 ≤ lam}
    {ha0_nn : ∀ j, 0 ≤ a0 j} {ha0_le : ∀ j, 2 * a0 j ≤ lam}
    {ha1_nn : ∀ j, 0 ≤ a1 j} {ha1_le : ∀ j, 2 * a1 j ≤ lam}
    {havg : ∀ j, a0 j + ((n - 1 : ℕ) : ℝ) * a1 j = (n : ℝ) * (1 / 2)} :
    (twoTypeQuadProblem n a0 a1 lam hlam_nn ha0_nn ha0_le ha1_nn ha1_le havg).kappa = lam := by
  rw [FiniteSumProblem.kappa_def]
  simp [twoTypeQuadProblem]

/-- Global minimality of `0` for `twoTypeQuadProblem`. -/
lemma twoTypeQuadProblem_isMinOn_zero {d n : ℕ} [NeZero d] [NeZero n]
    (a0 a1 : Fin d → ℝ) (lam : ℝ) {hlam_nn : 0 ≤ lam}
    {ha0_nn : ∀ j, 0 ≤ a0 j} {ha0_le : ∀ j, 2 * a0 j ≤ lam}
    {ha1_nn : ∀ j, 0 ≤ a1 j} {ha1_le : ∀ j, 2 * a1 j ≤ lam}
    {havg : ∀ j, a0 j + ((n - 1 : ℕ) : ℝ) * a1 j = (n : ℝ) * (1 / 2)} :
    IsMinOn (twoTypeQuadProblem n a0 a1 lam hlam_nn ha0_nn ha0_le ha1_nn ha1_le havg).obj
      Set.univ 0 := by
  rw [twoTypeQuadProblem_obj]
  exact isMinOn_quadCosSum_zero fun _ ↦ by simp

/-- Coordinate formula for `svrgGrad` on `twoTypeQuadProblem`. -/
lemma twoTypeQuadProblem_svrgGrad_apply {d n b : ℕ} [NeZero d] [NeZero n]
    (a0 a1 : Fin d → ℝ) (lam : ℝ) {hlam_nn : 0 ≤ lam}
    {ha0_nn : ∀ j, 0 ≤ a0 j} {ha0_le : ∀ j, 2 * a0 j ≤ lam}
    {ha1_nn : ∀ j, 0 ≤ a1 j} {ha1_le : ∀ j, 2 * a1 j ≤ lam}
    {havg : ∀ j, a0 j + ((n - 1 : ℕ) : ℝ) * a1 j = (n : ℝ) * (1 / 2)}
    (β : Batch n b) (xtilde x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    svrgGrad (twoTypeQuadProblem n a0 a1 lam hlam_nn ha0_nn ha0_le ha1_nn ha1_le havg)
      β xtilde x j =
      ((b : ℝ)⁻¹ * ∑ m : Fin b, 2 * (if β m = 0 then a0 j else a1 j)) * (x j - xtilde j) +
        xtilde j := by
  set P := twoTypeQuadProblem n a0 a1 lam hlam_nn ha0_nn ha0_le ha1_nn ha1_le havg
  have hcomp : ∀ i : Fin n, ∀ y : EuclideanSpace ℝ (Fin d),
      gradient (P.ψ i) y j = 2 * (if i = 0 then a0 j else a1 j) * y j := fun i y ↦ by
    dsimp [P, twoTypeQuadProblem]
    split_ifs <;> simp [gradient_quadCosSum, gradQuadCosSum_apply]
  rw [svrgGrad_def, batchGrad_def, batchGrad_def, twoTypeQuadProblem_grad]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, hcomp, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hfactor : ∑ m : Fin b,
      ((b : ℝ)⁻¹ * (2 * (if β m = 0 then a0 j else a1 j) * x j) -
        (b : ℝ)⁻¹ * (2 * (if β m = 0 then a0 j else a1 j) * xtilde j)) =
      ∑ m : Fin b, (b : ℝ)⁻¹ * (2 * (if β m = 0 then a0 j else a1 j)) * (x j - xtilde j) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Coordinate formula for `svrnStep` with `Hhat = 1` on `twoTypeQuadProblem`. -/
lemma twoTypeQuadProblem_svrnStep_apply {d n b : ℕ} [NeZero d] [NeZero n]
    (a0 a1 : Fin d → ℝ) (lam : ℝ) {hlam_nn : 0 ≤ lam}
    {ha0_nn : ∀ j, 0 ≤ a0 j} {ha0_le : ∀ j, 2 * a0 j ≤ lam}
    {ha1_nn : ∀ j, 0 ≤ a1 j} {ha1_le : ∀ j, 2 * a1 j ≤ lam}
    {havg : ∀ j, a0 j + ((n - 1 : ℕ) : ℝ) * a1 j = (n : ℝ) * (1 / 2)}
    (eta : ℝ) (xtilde : EuclideanSpace ℝ (Fin d)) (β : Batch n b)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    svrnStep (twoTypeQuadProblem n a0 a1 lam hlam_nn ha0_nn ha0_le ha1_nn ha1_le havg)
      1 eta xtilde β x j =
      x j - eta * (((b : ℝ)⁻¹ * ∑ m : Fin b, 2 * (if β m = 0 then a0 j else a1 j)) *
        (x j - xtilde j) + xtilde j) := by
  rw [svrnStep_def, inv_one, Matrix.one_mulVec, WithLp.toLp_ofLp]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, twoTypeQuadProblem_svrgGrad_apply]

private lemma cond_measureReal_lt_one_of_mem_diff {n b tMax : ℕ} [NeZero n]
    {C E : Set (EpochSample n b tMax)} {ω0 : EpochSample n b tMax}
    (hC : ω0 ∈ C) (hE : ω0 ∉ E) :
    epochMeasure n b tMax C ≠ 0 ∧ ((epochMeasure n b tMax)[|C]).real E < 1 := by
  set μ := epochMeasure n b tMax
  have hω0 : μ {ω0} ≠ 0 := epochMeasure_singleton_ne_zero ω0
  have hC_ne : μ C ≠ 0 :=
    fun h0 ↦ hω0 (measure_mono_null (Set.singleton_subset_iff.mpr hC) h0)
  refine ⟨hC_ne, ?_⟩
  have : IsProbabilityMeasure (μ[|C]) := cond_isProbabilityMeasure hC_ne
  have hmem : ω0 ∈ C ∩ Eᶜ := ⟨hC, hE⟩
  have hCEc_ne : μ (C ∩ Eᶜ) ≠ 0 :=
    fun h0 ↦ hω0 (measure_mono_null (Set.singleton_subset_iff.mpr hmem) h0)
  have hcond_ne : (μ[|C]) Eᶜ ≠ 0 := by
    rw [ProbabilityTheory.cond_apply (Set.toFinite C).measurableSet]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top μ C)) hCEc_ne
  have hpos : 0 < (μ[|C]).real Eᶜ := ENNReal.toReal_pos hcond_ne (measure_ne_top _ _)
  have hcompl : (μ[|C]).real Eᶜ = 1 - (μ[|C]).real E := by
    rw [measureReal_compl (Set.toFinite E).measurableSet, probReal_univ]
  linarith

/-- Numerical bound `e² < 8`. -/
lemma exp_two_lt_eight_err : Real.exp 2 < 8 := by
  have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [he2]
  exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)

/-- Numerical bound `2⁴⁰ < e³⁰`. -/
lemma exp_30_gt_two_pow_40_err : (2 : ℝ) ^ 40 < Real.exp 30 := by
  have he1 : 2.7 < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have he3 : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [hpow]
    exact (by norm_num : (2 : ℝ) ^ 4 < (2.7 : ℝ) ^ 3).trans
      (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
  have hpow30 : Real.exp 30 = Real.exp 3 ^ 10 := by
    rw [show (30 : ℝ) = ((10 : ℕ) : ℝ) * 3 by norm_num, Real.exp_nat_mul]
  rw [hpow30, show (2 : ℝ) ^ 40 = ((2 : ℝ) ^ 4) ^ 10 by norm_num]
  exact pow_lt_pow_left₀ he3 (by positivity) (by norm_num)

/-- Numerical lower bound `1 / 2 < ln 2`. -/
lemma log_two_gt_half_err : (1 / 2 : ℝ) < Real.log 2 := by
  have he1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) (he1.trans_eq (by norm_num : (4 : ℝ) = 2 ^ 2))
    rwa [Real.log_exp] at hlt
  rw [Real.log_pow, Nat.cast_ofNat] at h2
  linarith

/-- Numerical upper bound `ln 2 < 1`. -/
lemma log_two_lt_one_err : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have hlt := Real.log_lt_log (by norm_num) h
  rwa [Real.log_exp] at hlt

end ConstQuadCosHelpers

section Erratum1

/-- Counterexample showing that the quadratic neighborhood
`{x | ‖x - x*‖_H² < (μ^{3/2}/L) r}` fails Hessian Loewner stability on a genuine 1D finite-sum
problem (`μ = s = 2⁻⁵⁴`, `λ = 101 s`, `L = 50 s`): `x = ![π]` belongs to
`paperNeighborhood P 0 (1 / 32)` while `P.hess x ≤ (1 + 1 / 32) • P.hess 0` fails
(`101 s > (33 / 32) s`). -/
theorem erratum1_paperNeighborhood_loewner_fails :
    let s : ℝ := ((2 : ℝ) ^ (54 : ℕ))⁻¹
    let P : FiniteSumProblem (Fin 1) 1 :=
      constQuadCosProblem 1 ![s * (51 / 2)] ![-(50 * s)] s (101 * s) (50 * s)
        (by positivity) (by positivity) (by positivity)
        (fun i ↦ by fin_cases i; dsimp; rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
        (fun i ↦ by fin_cases i; dsimp; rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
        (fun i ↦ by
          fin_cases i; dsimp
          rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity)]
          linarith)
        (fun i ↦ by fin_cases i; dsimp; rw [abs_neg, abs_of_nonneg (by positivity)])
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.pi]
    let r : ℝ := 1 / 32
    IsMinOn P.obj Set.univ xStar ∧
      x ∈ paperNeighborhood P xStar r ∧
      ¬ (P.hess x ≤ (1 + r) • P.hess xStar) := by
  intro s P xStar x r
  have hobj : P.obj = quadCosSum ![s * (51 / 2)] ![-(50 * s)] :=
    constQuadCosProblem_obj 1 _ _ _ _ _
  have hmin : IsMinOn P.obj Set.univ xStar := by
    rw [hobj]
    exact isMinOn_quadCosSum_zero fun i ↦ by
      fin_cases i; dsimp; rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
  have hhess0 : P.hess xStar 0 0 = s := by
    rw [FiniteSumProblem.hess_def, hobj, hessianMat_quadCosSum_fin1_zero_zero]
    simp [xStar, Real.cos_zero]
    ring
  have hhessx : P.hess x 0 0 = 101 * s := by
    rw [FiniteSumProblem.hess_def, hobj, hessianMat_quadCosSum_fin1_zero_zero]
    simp [x, Real.cos_pi]
    ring
  have hmem : x ∈ paperNeighborhood P xStar r := by
    rw [mem_paperNeighborhood_iff_loc]
    have hnorm : P.localNorm xStar (x - xStar) = Real.sqrt s * Real.pi := by
      have h1 := localNorm_fin1_of_hess00 (P := P) xStar (x - xStar) (by positivity) hhess0
      simpa [xStar, x, abs_of_pos Real.pi_pos] using h1
    rw [hnorm, mul_pow, Real.sq_sqrt (by positivity)]
    have hsqrt_s : Real.sqrt s = ((2 : ℝ) ^ (27 : ℕ))⁻¹ := by
      have hs_eq : s = (((2 : ℝ) ^ (27 : ℕ))⁻¹) ^ 2 := by dsimp [s]; ring
      rw [hs_eq, Real.sqrt_sq (by positivity)]
    have hrhs : (P.mu ^ ((3 : ℝ) / 2) / P.L) * r =
        (s ^ (1 : ℝ) * Real.sqrt s / (50 * s)) * (1 / 32) := by
      change (s ^ ((3 : ℝ) / 2) / (50 * s)) * (1 / 32) = _
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrhs, Real.rpow_one, hsqrt_s]
    have hs_pos : (0 : ℝ) < s := by positivity
    have hsimp : s * ((2 : ℝ) ^ (27 : ℕ))⁻¹ / (50 * s) * (1 / 32) =
        ((2 : ℝ) ^ (27 : ℕ))⁻¹ / 1600 := by
      field_simp [hs_pos.ne']
      norm_num
    rw [hsimp]
    have hpi_sq : s * Real.pi ^ 2 < 16 * s := by
      have h1 : Real.pi ^ 2 < 4 ^ 2 :=
        pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by norm_num)
      nlinarith
    have hnum : 16 * s < ((2 : ℝ) ^ (27 : ℕ))⁻¹ / 1600 := by
      dsimp [s]
      norm_num
    exact hpi_sq.trans hnum
  have hfail : ¬ (P.hess x ≤ (1 + r) • P.hess xStar) := by
    refine not_le_of_entry00_lt (M := (1 + r) • P.hess xStar) (N := P.hess x) ?_
    simp only [Matrix.smul_apply, smul_eq_mul, hhess0, hhessx]
    have hs_pos : (0 : ℝ) < s := by positivity
    dsimp [r]
    linarith
  exact ⟨hmin, hmem, hfail⟩

end Erratum1

section Erratum2

private lemma erratum2_avg :
    (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (2 : ℝ)⁻¹ * ∑ i : Fin 2,
        (if i = 0 then quadCosSum ![1 / 2] ![0] else quadCosSum ![3 / 2] ![0]) x) =
      quadCosSum ![1] ![0] := by
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  ext x
  rw [Fin.sum_univ_two]
  simp only [quadCosSum_def, Fin.sum_univ_one, quadCos1D_def,
    Matrix.cons_val_zero, Fin.isValue, h10, ↓reduceIte]
  ring

/-- Counterexample showing the necessity of `δ ≤ 1` and `4 ≤ ln(n / (b δ))` for the gradient-noise
tail bound: taking `δ = 2` on `n = 2, b = 1` gives `ln(n / (b δ)) = 0` so the noise bound vanishes
while `‖g_t - \bar{g}_t‖ = 1 / 256 > 0` for every mini-batch. -/
theorem erratum2_lemma3_missing_delta_log_bounds :
    let ψ0 : EuclideanSpace ℝ (Fin 1) → ℝ := quadCosSum ![1 / 2] ![0]
    let ψ1 : EuclideanSpace ℝ (Fin 1) → ℝ := quadCosSum ![3 / 2] ![0]
    let P : FiniteSumProblem (Fin 1) 2 :=
      { ψ := fun i ↦ if i = 0 then ψ0 else ψ1
        lam := 3
        mu := 2
        L := 1
        hlam_nn := by norm_num
        hmu_pos := by norm_num
        hL_pos := by norm_num
        ψ_convex := fun i ↦ by
          fin_cases i <;> exact convexOn_quadCosSum fun j ↦ by fin_cases j; norm_num
        ψ_smooth := fun i ↦ by
          fin_cases i <;> exact hasLipschitzGrad_quadCosSum (by norm_num) fun j ↦ by
            fin_cases j; norm_num
        f_contDiff := by dsimp [ψ0, ψ1]; rw [erratum2_avg]; exact contDiff_quadCosSum _ _
        f_strongConvex := by
          dsimp [ψ0, ψ1]; rw [erratum2_avg]
          exact strongConvexOn_quadCosSum fun j ↦ by fin_cases j; norm_num
        hessian_lip := fun x y ↦ by
          dsimp [ψ0, ψ1]; rw [erratum2_avg]
          exact hessian_lip_quadCosSum (by norm_num) (fun j ↦ by fin_cases j; norm_num) x y }
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let xtilde : EuclideanSpace ℝ (Fin 1) := 0
    let xt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(256 : ℝ)⁻¹]
    let b : ℕ := 1
    let alpha : ℝ := 1
    let c : ℝ := 1
    let eps0 : ℝ := 1 / 16
    let eta : ℝ := 1 / 8
    let delta : ℝ := 2
    let bound :=
      if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then
        (16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))) *
          Real.log ((2 : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)
      else
        4 * Real.sqrt (P.lam / (b : ℝ)) *
          Real.log ((2 : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)
    1 ≤ alpha ∧ 1 ≤ c ∧ 0 ≤ eps0 ∧ eps0 < 1 / (8 * c * Real.sqrt alpha) ∧
      0 ≤ eta ∧ eta < 1 / (4 * Real.sqrt alpha) ∧ 0 < delta ∧
      xtilde ∈ localNeighborhood P xStar (eps0 * eta) ∧
      xt ∈ localNeighborhood P xStar (c * eps0 * eta) ∧
      xtilde ∈ paperNeighborhood P xStar (eps0 * eta) ∧
      xt ∈ paperNeighborhood P xStar (c * eps0 * eta) ∧
      (uniformBatch 2 b).real {β : Batch 2 b | ‖P.grad xt - svrgGrad P β xtilde xt‖ ≤ bound} <
        1 - delta * ((b : ℝ) / (2 : ℝ)) ^ 2 := by
  intro ψ0 ψ1 P xStar xtilde xt b alpha c eps0 eta delta bound
  have hobj : P.obj = quadCosSum ![1] ![0] := by
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    ext x
    rw [FiniteSumProblem.obj_def, Fin.sum_univ_two]
    dsimp only [P, ψ0, ψ1]
    simp only [quadCosSum_def, Fin.sum_univ_one, quadCos1D_def, Matrix.cons_val_zero,
      Nat.cast_ofNat, Fin.isValue, h10, ↓reduceIte]
    ring
  have hhess0 : P.hess xStar 0 0 = 2 := by
    rw [FiniteSumProblem.hess_def, hobj, hessianMat_quadCosSum_fin1_zero_zero]
    simp [xStar]
  have hnorm_xt : P.localNorm xStar (xt - xStar) = Real.sqrt 2 * (256 : ℝ)⁻¹ := by
    have h1 := localNorm_fin1_of_hess00 (P := P) xStar (xt - xStar) (by norm_num) hhess0
    simpa [xStar, xt] using h1
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcoeff_ge : 2 * Real.sqrt 2 ≤ P.mu ^ ((3 : ℝ) / 2) / P.L := by
    change (2 : ℝ) * Real.sqrt 2 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) / 1
    rw [div_one, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hxt_lin : xt ∈ localNeighborhood P xStar (c * eps0 * eta) := by
    rw [mem_localNeighborhood_iff, hnorm_xt]
    have h1 : Real.sqrt 2 * (256 : ℝ)⁻¹ < 2 * Real.sqrt 2 * (1 * (1 / 16) * (1 / 8)) := by
      have hs2 : 0 < Real.sqrt 2 := by positivity
      nlinarith
    have h2 : 2 * Real.sqrt 2 * (1 * (1 / 16) * (1 / 8)) ≤
        (P.mu ^ ((3 : ℝ) / 2) / P.L) * (c * eps0 * eta) := by
      dsimp [c, eps0, eta]
      nlinarith
    exact h1.trans_le h2
  have hxt_sq : xt ∈ paperNeighborhood P xStar (c * eps0 * eta) := by
    rw [mem_paperNeighborhood_iff_loc, hnorm_xt, mul_pow, Real.sq_sqrt (by norm_num)]
    have h1 : 2 * ((256 : ℝ)⁻¹) ^ 2 < 2 * Real.sqrt 2 * (1 * (1 / 16) * (1 / 8)) := by
      have hs2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith
    have h2 : 2 * Real.sqrt 2 * (1 * (1 / 16) * (1 / 8)) ≤
        (P.mu ^ ((3 : ℝ) / 2) / P.L) * (c * eps0 * eta) := by
      dsimp [c, eps0, eta]
      nlinarith
    exact h1.trans_le h2
  have hbound0 : bound = 0 := by
    have hlog1 : Real.log ((2 : ℝ) / ((b : ℝ) * delta)) = 0 := by
      dsimp [b, delta]
      norm_num
    dsimp [bound]
    split_ifs <;> simp [hlog1]
  have hemp : {β : Batch 2 b | ‖P.grad xt - svrgGrad P β xtilde xt‖ ≤ bound} = ∅ := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hbound0]
    have hg0 : P.grad xt = WithLp.toLp 2 ![2 * (256 : ℝ)⁻¹] := by
      rw [FiniteSumProblem.grad_def, hobj, gradient_quadCosSum]
      ext i; fin_cases i
      simp [gradQuadCosSum_apply, xt]
    have hxtilde_grad0 : ∀ i : Fin 2, gradient (P.ψ i) xtilde = 0 := fun i ↦ by
      fin_cases i
      · change gradient ψ0 0 = 0
        dsimp only [ψ0]; rw [gradient_quadCosSum]
        ext j; fin_cases j; simp [gradQuadCosSum_apply]
      · change gradient ψ1 0 = 0
        dsimp only [ψ1]; rw [gradient_quadCosSum]
        ext j; fin_cases j; simp [gradQuadCosSum_apply]
    have hP_grad0 : P.grad xtilde = 0 := by
      rw [P.grad_eq_avg]
      simp [hxtilde_grad0]
    have hsvrg : svrgGrad P β xtilde xt = gradient (P.ψ (β 0)) xt := by
      rw [svrgGrad_def, batchGrad_def, batchGrad_def, hP_grad0, add_zero]
      dsimp [b]
      simp only [Nat.cast_one, inv_one, one_smul, Fin.sum_univ_one, Fin.isValue, hxtilde_grad0,
        sub_zero]
    rw [hg0, hsvrg]
    have hdiff_ge : (256 : ℝ)⁻¹ ≤ ‖WithLp.toLp 2 ![2 * (256 : ℝ)⁻¹] - gradient (P.ψ (β 0)) xt‖ := by
      have hcoord : (256 : ℝ)⁻¹ ≤
          ‖(WithLp.toLp 2 ![2 * (256 : ℝ)⁻¹] - gradient (P.ψ (β 0)) xt) (0 : Fin 1)‖ := by
        rcases (by omega : (β 0).val = 0 ∨ (β 0).val = 1) with hval | hval
        · have hβ : β 0 = 0 := Fin.ext hval
          rw [hβ]
          change (256 : ℝ)⁻¹ ≤ ‖(WithLp.toLp 2 ![2 * (256 : ℝ)⁻¹] - gradient ψ0 xt) (0 : Fin 1)‖
          dsimp only [ψ0]; rw [gradient_quadCosSum]
          simp [xt, gradQuadCosSum_apply, Real.norm_eq_abs]
          norm_num
        · have hβ : β 0 = 1 := Fin.ext hval
          rw [hβ]
          change (256 : ℝ)⁻¹ ≤ ‖(WithLp.toLp 2 ![2 * (256 : ℝ)⁻¹] - gradient ψ1 xt) (0 : Fin 1)‖
          dsimp only [ψ1]; rw [gradient_quadCosSum]
          simp [xt, gradQuadCosSum_apply, Real.norm_eq_abs]
          norm_num
      exact hcoord.trans (PiLp.norm_apply_le _ 0)
    linarith [show (0 : ℝ) < (256 : ℝ)⁻¹ by norm_num]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, hxt_lin,
    ?_, hxt_sq, ?_⟩
  · dsimp [eps0, c, alpha]; norm_num
  · dsimp [eta, alpha]; norm_num
  · rw [mem_localNeighborhood_iff, show xtilde - xStar = 0 by simp [xtilde, xStar],
      FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_zero]
    change 0 < ((2 : ℝ) ^ ((3 : ℝ) / 2) / 1) * (1 / 16 * (1 / 8))
    positivity
  · rw [mem_paperNeighborhood_iff_loc, show xtilde - xStar = 0 by simp [xtilde, xStar],
      FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_zero, sq, zero_mul]
    change 0 < ((2 : ℝ) ^ ((3 : ℝ) / 2) / 1) * (1 / 16 * (1 / 8))
    positivity
  · rw [hemp, measureReal_empty]
    dsimp [b, delta]
    norm_num

end Erratum2

section Erratum3

/-- Counterexample showing the necessity of the step-size upper bound `η ≤ 1 / (4 √α)` in the
mean-value gradient bound: taking `η = 20000` allows `xt = ![3]` to lie inside both
`localNeighborhood` and `paperNeighborhood` while `‖Ĥ⁻¹ g_t‖_H ≥ 103 > 6 = 2 √α ‖Δ_t‖_H`. -/
theorem erratum3_lemma4_missing_eta_bound :
    let P : FiniteSumProblem (Fin 1) 1 :=
      constQuadCosProblem 1 ![51 / 2] ![-50] 1 101 50
        (by norm_num) (by norm_num) (by norm_num)
        (fun i ↦ by fin_cases i; norm_num)
        (fun i ↦ by fin_cases i; norm_num)
        (fun i ↦ by fin_cases i; norm_num)
        (fun i ↦ by fin_cases i; norm_num)
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let xtilde : EuclideanSpace ℝ (Fin 1) := 0
    let xt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
    let Hhat : Matrix (Fin 1) (Fin 1) ℝ := P.hess xtilde
    let alpha : ℝ := 1
    let c : ℝ := 1
    let eps0 : ℝ := 1 / 16
    let eta : ℝ := 20000
    IsMinOn P.obj Set.univ xStar ∧
      IsHessianApprox P alpha xtilde Hhat ∧
      1 ≤ c ∧ 0 ≤ eps0 ∧ eps0 < 1 / (8 * c * Real.sqrt alpha) ∧
      xtilde ∈ localNeighborhood P xStar (eps0 * eta) ∧
      xt ∈ localNeighborhood P xStar (c * eps0 * eta) ∧
      xtilde ∈ paperNeighborhood P xStar (eps0 * eta) ∧
      xt ∈ paperNeighborhood P xStar (c * eps0 * eta) ∧
      2 * Real.sqrt alpha * P.localNorm xStar (xt - xStar) <
        P.localNorm xStar (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) := by
  intro P xStar xtilde xt Hhat alpha c eps0 eta
  have hobj : P.obj = quadCosSum ![51 / 2] ![-50] :=
    constQuadCosProblem_obj 1 _ _ _ _ _
  have hmin : IsMinOn P.obj Set.univ xStar := by
    rw [hobj]
    exact isMinOn_quadCosSum_zero fun i ↦ by fin_cases i; norm_num
  have hH : IsHessianApprox P alpha xtilde Hhat := by
    refine ⟨le_rfl, P.isSymm_hess xtilde, ?_, ?_⟩ <;>
      simp [alpha, Hhat]
  have hhess0 : P.hess xStar 0 0 = 1 := by
    rw [FiniteSumProblem.hess_def, hobj, hessianMat_quadCosSum_fin1_zero_zero]
    simp [xStar]; norm_num
  have hnorm_xt : P.localNorm xStar (xt - xStar) = 3 := by
    have h1 := localNorm_fin1_of_hess00 (P := P) xStar (xt - xStar) (by norm_num) hhess0
    simpa [xStar, xt] using h1
  have hHhat_eq1 : Hhat = 1 := by
    exact smul_one_eq_of_entry00 hhess0 |>.trans (one_smul _ _)
  have hgrad_xt : (P.grad xt).ofLp 0 = 153 - 50 * Real.sin 3 := by
    rw [FiniteSumProblem.grad_def, hobj, gradient_quadCosSum]
    simp [xt, gradQuadCosSum_apply]
    ring
  have hlhs : 103 ≤ P.localNorm xStar (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) := by
    have h1 := localNorm_fin1_of_hess00 (P := P) xStar
      (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) (by norm_num) hhess0
    rw [h1, hHhat_eq1, inv_one, Matrix.one_mulVec]
    simp only [Real.sqrt_one, one_mul, hgrad_xt]
    have hsin : Real.sin 3 ≤ 1 := Real.sin_le_one 3
    have hpos : 0 ≤ 153 - 50 * Real.sin 3 := by linarith
    rw [abs_of_nonneg hpos]
    linarith
  refine ⟨hmin, hH, le_rfl, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [eps0, c, alpha]; norm_num
  · rw [mem_localNeighborhood_iff, show xtilde - xStar = 0 by simp [xtilde, xStar],
      FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_zero]
    change 0 < ((1 : ℝ) ^ ((3 : ℝ) / 2) / 50) * ((1 / 16) * 20000)
    norm_num
  · rw [mem_localNeighborhood_iff, hnorm_xt]
    change 3 < ((1 : ℝ) ^ ((3 : ℝ) / 2) / 50) * (1 * (1 / 16) * 20000)
    norm_num
  · rw [mem_paperNeighborhood_iff_loc, show xtilde - xStar = 0 by simp [xtilde, xStar],
      FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_zero, sq, zero_mul]
    change 0 < ((1 : ℝ) ^ ((3 : ℝ) / 2) / 50) * ((1 / 16) * 20000)
    norm_num
  · rw [mem_paperNeighborhood_iff_loc, hnorm_xt]
    change 3 ^ 2 < ((1 : ℝ) ^ ((3 : ℝ) / 2) / 50) * (1 * (1 / 16) * 20000)
    norm_num
  · rw [hnorm_xt]
    dsimp [alpha]
    simp only [Real.sqrt_one, mul_one]
    linarith

end Erratum3

section Erratum4

/-- Counterexample showing that for `T_0 ≤ t < L_1` and `‖Δ_{T_0}‖_H² < (κ α² γ / n) ‖Δ̃‖_H²`,
the iterate `x_t` need not satisfy `‖Δ_t‖_H² < (κ α² γ / n) ‖Δ̃‖_H²` with probability `1`: on a
3000-component problem (`b = 1000, tMax = n / b = 3, κ = 100, α = 1, η = 1 / 5, ε₀ = 1 / 64,
γ = 21`), `T_0 = 1` satisfies the lower exit everywhere while `ω₀ ≡ 0` jumps directly above
`e² ‖Δ̃‖_H²` at `t = 2 < 3 = L_1(ω₀)`, making the conditional probability strictly less than `1`. -/
theorem erratum4_remark2b_from_T_to_L_fails :
    let P : FiniteSumProblem (Fin 1) 3000 :=
      twoTypeQuadProblem 3000 ![50] ![1450 / 2999] 100 (by norm_num)
        (fun j ↦ by fin_cases j; norm_num) (fun j ↦ by fin_cases j; norm_num)
        (fun j ↦ by fin_cases j; norm_num) (fun j ↦ by fin_cases j; norm_num)
        (fun j ↦ by fin_cases j; norm_num)
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let s0 : ℝ := ((2 : ℝ) ^ (12 : ℕ))⁻¹
    let xtilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![s0]
    let Hhat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let alpha : ℝ := 1
    let eta : ℝ := 1 / 5
    let eps0 : ℝ := 1 / 64
    let gamma : ℝ := 21
    let C : Set (EpochSample 3000 1000 3) :=
      {ω | stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 ≤ 2 ∧
        2 < resumeTime P xStar Hhat eta xtilde alpha gamma ω 1 ∧
        P.localNorm xStar
            (innerIterate P Hhat eta xtilde ω
              (stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0) - xStar) ^ 2 <
          (P.kappa * alpha ^ 2 * gamma / 3000) * P.localNorm xStar (xtilde - xStar) ^ 2}
    let E : Set (EpochSample 3000 1000 3) :=
      {ω | P.localNorm xStar (innerIterate P Hhat eta xtilde ω 2 - xStar) ^ 2 <
        (P.kappa * alpha ^ 2 * gamma / 3000) * P.localNorm xStar (xtilde - xStar) ^ 2}
    IsMinOn P.obj Set.univ xStar ∧
      (3000 : ℕ) / 1000 = 3 ∧
      IsHessianApprox P alpha xtilde Hhat ∧
      (0 < eta ∧
        eta < min (1 / (4 * Real.sqrt alpha))
          ((1000 : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))) ∧
      (0 ≤ eps0 ∧ eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha)) ∧
      (0 < gamma ∧ P.kappa * alpha ^ 2 * gamma / 3000 ≤ 1) ∧
      xtilde ∈ localNeighborhood P xStar (eps0 * eta) ∧
      xtilde ∈ paperNeighborhood P xStar (eps0 * eta) ∧
      epochMeasure 3000 1000 3 C ≠ 0 ∧
      ((epochMeasure 3000 1000 3)[|C]).real E < 1 := by
  intro P xStar s0 xtilde Hhat alpha eta eps0 gamma C E
  have hκ : P.kappa = 100 := twoTypeQuadProblem_kappa _ _ _
  have hhess : P.hess xtilde = 1 := twoTypeQuadProblem_hess _ _ _ xtilde
  have hH : IsHessianApprox P alpha xtilde Hhat := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> simp [alpha, Hhat, ← hhess, P.isSymm_hess xtilde]
  have hnorm0_sq : P.localNorm xStar (xtilde - xStar) ^ 2 = s0 ^ 2 := by
    rw [twoTypeQuadProblem_localNorm_sq, Fin.sum_univ_one]; simp [xStar, xtilde]
  have hnorm0 : P.localNorm xStar (xtilde - xStar) = s0 := by
    have hnn : 0 ≤ P.localNorm xStar (xtilde - xStar) := by
      rw [FiniteSumProblem.localNorm_def]; exact Optimization.hessianLocalNorm_nonneg _ _ _
    rw [← Real.sqrt_sq hnn, hnorm0_sq, Real.sqrt_sq (by dsimp [s0]; positivity)]
  have hx1 : ∀ ω : EpochSample 3000 1000 3,
      innerIterate P Hhat eta xtilde ω 1 0 = (4 / 5 : ℝ) * s0 := fun ω ↦ by
    rw [innerIterate_succ_of_lt _ _ _ _ _ (by omega), innerIterate_zero]
    dsimp only [P, Hhat, eta]
    rw [twoTypeQuadProblem_svrnStep_apply]
    simp only [sub_self, mul_zero, zero_add, xtilde, Matrix.cons_val_zero]
    ring
  have hnorm1 : ∀ ω : EpochSample 3000 1000 3,
      P.localNorm xStar (innerIterate P Hhat eta xtilde ω 1 - xStar) ^ 2 =
        (16 / 25 : ℝ) * s0 ^ 2 := fun ω ↦ by
    rw [twoTypeQuadProblem_localNorm_sq, Fin.sum_univ_one]; simp [xStar, hx1 ω]; ring
  have hT0 : ∀ ω : EpochSample 3000 1000 3,
      stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 = 1 := fun ω ↦ by
    have hge : 1 ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 := by
      simpa using (stoppingTime_ge_add P xStar Hhat eta xtilde alpha gamma ω 0).1
    by_contra hne
    have hns := not_stopPred_between P xStar Hhat eta xtilde alpha gamma ω 0 1
      (by simp [resumeTime_zero]) (lt_of_le_of_ne hge (Ne.symm hne))
    apply hns; rw [stopPred_iff]; right
    rw [hnorm1 ω, hnorm0_sq, hκ]; dsimp [alpha, gamma, s0]; norm_num
  let ω0 : EpochSample 3000 1000 3 := fun _ _ ↦ 0
  have hx2 : innerIterate P Hhat eta xtilde ω0 2 0 = (23 / 5 : ℝ) * s0 := by
    rw [innerIterate_succ_of_lt _ _ _ _ _ (by omega)]
    have h1 := hx1 ω0
    dsimp only [P, Hhat, eta] at h1 ⊢
    rw [twoTypeQuadProblem_svrnStep_apply, h1]
    dsimp only [ω0, xtilde]
    simp only [↓reduceIte, Matrix.cons_val_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hnorm2 : P.localNorm xStar (innerIterate P Hhat eta xtilde ω0 2 - xStar) ^ 2 =
      (529 / 25 : ℝ) * s0 ^ 2 := by
    rw [twoTypeQuadProblem_localNorm_sq, Fin.sum_univ_one]; simp [xStar, hx2]; ring
  have hL1 : resumeTime P xStar Hhat eta xtilde alpha gamma ω0 1 = 3 := by
    have hge : 2 ≤ resumeTime P xStar Hhat eta xtilde alpha gamma ω0 1 := by
      simpa using (stoppingTime_ge_add P xStar Hhat eta xtilde alpha gamma ω0 0).2
    have hle := resumeTime_le P xStar Hhat eta xtilde alpha gamma ω0 1
    by_contra hne
    have heq2 : resumeTime P xStar Hhat eta xtilde alpha gamma ω0 1 = 2 := by omega
    have hrp := resumePred_of_resumeTime_succ_lt P xStar Hhat eta xtilde alpha gamma ω0 0
      (by change resumeTime P xStar Hhat eta xtilde alpha gamma ω0 1 < 3; omega)
    rw [show 0 + 1 = 1 from rfl, heq2, resumePred_iff, hnorm2, hnorm0_sq] at hrp
    have hs0_pos : 0 < s0 ^ 2 := by dsimp [s0]; positivity
    nlinarith [hrp.2, exp_two_lt_eight_err]
  have hcond := cond_measureReal_lt_one_of_mem_diff (C := C) (E := E) (ω0 := ω0)
    (by
      dsimp [C]; rw [hT0 ω0, hL1, hnorm1 ω0, hnorm0_sq, hκ]
      dsimp [alpha, gamma, s0]; norm_num)
    (by
      dsimp [E]; rw [not_lt, hnorm2, hnorm0_sq, hκ]
      dsimp [alpha, gamma, s0]; norm_num)
  refine ⟨twoTypeQuadProblem_isMinOn_zero _ _ _, by norm_num, hH, ?_, ?_, ?_, ?_, ?_,
    hcond.1, hcond.2⟩
  · rw [hκ]; dsimp [eta, alpha]
    simp only [Real.sqrt_one, Real.one_rpow]
    norm_num
  · dsimp [eps0, alpha]
    rw [Real.sqrt_one, mul_one]
    refine ⟨by norm_num, ?_⟩
    rw [lt_div_iff₀ (by positivity)]
    linarith [exp_two_lt_eight_err]
  · rw [hκ]; dsimp [alpha, gamma]; norm_num
  · rw [mem_localNeighborhood_iff, hnorm0]
    change s0 < ((1 : ℝ) ^ ((3 : ℝ) / 2) / 1) * (eps0 * eta)
    dsimp [s0, eps0, eta]; norm_num
  · rw [mem_paperNeighborhood_iff_loc, hnorm0_sq]
    change s0 ^ 2 < ((1 : ℝ) ^ ((3 : ℝ) / 2) / 1) * (eps0 * eta)
    dsimp [s0, eps0, eta]; norm_num

end Erratum4

end Papers.arxiv_2404_14758
