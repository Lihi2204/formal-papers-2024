module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Qu, Lingchen Kong, Linglong Kong,
   Bei Jiang, "Fast Online $L_0$ Elastic Net Subspace Clustering via A Novel Dictionary Update
   Strategy", arXiv:2412.07335, https://arxiv.org/abs/2412.07335, DOI:
   https://doi.org/10.1016/j.patcog.2025.112829. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07335.Optimality
public import Papers.arxiv_2412_07335.SupportPoints
import Mathlib.Tactic

/-!
# Online ADMM Optimization and OENSC-S Convergence

Formalizes Sections 3.1 and 3.4 and Appendices A.5–A.7 of Qu, Kong, Kong, and Jiang
(`arXiv:2412.07335`):
- Separable vector problem and augmented Lagrangian:
  `vecInner`, `vecNormSq`, `colMat`/`uncolMat`, `hSmoothVec`, `vecObj`, `gradHSmoothVec`,
  `IsPStationaryVec`, `oenscVecStreamObj`, `augLagrangianVec`, `augLagrangianStream`.
- Closed-form ADMM updates (`\label{eq:y1}`–`\label{eq:x}`, Algorithm 1 `\label{alg1}`):
  `admmYStep` (`admmYStep_isMin`), `admmXStep` (`admmXMat_posDef`, `admmXStep_isMin`),
  `admmUStep`, `admmStep`, `admmIter`, and `\eqref{eq_u0}` (`admmIter_u_succ_eq_neg_grad`).
- Repaired Lemmas 3.1–3.2:
  `admmIter_augLagrangian_descent`, `admmIter_bounded_and_step_tendsto_zero`, and boundary
  counterexamples (`erratum5_nonincreasing_fails_at_k0_or_small_sigma`,
  `erratum6_step_not_tendsto_zero_when_sigma_lt_2r`).
- Theorem 3.1: `admmIter_clusterPt_isKKT_isPStationary_isStrictLocalMin`.
- Algorithms 4 and 3: `oenscStaticRun`, `oenscDynamicStep`,
  `oenscDynamicRun`, `oenscDynamic_invariant`, `oenscStaticRun_sample_convergence`,
  `oenscDynamicRun_sample_convergence`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_07335

open scoped BigOperators InnerProductSpace Matrix
open Filter Topology

section VectorBridge
variable {p m n : Type*}
/-- Embed a vector `v : m → ℝ` as a single-column matrix `Matrix m Unit ℝ`. -/
@[expose] def colMat (v : m → ℝ) : Matrix m Unit ℝ := Matrix.of fun i _ => v i
/-- Definitional equation for `colMat`. -/
theorem colMat_def (v : m → ℝ) : colMat v = Matrix.of fun i _ => v i := rfl
/-- Entrywise evaluation of `colMat`. -/
@[simp] theorem colMat_apply (v : m → ℝ) (i : m) (j : Unit) : colMat v i j = v i := rfl
/-- Extract the single column of `A : Matrix m Unit ℝ` as a vector `m → ℝ`. -/
@[expose] def uncolMat (A : Matrix m Unit ℝ) : m → ℝ := fun i => A i ()
/-- Definitional equation for `uncolMat`. -/
theorem uncolMat_def (A : Matrix m Unit ℝ) : uncolMat A = fun i => A i () := rfl
/-- Entrywise evaluation of `uncolMat`. -/
@[simp] theorem uncolMat_apply (A : Matrix m Unit ℝ) (i : m) : uncolMat A i = A i () := rfl
/-- `uncolMat` is left-inverse to `colMat`. -/
@[simp] theorem uncolMat_colMat (v : m → ℝ) : uncolMat (colMat v) = v := rfl
/-- `colMat` is left-inverse to `uncolMat`. -/
@[simp] theorem colMat_uncolMat (A : Matrix m Unit ℝ) : colMat (uncolMat A) = A := by
  ext i j; cases j; rfl
private lemma colMat_add (x y : m → ℝ) : colMat (x + y) = colMat x + colMat y := by
  ext i j; cases j; rfl
private lemma colMat_sub (x y : m → ℝ) : colMat (x - y) = colMat x - colMat y := by
  ext i j; cases j; rfl
private lemma colMat_smul (c : ℝ) (x : m → ℝ) : colMat (c • x) = c • colMat x := by
  ext i j; cases j; rfl
private lemma colMat_hardThresholdVec_eq {t : ℝ} (ht : 0 ≤ t) (a : m → ℝ) :
    colMat (hardThresholdVec (Real.sqrt (2 * t)) a) = hardThresholdMat t (colMat a) := by
  ext i j; cases j; simp only [colMat_apply, hardThresholdVec_apply, hardThresholdMat_apply]
  have hiff : |a i| ≤ Real.sqrt (2 * t) ↔ (2⁻¹ : ℝ) * a i ^ 2 ≤ t := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hsq : |a i| ^ 2 ≤ (Real.sqrt (2 * t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, Real.sq_sqrt (by positivity)] at hsq; linarith
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  by_cases h1 : |a i| ≤ Real.sqrt (2 * t)
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h1)]
    symm; exact ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp h1))
  · have h2 : ¬ ((2⁻¹ : ℝ) * a i ^ 2 ≤ t) := fun h => h1 (hiff.mpr h)
    rw [ite_eq_right_iff.mpr fun hp => False.elim (h1 hp)]
    symm; exact ite_eq_right_iff.mpr fun hp => False.elim (h2 hp)

variable [Fintype p] [Fintype m] [Fintype n]
/-- Euclidean inner product $\langle \mathbf{x}, \mathbf{y} \rangle = \sum_i x_i y_i$. -/
@[expose] def vecInner (x y : m → ℝ) : ℝ := ∑ i : m, x i * y i
/-- Definitional equation for `vecInner`. -/
theorem vecInner_def (x y : m → ℝ) : vecInner x y = ∑ i : m, x i * y i := rfl
/-- Squared Euclidean norm $\|\mathbf{x}\|_2^2 = \sum_i x_i^2$. -/
@[expose] def vecNormSq (x : m → ℝ) : ℝ := ∑ i : m, (x i) ^ 2
/-- Definitional equation for `vecNormSq`. -/
theorem vecNormSq_def (x : m → ℝ) : vecNormSq x = ∑ i : m, (x i) ^ 2 := rfl
/-- `vecInner x x` equals `vecNormSq x`. -/
theorem vecInner_self_eq_vecNormSq (x : m → ℝ) : vecInner x x = vecNormSq x := by
  simp only [vecInner_def, vecNormSq_def, sq]
/-- `vecNormSq x` is nonnegative. -/
theorem vecNormSq_nonneg (x : m → ℝ) : 0 ≤ vecNormSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
/-- Squared Euclidean norm of zero is zero. -/
@[simp] theorem vecNormSq_zero : vecNormSq (0 : m → ℝ) = 0 := by simp [vecNormSq_def]
/-- `vecNormSq x = 0` if and only if `x = 0`. -/
theorem vecNormSq_eq_zero_iff (x : m → ℝ) : vecNormSq x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => by subst h; exact vecNormSq_zero⟩
  rw [vecNormSq_def] at h
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h
    i (Finset.mem_univ i))
private lemma vecNormSq_neg (x : m → ℝ) : vecNormSq (-x) = vecNormSq x := by simp [vecNormSq_def]
private lemma vecNormSq_sub_comm (x y : m → ℝ) : vecNormSq (x - y) = vecNormSq (y - x) := by
  rw [← neg_sub y x, vecNormSq_neg]
private lemma vecInner_symm (x y : m → ℝ) : vecInner x y = vecInner y x := by
  simp only [vecInner_def, mul_comm]
private lemma vecInner_add_left (x y z : m → ℝ) :
    vecInner (x + y) z = vecInner x z + vecInner y z := by
  simp only [vecInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
private lemma vecInner_sub_left (x y z : m → ℝ) :
    vecInner (x - y) z = vecInner x z - vecInner y z := by
  simp only [vecInner_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
private lemma vecInner_smul_left (c : ℝ) (x y : m → ℝ) : vecInner (c • x) y = c * vecInner x y := by
  simp only [vecInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
private lemma vecNormSq_add_expand (x y : m → ℝ) :
    vecNormSq (x + y) = vecNormSq x + 2 * vecInner x y + vecNormSq y := by
  simp only [vecNormSq_def, vecInner_def, Pi.add_apply, add_sq, Finset.sum_add_distrib]
  have h2 : ∑ i : m, 2 * x i * y i = 2 * ∑ i : m, x i * y i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith
private lemma vecNormSq_sub_expand (x y : m → ℝ) :
    vecNormSq (x - y) = vecNormSq x - 2 * vecInner x y + vecNormSq y := by
  rw [sub_eq_add_neg, vecNormSq_add_expand, vecNormSq_neg, vecInner_symm]
  have hneg : vecInner (-y) x = -vecInner y x := by simp [vecInner_def, Finset.sum_neg_distrib]
  rw [hneg, vecInner_symm y x]; ring
private lemma vecInner_mulVec_left (D : Matrix p m ℝ) (x : m → ℝ) (r : p → ℝ) :
    vecInner (D *ᵥ x) r = vecInner x (Dᵀ *ᵥ r) := by
  simp only [vecInner_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc ∑ i : p, (∑ k : m, D i k * x k) * r i
      = ∑ i : p, ∑ k : m, D i k * x k * r i := Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
    _ = ∑ k : m, ∑ i : p, D i k * x k * r i := Finset.sum_comm
    _ = ∑ k : m, x k * ∑ i : p, D i k * r i := Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
omit [Fintype p] in
/-- Matrix-vector multiplication corresponds to matrix multiplication under `colMat`. -/
theorem colMat_mulVec (D : Matrix p m ℝ) (x : m → ℝ) : colMat (D *ᵥ x) = D * colMat x := by
  ext i j; cases j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
/-- `l0Norm (colMat v)` equals `vecL0Norm v`. -/
theorem l0Norm_colMat (v : m → ℝ) : l0Norm (colMat v) = vecL0Norm v := by
  simp only [l0Norm_def, vecL0Norm_def, colMat_apply, Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun i _ => ?_; by_cases hi : v i = 0 <;> simp [hi]
/-- `frobInner (colMat x) (colMat y)` equals `vecInner x y`. -/
theorem frobInner_colMat (x y : m → ℝ) : frobInner (colMat x) (colMat y) = vecInner x y := by
  simp [frobInner_def, vecInner_def]
/-- `frobNormSq (colMat x)` equals `vecNormSq x`. -/
theorem frobNormSq_colMat (x : m → ℝ) : frobNormSq (colMat x) = vecNormSq x := by
  simp [frobNormSq_def, vecNormSq_def]

/-- Single-sample smooth quadratic term
$h(\mathbf{x}) = \frac{1}{2}\|\mathbf{z} - D\mathbf{x}\|_2^2 +
\frac{\lambda_2}{2}\|\mathbf{x}\|_2^2$. -/
@[expose] noncomputable def hSmoothVec (z : p → ℝ) (D : Matrix p m ℝ) (lam2 : ℝ) (x : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecNormSq (z - D *ᵥ x) + (lam2 / 2) * vecNormSq x
/-- Definitional equation for `hSmoothVec`. -/
theorem hSmoothVec_def (z : p → ℝ) (D : Matrix p m ℝ) (lam2 : ℝ) (x : m → ℝ) :
    hSmoothVec z D lam2 x = (1 / 2 : ℝ) * vecNormSq (z - D *ᵥ x) + (lam2 / 2) * vecNormSq x := rfl
private lemma hSmoothVec_nonneg (z : p → ℝ) (D : Matrix p m ℝ) {lam2 : ℝ} (hlam2 : 0 ≤ lam2)
    (x : m → ℝ) : 0 ≤ hSmoothVec z D lam2 x :=
  add_nonneg (mul_nonneg (by norm_num) (vecNormSq_nonneg _))
    (mul_nonneg (by linarith) (vecNormSq_nonneg _))
/-- Equivalence between `hSmoothVec` and single-column `hSmooth`. -/
theorem hSmoothVec_eq_hSmooth (z : p → ℝ) (D : Matrix p m ℝ) (lam2 : ℝ) (x : m → ℝ) :
    hSmoothVec z D lam2 x = hSmooth (colMat z) D lam2 (colMat x) := by
  rw [hSmoothVec_def, hSmooth_def, ← colMat_mulVec, ← colMat_sub, frobNormSq_colMat,
    frobNormSq_colMat]
/-- Single-sample split objective $h(\mathbf{x}) + \lambda_1 \|\mathbf{y}\|_0$. -/
@[expose] noncomputable def vecObj (z : p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
    (y x : m → ℝ) : ℝ :=
  hSmoothVec z D lam2 x + lam1 * (vecL0Norm y : ℝ)
/-- Definitional equation for `vecObj`. -/
theorem vecObj_def (z : p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ) (y x : m → ℝ) :
    vecObj z D lam1 lam2 y x = hSmoothVec z D lam2 x + lam1 * (vecL0Norm y : ℝ) := rfl
/-- Equivalence between `vecObj` and single-column `oenscSplitObj`. -/
theorem vecObj_eq_oenscSplitObj (z : p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ) (y x : m → ℝ) :
    vecObj z D lam1 lam2 y x = oenscSplitObj (colMat z) D lam1 lam2 (colMat y) (colMat x) := by
  rw [vecObj_def, oenscSplitObj_def, hSmoothVec_eq_hSmooth, l0Norm_colMat]
/-- Gradient $\nabla h(\mathbf{x}) = (D^\top D + \lambda_2 I)\mathbf{x} - D^\top \mathbf{z}$. -/
@[expose] noncomputable def gradHSmoothVec [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ) (lam2 : ℝ)
    (x : m → ℝ) : m → ℝ := (Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) *ᵥ x - Dᵀ *ᵥ z
/-- Definitional equation for `gradHSmoothVec`. -/
theorem gradHSmoothVec_def [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ) (lam2 : ℝ) (x : m → ℝ) :
    gradHSmoothVec z D lam2 x = (Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) *ᵥ x - Dᵀ *ᵥ z := rfl
/-- Equivalence between `gradHSmoothVec` and single-column `gradHSmooth`. -/
theorem colMat_gradHSmoothVec [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ) (lam2 : ℝ)
    (x : m → ℝ) :
    colMat (gradHSmoothVec z D lam2 x) = gradHSmooth (colMat z) D lam2 (colMat x) := by
  rw [gradHSmoothVec_def, gradHSmooth_def, colMat_sub, colMat_mulVec, colMat_mulVec]

/-- Single-sample vector P-stationarity condition with step size $\alpha > 0$. -/
def IsPStationaryVec [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 alpha : ℝ) (y x u : m → ℝ) : Prop :=
  y = hardThresholdVec (Real.sqrt (2 * alpha * lam1)) (y + alpha • u) ∧
    gradHSmoothVec z D lam2 x + u = 0 ∧ y = x
/-- Equivalence characterization for `IsPStationaryVec`. -/
theorem isPStationaryVec_iff [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 alpha : ℝ) (y x u : m → ℝ) :
    IsPStationaryVec z D lam1 lam2 alpha y x u ↔
      y = hardThresholdVec (Real.sqrt (2 * alpha * lam1)) (y + alpha • u) ∧
        gradHSmoothVec z D lam2 x + u = 0 ∧ y = x := Iff.rfl
/-- Equivalence between `IsPStationaryVec` and single-column `IsPStationary` when
$0 \le \alpha \lambda_1$. -/
theorem isPStationaryVec_iff_isPStationary [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 alpha : ℝ} (hal : 0 ≤ alpha * lam1) (y x u : m → ℝ) :
    IsPStationaryVec z D lam1 lam2 alpha y x u ↔
      IsPStationary (colMat z) D lam1 lam2 alpha (colMat y) (colMat x) (colMat u) := by
  rw [isPStationaryVec_iff, isPStationary_iff]
  have hthr : colMat (hardThresholdVec (Real.sqrt (2 * alpha * lam1)) (y + alpha • u)) =
      hardThresholdMat (alpha * lam1) (colMat y + alpha • colMat u) := by
    rw [show 2 * alpha * lam1 = 2 * (alpha * lam1) by ring,
      colMat_hardThresholdVec_eq hal, colMat_add, colMat_smul]
  have hinj : ∀ a b : m → ℝ, a = b ↔ colMat a = colMat b := fun a b =>
    ⟨fun h => by rw [h], fun h => by simpa using congr_arg uncolMat h⟩
  refine and_congr ?_ (and_congr ?_ (hinj y x))
  · rw [← hthr]; exact hinj _ _
  · rw [← colMat_gradHSmoothVec, ← colMat_add]
    exact ⟨fun h => by rw [h]; ext i j; cases j; rfl,
      fun h => funext fun i => congr_fun (congr_fun h i) ()⟩

/-- Separable multi-sample objective `\eqref{OENSC_ve}` averaged over `n` samples. -/
@[expose] noncomputable def oenscVecStreamObj (Z : n → p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
    (Y X : n → m → ℝ) : ℝ :=
  (1 / (Fintype.card n : ℝ)) * ∑ j : n, vecObj (Z j) D lam1 lam2 (Y j) (X j)
/-- Definitional equation for `oenscVecStreamObj`. -/
theorem oenscVecStreamObj_def (Z : n → p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ) (Y X : n → m → ℝ) :
    oenscVecStreamObj Z D lam1 lam2 Y X =
      (1 / (Fintype.card n : ℝ)) * ∑ j : n, vecObj (Z j) D lam1 lam2 (Y j) (X j) := rfl
/-- Separable equivalence between `oenscVecStreamObj` and `oenscSplitObj`. -/
theorem oenscVecStreamObj_eq_oenscSplitObj (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 : ℝ) (Y X : Matrix m n ℝ) :
    oenscVecStreamObj (fun j r => Z r j) D lam1 lam2 (fun j i => Y i j) (fun j i => X i j) =
      (1 / (Fintype.card n : ℝ)) * oenscSplitObj Z D lam1 lam2 Y X := by
  rw [oenscVecStreamObj_def, oenscSplitObj_def, hSmooth_def]; congr 1
  simp only [vecObj_def, hSmoothVec_def, vecNormSq_def, frobNormSq_def, vecL0Norm_def, l0Norm_def,
    Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply,
    Nat.cast_sum, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm
        (f := fun (j : n) (i : p) => (1 / 2 : ℝ) * (Z i j - ∑ k : m, D i k * X k j) ^ 2),
    Finset.sum_comm (f := fun (j : n) (i : m) => (lam2 / 2) * (X i j) ^ 2),
    Finset.sum_comm (f := fun (j : n) (i : m) =>
      lam1 * (@ite _ (Y i j ≠ 0) (Classical.propDecidable _) 1 0 : ℕ))]
/-- Single-sample augmented Lagrangian $\mathcal{L}_\sigma(\mathbf{y}, \mathbf{x}, \mathbf{u})$
from `\eqref{lag}`. -/
@[expose] noncomputable def augLagrangianVec (z : p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 sigma : ℝ)
    (y x u : m → ℝ) : ℝ :=
  hSmoothVec z D lam2 x + lam1 * (vecL0Norm y : ℝ) + vecInner u (x - y) +
    (sigma / 2) * vecNormSq (x - y)
/-- Definitional equation for `augLagrangianVec`. -/
theorem augLagrangianVec_def (z : p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 sigma : ℝ) (y x u : m → ℝ) :
    augLagrangianVec z D lam1 lam2 sigma y x u =
      hSmoothVec z D lam2 x + lam1 * (vecL0Norm y : ℝ) + vecInner u (x - y) +
        (sigma / 2) * vecNormSq (x - y) := rfl
/-- Multi-sample average augmented Lagrangian `\eqref{lag}`. -/
@[expose] noncomputable def augLagrangianStream (Z : n → p → ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 sigma : ℝ) (Y X U : n → m → ℝ) : ℝ :=
  (1 / (Fintype.card n : ℝ)) * ∑ j : n, augLagrangianVec (Z j) D lam1 lam2 sigma (Y j) (X j) (U j)
/-- Definitional equation for `augLagrangianStream`. -/
theorem augLagrangianStream_def (Z : n → p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 sigma : ℝ)
    (Y X U : n → m → ℝ) :
    augLagrangianStream Z D lam1 lam2 sigma Y X U =
      (1 / (Fintype.card n : ℝ)) *
        ∑ j : n, augLagrangianVec (Z j) D lam1 lam2 sigma (Y j) (X j) (U j) := rfl
end VectorBridge

section ADMMSubproblems
variable {p m : Type*}
/-- Closed-form ADMM dual multiplier update `\eqref{eq:u}`. -/
@[expose] def admmUStep (sigma : ℝ) (xNext yNext u : m → ℝ) : m → ℝ := u + sigma • (xNext - yNext)
/-- Entrywise evaluation of `admmUStep`. -/
@[simp] theorem admmUStep_apply (sigma : ℝ) (xNext yNext u : m → ℝ) (i : m) :
    admmUStep sigma xNext yNext u i = u i + sigma * (xNext i - yNext i) := rfl
variable [Fintype p] [Fintype m]

/-- Closed-form ADMM `y`-subproblem update `\eqref{eq:y}`. -/
@[expose] noncomputable def admmYStep (lam1 sigma : ℝ) (x u : m → ℝ) : m → ℝ :=
  hardThresholdVec (Real.sqrt (2 * lam1 / sigma)) (x + sigma⁻¹ • u)

omit [Fintype m] in
/-- Entrywise evaluation of `admmYStep`. -/
@[simp] theorem admmYStep_apply (lam1 sigma : ℝ) (x u : m → ℝ) (i : m) :
    admmYStep lam1 sigma x u i =
      hardThresholdVec (Real.sqrt (2 * lam1 / sigma)) (x + sigma⁻¹ • u) i := rfl

private lemma scalar_l0_prox_le {lam1 sigma x u y : ℝ} (hlam1 : 0 ≤ lam1) (hsigma : 0 < sigma) :
    let c := x + sigma⁻¹ * u
    let yStar := @ite _ (|c| ≤ Real.sqrt (2 * lam1 / sigma)) (Classical.propDecidable _) 0 c
    lam1 * (@ite _ (yStar ≠ 0) (Classical.propDecidable _) 1 0 : ℕ) +
        u * (x - yStar) + (sigma / 2) * (x - yStar) ^ 2 ≤
      lam1 * (@ite _ (y ≠ 0) (Classical.propDecidable _) 1 0 : ℕ) +
        u * (x - y) + (sigma / 2) * (x - y) ^ 2 := by
  intro c yStar
  have hquad : ∀ v : ℝ, u * (x - v) + (sigma / 2) * (x - v) ^ 2 =
      (sigma / 2) * (v - c) ^ 2 - u ^ 2 / (2 * sigma) := fun v => by
    dsimp only [c]; field_simp; ring
  rw [add_assoc _ (u * (x - yStar)), add_assoc _ (u * (x - y)), hquad yStar, hquad y]
  by_cases hle : |c| ≤ Real.sqrt (2 * lam1 / sigma)
  · have hyStar0 : yStar = 0 := ite_eq_left_iff.mpr fun hn => False.elim (hn hle)
    have hcsq : c ^ 2 ≤ 2 * lam1 / sigma := by
      have h1 : |c| ^ 2 ≤ (Real.sqrt (2 * lam1 / sigma)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h1
    have hsc : (sigma / 2) * c ^ 2 ≤ lam1 := by
      have hmul := (le_div_iff₀ hsigma).mp hcsq; linarith
    rw [hyStar0]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.cast_zero, mul_zero,
      zero_sub, neg_sq, zero_add]
    by_cases hy0 : y = 0
    · subst hy0; simp
    · simp only [hy0, not_false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
      nlinarith [sq_nonneg (y - c)]
  · have hyStarc : yStar = c := ite_eq_right_iff.mpr fun hp => False.elim (hle hp)
    push Not at hle
    have hcsq : 2 * lam1 / sigma < c ^ 2 := by
      have h1 : (Real.sqrt (2 * lam1 / sigma)) ^ 2 < |c| ^ 2 :=
        pow_lt_pow_left₀ hle (Real.sqrt_nonneg _) two_ne_zero
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h1
    have hsc : lam1 < (sigma / 2) * c ^ 2 := by
      have hmul := (div_lt_iff₀ hsigma).mp hcsq; linarith
    have hc_ne : c ≠ 0 := by intro hc0; rw [hc0, sq, zero_mul, mul_zero] at hsc; linarith
    rw [hyStarc, sub_self, zero_pow two_ne_zero, mul_zero, zero_sub]
    simp only [ne_eq, hc_ne, not_false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
    by_cases hy0 : y = 0
    · subst hy0; simp only [not_true_eq_false, ↓reduceIte, Nat.cast_zero, mul_zero,
        zero_sub, neg_sq, zero_add]; linarith
    · simp only [hy0, not_false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
      nlinarith [sq_nonneg (y - c)]

/-- Global optimality of `admmYStep` for the `y`-subproblem `\eqref{eq:y1}`. -/
theorem admmYStep_isMin (z : p → ℝ) (D : Matrix p m ℝ) {lam1 sigma : ℝ}
    (hlam1 : 0 ≤ lam1) (hsigma : 0 < sigma) (lam2 : ℝ) (x u y : m → ℝ) :
    augLagrangianVec z D lam1 lam2 sigma (admmYStep lam1 sigma x u) x u ≤
      augLagrangianVec z D lam1 lam2 sigma y x u := by
  simp only [augLagrangianVec_def, vecL0Norm_def, vecInner_def, vecNormSq_def,
    Nat.cast_sum, Finset.mul_sum, Pi.sub_apply, add_assoc]
  refine add_le_add_right ?_ _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [admmYStep_apply, hardThresholdVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_assoc] using scalar_l0_prox_le (x := x i) (u := u i) (y := y i) hlam1 hsigma

/-- System matrix $D^\top D + (\lambda_2 + \sigma) I$ for the ADMM `x`-subproblem. -/
@[expose] def admmXMat [DecidableEq m] (D : Matrix p m ℝ) (lam2 sigma : ℝ) : Matrix m m ℝ :=
  Dᵀ * D + (lam2 + sigma) • (1 : Matrix m m ℝ)
omit [Fintype m] in
/-- Definitional equation for `admmXMat`. -/
theorem admmXMat_def [DecidableEq m] (D : Matrix p m ℝ) (lam2 sigma : ℝ) :
    admmXMat D lam2 sigma = Dᵀ * D + (lam2 + sigma) • (1 : Matrix m m ℝ) := rfl

omit [Fintype m] in
/-- When $0 < \lambda_2 + \sigma$, `admmXMat D lam2 sigma` is symmetric positive definite. -/
theorem admmXMat_posDef [DecidableEq m] [Finite m] (D : Matrix p m ℝ) {lam2 sigma : ℝ}
    (hpos : 0 < lam2 + sigma) : (admmXMat D lam2 sigma).PosDef := by
  cases nonempty_fintype m; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [admmXMat_def]
    refine Matrix.IsHermitian.add ?_
      ((Matrix.isHermitian_one).smul (by rw [IsSelfAdjoint, star_trivial]))
    ext i j; simp [Matrix.mul_apply, mul_comm]
  · have hquad : star v ⬝ᵥ (admmXMat D lam2 sigma *ᵥ v) =
        vecNormSq (D *ᵥ v) + (lam2 + sigma) * vecNormSq v := by
      simp only [admmXMat_def, star_trivial, Matrix.add_mulVec, dotProduct_add,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have h1 : v ⬝ᵥ ((Dᵀ * D) *ᵥ v) = vecNormSq (D *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec]
        calc v ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ v)) = vecInner (Dᵀ *ᵥ (D *ᵥ v)) v := by
              simp [vecInner_def, dotProduct, mul_comm]
          _ = vecNormSq (D *ᵥ v) := by
              rw [vecInner_symm, ← vecInner_mulVec_left, vecInner_self_eq_vecNormSq]
      rw [h1]
      exact congr_arg (vecNormSq (D *ᵥ v) + (lam2 + sigma) * ·) (vecInner_self_eq_vecNormSq v)
    rw [hquad]
    have hv_pos : 0 < vecNormSq v :=
      lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm ((vecNormSq_eq_zero_iff v).not.mpr hv))
    linarith [vecNormSq_nonneg (D *ᵥ v), mul_pos hpos hv_pos]

/-- When $0 < \lambda_2 + \sigma$, `admmXMat D lam2 sigma` is invertible (`IsUnit`). -/
theorem isUnit_admmXMat [DecidableEq m] (D : Matrix p m ℝ) {lam2 sigma : ℝ}
    (hpos : 0 < lam2 + sigma) : IsUnit (admmXMat D lam2 sigma) := (admmXMat_posDef D hpos).isUnit

/-- Closed-form ADMM `x`-subproblem update `\eqref{eq:x}`. -/
@[expose] noncomputable def admmXStep [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam2 sigma : ℝ) (yNext u : m → ℝ) : m → ℝ :=
  (admmXMat D lam2 sigma)⁻¹ *ᵥ (Dᵀ *ᵥ z - u + sigma • yNext)
/-- `admmXStep` solves the normal equation `(Dᵀ * D + (λ₂ + σ) I) *ᵥ x = Dᵀ *ᵥ z - u + σ y`. -/
theorem admmXMat_mulVec_admmXStep [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    {lam2 sigma : ℝ} (hpos : 0 < lam2 + sigma) (yNext u : m → ℝ) :
    admmXMat D lam2 sigma *ᵥ admmXStep z D lam2 sigma yNext u = Dᵀ *ᵥ z - u + sigma • yNext := by
  have hdet : IsUnit (admmXMat D lam2 sigma).det :=
    isUnit_iff_ne_zero.mpr (admmXMat_posDef D hpos).det_pos.ne'
  rw [admmXStep, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma admmXStep_eq_of_mulVec [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    {lam2 sigma : ℝ} (hpos : 0 < lam2 + sigma) (yNext u xCand : m → ℝ)
    (hrhs : admmXMat D lam2 sigma *ᵥ xCand = Dᵀ *ᵥ z - u + sigma • yNext) :
    admmXStep z D lam2 sigma yNext u = xCand := by
  have hdet : IsUnit (admmXMat D lam2 sigma).det :=
    isUnit_iff_ne_zero.mpr (admmXMat_posDef D hpos).det_pos.ne'
  rw [admmXStep, ← hrhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma vecInner_admmXMat_eq [DecidableEq m] (D : Matrix p m ℝ) (lam2 sigma : ℝ)
    (v : m → ℝ) :
    vecInner (admmXMat D lam2 sigma *ᵥ v) v =
      vecNormSq (D *ᵥ v) + (lam2 + sigma) * vecNormSq v := by
  rw [admmXMat_def, Matrix.add_mulVec, vecInner_add_left, ← Matrix.mulVec_mulVec,
    vecInner_symm, ← vecInner_mulVec_left, vecInner_self_eq_vecNormSq,
    Matrix.smul_mulVec, Matrix.one_mulVec, vecInner_smul_left, vecInner_self_eq_vecNormSq]

private lemma augLagrangianVec_expand_x [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 sigma : ℝ) (y x x0 u : m → ℝ) :
    augLagrangianVec z D lam1 lam2 sigma y x u =
      augLagrangianVec z D lam1 lam2 sigma y x0 u +
        vecInner (admmXMat D lam2 sigma *ᵥ x0 - (Dᵀ *ᵥ z - u + sigma • y)) (x - x0) +
        (1 / 2 : ℝ) * vecInner (admmXMat D lam2 sigma *ᵥ (x - x0)) (x - x0) := by
  set v : m → ℝ := x - x0; have hx : x = x0 + v := by simp [v]
  have hres : z - D *ᵥ (x0 + v) = (z - D *ᵥ x0) - D *ᵥ v := by rw [Matrix.mulVec_add]; abel
  have hxy : (x0 + v) - y = (x0 - y) + v := by abel
  have hDz : vecInner (z - D *ᵥ x0) (D *ᵥ v) =
      vecInner (Dᵀ *ᵥ z) v - vecInner ((Dᵀ * D) *ᵥ x0) v := by
    rw [vecInner_sub_left, vecInner_symm z (D *ᵥ v), vecInner_mulVec_left,
      vecInner_symm (D *ᵥ x0) (D *ᵥ v), vecInner_mulVec_left, Matrix.mulVec_mulVec,
      vecInner_symm v (Dᵀ *ᵥ z), vecInner_symm v ((Dᵀ * D) *ᵥ x0)]
  have hgrad : vecInner (admmXMat D lam2 sigma *ᵥ x0 - (Dᵀ *ᵥ z - u + sigma • y)) v =
      vecInner ((Dᵀ * D) *ᵥ x0) v + (lam2 + sigma) * vecInner x0 v -
        vecInner (Dᵀ *ᵥ z) v + vecInner u v - sigma * vecInner y v := by
    rw [admmXMat_def, vecInner_sub_left, Matrix.add_mulVec, vecInner_add_left,
      Matrix.smul_mulVec, Matrix.one_mulVec, vecInner_smul_left,
      vecInner_add_left, vecInner_sub_left, vecInner_smul_left]; ring
  rw [hx, augLagrangianVec_def, augLagrangianVec_def, hSmoothVec_def, hSmoothVec_def,
    hres, vecNormSq_sub_expand, vecNormSq_add_expand, hxy, vecInner_symm u (x0 - y + v),
    vecInner_add_left, vecInner_symm (x0 - y) u, vecInner_symm v u,
    vecNormSq_add_expand, vecInner_sub_left x0 y v, hDz, hgrad, vecInner_admmXMat_eq]; ring

/-- Exact quadratic difference identity around `admmXStep` for `\eqref{eq:x0}`. -/
theorem augLagrangianVec_sub_admmXStep [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 : ℝ) {lam2 sigma : ℝ} (hpos : 0 < lam2 + sigma) (yNext x u : m → ℝ) :
    augLagrangianVec z D lam1 lam2 sigma yNext x u -
        augLagrangianVec z D lam1 lam2 sigma yNext (admmXStep z D lam2 sigma yNext u) u =
      (1 / 2 : ℝ) * vecNormSq (D *ᵥ (x - admmXStep z D lam2 sigma yNext u)) +
        ((lam2 + sigma) / 2) * vecNormSq (x - admmXStep z D lam2 sigma yNext u) := by
  set xNext := admmXStep z D lam2 sigma yNext u
  rw [augLagrangianVec_expand_x z D lam1 lam2 sigma yNext x xNext u,
    admmXMat_mulVec_admmXStep z D hpos yNext u, sub_self, vecInner_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, vecInner_admmXMat_eq]; ring

/-- Global optimality of `admmXStep` for the `x`-subproblem `\eqref{eq:x0}`. -/
theorem admmXStep_isMin [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ) (lam1 : ℝ)
    {lam2 sigma : ℝ} (hpos : 0 < lam2 + sigma) (yNext u x : m → ℝ) :
    augLagrangianVec z D lam1 lam2 sigma yNext (admmXStep z D lam2 sigma yNext u) u ≤
      augLagrangianVec z D lam1 lam2 sigma yNext x u := by
  have hdiff := augLagrangianVec_sub_admmXStep z D lam1 hpos yNext x u
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (vecNormSq_nonneg (D *ᵥ (x - admmXStep z D lam2 sigma yNext u))),
    mul_nonneg (by linarith : 0 ≤ (lam2 + sigma) / 2)
      (vecNormSq_nonneg (x - admmXStep z D lam2 sigma yNext u))]

/-- Single iteration of Algorithm 1 updating `(y, x, u)`. -/
noncomputable def admmStep [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 sigma : ℝ) (w : (m → ℝ) × (m → ℝ) × (m → ℝ)) :
    (m → ℝ) × (m → ℝ) × (m → ℝ) :=
  let yNext := admmYStep lam1 sigma w.2.1 w.2.2
  let xNext := admmXStep z D lam2 sigma yNext w.2.2
  let uNext := admmUStep sigma xNext yNext w.2.2
  (yNext, xNext, uNext)

/-- Sequence of iterates generated by Algorithm 1 from initial state `w0`. -/
@[expose] noncomputable def admmIter [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 sigma : ℝ) (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) :
    ℕ → (m → ℝ) × (m → ℝ) × (m → ℝ)
  | 0 => w0
  | k + 1 => admmStep z D lam1 lam2 sigma (admmIter z D lam1 lam2 sigma w0 k)
/-- Zero-step evaluation of `admmIter`. -/
@[simp] theorem admmIter_zero [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 sigma : ℝ) (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) :
    admmIter z D lam1 lam2 sigma w0 0 = w0 := rfl
/-- Successor evaluation of `admmIter`. -/
@[simp] theorem admmIter_succ [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 sigma : ℝ) (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) (k : ℕ) :
    admmIter z D lam1 lam2 sigma w0 (k + 1) =
      admmStep z D lam1 lam2 sigma (admmIter z D lam1 lam2 sigma w0 k) := rfl

/-- Multiplier-gradient identity `\eqref{eq_u0}`: for every $k \ge 0$ and $\lambda_2 + \sigma > 0$,
$\mathbf{u}^{k+1} = -\nabla h(\mathbf{x}^{k+1})$. -/
theorem admmIter_u_succ_eq_neg_grad [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 : ℝ) {lam2 sigma : ℝ} (hpos : 0 < lam2 + sigma)
    (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) (k : ℕ) :
    (admmIter z D lam1 lam2 sigma w0 (k + 1)).2.2 =
      -gradHSmoothVec z D lam2 (admmIter z D lam1 lam2 sigma w0 (k + 1)).2.1 := by
  set wk := admmIter z D lam1 lam2 sigma w0 k
  set yNext := admmYStep lam1 sigma wk.2.1 wk.2.2
  set xNext := admmXStep z D lam2 sigma yNext wk.2.2
  have hnorm := admmXMat_mulVec_admmXStep z D hpos yNext wk.2.2
  change admmUStep sigma xNext yNext wk.2.2 = -gradHSmoothVec z D lam2 xNext
  ext i; have hi := congr_fun hnorm i
  simp only [admmXMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
  simp only [admmUStep_apply, gradHSmoothVec_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

end ADMMSubproblems

section DescentAndBoundedness

variable {p m : Type*} [Fintype p] [Fintype m]

/-- Exact `u`-step difference identity for `augLagrangianVec` (correcting `\eqref{eq2}`):
$\mathcal{L}_\sigma(\mathbf{y}^{k+1}, \mathbf{x}^{k+1}, \mathbf{u}^{k+1}) -
\mathcal{L}_\sigma(\mathbf{y}^{k+1}, \mathbf{x}^{k+1}, \mathbf{u}^{k}) =
\frac{1}{\sigma}\|\mathbf{u}^{k+1} - \mathbf{u}^k\|_2^2$. -/
theorem augLagrangianVec_uStep_sub (z : p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
    {sigma : ℝ} (hsigma : sigma ≠ 0) (yNext xNext u : m → ℝ) :
    augLagrangianVec z D lam1 lam2 sigma yNext xNext (admmUStep sigma xNext yNext u) -
        augLagrangianVec z D lam1 lam2 sigma yNext xNext u =
      (1 / sigma) * vecNormSq (admmUStep sigma xNext yNext u - u) := by
  simp only [augLagrangianVec_def, admmUStep, vecInner_def, vecNormSq_def,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [one_div, sq, ← mul_assoc, inv_mul_cancel_left₀ hsigma]; ring

/-- Rayleigh-quotient strengthened `x`-step decrease `\eqref{eq3}` when
$\gamma \| \mathbf{x}^{k+1} - \mathbf{x}^k \|_2^2 \le
\langle D^\top D (\mathbf{x}^{k+1} - \mathbf{x}^k), \mathbf{x}^{k+1} - \mathbf{x}^k \rangle$. -/
theorem augLagrangianVec_xStep_sub_le_rayleigh [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 : ℝ) {lam2 sigma gamma : ℝ} (hpos : 0 < lam2 + sigma) (yNext x u : m → ℝ)
    (hray : gamma * vecNormSq (admmXStep z D lam2 sigma yNext u - x) ≤
      vecInner ((Dᵀ * D) *ᵥ (admmXStep z D lam2 sigma yNext u - x))
        (admmXStep z D lam2 sigma yNext u - x)) :
    augLagrangianVec z D lam1 lam2 sigma yNext (admmXStep z D lam2 sigma yNext u) u -
        augLagrangianVec z D lam1 lam2 sigma yNext x u ≤
      -((gamma + lam2 + sigma) / 2) * vecNormSq (admmXStep z D lam2 sigma yNext u - x) := by
  have hdiff := augLagrangianVec_sub_admmXStep z D lam1 hpos yNext x u
  have hneg_Dx : vecNormSq (D *ᵥ (x - admmXStep z D lam2 sigma yNext u)) =
      vecInner ((Dᵀ * D) *ᵥ (admmXStep z D lam2 sigma yNext u - x))
        (admmXStep z D lam2 sigma yNext u - x) := by
    rw [show x - admmXStep z D lam2 sigma yNext u = -(admmXStep z D lam2 sigma yNext u - x) by
      abel, Matrix.mulVec_neg, vecNormSq_neg, ← Matrix.mulVec_mulVec, vecInner_symm,
      ← vecInner_mulVec_left, vecInner_self_eq_vecNormSq]
  rw [vecNormSq_sub_comm x] at hdiff; linarith

/-- Strong-convexity `x`-step decrease for `augLagrangianVec`. -/
theorem augLagrangianVec_xStep_sub_le [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 : ℝ) {lam2 sigma : ℝ} (hpos : 0 < lam2 + sigma) (yNext x u : m → ℝ) :
    augLagrangianVec z D lam1 lam2 sigma yNext (admmXStep z D lam2 sigma yNext u) u -
        augLagrangianVec z D lam1 lam2 sigma yNext x u ≤
      -((lam2 + sigma) / 2) * vecNormSq (admmXStep z D lam2 sigma yNext u - x) := by
  have hnn : (0 : ℝ) * vecNormSq (admmXStep z D lam2 sigma yNext u - x) ≤
      vecInner ((Dᵀ * D) *ᵥ (admmXStep z D lam2 sigma yNext u - x))
        (admmXStep z D lam2 sigma yNext u - x) := by
    rw [zero_mul, ← Matrix.mulVec_mulVec, vecInner_symm, ← vecInner_mulVec_left,
      vecInner_self_eq_vecNormSq]; exact vecNormSq_nonneg _
  simpa using augLagrangianVec_xStep_sub_le_rayleigh z D lam1 (gamma := 0) hpos yNext x u hnn

private lemma vecNormSq_hessian_mulVec_le [DecidableEq m] (D : Matrix p m ℝ) {lam2 : ℝ}
    (hlam2 : 0 ≤ lam2) (v : m → ℝ) :
    vecNormSq ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) *ᵥ v) ≤
      (smoothConst D lam2) ^ 2 * vecNormSq v := by
  set A := Dᵀ * D
  have hsubmul : vecNormSq (A *ᵥ v) ≤ frobNormSq A * vecNormSq v := by
    simp only [vecNormSq_def, frobNormSq_def, Matrix.mulVec, dotProduct]
    calc ∑ i : m, (∑ k : m, A i k * v k) ^ 2
        ≤ ∑ i : m, (∑ k : m, A i k ^ 2) * (∑ k : m, v k ^ 2) := Finset.sum_le_sum fun _ _ =>
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A _ k) (fun k => v k)
      _ = (∑ i : m, ∑ k : m, A i k ^ 2) * (∑ k : m, v k ^ 2) := (Finset.sum_mul _ _ _).symm
  have hcs : vecInner (A *ᵥ v) v ≤ Real.sqrt (frobNormSq A) * vecNormSq v := by
    have hsq : (vecInner (A *ᵥ v) v) ^ 2 ≤ vecNormSq (A *ᵥ v) * vecNormSq v := by
      simpa only [vecInner_def, vecNormSq_def] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (A *ᵥ v) i) (fun i => v i)
    calc vecInner (A *ᵥ v) v ≤ |vecInner (A *ᵥ v) v| := le_abs_self _
      _ = Real.sqrt ((vecInner (A *ᵥ v) v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (vecNormSq (A *ᵥ v) * vecNormSq v) := Real.sqrt_le_sqrt hsq
      _ ≤ Real.sqrt ((frobNormSq A * vecNormSq v) * vecNormSq v) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hsubmul (vecNormSq_nonneg v))
      _ = Real.sqrt (frobNormSq A * (vecNormSq v) ^ 2) := by ring_nf
      _ = Real.sqrt (frobNormSq A) * vecNormSq v := by
          rw [Real.sqrt_mul (frobNormSq_nonneg A), Real.sqrt_sq (vecNormSq_nonneg v)]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, vecNormSq_add_expand,
    vecInner_symm (A *ᵥ v) (lam2 • v), vecInner_smul_left, vecInner_symm v (A *ᵥ v)]
  have hsmul : vecNormSq (lam2 • v) = lam2 ^ 2 * vecNormSq v := by
    simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [hsmul, smoothConst_def, show frobNormSq (Dᵀ * D) = frobNormSq A from rfl]
  have hsq_sqrt : (Real.sqrt (frobNormSq A)) ^ 2 = frobNormSq A :=
    Real.sq_sqrt (frobNormSq_nonneg A)
  have hlin : 2 * (lam2 * vecInner (A *ᵥ v) v) ≤
      2 * (lam2 * (Real.sqrt (frobNormSq A) * vecNormSq v)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hlam2) (by norm_num)
  nlinarith [hsq_sqrt, vecNormSq_nonneg v]

private lemma admmIter_u_diff_normSq_le [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 : ℝ) {lam2 sigma : ℝ} (hlam2 : 0 ≤ lam2) (hpos : 0 < lam2 + sigma)
    (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    vecNormSq ((admmIter z D lam1 lam2 sigma w0 (k + 1)).2.2 -
        (admmIter z D lam1 lam2 sigma w0 k).2.2) ≤
      (smoothConst D lam2) ^ 2 * vecNormSq ((admmIter z D lam1 lam2 sigma w0 (k + 1)).2.1 -
        (admmIter z D lam1 lam2 sigma w0 k).2.1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [admmIter_u_succ_eq_neg_grad z D lam1 hpos w0 (j + 1),
    admmIter_u_succ_eq_neg_grad z D lam1 hpos w0 j]
  set x1 := (admmIter z D lam1 lam2 sigma w0 (j + 1)).2.1
  set x2 := (admmIter z D lam1 lam2 sigma w0 (j + 2)).2.1
  have hdiff : -gradHSmoothVec z D lam2 x2 - -gradHSmoothVec z D lam2 x1 =
      -((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) *ᵥ (x2 - x1)) := by
    ext i; simp only [gradHSmoothVec_def, Matrix.mulVec_sub, Pi.neg_apply, Pi.sub_apply]; ring
  rw [hdiff, vecNormSq_neg]; exact vecNormSq_hessian_mulVec_le D hlam2 (x2 - x1)

/-- Repaired Lemma 3.1: for every $k \ge 1$, the augmented Lagrangian
satisfies sufficient decrease with modulus $(\lambda_2 + \sigma)/2 - r^2 / \sigma$, which is
strictly positive whenever $\sigma \ge 2 r$ and $\lambda_2 + \sigma > 0$. -/
theorem admmIter_augLagrangian_descent [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 sigma : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hsigma : 0 < sigma)
    (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    let w := admmIter z D lam1 lam2 sigma w0; let r := smoothConst D lam2
    augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w (k + 1)).2.1 (w (k + 1)).2.2 -
        augLagrangianVec z D lam1 lam2 sigma (w k).1 (w k).2.1 (w k).2.2 ≤
      -((lam2 + sigma) / 2 - r ^ 2 / sigma) * vecNormSq ((w (k + 1)).2.1 - (w k).2.1) := by
  intro w r; have hpos : 0 < lam2 + sigma := by linarith
  have hy : augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w k).2.1 (w k).2.2 ≤
      augLagrangianVec z D lam1 lam2 sigma (w k).1 (w k).2.1 (w k).2.2 :=
    admmYStep_isMin z D hlam1 hsigma lam2 (w k).2.1 (w k).2.2 (w k).1
  have hx : augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w (k + 1)).2.1 (w k).2.2 -
      augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w k).2.1 (w k).2.2 ≤
    -((lam2 + sigma) / 2) * vecNormSq ((w (k + 1)).2.1 - (w k).2.1) :=
    augLagrangianVec_xStep_sub_le z D lam1 hpos (w (k + 1)).1 (w k).2.1 (w k).2.2
  have hu : augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w (k + 1)).2.1 (w (k + 1)).2.2 -
      augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w (k + 1)).2.1 (w k).2.2 =
    (1 / sigma) * vecNormSq ((w (k + 1)).2.2 - (w k).2.2) :=
    augLagrangianVec_uStep_sub z D lam1 lam2 hsigma.ne' (w (k + 1)).1 (w (k + 1)).2.1 (w k).2.2
  have hu_bound : (1 / sigma) * vecNormSq ((w (k + 1)).2.2 - (w k).2.2) ≤
      (r ^ 2 / sigma) * vecNormSq ((w (k + 1)).2.1 - (w k).2.1) :=
    le_trans (mul_le_mul_of_nonneg_left (admmIter_u_diff_normSq_le z D lam1 hlam2 hpos w0 hk)
      (by positivity)) (by ring_nf; rfl)
  linarith

private lemma descent_modulus_pos {r lam2 sigma : ℝ} (hr : 0 ≤ r) (hlam2 : 0 ≤ lam2)
    (hsigma_pos : 0 < sigma) (hsigma : 2 * r ≤ sigma) : 0 < (lam2 + sigma) / 2 - r ^ 2 / sigma := by
  rw [sub_pos, div_lt_div_iff₀ hsigma_pos zero_lt_two]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]; positivity
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0); nlinarith

private lemma fin1_admmStep_eq (z : Fin 1 → ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
    (lam1 : ℝ) {lam2 sigma : ℝ} (hpos : 0 < lam2 + sigma)
    (st : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) (yc xc uc : ℝ)
    (hyc : admmYStep lam1 sigma st.2.1 st.2.2 0 = yc)
    (hxc : (D 0 0 * D 0 0 + (lam2 + sigma)) * xc = D 0 0 * z 0 - st.2.2 0 + sigma * yc)
    (huc : st.2.2 0 + sigma * (xc - yc) = uc) :
    admmStep z D lam1 lam2 sigma st = ((fun _ => yc), (fun _ => xc), (fun _ => uc)) := by
  have hy_vec : admmYStep lam1 sigma st.2.1 st.2.2 = fun _ => yc :=
    funext fun i => by rw [Fin.eq_zero i]; exact hyc
  have hx_vec : admmXStep z D lam2 sigma (admmYStep lam1 sigma st.2.1 st.2.2) st.2.2 =
      fun _ => xc :=
    admmXStep_eq_of_mulVec z D hpos _ st.2.2 _ (funext fun i => by
      rw [Fin.eq_zero i]
      simp only [admmXMat_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy_vec,
        Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.transpose_apply, Fin.sum_univ_one, mul_one]; exact hxc)
  rw [hy_vec] at hx_vec
  simp only [admmStep, hy_vec, hx_vec, Prod.mk.injEq, true_and]
  ext i; rw [Fin.eq_zero i]; exact huc

private lemma fin1_augLagrangianVec_zero_lam (z : Fin 1 → ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
    (sigma : ℝ) (y x u : Fin 1 → ℝ) :
    augLagrangianVec z D 0 0 sigma y x u =
      (1 / 2 : ℝ) * (z 0 - D 0 0 * x 0) ^ 2 + u 0 * (x 0 - y 0) +
        (sigma / 2) * (x 0 - y 0) ^ 2 := by
  simp only [augLagrangianVec_def, hSmoothVec_def, vecNormSq_def, vecInner_def,
    Fin.sum_univ_one, Pi.sub_apply, Matrix.mulVec, dotProduct, zero_mul, zero_div, add_zero]

/-- Erratum 5 counterexamples to Lemma 3.1:
(a) at `k = 0`, arbitrary initialization `u^0` can strictly increase `L_σ(w^1) > L_σ(w^0)` even
when `σ ≥ 2 r`;
(b) even for `k = 1`, when `σ < 2 r` (`z = ![-1]`, `D = !![2]`, `λ₁ = 1/2`, `λ₂ = 0`, `σ = 1`),
`L_σ(w^2) > L_σ(w^1)`. -/
theorem erratum5_nonincreasing_fails_at_k0_or_small_sigma :
    (let z : Fin 1 → ℝ := 0; let D : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
     let w0 : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 0, fun _ => 10)
     let w := admmIter z D 0 0 4 w0
     2 * smoothConst D 0 ≤ 4 ∧
       augLagrangianVec z D 0 0 4 (w 0).1 (w 0).2.1 (w 0).2.2 <
         augLagrangianVec z D 0 0 4 (w 1).1 (w 1).2.1 (w 1).2.2) ∧
    (let z : Fin 1 → ℝ := fun _ => -1; let D : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
     let w0 : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, fun _ => -1 / 3, fun _ => -2 / 3)
     let w := admmIter z D (1 / 2) 0 1 w0
     1 < 2 * smoothConst D 0 ∧
       augLagrangianVec z D (1 / 2) 0 1 (w 1).1 (w 1).2.1 (w 1).2.2 <
         augLagrangianVec z D (1 / 2) 0 1 (w 2).1 (w 2).2.1 (w 2).2.2) := by
  refine ⟨?_, ?_⟩
  · intro z D w0 w
    have hr : smoothConst D 0 = 1 := by simp [D, smoothConst_def, frobNormSq_def, Matrix.mul_apply]
    have hw1 : w 1 = ((fun _ => 5 / 2), (fun _ => 0), (fun _ => 0)) :=
      fin1_admmStep_eq z D 0 (by norm_num) w0 (5 / 2) 0 0
        (by simp [w0, admmYStep_apply, hardThresholdVec_apply]; norm_num)
        (by simp [D, z, w0]; norm_num) (by simp [w0]; norm_num)
    refine ⟨by linarith, ?_⟩
    rw [fin1_augLagrangianVec_zero_lam, fin1_augLagrangianVec_zero_lam, hw1]
    simp only [w, admmIter_zero, w0, z, D, Pi.zero_apply]; norm_num
  · intro z D w0 w
    have hr : smoothConst D 0 = 4 := by
      have hsq : frobNormSq (Dᵀ * D) = 16 := by simp [D, frobNormSq_def, Matrix.mul_apply]; norm_num
      simp only [smoothConst_def, hsq, add_zero]
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hthr : Real.sqrt (2 * (1 / 2 : ℝ) / 1) = 1 := by norm_num
    have hw1 : w 1 = ((fun _ => 0), (fun _ => -4 / 15), (fun _ => -14 / 15)) :=
      fin1_admmStep_eq z D (1 / 2) (by norm_num) w0 0 (-4 / 15) (-14 / 15)
        (by simp only [w0, admmYStep_apply, hardThresholdVec_apply, hthr, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]
            exact ite_eq_left_iff.mpr fun hn => False.elim (hn (by norm_num)))
        (by simp [D, z, w0]; norm_num) (by simp [w0]; norm_num)
    have hw2 : w 2 = ((fun _ => -6 / 5), (fun _ => -34 / 75), (fun _ => -14 / 75)) := by
      rw [show w 2 = admmStep z D (1 / 2) 0 1 (w 1) from rfl, hw1]
      exact fin1_admmStep_eq z D (1 / 2) (by norm_num) _ (-6 / 5) (-34 / 75) (-14 / 75)
        (by simp only [admmYStep_apply, hardThresholdVec_apply, hthr, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]
            rw [ite_eq_right_iff.mpr fun hp => False.elim (by norm_num at hp)]; norm_num)
        (by simp [D, z]; norm_num) (by norm_num)
    refine ⟨by linarith, ?_⟩; rw [hw1, hw2]
    simp only [augLagrangianVec_def, hSmoothVec_def, vecNormSq_def, vecInner_def, vecL0Norm_def,
      Fin.sum_univ_one, Pi.sub_apply, Matrix.mulVec, dotProduct, z, D,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]; norm_num

private lemma hSmoothVec_grad_bound [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    {lam2 : ℝ} (hlam2 : 0 < lam2) (x : m → ℝ) :
    (1 / (2 * smoothConst D lam2)) * vecNormSq (gradHSmoothVec z D lam2 x) ≤
      hSmoothVec z D lam2 x := by
  set r := smoothConst D lam2; set g := gradHSmoothVec z D lam2 x
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [smoothConst_def]; linarith [Real.sqrt_nonneg (frobNormSq (Dᵀ * D))]
  have hdesc : hSmoothVec z D lam2 (x - r⁻¹ • g) ≤
      hSmoothVec z D lam2 x + vecInner g (-(r⁻¹ • g)) + (r / 2) * vecNormSq (-(r⁻¹ • g)) := by
    have h1 := hSmooth_descent_le (colMat z) D hlam2.le (colMat (x - r⁻¹ • g)) (colMat x)
    rwa [← hSmoothVec_eq_hSmooth, ← hSmoothVec_eq_hSmooth, ← colMat_sub,
      show (x - r⁻¹ • g) - x = -(r⁻¹ • g) by abel, ← colMat_gradHSmoothVec,
      frobInner_colMat, frobNormSq_colMat] at h1
  have h0 := hSmoothVec_nonneg z D hlam2.le (x - r⁻¹ • g)
  have hin : vecInner g (-(r⁻¹ • g)) = -r⁻¹ * vecNormSq g := by
    simp only [vecInner_def, vecNormSq_def, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hns : vecNormSq (-(r⁻¹ • g)) = (r⁻¹) ^ 2 * vecNormSq g := by
    simp only [vecNormSq_def, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hin, hns] at hdesc
  have hcoef : -r⁻¹ + (r / 2) * (r⁻¹) ^ 2 = -(1 / (2 * r)) := by field_simp; ring
  nlinarith [vecNormSq_nonneg g]

/-- Repaired Lemma 3.2: for $\lambda_1 \ge 0$, $\lambda_2 > 0$, and
$\sigma \ge 2 r$, the ADMM iterate sequence $\{\mathbf{w}^k\}$ is bounded in a compact box
$[-B, B]$ and all step differences converge to zero. -/
theorem admmIter_bounded_and_step_tendsto_zero [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 sigma : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (hsigma : 2 * smoothConst D lam2 ≤ sigma) (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) :
    let w := admmIter z D lam1 lam2 sigma w0
    (∃ B : ℝ, 0 ≤ B ∧ ∀ (k : ℕ) (i : m),
      (w k).1 i ∈ Set.Icc (-B) B ∧ (w k).2.1 i ∈ Set.Icc (-B) B ∧
      (w k).2.2 i ∈ Set.Icc (-B) B) ∧
    Tendsto (fun k => vecNormSq ((w (k + 1)).2.1 - (w k).2.1)) atTop (𝓝 0) ∧
    Tendsto (fun k => vecNormSq ((w (k + 1)).2.2 - (w k).2.2)) atTop (𝓝 0) ∧
    Tendsto (fun k => vecNormSq ((w (k + 1)).1 - (w k).1)) atTop (𝓝 0) := by
  intro w; set r := smoothConst D lam2
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [smoothConst_def]; linarith [Real.sqrt_nonneg (frobNormSq (Dᵀ * D))]
  have hsigma_pos : 0 < sigma := by linarith
  have hpos : 0 < lam2 + sigma := by linarith
  set kappa := (lam2 + sigma) / 2 - r ^ 2 / sigma
  have hkappa : 0 < kappa := descent_modulus_pos hr_pos.le hlam2.le hsigma_pos hsigma
  set L : ℕ → ℝ := fun k => augLagrangianVec z D lam1 lam2 sigma (w k).1 (w k).2.1 (w k).2.2
  have hL_step : ∀ k ≥ 1, L (k + 1) - L k ≤ -kappa * vecNormSq ((w (k + 1)).2.1 - (w k).2.1) :=
    fun k hk => admmIter_augLagrangian_descent z D hlam1 hlam2.le hsigma_pos w0 hk
  have hL_anti : Antitone (fun k => L (k + 1)) := antitone_nat_of_succ_le fun k => by
    linarith [hL_step (k + 1) (by omega),
      mul_nonneg hkappa.le (vecNormSq_nonneg ((w (k + 2)).2.1 - (w (k + 1)).2.1))]
  have hL_le_L1 : ∀ k : ℕ, L (k + 1) ≤ L 1 := fun k => hL_anti (Nat.zero_le k)
  have hL_lower : ∀ k : ℕ, (1 / 2 : ℝ) * hSmoothVec z D lam2 (w (k + 1)).2.1 ≤ L (k + 1) := by
    intro k; set yk := (w (k + 1)).1; set xk := (w (k + 1)).2.1; set uk := (w (k + 1)).2.2
    have hu_eq : uk = -gradHSmoothVec z D lam2 xk := admmIter_u_succ_eq_neg_grad z D lam1 hpos w0 k
    have hcomplete : vecInner uk (xk - yk) + (sigma / 2) * vecNormSq (xk - yk) =
        (sigma / 2) * vecNormSq (xk - yk + sigma⁻¹ • uk) - (1 / (2 * sigma)) * vecNormSq uk := by
      simp only [vecInner_def, vecNormSq_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_; field_simp; ring
    have hg_bound : (1 / (4 * r)) * vecNormSq uk ≤ (1 / 2 : ℝ) * hSmoothVec z D lam2 xk := by
      have h1 := hSmoothVec_grad_bound z D hlam2 xk
      rw [← show vecNormSq uk = vecNormSq (gradHSmoothVec z D lam2 xk) by
        rw [hu_eq, vecNormSq_neg]] at h1
      linarith [show (1 / (4 * r)) * vecNormSq uk =
        (1 / 2 : ℝ) * ((1 / (2 * r)) * vecNormSq uk) by ring]
    have hcoef_nn : (1 / (2 * sigma)) * vecNormSq uk ≤ (1 / (4 * r)) * vecNormSq uk :=
      mul_le_mul_of_nonneg_right
        ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
        (vecNormSq_nonneg uk)
    change (1 / 2 : ℝ) * hSmoothVec z D lam2 xk ≤
      hSmoothVec z D lam2 xk + lam1 * (vecL0Norm yk : ℝ) + vecInner uk (xk - yk) +
        (sigma / 2) * vecNormSq (xk - yk)
    rw [add_assoc _ (vecInner uk (xk - yk)), hcomplete]
    linarith [hg_bound, hcoef_nn, mul_nonneg hlam1 (Nat.cast_nonneg (vecL0Norm yk)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ sigma / 2)
        (vecNormSq_nonneg (xk - yk + sigma⁻¹ • uk))]
  have hL_nonneg : ∀ k : ℕ, 0 ≤ L (k + 1) := fun k =>
    le_trans (mul_nonneg (by norm_num) (hSmoothVec_nonneg z D hlam2.le _)) (hL_lower k)
  have hx_tendsto : Tendsto (fun k => vecNormSq ((w (k + 1)).2.1 - (w k).2.1)) atTop (𝓝 0) := by
    have hL_conv := tendsto_atTop_ciInf hL_anti ⟨0, Set.forall_mem_range.mpr hL_nonneg⟩
    have hL_diff : Tendsto (fun k => L (k + 1) - L (k + 2)) atTop (𝓝 0) := by
      simpa using hL_conv.sub (hL_conv.comp (tendsto_add_atTop_nat 1))
    have hscaled : Tendsto (fun k => kappa * vecNormSq ((w (k + 2)).2.1 - (w (k + 1)).2.1))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL_diff
        (fun _ => mul_nonneg hkappa.le (vecNormSq_nonneg _))
        (fun k => by linarith [hL_step (k + 1) (by omega)])
    exact (tendsto_add_atTop_iff_nat 1).mp
      (by simpa [kappa, hkappa.ne'] using hscaled.const_mul kappa⁻¹)
  have hu_tendsto : Tendsto (fun k => vecNormSq ((w (k + 1)).2.2 - (w k).2.2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [r, mul_zero] using hx_tendsto.const_mul (r ^ 2))
      (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _)
      ((eventually_ge_atTop 1).mono fun k hk =>
        admmIter_u_diff_normSq_le z D lam1 hlam2.le hpos w0 hk)
  have hy_tendsto : Tendsto (fun k => vecNormSq ((w (k + 1)).1 - (w k).1)) atTop (𝓝 0) := by
    let bound : ℕ → ℝ := fun k => 3 * vecNormSq ((w (k + 2)).2.1 - (w (k + 1)).2.1) +
      3 * (sigma⁻¹) ^ 2 * vecNormSq ((w (k + 2)).2.2 - (w (k + 1)).2.2) +
      3 * (sigma⁻¹) ^ 2 * vecNormSq ((w (k + 1)).2.2 - (w k).2.2)
    have hbound_tendsto : Tendsto bound atTop (𝓝 0) := by
      have h1 := (hx_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul 3
      have h2 := (hu_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul (3 * (sigma⁻¹) ^ 2)
      have h3 := hu_tendsto.const_mul (3 * (sigma⁻¹) ^ 2)
      simpa only [bound, Function.comp_def, Nat.add_assoc, Nat.reduceAdd, mul_zero, zero_add]
        using (h1.add h2).add h3
    refine (tendsto_add_atTop_iff_nat 1).mp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto
        (fun _ => vecNormSq_nonneg _) fun k => ?_)
    simp only [bound, vecNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      Nat.add_assoc, Nat.reduceAdd, Pi.sub_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    have hu1 : (w (k + 1)).2.2 i - (w k).2.2 i =
        sigma * ((w (k + 1)).2.1 i - (w (k + 1)).1 i) := by
      simp only [w, admmIter_succ, admmStep, admmUStep_apply]; ring
    have hu2 : (w (k + 2)).2.2 i - (w (k + 1)).2.2 i =
        sigma * ((w (k + 2)).2.1 i - (w (k + 2)).1 i) := by
      simp only [w, admmIter_succ, admmStep, admmUStep_apply]; ring
    set a := (w (k + 2)).2.1 i - (w (k + 1)).2.1 i
    set b := -sigma⁻¹ * ((w (k + 2)).2.2 i - (w (k + 1)).2.2 i)
    set c := sigma⁻¹ * ((w (k + 1)).2.2 i - (w k).2.2 i)
    have habc : (w (k + 2)).1 i - (w (k + 1)).1 i = a + b + c := by
      simp only [a, b, c]; rw [hu1, hu2]; field_simp; ring
    have hsq3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have hb2 : b ^ 2 = (sigma⁻¹) ^ 2 * ((w (k + 2)).2.2 i - (w (k + 1)).2.2 i) ^ 2 := by
      simp only [b]; ring
    have hc2 : c ^ 2 = (sigma⁻¹) ^ 2 * ((w (k + 1)).2.2 i - (w k).2.2 i) ^ 2 := by
      simp only [c]; ring
    rw [habc]; linarith
  refine ⟨?_, hx_tendsto, hu_tendsto, hy_tendsto⟩
  by_cases hm : Nonempty m
  · have huniv : (Finset.univ : Finset m).Nonempty := Finset.univ_nonempty
    set Mx : ℝ := max (vecNormSq w0.2.1) (4 * max (L 1) 0 / lam2)
    have hx_nsq : ∀ k : ℕ, vecNormSq (w k).2.1 ≤ Mx := fun k => by
      cases k with
      | zero => exact le_max_left _ _
      | succ j =>
        refine le_trans ?_ (le_max_right _ _); have h1 := hL_lower j; have h2 := hL_le_L1 j
        have h3 : (lam2 / 4) * vecNormSq (w (j + 1)).2.1 ≤
            (1 / 2 : ℝ) * hSmoothVec z D lam2 (w (j + 1)).2.1 := by
          rw [hSmoothVec_def]
          linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (vecNormSq_nonneg (z - D *ᵥ (w (j + 1)).2.1))]
        exact (le_div_iff₀' hlam2).mpr (by linarith [le_max_left (L 1) 0])
    set Bx : ℝ := Real.sqrt Mx; have hBx_nn : 0 ≤ Bx := Real.sqrt_nonneg _
    have hx_coord : ∀ (k : ℕ) (i : m), |(w k).2.1 i| ≤ Bx := fun k i => by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_trans
        (Finset.single_le_sum (fun j _ => sq_nonneg ((w k).2.1 j)) (Finset.mem_univ i)) (hx_nsq k))
    set Mmat : ℝ := Finset.univ.sup' huniv
      (fun i : m => ∑ l : m, |(Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) i l| * Bx + |(Dᵀ *ᵥ z) i|)
    set Bu : ℝ := max (Finset.univ.sup' huniv (fun i : m => |w0.2.2 i|)) Mmat
    have hu_coord : ∀ (k : ℕ) (i : m), |(w k).2.2 i| ≤ Bu := by
      intro k i
      change |(w k).2.2 i| ≤ max (Finset.univ.sup' huniv (fun i : m => |w0.2.2 i|)) Mmat
      cases k with
      | zero =>
        simp only [w, admmIter_zero]
        exact le_trans (Finset.le_sup' (fun j : m => |w0.2.2 j|) (Finset.mem_univ i))
          (le_max_left _ Mmat)
      | succ j =>
        refine le_trans ?_ (le_max_right _ Mmat)
        rw [admmIter_u_succ_eq_neg_grad z D lam1 hpos w0 j]
        simp only [gradHSmoothVec_def, Pi.neg_apply, Pi.sub_apply, abs_neg, Matrix.mulVec,
          dotProduct]
        refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
        have htri := abs_sub_le
          (∑ l : m, (Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) i l * (w (j + 1)).2.1 l) 0 ((Dᵀ *ᵥ z) i)
        rw [sub_zero, zero_sub, abs_neg] at htri
        have hsum_le : ∑ l : m, |(Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) i l * (w (j + 1)).2.1 l| ≤
            ∑ l : m, |(Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) i l| * Bx :=
          Finset.sum_le_sum fun l _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx_coord (j + 1) l) (abs_nonneg _)
        exact le_trans htri (by gcongr; exact le_trans (Finset.abs_sum_le_sum_abs _ _) hsum_le)
    set By0 : ℝ := Finset.univ.sup' huniv (fun i : m => |w0.1 i|)
    set B : ℝ := max (max Bx Bu) (max By0 (Bx + sigma⁻¹ * (2 * Bu)))
    refine ⟨B, le_trans hBx_nn (le_trans (le_max_left _ _) (le_max_left _ _)), fun k i => ?_⟩
    refine ⟨abs_le.mp ?_, abs_le.mp (le_trans (hx_coord k i) (le_trans (le_max_left _ _)
      (le_max_left _ _))), abs_le.mp (le_trans (hu_coord k i) (le_trans (le_max_right _ _)
      (le_max_left _ _)))⟩
    cases k with
    | zero =>
      exact le_trans (Finset.le_sup' (fun j : m => |w0.1 j|) (Finset.mem_univ i))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    | succ j =>
      refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      have hy_eq : (w (j + 1)).1 i =
          (w (j + 1)).2.1 i + sigma⁻¹ * ((w j).2.2 i - (w (j + 1)).2.2 i) := by
        have hu_eq : (w (j + 1)).2.2 i =
            (w j).2.2 i + sigma * ((w (j + 1)).2.1 i - (w (j + 1)).1 i) := by
          simp only [w, admmIter_succ, admmStep, admmUStep_apply]
        rw [hu_eq]; field_simp; ring
      rw [hy_eq]
      have h1 := abs_add_le ((w (j + 1)).2.1 i) (sigma⁻¹ * ((w j).2.2 i - (w (j + 1)).2.2 i))
      rw [abs_mul, abs_of_pos (inv_pos.mpr hsigma_pos)] at h1
      have h2 : |(w j).2.2 i - (w (j + 1)).2.2 i| ≤ 2 * Bu := by
        have hsub := abs_sub_le ((w j).2.2 i) 0 ((w (j + 1)).2.2 i)
        rw [sub_zero, zero_sub, abs_neg] at hsub; linarith [hu_coord j i, hu_coord (j + 1) i]
      linarith [hx_coord (j + 1) i, mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hsigma_pos).le]
  · have hemp : IsEmpty m := not_nonempty_iff.mp hm
    exact ⟨0, le_rfl, fun _ i => IsEmpty.elim hemp i⟩

/-- Erratum 6 counterexample to Lemma 3.2: when $\sigma < 2 r$, the coercivity
weight $\frac{1}{4r} - \frac{1}{2\sigma}$ in `\eqref{eq_Lk}` is negative and the ADMM iterates
need not have vanishing step differences ($\lim_{k\to\infty}\|\mathbf{y}^{k+1}-\mathbf{y}^k\|_2^2
\neq 0$). -/
theorem erratum6_step_not_tendsto_zero_when_sigma_lt_2r :
    let z : Fin 1 → ℝ := fun _ => -1; let D : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
    let r : ℝ := smoothConst D 0
    let w0 : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, fun _ => -1 / 3, fun _ => -2 / 3)
    r = 4 ∧ (1 : ℝ) < 2 * r ∧ (1 / (4 * r) - 1 / (2 * (1 : ℝ))) < 0 ∧
      ¬ Tendsto (fun k => vecNormSq ((admmIter z D (1 / 2) 0 1 w0 (k + 1)).1 -
        (admmIter z D (1 / 2) 0 1 w0 k).1)) atTop (𝓝 0) := by
  intro z D r w0
  have hr : r = 4 := by
    have hsq : frobNormSq (Dᵀ * D) = 16 := by simp [D, frobNormSq_def, Matrix.mul_apply]; norm_num
    simp only [r, smoothConst_def, hsq, add_zero]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hr, by linarith, by rw [hr]; norm_num, ?_⟩
  set w := admmIter z D (1 / 2) 0 1 w0
  have hthr : Real.sqrt (2 * (1 / 2 : ℝ) / 1) = 1 := by norm_num
  let Inv : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) → Prop := fun st =>
    st.2.2 0 = -4 * st.2.1 0 - 2 ∧ -1 / 2 ≤ st.2.1 0 ∧ st.2.1 0 ≤ -4 / 15
  have hstep_inv : ∀ st, Inv st → Inv (admmStep z D (1 / 2) 0 1 st) ∧
      ((st.2.1 0 ≤ -1 / 3 → (admmStep z D (1 / 2) 0 1 st).1 0 = 0 ∧
          (admmStep z D (1 / 2) 0 1 st).2.1 0 = (4 / 5) * st.2.1 0) ∧
       (-1 / 3 < st.2.1 0 → (admmStep z D (1 / 2) 0 1 st).1 0 < -1 ∧
          (admmStep z D (1 / 2) 0 1 st).2.1 0 < -1 / 3)) := by
    rintro ⟨y, x, u⟩ ⟨hu_eq, hlo, hhi⟩
    have hc : (x + (1 : ℝ)⁻¹ • u) 0 = -3 * x 0 - 2 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inv_one, one_mul]; linarith
    by_cases hle : x 0 ≤ -1 / 3
    · have habs : |(x + (1 : ℝ)⁻¹ • u) 0| ≤ 1 := by rw [hc, abs_le]; constructor <;> linarith
      have hst : admmStep z D (1 / 2) 0 1 (y, x, u) =
          ((fun _ => 0), (fun _ => (4 / 5) * x 0), (fun _ => -4 * ((4 / 5) * x 0) - 2)) :=
        fin1_admmStep_eq z D (1 / 2) (by norm_num) (y, x, u) 0 ((4 / 5) * x 0) _
          (by simp only [admmYStep_apply, hardThresholdVec_apply, hthr]
              exact ite_eq_left_iff.mpr fun hn => False.elim (hn habs))
          (by simp [D, z]; linarith) (by linarith)
      rw [hst]; refine ⟨⟨rfl, by linarith, by linarith⟩,
        ⟨fun _ => ⟨rfl, rfl⟩, fun hgt => False.elim (not_lt_of_ge hle hgt)⟩⟩
    · push Not at hle
      have habs : ¬ (|(x + (1 : ℝ)⁻¹ • u) 0| ≤ 1) := by
        rw [hc, abs_le]; push Not; intro _; linarith
      have hst : admmStep z D (1 / 2) 0 1 (y, x, u) =
          ((fun _ => -3 * x 0 - 2), (fun _ => (1 / 5) * (x 0 - 2)),
            (fun _ => -4 * ((1 / 5) * (x 0 - 2)) - 2)) :=
        fin1_admmStep_eq z D (1 / 2) (by norm_num) (y, x, u) (-3 * x 0 - 2) ((1 / 5) * (x 0 - 2)) _
          (by simp only [admmYStep_apply, hardThresholdVec_apply, hthr]
              rw [ite_eq_right_iff.mpr fun hp => False.elim (habs hp), hc])
          (by simp [D, z]; linarith) (by linarith)
      rw [hst]; refine ⟨⟨rfl, by linarith, by linarith⟩,
        ⟨fun hle' => False.elim (not_le_of_gt hle hle'),
         fun _ => ⟨by dsimp; linarith, by dsimp; linarith⟩⟩⟩
  have hw_inv : ∀ k : ℕ, Inv (w k) := fun k => by
    induction k with
    | zero => simp only [w, admmIter_zero, Inv, w0]; norm_num
    | succ k ih => exact (hstep_inv (w k) ih).1
  intro htend; obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  have hnot_all_le : ∃ k ≥ K, -1 / 3 < (w k).2.1 0 := by
    by_contra hall; push Not at hall
    have hgeom : ∀ n : ℕ, (w (K + n)).2.1 0 = (4 / 5 : ℝ) ^ n * (w K).2.1 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := ((hstep_inv _ (hw_inv _)).2.1 (hall _ (Nat.le_add_right K n))).2
        change (admmStep z D (1 / 2) 0 1 (w (K + n))).2.1 0 = _; rw [hstep, ih]; ring
    have hpow : Tendsto (fun n : ℕ => (4 / 5 : ℝ) ^ n * (w K).2.1 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num)
        (by norm_num)).mul_const _
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) (1 / 3) (by norm_num)
    have hN1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, ← hgeom N,
      abs_of_nonpos (by linarith [hall (K + N) (Nat.le_add_right K N)])] at hN1
    linarith [hall (K + N) (Nat.le_add_right K N)]
  obtain ⟨k, hkK, hgt⟩ := hnot_all_le
  obtain ⟨_, hx1⟩ := (hstep_inv (w k) (hw_inv k)).2.2 hgt
  have hy2 := ((hstep_inv (w (k + 1)) (hw_inv (k + 1))).2.1 hx1.le).1
  have hdist := hK (k + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vecNormSq_nonneg _), vecNormSq_def,
    Fin.sum_univ_one] at hdist
  change ((admmStep z D (1 / 2) 0 1 (w (k + 1))).1 0 -
    (admmStep z D (1 / 2) 0 1 (w k)).1 0) ^ 2 < 1 at hdist
  rw [hy2] at hdist; nlinarith

end DescentAndBoundedness

section ConvergenceTheorem

variable {p m : Type*} [Fintype p] [Fintype m]

private lemma tendsto_prev_of_step_tendsto_zero {f : ℕ → m → ℝ} {psi : ℕ → ℕ} {lim : m → ℝ}
    (hpsi : Tendsto psi atTop atTop)
    (hsucc : Tendsto (fun j => f (psi j + 1)) atTop (𝓝 lim))
    (hdiff : Tendsto (fun k => vecNormSq (f (k + 1) - f k)) atTop (𝓝 0)) :
    Tendsto (fun j => f (psi j)) atTop (𝓝 lim) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hsq : Tendsto (fun k => (f (k + 1) i - f k i) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff (fun _ => sq_nonneg _)
      (fun k => Finset.single_le_sum (fun j _ => sq_nonneg ((f (k + 1) - f k) j))
        (Finset.mem_univ i))
  have hcoord : Tendsto (fun k => f (k + 1) i - f k i) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt)
  simpa using ((tendsto_pi_nhds.mp hsucc) i).sub (hcoord.comp hpsi)

private lemma admmIter_subseq_prev_tendsto [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 sigma : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (hsigma : 2 * smoothConst D lam2 ≤ sigma) (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ))
    {yStar xStar uStar : m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop (admmIter z D lam1 lam2 sigma w0)) :
    ∃ psi : ℕ → ℕ,
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).1) atTop (𝓝 yStar) ∧
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).2.1) atTop (𝓝 xStar) ∧
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).2.2) atTop (𝓝 uStar) ∧
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j)).1) atTop (𝓝 yStar) ∧
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j)).2.1) atTop (𝓝 xStar) ∧
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2) atTop (𝓝 uStar) := by
  obtain ⟨_, hx_diff, hu_diff, hy_diff⟩ :=
    admmIter_bounded_and_step_tendsto_zero z D hlam1 hlam2 hsigma w0
  obtain ⟨phi, hphi_mono, hphi_tend⟩ := subseq_tendsto_of_neBot hcluster
  let psi : ℕ → ℕ := fun j => phi (j + 1) - 1
  have hpsi : Tendsto psi atTop atTop := tendsto_atTop_atTop_of_monotone (fun a b hab => by
      have h1 : phi (a + 1) ≤ phi (b + 1) := hphi_mono.monotone (Nat.add_le_add_right hab 1)
      dsimp only [psi]; omega)
    (fun b => ⟨b, by
      have h1 : b + 1 ≤ phi (b + 1) := hphi_mono.id_le (b + 1); dsimp only [psi]; omega⟩)
  have hsucc_idx : ∀ j : ℕ, psi j + 1 = phi (j + 1) := fun j => by
    have h1 : 1 ≤ phi 1 := hphi_mono.id_le 1
    have h2 : phi 1 ≤ phi (j + 1) := hphi_mono.monotone (Nat.succ_le_succ (Nat.zero_le j))
    dsimp only [psi]; omega
  have hsucc : Tendsto (fun j => admmIter z D lam1 lam2 sigma w0 (psi j + 1))
      atTop (𝓝 (yStar, xStar, uStar)) := by
    simp only [hsucc_idx]; exact hphi_tend.comp (tendsto_add_atTop_nat 1)
  have hy1 := (continuous_fst.tendsto _).comp hsucc
  have hx1 := (continuous_fst.comp continuous_snd).tendsto _ |>.comp hsucc
  have hu1 := (continuous_snd.comp continuous_snd).tendsto _ |>.comp hsucc
  exact ⟨psi, hy1, hx1, hu1,
    tendsto_prev_of_step_tendsto_zero (f := fun k => (admmIter z D lam1 lam2 sigma w0 k).1)
      hpsi hy1 hy_diff,
    tendsto_prev_of_step_tendsto_zero (f := fun k => (admmIter z D lam1 lam2 sigma w0 k).2.1)
      hpsi hx1 hx_diff,
    tendsto_prev_of_step_tendsto_zero (f := fun k => (admmIter z D lam1 lam2 sigma w0 k).2.2)
      hpsi hu1 hu_diff⟩

private lemma admmIter_clusterPt_primal_grad [DecidableEq m]
    (z : p → ℝ) (D : Matrix p m ℝ) {lam1 lam2 sigma : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) (hsigma : 2 * smoothConst D lam2 ≤ sigma)
    (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) {yStar xStar uStar : m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop (admmIter z D lam1 lam2 sigma w0)) :
    yStar = xStar ∧ gradHSmoothVec z D lam2 xStar + uStar = 0 := by
  have hr : 0 < smoothConst D lam2 := by
    rw [smoothConst_def]; linarith [Real.sqrt_nonneg (frobNormSq (Dᵀ * D))]
  have hsigma_pos : 0 < sigma := by linarith
  have hpos : 0 < lam2 + sigma := by linarith
  obtain ⟨psi, hy_succ_tend, hx_succ_tend, hu_succ_tend, _, _, hu_prev_tend⟩ :=
    admmIter_subseq_prev_tendsto z D hlam1 hlam2 hsigma w0 hcluster
  refine ⟨?_, ?_⟩
  · ext i; have hlim1 := (tendsto_pi_nhds.mp hu_succ_tend) i
    have hlim2 := ((tendsto_pi_nhds.mp hu_prev_tend) i).add
      ((((tendsto_pi_nhds.mp hx_succ_tend) i).sub ((tendsto_pi_nhds.mp hy_succ_tend) i)).const_mul
        sigma)
    have hsub0 : xStar i - yStar i = 0 :=
      (mul_eq_zero.mp (by linarith [tendsto_nhds_unique hlim1 hlim2] :
        sigma * (xStar i - yStar i) = 0)).resolve_left hsigma_pos.ne'
    linarith
  · have hcont : Continuous (gradHSmoothVec z D lam2) := Continuous.sub
      (continuous_pi fun i => by simp only [Matrix.mulVec, dotProduct]; fun_prop) continuous_const
    have h1 : Tendsto
        (fun j => gradHSmoothVec z D lam2 (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).2.1)
        atTop (𝓝 (gradHSmoothVec z D lam2 xStar)) := (hcont.tendsto xStar).comp hx_succ_tend
    have heq_seq : (fun j => gradHSmoothVec z D lam2
        (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).2.1) =
        fun j => -(admmIter z D lam1 lam2 sigma w0 (psi j + 1)).2.2 := funext fun j => by
      rw [admmIter_u_succ_eq_neg_grad z D lam1 hpos w0 (psi j), neg_neg]
    rw [heq_seq] at h1
    ext i; have hi := congr_fun (tendsto_nhds_unique h1 hu_succ_tend.neg) i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith

private lemma admmIter_clusterPt_y_cases [DecidableEq m]
    (z : p → ℝ) (D : Matrix p m ℝ) {lam1 lam2 sigma : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) (hsigma : 2 * smoothConst D lam2 ≤ sigma)
    (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) {yStar xStar uStar : m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop (admmIter z D lam1 lam2 sigma w0))
    (i : m) :
    (|(xStar + sigma⁻¹ • uStar) i| < Real.sqrt (2 * lam1 / sigma) → yStar i = 0) ∧
    (Real.sqrt (2 * lam1 / sigma) < |(xStar + sigma⁻¹ • uStar) i| →
      yStar i = (xStar + sigma⁻¹ • uStar) i) ∧
    (yStar i = 0 ∨ yStar i = (xStar + sigma⁻¹ • uStar) i) := by
  obtain ⟨psi, hy_succ_tend, _, _, _, hx_prev, hu_prev⟩ :=
    admmIter_subseq_prev_tendsto z D hlam1 hlam2 hsigma w0 hcluster
  have hy_tend := (tendsto_pi_nhds.mp hy_succ_tend) i
  set t := Real.sqrt (2 * lam1 / sigma); set cStar := xStar + sigma⁻¹ • uStar
  have hc_tend : Tendsto (fun j => ((admmIter z D lam1 lam2 sigma w0 (psi j)).2.1 +
      sigma⁻¹ • (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2) i) atTop (𝓝 (cStar i)) := by
    simpa [cStar] using ((tendsto_pi_nhds.mp hx_prev) i).add
      (((tendsto_pi_nhds.mp hu_prev) i).const_mul sigma⁻¹)
  refine ⟨fun hlt => ?_, fun hgt => ?_, ?_⟩
  · have hev : ∀ᶠ j in atTop, |(admmIter z D lam1 lam2 sigma w0 (psi j)).2.1 i +
        sigma⁻¹ * (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2 i| ≤ t :=
      (hc_tend.abs.eventually (Iio_mem_nhds hlt)).mono fun _ hj => le_of_lt hj
    have hev0 : ∀ᶠ j in atTop, (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).1 i = 0 :=
      hev.mono fun j hj => by
        rw [admmIter_succ]; simp only [admmStep, admmYStep_apply, hardThresholdVec_apply]
        exact ite_eq_left_iff.mpr fun hn => False.elim (hn hj)
    exact tendsto_nhds_unique hy_tend (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
  · have hev : ∀ᶠ j in atTop, t < |(admmIter z D lam1 lam2 sigma w0 (psi j)).2.1 i +
        sigma⁻¹ * (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2 i| :=
      hc_tend.abs.eventually (Ioi_mem_nhds hgt)
    have hevc : ∀ᶠ j in atTop, (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).1 i =
        ((admmIter z D lam1 lam2 sigma w0 (psi j)).2.1 +
          sigma⁻¹ • (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2) i :=
      hev.mono fun j hj => by
        rw [admmIter_succ]; simp only [admmStep, admmYStep_apply, hardThresholdVec_apply]
        exact ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hj)
    exact tendsto_nhds_unique hy_tend (hc_tend.congr' (hevc.mono fun _ h => h.symm))
  · by_contra hneither; push Not at hneither; rcases hneither with ⟨hne0, hnec⟩
    set eps := min |yStar i| |yStar i - cStar i| / 2
    have heps : 0 < eps := by
      have h1 := abs_pos.mpr hne0; have h2 := abs_pos.mpr (sub_ne_zero.mpr hnec); positivity
    obtain ⟨J1, hJ1⟩ := (Metric.tendsto_atTop.mp hy_tend) eps heps
    obtain ⟨J2, hJ2⟩ := (Metric.tendsto_atTop.mp hc_tend) eps heps
    set J := max J1 J2; have hyJ := hJ1 J (le_max_left _ _); have hcJ := hJ2 J (le_max_right _ _)
    rw [Real.dist_eq] at hyJ hcJ
    have heps1 : eps < |yStar i| := by
      have h1 := abs_pos.mpr hne0; have h2 := min_le_left |yStar i| |yStar i - cStar i|
      dsimp only [eps]; linarith
    have heps2 : 2 * eps ≤ |yStar i - cStar i| := by
      have h2 := min_le_right |yStar i| |yStar i - cStar i|; dsimp only [eps]; linarith
    have hchoice : (admmIter z D lam1 lam2 sigma w0 (psi J + 1)).1 i = 0 ∨
        (admmIter z D lam1 lam2 sigma w0 (psi J + 1)).1 i =
          ((admmIter z D lam1 lam2 sigma w0 (psi J)).2.1 +
            sigma⁻¹ • (admmIter z D lam1 lam2 sigma w0 (psi J)).2.2) i := by
      rw [admmIter_succ]; simp only [admmStep, admmYStep_apply, hardThresholdVec_apply]
      split_ifs <;> simp
    rcases hchoice with h0 | hcJ_eq
    · rw [h0, zero_sub, abs_neg] at hyJ; linarith
    · rw [hcJ_eq, abs_sub_comm] at hyJ
      linarith [abs_sub_le (yStar i) (((admmIter z D lam1 lam2 sigma w0 (psi J)).2.1 +
        sigma⁻¹ • (admmIter z D lam1 lam2 sigma w0 (psi J)).2.2) i) (cStar i)]

/-- Theorem 3.1: for $\lambda_1 \ge 0$, $\lambda_2 > 0$, and $\sigma \ge 2 r$,
every accumulation point $(\mathbf{y}^*, \mathbf{x}^*, \mathbf{u}^*)$ of Algorithm 1 is primal
feasible ($\mathbf{y}^* = \mathbf{x}^*$), a KKT point of `\eqref{OENSC1}`, a P-stationary point
for every $0 < \alpha < \sigma^{-1}$ (and at $\alpha = \sigma^{-1}$ when $\lambda_1 = 0$ or no
coordinate sits at the hard-threshold tie), and a strict local minimizer. -/
theorem admmIter_clusterPt_isKKT_isPStationary_isStrictLocalMin [DecidableEq m]
    (z : p → ℝ) (D : Matrix p m ℝ) {lam1 lam2 sigma : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) (hsigma : 2 * smoothConst D lam2 ≤ sigma)
    (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) {yStar xStar uStar : m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop (admmIter z D lam1 lam2 sigma w0)) :
    yStar = xStar ∧
    IsKKTPoint (colMat z) D lam1 lam2 (colMat yStar) (colMat xStar) (colMat uStar) ∧
    (∀ alpha : ℝ, 0 < alpha → alpha < sigma⁻¹ →
      IsPStationary (colMat z) D lam1 lam2 alpha (colMat yStar) (colMat xStar) (colMat uStar)) ∧
    ((lam1 = 0 ∨ ∀ i : m, |(xStar + sigma⁻¹ • uStar) i| ≠ Real.sqrt (2 * lam1 / sigma)) →
      IsPStationary (colMat z) D lam1 lam2 sigma⁻¹
        (colMat yStar) (colMat xStar) (colMat uStar)) ∧
    (∃ delta > 0, ∀ X : Matrix m Unit ℝ,
      (∀ i j, |X i j - colMat xStar i j| < delta) → 0 < frobNormSq (X - colMat xStar) →
      oenscSplitObj (colMat z) D lam1 lam2 (colMat yStar) (colMat xStar) <
        oenscSplitObj (colMat z) D lam1 lam2 X X) := by
  have hr : 0 < smoothConst D lam2 := by
    rw [smoothConst_def]; linarith [Real.sqrt_nonneg (frobNormSq (Dᵀ * D))]
  have hsigma_pos : 0 < sigma := by linarith
  obtain ⟨hyx, hgrad_vec⟩ := admmIter_clusterPt_primal_grad z D hlam1 hlam2 hsigma w0 hcluster
  have hcoord_cases := admmIter_clusterPt_y_cases z D hlam1 hlam2 hsigma w0 hcluster
  set t := Real.sqrt (2 * lam1 / sigma); set cStar := xStar + sigma⁻¹ • uStar
  have hu_supp : ∀ i : m, yStar i ≠ 0 → uStar i = 0 := fun i hyi => by
    rcases (hcoord_cases i).2.2 with h0 | hc_eq
    · exact False.elim (hyi h0)
    · have hyx_i : yStar i = xStar i := congr_fun hyx i
      simp only [cStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc_eq
      exact (mul_eq_zero.mp (by linarith : sigma⁻¹ * uStar i = 0)).resolve_left
        (inv_ne_zero hsigma_pos.ne')
  have hKKT : IsKKTPoint (colMat z) D lam1 lam2 (colMat yStar) (colMat xStar) (colMat uStar) := by
    have hgrad_mat : gradHSmooth (colMat z) D lam2 (colMat xStar) + colMat uStar = 0 := by
      rw [← colMat_gradHSmoothVec, ← colMat_add, hgrad_vec]; ext i j; cases j; rfl
    have hyx_mat : colMat yStar = colMat xStar := by rw [hyx]
    by_cases hlam1_0 : lam1 = 0
    · rw [isKKTPoint_iff]
      have hu0 : uStar = 0 := by
        ext i; have ht0 : t = 0 := by simp [t, hlam1_0]
        by_cases hy0 : yStar i = 0
        · by_contra hu_ne
          have hci : cStar i ≠ 0 := by
            simp only [cStar, ← congr_fun hyx i, hy0, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              zero_add, ne_eq, mul_eq_zero, inv_eq_zero, hsigma_pos.ne', false_or]
            exact hu_ne
          have h1 := (hcoord_cases i).2.1 (by rw [ht0]; exact abs_pos.mpr hci)
          rw [hy0] at h1; exact hci h1.symm
        · exact hu_supp i hy0
      refine ⟨⟨0, (inL0Subdiff_iff _ _).mpr fun _ _ _ => rfl, ?_⟩, hgrad_mat, hyx_mat⟩
      ext i j; cases j; simp [hu0, hlam1_0]
    · rw [isKKTPoint_iff_inL0Subdiff (colMat z) D hlam1_0, inL0Subdiff_iff]
      refine ⟨fun i j hyij => ?_, hgrad_mat, hyx_mat⟩
      cases j; simp only [colMat_apply] at hyij ⊢; exact hu_supp i hyij
  have hP_lt : ∀ alpha : ℝ, 0 < alpha → alpha < sigma⁻¹ →
      IsPStationary (colMat z) D lam1 lam2 alpha (colMat yStar) (colMat xStar) (colMat uStar) := by
    intro alpha halpha halpha_lt
    rw [← isPStationaryVec_iff_isPStationary z D (mul_nonneg halpha.le hlam1)]
    refine ⟨?_, hgrad_vec, hyx⟩
    ext i; simp only [hardThresholdVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hy0 : yStar i = 0
    · have hcle : |cStar i| ≤ t := by
        by_contra hgt; push Not at hgt
        have h1 := (hcoord_cases i).2.1 hgt; rw [hy0] at h1
        exact (abs_pos.mp (lt_of_le_of_lt (Real.sqrt_nonneg _) hgt)) h1.symm
      have hcsq : (sigma⁻¹ * uStar i) ^ 2 ≤ 2 * lam1 / sigma := by
        have hci : cStar i = sigma⁻¹ * uStar i := by simp [cStar, ← congr_fun hyx i, hy0]
        rw [← hci]; have hsq : |cStar i| ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcle 2
        rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
      have hale : |yStar i + alpha * uStar i| ≤ Real.sqrt (2 * alpha * lam1) := by
        rw [hy0, zero_add]
        have hasig : alpha * sigma ≤ 1 := by
          have h1 := mul_lt_mul_of_pos_right halpha_lt hsigma_pos
          rw [inv_mul_cancel₀ hsigma_pos.ne'] at h1; exact h1.le
        have hu_sq : (uStar i) ^ 2 ≤ 2 * lam1 * sigma := by
          have h1 : (sigma⁻¹) ^ 2 * (uStar i) ^ 2 ≤ 2 * lam1 / sigma := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg sigma)
          rw [show sigma ^ 2 * ((sigma⁻¹) ^ 2 * (uStar i) ^ 2) = (uStar i) ^ 2 by field_simp,
            show sigma ^ 2 * (2 * lam1 / sigma) = 2 * lam1 * sigma by field_simp] at h2
          exact h2
        have hsq : (alpha * uStar i) ^ 2 ≤ 2 * alpha * lam1 := by
          nlinarith [mul_le_mul_of_nonneg_left hu_sq (sq_nonneg alpha),
            mul_le_mul_of_nonneg_right hasig (by positivity : (0 : ℝ) ≤ 2 * alpha * lam1),
            show alpha ^ 2 * (2 * lam1 * sigma) = (alpha * sigma) * (2 * alpha * lam1) by ring]
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hale), hy0]
    · have hu0 : uStar i = 0 := hu_supp i hy0
      have hcge : t ≤ |cStar i| := by
        by_contra hlt; push Not at hlt; exact hy0 ((hcoord_cases i).1 hlt)
      have hgt_alpha : Real.sqrt (2 * alpha * lam1) < |yStar i + alpha * uStar i| := by
        have hci : cStar i = yStar i := by simp [cStar, ← congr_fun hyx i, hu0]
        rw [hu0, mul_zero, add_zero, ← hci]
        by_cases hlam1_0 : lam1 = 0
        · simp [hlam1_0, hci, abs_pos.mpr hy0]
        · have hlam1_pos : 0 < lam1 := lt_of_le_of_ne hlam1 (Ne.symm hlam1_0)
          refine lt_of_lt_of_le (Real.sqrt_lt_sqrt (by positivity) ?_) hcge
          rw [div_eq_mul_inv, show 2 * alpha * lam1 = (2 * lam1) * alpha by ring]
          exact mul_lt_mul_of_pos_left halpha_lt (by positivity)
      rw [ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hgt_alpha),
        hu0, mul_zero, add_zero]
  have hP_eq :
      (lam1 = 0 ∨ ∀ i : m, |(xStar + sigma⁻¹ • uStar) i| ≠ Real.sqrt (2 * lam1 / sigma)) →
      IsPStationary (colMat z) D lam1 lam2 sigma⁻¹
        (colMat yStar) (colMat xStar) (colMat uStar) := by
    intro hcond
    rw [← isPStationaryVec_iff_isPStationary z D
      (mul_nonneg (inv_nonneg.mpr hsigma_pos.le) hlam1)]
    refine ⟨?_, hgrad_vec, hyx⟩; ext i
    rw [show Real.sqrt (2 * sigma⁻¹ * lam1) = t by simp only [t, div_eq_mul_inv]; ring_nf,
      show yStar + sigma⁻¹ • uStar = cStar by rw [hyx]]
    rcases hcond with hlam1_0 | hnotie
    · have ht0 : t = 0 := by simp [t, hlam1_0]
      simp only [hardThresholdVec_apply, ht0]
      by_cases hci : cStar i = 0
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (by simp [hci]))]
        rcases (hcoord_cases i).2.2 with h0 | hc; exacts [h0, hc.trans hci]
      · have hgt0 : 0 < |cStar i| := abs_pos.mpr hci
        rw [ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hgt0)]
        exact (hcoord_cases i).2.1 (by rw [ht0]; exact hgt0)
    · simp only [hardThresholdVec_apply]
      rcases lt_or_gt_of_ne (hnotie i) with hlt | hgt
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hlt.le)]; exact (hcoord_cases i).1 hlt
      · rw [ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hgt)]
        exact (hcoord_cases i).2.1 hgt
  exact ⟨hyx, hKKT, hP_lt, hP_eq, isPStationary_isStrictLocalMin_of_pos_lam2 (colMat z) D
    (inv_pos.mpr (by positivity)) hlam1 hlam2 (hP_lt (2 * sigma)⁻¹
      (inv_pos.mpr (by positivity)) (inv_strictAnti₀ hsigma_pos (by linarith)))⟩

end ConvergenceTheorem

section OnlineAlgorithms
/-- Convert a tuple of `m` atoms in `ℝ^p` into a dictionary matrix `Matrix (Fin p) (Fin m) ℝ`. -/
@[expose] def atomsToDict {p m : ℕ} (atoms : Fin m → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin m) ℝ := Matrix.of fun r l => atoms l r
/-- Entrywise evaluation of `atomsToDict`. -/
@[simp] theorem atomsToDict_apply {p m : ℕ} (atoms : Fin m → EuclideanSpace ℝ (Fin p))
    (r : Fin p) (l : Fin m) : atomsToDict atoms r l = atoms l r := rfl
/-- Convert a dictionary matrix `Matrix (Fin p) (Fin m) ℝ` into a tuple of `m` atoms in `ℝ^p`. -/
@[expose] def dictToAtoms {p m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) :
    Fin m → EuclideanSpace ℝ (Fin p) := fun l => WithLp.toLp 2 (fun r => D r l)
/-- Entrywise evaluation of `dictToAtoms`. -/
@[simp] theorem dictToAtoms_apply {p m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) (l : Fin m) :
    dictToAtoms D l = WithLp.toLp 2 (fun r => D r l) := rfl
/-- `dictToAtoms` is left-inverse to `atomsToDict`. -/
@[simp] theorem dictToAtoms_atomsToDict {p m : ℕ} (atoms : Fin m → EuclideanSpace ℝ (Fin p)) :
    dictToAtoms (atomsToDict atoms) = atoms := by ext l r; rfl
/-- `atomsToDict` is left-inverse to `dictToAtoms`. -/
@[simp] theorem atomsToDict_dictToAtoms {p m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) :
    atomsToDict (dictToAtoms D) = D := by ext r l; rfl
/-- Outlier predicate in Algorithm 3: $\min_l \|\mathbf{z} - \mathbf{d}_l\|_2^2 \ge
\delta^2$, i.e., every atom of `D` has squared Euclidean distance at least $\delta^2$ from `z`. -/
def IsOutlierAtom {p m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) (delta : ℝ) (z : Fin p → ℝ) : Prop :=
  ∀ l : Fin m, delta ^ 2 ≤ ∑ r : Fin p, (z r - D r l) ^ 2
/-- Equivalence characterization for `IsOutlierAtom`. -/
theorem isOutlierAtom_iff {p m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) (delta : ℝ) (z : Fin p → ℝ) :
    IsOutlierAtom D delta z ↔ ∀ l : Fin m, delta ^ 2 ≤ ∑ r : Fin p, (z r - D r l) ^ 2 := Iff.rfl
/-- Algorithm 4 (`\label{alg4}`, OENSC with initial support points): initializes the dictionary
via `k_init` iterations of Algorithm 2 (`ccpSupportIter`) and runs Algorithm 1 (`admmIter`) on
each incoming stream sample `t`. -/
noncomputable def oenscStaticRun {p m n₀ : ℕ} (Z_init : Fin n₀ → EuclideanSpace ℝ (Fin p))
    (D_init : Fin m → EuclideanSpace ℝ (Fin p)) (k_init : ℕ) (lam1 lam2 sigma : ℝ)
    (zStream : ℕ → Fin p → ℝ) (wInit : ℕ → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ))
    (t k : ℕ) : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) :=
  admmIter (zStream t) (atomsToDict (ccpSupportIter Z_init D_init k_init))
    lam1 lam2 sigma (wInit t) k
/-- Initial state `(D, count, Zhat) = (D₀, 0, D₀)` of Algorithm 3. -/
@[expose] def oenscDynamicInit {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ) :
    Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)) :=
  (D₀, 0, List.ofFn (dictToAtoms D₀))
/-- Single dictionary-and-buffer update step in Algorithm 3 (`\label{alg3}`, OENSC-S). -/
noncomputable def oenscDynamicStep {p m : ℕ} (delta : ℝ) (mm k_ccp : ℕ)
    (st : Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)))
    (z : Fin p → ℝ) : Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)) :=
  let D := st.1; let count := st.2.1; let Zhat := st.2.2
  @ite _ (IsOutlierAtom D delta z) (Classical.propDecidable _)
    (let count' := count + 1; let Zhat' := Zhat ++ [WithLp.toLp 2 z]
     if count' % mm = 0 then
       let D' := atomsToDict
         (ccpSupportIter (fun idx : Fin Zhat'.length => Zhat'[idx]) (dictToAtoms D) k_ccp)
       (D', 0, List.ofFn (dictToAtoms D'))
     else (D, count', Zhat'))
    (D, count, Zhat)
/-- When `z` is not an outlier relative to `st.1`, `oenscDynamicStep` leaves the state unchanged. -/
theorem oenscDynamicStep_nonOutlier {p m : ℕ} (delta : ℝ) (mm k_ccp : ℕ)
    (st : Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)))
    {z : Fin p → ℝ} (hnot : ¬ IsOutlierAtom st.1 delta z) :
    oenscDynamicStep delta mm k_ccp st z = st := by
  classical
  rcases st with ⟨D, count, Zhat⟩; simp only [oenscDynamicStep]
  exact ite_eq_right_iff.mpr fun hp => False.elim (hnot hp)
/-- When `z` is an outlier and `(st.2.1 + 1) % mm ≠ 0`, `oenscDynamicStep` increments `count`
and appends `z` to `Zhat` without updating `D`. -/
theorem oenscDynamicStep_outlier_no_reset {p m : ℕ} (delta : ℝ) (mm k_ccp : ℕ)
    (st : Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)))
    {z : Fin p → ℝ} (hout : IsOutlierAtom st.1 delta z) (hmod : (st.2.1 + 1) % mm ≠ 0) :
    oenscDynamicStep delta mm k_ccp st z = (st.1, st.2.1 + 1, st.2.2 ++ [WithLp.toLp 2 z]) := by
  classical
  rcases st with ⟨D, count, Zhat⟩; simp only [oenscDynamicStep]
  rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hout),
    ite_eq_right_iff.mpr fun hp => False.elim (hmod hp)]
/-- When `z` is an outlier and `(st.2.1 + 1) % mm = 0`, `oenscDynamicStep` updates `D` via
Algorithm 2 (`ccpSupportIter`) on `Zhat ++ [z]` and resets `count = 0` and `Zhat = D'`. -/
theorem oenscDynamicStep_outlier_reset {p m : ℕ} (delta : ℝ) (mm k_ccp : ℕ)
    (st : Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)))
    {z : Fin p → ℝ} (hout : IsOutlierAtom st.1 delta z) (hmod : (st.2.1 + 1) % mm = 0) :
    let Zhat' := st.2.2 ++ [WithLp.toLp 2 z]
    let D' := atomsToDict
      (ccpSupportIter (fun idx : Fin Zhat'.length => Zhat'[idx]) (dictToAtoms st.1) k_ccp)
    oenscDynamicStep delta mm k_ccp st z = (D', 0, List.ofFn (dictToAtoms D')) := by
  classical
  rcases st with ⟨D, count, Zhat⟩; simp only [oenscDynamicStep]
  rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hout),
    ite_eq_left_iff.mpr fun hn => False.elim (hn hmod)]
/-- Sequence of `(D_t, count_t, Zhat_t)` states generated by Algorithm 3. -/
@[expose] noncomputable def oenscDynamicStates {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (zStream : ℕ → Fin p → ℝ) :
    ℕ → Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p))
  | 0 => oenscDynamicInit D₀
  | t + 1 => oenscDynamicStep delta mm k_ccp (oenscDynamicStates D₀ delta mm k_ccp zStream t)
      (zStream t)
/-- Zero-step evaluation of `oenscDynamicStates`. -/
@[simp] theorem oenscDynamicStates_zero {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (zStream : ℕ → Fin p → ℝ) :
    oenscDynamicStates D₀ delta mm k_ccp zStream 0 = oenscDynamicInit D₀ := rfl
/-- Successor evaluation of `oenscDynamicStates`. -/
@[simp] theorem oenscDynamicStates_succ {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (zStream : ℕ → Fin p → ℝ) (t : ℕ) :
    oenscDynamicStates D₀ delta mm k_ccp zStream (t + 1) =
      oenscDynamicStep delta mm k_ccp (oenscDynamicStates D₀ delta mm k_ccp zStream t)
        (zStream t) := rfl
/-- Dictionary active at stream sample `t` in Algorithm 3. -/
noncomputable def oenscDynamicDict {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (zStream : ℕ → Fin p → ℝ) (t : ℕ) : Matrix (Fin p) (Fin m) ℝ :=
  (oenscDynamicStates D₀ delta mm k_ccp zStream (t + 1)).1
/-- Algorithm 3 (`\label{alg3}`, OENSC-S): inner ADMM iterates for stream sample `t` using the
selectively updated dictionary `oenscDynamicDict D₀ delta mm k_ccp zStream t`. -/
noncomputable def oenscDynamicRun {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (lam1 lam2 sigma : ℝ) (zStream : ℕ → Fin p → ℝ)
    (wInit : ℕ → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) (t k : ℕ) :
    (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) :=
  admmIter (zStream t) (oenscDynamicDict D₀ delta mm k_ccp zStream t) lam1 lam2 sigma (wInit t) k
/-- State invariants of Algorithm 3: at every time step $t$, the buffer
$\hat{Z}_t$ has length $m + \mathrm{count}_t$, and whenever $mm > 0$, $\mathrm{count}_t < mm$. -/
theorem oenscDynamic_invariant {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (zStream : ℕ → Fin p → ℝ) (t : ℕ) :
    let st := oenscDynamicStates D₀ delta mm k_ccp zStream t
    st.2.2.length = m + st.2.1 ∧ (0 < mm → st.2.1 < mm) := by
  induction t with
  | zero => simp [oenscDynamicInit]
  | succ t ih =>
    rcases ih with ⟨hlen, hcnt⟩; set st := oenscDynamicStates D₀ delta mm k_ccp zStream t
    rw [oenscDynamicStates_succ]
    by_cases hout : IsOutlierAtom st.1 delta (zStream t)
    · by_cases hmod : (st.2.1 + 1) % mm = 0
      · have hreset := oenscDynamicStep_outlier_reset delta mm k_ccp st hout hmod
        dsimp only at hreset; rw [hreset]; simp
      · rw [oenscDynamicStep_outlier_no_reset delta mm k_ccp st hout hmod]
        simp only [List.length_append, List.length_singleton]
        refine ⟨by omega, fun hmm => ?_⟩
        have hlt := hcnt hmm
        refine lt_of_le_of_ne (by omega) fun heq => hmod ?_
        rw [heq, Nat.mod_self]
    · rw [oenscDynamicStep_nonOutlier delta mm k_ccp st hout]; exact ⟨hlen, hcnt⟩
/-- Convergence of Algorithm 4 (`\label{alg4}`, OENSC with initial support points): for every
stream sample $t$, if $\lambda_1 \ge 0$, $\lambda_2 > 0$, and $\sigma \ge 2 r(D_0)$, every
accumulation point of the inner Algorithm 1 iterates is a KKT point, P-stationary point, and
strict local minimizer of the sample problem. -/
theorem oenscStaticRun_sample_convergence {p m n₀ : ℕ}
    (Z_init : Fin n₀ → EuclideanSpace ℝ (Fin p)) (D_init : Fin m → EuclideanSpace ℝ (Fin p))
    (k_init : ℕ) {lam1 lam2 sigma : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (hsigma : 2 * smoothConst (atomsToDict (ccpSupportIter Z_init D_init k_init)) lam2 ≤ sigma)
    (zStream : ℕ → Fin p → ℝ) (wInit : ℕ → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) (t : ℕ)
    {yStar xStar uStar : Fin m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop
      (oenscStaticRun Z_init D_init k_init lam1 lam2 sigma zStream wInit t)) :
    let D₀ := atomsToDict (ccpSupportIter Z_init D_init k_init)
    yStar = xStar ∧
    IsKKTPoint (colMat (zStream t)) D₀ lam1 lam2 (colMat yStar) (colMat xStar) (colMat uStar) ∧
    (∀ alpha : ℝ, 0 < alpha → alpha < sigma⁻¹ →
      IsPStationary (colMat (zStream t)) D₀ lam1 lam2 alpha
        (colMat yStar) (colMat xStar) (colMat uStar)) ∧
    (∃ delta > 0, ∀ X : Matrix (Fin m) Unit ℝ,
      (∀ i j, |X i j - colMat xStar i j| < delta) → 0 < frobNormSq (X - colMat xStar) →
      oenscSplitObj (colMat (zStream t)) D₀ lam1 lam2 (colMat yStar) (colMat xStar) <
        oenscSplitObj (colMat (zStream t)) D₀ lam1 lam2 X X) := by
  intro D₀; have h := admmIter_clusterPt_isKKT_isPStationary_isStrictLocalMin
    (zStream t) D₀ hlam1 hlam2 hsigma (wInit t) hcluster
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
/-- Convergence of Algorithm 3 (`\label{alg3}`, OENSC-S with selective dictionary updates): for
every stream sample $t$, if $\lambda_1 \ge 0$, $\lambda_2 > 0$, and $\sigma \ge 2 r(D_{t+1})$,
every accumulation point of the inner Algorithm 1 iterates is a KKT point, P-stationary point, and
strict local minimizer of the sample problem with active dictionary $D_{t+1}$. -/
theorem oenscDynamicRun_sample_convergence {p m : ℕ}
    (D₀ : Matrix (Fin p) (Fin m) ℝ) (delta : ℝ) (mm k_ccp : ℕ)
    {lam1 lam2 sigma : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (zStream : ℕ → Fin p → ℝ) (wInit : ℕ → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) (t : ℕ)
    (hsigma : 2 * smoothConst (oenscDynamicDict D₀ delta mm k_ccp zStream t) lam2 ≤ sigma)
    {yStar xStar uStar : Fin m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop
      (oenscDynamicRun D₀ delta mm k_ccp lam1 lam2 sigma zStream wInit t)) :
    let Dt := oenscDynamicDict D₀ delta mm k_ccp zStream t
    yStar = xStar ∧
    IsKKTPoint (colMat (zStream t)) Dt lam1 lam2 (colMat yStar) (colMat xStar) (colMat uStar) ∧
    (∀ alpha : ℝ, 0 < alpha → alpha < sigma⁻¹ →
      IsPStationary (colMat (zStream t)) Dt lam1 lam2 alpha
        (colMat yStar) (colMat xStar) (colMat uStar)) ∧
    (∃ eps > 0, ∀ X : Matrix (Fin m) Unit ℝ,
      (∀ i j, |X i j - colMat xStar i j| < eps) → 0 < frobNormSq (X - colMat xStar) →
      oenscSplitObj (colMat (zStream t)) Dt lam1 lam2 (colMat yStar) (colMat xStar) <
        oenscSplitObj (colMat (zStream t)) Dt lam1 lam2 X X) := by
  intro Dt; have h := admmIter_clusterPt_isKKT_isPStationary_isStrictLocalMin
    (zStream t) Dt hlam1 hlam2 hsigma (wInit t) hcluster
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
end OnlineAlgorithms
end Papers.arxiv_2412_07335
end
