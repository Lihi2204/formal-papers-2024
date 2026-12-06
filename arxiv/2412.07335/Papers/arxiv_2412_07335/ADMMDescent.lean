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
import Mathlib.Tactic

/-!
# Online ADMM Subproblems and Augmented Lagrangian Descent

Formalizes Section 3.1 (Eqs. (10)–(18), Algorithm 1, and Lemma 3.1) and Appendix A.5 of Qu, Kong,
Kong, and Jiang (`arXiv:2412.07335`):
- Separable vector problem and augmented Lagrangian:
  `vecInner`, `vecNormSq`, `colMat`/`uncolMat`, `hSmoothVec`, `vecObj`, `gradHSmoothVec`,
  `IsPStationaryVec`, `oenscVecStreamObj`, `augLagrangianVec`, `augLagrangianStream`.
- Closed-form ADMM updates (Eqs. (12)–(18), Algorithm 1):
  `admmYStep` (`admmYStep_isMin`), `admmXStep` (`admmXMat_posDef`, `admmXStep_isMin`),
  `admmUStep`, `admmStep`, `admmIter`, and Eq. (26) (`admmIter_u_succ_eq_neg_grad`).
- Repaired Lemma 3.1 (`admmIter_augLagrangian_descent`, retaining
  $\gamma = \lambda_{\min}(D^\top D)$ and spectral norm $r = \|D^\top D\|_2 + \lambda_2$) and
  boundary counterexamples (`erratum5_nonincreasing_fails_at_k0_or_small_sigma`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_07335

open scoped BigOperators Matrix
open Filter Topology

section VectorBridge
variable {p m n : Type*}
/-- Embed a vector `v : m → ℝ` as a single-column matrix `Matrix m Unit ℝ`. -/
@[expose, nolint defsWithUnderscore]
def colMat (v : m → ℝ) : Matrix m Unit ℝ := Matrix.of fun i _ => v i
/-- Definitional equation for `colMat`. -/
theorem colMat_def (v : m → ℝ) : colMat v = Matrix.of fun i _ => v i := rfl
/-- Entrywise evaluation of `colMat`. -/
@[simp] theorem colMat_apply (v : m → ℝ) (i : m) (j : Unit) : colMat v i j = v i := rfl
/-- Extract the single column of `A : Matrix m Unit ℝ` as a vector `m → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def uncolMat (A : Matrix m Unit ℝ) : m → ℝ := fun i => A i ()
/-- Definitional equation for `uncolMat`. -/
theorem uncolMat_def (A : Matrix m Unit ℝ) : uncolMat A = fun i => A i () := rfl
/-- Entrywise evaluation of `uncolMat`. -/
@[simp] theorem uncolMat_apply (A : Matrix m Unit ℝ) (i : m) : uncolMat A i = A i () := rfl
/-- `uncolMat` is left-inverse to `colMat`. -/
@[simp] theorem uncolMat_colMat (v : m → ℝ) : uncolMat (colMat v) = v := rfl
/-- `colMat` is left-inverse to `uncolMat`. -/
@[simp] theorem colMat_uncolMat (A : Matrix m Unit ℝ) : colMat (uncolMat A) = A := by
  ext i j; cases j; rfl
/-- Addition commutes with `colMat`. -/
theorem colMat_add (x y : m → ℝ) : colMat (x + y) = colMat x + colMat y := by
  ext i j; cases j; rfl
/-- Subtraction commutes with `colMat`. -/
theorem colMat_sub (x y : m → ℝ) : colMat (x - y) = colMat x - colMat y := by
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
@[expose, nolint defsWithUnderscore]
def vecInner (x y : m → ℝ) : ℝ := ∑ i : m, x i * y i
/-- Definitional equation for `vecInner`. -/
theorem vecInner_def (x y : m → ℝ) : vecInner x y = ∑ i : m, x i * y i := rfl
/-- Squared Euclidean norm $\|\mathbf{x}\|_2^2 = \sum_i x_i^2$. -/
@[expose, nolint defsWithUnderscore]
def vecNormSq (x : m → ℝ) : ℝ := ∑ i : m, (x i) ^ 2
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
/-- Negation preserves `vecNormSq`. -/
theorem vecNormSq_neg (x : m → ℝ) : vecNormSq (-x) = vecNormSq x := by simp [vecNormSq_def]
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
@[expose, nolint defsWithUnderscore]
noncomputable def hSmoothVec (z : p → ℝ) (D : Matrix p m ℝ) (lam2 : ℝ) (x : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecNormSq (z - D *ᵥ x) + (lam2 / 2) * vecNormSq x
/-- Definitional equation for `hSmoothVec`. -/
theorem hSmoothVec_def (z : p → ℝ) (D : Matrix p m ℝ) (lam2 : ℝ) (x : m → ℝ) :
    hSmoothVec z D lam2 x = (1 / 2 : ℝ) * vecNormSq (z - D *ᵥ x) + (lam2 / 2) * vecNormSq x := rfl
/-- `hSmoothVec` is nonnegative when $0 \le \lambda_2$. -/
theorem hSmoothVec_nonneg (z : p → ℝ) (D : Matrix p m ℝ) {lam2 : ℝ} (hlam2 : 0 ≤ lam2)
    (x : m → ℝ) : 0 ≤ hSmoothVec z D lam2 x :=
  add_nonneg (mul_nonneg (by norm_num) (vecNormSq_nonneg _))
    (mul_nonneg (by linarith) (vecNormSq_nonneg _))
/-- Equivalence between `hSmoothVec` and single-column `hSmooth`. -/
theorem hSmoothVec_eq_hSmooth (z : p → ℝ) (D : Matrix p m ℝ) (lam2 : ℝ) (x : m → ℝ) :
    hSmoothVec z D lam2 x = hSmooth (colMat z) D lam2 (colMat x) := by
  rw [hSmoothVec_def, hSmooth_def, ← colMat_mulVec, ← colMat_sub, frobNormSq_colMat,
    frobNormSq_colMat]
/-- Single-sample split objective $h(\mathbf{x}) + \lambda_1 \|\mathbf{y}\|_0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vecObj (z : p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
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
@[expose, nolint defsWithUnderscore]
noncomputable def gradHSmoothVec [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ) (lam2 : ℝ)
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
@[nolint defsWithUnderscore]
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

/-- Separable multi-sample objective Eq. (10) averaged over `n` samples. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oenscVecStreamObj (Z : n → p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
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
from Eq. (11). -/
@[expose, nolint defsWithUnderscore]
noncomputable def augLagrangianVec (z : p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 sigma : ℝ)
    (y x u : m → ℝ) : ℝ :=
  hSmoothVec z D lam2 x + lam1 * (vecL0Norm y : ℝ) + vecInner u (x - y) +
    (sigma / 2) * vecNormSq (x - y)
/-- Definitional equation for `augLagrangianVec`. -/
theorem augLagrangianVec_def (z : p → ℝ) (D : Matrix p m ℝ) (lam1 lam2 sigma : ℝ) (y x u : m → ℝ) :
    augLagrangianVec z D lam1 lam2 sigma y x u =
      hSmoothVec z D lam2 x + lam1 * (vecL0Norm y : ℝ) + vecInner u (x - y) +
        (sigma / 2) * vecNormSq (x - y) := rfl
/-- Multi-sample average augmented Lagrangian Eq. (11). -/
@[expose, nolint defsWithUnderscore]
noncomputable def augLagrangianStream (Z : n → p → ℝ) (D : Matrix p m ℝ)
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
/-- Closed-form ADMM dual multiplier update Eq. (14). -/
@[expose, nolint defsWithUnderscore]
def admmUStep (sigma : ℝ) (xNext yNext u : m → ℝ) : m → ℝ := u + sigma • (xNext - yNext)
/-- Entrywise evaluation of `admmUStep`. -/
@[simp] theorem admmUStep_apply (sigma : ℝ) (xNext yNext u : m → ℝ) (i : m) :
    admmUStep sigma xNext yNext u i = u i + sigma * (xNext i - yNext i) := rfl
variable [Fintype p] [Fintype m]

/-- Closed-form ADMM `y`-subproblem update Eq. (16). -/
@[expose, nolint defsWithUnderscore]
noncomputable def admmYStep (lam1 sigma : ℝ) (x u : m → ℝ) : m → ℝ :=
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

/-- Global optimality of `admmYStep` for the `y`-subproblem Eq. (12). -/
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
@[expose, nolint defsWithUnderscore]
def admmXMat [DecidableEq m] (D : Matrix p m ℝ) (lam2 sigma : ℝ) : Matrix m m ℝ :=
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

/-- Closed-form ADMM `x`-subproblem update Eq. (18). -/
@[expose, nolint defsWithUnderscore]
noncomputable def admmXStep [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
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

/-- Exact quadratic difference identity around `admmXStep` for Eq. (17). -/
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

/-- Global optimality of `admmXStep` for the `x`-subproblem Eq. (17). -/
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
@[expose, nolint defsWithUnderscore]
noncomputable def admmStep [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 sigma : ℝ) (w : (m → ℝ) × (m → ℝ) × (m → ℝ)) :
    (m → ℝ) × (m → ℝ) × (m → ℝ) :=
  let yNext := admmYStep lam1 sigma w.2.1 w.2.2
  let xNext := admmXStep z D lam2 sigma yNext w.2.2
  let uNext := admmUStep sigma xNext yNext w.2.2
  (yNext, xNext, uNext)

/-- Sequence of iterates generated by Algorithm 1 from initial state `w0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def admmIter [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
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

/-- Multiplier-gradient identity Eq. (26): for every $k \ge 0$ and $\lambda_2 + \sigma > 0$,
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

section ADMMDescentLemma

variable {p m : Type*} [Fintype p] [Fintype m]

/-- Exact `u`-step difference identity for `augLagrangianVec` (correcting Eq. (25)):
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

/-- Rayleigh-quotient strengthened `x`-step decrease Eq. (28) when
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
  open scoped Matrix.Norms.L2Operator in
  let A : Matrix m m ℝ := Dᵀ * D
  let x : EuclideanSpace ℝ m := WithLp.toLp 2 v
  have hnorm_x : ‖x‖ ^ 2 = vecNormSq v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [vecNormSq_def, x]
  have heq : (WithLp.toLp 2 ((A + lam2 • (1 : Matrix m m ℝ)) *ᵥ v) : EuclideanSpace ℝ m) =
      WithLp.toLp 2 (A *ᵥ v) + lam2 • x := by
    ext i; simp [x, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hle : ‖(WithLp.toLp 2 ((A + lam2 • (1 : Matrix m m ℝ)) *ᵥ v) : EuclideanSpace ℝ m)‖ ≤
      smoothConst D lam2 * ‖x‖ := by
    rw [heq, smoothConst_def]
    have hAx : ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ m)‖ ≤ ‖A‖ * ‖x‖ := by
      simpa [x] using A.l2_opNorm_mulVec x
    have hlam : ‖lam2 • x‖ = lam2 * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam2]
    calc ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ m) + lam2 • x‖
        ≤ ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ m)‖ + ‖lam2 • x‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖x‖ + lam2 * ‖x‖ := by linarith
      _ = (‖A‖ + lam2) * ‖x‖ := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hnorm_lhs : ‖(WithLp.toLp 2 ((A + lam2 • (1 : Matrix m m ℝ)) *ᵥ v) :
      EuclideanSpace ℝ m)‖ ^ 2 = vecNormSq ((A + lam2 • (1 : Matrix m m ℝ)) *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [vecNormSq_def]
  rw [hnorm_lhs, mul_pow, hnorm_x] at hsq
  exact hsq

/-- Lipschitz bound on successive dual-multiplier differences for `k ≥ 1`. -/
theorem admmIter_u_diff_normSq_le [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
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

/-- Repaired Lemma 3.1: for every $k \ge 1$, the augmented Lagrangian satisfies sufficient decrease
with modulus $(\gamma + \lambda_2 + \sigma)/2 - r^2 / \sigma$, where
$\gamma = \lambda_{\min}(D^\top D)$ (`gramMinEig D`) and
$r = \|D^\top D\|_2 + \lambda_2$ (`smoothConst D lam2`). -/
theorem admmIter_augLagrangian_descent [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 sigma : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hsigma : 0 < sigma)
    (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    let w := admmIter z D lam1 lam2 sigma w0
    let gamma := gramMinEig D
    let r := smoothConst D lam2
    augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w (k + 1)).2.1 (w (k + 1)).2.2 -
        augLagrangianVec z D lam1 lam2 sigma (w k).1 (w k).2.1 (w k).2.2 ≤
      -((gamma + lam2 + sigma) / 2 - r ^ 2 / sigma) * vecNormSq ((w (k + 1)).2.1 - (w k).2.1) := by
  intro w gamma r; have hpos : 0 < lam2 + sigma := by linarith
  have hy : augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w k).2.1 (w k).2.2 ≤
      augLagrangianVec z D lam1 lam2 sigma (w k).1 (w k).2.1 (w k).2.2 :=
    admmYStep_isMin z D hlam1 hsigma lam2 (w k).2.1 (w k).2.2 (w k).1
  have hray : gamma * vecNormSq ((w (k + 1)).2.1 - (w k).2.1) ≤
      vecInner ((Dᵀ * D) *ᵥ ((w (k + 1)).2.1 - (w k).2.1)) ((w (k + 1)).2.1 - (w k).2.1) := by
    simpa only [vecNormSq_def, vecInner_def] using
      gramMinEig_mul_sum_sq_le D ((w (k + 1)).2.1 - (w k).2.1)
  have hx : augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w (k + 1)).2.1 (w k).2.2 -
      augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w k).2.1 (w k).2.2 ≤
    -((gamma + lam2 + sigma) / 2) * vecNormSq ((w (k + 1)).2.1 - (w k).2.1) :=
    augLagrangianVec_xStep_sub_le_rayleigh z D lam1 hpos (w (k + 1)).1 (w k).2.1 (w k).2.2 hray
  have hu : augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w (k + 1)).2.1 (w (k + 1)).2.2 -
      augLagrangianVec z D lam1 lam2 sigma (w (k + 1)).1 (w (k + 1)).2.1 (w k).2.2 =
    (1 / sigma) * vecNormSq ((w (k + 1)).2.2 - (w k).2.2) :=
    augLagrangianVec_uStep_sub z D lam1 lam2 hsigma.ne' (w (k + 1)).1 (w (k + 1)).2.1 (w k).2.2
  have hu_bound : (1 / sigma) * vecNormSq ((w (k + 1)).2.2 - (w k).2.2) ≤
      (r ^ 2 / sigma) * vecNormSq ((w (k + 1)).2.1 - (w k).2.1) :=
    le_trans (mul_le_mul_of_nonneg_left (admmIter_u_diff_normSq_le z D lam1 hlam2 hpos w0 hk)
      (by positivity)) (by ring_nf; rfl)
  linarith

/-- Explicit 1-dimensional ADMM step evaluation. -/
theorem fin1_admmStep_eq (z : Fin 1 → ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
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
    have hr : smoothConst D 0 = 1 := by dsimp [D]; rw [smoothConst_fin1]; norm_num
    have hw1 : w 1 = ((fun _ => 5 / 2), (fun _ => 0), (fun _ => 0)) :=
      fin1_admmStep_eq z D 0 (by norm_num) w0 (5 / 2) 0 0
        (by simp [w0, admmYStep_apply, hardThresholdVec_apply]; norm_num)
        (by simp [D, z, w0]; norm_num) (by simp [w0]; norm_num)
    refine ⟨by linarith, ?_⟩
    rw [fin1_augLagrangianVec_zero_lam, fin1_augLagrangianVec_zero_lam, hw1]
    simp only [w, admmIter_zero, w0, z, D, Pi.zero_apply]; norm_num
  · intro z D w0 w
    have hr : smoothConst D 0 = 4 := by dsimp [D]; rw [smoothConst_fin1]; norm_num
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

end ADMMDescentLemma

end Papers.arxiv_2412_07335
