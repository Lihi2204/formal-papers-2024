module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqing Jia, Ashley Prater-Bennette, Lixin
   Shen, "Computing Proximity Operators of Scale and Signed Permutation Invariant Functions",
   arXiv:2404.00713v1, https://arxiv.org/abs/2404.00713. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_00713/README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Orthant Cones, Signed Permutation Matrices, and Proximity Operators

This module formalizes the geometric cones, signed permutation actions and matrices, invariance
predicates, $\Gamma(\mathbb{R}^n)$ class, and proximity operator foundations from Section 2 of
*Computing Proximity Operators of Scale and Signed Permutation Invariant Functions*
(`arXiv:2404.00713v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00713.nonnegOrthant`, `Papers.arxiv_2404_00713.monotoneCone`,
  `Papers.arxiv_2404_00713.unitSphere`, `Papers.arxiv_2404_00713.unitSpherePlus`,
  `Papers.arxiv_2404_00713.unitBall`, `Papers.arxiv_2404_00713.unitBallPlus`,
  `Papers.arxiv_2404_00713.unitBallMonotone`:
  orthants, monotone cones, spheres, and closed balls in `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2404_00713.signedPermAct`, `Papers.arxiv_2404_00713.signedPermMatrix`,
  `Papers.arxiv_2404_00713.IsSignedPermMatrix`,
  `Papers.arxiv_2404_00713.exists_signedPerm_mem_monotoneCone`:
  realization of `SignedPerm n` as orthogonal signed permutation matrices and sorting into
  `monotoneCone n`.
- `Papers.arxiv_2404_00713.IsScaleInvariant`,
  `Papers.arxiv_2404_00713.IsSignedPermInvariant`,
  `Papers.arxiv_2404_00713.IsProperLsc`, `Papers.arxiv_2404_00713.proxOp`,
  `Papers.arxiv_2404_00713.mem_proxOp_iff`, `Papers.arxiv_2404_00713.mem_proxOp_inv_iff`:
  scale invariance, signed permutation invariance, $\Gamma(\mathbb{R}^n)$, and proximity operator.

## Source correspondence

Corresponds to Section 2 (lines 341–375) and the sorting step of Lemma 2.1 in `MP_Main.tex`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00713

/-! ### 1. Cones, spheres, balls, and signed permutation matrices -/

section GeometryAndSignedPerm

variable {n : ℕ}

/-- The nonnegative orthant $\mathbb{R}^n_+$ in `EuclideanSpace ℝ (Fin n)`. -/
def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, 0 ≤ x i}

lemma nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i} := rfl

@[simp, grind =] lemma mem_nonnegOrthant_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthant n ↔ ∀ i : Fin n, 0 ≤ x i := Iff.rfl

lemma zero_mem_nonnegOrthant (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ nonnegOrthant n :=
  fun _ ↦ le_rfl

lemma smul_mem_nonnegOrthant {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) : α • x ∈ nonnegOrthant n :=
  fun i ↦ mul_nonneg hα (hx i)

/-- The monotone nonnegative cone $\mathbb{R}^n_\downarrow$. -/
def monotoneCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ nonnegOrthant n ∧ ∀ i j : Fin n, i ≤ j → x j ≤ x i}

lemma monotoneCone_def (n : ℕ) :
    monotoneCone n =
      {x : EuclideanSpace ℝ (Fin n) | x ∈ nonnegOrthant n ∧ ∀ i j : Fin n, i ≤ j → x j ≤ x i} :=
  rfl

@[simp, grind =] lemma mem_monotoneCone_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ monotoneCone n ↔ x ∈ nonnegOrthant n ∧ ∀ i j : Fin n, i ≤ j → x j ≤ x i := Iff.rfl

lemma monotoneCone_subset_nonnegOrthant (n : ℕ) : monotoneCone n ⊆ nonnegOrthant n :=
  fun _ hx ↦ hx.1

lemma antitone_of_mem_monotoneCone {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n) :
    Antitone (WithLp.ofLp x) :=
  fun _ _ hij ↦ hx.2 _ _ hij

lemma zero_mem_monotoneCone (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ monotoneCone n :=
  ⟨zero_mem_nonnegOrthant n, fun _ _ _ ↦ le_rfl⟩

lemma smul_mem_monotoneCone {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) : α • x ∈ monotoneCone n :=
  ⟨smul_mem_nonnegOrthant hα hx.1, fun i j hij ↦ mul_le_mul_of_nonneg_left (hx.2 i j hij) hα⟩

lemma head_pos_of_mem_monotoneCone [NeZero n] {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) (hx0 : x ≠ 0) : 0 < x 0 := by
  by_contra hle; push Not at hle
  exact hx0 (by ext i; exact le_antisymm ((hx.2 0 i (Fin.zero_le i)).trans hle) (hx.1 i))

/-- The Euclidean unit sphere $\mathbb{S}^{n-1}$. -/
def unitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ = 1}

lemma unitSphere_def (n : ℕ) :
    unitSphere n = {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1} := rfl

@[simp, grind =] lemma mem_unitSphere_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitSphere n ↔ ‖x‖ = 1 := Iff.rfl

lemma unitSphere_eq_metric_sphere (n : ℕ) :
    unitSphere n = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext x; simp [unitSphere]

theorem isCompact_unitSphere (n : ℕ) : IsCompact (unitSphere n) := by
  rw [unitSphere_eq_metric_sphere]; exact isCompact_sphere 0 1

theorem unitSphere_nonempty [NeZero n] : (unitSphere n).Nonempty :=
  ⟨EuclideanSpace.single 0 1, by simp [unitSphere]⟩

/-- The nonnegative unit sphere $\mathbb{S}^{n-1}_+ = \mathbb{S}^{n-1} \cap \mathbb{R}^n_+$. -/
def unitSpherePlus (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  unitSphere n ∩ nonnegOrthant n

lemma unitSpherePlus_def (n : ℕ) :
    unitSpherePlus n = unitSphere n ∩ nonnegOrthant n := rfl

@[simp, grind =] lemma mem_unitSpherePlus_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitSpherePlus n ↔ ‖x‖ = 1 ∧ x ∈ nonnegOrthant n := Iff.rfl

private lemma isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  rw [show nonnegOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} from by
    ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

theorem isClosed_unitSpherePlus (n : ℕ) : IsClosed (unitSpherePlus n) :=
  (isCompact_unitSphere n).isClosed.inter (isClosed_nonnegOrthant n)

theorem isCompact_unitSpherePlus (n : ℕ) : IsCompact (unitSpherePlus n) :=
  (isCompact_unitSphere n).inter_right (isClosed_nonnegOrthant n)

theorem unitSpherePlus_nonempty [NeZero n] : (unitSpherePlus n).Nonempty := by
  refine ⟨EuclideanSpace.single 0 1, by simp [unitSphere], fun i ↦ ?_⟩
  by_cases hi : i = 0 <;> simp [PiLp.single_apply, hi]

/-- The closed Euclidean unit ball $\mathbb{B}^n$. -/
def unitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ ≤ 1}

lemma unitBall_def (n : ℕ) :
    unitBall n = {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1} := rfl

@[simp, grind =] lemma mem_unitBall_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBall n ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma unitBall_eq_closedBall (n : ℕ) :
    unitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext x; simp [unitBall]

/-- The nonnegative closed unit ball $\mathbb{B}^n_+$. -/
def unitBallPlus (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  unitBall n ∩ nonnegOrthant n

lemma unitBallPlus_def (n : ℕ) : unitBallPlus n = unitBall n ∩ nonnegOrthant n := rfl

@[simp, grind =] lemma mem_unitBallPlus_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBallPlus n ↔ ‖x‖ ≤ 1 ∧ x ∈ nonnegOrthant n := Iff.rfl

theorem isCompact_unitBallPlus (n : ℕ) : IsCompact (unitBallPlus n) := by
  have hB : IsCompact (unitBall n) := by
    rw [unitBall_eq_closedBall]; exact isCompact_closedBall 0 1
  exact hB.inter_right (isClosed_nonnegOrthant n)

theorem convex_unitBallPlus (n : ℕ) : Convex ℝ (unitBallPlus n) := by
  have hB : Convex ℝ (unitBall n) := by
    rw [unitBall_eq_closedBall]; exact convex_closedBall 0 1
  refine hB.inter fun x hx y hy a b ha hb _ i ↦ ?_
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The monotone nonnegative closed unit ball $\mathbb{B}^n_\downarrow$. -/
def unitBallMonotone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  unitBall n ∩ monotoneCone n

lemma unitBallMonotone_def (n : ℕ) : unitBallMonotone n = unitBall n ∩ monotoneCone n := rfl

@[simp, grind =] lemma mem_unitBallMonotone_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBallMonotone n ↔ ‖x‖ ≤ 1 ∧ x ∈ monotoneCone n := Iff.rfl

theorem isCompact_unitBallMonotone (n : ℕ) : IsCompact (unitBallMonotone n) := by
  have hB : IsCompact (unitBall n) := by
    rw [unitBall_eq_closedBall]; exact isCompact_closedBall 0 1
  have hM : monotoneCone n = nonnegOrthant n ∩
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j),
        {x : EuclideanSpace ℝ (Fin n) | x j ≤ x i} := by ext x; simp [monotoneCone]
  have hMc : IsClosed (monotoneCone n) := by
    rw [hM]
    exact (isClosed_nonnegOrthant n).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (PiLp.continuous_apply 2 _ j) (PiLp.continuous_apply 2 _ i))
  exact hB.inter_right hMc

theorem convex_unitBallMonotone (n : ℕ) : Convex ℝ (unitBallMonotone n) := by
  have hB : Convex ℝ (unitBall n) := by
    rw [unitBall_eq_closedBall]; exact convex_closedBall 0 1
  refine hB.inter fun x hx y hy a b ha hb _ ↦ ?_
  exact ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),
    fun i j hij ↦ add_le_add (mul_le_mul_of_nonneg_left (hx.2 i j hij) ha)
      (mul_le_mul_of_nonneg_left (hy.2 i j hij) hb)⟩

lemma boolSign_xor (b₁ b₂ : Bool) :
    (if xor b₁ b₂ then (-1 : ℝ) else 1) =
      (if b₁ then (-1 : ℝ) else 1) * (if b₂ then (-1 : ℝ) else 1) := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- Left action of `p : SignedPerm n` on `x : EuclideanSpace ℝ (Fin n)`. -/
def signedPermAct (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (if p.sign (p.perm⁻¹ i) then (-1 : ℝ) else 1) * x (p.perm⁻¹ i)

lemma signedPermAct_def (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    signedPermAct p x = WithLp.toLp 2 fun i : Fin n ↦
      (if p.sign (p.perm⁻¹ i) then (-1 : ℝ) else 1) * x (p.perm⁻¹ i) := rfl

@[simp, grind =] lemma signedPermAct_apply (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    signedPermAct p x i =
      (if p.sign (p.perm⁻¹ i) then (-1 : ℝ) else 1) * x (p.perm⁻¹ i) := rfl

@[simp, grind =] lemma signedPermAct_one (x : EuclideanSpace ℝ (Fin n)) :
    signedPermAct (1 : SignedPerm n) x = x := by
  ext i
  rw [signedPermAct_apply, SignedPerm.one_perm, inv_one, Equiv.Perm.one_apply, SignedPerm.one_sign]
  simp

/-- Group action law for `signedPermAct`. -/
@[simp, grind =] theorem signedPermAct_mul (p q : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    signedPermAct (p * q) x = signedPermAct p (signedPermAct q x) := by
  ext i
  simp only [signedPermAct_apply, SignedPerm.mul_perm, mul_inv_rev, Equiv.Perm.mul_apply,
    SignedPerm.mul_sign]
  change (if xor (p.sign (q.perm (q.perm.symm (p.perm.symm i))))
      (q.sign (q.perm.symm (p.perm.symm i))) then (-1 : ℝ) else 1) *
      x (q.perm.symm (p.perm.symm i)) = _
  rw [Equiv.apply_symm_apply, boolSign_xor, mul_assoc]
  rfl

@[simp] theorem signedPermAct_inv_cancel (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    signedPermAct p⁻¹ (signedPermAct p x) = x := by
  rw [← signedPermAct_mul, inv_mul_cancel, signedPermAct_one]

@[simp] theorem signedPermAct_cancel_inv (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    signedPermAct p (signedPermAct p⁻¹ x) = x := by
  rw [← signedPermAct_mul, mul_inv_cancel, signedPermAct_one]

lemma signedPermAct_injective (p : SignedPerm n) : Function.Injective (signedPermAct p) :=
  Function.LeftInverse.injective (signedPermAct_inv_cancel p)

@[simp] lemma signedPermAct_zero (p : SignedPerm n) :
    signedPermAct p (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp [signedPermAct_apply]

@[simp] lemma signedPermAct_smul (p : SignedPerm n) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    signedPermAct p (α • x) = α • signedPermAct p x := by
  ext i; simp only [signedPermAct_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp] lemma signedPermAct_add (p : SignedPerm n) (x y : EuclideanSpace ℝ (Fin n)) :
    signedPermAct p (x + y) = signedPermAct p x + signedPermAct p y := by
  ext i; simp only [signedPermAct_apply, PiLp.add_apply, mul_add]

@[simp] lemma signedPermAct_sub (p : SignedPerm n) (x y : EuclideanSpace ℝ (Fin n)) :
    signedPermAct p (x - y) = signedPermAct p x - signedPermAct p y := by
  ext i; simp only [signedPermAct_apply, PiLp.sub_apply, mul_sub]

/-- `signedPermAct p` preserves the Euclidean $\ell_2$ norm. -/
@[simp, grind =] theorem norm_signedPermAct (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖signedPermAct p x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hsq : ∑ i : Fin n, (signedPermAct p x i) ^ 2 = ∑ i : Fin n, (x (p.perm⁻¹ i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [signedPermAct_apply, mul_pow]
    split_ifs <;> norm_num
  rw [hsq]
  exact Equiv.sum_comp p.perm⁻¹ (fun j ↦ (x j) ^ 2)

/-- `signedPermAct p` preserves Euclidean distance. -/
@[simp, grind =] theorem dist_signedPermAct (p : SignedPerm n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    dist (signedPermAct p x) (signedPermAct p y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← signedPermAct_sub, norm_signedPermAct]

/-- `signedPermAct p` preserves the Euclidean inner product. -/
@[simp, grind =] theorem inner_signedPermAct (p : SignedPerm n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪signedPermAct p x, signedPermAct p y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsum : ∑ i : Fin n, ⟪signedPermAct p x i, signedPermAct p y i⟫_ℝ =
      ∑ i : Fin n, x (p.perm⁻¹ i) * y (p.perm⁻¹ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change signedPermAct p y i * signedPermAct p x i = x (p.perm⁻¹ i) * y (p.perm⁻¹ i)
    rw [signedPermAct_apply, signedPermAct_apply]
    split_ifs <;> ring
  rw [hsum]
  change ∑ i : Fin n, x (p.perm⁻¹ i) * y (p.perm⁻¹ i) = ∑ i : Fin n, y i * x i
  simp_rw [mul_comm (y _) (x _)]
  exact Equiv.sum_comp p.perm⁻¹ (fun j ↦ x j * y j)

/-- `signedPermAct p` preserves `EuclideanSpace.l1Norm`. -/
@[simp, grind =] theorem l1Norm_signedPermAct (p : SignedPerm n)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l1Norm (signedPermAct p x) = EuclideanSpace.l1Norm x := by
  rw [EuclideanSpace.l1Norm_def, EuclideanSpace.l1Norm_def]
  have habs : ∑ i : Fin n, |signedPermAct p x i| = ∑ i : Fin n, |x (p.perm⁻¹ i)| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [signedPermAct_apply, abs_mul]
    split_ifs <;> norm_num
  rw [habs]
  exact Equiv.sum_comp p.perm⁻¹ (fun j ↦ |x j|)

/-- `signedPermAct p` preserves `EuclideanSpace.l0Norm`. -/
@[simp, grind =] theorem l0Norm_signedPermAct (p : SignedPerm n)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm (signedPermAct p x) = EuclideanSpace.l0Norm x := by
  classical
  rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
  refine Finset.card_equiv p.perm⁻¹ fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, signedPermAct_apply]
  by_cases h : p.sign (Equiv.symm p.perm i) = true <;> simp [h]

/-- The $n \times n$ signed permutation matrix corresponding to `p : SignedPerm n`. -/
def signedPermMatrix (p : SignedPerm n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if p.perm j = i then (if p.sign j then (-1 : ℝ) else 1) else 0

lemma signedPermMatrix_def (p : SignedPerm n) (i j : Fin n) :
    signedPermMatrix p i j =
      if p.perm j = i then (if p.sign j then (-1 : ℝ) else 1) else 0 := rfl

@[simp] theorem signedPermMatrix_one (n : ℕ) : signedPermMatrix (1 : SignedPerm n) = 1 := by
  ext i j; simp [signedPermMatrix_def, Matrix.one_apply, eq_comm]

@[simp] theorem signedPermMatrix_mul (p q : SignedPerm n) :
    signedPermMatrix (p * q) = signedPermMatrix p * signedPermMatrix q := by
  ext i j
  rw [Matrix.mul_apply, signedPermMatrix_def]
  rw [Fintype.sum_eq_single (q.perm j) fun k hk ↦ by simp [signedPermMatrix_def, hk.symm]]
  simp only [signedPermMatrix_def, ↓reduceIte, SignedPerm.mul_perm, Equiv.Perm.mul_apply,
    SignedPerm.mul_sign]
  by_cases hp : p.sign (q.perm j) <;> by_cases hq : q.sign j <;> split_ifs <;> simp_all

@[simp] theorem signedPermMatrix_inv (p : SignedPerm n) :
    signedPermMatrix p⁻¹ = (signedPermMatrix p)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, signedPermMatrix_def, signedPermMatrix_def]
  simp only [SignedPerm.inv_perm, SignedPerm.inv_sign]
  by_cases h : p.perm i = j
  · have h' : p.perm⁻¹ j = i := by rw [← h]; exact Equiv.symm_apply_apply p.perm i
    rw [ite_eq_left h', ite_eq_left h]
    simp [h']
  · have h' : p.perm⁻¹ j ≠ i := fun h1 ↦ h (by rw [← h1]; exact Equiv.apply_symm_apply p.perm j)
    rw [ite_eq_right h', ite_eq_right h]

@[simp] theorem signedPermMatrix_transpose_mul (p : SignedPerm n) :
    (signedPermMatrix p)ᵀ * signedPermMatrix p = 1 := by
  rw [← signedPermMatrix_inv, ← signedPermMatrix_mul, inv_mul_cancel, signedPermMatrix_one]

@[simp] theorem signedPermMatrix_mul_transpose (p : SignedPerm n) :
    signedPermMatrix p * (signedPermMatrix p)ᵀ = 1 := by
  rw [← signedPermMatrix_inv, ← signedPermMatrix_mul, mul_inv_cancel, signedPermMatrix_one]

theorem signedPermMatrix_mulVec (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    signedPermMatrix p *ᵥ WithLp.ofLp x = WithLp.ofLp (signedPermAct p x) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_single (p.perm⁻¹ i) fun j hj ↦ by
    have hne : p.perm j ≠ i := fun h ↦
      hj (by rw [← h]; exact (Equiv.symm_apply_apply p.perm j).symm)
    simp [signedPermMatrix_def, hne]]
  simp [signedPermMatrix_def, signedPermAct_def]

theorem toLp_signedPermMatrix_mulVec (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (signedPermMatrix p *ᵥ WithLp.ofLp x) = signedPermAct p x := by
  ext i; exact congrArg (fun f : Fin n → ℝ ↦ f i) (signedPermMatrix_mulVec p x)

/-- Predicate characterizing $n \times n$ signed permutation matrices $\mathcal{P}_n$. -/
def IsSignedPermMatrix (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin n, ∃! j : Fin n, P i j ≠ 0) ∧
  (∀ j : Fin n, ∃! i : Fin n, P i j ≠ 0) ∧
  (∀ i j : Fin n, P i j = 0 ∨ P i j = 1 ∨ P i j = -1)

lemma isSignedPermMatrix_def (P : Matrix (Fin n) (Fin n) ℝ) :
    IsSignedPermMatrix P =
      ((∀ i : Fin n, ∃! j : Fin n, P i j ≠ 0) ∧
       (∀ j : Fin n, ∃! i : Fin n, P i j ≠ 0) ∧
       (∀ i j : Fin n, P i j = 0 ∨ P i j = 1 ∨ P i j = -1)) := rfl

theorem isSignedPermMatrix_signedPermMatrix (p : SignedPerm n) :
    IsSignedPermMatrix (signedPermMatrix p) := by
  refine ⟨fun i ↦ ⟨p.perm⁻¹ i, ?_, ?_⟩, fun j ↦ ⟨p.perm j, ?_, ?_⟩, fun i j ↦ ?_⟩
  · simp [signedPermMatrix_def]; split_ifs <;> norm_num
  · intro j hj; by_contra hne
    have hperm : p.perm j ≠ i := fun h ↦
      hne (by rw [← h]; exact (Equiv.symm_apply_apply p.perm j).symm)
    simp [signedPermMatrix_def, hperm] at hj
  · simp [signedPermMatrix_def]; split_ifs <;> norm_num
  · intro i hi; by_contra hne
    simp [signedPermMatrix_def, Ne.symm hne] at hi
  · rw [signedPermMatrix_def]; split_ifs <;> simp

theorem isSignedPermMatrix_iff {P : Matrix (Fin n) (Fin n) ℝ} :
    IsSignedPermMatrix P ↔ ∃ p : SignedPerm n, P = signedPermMatrix p := by
  classical
  refine ⟨fun ⟨hrow, hcol, hval⟩ ↦ ?_, ?_⟩
  · let f : Fin n → Fin n := fun j ↦ Classical.choose (hcol j).exists
    have hf_ne : ∀ j : Fin n, P (f j) j ≠ 0 := fun j ↦ Classical.choose_spec (hcol j).exists
    have hf_inj : Function.Injective f := fun j₁ j₂ hfeq ↦
      (hrow (f j₁)).unique (hf_ne j₁) (hfeq ▸ hf_ne j₂)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let s : Fin n → Bool := fun j ↦ decide (P (σ j) j = -1)
    refine ⟨⟨σ, s⟩, ?_⟩
    ext i j
    rw [signedPermMatrix_def]
    by_cases hij : σ j = i
    · rw [ite_eq_left hij]
      have hne : P i j ≠ 0 := by rw [← hij]; exact hf_ne j
      rcases hval i j with h0 | h1 | hm1
      · exact absurd h0 hne
      · have hs : s j = false := by simp [s, hij, h1]; norm_num
        simp [hs, h1]
      · have hs : s j = true := by simp [s, hij, hm1]
        simp [hs, hm1]
    · rw [ite_eq_right hij]
      by_contra hP
      exact hij ((hcol j).unique (by simpa [σ] using hf_ne j) hP)
  · rintro ⟨p, rfl⟩; exact isSignedPermMatrix_signedPermMatrix p

/-- Every vector `x : EuclideanSpace ℝ (Fin n)` can be mapped into `monotoneCone n` by some
signed permutation `p : SignedPerm n`. -/
theorem exists_signedPerm_mem_monotoneCone (x : EuclideanSpace ℝ (Fin n)) :
    ∃ p : SignedPerm n, signedPermAct p x ∈ monotoneCone n := by
  let absx : Fin n → ℝ := fun i ↦ |x i|
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc absx
  let p : SignedPerm n := ⟨σ⁻¹, fun i ↦ decide (x i < 0)⟩
  have hcoord : ∀ i : Fin n, signedPermAct p x i = |x (σ i)| := fun i ↦ by
    simp only [signedPermAct_apply, p, inv_inv, decide_eq_true_eq]
    change (if x (σ i) < 0 then (-1 : ℝ) else 1) * x (σ i) = |x (σ i)|
    split_ifs with hneg
    · rw [abs_of_neg hneg]; ring
    · rw [abs_of_nonneg (not_lt.mp hneg), one_mul]
  exact ⟨p, fun i ↦ (hcoord i).symm ▸ abs_nonneg _,
    fun i j hij ↦ (hcoord i).symm ▸ (hcoord j).symm ▸ Tuple.antitone_sortDesc absx hij⟩

end GeometryAndSignedPerm

/-! ### 2. Invariances, $\Gamma(\mathbb{R}^n)$, and proximity operators -/

section InvarianceAndProx

variable {n : ℕ}

/-- Scale invariance: `f (α • x) = f x` for all `0 < α`. -/
def IsScaleInvariant (f : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ x : EuclideanSpace ℝ (Fin n), f (α • x) = f x

lemma isScaleInvariant_def (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsScaleInvariant f =
      (∀ α : ℝ, 0 < α → ∀ x : EuclideanSpace ℝ (Fin n), f (α • x) = f x) := rfl

lemma isScaleInvariant_iff {f : EuclideanSpace ℝ (Fin n) → EReal} :
    IsScaleInvariant f ↔ ∀ α : ℝ, 0 < α → ∀ x : EuclideanSpace ℝ (Fin n), f (α • x) = f x :=
  Iff.rfl

/-- Signed permutation invariance: `f (signedPermAct p x) = f x` for all `p : SignedPerm n`. -/
def IsSignedPermInvariant (f : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  ∀ (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)), f (signedPermAct p x) = f x

lemma isSignedPermInvariant_def (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsSignedPermInvariant f =
      (∀ (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)), f (signedPermAct p x) = f x) := rfl

lemma isSignedPermInvariant_iff {f : EuclideanSpace ℝ (Fin n) → EReal} :
    IsSignedPermInvariant f ↔
      ∀ (p : SignedPerm n) (x : EuclideanSpace ℝ (Fin n)), f (signedPermAct p x) = f x :=
  Iff.rfl

/-- Membership in $\Gamma(\mathbb{R}^n)$: proper and lower semicontinuous. -/
def IsProperLsc (f : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  (∀ x : EuclideanSpace ℝ (Fin n), f x ≠ ⊥) ∧
  (∃ x : EuclideanSpace ℝ (Fin n), f x ≠ ⊤) ∧
  LowerSemicontinuous f

lemma isProperLsc_def (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsProperLsc f =
      ((∀ x : EuclideanSpace ℝ (Fin n), f x ≠ ⊥) ∧
       (∃ x : EuclideanSpace ℝ (Fin n), f x ≠ ⊤) ∧
       LowerSemicontinuous f) := rfl

lemma isProperLsc_iff {f : EuclideanSpace ℝ (Fin n) → EReal} :
    IsProperLsc f ↔
      (∀ x : EuclideanSpace ℝ (Fin n), f x ≠ ⊥) ∧
      (∃ x : EuclideanSpace ℝ (Fin n), f x ≠ ⊤) ∧
      LowerSemicontinuous f := Iff.rfl

/-- The set-valued proximity operator $\mathrm{prox}_{\lambda f}(z)$. -/
noncomputable def proxOp (f : EuclideanSpace ℝ (Fin n) → EReal) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.moreauYosidaResolvent f (Real.toNNReal lam) z

lemma proxOp_def (f : EuclideanSpace ℝ (Fin n) → EReal) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    proxOp f lam z = TauCeti.moreauYosidaResolvent f (Real.toNNReal lam) z := rfl

theorem mem_proxOp_iff {f : EuclideanSpace ℝ (Fin n) → EReal} {lam : ℝ} (hlam : 0 < lam)
    {z u : EuclideanSpace ℝ (Fin n)} :
    u ∈ proxOp f lam z ↔
      IsMinOn (fun v ↦ ((1 / (2 * lam) * ‖v - z‖ ^ 2 : ℝ) : EReal) + f v) Set.univ u := by
  have hτ : (0 : NNReal) < Real.toNNReal lam := Real.toNNReal_pos.mpr hlam
  have hτ_coe : ((Real.toNNReal lam : NNReal) : ℝ) = lam := Real.coe_toNNReal lam hlam.le
  rw [proxOp_def, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  have hfn : (fun v : EuclideanSpace ℝ (Fin n) ↦
      f v + ((edist z v ^ 2 / (2 * Real.toNNReal lam) : ENNReal) : EReal)) =
      fun v ↦ ((1 / (2 * lam) * ‖v - z‖ ^ 2 : ℝ) : EReal) + f v := by
    ext v
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, hτ_coe, dist_eq_norm, norm_sub_rev,
      add_comm]
    congr 2; ring
  rw [hfn]

theorem mem_proxOp_inv_iff {f : EuclideanSpace ℝ (Fin n) → EReal} {ρ : ℝ} (hρ : 0 < ρ)
    {z u : EuclideanSpace ℝ (Fin n)} :
    u ∈ proxOp f (1 / ρ) z ↔
      IsMinOn (fun v ↦ ((ρ / 2 * ‖v - z‖ ^ 2 : ℝ) : EReal) + f v) Set.univ u := by
  rw [mem_proxOp_iff (one_div_pos.mpr hρ)]
  have hcoef : 1 / (2 * (1 / ρ)) = ρ / 2 := by field_simp [hρ.ne']
  simp_rw [hcoef]

theorem apply_ne_top_of_mem_proxOp {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsProperLsc f)
    {lam : ℝ} (hlam : 0 < lam) {z u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ proxOp f lam z) :
    f u ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hf.2.1
  have hmin := (mem_proxOp_iff hlam).mp hu (Set.mem_univ v)
  intro htop
  simp only [Set.mem_ofPred_eq, htop, EReal.coe_add_top, top_le_iff] at hmin
  exact hv (by by_contra hv_ne; exact EReal.add_ne_top (EReal.coe_ne_top _) hv_ne hmin)

theorem apply_zero_le_of_isScaleInvariant {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_scale : IsScaleInvariant f) (hf_lsc : LowerSemicontinuous f)
    (w : EuclideanSpace ℝ (Fin n)) : f 0 ≤ f w := by
  by_cases hw : w = 0
  · subst hw; exact le_rfl
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hf_lsc 0 (f w) hlt)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let α : ℝ := (δ / 2) / ‖w‖
  have hα_pos : 0 < α := div_pos (half_pos hδ_pos) hw_pos
  have hball : α • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hα_pos.le]
    dsimp [α]; rw [div_mul_cancel₀ _ hw_pos.ne']; exact half_lt_self hδ_pos
  have hgt : f w < f (α • w) := hδ hball
  rw [hf_scale α hα_pos w] at hgt
  exact lt_irrefl _ hgt

end InvarianceAndProx

end Papers.arxiv_2404_00713
