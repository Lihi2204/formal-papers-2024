module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyuan Ouyang, Kyle Yates, "On the Hardness
   of the $L_1-L_2$ Regularization Problem", arXiv:2411.03216, https://arxiv.org/abs/2411.03216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Partition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for $L_1 - L_2$ Minimization and Partition Reductions

Defines the $L_1$ and $L_2$ norms on `EuclideanSpace ℝ (Fin n)`, the constrained (`CP`),
nonnegative constrained (`NCP`), unconstrained (`UP`), and nonnegative unconstrained (`NUP`)
$L_1 - L_2$ regularization objectives, the block matrix reduction from the multiset partition
problem, the optimal solution sets $X^*$ and $Y^*$, and the rational decision problem encoding
for polynomial-time many-one reductions.

## Main declarations

- `l1Norm`, `l2Norm`, `cpObjective`, `upObjective`: $L_1$ and $L_2$ norms and $L_1 - L_2$
  regularization objectives.
- `splitLeft`, `splitRight`, `joinPair`: isometric block decomposition of
  `EuclideanSpace ℝ (Fin (m + m))` into `EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)`.
- `partitionMatrix`, `partitionRhs`, `IsPartitionSolvable`: linear system encoding of the
  partition problem.
- `binarySupportSet`, `optConstC`, `optValG`, `scaledSupportSet`: exact optimal values and
  solution sets $X^*$ and $Y^*$ from Sections 2 and 3.
- `LinearOptInstance`, `encodeLinearOpt`, `constrainedL1L2Language`,
  `nonnegConstrainedL1L2Language`, `unconstrainedL1L2Language`, `nonnegUnconstrainedL1L2Language`:
  decision problem instances, finite-alphabet encoding, and languages.

## Source correspondence

- `main.tex` (`arXiv:2411.03216`): `\eqref{eq:L1tauL2}`,
  `\eqref{eq:L1tauL2_nonneg}`, `\eqref{eq:Xstar_NCP}`, `\eqref{eq:UP}`, `\eqref{eq:NUP}`,
  `\label{lemma.optset2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_03216

open Finset Matrix

/-! ### Section 1: $L_1$ and $L_2$ Norms and Optimization Objectives -/

/-- The $\ell_1$ norm $\|x\|_1 = \sum_{i=1}^n |x_i|$ on `EuclideanSpace ℝ (Fin n)`. -/
def l1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x i|

lemma l1Norm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x = ∑ i : Fin n, |x i| := by rfl

@[simp] lemma l1Norm_zero {n : ℕ} : l1Norm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l1Norm_def]

lemma l1Norm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l1Norm_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

lemma l1Norm_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- The Euclidean $\ell_2$ norm $\|x\|_2$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def l2Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖

lemma l2Norm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l2Norm x = ‖x‖ := by rfl

@[simp] lemma l2Norm_zero {n : ℕ} : l2Norm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l2Norm_def]

lemma l2Norm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ l2Norm x :=
  norm_nonneg x

lemma l2Norm_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : l2Norm (-x) = l2Norm x := by
  simp [l2Norm_def]

lemma l2Norm_sq_eq_sum_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l2Norm x ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  rw [l2Norm_def, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma l2Norm_eq_sqrt_sum_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l2Norm x = Real.sqrt (∑ i : Fin n, x i ^ 2) := by
  rw [← l2Norm_sq_eq_sum_sq, Real.sqrt_sq (l2Norm_nonneg x)]

lemma l2Norm_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l2Norm (c • x) = |c| * l2Norm x := by
  simp [l2Norm_def, norm_smul, Real.norm_eq_abs]

lemma l2Norm_le_l1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l2Norm x ≤ l1Norm x := by
  rw [l2Norm_eq_sqrt_sum_sq]
  refine Real.sqrt_le_iff.mpr ⟨l1Norm_nonneg x, ?_⟩
  rw [l1Norm_def]
  have h1 : ∑ i : Fin n, x i ^ 2 = ∑ i : Fin n, |x i| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq_abs (x i)).symm
  rw [h1]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)

/-- The constrained $L_1 - \tau L_2$ objective function $\|x\|_1 - \tau \|x\|_2$. -/
noncomputable def cpObjective {n : ℕ} (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  l1Norm x - τ * l2Norm x

lemma cpObjective_def {n : ℕ} (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cpObjective τ x = l1Norm x - τ * l2Norm x := by rfl

@[simp] lemma cpObjective_zero {n : ℕ} (τ : ℝ) :
    cpObjective τ (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [cpObjective_def]

/-- The unconstrained $L_1 - L_2$ objective function
$\|Ax - b\|_2^2 + \lambda(\|x\|_1 - \|x\|_2)$. -/
noncomputable def upObjective {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin p, (A.mulVec x.ofLp i - b i) ^ 2) + lam * (l1Norm x - l2Norm x)

lemma upObjective_def {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    upObjective A b lam x =
      (∑ i : Fin p, (A.mulVec x.ofLp i - b i) ^ 2) + lam * (l1Norm x - l2Norm x) := by rfl

@[simp] lemma upObjective_zero {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)
    (lam : ℝ) :
    upObjective A b lam (0 : EuclideanSpace ℝ (Fin n)) = ∑ i : Fin p, b i ^ 2 := by
  simp [upObjective_def]

/-! ### Section 2: Pair Decomposition of `EuclideanSpace ℝ (Fin (m + m))` -/

/-- Left half $u \in \mathbb{R}^m$ of a vector $x = (u, v) \in \mathbb{R}^{m+m}$. -/
def splitLeft {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + m))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ x (Fin.castAdd m i))

/-- Right half $v \in \mathbb{R}^m$ of a vector $x = (u, v) \in \mathbb{R}^{m+m}$. -/
def splitRight {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + m))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ x (Fin.natAdd m i))

/-- Concatenation $(u, v) \in \mathbb{R}^{m+m}$ of two vectors $u, v \in \mathbb{R}^m$. -/
def joinPair {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + m)) :=
  WithLp.toLp 2 (Fin.append u.ofLp v.ofLp)

@[simp] lemma splitLeft_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + m))) (i : Fin m) :
    splitLeft x i = x (Fin.castAdd m i) := by rfl

@[simp] lemma splitRight_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + m))) (i : Fin m) :
    splitRight x i = x (Fin.natAdd m i) := by rfl

@[simp] lemma joinPair_apply_castAdd {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    joinPair u v (Fin.castAdd m i) = u i := by
  simp [joinPair]

@[simp] lemma joinPair_apply_natAdd {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    joinPair u v (Fin.natAdd m i) = v i :=
  Fin.append_right u.ofLp v.ofLp i

@[simp] lemma splitLeft_joinPair {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    splitLeft (joinPair u v) = u := by
  ext i; simp

@[simp] lemma splitRight_joinPair {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    splitRight (joinPair u v) = v := by
  ext i; simp

@[simp] lemma joinPair_splitLeft_splitRight {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + m))) :
    joinPair (splitLeft x) (splitRight x) = x := by
  ext j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp
  · exact joinPair_apply_natAdd (splitLeft x) (splitRight x) i

lemma l1Norm_joinPair {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    l1Norm (joinPair u v) = l1Norm u + l1Norm v := by
  simp only [l1Norm_def, Fin.sum_univ_add, joinPair_apply_castAdd, joinPair_apply_natAdd]

lemma l2Norm_sq_joinPair {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    l2Norm (joinPair u v) ^ 2 = l2Norm u ^ 2 + l2Norm v ^ 2 := by
  simp only [l2Norm_sq_eq_sum_sq, Fin.sum_univ_add, joinPair_apply_castAdd, joinPair_apply_natAdd]

lemma l2Norm_joinPair {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    l2Norm (joinPair u v) = Real.sqrt (l2Norm u ^ 2 + l2Norm v ^ 2) := by
  rw [← l2Norm_sq_joinPair, Real.sqrt_sq (l2Norm_nonneg _)]

lemma joinPair_nonneg_iff {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    (∀ j : Fin (m + m), 0 ≤ joinPair u v j) ↔ (∀ i : Fin m, 0 ≤ u i) ∧ (∀ i : Fin m, 0 ≤ v i) := by
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa using h (Fin.castAdd m i),
           fun i ↦ by simpa using h (Fin.natAdd m i)⟩
  · rintro ⟨hu, hv⟩ j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa using hu i
    · simpa using hv i

/-! ### Section 3: Partition Reduction Matrix, RHS, and Solution Sets -/

/-- Block matrix $A = \begin{bmatrix} I_m & I_m \\ a^\top & -a^\top \end{bmatrix}$
used in the polynomial-time reduction from the partition problem. -/
def partitionMatrix {m : ℕ} (a : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + m)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases
      (Fin.addCases (fun j ↦ a j) (fun j ↦ -a j) c)
      (fun i ↦ Fin.addCases (fun j ↦ if i = j then 1 else 0) (fun j ↦ if i = j then 1 else 0) c)
      r

/-- Right-hand side vector $b = \begin{bmatrix} \mathbf{1}_m \\ 0 \end{bmatrix}$
for the partition reduction linear system. -/
def partitionRhs (m : ℕ) : Fin (m + 1) → ℝ :=
  Fin.cases 0 (fun _ ↦ 1)

@[simp] lemma partitionMatrix_zero_castAdd {m : ℕ} (a : Fin m → ℝ) (j : Fin m) :
    partitionMatrix a 0 (Fin.castAdd m j) = a j := by
  simp [partitionMatrix]

@[simp] lemma partitionMatrix_zero_natAdd {m : ℕ} (a : Fin m → ℝ) (j : Fin m) :
    partitionMatrix a 0 (j.addNat m) = -a j := by
  dsimp only [partitionMatrix, Matrix.of_apply, Fin.cases_zero]
  rw [show j.addNat m = Fin.natAdd m j from Fin.ext (by simp)]
  exact Fin.addCases_right j

@[simp] lemma partitionMatrix_succ_castAdd {m : ℕ} (a : Fin m → ℝ) (i j : Fin m) :
    partitionMatrix a i.succ (Fin.castAdd m j) = if i = j then 1 else 0 := by
  simp [partitionMatrix]

@[simp] lemma partitionMatrix_succ_natAdd {m : ℕ} (a : Fin m → ℝ) (i j : Fin m) :
    partitionMatrix a i.succ (j.addNat m) = if i = j then 1 else 0 := by
  dsimp only [partitionMatrix, Matrix.of_apply, Fin.cases_succ]
  rw [show j.addNat m = Fin.natAdd m j from Fin.ext (by simp)]
  exact Fin.addCases_right j

@[simp] lemma partitionRhs_zero (m : ℕ) : partitionRhs m 0 = 0 := by rfl

@[simp] lemma partitionRhs_succ (m : ℕ) (i : Fin m) : partitionRhs m i.succ = 1 := by rfl

lemma partitionMatrix_mulVec_joinPair_zero {m : ℕ} (a : Fin m → ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    (partitionMatrix a).mulVec (joinPair u v).ofLp 0 = ∑ j : Fin m, a j * (u j - v j) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.natAdd_eq_addNat,
    partitionMatrix_zero_castAdd, partitionMatrix_zero_natAdd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : (joinPair u v).ofLp (Fin.castAdd m j) = u j := joinPair_apply_castAdd u v j
  have hn : (joinPair u v).ofLp (j.addNat m) = v j := by
    rw [← Fin.natAdd_eq_addNat]; exact joinPair_apply_natAdd u v j
  rw [hc, hn]
  ring

lemma partitionMatrix_mulVec_joinPair_succ {m : ℕ} (a : Fin m → ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (partitionMatrix a).mulVec (joinPair u v).ofLp i.succ = u i + v i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.natAdd_eq_addNat,
    partitionMatrix_succ_castAdd, partitionMatrix_succ_natAdd, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hc : (joinPair u v).ofLp (Fin.castAdd m i) = u i := joinPair_apply_castAdd u v i
  have hn : (joinPair u v).ofLp (i.addNat m) = v i := by
    rw [← Fin.natAdd_eq_addNat]; exact joinPair_apply_natAdd u v i
  rw [hc, hn]

lemma partitionMatrix_mulVec_joinPair_eq_iff {m : ℕ} (a : Fin m → ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    (partitionMatrix a).mulVec (joinPair u v).ofLp = partitionRhs m ↔
      (∀ i : Fin m, u i + v i = 1) ∧ ∑ i : Fin m, a i * (u i - v i) = 0 := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := congr_fun h i.succ
      simpa [partitionMatrix_mulVec_joinPair_succ] using hi
    · have h0 := congr_fun h 0
      simpa [partitionMatrix_mulVec_joinPair_zero] using h0
  · rintro ⟨huv, ha⟩
    ext r
    refine Fin.cases ?_ (fun i ↦ ?_) r
    · simp [partitionMatrix_mulVec_joinPair_zero, ha]
    · simp [partitionMatrix_mulVec_joinPair_succ, huv i]

lemma sum_sq_residual_partitionMatrix_joinPair {m : ℕ} (a : Fin m → ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    (∑ k : Fin (m + 1),
      ((partitionMatrix a).mulVec (joinPair u v).ofLp k - partitionRhs m k) ^ 2) =
      (∑ i : Fin m, a i * (u i - v i)) ^ 2 + ∑ i : Fin m, (u i + v i - 1) ^ 2 := by
  rw [Fin.sum_univ_succ]
  simp [partitionMatrix_mulVec_joinPair_zero, partitionMatrix_mulVec_joinPair_succ]

/-- Solvability of the multiset partition problem for $a = (a_1, \dots, a_m) \in \mathbb{R}^m$:
there exists a bipartition $s : \mathrm{Fin}\, m \to \mathrm{Bool}$ such that
$\sum_{s_i = \mathrm{true}} a_i = \sum_{s_i = \mathrm{false}} a_i$. -/
def IsPartitionSolvable {m : ℕ} (a : Fin m → ℝ) : Prop :=
  ∃ s : Fin m → Bool, ∑ i : Fin m, a i * (if s i then (1 : ℝ) else -1) = 0

lemma isPartitionSolvable_def {m : ℕ} (a : Fin m → ℝ) :
    IsPartitionSolvable a =
      (∃ s : Fin m → Bool, ∑ i : Fin m, a i * (if s i then (1 : ℝ) else -1) = 0) := by rfl

lemma isPartitionSolvable_iff_list (ds : List ℕ) :
    IsPartitionSolvable (fun i : Fin ds.length ↦ (ds[i] : ℝ)) ↔
      ds ∈ Computability.partitionLanguage := by
  rw [Computability.mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero,
    Finset.twoWayPartitionImb_eq_zero_iff, isPartitionSolvable_def]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨Finset.univ.filter (fun i ↦ s i = true), ?_⟩
    have hsplit : ∑ i : Fin ds.length, (ds[i] : ℝ) * (if s i then (1 : ℝ) else -1) =
        (∑ i ∈ Finset.univ.filter (fun i ↦ s i = true), (ds[i] : ℝ)) -
        (∑ i ∈ (Finset.univ.filter (fun i ↦ s i = true))ᶜ, (ds[i] : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ s i = true)
        (fun i ↦ (ds[i] : ℝ) * (if s i then (1 : ℝ) else -1))]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ s i = true),
          (ds[i] : ℝ) * (if s i then (1 : ℝ) else -1) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ s i = true), (ds[i] : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(s i = true)),
          (ds[i] : ℝ) * (if s i then (1 : ℝ) else -1) =
          -(∑ i ∈ (Finset.univ.filter (fun i ↦ s i = true))ᶜ, (ds[i] : ℝ)) := by
        have hc : Finset.univ.filter (fun i : Fin ds.length ↦ ¬(s i = true)) =
            (Finset.univ.filter (fun i ↦ s i = true))ᶜ := by
          ext i; simp
        rw [hc, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      rw [h1, h2]; ring
    linarith
  · rintro ⟨E, hE⟩
    refine ⟨fun i ↦ decide (i ∈ E), ?_⟩
    have hsplit : ∑ i : Fin ds.length, (ds[i] : ℝ) * (if decide (i ∈ E) then (1 : ℝ) else -1) =
        (∑ i ∈ E, (ds[i] : ℝ)) - (∑ i ∈ Eᶜ, (ds[i] : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ E)
        (fun i ↦ (ds[i] : ℝ) * (if decide (i ∈ E) then (1 : ℝ) else -1))]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ E),
          (ds[i] : ℝ) * (if decide (i ∈ E) then (1 : ℝ) else -1) =
          ∑ i ∈ E, (ds[i] : ℝ) := by
        have hf : Finset.univ.filter (fun i : Fin ds.length ↦ i ∈ E) = E := by ext i; simp
        rw [hf]
        refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ E),
          (ds[i] : ℝ) * (if decide (i ∈ E) then (1 : ℝ) else -1) =
          -(∑ i ∈ Eᶜ, (ds[i] : ℝ)) := by
        have hf : Finset.univ.filter (fun i : Fin ds.length ↦ i ∉ E) = Eᶜ := by ext i; simp
        rw [hf, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ by
          simp only [Finset.mem_compl] at hi; simp [hi]
      rw [h1, h2]; ring
    linarith

/-- Binary support optimal set $X^* = \{(u, v) \in \mathbb{R}^m \times \mathbb{R}^m \mid
(u_i, v_i) \in \{(1, 0), (0, 1)\} \ \forall i\}$ from `\eqref{eq:Xstar_NCP}`. -/
def binarySupportSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  {p | ∀ i : Fin m, (p.1 i = 1 ∧ p.2 i = 0) ∨ (p.1 i = 0 ∧ p.2 i = 1)}

@[simp] lemma mem_binarySupportSet_iff {m : ℕ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)} :
    p ∈ binarySupportSet m ↔
      ∀ i : Fin m, (p.1 i = 1 ∧ p.2 i = 0) ∨ (p.1 i = 0 ∧ p.2 i = 1) := by rfl

/-- Optimal coordinate amplitude $c(\lambda) = \frac{1}{2}(\lambda/\sqrt{m} - \lambda + 2)$
in Lemmas 2 and 3. -/
noncomputable def optConstC (m : ℕ) (lam : ℝ) : ℝ :=
  (lam / Real.sqrt m - lam + 2) / 2

lemma optConstC_def (m : ℕ) (lam : ℝ) :
    optConstC m lam = (lam / Real.sqrt m - lam + 2) / 2 := by rfl

lemma optConstC_pos {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) :
    0 < optConstC m lam := by
  rw [optConstC_def]
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  have hdiv : 0 < lam / Real.sqrt m := div_pos hlam0 hsqrt
  linarith

/-- Optimal objective value
$g^*(\lambda) = \lambda((1 - \lambda/4)m + (\lambda/2 - 1)\sqrt{m} - \lambda/4)$
in Lemmas 2 and 3. -/
noncomputable def optValG (m : ℕ) (lam : ℝ) : ℝ :=
  lam * ((1 - lam / 4) * m + (lam / 2 - 1) * Real.sqrt m - lam / 4)

lemma optValG_def (m : ℕ) (lam : ℝ) :
    optValG m lam =
      lam * ((1 - lam / 4) * m + (lam / 2 - 1) * Real.sqrt m - lam / 4) := by rfl

/-- Scaled binary support optimal set
$Y^* = \{(u, v) \in \mathbb{R}^m \times \mathbb{R}^m \mid
(u_i, v_i) \in \{(c(\lambda), 0), (0, c(\lambda))\} \ \forall i\}$
in Lemmas 2 and 3. -/
def scaledSupportSet (m : ℕ) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  {p | ∀ i : Fin m,
    (p.1 i = optConstC m lam ∧ p.2 i = 0) ∨ (p.1 i = 0 ∧ p.2 i = optConstC m lam)}

@[simp] lemma mem_scaledSupportSet_iff {m : ℕ} {lam : ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)} :
    p ∈ scaledSupportSet m lam ↔
      ∀ i : Fin m,
        (p.1 i = optConstC m lam ∧ p.2 i = 0) ∨ (p.1 i = 0 ∧ p.2 i = optConstC m lam) := by rfl

/-! ### Section 4: Decision Problem Instances, Binary Encoding, and Languages -/

/-- A rational linear-constrained or regularized optimization decision instance `(A, b, γ)`. -/
@[ext] structure LinearOptInstance where
  /-- Number of rows of `A` and entries of `b`. -/
  rows : ℕ
  /-- Number of columns of `A` (dimension of `x`). -/
  cols : ℕ
  /-- Rational constraint/design matrix `A ∈ ℚ^{rows × cols}`. -/
  mat : Matrix (Fin rows) (Fin cols) ℚ
  /-- Rational right-hand side vector `b ∈ ℚ^{rows}`. -/
  rhs : Fin rows → ℚ
  /-- Rational objective threshold `γ ∈ ℚ`. -/
  bound : ℚ

/-- Prefix-free 2-bit delimiter encoding of a natural number `n : ℕ`. -/
def delimitNat (n : ℕ) : List Bool :=
  (Computability.encodeBinaryNat n).flatMap (fun b ↦ [true, b]) ++ [false, false]

lemma delimitNat_def (n : ℕ) :
    delimitNat n =
      (Computability.encodeBinaryNat n).flatMap (fun b ↦ [true, b]) ++ [false, false] := by rfl

/-- Prefix-free binary encoding of a signed integer `z : ℤ`. -/
def encodeSignedNat (z : ℤ) : List Bool :=
  (if z < 0 then [true] else [false]) ++ delimitNat z.natAbs

lemma encodeSignedNat_def (z : ℤ) :
    encodeSignedNat z = (if z < 0 then [true] else [false]) ++ delimitNat z.natAbs := by rfl

/-- Prefix-free binary encoding of a rational number `q : ℚ` via `(q.num, q.den)`. -/
def encodeRat (q : ℚ) : List Bool :=
  encodeSignedNat q.num ++ delimitNat q.den

lemma encodeRat_def (q : ℚ) :
    encodeRat q = encodeSignedNat q.num ++ delimitNat q.den := by rfl

/-- Canonical binary encoding of `LinearOptInstance` over `Bool`. -/
def encodeLinearOpt (inst : LinearOptInstance) : List Bool :=
  delimitNat inst.rows ++ delimitNat inst.cols ++
    ((List.finRange inst.rows).flatMap fun i ↦
      (List.finRange inst.cols).flatMap fun j ↦ encodeRat (inst.mat i j)) ++
    ((List.finRange inst.rows).flatMap fun i ↦ encodeRat (inst.rhs i)) ++
    encodeRat inst.bound

lemma encodeLinearOpt_def (inst : LinearOptInstance) :
    encodeLinearOpt inst =
      delimitNat inst.rows ++ delimitNat inst.cols ++
        ((List.finRange inst.rows).flatMap fun i ↦
          (List.finRange inst.cols).flatMap fun j ↦ encodeRat (inst.mat i j)) ++
        ((List.finRange inst.rows).flatMap fun i ↦ encodeRat (inst.rhs i)) ++
        encodeRat inst.bound := by rfl

/-- Decision language for the constrained $L_1 - \tau L_2$ problem `\eqref{eq:L1tauL2}` (`CP`). -/
def constrainedL1L2Language (τ : ℝ) : Set LinearOptInstance :=
  {inst | ∃ x : EuclideanSpace ℝ (Fin inst.cols),
    (inst.mat.map (Rat.cast : ℚ → ℝ)).mulVec x.ofLp = (fun i ↦ (inst.rhs i : ℝ)) ∧
    cpObjective τ x ≤ (inst.bound : ℝ)}

@[simp] lemma mem_constrainedL1L2Language_iff {τ : ℝ} {inst : LinearOptInstance} :
    inst ∈ constrainedL1L2Language τ ↔
      ∃ x : EuclideanSpace ℝ (Fin inst.cols),
        (inst.mat.map (Rat.cast : ℚ → ℝ)).mulVec x.ofLp = (fun i ↦ (inst.rhs i : ℝ)) ∧
        cpObjective τ x ≤ (inst.bound : ℝ) := by rfl

/-- Decision language for the nonnegative constrained $L_1 - \tau L_2$ problem
`\eqref{eq:L1tauL2_nonneg}` (`NCP`). -/
def nonnegConstrainedL1L2Language (τ : ℝ) : Set LinearOptInstance :=
  {inst | ∃ x : EuclideanSpace ℝ (Fin inst.cols),
    (inst.mat.map (Rat.cast : ℚ → ℝ)).mulVec x.ofLp = (fun i ↦ (inst.rhs i : ℝ)) ∧
    (∀ j : Fin inst.cols, 0 ≤ x j) ∧
    cpObjective τ x ≤ (inst.bound : ℝ)}

@[simp] lemma mem_nonnegConstrainedL1L2Language_iff {τ : ℝ} {inst : LinearOptInstance} :
    inst ∈ nonnegConstrainedL1L2Language τ ↔
      ∃ x : EuclideanSpace ℝ (Fin inst.cols),
        (inst.mat.map (Rat.cast : ℚ → ℝ)).mulVec x.ofLp = (fun i ↦ (inst.rhs i : ℝ)) ∧
        (∀ j : Fin inst.cols, 0 ≤ x j) ∧
        cpObjective τ x ≤ (inst.bound : ℝ) := by rfl

/-- Decision language for the unconstrained $L_1 - L_2$ problem `\eqref{eq:UP}` (`UP`). -/
def unconstrainedL1L2Language (lam : ℝ) : Set LinearOptInstance :=
  {inst | ∃ x : EuclideanSpace ℝ (Fin inst.cols),
    upObjective (inst.mat.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (inst.rhs i : ℝ)) lam x ≤
      (inst.bound : ℝ)}

@[simp] lemma mem_unconstrainedL1L2Language_iff {lam : ℝ} {inst : LinearOptInstance} :
    inst ∈ unconstrainedL1L2Language lam ↔
      ∃ x : EuclideanSpace ℝ (Fin inst.cols),
        upObjective (inst.mat.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (inst.rhs i : ℝ)) lam x ≤
          (inst.bound : ℝ) := by rfl

/-- Decision language for the nonnegative unconstrained $L_1 - L_2$ problem
`\eqref{eq:NUP}` (`NUP`). -/
def nonnegUnconstrainedL1L2Language (lam : ℝ) : Set LinearOptInstance :=
  {inst | ∃ x : EuclideanSpace ℝ (Fin inst.cols),
    (∀ j : Fin inst.cols, 0 ≤ x j) ∧
    upObjective (inst.mat.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (inst.rhs i : ℝ)) lam x ≤
      (inst.bound : ℝ)}

@[simp] lemma mem_nonnegUnconstrainedL1L2Language_iff {lam : ℝ} {inst : LinearOptInstance} :
    inst ∈ nonnegUnconstrainedL1L2Language lam ↔
      ∃ x : EuclideanSpace ℝ (Fin inst.cols),
        (∀ j : Fin inst.cols, 0 ≤ x j) ∧
        upObjective (inst.mat.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (inst.rhs i : ℝ)) lam x ≤
          (inst.bound : ℝ) := by rfl

end Papers.arxiv_2411_03216
