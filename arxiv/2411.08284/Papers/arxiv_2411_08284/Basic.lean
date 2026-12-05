module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan
   Zhou, Zheng-Hai Huang, "Dynamic thresholding algorithm with memory for linear inverse
   problems", arXiv:2411.08284, https://arxiv.org/abs/2411.08284, DOI:
   https://doi.org/10.1088/1361-6420/ad9d73. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

/-!
# Euclidean Sparsity, Restricted Isometry Constants, and Basic Pursuit Inequalities

Euclidean coordinate operations on `EuclideanSpace ℝ (Fin n)`, restricted isometry constants and
properties on `Matrix (Fin m) (Fin n) ℝ`, support-restricted Gram and transpose operator bounds,
support-constrained least-squares pursuit stability, hard-thresholding approximation bounds, and
mutual-coherence RIC bounds for Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan Zhou, and Zheng-Hai Huang,
*Dynamic Thresholding Algorithm with Memory for Linear Inverse Problems* (`arXiv:2411.08284`).

## Main declarations

* **Euclidean operations (`EuclideanSpace`)**: `support`, `restrict`, `absVec`, `hadamard`,
  `onesVec`, `indVec`, `topMagIndices`, `hardThresholdVec`, `subvec`, `topMagIndices_mono`,
  `norm_sq_restrict_le_topMagIndices`, `norm_restrict_sdiff_topMagIndices_le`,
  `subvec_mem_Icc_of_norm_eq_one`.
* **RIC, pursuit, and hard-thresholding (`Matrix`, `EuclideanSpace`)**: `Matrix.ric`,
  `Matrix.isRestrictedIsometry_ric`, `Matrix.ric_mono`, `Matrix.HasRIPOfOrder`,
  `Matrix.HasRIPOfOrder.le_rows_of_lt_cols`, `Matrix.norm_restrict_id_sub_gram_le`,
  `Matrix.norm_restrict_transpose_le`, `EuclideanSpace.IsSupportLSMinimizer`,
  `EuclideanSpace.exists_isSupportLSMinimizer`,
  `EuclideanSpace.IsSupportLSMinimizer.restrict_transpose_residual_eq_zero`,
  `EuclideanSpace.IsSupportLSMinimizer.unique_of_ric_lt_one`,
  `EuclideanSpace.IsSupportLSMinimizer.norm_sub_restrict_topMagIndices_le_sub`,
  `EuclideanSpace.IsSupportLSMinimizer.norm_sub_restrict_topMagIndices_le`,
  `EuclideanSpace.norm_sub_hardThresholdVec_le_of_support_subset`,
  `EuclideanSpace.norm_sub_hardThresholdVec_le`.
* **Coherence RIC bound and unit-column matrix (`Matrix`)**: `HasUnitCols`,
  `mutualCoherence_eq_sSup_of_hasUnitCols`, `ric_le_mul_mutualCoherence`, `unitColAugmented`,
  `hasUnitCols_unitColAugmented`, `ric_one_unitColAugmented`, `ric_unitColAugmented_le`.

## Source correspondence

Anchored to `SZZH_IOP_2024aXr.tex`:
* `\label{table-notation}`: `support`, `restrict`, `absVec`, `hadamard`, `onesVec`, `indVec`,
  `topMagIndices`, `hardThresholdVec`, `subvec`.
* `\label{def-RIC}`: `ric`, `isRestrictedIsometry_ric`, `HasRIPOfOrder`,
  `HasRIPOfOrder.le_rows_of_lt_cols`.
* `\label{lem-basic-ineq}`: `norm_restrict_id_sub_gram_le`, `norm_restrict_transpose_le`.
* `\label{lem-pursuit}`: `IsSupportLSMinimizer`, `exists_isSupportLSMinimizer`,
  `IsSupportLSMinimizer.restrict_transpose_residual_eq_zero`,
  `IsSupportLSMinimizer.unique_of_ric_lt_one`,
  `IsSupportLSMinimizer.norm_sub_restrict_topMagIndices_le`.
* `\label{lem-hard-thres}`: `norm_sub_hardThresholdVec_le`.
* `\label{rem-RIC-ND-matrix}`: `HasUnitCols`, `mutualCoherence` (from
  `PaperLib.LinearAlgebra.Matrix.Spark`), `mutualCoherence_eq_sSup_of_hasUnitCols`,
  `ric_le_mul_mutualCoherence`, `unitColAugmented`, `hasUnitCols_unitColAugmented`,
  `ric_one_unitColAugmented`, `ric_unitColAugmented_le`.

## Formalization Notes

* `\label{lem-pursuit}` (`SZZH_IOP_2024aXr.tex`, lines 229–240): The printed pursuit bound omits
  the condition $\delta_{2k} < 1$ from `[F11, Eq. (3.21)]` and `[Z20, p. 49]` (at $A = 0$ one has
  $\delta_{2k} = 1$, zeroing the denominators); `norm_sub_restrict_topMagIndices_le` includes the
  sharp hypothesis `ric A (2 * k) < 1` (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_08284

open Matrix PaperLib.Matrix

open scoped InnerProductSpace Matrix

/-! ### 1. Euclidean coordinate, Hadamard, and canonical hard-thresholding operations -/

namespace EuclideanSpace
section VectorOps
variable {n : ℕ}

/-- Coordinate support $\mathrm{supp}(u) = \{i \in \{0, \dots, n - 1\} : u_i \ne 0\}$. -/
noncomputable def support (u : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact {i ∈ Finset.univ | u i ≠ 0}
lemma support_def (u : EuclideanSpace ℝ (Fin n)) :
    support u = (by classical exact {i ∈ Finset.univ | u i ≠ 0}) := by rfl
@[simp, grind =] lemma mem_support_iff {u : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ support u ↔ u i ≠ 0 := by classical simp [support]
@[simp, grind =] lemma support_zero : support (0 : EuclideanSpace ℝ (Fin n)) = ∅ := by ext i; simp
@[simp, grind =] lemma support_neg (u : EuclideanSpace ℝ (Fin n)) : support (-u) = support u := by
  ext i; simp
lemma support_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (u : EuclideanSpace ℝ (Fin n)) :
    support (c • u) = support u := by ext i; simp [hc]
lemma support_add_subset (u v : EuclideanSpace ℝ (Fin n)) :
    support (u + v) ⊆ support u ∪ support v := fun i hi ↦ by
  rw [Finset.mem_union, mem_support_iff, mem_support_iff]
  rw [mem_support_iff, PiLp.add_apply] at hi; by_contra! h; exact hi (by simp [h.1, h.2])
lemma support_sub_subset (u v : EuclideanSpace ℝ (Fin n)) :
    support (u - v) ⊆ support u ∪ support v := by
  simpa only [sub_eq_add_neg, support_neg] using support_add_subset u (-v)

/-- Equivalence between `Matrix.IsSparseVec k u.ofLp` and `(support u).card ≤ k`. -/
theorem isSparseVec_ofLp_iff_card_support_le {k : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    Matrix.IsSparseVec k u.ofLp ↔ (support u).card ≤ k := by
  rw [Matrix.isSparseVec_iff_card_sparseSupport_le,
    show Matrix.sparseSupport u.ofLp = support u by ext i; simp]

/-- Coordinate restriction $u_\Omega \in \mathbb{R}^n$ keeping entries on $\Omega$ and zeroing
entries outside $\Omega$. -/
def restrict (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i ∈ Ω then u i else 0
lemma restrict_def (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    restrict Ω u = WithLp.toLp 2 fun i ↦ if i ∈ Ω then u i else 0 := by rfl
@[simp, grind =] lemma restrict_apply (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : restrict Ω u i = if i ∈ Ω then u i else 0 := by rfl
@[simp, grind =] lemma restrict_empty (u : EuclideanSpace ℝ (Fin n)) : restrict ∅ u = 0 := by
  ext i; simp
@[simp, grind =] lemma restrict_univ (u : EuclideanSpace ℝ (Fin n)) :
    restrict Finset.univ u = u := by ext i; simp
@[simp, grind =] lemma restrict_zero (Ω : Finset (Fin n)) :
    restrict Ω (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; simp
lemma restrict_neg (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    restrict Ω (-u) = -restrict Ω u := by ext i; by_cases hi : i ∈ Ω <;> simp [hi]
lemma restrict_add (Ω : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    restrict Ω (u + v) = restrict Ω u + restrict Ω v := by ext i; by_cases hi : i ∈ Ω <;> simp [hi]
lemma restrict_sub (Ω : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    restrict Ω (u - v) = restrict Ω u - restrict Ω v := by ext i; by_cases hi : i ∈ Ω <;> simp [hi]
lemma restrict_smul (Ω : Finset (Fin n)) (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    restrict Ω (c • u) = c • restrict Ω u := by ext i; by_cases hi : i ∈ Ω <;> simp [hi]
lemma restrict_restrict (Ω₁ Ω₂ : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    restrict Ω₁ (restrict Ω₂ u) = restrict (Ω₁ ∩ Ω₂) u := by
  ext i; by_cases h₁ : i ∈ Ω₁ <;> by_cases h₂ : i ∈ Ω₂ <;> simp [h₁, h₂]
lemma restrict_idem (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    restrict Ω (restrict Ω u) = restrict Ω u := by rw [restrict_restrict, Finset.inter_self]
@[simp, grind =] lemma support_restrict (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    support (restrict Ω u) = support u ∩ Ω := by ext i; by_cases hi : i ∈ Ω <;> simp [hi]
lemma card_support_restrict_le (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    (support (restrict Ω u)).card ≤ Ω.card := by
  rw [support_restrict]; exact Finset.card_le_card Finset.inter_subset_right
lemma ofLp_restrict_eq_vecRestrict (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    (restrict Ω u).ofLp = Matrix.vecRestrict Ω u.ofLp := by rfl

/-- Squared Euclidean norm of `restrict Ω u` equals $\sum_{i \in \Omega} u_i^2$. -/
theorem norm_sq_restrict (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    ‖restrict Ω u‖ ^ 2 = ∑ i ∈ Ω, (u i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [restrict_apply, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_mem, Finset.univ_inter]
lemma norm_restrict_le (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    ‖restrict Ω u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_restrict, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (u i)
lemma norm_restrict_mono {Ω₁ Ω₂ : Finset (Fin n)} (hΩ : Ω₁ ⊆ Ω₂)
    (u : EuclideanSpace ℝ (Fin n)) : ‖restrict Ω₁ u‖ ≤ ‖restrict Ω₂ u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_restrict, norm_sq_restrict]
    exact Finset.sum_le_sum_of_subset_of_nonneg hΩ fun i _ _ ↦ sq_nonneg (u i)

/-- Pythagorean identity $\|u_{\Omega_1 \cup \Omega_2}\|_2^2 = \|u_{\Omega_1}\|_2^2 +
\|u_{\Omega_2}\|_2^2$ for disjoint index sets. -/
theorem norm_sq_restrict_union_disjoint {Ω₁ Ω₂ : Finset (Fin n)} (hdisj : Disjoint Ω₁ Ω₂)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖restrict (Ω₁ ∪ Ω₂) u‖ ^ 2 = ‖restrict Ω₁ u‖ ^ 2 + ‖restrict Ω₂ u‖ ^ 2 := by
  rw [norm_sq_restrict, norm_sq_restrict, norm_sq_restrict, Finset.sum_union hdisj]
lemma restrict_add_restrict_compl (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    restrict Ω u + restrict Ωᶜ u = u := by ext i; by_cases hi : i ∈ Ω <;> simp [hi]
lemma norm_sq_restrict_add_compl (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    ‖restrict Ω u‖ ^ 2 + ‖restrict Ωᶜ u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← norm_sq_restrict_union_disjoint disjoint_compl_right, Finset.union_compl, restrict_univ]
lemma restrict_eq_self_of_support_subset {Ω : Finset (Fin n)} {u : EuclideanSpace ℝ (Fin n)}
    (h : support u ⊆ Ω) : restrict Ω u = u := by
  ext i; by_cases hi : i ∈ Ω
  · simp [hi]
  · simp [hi, show u i = 0 by by_contra hne; exact hi (h (mem_support_iff.mpr hne))]
@[simp, grind =] lemma restrict_eq_zero_iff {Ω : Finset (Fin n)} {u : EuclideanSpace ℝ (Fin n)} :
    restrict Ω u = 0 ↔ ∀ i ∈ Ω, u i = 0 :=
  ⟨fun h i hi ↦ by simpa [hi] using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h,
   fun h ↦ by ext i; by_cases hi : i ∈ Ω <;> simp [hi, h]⟩

/-- Entrywise absolute value $|u| = (|u_0|, \dots, |u_{n-1}|)^\top$. -/
def absVec (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ |u i|
lemma absVec_def (u : EuclideanSpace ℝ (Fin n)) : absVec u = WithLp.toLp 2 fun i ↦ |u i| := by rfl
@[simp, grind =] lemma absVec_apply (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    absVec u i = |u i| := by rfl
@[simp, grind =] lemma absVec_zero : absVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; simp
@[simp, grind =] lemma absVec_neg (u : EuclideanSpace ℝ (Fin n)) : absVec (-u) = absVec u := by
  ext i; simp
lemma absVec_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin n)) :
    absVec (c • u) = c • absVec u := by ext i; simp [abs_mul, abs_of_nonneg hc]
@[simp, grind =] lemma norm_absVec (u : EuclideanSpace ℝ (Fin n)) : ‖absVec u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]; simp [sq_abs]
lemma absVec_apply_nonneg (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) : 0 ≤ absVec u i :=
  abs_nonneg (u i)
lemma restrict_absVec (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    restrict Ω (absVec u) = absVec (restrict Ω u) := by ext i; by_cases hi : i ∈ Ω <;> simp [hi]

/-- Hadamard (entrywise) product $u \circ v = (u_0 v_0, \dots, u_{n-1} v_{n-1})^\top$. -/
def hadamard (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ u i * v i
lemma hadamard_def (u v : EuclideanSpace ℝ (Fin n)) :
    hadamard u v = WithLp.toLp 2 fun i ↦ u i * v i := by rfl
@[simp, grind =] lemma hadamard_apply (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamard u v i = u i * v i := by rfl
lemma hadamard_comm (u v : EuclideanSpace ℝ (Fin n)) : hadamard u v = hadamard v u := by
  ext i; simp [mul_comm]
@[simp, grind =] lemma hadamard_zero_left (v : EuclideanSpace ℝ (Fin n)) : hadamard 0 v = 0 := by
  ext i; simp
@[simp, grind =] lemma hadamard_zero_right (u : EuclideanSpace ℝ (Fin n)) : hadamard u 0 = 0 := by
  ext i; simp
lemma support_hadamard_subset_left (u v : EuclideanSpace ℝ (Fin n)) :
    support (hadamard u v) ⊆ support u := fun _ hi ↦
  mem_support_iff.mpr (left_ne_zero_of_mul (mem_support_iff.mp hi))
lemma support_hadamard_subset_right (u v : EuclideanSpace ℝ (Fin n)) :
    support (hadamard u v) ⊆ support v := fun _ hi ↦
  mem_support_iff.mpr (right_ne_zero_of_mul (mem_support_iff.mp hi))
lemma restrict_hadamard (Ω : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    restrict Ω (hadamard u v) = hadamard (restrict Ω u) v := by
  ext i; by_cases hi : i ∈ Ω <;> simp [hi]

/-- Hadamard multiplication by weights $w \in [0, 1]^n$ contracts the Euclidean norm. -/
theorem norm_hadamard_le_of_unit_bounds (u : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) : ‖hadamard u w‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hadamard_apply, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg (u i)) (by nlinarith [hw i])
lemma norm_restrict_hadamard_le_of_unit_bounds (Ω : Finset (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) : ‖restrict Ω (hadamard u w)‖ ≤ ‖restrict Ω u‖ := by
  rw [restrict_hadamard]; exact norm_hadamard_le_of_unit_bounds (restrict Ω u) hw

/-- All-ones vector $\mathbf{e} = (1, \dots, 1)^\top \in \mathbb{R}^n$. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ 1
lemma onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 fun _ ↦ 1 := by rfl
@[simp, grind =] lemma onesVec_apply (i : Fin n) : onesVec n i = 1 := by rfl
@[simp, grind =] lemma hadamard_onesVec (u : EuclideanSpace ℝ (Fin n)) :
    hadamard u (onesVec n) = u := by ext i; simp
@[simp, grind =] lemma onesVec_hadamard (u : EuclideanSpace ℝ (Fin n)) :
    hadamard (onesVec n) u = u := by ext i; simp

/-- Characteristic indicator vector $\mathbf{1}_\Omega \in \mathbb{R}^n$ of $\Omega$. -/
def indVec (Ω : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) := restrict Ω (onesVec n)
lemma indVec_def (Ω : Finset (Fin n)) : indVec Ω = restrict Ω (onesVec n) := by rfl
@[simp, grind =] lemma indVec_apply (Ω : Finset (Fin n)) (i : Fin n) :
    indVec Ω i = if i ∈ Ω then 1 else 0 := by simp [indVec]
@[simp, grind =] lemma hadamard_indVec (u : EuclideanSpace ℝ (Fin n)) (Ω : Finset (Fin n)) :
    hadamard u (indVec Ω) = restrict Ω u := by ext i; by_cases hi : i ∈ Ω <;> simp [hi]
/-- Coordinate sum of the indicator vector `indVec Ω` equals `Ω.card`. -/
lemma sum_indVec (Ω : Finset (Fin n)) :
    ∑ i : Fin n, indVec Ω i = (Ω.card : ℝ) := by simp [Finset.sum_ite_mem]
lemma indVec_apply_bounds (Ω : Finset (Fin n)) (i : Fin n) :
    0 ≤ indVec Ω i ∧ indVec Ω i ≤ 1 := by by_cases hi : i ∈ Ω <;> simp [hi]

/-- Canonical index-tie-broken top-$k$ magnitude index set $\mathcal{L}_k(u)$, sorting coordinates
in nonincreasing $|u_i|$ and breaking magnitude ties by smaller coordinate index $i \le j$. -/
noncomputable def topMagIndices (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical
  exact (((List.finRange n).mergeSort
    (fun i j ↦ decide (|u j| < |u i| ∨ (|u i| = |u j| ∧ i ≤ j)))).take k).toFinset
lemma topMagIndices_def (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    topMagIndices k u = (by
      classical
      exact (((List.finRange n).mergeSort
        (fun i j ↦ decide (|u j| < |u i| ∨ (|u i| = |u j| ∧ i ≤ j)))).take k).toFinset) := by rfl

private noncomputable def topMagSortedList (u : EuclideanSpace ℝ (Fin n)) : List (Fin n) := by
  classical
  exact (List.finRange n).mergeSort
    (fun i j ↦ decide (|u j| < |u i| ∨ (|u i| = |u j| ∧ i ≤ j)))
private lemma topMagIndices_eq_take (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    topMagIndices k u = ((topMagSortedList u).take k).toFinset := by rfl
private lemma topMagSortedList_spec (u : EuclideanSpace ℝ (Fin n)) :
    (topMagSortedList u).Perm (List.finRange n) ∧ (topMagSortedList u).Nodup ∧
      (topMagSortedList u).length = n ∧
      (topMagSortedList u).Pairwise (fun i j ↦ |u j| < |u i| ∨ (|u i| = |u j| ∧ i ≤ j)) := by
  classical
  have hperm : (topMagSortedList u).Perm (List.finRange n) :=
    List.mergeSort_perm (List.finRange n) _
  let le : Fin n → Fin n → Bool := fun i j ↦ decide (|u j| < |u i| ∨ (|u i| = |u j| ∧ i ≤ j))
  have htrans : ∀ a b c : Fin n, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc; simp only [le, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with hab | ⟨hab_eq, hab_le⟩ <;> rcases hbc with hbc | ⟨hbc_eq, hbc_le⟩
    · exact Or.inl (hbc.trans hab)
    · exact Or.inl (hbc_eq ▸ hab)
    · exact Or.inl (hab_eq.symm ▸ hbc)
    · exact Or.inr ⟨hab_eq.trans hbc_eq, hab_le.trans hbc_le⟩
  have htotal : ∀ a b : Fin n, (le a b || le b a) = true := by
    intro a b; simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy |u a| |u b| with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact (le_total a b).elim (fun h ↦ Or.inl (Or.inr ⟨heq, h⟩))
        (fun h ↦ Or.inr (Or.inr ⟨heq.symm, h⟩))
    · exact Or.inl (Or.inl hgt)
  refine ⟨hperm, hperm.nodup_iff.mpr (List.nodup_finRange n),
    hperm.length_eq.trans List.length_finRange, ?_⟩
  simpa only [topMagSortedList, le, decide_eq_true_eq] using
    List.pairwise_mergeSort htrans htotal (List.finRange n)

@[simp, grind =] lemma card_topMagIndices (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    (topMagIndices k u).card = min k n := by
  obtain ⟨_, hnd, hlen, _⟩ := topMagSortedList_spec u
  rw [topMagIndices_eq_take, List.toFinset_card_of_nodup hnd.take, List.length_take, hlen]
lemma card_topMagIndices_eq_of_le {k : ℕ} (hk : k ≤ n) (u : EuclideanSpace ℝ (Fin n)) :
    (topMagIndices k u).card = k := by rw [card_topMagIndices, Nat.min_eq_left hk]
lemma card_topMagIndices_le (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    (topMagIndices k u).card ≤ k := by rw [card_topMagIndices]; exact Nat.min_le_left k n
@[simp, grind =] lemma topMagIndices_zero_left (u : EuclideanSpace ℝ (Fin n)) :
    topMagIndices 0 u = ∅ := by rw [topMagIndices_eq_take]; simp
lemma topMagIndices_of_ge {k : ℕ} (hk : n ≤ k) (u : EuclideanSpace ℝ (Fin n)) :
    topMagIndices k u = Finset.univ := by
  obtain ⟨hperm, _, hlen, _⟩ := topMagSortedList_spec u
  rw [topMagIndices_eq_take, List.take_of_length_le (hlen.trans_le hk)]
  ext i; simp [hperm.mem_iff.mpr (List.mem_finRange i)]

/-- Nesting $\mathcal{L}_{k_1}(u) \subseteq \mathcal{L}_{k_2}(u)$ whenever $k_1 \le k_2$. -/
theorem topMagIndices_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u : EuclideanSpace ℝ (Fin n)) :
    topMagIndices k₁ u ⊆ topMagIndices k₂ u := fun _ hi ↦ by
  rw [topMagIndices_eq_take, List.mem_toFinset] at hi ⊢
  exact (List.take_sublist_take_left hk).subset hi

/-- Coordinates inside `topMagIndices k u` dominate coordinates outside it in magnitude. -/
theorem abs_le_of_mem_topMagIndices {k : ℕ} {u : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hi : i ∈ topMagIndices k u) (hj : j ∉ topMagIndices k u) : |u j| ≤ |u i| := by
  obtain ⟨hperm, _, _, hpair⟩ := topMagSortedList_spec u
  rw [topMagIndices_eq_take, List.mem_toFinset] at hi hj
  have hj_mem : j ∈ (topMagSortedList u).take k ++ (topMagSortedList u).drop k := by
    rw [List.take_append_drop]; exact hperm.mem_iff.mpr (List.mem_finRange j)
  rw [← List.take_append_drop k (topMagSortedList u), List.pairwise_append] at hpair
  exact (hpair.2.2 i hi j ((List.mem_append.mp hj_mem).resolve_left hj)).elim
    le_of_lt fun h ↦ h.1.symm.le

/-- `topMagIndices k u` satisfies `Matrix.IsTopMagnitudeSupport k u.ofLp`. -/
theorem isTopMagnitudeSupport_topMagIndices (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.IsTopMagnitudeSupport k u.ofLp (topMagIndices k u) :=
  Matrix.isTopMagnitudeSupport_iff.mpr
    ⟨by simp [card_topMagIndices], fun _ hi _ hj ↦ abs_le_of_mem_topMagIndices hi hj⟩

private lemma sum_sq_sdiff_topMagIndices_le {k : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ k)
    (u : EuclideanSpace ℝ (Fin n)) :
    (∑ j ∈ S \ topMagIndices k u, (u j) ^ 2) ≤ ∑ i ∈ topMagIndices k u \ S, (u i) ^ 2 := by
  let L := topMagIndices k u
  by_cases hemp : S \ L = ∅
  · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_le_L : S.card ≤ L.card := by
    dsimp only [L]; rw [card_topMagIndices]; exact le_min hS (by simpa using S.card_le_univ)
  have hcard_sdiff : (S \ L).card ≤ (L \ S).card := by
    have h₁ := Finset.card_sdiff_add_card_inter S L
    have h₂ := Finset.card_sdiff_add_card_inter L S
    rw [Finset.inter_comm L S] at h₂; omega
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (S \ L) (fun j ↦ (u j) ^ 2)
    (Finset.nonempty_iff_ne_empty.mpr hemp)
  refine ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
    (nsmul_le_nsmul_left (sq_nonneg (u j₀)) hcard_sdiff)).trans <|
    Finset.card_nsmul_le_sum (L \ S) (fun i ↦ (u i) ^ 2) ((u j₀) ^ 2) fun i hi ↦ ?_
  rw [← sq_abs (u j₀), ← sq_abs (u i)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_le_of_mem_topMagIndices (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj₀).2) 2

/-- Set-difference $\ell_2$ dominance $\|u_{S \setminus \mathcal{L}_k(u)}\|_2 \le
\|u_{\mathcal{L}_k(u) \setminus S}\|_2$ for $|S| \le k$. -/
theorem norm_restrict_sdiff_topMagIndices_le {k : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ k)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖restrict (S \ topMagIndices k u) u‖ ≤ ‖restrict (topMagIndices k u \ S) u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_restrict, norm_sq_restrict]; exact sum_sq_sdiff_topMagIndices_le hS u

/-- Squared-norm optimality of `topMagIndices k u` among index sets of size at most $k$. -/
theorem norm_sq_restrict_le_topMagIndices {k : ℕ} {T : Finset (Fin n)} (hT : T.card ≤ k)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖restrict T u‖ ^ 2 ≤ ‖restrict (topMagIndices k u) u‖ ^ 2 := by
  let L := topMagIndices k u
  have h₁ := norm_sq_restrict_union_disjoint (Finset.disjoint_sdiff_inter T L) u
  have h₂ := norm_sq_restrict_union_disjoint (Finset.disjoint_sdiff_inter L T) u
  rw [Finset.sdiff_union_inter] at h₁ h₂; rw [Finset.inter_comm L T] at h₂
  have hsdiff : ‖restrict (T \ L) u‖ ^ 2 ≤ ‖restrict (L \ T) u‖ ^ 2 := by
    rw [norm_sq_restrict, norm_sq_restrict]; exact sum_sq_sdiff_topMagIndices_le hT u
  linarith
lemma norm_restrict_le_topMagIndices {k : ℕ} {T : Finset (Fin n)} (hT : T.card ≤ k)
    (u : EuclideanSpace ℝ (Fin n)) : ‖restrict T u‖ ≤ ‖restrict (topMagIndices k u) u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_restrict_le_topMagIndices hT u)

/-- Uniqueness of `topMagIndices k u` under a strict magnitude gap across the boundary of $S$. -/
theorem topMagIndices_eq_of_strict_gap {k : ℕ} {S : Finset (Fin n)} {u : EuclideanSpace ℝ (Fin n)}
    (hcard : S.card = k) (hgap : ∀ i ∈ S, ∀ j ∉ S, |u j| < |u i|) :
    topMagIndices k u = S := by
  have hL_card : (topMagIndices k u).card = S.card := by
    rw [card_topMagIndices_eq_of_le (hcard ▸ by simpa using S.card_le_univ), hcard]
  refine Finset.eq_of_subset_of_card_le (fun j hjL ↦ ?_) hL_card.ge
  by_contra hjS
  obtain ⟨i, hiS, hiL⟩ := Finset.not_subset.mp fun hsub ↦
    hjS ((Finset.eq_of_subset_of_card_le hsub hL_card.le) ▸ hjL)
  exact (not_le_of_gt (hgap i hiS j hjS)) (abs_le_of_mem_topMagIndices hjL hiL)

/-- When $k \le |\mathrm{supp}(u)|$, every index in `topMagIndices k u` belongs to `support u`. -/
theorem topMagIndices_subset_support_of_le_card_support {k : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hk : k ≤ (support u).card) : topMagIndices k u ⊆ support u := fun j hjL ↦ by
  by_contra hj_supp
  have huj : u j = 0 := not_not.mp (mt mem_support_iff.mpr hj_supp)
  have hL_card : (topMagIndices k u).card = k :=
    card_topMagIndices_eq_of_le (hk.trans (by simpa using (support u).card_le_univ)) u
  obtain ⟨i, hi_supp, hi_notL⟩ := Finset.not_subset.mp fun hsub ↦ by
    have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨j, hjL, hj_supp⟩); omega
  have hle := abs_le_of_mem_topMagIndices hjL hi_notL
  rw [huj, abs_zero] at hle; linarith [abs_pos.mpr (mem_support_iff.mp hi_supp)]
lemma restrict_topMagIndices_eq_self_of_card_support_le {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : (support x).card ≤ k) : restrict (topMagIndices k x) x = x := by
  have hle := norm_sq_restrict_le_topMagIndices hx x
  rw [restrict_eq_self_of_support_subset Finset.Subset.rfl] at hle
  have hpy := norm_sq_restrict_add_compl (topMagIndices k x) x
  have hc0 : restrict (topMagIndices k x)ᶜ x = 0 := norm_eq_zero.mp <|
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  simpa only [hc0, add_zero] using restrict_add_restrict_compl (topMagIndices k x) x

/-- Canonical hard-thresholding operator $\mathcal{H}_k(u) = u_{\mathcal{L}_k(u)}$. -/
noncomputable def hardThresholdVec (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := restrict (topMagIndices k u) u
lemma hardThresholdVec_def (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    hardThresholdVec k u = restrict (topMagIndices k u) u := by rfl
@[simp, grind =] lemma hardThresholdVec_apply (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hardThresholdVec k u i = if i ∈ topMagIndices k u then u i else 0 := by rfl
@[simp, grind =] lemma hardThresholdVec_zero (k : ℕ) :
    hardThresholdVec k (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [hardThresholdVec_def, restrict_zero]
lemma support_hardThresholdVec_subset (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    support (hardThresholdVec k u) ⊆ topMagIndices k u := by
  rw [hardThresholdVec_def, support_restrict]; exact Finset.inter_subset_right
lemma card_support_hardThresholdVec_le (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    (support (hardThresholdVec k u)).card ≤ k :=
  (Finset.card_le_card (support_hardThresholdVec_subset k u)).trans (card_topMagIndices_le k u)
lemma hardThresholdVec_eq_self_of_card_support_le {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : (support x).card ≤ k) : hardThresholdVec k x = x :=
  restrict_topMagIndices_eq_self_of_card_support_le hx

/-- Ordered $k$-dimensional subvector extracting coordinates of $u$ on $\Omega$ ($0$ if
$|\Omega| \ne k$). -/
noncomputable def subvec (k : ℕ) (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun t : Fin k ↦ if h : Ω.card = k then u (Ω.orderEmbOfFin h t) else 0
lemma subvec_def (k : ℕ) (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    subvec k Ω u =
      WithLp.toLp 2 fun t : Fin k ↦ if h : Ω.card = k then u (Ω.orderEmbOfFin h t) else 0 := by rfl
lemma subvec_apply_of_card_eq {k : ℕ} {Ω : Finset (Fin n)} (h : Ω.card = k)
    (u : EuclideanSpace ℝ (Fin n)) (t : Fin k) :
    subvec k Ω u t = u (Ω.orderEmbOfFin h t) := by simp [subvec, h]
@[simp, grind =] lemma subvec_zero (k : ℕ) (Ω : Finset (Fin n)) :
    subvec k Ω (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext t; by_cases h : Ω.card = k <;> simp [subvec, h]
lemma subvec_absVec (k : ℕ) (Ω : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    subvec k Ω (absVec u) = absVec (subvec k Ω u) := by
  ext t; by_cases h : Ω.card = k <;> simp [subvec, h]
lemma subvec_smul (k : ℕ) (Ω : Finset (Fin n)) (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    subvec k Ω (c • u) = c • subvec k Ω u := by
  ext t; by_cases h : Ω.card = k <;> simp [subvec, h]

/-- When `Ω.card = k`, `subvec k Ω u` has the same Euclidean norm as `restrict Ω u`. -/
theorem norm_subvec_of_card_eq {k : ℕ} {Ω : Finset (Fin n)} (h : Ω.card = k)
    (u : EuclideanSpace ℝ (Fin n)) : ‖subvec k Ω u‖ = ‖restrict Ω u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, norm_sq_restrict, ← Finset.sum_coe_sort Ω (fun j ↦ (u j) ^ 2)]
  simp_rw [subvec_apply_of_card_eq h, ← Finset.coe_orderIsoOfFin_apply Ω h]
  exact Equiv.sum_comp (Ω.orderIsoOfFin h).toEquiv fun j : Ω ↦ (u j.1) ^ 2

/-- When `Ω.card = k`, the coordinate sum of `subvec k Ω u` equals $\sum_{j \in \Omega} u_j$. -/
theorem sum_subvec_of_card_eq {k : ℕ} {Ω : Finset (Fin n)} (h : Ω.card = k)
    (u : EuclideanSpace ℝ (Fin n)) : ∑ t : Fin k, subvec k Ω u t = ∑ j ∈ Ω, u j := by
  rw [← Finset.sum_coe_sort Ω (fun j ↦ u j)]
  simp_rw [subvec_apply_of_card_eq h, ← Finset.coe_orderIsoOfFin_apply Ω h]
  exact Equiv.sum_comp (Ω.orderIsoOfFin h).toEquiv fun j : Ω ↦ u j.1

/-- If `Ω.card = k`, $u \ge 0$ on $\Omega$, and `‖restrict Ω u‖ = 1`, every entry of
`subvec k Ω u` lies in $[0, 1]$. -/
theorem subvec_mem_Icc_of_norm_eq_one {k : ℕ} {Ω : Finset (Fin n)} (hcard : Ω.card = k)
    {u : EuclideanSpace ℝ (Fin n)} (hnn : ∀ j ∈ Ω, 0 ≤ u j) (hnorm : ‖restrict Ω u‖ = 1)
    (t : Fin k) : subvec k Ω u t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [subvec_apply_of_card_eq hcard]
  let j := Ω.orderEmbOfFin hcard t
  have hj : j ∈ Ω := Ω.orderEmbOfFin_mem hcard t
  have hsum : ∑ i ∈ Ω, (u i) ^ 2 = 1 := by
    simpa only [one_pow] using (norm_sq_restrict Ω u).symm.trans (congrArg (· ^ 2) hnorm)
  have hsq_le : (u j) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) hj).trans_eq hsum
  exact ⟨hnn j hj, by nlinarith [hnn j hj]⟩

end VectorOps
end EuclideanSpace

/-! ### 2. Restricted Isometry Constant, RIP of order $k$, and pursuit/thresholding bounds -/

namespace Matrix

open _root_.Matrix
section RICAndBasicIneq
variable {m n : ℕ}

private lemma bddBelow_isRestrictedIsometry (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    BddBelow {δ : ℝ | A.IsRestrictedIsometry k δ} := ⟨0, fun _ h ↦ h.delta_nonneg⟩

private lemma nonempty_isRestrictedIsometry (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    {δ : ℝ | A.IsRestrictedIsometry k δ}.Nonempty := by
  let M : ℝ := max 1 (∑ i : Fin m, vecL2NormSq (A i))
  refine ⟨M, isRestrictedIsometry_iff.mpr ⟨zero_le_one.trans (le_max_left _ _), fun v _ ↦ ?_⟩⟩
  have hv_nn : 0 ≤ vecL2NormSq v := vecL2NormSq_nonneg v
  have h1M : 1 ≤ M := le_max_left _ _
  have hrow : ∀ i : Fin m, (A.mulVec v i) ^ 2 ≤ vecL2NormSq (A i) * vecL2NormSq v := fun i ↦ by
    simpa only [mulVec, sq_abs, mul_pow, sq_vecL2Norm] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_vecL2Norm_mul (A i) v) 2
  refine ⟨(mul_nonpos_of_nonpos_of_nonneg (by linarith) hv_nn).trans (vecL2NormSq_nonneg _),
    (Finset.sum_le_sum fun i _ ↦ hrow i).trans ?_⟩
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) hv_nn

private lemma isClosed_isRestrictedIsometry (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    IsClosed {δ : ℝ | A.IsRestrictedIsometry k δ} := by
  have heq : {δ : ℝ | A.IsRestrictedIsometry k δ} =
      Set.Ici 0 ∩ ⋂ v : {v : Fin n → ℝ // IsSparseVec k v},
        ({δ : ℝ | (1 - δ) * vecL2NormSq v.1 ≤ vecL2NormSq (A *ᵥ v.1)} ∩
          {δ : ℝ | vecL2NormSq (A *ᵥ v.1) ≤ (1 + δ) * vecL2NormSq v.1}) := by
    ext δ; simp only [Set.mem_ofPred_eq, isRestrictedIsometry_iff, Set.mem_inter_iff, Set.mem_Ici,
      Set.mem_iInter, Subtype.forall]
  rw [heq]
  exact isClosed_Ici.inter <| isClosed_iInter fun _ ↦
    (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le continuous_const (by fun_prop))

/-- The $k$-th order Restricted Isometry Constant (RIC) $\delta_k(A)$ of
$A \in \mathbb{R}^{m \times n}$. -/
noncomputable def ric (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : ℝ :=
  sInf {δ : ℝ | A.IsRestrictedIsometry k δ}
lemma ric_def (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ric A k = sInf {δ : ℝ | A.IsRestrictedIsometry k δ} := by rfl

/-- Attainment of `Matrix.IsRestrictedIsometry` at `ric A k`. -/
theorem isRestrictedIsometry_ric (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    A.IsRestrictedIsometry k (ric A k) :=
  (isClosed_isRestrictedIsometry A k).csInf_mem
    (nonempty_isRestrictedIsometry A k) (bddBelow_isRestrictedIsometry A k)
lemma ric_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : 0 ≤ ric A k :=
  (isRestrictedIsometry_ric A k).delta_nonneg
lemma ric_le_of_isRestrictedIsometry {A : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} {δ : ℝ}
    (h : A.IsRestrictedIsometry k δ) : ric A k ≤ δ := csInf_le (bddBelow_isRestrictedIsometry A k) h

/-- Lower quadratic RIC bound $(1 - \delta_k)\|x\|_2^2 \le \|A x\|_2^2$ for $k$-sparse $x$. -/
theorem one_sub_ric_mul_norm_sq_le (A : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : (EuclideanSpace.support x).card ≤ k) :
    (1 - ric A k) * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact (isRestrictedIsometry_ric A k).lower_bound
    (EuclideanSpace.isSparseVec_ofLp_iff_card_support_le.mpr hx)

/-- Upper quadratic RIC bound $\|A x\|_2^2 \le (1 + \delta_k)\|x\|_2^2$ for $k$-sparse $x$. -/
theorem norm_sq_toEuclideanLin_le_one_add_ric (A : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : (EuclideanSpace.support x).card ≤ k) :
    ‖A.toEuclideanLin x‖ ^ 2 ≤ (1 + ric A k) * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact (isRestrictedIsometry_ric A k).upper_bound
    (EuclideanSpace.isSparseVec_ofLp_iff_card_support_le.mpr hx)
lemma norm_toEuclideanLin_le_sqrt_one_add_ric (A : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : (EuclideanSpace.support x).card ≤ k) :
    ‖A.toEuclideanLin x‖ ≤ Real.sqrt (1 + ric A k) * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by linarith [ric_nonneg A k])]
  exact norm_sq_toEuclideanLin_le_one_add_ric A hx
lemma sqrt_one_sub_ric_mul_norm_le {A : Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    (hric : ric A k ≤ 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : (EuclideanSpace.support x).card ≤ k) :
    Real.sqrt (1 - ric A k) * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hric)]
  exact one_sub_ric_mul_norm_sq_le A hx
@[simp, grind =] lemma ric_zero_right (A : Matrix (Fin m) (Fin n) ℝ) : ric A 0 = 0 := by
  refine le_antisymm (ric_le_of_isRestrictedIsometry (isRestrictedIsometry_iff.mpr ⟨le_rfl, ?_⟩))
    (ric_nonneg A 0)
  rintro v ⟨S, hS, hv0⟩
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
  have hv : v = 0 := funext fun j ↦ hv0 j (by simp [hS0]); simp [hv]

/-- Monotonicity $k_1 \le k_2 \implies \delta_{k_1}(A) \le \delta_{k_2}(A)$. -/
theorem ric_mono (A : Matrix (Fin m) (Fin n) ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ric A k₁ ≤ ric A k₂ :=
  ric_le_of_isRestrictedIsometry ((isRestrictedIsometry_ric A k₂).mono hk le_rfl)

/-- Restricted Isometry Property (RIP) of order $k$: $\delta_k(A) < 1$. -/
def HasRIPOfOrder (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Prop := ric A k < 1
lemma hasRIPOfOrder_def (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    HasRIPOfOrder A k = (ric A k < 1) := by rfl
@[simp, grind =] lemma hasRIPOfOrder_iff {A : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} :
    HasRIPOfOrder A k ↔ ric A k < 1 := by rfl
lemma HasRIPOfOrder.mono {A : Matrix (Fin m) (Fin n) ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasRIPOfOrder A k₂) : HasRIPOfOrder A k₁ := (ric_mono A hk).trans_lt h

/-- For an underdetermined matrix ($m < n$), the RIP of order $k$ implies $k \le m$. -/
theorem HasRIPOfOrder.le_rows_of_lt_cols {A : Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    (hmn : m < n) (hrip : HasRIPOfOrder A k) : k ≤ m := by
  have hk_sp : ((k + 1 : ℕ) : ℕ∞) ≤ A.spark := le_spark_iff.mpr fun v hv hAv ↦ by
    have hnot : ¬ IsSparseVec k v := fun hsp ↦ by
      have hlow := (isRestrictedIsometry_ric A k).lower_bound hsp
      rw [hAv, vecL2NormSq_zero] at hlow
      have hv_pos : 0 < vecL2NormSq v :=
        lt_of_le_of_ne (vecL2NormSq_nonneg v) (Ne.symm (mt vecL2NormSq_eq_zero_iff.mp hv))
      linarith [mul_pos (sub_pos.mpr hrip) hv_pos]
    rw [isSparseVec_iff_card_sparseSupport_le, not_le] at hnot
    have hnc : (Function.support v).ncard = (sparseSupport v).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext j; simp
    rw [hnc]; exact_mod_cast hnot
  have hsp_le := A.spark_le_card_add_one (by simpa using hmn)
  rw [Fintype.card_fin] at hsp_le
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := hk_sp.trans (by exact_mod_cast hsp_le)
  exact Nat.succ_le_succ_iff.mp (by exact_mod_cast hle)

/-- Support-restricted Gram perturbation bound $\|((I - A^\top A) u)_W\|_2 \le \delta_s(A)\,\|u\|_2$
when $|W \cup \mathrm{supp}(u)| \le s$. -/
theorem norm_restrict_id_sub_gram_le (A : Matrix (Fin m) (Fin n) ℝ) {s : ℕ}
    {W : Finset (Fin n)} {u : EuclideanSpace ℝ (Fin n)}
    (hW : (W ∪ EuclideanSpace.support u).card ≤ s) :
    ‖EuclideanSpace.restrict W (u - Aᵀ.toEuclideanLin (A.toEuclideanLin u))‖ ≤
      ric A s * ‖u‖ := by
  set J : Finset (Fin n) := W ∪ EuclideanSpace.support u
  have huJ : ∀ j ∉ J, u.ofLp j = 0 := fun j hj ↦ by
    by_contra hne; exact hj (Finset.mem_union_right W (EuclideanSpace.mem_support_iff.mpr hne))
  have hpoint :
      (EuclideanSpace.restrict W (u - Aᵀ.toEuclideanLin (A.toEuclideanLin u))).ofLp =
        -vecRestrict W (vecRestrict J (Aᵀ *ᵥ (A *ᵥ u.ofLp)) - u.ofLp) := by
    ext j; simp only [EuclideanSpace.restrict_apply, PiLp.sub_apply, Matrix.toLpLin_apply,
      Pi.neg_apply, vecRestrict_apply, Pi.sub_apply]
    by_cases hjW : j ∈ W
    · have hjJ : j ∈ J := Finset.mem_union_left _ hjW; simp only [hjW, hjJ, ↓reduceIte]; ring
    · simp [hjW]
  have hlhs : ‖EuclideanSpace.restrict W (u - Aᵀ.toEuclideanLin (A.toEuclideanLin u))‖ =
      vecL2Norm (EuclideanSpace.restrict W (u - Aᵀ.toEuclideanLin (A.toEuclideanLin u))).ofLp :=
    (vecL2Norm_eq_norm_toLp _).symm
  rw [hlhs, hpoint, vecL2Norm_neg, ← vecL2Norm_eq_norm_toLp u.ofLp]
  exact (vecL2Norm_vecRestrict_le W _).trans
    ((isRestrictedIsometry_ric A s).vecL2Norm_vecRestrict_gram_sub_le hW huJ)

/-- Support-restricted transpose bound $\|(A^\top v)_W\|_2 \le \sqrt{1 + \delta_s(A)}\,\|v\|_2$
when $|W| \le s$. -/
theorem norm_restrict_transpose_le (A : Matrix (Fin m) (Fin n) ℝ) {s : ℕ}
    {W : Finset (Fin n)} (hW : W.card ≤ s) (v : EuclideanSpace ℝ (Fin m)) :
    ‖EuclideanSpace.restrict W (Aᵀ.toEuclideanLin v)‖ ≤ Real.sqrt (1 + ric A s) * ‖v‖ := by
  have hlhs : ‖EuclideanSpace.restrict W (Aᵀ.toEuclideanLin v)‖ =
      vecL2Norm (vecRestrict W (Aᵀ *ᵥ v.ofLp)) := (vecL2Norm_eq_norm_toLp _).symm
  rw [hlhs, ← vecL2Norm_eq_norm_toLp v.ofLp]
  exact (isRestrictedIsometry_ric A s).vecL2Norm_vecRestrict_transpose_mulVec_le hW v.ofLp

end RICAndBasicIneq
end Matrix

namespace EuclideanSpace
open Matrix
section SupportLeastSquaresAndHardThreshold
variable {m n : ℕ}

private lemma inner_toEuclideanLin_right (A : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪r, A.toEuclideanLin u⟫_ℝ = ⟪Aᵀ.toEuclideanLin r, u⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Optimality predicate for $u^* \in \arg\min_{u} \{\|y - A u\|_2^2 : \mathrm{supp}(u) \subseteq
\Omega\}$. -/
def IsSupportLSMinimizer (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (Ω : Finset (Fin n)) (uStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  support uStar ⊆ Ω ∧ ∀ u : EuclideanSpace ℝ (Fin n), support u ⊆ Ω →
    ‖y - A.toEuclideanLin uStar‖ ^ 2 ≤ ‖y - A.toEuclideanLin u‖ ^ 2
lemma isSupportLSMinimizer_def (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (Ω : Finset (Fin n)) (uStar : EuclideanSpace ℝ (Fin n)) :
    IsSupportLSMinimizer A y Ω uStar =
      (support uStar ⊆ Ω ∧ ∀ u : EuclideanSpace ℝ (Fin n), support u ⊆ Ω →
        ‖y - A.toEuclideanLin uStar‖ ^ 2 ≤ ‖y - A.toEuclideanLin u‖ ^ 2) := by rfl
@[simp, grind =] lemma isSupportLSMinimizer_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {Ω : Finset (Fin n)} {uStar : EuclideanSpace ℝ (Fin n)} :
    IsSupportLSMinimizer A y Ω uStar ↔
      support uStar ⊆ Ω ∧ ∀ u : EuclideanSpace ℝ (Fin n), support u ⊆ Ω →
        ‖y - A.toEuclideanLin uStar‖ ^ 2 ≤ ‖y - A.toEuclideanLin u‖ ^ 2 := by rfl

/-- Unconditional existence of a support-constrained least-squares minimizer on $\Omega$. -/
theorem exists_isSupportLSMinimizer (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (Ω : Finset (Fin n)) :
    ∃ uStar : EuclideanSpace ℝ (Fin n), IsSupportLSMinimizer A y Ω uStar := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {u | ∀ i ∉ Ω, u i = 0}, zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      smul_mem' := fun c _ ha i hi ↦ by simp [ha i hi] }
  have hmem_U : ∀ u : EuclideanSpace ℝ (Fin n), u ∈ U ↔ support u ⊆ Ω := fun u ↦
    ⟨fun hu i hi ↦ by by_contra hnot; exact (mem_support_iff.mp hi) (hu i hnot),
     fun hu i hi ↦ by by_contra hne; exact hi (hu (mem_support_iff.mpr hne))⟩
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := U.map A.toEuclideanLin
  have hp_mem : K.starProjection y ∈ K := K.starProjection_apply_mem y
  obtain ⟨uStar, huStarU, huStarA⟩ := Submodule.mem_map.mp hp_mem
  refine ⟨uStar, (hmem_U uStar).mp huStarU, fun u hu ↦ ?_⟩
  have horth : ⟪y - K.starProjection y, K.starProjection y - A.toEuclideanLin u⟫_ℝ = 0 :=
    K.starProjection_inner_eq_zero y _
      (K.sub_mem hp_mem (Submodule.mem_map_of_mem ((hmem_U u).mpr hu)))
  rw [huStarA, show y - A.toEuclideanLin u =
    (y - K.starProjection y) + (K.starProjection y - A.toEuclideanLin u) by abel,
    norm_add_sq_real, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Normal equations $(A^\top (y - A u^*))_\Omega = 0$ for support-constrained least squares. -/
theorem IsSupportLSMinimizer.restrict_transpose_residual_eq_zero
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)} {Ω : Finset (Fin n)}
    {uStar : EuclideanSpace ℝ (Fin n)} (hu : IsSupportLSMinimizer A y Ω uStar) :
    restrict Ω (Aᵀ.toEuclideanLin (y - A.toEuclideanLin uStar)) = 0 := by
  rw [restrict_eq_zero_iff]; intro i hi
  let r := y - A.toEuclideanLin uStar; let g := Aᵀ.toEuclideanLin r
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  let b := ‖A.toEuclideanLin ei‖ ^ 2
  have hb1 : 0 < b + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos
  let t := g i / (b + 1)
  have hsupp : support (uStar + t • ei) ⊆ Ω := fun j hj ↦ by
    rcases Finset.mem_union.mp (support_add_subset uStar (t • ei) hj) with hj₁ | hj₂
    · exact hu.1 hj₁
    · rw [mem_support_iff, PiLp.smul_apply, PiLp.single_apply] at hj₂
      by_cases hji : j = i <;> [exact hji ▸ hi; simp [hji] at hj₂]
  have hsub : y - A.toEuclideanLin (uStar + t • ei) = r - t • A.toEuclideanLin ei := by
    dsimp only [r]; rw [map_add, map_smul, sub_add_eq_sub_sub]
  have hinner : ⟪r, A.toEuclideanLin ei⟫_ℝ = g i := by
    rw [inner_toEuclideanLin_right]; simp [g, ei, PiLp.inner_apply, PiLp.single_apply]
  have hexp : ‖y - A.toEuclideanLin (uStar + t • ei)‖ ^ 2 =
      ‖r‖ ^ 2 - 2 * t * g i + t ^ 2 * b := by
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, hinner, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; dsimp only [b]; ring
  have hquad : 2 * t * g i ≤ t ^ 2 * b := by linarith [hu.2 (uStar + t • ei) hsupp, hexp]
  have hmul := mul_le_mul_of_nonneg_right hquad (sq_nonneg (b + 1))
  have hid : (t ^ 2 * b - 2 * t * g i) * (b + 1) ^ 2 = -(b + 2) * (g i) ^ 2 := by
    dsimp only [t]; field_simp [hb1.ne']; ring
  exact sq_eq_zero_iff.mp <| le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith [hid] : (b + 2) * (g i) ^ 2 ≤ 0)
      (by linarith [sq_nonneg ‖A.toEuclideanLin ei‖])) (sq_nonneg (g i))

/-- Uniqueness of the support-constrained least-squares minimizer under $|\Omega| \le k$ and
$\delta_k(A) < 1$. -/
theorem IsSupportLSMinimizer.unique_of_ric_lt_one {k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)} {Ω : Finset (Fin n)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n)} (hΩ : Ω.card ≤ k) (hrip : ric A k < 1)
    (hu₁ : IsSupportLSMinimizer A y Ω u₁) (hu₂ : IsSupportLSMinimizer A y Ω u₂) :
    u₁ = u₂ := by
  let d := u₁ - u₂
  have hd_supp : support d ⊆ Ω :=
    (support_sub_subset u₁ u₂).trans (Finset.union_subset hu₁.1 hu₂.1)
  have hnorm_eq : restrict Ω (Aᵀ.toEuclideanLin (A.toEuclideanLin d)) = 0 := by
    have hsub := congrArg₂ (· - ·)
      hu₂.restrict_transpose_residual_eq_zero hu₁.restrict_transpose_residual_eq_zero
    have hlin : (y - A.toEuclideanLin u₂) - (y - A.toEuclideanLin u₁) = A.toEuclideanLin d := by
      simp [d, map_sub]
    rwa [← restrict_sub, ← map_sub, hlin, sub_self] at hsub
  have hAd_sq : ‖A.toEuclideanLin d‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_right, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ Ω
    · simp [restrict_eq_zero_iff.mp hnorm_eq j hj]
    · simp [show d j = 0 by by_contra hne; exact hj (hd_supp (mem_support_iff.mpr hne))]
  have hlow := one_sub_ric_mul_norm_sq_le A ((Finset.card_le_card hd_supp).trans hΩ)
  rw [hAd_sq] at hlow
  exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    le_antisymm (nonpos_of_mul_nonpos_right hlow (sub_pos.mpr hrip)) (sq_nonneg _)

/-- Residual form of the pursuit error bound under $\delta_{2k}(A) < 1$: for $|\Omega| \le k$ and
$S = \mathcal{L}_k(x)$,
$\|u^* - x_S\|_2 \le (1 - \delta_{2k}^2)^{-1/2}\|(x_S)_{\overline{\Omega}}\|_2 +
\sqrt{1 + \delta_k}(1 - \delta_{2k})^{-1}\|y - A x_S\|_2$. -/
theorem IsSupportLSMinimizer.norm_sub_restrict_topMagIndices_le_sub {k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)} {Ω : Finset (Fin n)}
    {uStar : EuclideanSpace ℝ (Fin n)} (hu : IsSupportLSMinimizer A y Ω uStar)
    (x : EuclideanSpace ℝ (Fin n)) (hΩ : Ω.card ≤ k) (hrip : ric A (2 * k) < 1) :
    ‖uStar - restrict (topMagIndices k x) x‖ ≤
      1 / Real.sqrt (1 - (ric A (2 * k)) ^ 2) *
        ‖restrict Ωᶜ (restrict (topMagIndices k x) x)‖ +
      Real.sqrt (1 + ric A k) / (1 - ric A (2 * k)) *
        ‖y - A.toEuclideanLin (restrict (topMagIndices k x) x)‖ := by
  let S := topMagIndices k x; let xS := restrict S x; let z := uStar - xS
  let ν' := y - A.toEuclideanLin xS; let δ := ric A (2 * k)
  have hδ0 : 0 ≤ δ := ric_nonneg A (2 * k)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hrip
  have h1δ2 : 0 < 1 - δ ^ 2 := by nlinarith
  let q := Real.sqrt (1 - δ ^ 2)
  have hgram_eq : restrict Ω (Aᵀ.toEuclideanLin (A.toEuclideanLin z)) =
      restrict Ω (Aᵀ.toEuclideanLin ν') := by
    have h0 := hu.restrict_transpose_residual_eq_zero
    rw [show y - A.toEuclideanLin uStar = ν' - A.toEuclideanLin z by simp [ν', z, map_sub],
      map_sub, restrict_sub, sub_eq_zero] at h0; exact h0.symm
  have hcard_2k : (Ω ∪ support z).card ≤ 2 * k := by
    have hz_sub : Ω ∪ support z ⊆ Ω ∪ S := Finset.union_subset Finset.subset_union_left <|
      (support_sub_subset uStar xS).trans <| Finset.union_subset
        (hu.1.trans Finset.subset_union_left)
        (by dsimp only [xS]; rw [support_restrict]
            exact Finset.inter_subset_right.trans Finset.subset_union_right)
    exact (Finset.card_le_card hz_sub).trans <|
      (Finset.card_union_le Ω S).trans (by linarith [card_topMagIndices_le k x])
  let a := ‖restrict Ω z‖; let b := ‖restrict Ωᶜ xS‖; let r := ‖z‖
  let β := Real.sqrt (1 + ric A k) * ‖ν'‖
  have ha_le : a ≤ δ * r + β := by
    dsimp only [a]
    rw [show restrict Ω z = restrict Ω (z - Aᵀ.toEuclideanLin (A.toEuclideanLin z)) +
      restrict Ω (Aᵀ.toEuclideanLin ν') by
      rw [restrict_sub Ω z (Aᵀ.toEuclideanLin (A.toEuclideanLin z)), hgram_eq, sub_add_cancel]]
    exact (norm_add_le _ _).trans (add_le_add (norm_restrict_id_sub_gram_le A hcard_2k)
      (norm_restrict_transpose_le A hΩ ν'))
  have hzΩc : restrict Ωᶜ z = -restrict Ωᶜ xS := by
    have huΩc : restrict Ωᶜ uStar = 0 := restrict_eq_zero_iff.mpr fun i hi ↦ by
      by_contra hne; exact (Finset.mem_compl.mp hi) (hu.1 (mem_support_iff.mpr hne))
    dsimp only [z]; rw [restrict_sub, huΩc, zero_sub]
  have hpyth : a ^ 2 + b ^ 2 = r ^ 2 := by
    have h := norm_sq_restrict_add_compl Ω z; dsimp only [a, b, r]; rwa [hzΩc, norm_neg] at h
  let r₀ := b / q
  have hr₀_nn : 0 ≤ r₀ := div_nonneg (norm_nonneg _) (Real.sqrt_pos.mpr h1δ2).le
  change r ≤ 1 / q * b + Real.sqrt (1 + ric A k) / (1 - δ) * ‖ν'‖
  rw [show 1 / q * b + Real.sqrt (1 + ric A k) / (1 - δ) * ‖ν'‖ = r₀ + β / (1 - δ) by
    dsimp only [r₀, β]; ring]
  rcases le_or_gt r r₀ with hle | hgt
  · exact hle.trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) h1δ.le))
  · let t := r - r₀
    have ht_pos : 0 < t := sub_pos.mpr hgt
    have hr_eq : r = r₀ + t := (add_sub_cancel r₀ r).symm
    have hb_sq : b ^ 2 = (1 - δ ^ 2) * r₀ ^ 2 := by
      dsimp only [r₀, q]; rw [div_pow, Real.sq_sqrt h1δ2.le, mul_div_cancel₀ _ h1δ2.ne']
    have ha_sq_id : a ^ 2 = (δ * r₀ + t) ^ 2 + 2 * (1 - δ) * r₀ * t := by
      rw [show a ^ 2 = r ^ 2 - b ^ 2 by linarith, hr_eq, hb_sq]; ring
    have hnn : 0 ≤ 2 * (1 - δ) * r₀ * t :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h1δ.le) hr₀_nn) ht_pos.le
    have ha_ge : δ * r₀ + t ≤ a :=
      (sq_le_sq₀ (add_nonneg (mul_nonneg hδ0 hr₀_nn) ht_pos.le) (norm_nonneg _)).mp (by linarith)
    have ht_le : t ≤ β / (1 - δ) := (le_div_iff₀ h1δ).mpr (by
      have hid : δ * r₀ + t = δ * r + (1 - δ) * t := by rw [hr_eq]; ring
      linarith)
    dsimp only [t] at ht_le; linarith

/-- Orthogonal-projection pursuit error bound under $\delta_{2k}(A) < 1$: for $y = A x + \nu$,
$|\Omega| \le k$, $S = \mathcal{L}_k(x)$, and $\nu' = \nu + A x_{\overline{S}}$,
$\|u^* - x_S\|_2 \le (1 - \delta_{2k}^2)^{-1/2}\|(x_S)_{\overline{\Omega}}\|_2 +
\sqrt{1 + \delta_k}(1 - \delta_{2k})^{-1}\|\nu'\|_2$. -/
theorem IsSupportLSMinimizer.norm_sub_restrict_topMagIndices_le {k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {y ν : EuclideanSpace ℝ (Fin m)} {Ω : Finset (Fin n)}
    {uStar x : EuclideanSpace ℝ (Fin n)} (hu : IsSupportLSMinimizer A y Ω uStar)
    (hy : y = A.toEuclideanLin x + ν) (hΩ : Ω.card ≤ k) (hrip : ric A (2 * k) < 1) :
    ‖uStar - restrict (topMagIndices k x) x‖ ≤
      1 / Real.sqrt (1 - (ric A (2 * k)) ^ 2) *
        ‖restrict Ωᶜ (restrict (topMagIndices k x) x)‖ +
      Real.sqrt (1 + ric A k) / (1 - ric A (2 * k)) *
        ‖ν + A.toEuclideanLin (restrict (topMagIndices k x)ᶜ x)‖ := by
  have hAx : A.toEuclideanLin x =
      A.toEuclideanLin (restrict (topMagIndices k x) x) +
        A.toEuclideanLin (restrict (topMagIndices k x)ᶜ x) := by
    conv_lhs => rw [← restrict_add_restrict_compl (topMagIndices k x) x]
    exact map_add _ _ _
  have hν' : y - A.toEuclideanLin (restrict (topMagIndices k x) x) =
      ν + A.toEuclideanLin (restrict (topMagIndices k x)ᶜ x) := by rw [hy, hAx]; abel
  simpa only [hν'] using hu.norm_sub_restrict_topMagIndices_le_sub x hΩ hrip

/-- Hard-thresholding distance bound for any $S \supseteq \mathrm{supp}(h)$ with $|S| \le k$ and
any $S^*$ satisfying $\mathrm{supp}(\mathcal{H}_k(u)) \subseteq S^* \subseteq \mathcal{L}_k(u)$. -/
theorem norm_sub_hardThresholdVec_le_of_support_subset {k : ℕ} (u h : EuclideanSpace ℝ (Fin n))
    {S SStar : Finset (Fin n)} (hS_supp : support h ⊆ S) (hS_card : S.card ≤ k)
    (hSStar_supp : support (hardThresholdVec k u) ⊆ SStar)
    (hSStar_sub : SStar ⊆ topMagIndices k u) :
    ‖h - hardThresholdVec k u‖ ≤
      ‖restrict (S ∪ SStar) (u - h)‖ + ‖restrict (SStar \ S) (u - h)‖ := by
  let H := hardThresholdVec k u
  have hdisj : Disjoint SStar (S \ SStar) := disjoint_sdiff_self_right
  have hunion : SStar ∪ (S \ SStar) = S ∪ SStar := by
    rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
  have hdiff_supp : support (h - H) ⊆ SStar ∪ (S \ SStar) := by
    rw [hunion]
    exact (support_sub_subset h H).trans (Finset.union_subset_union hS_supp hSStar_supp)
  have hH_on_SStar : restrict SStar H = restrict SStar u := by
    dsimp only [H]
    rw [hardThresholdVec_def, restrict_restrict, Finset.inter_eq_left.mpr hSStar_sub]
  have hH_off_SStar : restrict (S \ SStar) H = 0 := restrict_eq_zero_iff.mpr fun i hi ↦ by
    by_contra hne; exact (Finset.mem_sdiff.mp hi).2 (hSStar_supp (mem_support_iff.mpr hne))
  have hh_off_S : restrict (SStar \ S) h = 0 := restrict_eq_zero_iff.mpr fun i hi ↦ by
    by_contra hne; exact (Finset.mem_sdiff.mp hi).2 (hS_supp (mem_support_iff.mpr hne))
  have hu_sdiff_le : ‖restrict (S \ SStar) u‖ ≤ ‖restrict (SStar \ S) (u - h)‖ := by
    have hle_sq : ‖restrict S u‖ ^ 2 ≤ ‖restrict SStar u‖ ^ 2 := by
      rw [← hH_on_SStar, restrict_eq_self_of_support_subset hSStar_supp, hardThresholdVec_def]
      exact norm_sq_restrict_le_topMagIndices hS_card u
    have h₁ := norm_sq_restrict_union_disjoint (Finset.disjoint_sdiff_inter S SStar) u
    have h₂ := norm_sq_restrict_union_disjoint (Finset.disjoint_sdiff_inter SStar S) u
    rw [Finset.sdiff_union_inter] at h₁ h₂; rw [Finset.inter_comm SStar S] at h₂
    rw [restrict_sub, hh_off_S, sub_zero]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hh_sdiff_le : ‖restrict (S \ SStar) h‖ ≤
      ‖restrict (S \ SStar) (u - h)‖ + ‖restrict (SStar \ S) (u - h)‖ := by
    rw [show restrict (S \ SStar) h = restrict (S \ SStar) u - restrict (S \ SStar) (u - h) by
      rw [← restrict_sub, sub_sub_cancel]]
    exact (norm_sub_le _ _).trans (by linarith [hu_sdiff_le])
  let a := ‖restrict SStar (u - h)‖; let b := ‖restrict (S \ SStar) (u - h)‖
  let c := ‖restrict (SStar \ S) (u - h)‖; let d := ‖restrict (S ∪ SStar) (u - h)‖
  have hab_eq_d : a ^ 2 + b ^ 2 = d ^ 2 := by
    have hpy := norm_sq_restrict_union_disjoint hdisj (u - h); rw [hunion] at hpy; exact hpy.symm
  have hb_le_d : b ≤ d :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg a])
  have hlhs_sq : ‖h - H‖ ^ 2 = a ^ 2 + ‖restrict (S \ SStar) h‖ ^ 2 := by
    rw [← restrict_eq_self_of_support_subset hdiff_supp,
      norm_sq_restrict_union_disjoint hdisj (h - H)]
    have h1 : restrict SStar (h - H) = -restrict SStar (u - h) := by
      rw [restrict_sub, hH_on_SStar, ← restrict_sub, ← restrict_neg, neg_sub]
    have h2 : restrict (S \ SStar) (h - H) = restrict (S \ SStar) h := by
      rw [restrict_sub, hH_off_SStar, sub_zero]
    dsimp only [a]; rw [h1, norm_neg, h2]
  change ‖h - H‖ ≤ d + c
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  calc ‖h - H‖ ^ 2 = a ^ 2 + ‖restrict (S \ SStar) h‖ ^ 2 := hlhs_sq
    _ ≤ a ^ 2 + (b + c) ^ 2 := add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hh_sdiff_le 2)
    _ = d ^ 2 + 2 * b * c + c ^ 2 := by rw [← hab_eq_d]; ring
    _ ≤ d ^ 2 + 2 * d * c + c ^ 2 := by nlinarith [norm_nonneg (restrict (SStar \ S) (u - h))]
    _ = (d + c) ^ 2 := by ring

/-- Hard-thresholding distance bound: for $|\mathrm{supp}(h)| \le k$, $S = \mathrm{supp}(h)$, and
$S^* = \mathrm{supp}(\mathcal{H}_k(u))$,
$\|h - \mathcal{H}_k(u)\|_2 \le \|(u - h)_{S \cup S^*}\|_2 + \|(u - h)_{S^* \setminus S}\|_2$. -/
theorem norm_sub_hardThresholdVec_le {k : ℕ} (u : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} (hh : (support h).card ≤ k) :
    ‖h - hardThresholdVec k u‖ ≤
      ‖restrict (support h ∪ support (hardThresholdVec k u)) (u - h)‖ +
        ‖restrict (support (hardThresholdVec k u) \ support h) (u - h)‖ :=
  norm_sub_hardThresholdVec_le_of_support_subset u h Finset.Subset.rfl hh Finset.Subset.rfl
    (support_hardThresholdVec_subset k u)

/-- Hard-thresholding distance bound for any superset $S \supseteq \mathrm{supp}(h)$ of size at
most $k$ paired with `topMagIndices k u`. -/
theorem norm_sub_hardThresholdVec_le_topMagIndices {k : ℕ} (u : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n)} {S : Finset (Fin n)} (hS_supp : support h ⊆ S)
    (hS_card : S.card ≤ k) :
    ‖h - hardThresholdVec k u‖ ≤
      ‖restrict (S ∪ topMagIndices k u) (u - h)‖ +
        ‖restrict (topMagIndices k u \ S) (u - h)‖ :=
  norm_sub_hardThresholdVec_le_of_support_subset u h hS_supp hS_card
    (support_hardThresholdVec_subset k u) Finset.Subset.rfl

end SupportLeastSquaresAndHardThreshold
end EuclideanSpace

/-! ### 3. Mutual-coherence RIC bound and symbolic unit-column augmented sensing matrix -/

namespace Matrix
section CoherenceAndAugmentedMatrix

/-- Columnwise unit $\ell_2$-norm predicate on $A \in \mathbb{R}^{m \times n}$. -/
def HasUnitCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j : Fin n, ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ (Fin m))‖ = 1
lemma hasUnitCols_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    HasUnitCols A = ∀ j : Fin n, ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  rfl
@[simp, grind =] lemma hasUnitCols_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    HasUnitCols A ↔ ∀ j : Fin n, ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  rfl
lemma HasUnitCols.dotProduct_col_self {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : HasUnitCols A) (j : Fin n) : dotProduct (A.col j) (A.col j) = 1 := by
  have hsq : ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ (Fin m))‖ ^ 2 = 1 := by
    rw [hA j, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at hsq; simpa only [dotProduct, sq] using hsq

/-- For a unit-column matrix with $n \ge 2$, `A.mutualCoherence` equals
$\sup_{i \ne j} |a_i^\top a_j|$. -/
theorem mutualCoherence_eq_sSup_of_hasUnitCols {m n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasUnitCols A) :
    A.mutualCoherence =
      sSup ((fun p : Fin n × Fin n ↦ |dotProduct (A.col p.1) (A.col p.2)|) ''
        {p : Fin n × Fin n | p.1 ≠ p.2}) := by
  let S : Set ℝ := (fun p : Fin n × Fin n ↦ |dotProduct (A.col p.1) (A.col p.2)|) ''
    {p : Fin n × Fin n | p.1 ≠ p.2}
  have hinner_eq : ∀ i j : Fin n,
      |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| / (‖A.colEuclidean i‖ * ‖A.colEuclidean j‖) =
        |dotProduct (A.col i) (A.col j)| := fun i j ↦ by
    have hni : ‖A.colEuclidean i‖ = 1 := hA i; have hnj : ‖A.colEuclidean j‖ = 1 := hA j
    have hin : ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ = dotProduct (A.col i) (A.col j) := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hni, hnj, hin, mul_one, div_one]
  have hset_eq : {c : ℝ | ∃ i j : Fin n, i ≠ j ∧
      c = |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| / (‖A.colEuclidean i‖ * ‖A.colEuclidean j‖)} =
      S := by
    ext c; simp only [Set.mem_ofPred_eq, S, Set.mem_image, Prod.exists, hinner_eq]
    exact ⟨fun ⟨i, j, hij, hc⟩ ↦ ⟨i, j, hij, hc.symm⟩,
      fun ⟨i, j, hij, hc⟩ ↦ ⟨i, j, hij, hc.symm⟩⟩
  let p₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hp₀_mem : |dotProduct (A.col p₀.1) (A.col p₀.2)| ∈ S := ⟨p₀, by simp [p₀], rfl⟩
  have hSbdd : BddAbove S := Set.Finite.bddAbove (Set.toFinite S)
  rw [mutualCoherence_def, hset_eq]
  refine le_antisymm (csSup_le (Set.insert_nonempty 0 S) ?_)
    (csSup_le ⟨_, hp₀_mem⟩ fun c hc ↦ le_csSup (hSbdd.insert 0) (Set.mem_insert_of_mem 0 hc))
  rintro c (rfl | hc); exacts [(abs_nonneg _).trans (le_csSup hSbdd hp₀_mem), le_csSup hSbdd hc]

/-- Gershgorin / Foucart–Rauhut coherence bound: for $s \ge 1$, $n \ge 2$, and unit-norm columns,
$\delta_s(A) \le (s - 1)\,\mu(A)$. -/
theorem ric_le_mul_mutualCoherence {m n s : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasUnitCols A) :
    ric A s ≤ ((s : ℝ) - 1) * A.mutualCoherence := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exfalso; have h0 := hA ⟨0, by omega⟩
    rw [Subsingleton.elim (WithLp.toLp 2 (A.col _) : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h0
    norm_num at h0
  have hM : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hcoh_eq := mutualCoherence_eq_sSup_of_hasUnitCols hn hA
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let X : Matrix (Fin m) (Fin n) ℝ := Real.sqrt (m : ℝ) • A
  have hgram : ∀ j k : Fin n, empiricalGram X j k = dotProduct (A.col j) (A.col k) := fun j k ↦ by
    rw [empiricalGram_apply, Fintype.card_fin]
    simp only [X, Matrix.smul_apply, smul_eq_mul, dotProduct, col_apply]
    simp_rw [show ∀ i : Fin m,
      Real.sqrt m * A i j * (Real.sqrt m * A i k) = (Real.sqrt m) ^ 2 * (A i j * A i k)
      from fun _ ↦ by ring, ← Finset.mul_sum, Real.sq_sqrt hm_real.le]
    field_simp [hm_real.ne']
  have hCoh : HasBoundedMutualCoherence X A.mutualCoherence :=
    hasBoundedMutualCoherence_iff.mpr ⟨A.mutualCoherence_nonneg,
      fun j ↦ (hgram j j).trans (hA.dotProduct_col_self j), fun j k hjk ↦ by
        rw [hgram j k, hcoh_eq]
        exact le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨(j, k), hjk, rfl⟩⟩
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hscaled := (isScaledRestrictedIsometry_card_iff_hasRestrictedIsometry X s _).mpr
    ⟨mul_nonneg (by linarith) A.mutualCoherence_nonneg, hCoh.hasRestrictedIsometry s⟩
  have hinv : ((Real.sqrt (Fintype.card (Fin m) : ℝ))⁻¹ • X) = A := by
    rw [Fintype.card_fin]; dsimp only [X]
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hm_real).ne', one_smul]
  exact ric_le_of_isRestrictedIsometry (hinv ▸ hscaled.isRestrictedIsometry_inv_sqrt)

/-- Symbolic $m \times (m + 1)$ unit-column augmented identity matrix
$[I_m \mid m^{-1/2}\mathbf{1}_m]$. -/
noncomputable def unitColAugmented (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if j.1 < m then (if i.1 = j.1 then 1 else 0) else (Real.sqrt m)⁻¹
lemma unitColAugmented_def (m : ℕ) :
    unitColAugmented m =
      Matrix.of fun i j ↦ if j.1 < m then (if i.1 = j.1 then 1 else 0) else (Real.sqrt m)⁻¹ := by
  rfl
@[simp, grind =] lemma unitColAugmented_castSucc {m : ℕ} (i j : Fin m) :
    unitColAugmented m i j.castSucc = if i = j then 1 else 0 := by
  simp [unitColAugmented, Fin.ext_iff]
@[simp, grind =] lemma unitColAugmented_last {m : ℕ} (i : Fin m) :
    unitColAugmented m i (Fin.last m) = (Real.sqrt m)⁻¹ := by simp [unitColAugmented]

/-- For $m \ge 1$, every column of `unitColAugmented m` has unit Euclidean norm. -/
theorem hasUnitCols_unitColAugmented {m : ℕ} (hm : 1 ≤ m) :
    HasUnitCols (unitColAugmented m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  intro j; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.real_norm_sq_eq]
  refine Fin.lastCases ?_ (fun _ ↦ by simp [col_apply, ite_pow]) j
  simp only [col_apply, unitColAugmented_last, inv_pow, Real.sq_sqrt hm_pos.le, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hm_pos.ne'

/-- Explicit RIC upper bound $\delta_s([I_m \mid m^{-1/2}\mathbf{1}_m]) \le \sqrt{(s - 1) / m}$
for $m \ge 1$ and $s \ge 1$. -/
theorem ric_unitColAugmented_le {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    ric (unitColAugmented m) s ≤ Real.sqrt (((s : ℝ) - 1) / m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let δ := Real.sqrt (((s : ℝ) - 1) / m)
  refine ric_le_of_isRestrictedIsometry (isRestrictedIsometry_iff.mpr ⟨Real.sqrt_nonneg _, ?_⟩)
  rintro v ⟨S, hS, hv0⟩
  have hmul_apply : ∀ i : Fin m,
      (unitColAugmented m *ᵥ v) i = v i.castSucc + (Real.sqrt m)⁻¹ * v (Fin.last m) := fun i ↦ by
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [unitColAugmented_castSucc, unitColAugmented_last, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hv_split : vecL2NormSq v =
      (∑ i : Fin m, (v i.castSucc) ^ 2) + (v (Fin.last m)) ^ 2 := by
    rw [vecL2NormSq_def, Fin.sum_univ_castSucc]
  have hAv_eq : vecL2NormSq (unitColAugmented m *ᵥ v) =
      vecL2NormSq v + 2 * (Real.sqrt m)⁻¹ * v (Fin.last m) * ∑ i : Fin m, v i.castSucc := by
    rw [vecL2NormSq_def]
    simp_rw [hmul_apply, show ∀ i : Fin m,
      (v i.castSucc + (Real.sqrt m)⁻¹ * v (Fin.last m)) ^ 2 =
        (v i.castSucc) ^ 2 + (2 * (Real.sqrt m)⁻¹ * v (Fin.last m)) * v i.castSucc +
          ((Real.sqrt m)⁻¹) ^ 2 * (v (Fin.last m)) ^ 2 from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt hm_pos.le,
      ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, hv_split]; ring
  have habs : |vecL2NormSq (unitColAugmented m *ᵥ v) - vecL2NormSq v| ≤ δ * vecL2NormSq v := by
    rw [hAv_eq, add_sub_cancel_left]
    by_cases hlast0 : v (Fin.last m) = 0
    · simp only [hlast0, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (vecL2NormSq_nonneg v)
    have hlast_mem : Fin.last m ∈ S := by by_contra hnot; exact hlast0 (hv0 (Fin.last m) hnot)
    let S₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ S
    have hS₀_card : S₀.card ≤ s - 1 := by
      have hmap_sub : S₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ ⊆ S.erase (Fin.last m) := by
        intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hiS₀, rfl⟩
        exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, (Finset.mem_filter.mp hiS₀).2⟩
      have hle1 := (Finset.card_map _).symm.trans_le (Finset.card_le_card hmap_sub)
      rw [Finset.card_erase_of_mem hlast_mem] at hle1; omega
    have hsum_eq : ∑ i : Fin m, v i.castSucc = ∑ i ∈ S₀, v i.castSucc :=
      (Finset.sum_subset (Finset.subset_univ S₀) fun i _ hi ↦
        hv0 i.castSucc fun hm ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩)).symm
    let b := Real.sqrt (∑ i : Fin m, (v i.castSucc) ^ 2)
    have hb_sq : b ^ 2 = ∑ i : Fin m, (v i.castSucc) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcard_cast : (S₀.card : ℝ) ≤ (s : ℝ) - 1 := by
      have h1 : (S₀.card : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hS₀_card
      rwa [Nat.cast_sub hs, Nat.cast_one] at h1
    have hsum_abs : |∑ i : Fin m, v i.castSucc| ≤ Real.sqrt ((s : ℝ) - 1) * b := by
      rw [hsum_eq]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (vecL1NormOn_le_sqrt_card_mul_vecL2Norm S₀ (fun i : Fin m ↦ v i.castSucc)).trans <|
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_cast) (Real.sqrt_nonneg _)
    let a := |v (Fin.last m)|
    have hab_amgm : 2 * a * b ≤ vecL2NormSq v := by
      linarith [sq_nonneg (a - b), hv_split, hb_sq, sq_abs (v (Fin.last m))]
    have hs1_nn : (0 : ℝ) ≤ (s : ℝ) - 1 := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hδ_fac : (Real.sqrt m)⁻¹ * Real.sqrt ((s : ℝ) - 1) = δ := by
      dsimp only [δ]; rw [Real.sqrt_div hs1_nn, div_eq_inv_mul]
    calc |2 * (Real.sqrt m)⁻¹ * v (Fin.last m) * ∑ i : Fin m, v i.castSucc|
      _ = 2 * (Real.sqrt m)⁻¹ * a * |∑ i : Fin m, v i.castSucc| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      _ ≤ 2 * (Real.sqrt m)⁻¹ * a * (Real.sqrt ((s : ℝ) - 1) * b) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = ((Real.sqrt m)⁻¹ * Real.sqrt ((s : ℝ) - 1)) * (2 * a * b) := by ring
      _ ≤ δ * vecL2NormSq v := by
          rw [hδ_fac]; exact mul_le_mul_of_nonneg_left hab_amgm (Real.sqrt_nonneg _)
  obtain ⟨hL, hU⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

/-- For $m \ge 1$, the first-order RIC of `unitColAugmented m` equals $0$. -/
theorem ric_one_unitColAugmented {m : ℕ} (hm : 1 ≤ m) : ric (unitColAugmented m) 1 = 0 :=
  le_antisymm ((ric_unitColAugmented_le hm le_rfl).trans_eq (by simp))
    (ric_nonneg (unitColAugmented m) 1)

end CoherenceAndAugmentedMatrix
end Matrix

end Papers.arxiv_2411_08284
