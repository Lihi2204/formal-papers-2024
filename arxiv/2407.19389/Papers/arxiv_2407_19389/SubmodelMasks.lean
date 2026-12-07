module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feijie Wu, Xingchen Wang, Yaqing Wang,
   Tianci Liu, Lu Su, Jing Gao, "FIARSE: Model-Heterogeneous Federated Learning via
   Importance-Aware Submodel Extraction", arXiv:2407.19389 (v3),
   https://arxiv.org/abs/2407.19389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.TopK
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Submodel Masks, Hadamard Products, and Capacity Partitions

Formalization of the Hadamard (entrywise) product on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι`, coordinate block projections, magnitude-threshold and Top-$K$ binary masks,
sharding-wise Top-$K$ threshold masks, nested capacity partitions, and global/masked federated
objectives.

## Main declarations

- **Hadamard product**: `Papers.«arxiv-2407.19389».hadamard`,
  `Papers.«arxiv-2407.19389».hadamard_def`, `Papers.«arxiv-2407.19389».hadamard_apply`,
  `Papers.«arxiv-2407.19389».hadamard_comm`, `Papers.«arxiv-2407.19389».hadamard_assoc`,
  `Papers.«arxiv-2407.19389».inner_hadamard_left`,
  `Papers.«arxiv-2407.19389».norm_hadamard_sq_eq`,
  `Papers.«arxiv-2407.19389».norm_hadamard_le_of_abs_le_one`.
- **Coordinate block projections**: `Papers.«arxiv-2407.19389».blockRestrict`,
  `Papers.«arxiv-2407.19389».blockRestrict_def`,
  `Papers.«arxiv-2407.19389».blockRestrict_apply`,
  `Papers.«arxiv-2407.19389».inner_blockRestrict_eq_zero_of_disjoint`,
  `Papers.«arxiv-2407.19389».norm_blockRestrict_sq_eq`,
  `Papers.«arxiv-2407.19389».sum_blockRestrict_eq`,
  `Papers.«arxiv-2407.19389».inner_eq_sum_blockRestrict`,
  `Papers.«arxiv-2407.19389».norm_sq_eq_sum_blockRestrict`.
- **Submodel masks & capacity budgets**: `Papers.«arxiv-2407.19389».thresholdMask`,
  `Papers.«arxiv-2407.19389».topKMask`, `Papers.«arxiv-2407.19389».capacityCount`,
  `Papers.«arxiv-2407.19389».capacityMask`, `Papers.«arxiv-2407.19389».shardingTopKMask`,
  `Papers.«arxiv-2407.19389».hadamard_topKMask_eq_topKApply`,
  `Papers.«arxiv-2407.19389».sum_topKMask_le`,
  `Papers.«arxiv-2407.19389».topKSupport_mono`,
  `Papers.«arxiv-2407.19389».topKMask_eq_thresholdMask`,
  `Papers.«arxiv-2407.19389».sum_capacityMask_le`.
- **Federated objectives & smoothness**: `Papers.«arxiv-2407.19389».globalObjective`,
  `Papers.«arxiv-2407.19389».staticMaskedGlobalObjective`,
  `Papers.«arxiv-2407.19389».maskedGlobalObjective`,
  `Papers.«arxiv-2407.19389».maskedGlobalObjective_const`,
  `Papers.«arxiv-2407.19389».maskedGlobalObjective_ones`,
  `Papers.«arxiv-2407.19389».hasLipschitzGrad_globalObjective`.

## Source correspondence

Formalizes the problem formulation, mask definitions, and block decompositions from
`arXiv:2407.19389v3`:
- `main/preliminary.tex` Section 3 (`\label{sec:preliminary}`, `\label{eq:problem}`, Eq. (1)):
  `globalObjective`, `staticMaskedGlobalObjective`, `maskedGlobalObjective`.
- `main/algo.tex` Section 4.1 (`\label{subsec:mask_optim}`, `\label{eq:fp}`, Eq. (2)):
  `thresholdMask`, `topKMask`, `capacityCount`, `capacityMask`, `sum_capacityMask_le`,
  `topKMask_eq_thresholdMask`.
- `appendix/additional_exp.tex` Appendix D.1 (`\label{appendix:threshold}`): `shardingTopKMask`.
- `appendix/proof.tex` Appendix C.1 & C.3 (`\label{tab:client_set}`, Table 1;
  `appendix/proof.tex:323-327`): `blockRestrict`, `topKSupport_mono`,
  `inner_eq_sum_blockRestrict`, `norm_sq_eq_sum_blockRestrict`, `hasLipschitzGrad_globalObjective`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2407_19389

/-! ### Hadamard (entrywise) product on Euclidean space -/

section Hadamard

variable {ι : Type*}

/-- Entrywise (Hadamard) product `x ⊙ y` on `EuclideanSpace ℝ ι`. -/
def hadamard (x y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦ x j * y j

/-- Definitional unfolding of `hadamard`. -/
theorem hadamard_def (x y : EuclideanSpace ℝ ι) :
    hadamard x y = WithLp.toLp 2 fun j ↦ x j * y j := rfl

/-- Coordinate evaluation of `hadamard`. -/
@[simp, grind =]
theorem hadamard_apply (x y : EuclideanSpace ℝ ι) (j : ι) :
    hadamard x y j = x j * y j := rfl

/-- Commutativity of `hadamard`. -/
theorem hadamard_comm (x y : EuclideanSpace ℝ ι) :
    hadamard x y = hadamard y x := by
  ext j
  exact mul_comm (x j) (y j)

/-- Associativity of `hadamard`. -/
theorem hadamard_assoc (x y z : EuclideanSpace ℝ ι) :
    hadamard (hadamard x y) z = hadamard x (hadamard y z) := by
  ext j
  exact mul_assoc (x j) (y j) (z j)

/-- Left zero absorption for `hadamard`. -/
@[simp]
theorem hadamard_zero_left (y : EuclideanSpace ℝ ι) :
    hadamard 0 y = 0 := by
  ext j
  simp

/-- Right zero absorption for `hadamard`. -/
@[simp]
theorem hadamard_zero_right (x : EuclideanSpace ℝ ι) :
    hadamard x 0 = 0 := by
  ext j
  simp

/-- Left additivity of `hadamard`. -/
theorem hadamard_add_left (x₁ x₂ y : EuclideanSpace ℝ ι) :
    hadamard (x₁ + x₂) y = hadamard x₁ y + hadamard x₂ y := by
  ext j
  exact add_mul (x₁ j) (x₂ j) (y j)

/-- Right additivity of `hadamard`. -/
theorem hadamard_add_right (x y₁ y₂ : EuclideanSpace ℝ ι) :
    hadamard x (y₁ + y₂) = hadamard x y₁ + hadamard x y₂ := by
  ext j
  exact mul_add (x j) (y₁ j) (y₂ j)

/-- Left scalar compatibility of `hadamard`. -/
theorem smul_hadamard (c : ℝ) (x y : EuclideanSpace ℝ ι) :
    hadamard (c • x) y = c • hadamard x y := by
  ext j
  exact mul_assoc c (x j) (y j)

/-- Right scalar compatibility of `hadamard`. -/
theorem hadamard_smul (c : ℝ) (x y : EuclideanSpace ℝ ι) :
    hadamard x (c • y) = c • hadamard x y := by
  ext j
  exact mul_left_comm (x j) c (y j)

end Hadamard

section HadamardFinite

variable {ι : Type*} [Fintype ι]

/-- Self-adjointness of entrywise multiplication under the Euclidean inner product. -/
theorem inner_hadamard_left (x z y : EuclideanSpace ℝ ι) :
    ⟪hadamard x z, y⟫ = ⟪x, hadamard z y⟫ := by
  simp only [PiLp.inner_apply, hadamard_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Squared Euclidean norm of a Hadamard product. -/
theorem norm_hadamard_sq_eq (x y : EuclideanSpace ℝ ι) :
    ‖hadamard x y‖ ^ 2 = ∑ j : ι, (x j) ^ 2 * (y j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hadamard_apply, mul_pow]

/-- Applying an entrywise mask with entries in `[-1, 1]` does not increase the Euclidean norm. -/
theorem norm_hadamard_le_of_abs_le_one (x m : EuclideanSpace ℝ ι)
    (hm : ∀ j : ι, |m j| ≤ 1) :
    ‖hadamard x m‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_hadamard_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hm2 : (m j) ^ 2 ≤ 1 := by
    rw [← sq_abs (m j)]
    nlinarith [abs_nonneg (m j), hm j]
  nlinarith [sq_nonneg (x j)]

end HadamardFinite

/-! ### Orthogonal coordinate block projections -/

section BlockRestrictBase

variable {ι : Type*} [DecidableEq ι]

/-- Orthogonal projection of `x : EuclideanSpace ℝ ι` onto a coordinate subset `B : Finset ι`. -/
def blockRestrict (B : Finset ι) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦ if j ∈ B then x j else 0

/-- Definitional unfolding of `blockRestrict`. -/
theorem blockRestrict_def (B : Finset ι) (x : EuclideanSpace ℝ ι) :
    blockRestrict B x = WithLp.toLp 2 fun j ↦ if j ∈ B then x j else 0 := rfl

/-- Coordinate evaluation of `blockRestrict`. -/
@[simp, grind =]
theorem blockRestrict_apply (B : Finset ι) (x : EuclideanSpace ℝ ι) (j : ι) :
    blockRestrict B x j = if j ∈ B then x j else 0 := rfl

/-- Representation of `blockRestrict B x` as a Hadamard product with the indicator vector of `B`. -/
theorem blockRestrict_eq_hadamard (B : Finset ι) (x : EuclideanSpace ℝ ι) :
    blockRestrict B x = hadamard x (WithLp.toLp 2 fun j ↦ if j ∈ B then (1 : ℝ) else 0) := by
  ext j
  by_cases hj : j ∈ B <;> simp [hj]

/-- `blockRestrict` vanishes on `0`. -/
@[simp]
theorem blockRestrict_zero (B : Finset ι) :
    blockRestrict B (0 : EuclideanSpace ℝ ι) = 0 := by
  ext j
  simp

/-- `blockRestrict` on the empty coordinate set vanishes. -/
@[simp]
theorem blockRestrict_empty (x : EuclideanSpace ℝ ι) :
    blockRestrict (∅ : Finset ι) x = 0 := by
  ext j
  simp

/-- Additivity of `blockRestrict`. -/
theorem blockRestrict_add (B : Finset ι) (x y : EuclideanSpace ℝ ι) :
    blockRestrict B (x + y) = blockRestrict B x + blockRestrict B y := by
  ext j
  by_cases hj : j ∈ B <;> simp [hj]

/-- Subtraction compatibility of `blockRestrict`. -/
theorem blockRestrict_sub (B : Finset ι) (x y : EuclideanSpace ℝ ι) :
    blockRestrict B (x - y) = blockRestrict B x - blockRestrict B y := by
  ext j
  by_cases hj : j ∈ B <;> simp [hj]

/-- Scalar compatibility of `blockRestrict`. -/
theorem blockRestrict_smul (B : Finset ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    blockRestrict B (c • x) = c • blockRestrict B x := by
  ext j
  by_cases hj : j ∈ B <;> simp [hj]

/-- Idempotency of `blockRestrict`. -/
@[simp]
theorem blockRestrict_idem (B : Finset ι) (x : EuclideanSpace ℝ ι) :
    blockRestrict B (blockRestrict B x) = blockRestrict B x := by
  ext j
  by_cases hj : j ∈ B <;> simp [hj]

end BlockRestrictBase

section BlockRestrictFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `blockRestrict` on the full coordinate set `Finset.univ` is the identity. -/
@[simp]
theorem blockRestrict_univ (x : EuclideanSpace ℝ ι) :
    blockRestrict (Finset.univ : Finset ι) x = x := by
  ext j
  simp

/-- Disjoint coordinate blocks are mutually orthogonal under the Euclidean inner product. -/
theorem inner_blockRestrict_eq_zero_of_disjoint {B₁ B₂ : Finset ι} (hdisj : Disjoint B₁ B₂)
    (x y : EuclideanSpace ℝ ι) :
    ⟪blockRestrict B₁ x, blockRestrict B₂ y⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, blockRestrict_apply, blockRestrict_apply]
  by_cases h1 : j ∈ B₁
  · have h2 : j ∉ B₂ := Finset.disjoint_left.mp hdisj h1
    simp [h1, h2]
  · simp [h1]

/-- Squared Euclidean norm of a block restriction as a coordinate sum over `B`. -/
theorem norm_blockRestrict_sq_eq (B : Finset ι) (x : EuclideanSpace ℝ ι) :
    ‖blockRestrict B x‖ ^ 2 = ∑ j ∈ B, (x j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ B)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [hj]
  · intro j _ hj
    simp [hj]

/-- A vector decomposes as the sum of its restrictions over any disjoint partition of
`Finset.univ`. -/
theorem sum_blockRestrict_eq {β : Type*} (s : Finset β) (B : β → Finset ι)
    (hcov : s.biUnion B = Finset.univ)
    (hdisj : (s : Set β).Pairwise (Function.onFun Disjoint B))
    (x : EuclideanSpace ℝ ι) :
    ∑ b ∈ s, blockRestrict (B b) x = x := by
  classical
  ext j
  change (∑ b ∈ s, blockRestrict (B b) x) j = x j
  have hsum_apply : (∑ b ∈ s, blockRestrict (B b) x) j = ∑ b ∈ s, blockRestrict (B b) x j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha]
  rw [hsum_apply]
  have hj_univ : j ∈ s.biUnion B := hcov ▸ Finset.mem_univ j
  obtain ⟨b₀, hb₀, hjb₀⟩ := Finset.mem_biUnion.mp hj_univ
  rw [Finset.sum_eq_single b₀]
  · simp [hjb₀]
  · intro b hb hne
    have hdj : Disjoint (B b) (B b₀) := hdisj hb hb₀ hne
    have hj_not : j ∉ B b := Finset.disjoint_right.mp hdj hjb₀
    simp [hj_not]
  · intro hnot
    exact False.elim (hnot hb₀)

/-- Inner product decomposes orthogonally across any disjoint partition of `Finset.univ`. -/
theorem inner_eq_sum_blockRestrict {β : Type*} (s : Finset β) (B : β → Finset ι)
    (hcov : s.biUnion B = Finset.univ)
    (hdisj : (s : Set β).Pairwise (Function.onFun Disjoint B))
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ b ∈ s, ⟪blockRestrict (B b) x, blockRestrict (B b) y⟫ := by
  classical
  conv_lhs =>
    rw [← sum_blockRestrict_eq s B hcov hdisj x, ← sum_blockRestrict_eq s B hcov hdisj y]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [inner_sum, Finset.sum_eq_single b]
  · intro b' hb' hne
    exact inner_blockRestrict_eq_zero_of_disjoint (hdisj hb hb' (Ne.symm hne)) x y
  · intro hnot
    exact False.elim (hnot hb)

/-- Pythagorean squared-norm identity across any disjoint partition of `Finset.univ`. -/
theorem norm_sq_eq_sum_blockRestrict {β : Type*} (s : Finset β)
    (B : β → Finset ι) (hcov : s.biUnion B = Finset.univ)
    (hdisj : (s : Set β).Pairwise (Function.onFun Disjoint B))
    (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ b ∈ s, ‖blockRestrict (B b) x‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact inner_eq_sum_blockRestrict s B hcov hdisj x x

end BlockRestrictFinite

/-! ### Threshold, Top-K, and capacity-budgeted submodel masks -/

section ThresholdMask

variable {ι : Type*}

/-- Magnitude-threshold binary mask: retains coordinates `j` with `θ ≤ |x j|`. -/
def thresholdMask (θ : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦ if θ ≤ |x j| then (1 : ℝ) else 0

/-- Definitional unfolding of `thresholdMask`. -/
theorem thresholdMask_def (θ : ℝ) (x : EuclideanSpace ℝ ι) :
    thresholdMask θ x = WithLp.toLp 2 fun j ↦ if θ ≤ |x j| then (1 : ℝ) else 0 := rfl

/-- Coordinate evaluation of `thresholdMask`. -/
@[simp, grind =]
theorem thresholdMask_apply (θ : ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    thresholdMask θ x j = if θ ≤ |x j| then (1 : ℝ) else 0 := rfl

/-- Entries of `thresholdMask` are nonnegative. -/
theorem thresholdMask_nonneg (θ : ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    0 ≤ thresholdMask θ x j := by
  by_cases hj : θ ≤ |x j| <;> simp [hj]

/-- Entries of `thresholdMask` are bounded above by `1`. -/
theorem thresholdMask_le_one (θ : ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    thresholdMask θ x j ≤ 1 := by
  by_cases hj : θ ≤ |x j| <;> simp [hj]

end ThresholdMask

section SubmodelMasks

/-- Top-$K$ binary mask built from `Optimization.topKSupport ι K x`. -/
def topKMask (ι : Type*) [Fintype ι] (K : ℕ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦
    @ite ℝ (j ∈ Optimization.topKSupport ι K x) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `topKMask`. -/
theorem topKMask_def (ι : Type*) [Fintype ι] (K : ℕ) (x : EuclideanSpace ℝ ι) :
    topKMask ι K x =
      WithLp.toLp 2 fun j ↦
        @ite ℝ (j ∈ Optimization.topKSupport ι K x) (Classical.propDecidable _) 1 0 := rfl

/-- Coordinate evaluation of `topKMask`. -/
@[simp, grind =]
theorem topKMask_apply (ι : Type*) [Fintype ι] (K : ℕ) (x : EuclideanSpace ℝ ι) (j : ι) :
    topKMask ι K x j =
      @ite ℝ (j ∈ Optimization.topKSupport ι K x) (Classical.propDecidable _) 1 0 := rfl

/-- Masking `x` with `topKMask ι K x` equals `Optimization.topKApply ι K x`. -/
theorem hadamard_topKMask_eq_topKApply {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (x : EuclideanSpace ℝ ι) :
    hadamard x (topKMask ι K x) = Optimization.topKApply ι K x := by
  classical
  ext j
  rw [hadamard_apply, topKMask_apply, Optimization.topKApply_apply]
  by_cases hj : j ∈ Optimization.topKSupport ι K x <;> simp [hj]

/-- The $\ell_1$ norm (active coordinate count) of `topKMask ι K x` is at most `K`. -/
theorem sum_topKMask_le {ι : Type*} [Fintype ι] (K : ℕ) (x : EuclideanSpace ℝ ι) :
    ∑ j : ι, topKMask ι K x j ≤ (K : ℝ) := by
  classical
  have hsum : ∑ j : ι, topKMask ι K x j = ((Optimization.topKSupport ι K x).card : ℝ) := by
    have h1 : (∑ j : ι, topKMask ι K x j) =
        ∑ j : ι, if j ∈ Optimization.topKSupport ι K x then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [topKMask_apply]
      by_cases hj : j ∈ Optimization.topKSupport ι K x <;> simp [hj]
    rw [h1, Finset.sum_boole, Finset.filter_univ_mem]
  rw [hsum]
  exact_mod_cast (Optimization.card_topKSupport ι K x).le.trans (min_le_left K _)

/-- Nestedness of Top-$K$ supports: `K₁ ≤ K₂` implies `topKSupport ι K₁ x ⊆ topKSupport ι K₂ x`. -/
theorem topKSupport_mono {ι : Type*} [Fintype ι] {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (x : EuclideanSpace ℝ ι) :
    Optimization.topKSupport ι K₁ x ⊆ Optimization.topKSupport ι K₂ x := by
  intro j hj
  rw [Optimization.mem_topKSupport] at hj ⊢
  exact lt_of_lt_of_le hj hK

/-- When `topKSupport ι K x` is nonempty and every retained coordinate strictly exceeds every
discarded coordinate in magnitude, `topKMask ι K x` coincides with `thresholdMask θ x` where `θ`
is the minimum retained magnitude. -/
theorem topKMask_eq_thresholdMask {ι : Type*} [Fintype ι] (K : ℕ) (x : EuclideanSpace ℝ ι)
    (hne : (Optimization.topKSupport ι K x).Nonempty)
    (hgap : ∀ j ∈ Optimization.topKSupport ι K x,
      ∀ j' ∉ Optimization.topKSupport ι K x, |x j'| < |x j|) :
    topKMask ι K x =
      thresholdMask ((Optimization.topKSupport ι K x).inf' hne fun j ↦ |x j|) x := by
  classical
  ext j
  set θ := (Optimization.topKSupport ι K x).inf' hne fun k ↦ |x k|
  rw [topKMask_apply, thresholdMask_apply]
  by_cases hj : j ∈ Optimization.topKSupport ι K x
  · have hle : θ ≤ |x j| := Finset.inf'_le (fun k ↦ |x k|) hj
    simp [hj, hle]
  · obtain ⟨k, hk, hmin⟩ :=
      Finset.exists_mem_eq_inf' hne (fun k ↦ |x k|)
    have hlt : |x j| < θ := by
      dsimp only [θ]
      rw [hmin]
      exact hgap k hk j hj
    have hnot : ¬ (θ ≤ |x j|) := not_le.mpr hlt
    simp [hj, hnot]

/-- Integer parameter budget `⌊γ * d⌋` associated with capacity ratio `γ ∈ [0, 1]`. -/
def capacityCount (ι : Type*) [Fintype ι] (γ : ℝ) : ℕ :=
  Nat.floor (γ * (Fintype.card ι : ℝ))

/-- Definitional unfolding of `capacityCount`. -/
theorem capacityCount_def (ι : Type*) [Fintype ι] (γ : ℝ) :
    capacityCount ι γ = Nat.floor (γ * (Fintype.card ι : ℝ)) := rfl

/-- Monotonicity of `capacityCount` in the capacity ratio `γ`. -/
theorem capacityCount_mono {ι : Type*} [Fintype ι] {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    capacityCount ι γ₁ ≤ capacityCount ι γ₂ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _))

/-- Capacity-budgeted Top-$K$ submodel mask `ℳ^{(i)}(x)` for client capacity ratio `γ`. -/
def capacityMask (ι : Type*) [Fintype ι] (γ : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  topKMask ι (capacityCount ι γ) x

/-- Definitional unfolding of `capacityMask`. -/
theorem capacityMask_def (ι : Type*) [Fintype ι] (γ : ℝ) (x : EuclideanSpace ℝ ι) :
    capacityMask ι γ x = topKMask ι (capacityCount ι γ) x := rfl

/-- Coordinate evaluation of `capacityMask`. -/
@[simp, grind =]
theorem capacityMask_apply (ι : Type*) [Fintype ι] (γ : ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    capacityMask ι γ x j =
      @ite ℝ (j ∈ Optimization.topKSupport ι (capacityCount ι γ) x)
        (Classical.propDecidable _) 1 0 := rfl

/-- Capacity budget bound: for `0 ≤ γ`, the sum of entries in `capacityMask ι γ x` is at most
`γ * (Fintype.card ι : ℝ)`. -/
theorem sum_capacityMask_le {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ ι) :
    ∑ j : ι, capacityMask ι γ x j ≤ γ * (Fintype.card ι : ℝ) := by
  refine (sum_topKMask_le (capacityCount ι γ) x).trans ?_
  exact Nat.floor_le (mul_nonneg hγ (Nat.cast_nonneg _))

/-- Nestedness of capacity-budgeted submodels: if `γ₁ ≤ γ₂`, then every coordinate retained by
`capacityMask ι γ₁ x` is also retained by `capacityMask ι γ₂ x`. -/
theorem capacityMask_support_mono {ι : Type*} [Fintype ι] {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (x : EuclideanSpace ℝ ι) :
    Optimization.topKSupport ι (capacityCount ι γ₁) x ⊆
      Optimization.topKSupport ι (capacityCount ι γ₂) x :=
  topKSupport_mono (capacityCount_mono hγ) x

end SubmodelMasks

section ShardingMask

variable {ι : Type*}

/-- Sharding-wise Top-$K$ binary mask: given a finite family of index subsets `L b` over `b ∈ s`
and per-shard budgets `K b`, retains coordinate `j` iff it lies in `L b` and belongs to the
Top-`K b` support of the restriction of `x` to `L b` for some `b ∈ s`. -/
def shardingTopKMask {β : Type*} (s : Finset β) (L : β → Finset ι)
    (K : β → ℕ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦
    @ite ℝ (∃ b ∈ s, ∃ hj : j ∈ L b,
        (⟨j, hj⟩ : L b) ∈
          Optimization.topKSupport (L b) (K b) (WithLp.toLp 2 fun k : L b ↦ x k.1))
      (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `shardingTopKMask`. -/
theorem shardingTopKMask_def {β : Type*} (s : Finset β) (L : β → Finset ι)
    (K : β → ℕ) (x : EuclideanSpace ℝ ι) :
    shardingTopKMask s L K x =
      WithLp.toLp 2 fun j ↦
        @ite ℝ (∃ b ∈ s, ∃ hj : j ∈ L b,
            (⟨j, hj⟩ : L b) ∈
              Optimization.topKSupport (L b) (K b) (WithLp.toLp 2 fun k : L b ↦ x k.1))
          (Classical.propDecidable _) 1 0 := rfl

/-- Total number of active coordinates in `shardingTopKMask` is bounded by `∑ b ∈ s, K b`. -/
theorem sum_shardingTopKMask_le {β : Type*} [Fintype ι]
    (s : Finset β) (L : β → Finset ι) (K : β → ℕ) (x : EuclideanSpace ℝ ι) :
    ∑ j : ι, shardingTopKMask s L K x j ≤ ∑ b ∈ s, (K b : ℝ) := by
  classical
  let pred : ι → Prop := fun j ↦
    ∃ b ∈ s, ∃ hj : j ∈ L b,
      (⟨j, hj⟩ : L b) ∈
        Optimization.topKSupport (L b) (K b) (WithLp.toLp 2 fun k : L b ↦ x k.1)
  have hsum : ∑ j : ι, shardingTopKMask s L K x j = ((Finset.univ.filter pred).card : ℝ) := by
    have h1 : (∑ j : ι, shardingTopKMask s L K x j) =
        ∑ j : ι, if pred j then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [shardingTopKMask_def]
      change @ite ℝ (pred j) (Classical.propDecidable _) 1 0 = if pred j then (1 : ℝ) else 0
      by_cases hp : pred j <;> simp [hp]
    rw [h1, Finset.sum_boole]
  rw [hsum]
  have hsub : Finset.univ.filter pred ⊆
      s.biUnion fun b ↦
        (Optimization.topKSupport (L b) (K b)
          (WithLp.toLp 2 fun k : L b ↦ x k.1)).image Subtype.val := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨b, hb, hjb, htop⟩
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨⟨j, hjb⟩, htop, rfl⟩⟩
  have hcard : (Finset.univ.filter pred).card ≤ ∑ b ∈ s, K b := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hcard_top :=
      Optimization.card_topKSupport (L b) (K b) (WithLp.toLp 2 fun k : L b ↦ x k.1)
    have hle : (Optimization.topKSupport (L b) (K b)
        (WithLp.toLp 2 fun k : L b ↦ x k.1)).card ≤ K b :=
      hcard_top.le.trans (min_le_left _ _)
    exact Finset.card_image_le.trans hle
  exact_mod_cast hcard

end ShardingMask

/-! ### Global and masked federated objectives -/

section Objectives

variable {κ ι : Type*} [Fintype κ]

/-- Global federated objective `F(x) = (1 / N) ∑_{i ∈ [N]} F_i(x)`. -/
def globalObjective (F : κ → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, F i x

/-- Definitional unfolding of `globalObjective`. -/
theorem globalObjective_def (F : κ → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    globalObjective F x = (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, F i x := rfl

/-- Federated objective with static client binary masks
`F(x, M) = (1 / N) ∑_{i ∈ [N]} F_i(x ⊙ M_i)`. -/
def staticMaskedGlobalObjective (F : κ → EuclideanSpace ℝ ι → ℝ)
    (M : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, F i (hadamard x (M i))

/-- Definitional unfolding of `staticMaskedGlobalObjective`. -/
theorem staticMaskedGlobalObjective_def (F : κ → EuclideanSpace ℝ ι → ℝ)
    (M : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    staticMaskedGlobalObjective F M x =
      (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, F i (hadamard x (M i)) := rfl

/-- Masked federated objective `F(x, ℳ(x)) = (1 / N) ∑_{i ∈ [N]} F_i(x ⊙ ℳ^{(i)}(x))`. -/
def maskedGlobalObjective (F : κ → EuclideanSpace ℝ ι → ℝ)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, F i (hadamard x (M i x))

/-- Definitional unfolding of `maskedGlobalObjective`. -/
theorem maskedGlobalObjective_def (F : κ → EuclideanSpace ℝ ι → ℝ)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    maskedGlobalObjective F M x =
      (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, F i (hadamard x (M i x)) := rfl

/-- When each client mask map is constant `M i`, `maskedGlobalObjective` equals
`staticMaskedGlobalObjective`. -/
theorem maskedGlobalObjective_const (F : κ → EuclideanSpace ℝ ι → ℝ)
    (M : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    maskedGlobalObjective F (fun i _ ↦ M i) x = staticMaskedGlobalObjective F M x := rfl

/-- When every client mask is identically `1`, `maskedGlobalObjective` reduces to
`globalObjective`. -/
theorem maskedGlobalObjective_ones (F : κ → EuclideanSpace ℝ ι → ℝ)
    (M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (hones : ∀ i j, M i x j = 1) :
    maskedGlobalObjective F M x = globalObjective F x := by
  rw [maskedGlobalObjective_def, globalObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhad : hadamard x (M i x) = x := by
    ext j
    simp [hones i j]
  rw [hhad]

/-- If every client objective `F i` has `L`-Lipschitz gradient `g i`, then `globalObjective F` has
`L`-Lipschitz gradient `(1 / N) • ∑ i, g i`. -/
theorem hasLipschitzGrad_globalObjective [Nonempty κ] [Fintype ι] {L : ℝ}
    (F : κ → EuclideanSpace ℝ ι → ℝ)
    (g : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hsmooth : ∀ i : κ, TauCeti.HasLipschitzGrad L (F i) (g i)) :
    TauCeti.HasLipschitzGrad L (globalObjective F)
      (fun x ↦ (Fintype.card κ : ℝ)⁻¹ • ∑ i : κ, g i x) := by
  have hL : 0 ≤ L := (hsmooth (Classical.arbitrary κ)).nonneg
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum_fderiv :
        HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ∑ i : κ, F i z)
          (∑ i : κ, innerSL ℝ (g i x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hsmooth i).hasFDerivAt x
    have hsmul := hsum_fderiv.const_smul (Fintype.card κ : ℝ)⁻¹
    refine hsmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, sum_inner]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le),
      ← Finset.sum_sub_distrib]
    calc (Fintype.card κ : ℝ)⁻¹ * ‖∑ i : κ, (g i x - g i y)‖
        ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ‖g i x - g i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard_pos.le)
      _ ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _i : κ, L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz x y)
            (inv_nonneg.mpr hcard_pos.le)
      _ = L * ‖x - y‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_pos.ne', one_mul]

end Objectives

end Papers.arxiv_2407_19389
