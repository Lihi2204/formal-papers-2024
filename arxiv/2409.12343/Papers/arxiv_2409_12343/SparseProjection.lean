module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Mustafa Celebi Pinar,
   "Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization",
   arXiv:2409.12343, https://arxiv.org/abs/2409.12343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Sort

import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Sparse Vector Projections and Diagonal Scaling Subproblems

This module formalizes the foundational sparsity-constrained Euclidean geometry and diagonal
Bregman scaling operators from Fatih Selim Aktaş and Mustafa Çelebi Pınar,
"Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization" (`arXiv:2409.12343`).

## Main declarations

- `Papers.arxiv_2409_12343.sparseSet`, `Papers.arxiv_2409_12343.isClosed_sparseSet`:
  the $s$-sparse vector set $C_s = \{x \in \mathbb{R}^\iota : \|x\|_0 \le s\}$, closedness,
  monotonicity, and zero membership.
- `Papers.arxiv_2409_12343.activeSupport`, `Papers.arxiv_2409_12343.zeroSupport`,
  `Papers.arxiv_2409_12343.activeSupport_subset_of_norm_sub_lt`,
  `Papers.arxiv_2409_12343.activeSupport_eq_of_norm_sub_lt`:
  active support $I_1(x) = \{i : x_i \ne 0\}$ and zero support $I_0(x) = \{i : x_i = 0\}$,
  complementarity, and local support persistence / identification under Euclidean perturbations.
- `Papers.arxiv_2409_12343.IsSparseProj`, `Papers.arxiv_2409_12343.sparseProj`,
  `Papers.arxiv_2409_12343.sLargestAbs`,
  `Papers.arxiv_2409_12343.isSparseProj_iff_inner`,
  `Papers.arxiv_2409_12343.isSparseProj_iff_support_and_le`,
  `Papers.arxiv_2409_12343.isSparseProj_self_iff`:
  set-valued Euclidean projection $\mathcal{P}_{C_s}$ onto $C_s$, explicit top-$s$ magnitude
  selector, $s$-largest coordinate magnitude $M_s(y)$, Hilbert-space inner-product optimality, and
  support-threshold characterizations.
- `Papers.arxiv_2409_12343.diagQuad`, `Papers.arxiv_2409_12343.diagScaleSqrt`,
  `Papers.arxiv_2409_12343.diagScaleInvSqrt`,
  `Papers.arxiv_2409_12343.inner_add_half_diagQuad_eq`,
  `Papers.arxiv_2409_12343.isMinOn_diagQuad_subproblem_iff_isSparseProj`:
  positive-definite diagonal quadratic form $\|x\|_D^2$, scaling operators $D^{1/2}$ and $D^{-1/2}$,
  three-point Bregman identity, and exact reduction of the diagonally scaled quadratic subproblem
  over $C_s$ to Euclidean projection onto $C_s$.

## Source correspondence

Corresponds to Sections 1, 3, and 4 of `main.tex`:
- Section 1: `sparseSet`, `activeSupport`, `zeroSupport`, and support
  persistence lemmas used in Section 4.2.
- Section 4:
  `IsSparseProj`, `sparseProj`, `sLargestAbs`, `isSparseProj_iff_support_and_le`, and
  `isSparseProj_self_iff`.
- Section 3–4: `diagQuad`, `diagScaleSqrt`, `diagScaleInvSqrt`,
  `diagQuad_three_point`, `inner_add_half_diagQuad_eq`, and
  `isMinOn_diagQuad_subproblem_iff_isSparseProj`.

## Formalization Notes

In `main.tex`, the intermediate
completing-the-square display writes `- D^{-1/2}\nabla f(x)` inside
`||D^{1/2}(y-x) - D^{-1/2}\nabla f(x)||_2^2` (where `+` is required) and omits grouping
parentheses around `D^{1/2} x - D^{-1/2} \nabla f(x)` in the third line; the resulting projection
formula in `\label{eq:D_descent_solution}`
($z^* \in \mathcal{P}_{C_s}(D^{1/2} x - D^{-1/2} \nabla f(x))$, $y^* = D^{-1/2} z^*$) is exact
and is formalized in `inner_add_half_diagQuad_eq` and
`isMinOn_diagQuad_subproblem_iff_isSparseProj`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2409_12343

/-! ### 1. Sparse vector set $C_s$ and coordinate supports -/

/-- The set of $s$-sparse vectors $C_s = \{x \in \mathbb{R}^\iota : \|x\|_0 \le s\}$. -/
def sparseSet (ι : Type*) [Fintype ι] (s : ℕ) : Set (EuclideanSpace ℝ ι) :=
  {x | EuclideanSpace.l0Norm x ≤ s}

/-- Definitional equality for `sparseSet`. -/
lemma sparseSet_def (ι : Type*) [Fintype ι] (s : ℕ) :
    sparseSet ι s = {x | EuclideanSpace.l0Norm x ≤ s} := rfl

/-- Membership characterization for `sparseSet`. -/
@[simp, grind =] lemma mem_sparseSet_iff {ι : Type*} [Fintype ι] {s : ℕ}
    {x : EuclideanSpace ℝ ι} : x ∈ sparseSet ι s ↔ EuclideanSpace.l0Norm x ≤ s := Iff.rfl

/-- The zero vector belongs to `sparseSet ι s` for every sparsity level $s$. -/
theorem zero_mem_sparseSet (ι : Type*) [Fintype ι] (s : ℕ) :
    (0 : EuclideanSpace ℝ ι) ∈ sparseSet ι s := by
  simp [mem_sparseSet_iff]

/-- Monotonicity of `sparseSet ι s` in the sparsity bound $s$. -/
theorem sparseSet_mono {ι : Type*} [Fintype ι] {s t : ℕ} (hst : s ≤ t) :
    sparseSet ι s ⊆ sparseSet ι t :=
  fun _ hx ↦ le_trans hx hst

/-- When the ambient dimension $|\iota| \le s$, every vector in `EuclideanSpace ℝ ι` is
$s$-sparse. -/
theorem sparseSet_eq_univ_of_card_le {ι : Type*} [Fintype ι] {s : ℕ}
    (hs : Fintype.card ι ≤ s) : sparseSet ι s = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ (EuclideanSpace.l0Norm_le_card x).trans hs

/-- Topological closedness of the $s$-sparse set $C_s \subseteq \mathbb{R}^\iota$. -/
theorem isClosed_sparseSet (ι : Type*) [Fintype ι] (s : ℕ) :
    IsClosed (sparseSet ι s) := by
  classical
  rw [← isOpen_compl_iff]
  have hcompl : (sparseSet ι s)ᶜ =
      ⋃ (S : Finset ι), ⋃ (_ : s < S.card), ⋂ i ∈ S, {x : EuclideanSpace ℝ ι | x i ≠ 0} := by
    ext x
    simp only [Set.mem_compl_iff, mem_sparseSet_iff, not_le, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · intro hlt
      refine ⟨Finset.univ.filter (fun i : ι ↦ x i ≠ 0), ?_, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
      simpa [EuclideanSpace.l0Norm_def] using hlt
    · rintro ⟨S, hcard, hne⟩
      have hsub : S ⊆ Finset.univ.filter (fun i : ι ↦ x i ≠ 0) :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne i hi⟩
      rw [EuclideanSpace.l0Norm_def]
      exact lt_of_lt_of_le hcard (Finset.card_le_card hsub)
  rw [hcompl]
  refine isOpen_iUnion fun S ↦ isOpen_iUnion fun _ ↦
    S.finite_toSet.isOpen_biInter fun i _ ↦ ?_
  exact isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)

/-- Active support $I_1(x) = \{i \in \iota : x_i \ne 0\}$ of a vector $x$. -/
noncomputable def activeSupport {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : Finset ι := by
  classical exact Finset.univ.filter (fun i : ι ↦ x i ≠ 0)

/-- Zero support $I_0(x) = \{i \in \iota : x_i = 0\}$ of a vector $x$. -/
noncomputable def zeroSupport {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : Finset ι := by
  classical exact Finset.univ.filter (fun i : ι ↦ x i = 0)

/-- Membership in `activeSupport x` characterizes nonzero coordinates. -/
@[simp, grind =] lemma mem_activeSupport_iff {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} {i : ι} : i ∈ activeSupport x ↔ x i ≠ 0 := by
  classical simp [activeSupport]

/-- Membership in `zeroSupport x` characterizes vanishing coordinates. -/
@[simp, grind =] lemma mem_zeroSupport_iff {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} {i : ι} : i ∈ zeroSupport x ↔ x i = 0 := by
  classical simp [zeroSupport]

/-- Non-membership in `activeSupport x` is equivalent to membership in `zeroSupport x`. -/
lemma notMem_activeSupport_iff {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} {i : ι} : i ∉ activeSupport x ↔ i ∈ zeroSupport x := by
  simp

/-- Non-membership in `zeroSupport x` is equivalent to membership in `activeSupport x`. -/
lemma notMem_zeroSupport_iff {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} {i : ι} : i ∉ zeroSupport x ↔ i ∈ activeSupport x := by
  simp

/-- The active support of the zero vector is empty. -/
@[simp] theorem activeSupport_zero (ι : Type*) [Fintype ι] :
    activeSupport (0 : EuclideanSpace ℝ ι) = ∅ := by
  ext i; simp

/-- The zero support of the zero vector is the full index set. -/
@[simp] theorem zeroSupport_zero (ι : Type*) [Fintype ι] :
    zeroSupport (0 : EuclideanSpace ℝ ι) = Finset.univ := by
  ext i; simp

/-- The cardinality of `activeSupport x` equals `EuclideanSpace.l0Norm x`. -/
theorem card_activeSupport_eq_l0Norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    (activeSupport x).card = EuclideanSpace.l0Norm x := by
  classical rw [activeSupport, EuclideanSpace.l0Norm_def]

/-- `activeSupport x` and `zeroSupport x` are disjoint. -/
theorem disjoint_activeSupport_zeroSupport {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    Disjoint (activeSupport x) (zeroSupport x) :=
  Finset.disjoint_left.mpr fun _ h1 h0 ↦ (mem_activeSupport_iff.mp h1) (mem_zeroSupport_iff.mp h0)

/-- `activeSupport x` and `zeroSupport x` partition `Finset.univ`. -/
theorem activeSupport_union_zeroSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : activeSupport x ∪ zeroSupport x = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_activeSupport_iff, mem_zeroSupport_iff, Finset.mem_univ,
    iff_true]
  exact ne_or_eq (x i) 0

/-- Sum of active-support and zero-support cardinalities equals `Fintype.card ι`. -/
theorem card_activeSupport_add_card_zeroSupport {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) : (activeSupport x).card + (zeroSupport x).card = Fintype.card ι := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_activeSupport_zeroSupport x),
    activeSupport_union_zeroSupport, Finset.card_univ]

/-- Any nonzero vector has nonempty active support. -/
theorem activeSupport_nonempty_of_ne_zero {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) : (activeSupport x).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  apply hx
  ext i
  have hi : i ∉ activeSupport x := hemp ▸ Finset.notMem_empty i
  exact mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hi)

/-- Any vector with strictly positive $\ell_0$ cardinality has nonempty active support. -/
theorem activeSupport_nonempty_of_l0Norm_pos {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} (hx : 0 < EuclideanSpace.l0Norm x) : (activeSupport x).Nonempty :=
  Finset.card_pos.mp (by rw [card_activeSupport_eq_l0Norm]; exact hx)

/-- If $\|x - y\|_2 < |y_i|$ for every $i \in I_1(y)$, then $I_1(y) \subseteq I_1(x)$. -/
theorem activeSupport_subset_of_forall_norm_sub_lt {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℝ ι} (h : ∀ i ∈ activeSupport y, ‖x - y‖ < |y i|) :
    activeSupport y ⊆ activeSupport x := by
  intro i hi
  rw [mem_activeSupport_iff]
  intro hxi
  have hcoord : |y i| ≤ ‖x - y‖ := by
    calc |y i| = |(x - y) i| := by simp [hxi]
      _ ≤ ‖WithLp.ofLp (x - y)‖ := EuclideanSpace.abs_apply_le_pi_norm (x - y) i
      _ ≤ ‖x - y‖ := EuclideanSpace.pi_norm_le_norm (x - y)
  exact (h i hi).not_ge hcoord

/-- Local support persistence: if $\|x - y\|_2 < \min_{i \in I_1(y)} |y_i|$, then
$I_1(y) \subseteq I_1(x)$. -/
theorem activeSupport_subset_of_norm_sub_lt {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℝ ι} (hy : (activeSupport y).Nonempty)
    (h : ‖x - y‖ < (activeSupport y).inf' hy (fun i ↦ |y i|)) :
    activeSupport y ⊆ activeSupport x :=
  activeSupport_subset_of_forall_norm_sub_lt fun _ hi ↦
    lt_of_lt_of_le h (Finset.inf'_le (fun j ↦ |y j|) hi)

/-- Exact support identification at full sparsity: if $\|y\|_0 = s$, $x \in C_s$, and
$\|x - y\|_2 < \min_{i \in I_1(y)} |y_i|$, then $I_1(x) = I_1(y)$. -/
theorem activeSupport_eq_of_norm_sub_lt {ι : Type*} [Fintype ι] {s : ℕ}
    {x y : EuclideanSpace ℝ ι} (hy : (activeSupport y).Nonempty)
    (hys : EuclideanSpace.l0Norm y = s) (hx : x ∈ sparseSet ι s)
    (h : ‖x - y‖ < (activeSupport y).inf' hy (fun i ↦ |y i|)) :
    activeSupport x = activeSupport y := by
  refine (Finset.eq_of_subset_of_card_le (activeSupport_subset_of_norm_sub_lt hy h) ?_).symm
  rw [card_activeSupport_eq_l0Norm, card_activeSupport_eq_l0Norm, hys]
  exact mem_sparseSet_iff.mp hx

/-! ### 2. Sparse Euclidean projection $\mathcal{P}_{C_s}$ and $s$-largest magnitude $M_s$ -/

/-- Set-valued Euclidean projection predicate onto $C_s$:
$z \in \mathcal{P}_{C_s}(y)$ iff $z \in C_s$ and $\|z - y\|_2^2 \le \|u - y\|_2^2$ for all
$u \in C_s$. -/
def IsSparseProj {ι : Type*} [Fintype ι] (s : ℕ) (y z : EuclideanSpace ℝ ι) : Prop :=
  z ∈ sparseSet ι s ∧ ∀ u ∈ sparseSet ι s, ‖z - y‖ ^ 2 ≤ ‖u - y‖ ^ 2

/-- Definitional equality for `IsSparseProj`. -/
lemma isSparseProj_def {ι : Type*} [Fintype ι] (s : ℕ) (y z : EuclideanSpace ℝ ι) :
    IsSparseProj s y z =
      (z ∈ sparseSet ι s ∧ ∀ u ∈ sparseSet ι s, ‖z - y‖ ^ 2 ≤ ‖u - y‖ ^ 2) := rfl

/-- Logical equivalence characterizing `IsSparseProj`. -/
@[simp, grind =] lemma isSparseProj_iff {ι : Type*} [Fintype ι]
    (s : ℕ) (y z : EuclideanSpace ℝ ι) :
    IsSparseProj s y z ↔ z ∈ sparseSet ι s ∧ ∀ u ∈ sparseSet ι s, ‖z - y‖ ^ 2 ≤ ‖u - y‖ ^ 2 :=
  Iff.rfl

/-- Norm-level characterization of `IsSparseProj`. -/
theorem isSparseProj_iff_norm {ι : Type*} [Fintype ι] (s : ℕ) (y z : EuclideanSpace ℝ ι) :
    IsSparseProj s y z ↔ z ∈ sparseSet ι s ∧ ∀ u ∈ sparseSet ι s, ‖z - y‖ ≤ ‖u - y‖ := by
  rw [isSparseProj_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  exact sq_le_sq₀ (norm_nonneg (z - y)) (norm_nonneg (u - y))

/-- Reformulation of `IsSparseProj` via `IsMinOn`. -/
theorem isSparseProj_iff_isMinOn {ι : Type*} [Fintype ι] (s : ℕ) (y z : EuclideanSpace ℝ ι) :
    IsSparseProj s y z ↔
      z ∈ sparseSet ι s ∧ IsMinOn (fun u ↦ ‖u - y‖ ^ 2) (sparseSet ι s) z :=
  Iff.rfl

/-- Any vector already in $C_s$ is a sparse projection of itself. -/
theorem isSparseProj_self {ι : Type*} [Fintype ι] {s : ℕ} {y : EuclideanSpace ℝ ι}
    (hy : y ∈ sparseSet ι s) : IsSparseProj s y y :=
  ⟨hy, fun u _ ↦ by rw [sub_self, norm_zero, sq, mul_zero]; exact sq_nonneg _⟩

/-- Projection onto $C_0 = \{0\}$ uniquely selects $0$. -/
theorem isSparseProj_zero_iff {ι : Type*} [Fintype ι] (y z : EuclideanSpace ℝ ι) :
    IsSparseProj 0 y z ↔ z = 0 := by
  rw [isSparseProj_iff]
  constructor
  · rintro ⟨hz, _⟩
    exact (EuclideanSpace.l0Norm_eq_zero_iff z).mp (Nat.eq_zero_of_le_zero hz)
  · rintro rfl
    refine ⟨zero_mem_sparseSet ι 0, fun u hu ↦ ?_⟩
    have hu0 : u = 0 := (EuclideanSpace.l0Norm_eq_zero_iff u).mp (Nat.eq_zero_of_le_zero hu)
    rw [hu0]

private lemma norm_sub_sq_eq_add_sub_two_inner {ι : Type*} [Fintype ι]
    (y z u : EuclideanSpace ℝ ι) :
    ‖u - y‖ ^ 2 = ‖z - y‖ ^ 2 + ‖u - z‖ ^ 2 - 2 * ⟪y - z, u - z⟫_ℝ := by
  have hsub : u - y = (u - z) - (y - z) := by abel
  rw [hsub, norm_sub_sq_real (u - z) (y - z), norm_sub_rev y z, real_inner_comm (u - z) (y - z)]
  ring

/-- Inner-product variational characterization of `IsSparseProj`:
$z \in \mathcal{P}_{C_s}(y)$ iff $z \in C_s$ and
$2 \langle y - z, u - z \rangle \le \|u - z\|_2^2$ for all $u \in C_s$. -/
theorem isSparseProj_iff_inner {ι : Type*} [Fintype ι] (s : ℕ) (y z : EuclideanSpace ℝ ι) :
    IsSparseProj s y z ↔
      z ∈ sparseSet ι s ∧ ∀ u ∈ sparseSet ι s, 2 * ⟪y - z, u - z⟫_ℝ ≤ ‖u - z‖ ^ 2 := by
  rw [isSparseProj_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  rw [norm_sub_sq_eq_add_sub_two_inner y z u]
  constructor <;> intro h <;> linarith

/-- Quadratic inner-product characterization of `IsSparseProj`:
$z \in \mathcal{P}_{C_s}(y)$ iff $z \in C_s$ and
$\|z\|_2^2 - 2 \langle y, z \rangle \le \|u\|_2^2 - 2 \langle y, u \rangle$ for all $u \in C_s$. -/
theorem isSparseProj_iff_norm_sq_sub_inner {ι : Type*} [Fintype ι]
    (s : ℕ) (y z : EuclideanSpace ℝ ι) :
    IsSparseProj s y z ↔
      z ∈ sparseSet ι s ∧
        ∀ u ∈ sparseSet ι s, ‖z‖ ^ 2 - 2 * ⟪y, z⟫_ℝ ≤ ‖u‖ ^ 2 - 2 * ⟪y, u⟫_ℝ := by
  rw [isSparseProj_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  rw [norm_sub_sq_real z y, norm_sub_sq_real u y, real_inner_comm z y, real_inner_comm u y]
  constructor <;> intro h <;> linarith

private lemma norm_sub_sq_sub_single_pert {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y z : EuclideanSpace ℝ ι) (i : ι) (c : ℝ) :
    ‖z - y‖ ^ 2 - ‖(z + c • EuclideanSpace.single i (1 : ℝ)) - y‖ ^ 2 =
      (z i - y i) ^ 2 - (z i + c - y i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma norm_sub_sq_swap_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y z : EuclideanSpace ℝ ι) {i j : ι} (hij : i ≠ j) (hzi : z i = y i) (hzj : z j = 0) :
    ‖(z - z i • EuclideanSpace.single i (1 : ℝ) + y j • EuclideanSpace.single j (1 : ℝ)) - y‖ ^ 2 -
      ‖z - y‖ ^ 2 = (y i) ^ 2 - (y j) ^ 2 := by
  set u : EuclideanSpace ℝ ι :=
    z - z i • EuclideanSpace.single i (1 : ℝ) + y j • EuclideanSpace.single j (1 : ℝ)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]
  have hsplit : ∑ k : ι, ((u - y) k ^ 2 - (z - y) k ^ 2) =
      ((u - y) i ^ 2 - (z - y) i ^ 2) + ((u - y) j ^ 2 - (z - y) j ^ 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, ((u - y) k ^ 2 - (z - y) k ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [u, hki, hkj]
    rw [hrest, add_zero]
  rw [hsplit]
  have hui : (u - y) i = -y i := by simp [u, hij, hzi]
  have hzi' : (z - y) i = 0 := by simp [hzi]
  have huj : (u - y) j = 0 := by simp [u, hij.symm, hzj]
  have hzj' : (z - y) j = -y j := by simp [hzj]
  rw [hui, hzi', huj, hzj']
  ring

private lemma sum_sq_le_sum_sq_of_card_le {ι : Type*} {A B : Finset ι}
    {f : ι → ℝ} (hcard : B.card ≤ A.card)
    (hle : ∀ j ∈ B, ∀ i ∈ A, (f j) ^ 2 ≤ (f i) ^ 2) :
    ∑ j ∈ B, (f j) ^ 2 ≤ ∑ i ∈ A, (f i) ^ 2 := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp only [Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hA : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hB) hcard)
    obtain ⟨j₀, hj₀, hmax⟩ := B.exists_mem_eq_sup' hB (fun j ↦ (f j) ^ 2)
    calc ∑ j ∈ B, (f j) ^ 2
        ≤ ∑ _j ∈ B, (f j₀) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ hmax ▸ Finset.le_sup' (fun k ↦ (f k) ^ 2) hj
      _ = B.card • (f j₀) ^ 2 := Finset.sum_const _
      _ ≤ A.card • (f j₀) ^ 2 := nsmul_le_nsmul_left (sq_nonneg _) hcard
      _ = ∑ _i ∈ A, (f j₀) ^ 2 := (Finset.sum_const _).symm
      _ ≤ ∑ i ∈ A, (f i) ^ 2 := Finset.sum_le_sum fun i hi ↦ hle j₀ hj₀ i hi

/-- Support and coordinate-dominance characterization of `IsSparseProj`:
$z \in \mathcal{P}_{C_s}(y)$ if and only if $z \in C_s$, $z_i = y_i$ on $I_1(z)$, $z = y$ whenever
$\|z\|_0 < s$, and $|y_j| \le |y_i|$ for all $i \in I_1(z)$ and $j \in I_0(z)$ whenever
$\|z\|_0 = s$. -/
theorem isSparseProj_iff_support_and_le {ι : Type*} [Fintype ι]
    (s : ℕ) (y z : EuclideanSpace ℝ ι) :
    IsSparseProj s y z ↔
      z ∈ sparseSet ι s ∧
        (∀ i ∈ activeSupport z, z i = y i) ∧
        (EuclideanSpace.l0Norm z < s → z = y) ∧
        (EuclideanSpace.l0Norm z = s →
          ∀ i ∈ activeSupport z, ∀ j ∈ zeroSupport z, |y j| ≤ |y i|) := by
  classical
  constructor
  · rintro ⟨hz, hmin⟩
    have hact : ∀ i ∈ activeSupport z, z i = y i := by
      intro i hi
      set u : EuclideanSpace ℝ ι := z + (y i - z i) • EuclideanSpace.single i (1 : ℝ)
      have hu_sub : activeSupport u ⊆ activeSupport z := by
        intro k hk
        rw [mem_activeSupport_iff] at hk ⊢
        by_cases hki : k = i
        · exact hki ▸ (mem_activeSupport_iff.mp hi)
        · simpa [u, PiLp.single_apply, hki] using hk
      have hu_mem : u ∈ sparseSet ι s := by
        rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
        exact (Finset.card_le_card hu_sub).trans (by rw [card_activeSupport_eq_l0Norm]; exact hz)
      have hle := hmin u hu_mem
      have hdiff := norm_sub_sq_sub_single_pert y z i (y i - z i)
      have hzero : (z i + (y i - z i) - y i) ^ 2 = 0 := by ring
      rw [hzero, sub_zero] at hdiff
      have hsq : (z i - y i) ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    refine ⟨hz, hact, ?_, ?_⟩
    · intro hl0
      ext j
      by_cases hj : j ∈ activeSupport z
      · exact hact j hj
      · have hzj : z j = 0 := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hj)
        set u : EuclideanSpace ℝ ι := z + y j • EuclideanSpace.single j (1 : ℝ)
        have hu_sub : activeSupport u ⊆ insert j (activeSupport z) := by
          intro k hk
          rw [mem_activeSupport_iff] at hk
          rw [Finset.mem_insert, mem_activeSupport_iff]
          by_cases hkj : k = j
          · exact Or.inl hkj
          · exact Or.inr (by simpa [u, PiLp.single_apply, hkj] using hk)
        have hu_mem : u ∈ sparseSet ι s := by
          rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
          exact (Finset.card_le_card hu_sub).trans
            ((Finset.card_insert_le _ _).trans (by rw [card_activeSupport_eq_l0Norm]; omega))
        have hle := hmin u hu_mem
        have hdiff := norm_sub_sq_sub_single_pert y z j (y j)
        have hzero : (z j - y j) ^ 2 - (z j + y j - y j) ^ 2 = (y j) ^ 2 := by
          rw [hzj]
          ring
        rw [hzero] at hdiff
        have hsq : (y j) ^ 2 ≤ 0 := by linarith
        have hyj : y j = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
        rw [hzj, hyj]
    · intro hl0 i hi j hj
      have hzi_ne : z i ≠ 0 := mem_activeSupport_iff.mp hi
      have hzj : z j = 0 := mem_zeroSupport_iff.mp hj
      have hij : i ≠ j := fun h ↦ hzi_ne (h ▸ hzj)
      set u : EuclideanSpace ℝ ι :=
        z - z i • EuclideanSpace.single i (1 : ℝ) + y j • EuclideanSpace.single j (1 : ℝ)
      have hu_sub : activeSupport u ⊆ insert j ((activeSupport z).erase i) := by
        intro k hk
        rw [mem_activeSupport_iff] at hk
        rw [Finset.mem_insert, Finset.mem_erase, mem_activeSupport_iff]
        by_cases hkj : k = j
        · exact Or.inl hkj
        · right
          by_cases hki : k = i
          · exfalso; apply hk; simp [u, hki, hij]
          · exact ⟨hki, by simpa [u, PiLp.single_apply, hki, hkj] using hk⟩
      have hu_mem : u ∈ sparseSet ι s := by
        rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
        have hs1 : 1 ≤ s := by
          rw [← hl0, ← card_activeSupport_eq_l0Norm]
          exact Finset.one_le_card.mpr ⟨i, hi⟩
        have herase : ((activeSupport z).erase i).card = s - 1 := by
          rw [Finset.card_erase_of_mem hi, card_activeSupport_eq_l0Norm, hl0]
        exact (Finset.card_le_card hu_sub).trans
          ((Finset.card_insert_le _ _).trans (by rw [herase]; omega))
      have hle := hmin u hu_mem
      have hswap := norm_sub_sq_swap_two y z hij (hact i hi) hzj
      have hsq : (y j) ^ 2 ≤ (y i) ^ 2 := by linarith
      exact sq_le_sq.mp hsq
  · rintro ⟨hz, hact, hlt, heq⟩
    refine ⟨hz, fun u hu ↦ ?_⟩
    rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hz) with hl0 | hl0
    · rw [hlt hl0, sub_self, norm_zero, sq, mul_zero]
      exact sq_nonneg _
    · have hmax := heq hl0
      have hz_norm : ‖z - y‖ ^ 2 = ∑ k ∈ zeroSupport z, (y k) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, ← activeSupport_union_zeroSupport z,
          Finset.sum_union (disjoint_activeSupport_zeroSupport z)]
        have hact_zero : ∑ k ∈ activeSupport z, (z - y) k ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [hact k hk]
        have hzero_eq : ∑ k ∈ zeroSupport z, (z - y) k ^ 2 = ∑ k ∈ zeroSupport z, (y k) ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by simp [mem_zeroSupport_iff.mp hk]
        rw [hact_zero, zero_add, hzero_eq]
      have hu_norm : ∑ k ∈ zeroSupport u, (y k) ^ 2 ≤ ‖u - y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, ← activeSupport_union_zeroSupport u,
          Finset.sum_union (disjoint_activeSupport_zeroSupport u)]
        have hzero_eq : ∑ k ∈ zeroSupport u, (y k) ^ 2 = ∑ k ∈ zeroSupport u, (u - y) k ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by simp [mem_zeroSupport_iff.mp hk]
        rw [hzero_eq]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [hz_norm]
      refine le_trans ?_ hu_norm
      have hsub_z :
          zeroSupport z \ (zeroSupport z ∩ zeroSupport u) = activeSupport u \ activeSupport z := by
        ext k; simp [and_comm]
      have hsub_u :
          zeroSupport u \ (zeroSupport z ∩ zeroSupport u) = activeSupport z \ activeSupport u := by
        ext k; simp [and_comm]
      have hcard : (activeSupport u \ activeSupport z).card ≤
          (activeSupport z \ activeSupport u).card := by
        have h1 := Finset.card_inter_add_card_sdiff (activeSupport u) (activeSupport z)
        have h2 := Finset.card_inter_add_card_sdiff (activeSupport z) (activeSupport u)
        rw [Finset.inter_comm (activeSupport z) (activeSupport u)] at h2
        have hu_le : (activeSupport u).card ≤ (activeSupport z).card := by
          rw [card_activeSupport_eq_l0Norm, card_activeSupport_eq_l0Norm, hl0]
          exact mem_sparseSet_iff.mp hu
        omega
      have hle_diff :
          ∑ k ∈ zeroSupport z \ (zeroSupport z ∩ zeroSupport u), (y k) ^ 2 ≤
            ∑ k ∈ zeroSupport u \ (zeroSupport z ∩ zeroSupport u), (y k) ^ 2 := by
        rw [hsub_z, hsub_u]
        refine sum_sq_le_sum_sq_of_card_le hcard fun j hj i hi ↦ ?_
        rw [Finset.mem_sdiff] at hi hj
        exact sq_le_sq.mpr (hmax i hi.1 j (notMem_activeSupport_iff.mp hj.2))
      rw [← Finset.sum_sdiff
          (Finset.inter_subset_left (s₁ := zeroSupport z) (s₂ := zeroSupport u)),
        ← Finset.sum_sdiff
          (Finset.inter_subset_right (s₁ := zeroSupport z) (s₂ := zeroSupport u))]
      exact add_le_add_left hle_diff _

end Papers.arxiv_2409_12343

end

public section

namespace Papers.arxiv_2409_12343

private noncomputable def canonicalIndexEquiv (ι : Type*) [Fintype ι] :
    ι ≃ Fin (Fintype.card ι) := by
  classical exact (Fintype.truncEquivFin ι).out

private def absDescRel {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    (y : EuclideanSpace ℝ ι) (i j : ι) : Prop :=
  |y j| < |y i| ∨ (|y j| = |y i| ∧ e i ≤ e j)

private instance instIsTransAbsDescRel {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    (y : EuclideanSpace ℝ ι) : IsTrans ι (absDescRel e y) where
  trans a b c hab hbc := by
    rcases hab with hab | ⟨hab, hae⟩ <;> rcases hbc with hbc | ⟨hbc, hbe⟩
    · exact Or.inl (hbc.trans hab)
    · exact Or.inl (hbc ▸ hab)
    · exact Or.inl (hab ▸ hbc)
    · exact Or.inr ⟨hbc.trans hab, hae.trans hbe⟩

private instance instAntisymmAbsDescRel {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    (y : EuclideanSpace ℝ ι) : Std.Antisymm (absDescRel e y) where
  antisymm a b hab hba := by
    have hle1 : |y b| ≤ |y a| := hab.elim le_of_lt (fun h ↦ h.1.le)
    have hle2 : |y a| ≤ |y b| := hba.elim le_of_lt (fun h ↦ h.1.le)
    have heq : |y a| = |y b| := le_antisymm hle2 hle1
    have hae : e a ≤ e b := hab.elim (fun h ↦ False.elim (heq.symm.not_lt h)) And.right
    have hbe : e b ≤ e a := hba.elim (fun h ↦ False.elim (heq.not_lt h)) And.right
    exact e.injective (le_antisymm hae hbe)

private instance instTotalAbsDescRel {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    (y : EuclideanSpace ℝ ι) : Std.Total (absDescRel e y) where
  total a b := by
    rcases lt_trichotomy |y b| |y a| with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (e a) (e b) with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)

private noncomputable def sortedIndices {ι : Type*} [Fintype ι]
    (y : EuclideanSpace ℝ ι) : List ι := by
  classical
  exact (Finset.univ : Finset ι).sort (absDescRel (canonicalIndexEquiv ι) y)

private lemma length_sortedIndices {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    (sortedIndices y).length = Fintype.card ι := by
  classical simp [sortedIndices]

private lemma mem_sortedIndices {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) (i : ι) :
    i ∈ sortedIndices y := by
  classical simp [sortedIndices]

private lemma nodup_sortedIndices {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    (sortedIndices y).Nodup := by
  classical exact Finset.sort_nodup _ _

private lemma abs_getElem_sortedIndices_le {ι : Type*} [Fintype ι]
    (y : EuclideanSpace ℝ ι) {a b : ℕ} (hab : a ≤ b)
    (ha : a < (sortedIndices y).length) (hb : b < (sortedIndices y).length) :
    |y (sortedIndices y)[b]| ≤ |y (sortedIndices y)[a]| := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hp := (Finset.univ : Finset ι).pairwise_sort (absDescRel (canonicalIndexEquiv ι) y)
    have hrel := List.pairwise_iff_getElem.mp hp a b ha hb hlt
    exact hrel.elim le_of_lt (fun h ↦ h.1.le)

/-- Canonical hard-thresholding projection selector onto $C_s$, keeping the $s$ coordinates of
largest magnitude and zeroing the remaining entries. -/
noncomputable def sparseProj {ι : Type*} [Fintype ι]
    (s : ℕ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical
  exact WithLp.toLp 2 (fun i ↦ if i ∈ (sortedIndices y).take s then y i else 0)

private lemma activeSupport_sparseProj_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (y : EuclideanSpace ℝ ι) :
    activeSupport (sparseProj s y) ⊆ ((sortedIndices y).take s).toFinset := by
  intro i hi
  rw [mem_activeSupport_iff, sparseProj, PiLp.toLp_apply] at hi
  rw [List.mem_toFinset]
  by_contra hnot
  exact hi (ite_eq_right hnot)

/-- `sparseProj s y` belongs to the $s$-sparse set $C_s$. -/
theorem sparseProj_mem {ι : Type*} [Fintype ι] (s : ℕ) (y : EuclideanSpace ℝ ι) :
    sparseProj s y ∈ sparseSet ι s := by
  classical
  rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
  exact (Finset.card_le_card (activeSupport_sparseProj_subset s y)).trans
    ((List.toFinset_card_le _).trans (List.length_take_le s (sortedIndices y)))

/-- On its active support, `sparseProj s y` coincides coordinatewise with `y`. -/
theorem sparseProj_eq_self_of_mem_activeSupport {ι : Type*} [Fintype ι]
    (s : ℕ) (y : EuclideanSpace ℝ ι) {i : ι} (hi : i ∈ activeSupport (sparseProj s y)) :
    sparseProj s y i = y i := by
  classical
  rw [mem_activeSupport_iff] at hi
  rw [sparseProj, PiLp.toLp_apply] at hi ⊢
  split_ifs at hi ⊢ with hmem
  · rfl
  · exact False.elim (hi rfl)

/-- `sparseProj s y` is an exact sparse Euclidean projection of `y` onto $C_s$. -/
theorem isSparseProj_sparseProj {ι : Type*} [Fintype ι]
    (s : ℕ) (y : EuclideanSpace ℝ ι) : IsSparseProj s y (sparseProj s y) := by
  classical
  set z : EuclideanSpace ℝ ι := sparseProj s y
  set L : List ι := sortedIndices y
  rw [isSparseProj_iff_support_and_le]
  refine ⟨sparseProj_mem s y, fun i hi ↦ sparseProj_eq_self_of_mem_activeSupport s y hi, ?_, ?_⟩
  · intro hl0
    ext j
    by_cases hj : j ∈ L.take s
    · simp [z, sparseProj, L, hj]
    · have hnot_act : j ∉ activeSupport z := by
        rw [mem_activeSupport_iff]
        dsimp only [z]
        rw [sparseProj, PiLp.toLp_apply]
        simp [L, hj]
      have hzj : z j = 0 := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hnot_act)
      rw [hzj]
      by_contra hyj
      obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem (mem_sortedIndices y j)
      have hsk : s ≤ k := by
        by_contra hlt
        push Not at hlt
        have hmem : (L.take s)[k]'(by rw [List.length_take]; exact lt_min hlt hk) ∈ L.take s :=
          List.getElem_mem _
        rw [List.getElem_take, hLk] at hmem
        exact hj hmem
      have hsL : s ≤ L.length := hsk.trans hk.le
      have htake_sub : (L.take s).toFinset ⊆ activeSupport z := by
        intro i hi
        rw [List.mem_toFinset] at hi
        obtain ⟨m, hm, hLm⟩ := List.getElem_of_mem hi
        rw [List.length_take, min_eq_left hsL] at hm
        rw [List.getElem_take] at hLm
        have hmL : m < L.length := hm.trans_le hsL
        have hle : |y j| ≤ |y i| := by
          rw [← hLk, ← hLm]
          exact abs_getElem_sortedIndices_le y (hm.le.trans hsk) hmL hk
        have hyi : y i ≠ 0 := fun h0 ↦ hyj (abs_eq_zero.mp (le_antisymm
          (by simpa [h0] using hle) (abs_nonneg (y j)))).symm
        have himem : i ∈ L.take s := by
          have hmem : (L.take s)[m]'(by rw [List.length_take, min_eq_left hsL]; exact hm) ∈
              L.take s := List.getElem_mem _
          rwa [List.getElem_take, hLm] at hmem
        rw [mem_activeSupport_iff]
        dsimp only [z]
        rw [sparseProj, PiLp.toLp_apply]
        simp [L, himem, hyi]
      have hcard_eq : (L.take s).toFinset.card = s := by
        rw [List.toFinset_card_of_nodup (nodup_sortedIndices y).take, List.length_take,
          min_eq_left hsL]
      have hle_card : s ≤ EuclideanSpace.l0Norm z := by
        rw [← card_activeSupport_eq_l0Norm, ← hcard_eq]
        exact Finset.card_le_card htake_sub
      omega
  · intro hl0 i hi j hj
    have hi_take : i ∈ L.take s :=
      List.mem_toFinset.mp (activeSupport_sparseProj_subset s y hi)
    have hcard_eq : (L.take s).toFinset.card = s := by
      have h1 : s ≤ (L.take s).toFinset.card :=
        calc s = EuclideanSpace.l0Norm z := hl0.symm
          _ = (activeSupport z).card := (card_activeSupport_eq_l0Norm z).symm
          _ ≤ (L.take s).toFinset.card :=
            Finset.card_le_card (activeSupport_sparseProj_subset s y)
      have h2 : (L.take s).toFinset.card ≤ s :=
        (List.toFinset_card_le _).trans (List.length_take_le s L)
      exact le_antisymm h2 h1
    have hj_not_take : j ∉ L.take s := by
      intro hj_mem
      have heq_set : activeSupport z = (L.take s).toFinset :=
        Finset.eq_of_subset_of_card_le (activeSupport_sparseProj_subset s y)
          (by rw [hcard_eq, card_activeSupport_eq_l0Norm, hl0])
      have hj_act : j ∈ activeSupport z := heq_set ▸ (List.mem_toFinset.mpr hj_mem)
      exact (disjoint_activeSupport_zeroSupport z |> Finset.disjoint_left.mp) hj_act hj
    obtain ⟨m, hm, hLm⟩ := List.getElem_of_mem hi_take
    have hsL : s ≤ L.length := by
      by_contra hlt
      push Not at hlt
      rw [List.take_of_length_le hlt.le] at hj_not_take
      exact hj_not_take (mem_sortedIndices y j)
    rw [List.length_take, min_eq_left hsL] at hm
    rw [List.getElem_take] at hLm
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem (mem_sortedIndices y j)
    have hsk : s ≤ k := by
      by_contra hlt
      push Not at hlt
      have hmem : (L.take s)[k]'(by rw [List.length_take, min_eq_left hsL]; exact hlt) ∈
          L.take s := List.getElem_mem _
      rw [List.getElem_take, hLk] at hmem
      exact hj_not_take hmem
    rw [← hLm, ← hLk]
    exact abs_getElem_sortedIndices_le y (hm.le.trans hsk) (hm.trans_le hsL) hk

/-- Existence of a sparse Euclidean projection in $C_s$ for every $s \in \mathbb{N}$ and
$y \in \mathbb{R}^\iota$. -/
theorem exists_isSparseProj {ι : Type*} [Fintype ι] (s : ℕ) (y : EuclideanSpace ℝ ι) :
    ∃ z, IsSparseProj s y z :=
  ⟨sparseProj s y, isSparseProj_sparseProj s y⟩

/-- `sparseProj s y = y` whenever $y$ already belongs to $C_s$. -/
theorem sparseProj_eq_self {ι : Type*} [Fintype ι] {s : ℕ} {y : EuclideanSpace ℝ ι}
    (hy : y ∈ sparseSet ι s) : sparseProj s y = y := by
  have hproj := isSparseProj_sparseProj s y
  rw [isSparseProj_iff_support_and_le] at hproj
  rcases hproj with ⟨hz, hact, hlt, _⟩
  rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hz) with hl0 | hl0
  · exact hlt hl0
  · have hsub : activeSupport (sparseProj s y) ⊆ activeSupport y := by
      intro i hi
      rw [mem_activeSupport_iff] at hi ⊢
      rw [← hact i (mem_activeSupport_iff.mpr hi)]
      exact hi
    have heq_supp : activeSupport (sparseProj s y) = activeSupport y := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [card_activeSupport_eq_l0Norm, card_activeSupport_eq_l0Norm, hl0]
      exact mem_sparseSet_iff.mp hy
    ext i
    by_cases hi : i ∈ activeSupport (sparseProj s y)
    · exact hact i hi
    · have hz0 : sparseProj s y i = 0 :=
        mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hi)
      have hy0 : y i = 0 :=
        mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp (heq_supp ▸ hi))
      rw [hz0, hy0]

/-- `sparseProj s 0 = 0` for all $s \in \mathbb{N}$. -/
@[simp] theorem sparseProj_zero (ι : Type*) [Fintype ι] (s : ℕ) :
    sparseProj s (0 : EuclideanSpace ℝ ι) = 0 :=
  sparseProj_eq_self (zero_mem_sparseSet ι s)

/-- `sparseProj 0 y = 0` for every vector $y$. -/
@[simp] theorem sparseProj_zero_left {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    sparseProj 0 y = 0 :=
  (isSparseProj_zero_iff y (sparseProj 0 y)).mp (isSparseProj_sparseProj 0 y)

/-- The $s$-largest coordinate magnitude $M_s(y)$ of $y \in \mathbb{R}^\iota$, returning the $s$-th
largest entry of $(|y_i|)_{i \in \iota}$ when $1 \le s \le |\iota|$ and $0$ otherwise. -/
noncomputable def sLargestAbs {ι : Type*} [Fintype ι]
    (s : ℕ) (y : EuclideanSpace ℝ ι) : ℝ := by
  classical
  exact if h : 0 < s ∧ s ≤ Fintype.card ι then
    |y ((sortedIndices y)[s - 1]'(by rw [length_sortedIndices]; omega))|
  else 0

private lemma sLargestAbs_eq_getElem {ι : Type*} [Fintype ι]
    {s : ℕ} (hs : 0 < s) (hsc : s ≤ Fintype.card ι) (y : EuclideanSpace ℝ ι) :
    sLargestAbs s y =
      |y ((sortedIndices y)[s - 1]'(by rw [length_sortedIndices]; omega))| := by
  classical
  rw [sLargestAbs]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hs, hsc⟩)

/-- `sLargestAbs s y` is always nonnegative. -/
lemma sLargestAbs_nonneg {ι : Type*} [Fintype ι] (s : ℕ) (y : EuclideanSpace ℝ ι) :
    0 ≤ sLargestAbs s y := by
  classical
  rw [sLargestAbs]
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- `sLargestAbs 0 y = 0` for every vector $y$. -/
@[simp] theorem sLargestAbs_zero_left {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    sLargestAbs 0 y = 0 := by
  classical
  rw [sLargestAbs, dite_eq_right]
  intro h
  exact (lt_irrefl 0 h.1).elim

/-- When $|\iota| < s$, `sLargestAbs s y = 0`. -/
theorem sLargestAbs_of_card_lt {ι : Type*} [Fintype ι] {s : ℕ}
    (hs : Fintype.card ι < s) (y : EuclideanSpace ℝ ι) : sLargestAbs s y = 0 := by
  classical
  rw [sLargestAbs, dite_eq_right]
  intro h
  exact (hs.not_ge h.2).elim

private lemma le_card_filter_sLargestAbs_le {ι : Type*} [Fintype ι]
    {s : ℕ} (hs : 0 < s) (hsc : s ≤ Fintype.card ι) (y : EuclideanSpace ℝ ι) :
    s ≤ (Finset.univ.filter (fun i : ι ↦ sLargestAbs s y ≤ |y i|)).card := by
  classical
  set L : List ι := sortedIndices y
  have hsL : s ≤ L.length := by rw [length_sortedIndices]; exact hsc
  have hs1L : s - 1 < L.length := by rw [length_sortedIndices]; omega
  have hM : sLargestAbs s y = |y L[s - 1]| := sLargestAbs_eq_getElem hs hsc y
  have hsub : (L.take s).toFinset ⊆ Finset.univ.filter (fun i : ι ↦ sLargestAbs s y ≤ |y i|) := by
    intro i hi
    rw [List.mem_toFinset] at hi
    obtain ⟨m, hm, hLm⟩ := List.getElem_of_mem hi
    rw [List.length_take, min_eq_left hsL] at hm
    rw [List.getElem_take] at hLm
    have hmL : m < L.length := by rw [length_sortedIndices]; omega
    have hms : m ≤ s - 1 := by omega
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    rw [hM, ← hLm]
    exact abs_getElem_sortedIndices_le y hms hmL hs1L
  have hcard : (L.take s).toFinset.card = s := by
    rw [List.toFinset_card_of_nodup (nodup_sortedIndices y).take, List.length_take,
      min_eq_left hsL]
  calc s = (L.take s).toFinset.card := hcard.symm
    _ ≤ (Finset.univ.filter (fun i : ι ↦ sLargestAbs s y ≤ |y i|)).card :=
      Finset.card_le_card hsub

private lemma card_filter_sLargestAbs_lt_lt {ι : Type*} [Fintype ι]
    {s : ℕ} (hs : 0 < s) (hsc : s ≤ Fintype.card ι) (y : EuclideanSpace ℝ ι) :
    (Finset.univ.filter (fun i : ι ↦ sLargestAbs s y < |y i|)).card < s := by
  classical
  set L : List ι := sortedIndices y
  have hs1L : s - 1 < L.length := by rw [length_sortedIndices]; omega
  have hM : sLargestAbs s y = |y L[s - 1]| := sLargestAbs_eq_getElem hs hsc y
  have hsub : Finset.univ.filter (fun i : ι ↦ sLargestAbs s y < |y i|) ⊆
      (L.take (s - 1)).toFinset := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem (mem_sortedIndices y i)
    have hk_lt : k < s - 1 := by
      by_contra hle
      push Not at hle
      have hge := abs_getElem_sortedIndices_le y hle hs1L hk
      rw [hLk, ← hM] at hge
      exact hi.2.not_ge hge
    rw [List.mem_toFinset]
    have hmem : (L.take (s - 1))[k]'(by rw [List.length_take]; exact lt_min hk_lt hk) ∈
        L.take (s - 1) := List.getElem_mem _
    rwa [List.getElem_take, hLk] at hmem
  have hcard_le : (L.take (s - 1)).toFinset.card ≤ s - 1 :=
    (List.toFinset_card_le _).trans (List.length_take_le (s - 1) L)
  exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans hcard_le) (by omega)

/-- When $0 < s$ and $\|y\|_0 < s$, the $s$-largest coordinate magnitude vanishes: $M_s(y) = 0$. -/
theorem sLargestAbs_eq_zero_of_l0Norm_lt {ι : Type*} [Fintype ι] {s : ℕ}
    {y : EuclideanSpace ℝ ι} (hs : 0 < s) (hy : EuclideanSpace.l0Norm y < s) :
    sLargestAbs s y = 0 := by
  classical
  by_cases hsc : s ≤ Fintype.card ι
  · by_contra hne
    have hpos : 0 < sLargestAbs s y := lt_of_le_of_ne (sLargestAbs_nonneg s y) (Ne.symm hne)
    have hsub : Finset.univ.filter (fun i : ι ↦ sLargestAbs s y ≤ |y i|) ⊆ activeSupport y := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [mem_activeSupport_iff]
      exact abs_pos.mp (lt_of_lt_of_le hpos hi.2)
    have hle : s ≤ EuclideanSpace.l0Norm y := by
      rw [← card_activeSupport_eq_l0Norm]
      exact (le_card_filter_sLargestAbs_le hs hsc y).trans (Finset.card_le_card hsub)
    omega
  · push Not at hsc
    exact sLargestAbs_of_card_lt hsc y

/-- When $0 < s$ and $\|y\|_0 = s$, $M_s(y)$ equals $\min_{i \in I_1(y)} |y_i|$ and is
strictly positive. -/
theorem sLargestAbs_eq_inf'_of_l0Norm_eq {ι : Type*} [Fintype ι] {s : ℕ}
    {y : EuclideanSpace ℝ ι} (hs : 0 < s) (hy : EuclideanSpace.l0Norm y = s) :
    sLargestAbs s y =
      (activeSupport y).inf' (activeSupport_nonempty_of_l0Norm_pos (hy ▸ hs)) (fun i ↦ |y i|) ∧
      0 < sLargestAbs s y := by
  classical
  have hsc : s ≤ Fintype.card ι := hy ▸ EuclideanSpace.l0Norm_le_card y
  have hne_supp : (activeSupport y).Nonempty := activeSupport_nonempty_of_l0Norm_pos (hy ▸ hs)
  have hpos : 0 < sLargestAbs s y := by
    by_contra hle
    have hzero : sLargestAbs s y = 0 := le_antisymm (not_lt.mp hle) (sLargestAbs_nonneg s y)
    have hsub : activeSupport y ⊆ Finset.univ.filter (fun i : ι ↦ sLargestAbs s y < |y i|) := by
      intro i hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, by rw [hzero]; exact abs_pos.mpr (mem_activeSupport_iff.mp hi)⟩
    have hlt := card_filter_sLargestAbs_lt_lt hs hsc y
    have hcard : s ≤ (Finset.univ.filter (fun i : ι ↦ sLargestAbs s y < |y i|)).card :=
      calc s = EuclideanSpace.l0Norm y := hy.symm
        _ = (activeSupport y).card := (card_activeSupport_eq_l0Norm y).symm
        _ ≤ (Finset.univ.filter (fun i : ι ↦ sLargestAbs s y < |y i|)).card :=
          Finset.card_le_card hsub
    omega
  set T : Finset ι := Finset.univ.filter (fun i : ι ↦ sLargestAbs s y ≤ |y i|)
  have hT_sub : T ⊆ activeSupport y := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact mem_activeSupport_iff.mpr (abs_pos.mp (lt_of_lt_of_le hpos hi.2))
  have hT_eq : T = activeSupport y :=
    Finset.eq_of_subset_of_card_le hT_sub
      (by rw [card_activeSupport_eq_l0Norm, hy]; exact le_card_filter_sLargestAbs_le hs hsc y)
  have hle_inf : sLargestAbs s y ≤ (activeSupport y).inf' hne_supp (fun i ↦ |y i|) := by
    refine Finset.le_inf' hne_supp (fun i ↦ |y i|) fun i hi ↦ ?_
    have hiT : i ∈ T := hT_eq ▸ hi
    exact (Finset.mem_filter.mp hiT).2
  have hinf_le : (activeSupport y).inf' hne_supp (fun i ↦ |y i|) ≤ sLargestAbs s y := by
    have hs1L : s - 1 < (sortedIndices y).length := by rw [length_sortedIndices]; omega
    set iStar : ι := (sortedIndices y)[s - 1]
    have hM : sLargestAbs s y = |y iStar| := sLargestAbs_eq_getElem hs hsc y
    have hiStar_T : iStar ∈ T := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ iStar, hM.le⟩
    have hiStar_supp : iStar ∈ activeSupport y := hT_eq ▸ hiStar_T
    rw [hM]
    exact Finset.inf'_le (fun i ↦ |y i|) hiStar_supp
  exact ⟨le_antisymm hle_inf hinf_le, hpos⟩

/-- Support identification at full sparsity expressed in terms of `sLargestAbs s y`. -/
theorem activeSupport_eq_of_norm_sub_lt_sLargestAbs {ι : Type*} [Fintype ι] {s : ℕ}
    (hs : 0 < s) {x y : EuclideanSpace ℝ ι} (hys : EuclideanSpace.l0Norm y = s)
    (hx : x ∈ sparseSet ι s) (h : ‖x - y‖ < sLargestAbs s y) :
    activeSupport x = activeSupport y := by
  have hinf := (sLargestAbs_eq_inf'_of_l0Norm_eq hs hys).1
  exact activeSupport_eq_of_norm_sub_lt (activeSupport_nonempty_of_l0Norm_pos (hys ▸ hs))
    hys hx (hinf ▸ h)

/-- Self-threshold characterization of `IsSparseProj`: for $0 < s$ and $z \in C_s$,
$z \in \mathcal{P}_{C_s}(y)$ iff $z_i = y_i$ for all $i \in I_1(z)$ and
$|y_j| \le M_s(z)$ for all $j \in I_0(z)$. -/
theorem isSparseProj_self_iff {ι : Type*} [Fintype ι] {s : ℕ} (hs : 0 < s)
    {y z : EuclideanSpace ℝ ι} (hz : z ∈ sparseSet ι s) :
    IsSparseProj s y z ↔
      (∀ i ∈ activeSupport z, z i = y i) ∧ (∀ j ∈ zeroSupport z, |y j| ≤ sLargestAbs s z) := by
  rw [isSparseProj_iff_support_and_le]
  rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hz) with hl0 | hl0
  · have hM : sLargestAbs s z = 0 := sLargestAbs_eq_zero_of_l0Norm_lt hs hl0
    constructor
    · rintro ⟨_, hact, hlt, _⟩
      have hzy := hlt hl0
      refine ⟨hact, fun j hj ↦ ?_⟩
      rw [hM, ← hzy, mem_zeroSupport_iff.mp hj, abs_zero]
    · rintro ⟨hact, hzero⟩
      have hzy : z = y := by
        ext k
        by_cases hk : k ∈ activeSupport z
        · exact hact k hk
        · have hzk : z k = 0 := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hk)
          have hyk_le : |y k| ≤ 0 := hM ▸ hzero k (notMem_activeSupport_iff.mp hk)
          rw [hzk, abs_nonpos_iff.mp hyk_le]
      exact ⟨hz, hact, fun _ ↦ hzy, fun heq ↦ False.elim (hl0.ne heq)⟩
  · have hinf := (sLargestAbs_eq_inf'_of_l0Norm_eq hs hl0).1
    constructor
    · rintro ⟨_, hact, _, heq⟩
      have hmax := heq hl0
      refine ⟨hact, fun j hj ↦ ?_⟩
      rw [hinf]
      refine Finset.le_inf' _ (fun i ↦ |z i|) fun i hi ↦ ?_
      rw [hact i hi]
      exact hmax i hi j hj
    · rintro ⟨hact, hzero⟩
      refine ⟨hz, hact, fun hlt ↦ False.elim (hlt.ne hl0), fun _ i hi j hj ↦ ?_⟩
      calc |y j| ≤ sLargestAbs s z := hzero j hj
        _ = (activeSupport z).inf' _ (fun k ↦ |z k|) := hinf
        _ ≤ |z i| := Finset.inf'_le (fun k ↦ |z k|) hi
        _ = |y i| := by rw [hact i hi]

end Papers.arxiv_2409_12343

end

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2409_12343

/-! ### 3. Diagonal scaling operators and quadratic-to-projection reduction -/

/-- Weighted diagonal quadratic form $\|x\|_D^2 = \sum_{i \in \iota} d_i x_i^2$. -/
def diagQuad {ι : Type*} [Fintype ι] (d : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, d i * (x i) ^ 2

/-- Definitional equality for `diagQuad`. -/
lemma diagQuad_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    diagQuad d x = ∑ i : ι, d i * (x i) ^ 2 := rfl

/-- `diagQuad d 0 = 0` for any weight vector $d$. -/
@[simp, grind =] lemma diagQuad_zero {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    diagQuad d 0 = 0 := by
  simp [diagQuad_def]

/-- `diagQuad d` is even: `diagQuad d (-x) = diagQuad d x`. -/
@[simp, grind =] lemma diagQuad_neg {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (x : EuclideanSpace ℝ ι) : diagQuad d (-x) = diagQuad d x := by
  simp [diagQuad_def]

/-- Quadratic scaling of `diagQuad`: `diagQuad d (c • x) = c ^ 2 * diagQuad d x`. -/
@[simp, grind =] lemma diagQuad_smul {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    diagQuad d (c • x) = c ^ 2 * diagQuad d x := by
  rw [diagQuad_def, diagQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Nonnegativity of `diagQuad d x` when $d_i \ge 0$ for all $i$. -/
theorem diagQuad_nonneg {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (x : EuclideanSpace ℝ ι) : 0 ≤ diagQuad d x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg (x i))

/-- Strict positivity of `diagQuad d x` when $d_i > 0$ for all $i$ and $x \ne 0$. -/
theorem diagQuad_pos_of_ne_zero {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) : 0 < diagQuad d x := by
  obtain ⟨i₀, hi₀⟩ := activeSupport_nonempty_of_ne_zero hx
  have hterm : 0 < d i₀ * (x i₀) ^ 2 :=
    mul_pos (hd i₀) (sq_pos_of_ne_zero (mem_activeSupport_iff.mp hi₀))
  have hle : d i₀ * (x i₀) ^ 2 ≤ diagQuad d x :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg (x i))) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hterm hle

/-- Positive definiteness of `diagQuad d` when $d_i > 0$ for all $i$. -/
@[simp] theorem diagQuad_eq_zero_iff {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) : diagQuad d x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact diagQuad_zero d⟩
  by_contra hx
  exact (diagQuad_pos_of_ne_zero hd hx).ne' h0

/-- Upper bound `diagQuad d x ≤ C * ‖x‖ ^ 2` when $d_i \le C$ for all $i$. -/
theorem diagQuad_le_mul_norm_sq {ι : Type*} [Fintype ι] {d : ι → ℝ} {C : ℝ}
    (hd : ∀ i, d i ≤ C) (x : EuclideanSpace ℝ ι) : diagQuad d x ≤ C * ‖x‖ ^ 2 := by
  rw [diagQuad_def, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (x i))

/-- Lower bound `c * ‖x‖ ^ 2 ≤ diagQuad d x` when $c \le d_i$ for all $i$. -/
theorem mul_norm_sq_le_diagQuad {ι : Type*} [Fintype ι] {d : ι → ℝ} {c : ℝ}
    (hd : ∀ i, c ≤ d i) (x : EuclideanSpace ℝ ι) : c * ‖x‖ ^ 2 ≤ diagQuad d x := by
  rw [diagQuad_def, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (x i))

/-- Euclidean norm-squared bound `‖x‖ ^ 2 ≤ c⁻¹ * diagQuad d x` when $0 < c \le d_i$ for all $i$. -/
theorem norm_sq_le_mul_diagQuad {ι : Type*} [Fintype ι] {d : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (hd : ∀ i, c ≤ d i) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 ≤ c⁻¹ * diagQuad d x := by
  have hmul := mul_norm_sq_le_diagQuad hd x
  have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hinv

/-- Euclidean norm-squared bound `‖x‖ ^ 2 ≤ (min_i d_i)⁻¹ * diagQuad d x` on a nonempty
index set when $d_i > 0$ for all $i$. -/
theorem norm_sq_le_diagQuad_of_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 ≤ (Finset.univ.inf' Finset.univ_nonempty d)⁻¹ * diagQuad d x := by
  have hc : 0 < Finset.univ.inf' Finset.univ_nonempty d :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
  exact norm_sq_le_mul_diagQuad hc (fun i ↦ Finset.inf'_le d (Finset.mem_univ i)) x

/-- Upper bound `diagQuad d x ≤ (max_i d_i) * ‖x‖ ^ 2` on a nonempty index set. -/
theorem diagQuad_le_norm_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    diagQuad d x ≤ (Finset.univ.sup' Finset.univ_nonempty d) * ‖x‖ ^ 2 :=
  diagQuad_le_mul_norm_sq (fun i ↦ Finset.le_sup' d (Finset.mem_univ i)) x

/-- Three-point Bregman identity for the diagonal quadratic form `diagQuad d`:
$\|z - x\|_D^2 = \|z - y\|_D^2 + \|y - x\|_D^2 + 2 \sum_i d_i (y_i - x_i)(z_i - y_i)$. -/
theorem diagQuad_three_point {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (x y z : EuclideanSpace ℝ ι) :
    diagQuad d (z - x) =
      diagQuad d (z - y) + diagQuad d (y - x) +
        2 * ∑ i : ι, d i * (y i - x i) * (z i - y i) := by
  rw [diagQuad_def, diagQuad_def, diagQuad_def, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply]
  ring

/-- Coordinatewise diagonal square-root scaling operator
$D^{1/2} x = (\sqrt{d_i} x_i)_{i \in \iota}$. -/
noncomputable def diagScaleSqrt {ι : Type*}
    (d : ι → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt (d i) * x i)

/-- Coordinatewise inverse diagonal square-root scaling operator
$D^{-1/2} z = (z_i / \sqrt{d_i})_{i \in \iota}$. -/
noncomputable def diagScaleInvSqrt {ι : Type*}
    (d : ι → ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ z i / Real.sqrt (d i))

/-- Definitional equality for `diagScaleSqrt`. -/
lemma diagScaleSqrt_def {ι : Type*} (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    diagScaleSqrt d x = WithLp.toLp 2 (fun i ↦ Real.sqrt (d i) * x i) := rfl

/-- Definitional equality for `diagScaleInvSqrt`. -/
lemma diagScaleInvSqrt_def {ι : Type*} (d : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    diagScaleInvSqrt d z = WithLp.toLp 2 (fun i ↦ z i / Real.sqrt (d i)) := rfl

/-- Coordinate evaluation of `diagScaleSqrt`. -/
@[simp, grind =] lemma diagScaleSqrt_apply {ι : Type*}
    (d : ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    diagScaleSqrt d x i = Real.sqrt (d i) * x i := rfl

/-- Coordinate evaluation of `diagScaleInvSqrt`. -/
@[simp, grind =] lemma diagScaleInvSqrt_apply {ι : Type*}
    (d : ι → ℝ) (z : EuclideanSpace ℝ ι) (i : ι) :
    diagScaleInvSqrt d z i = z i / Real.sqrt (d i) := rfl

/-- `diagScaleSqrt d 0 = 0`. -/
@[simp] lemma diagScaleSqrt_zero {ι : Type*} (d : ι → ℝ) :
    diagScaleSqrt d 0 = 0 := by
  ext i; simp

/-- Additivity of `diagScaleSqrt d`. -/
@[simp] lemma diagScaleSqrt_add {ι : Type*}
    (d : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    diagScaleSqrt d (x + y) = diagScaleSqrt d x + diagScaleSqrt d y := by
  ext i; simp [mul_add]

/-- Subtraction linearity of `diagScaleSqrt d`. -/
@[simp] lemma diagScaleSqrt_sub {ι : Type*}
    (d : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    diagScaleSqrt d (x - y) = diagScaleSqrt d x - diagScaleSqrt d y := by
  ext i; simp [mul_sub]

/-- Negation linearity of `diagScaleSqrt d`. -/
@[simp] lemma diagScaleSqrt_neg {ι : Type*}
    (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    diagScaleSqrt d (-x) = -diagScaleSqrt d x := by
  ext i; simp

/-- Scalar homogeneity of `diagScaleSqrt d`. -/
@[simp] lemma diagScaleSqrt_smul {ι : Type*}
    (d : ι → ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    diagScaleSqrt d (c • x) = c • diagScaleSqrt d x := by
  ext i; simp [mul_left_comm]

/-- `diagScaleInvSqrt d 0 = 0`. -/
@[simp] lemma diagScaleInvSqrt_zero {ι : Type*} (d : ι → ℝ) :
    diagScaleInvSqrt d 0 = 0 := by
  ext i; simp

/-- Additivity of `diagScaleInvSqrt d`. -/
@[simp] lemma diagScaleInvSqrt_add {ι : Type*}
    (d : ι → ℝ) (z w : EuclideanSpace ℝ ι) :
    diagScaleInvSqrt d (z + w) = diagScaleInvSqrt d z + diagScaleInvSqrt d w := by
  ext i; simp [add_div]

/-- Subtraction linearity of `diagScaleInvSqrt d`. -/
@[simp] lemma diagScaleInvSqrt_sub {ι : Type*}
    (d : ι → ℝ) (z w : EuclideanSpace ℝ ι) :
    diagScaleInvSqrt d (z - w) = diagScaleInvSqrt d z - diagScaleInvSqrt d w := by
  ext i; simp [sub_div]

/-- Negation linearity of `diagScaleInvSqrt d`. -/
@[simp] lemma diagScaleInvSqrt_neg {ι : Type*}
    (d : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    diagScaleInvSqrt d (-z) = -diagScaleInvSqrt d z := by
  ext i; simp [neg_div]

/-- Scalar homogeneity of `diagScaleInvSqrt d`. -/
@[simp] lemma diagScaleInvSqrt_smul {ι : Type*}
    (d : ι → ℝ) (c : ℝ) (z : EuclideanSpace ℝ ι) :
    diagScaleInvSqrt d (c • z) = c • diagScaleInvSqrt d z := by
  ext i; simp [mul_div_assoc]

/-- For nonnegative weights $d \ge 0$, $\|D^{1/2} x\|_2^2 = \|x\|_D^2$. -/
theorem norm_sq_diagScaleSqrt {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (x : EuclideanSpace ℝ ι) : ‖diagScaleSqrt d x‖ ^ 2 = diagQuad d x := by
  rw [EuclideanSpace.real_norm_sq_eq, diagQuad_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diagScaleSqrt_apply, mul_pow, Real.sq_sqrt (hd i)]

/-- Three-point identity written via `diagScaleSqrt`:
$\|z - x\|_D^2 = \|z - y\|_D^2 + \|y - x\|_D^2 +
2 \langle D^{1/2}(y - x), D^{1/2}(z - y) \rangle$. -/
theorem diagQuad_three_point_scale {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (x y z : EuclideanSpace ℝ ι) :
    diagQuad d (z - x) =
      diagQuad d (z - y) + diagQuad d (y - x) +
        2 * ⟪diagScaleSqrt d (y - x), diagScaleSqrt d (z - y)⟫_ℝ := by
  rw [diagQuad_three_point d x y z]
  congr 2
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, diagScaleSqrt_apply, PiLp.sub_apply]
  calc d i * (y i - x i) * (z i - y i)
      = (Real.sqrt (d i) * Real.sqrt (d i)) * (y i - x i) * (z i - y i) := by
          rw [Real.mul_self_sqrt (hd i)]
    _ = Real.sqrt (d i) * (z i - y i) * (Real.sqrt (d i) * (y i - x i)) := by ring

/-- Left inverse property $D^{-1/2} (D^{1/2} x) = x$ for strictly positive weights $d > 0$. -/
@[simp] theorem diagScaleInvSqrt_diagScaleSqrt {ι : Type*}
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    diagScaleInvSqrt d (diagScaleSqrt d x) = x := by
  ext i
  have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
  simp [mul_div_cancel_left₀ _ hsq]

/-- Right inverse property $D^{1/2} (D^{-1/2} z) = z$ for strictly positive weights $d > 0$. -/
@[simp] theorem diagScaleSqrt_diagScaleInvSqrt {ι : Type*}
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (z : EuclideanSpace ℝ ι) :
    diagScaleSqrt d (diagScaleInvSqrt d z) = z := by
  ext i
  have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
  simp [mul_div_cancel₀ _ hsq]

/-- Positive diagonal square-root scaling preserves active supports: $I_1(D^{1/2} x) = I_1(x)$. -/
theorem activeSupport_diagScaleSqrt {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    activeSupport (diagScaleSqrt d x) = activeSupport x := by
  ext i
  have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
  simp [hsq]

/-- Positive inverse diagonal square-root scaling preserves active supports:
$I_1(D^{-1/2} z) = I_1(z)$. -/
theorem activeSupport_diagScaleInvSqrt {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (z : EuclideanSpace ℝ ι) :
    activeSupport (diagScaleInvSqrt d z) = activeSupport z := by
  ext i
  have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
  simp [hsq]

/-- Positive diagonal square-root scaling preserves zero supports: $I_0(D^{1/2} x) = I_0(x)$. -/
theorem zeroSupport_diagScaleSqrt {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    zeroSupport (diagScaleSqrt d x) = zeroSupport x := by
  ext i
  have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
  simp [mul_eq_zero, hsq]

/-- Positive inverse diagonal square-root scaling preserves zero supports:
$I_0(D^{-1/2} z) = I_0(z)$. -/
theorem zeroSupport_diagScaleInvSqrt {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (z : EuclideanSpace ℝ ι) :
    zeroSupport (diagScaleInvSqrt d z) = zeroSupport z := by
  ext i
  have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
  simp [div_eq_zero_iff, hsq]

/-- Positive diagonal square-root scaling preserves $\ell_0$ cardinality:
$\|D^{1/2} x\|_0 = \|x\|_0$. -/
@[simp] theorem l0Norm_diagScaleSqrt {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace.l0Norm (diagScaleSqrt d x) = EuclideanSpace.l0Norm x := by
  rw [← card_activeSupport_eq_l0Norm, ← card_activeSupport_eq_l0Norm,
    activeSupport_diagScaleSqrt hd]

/-- Positive inverse diagonal square-root scaling preserves $\ell_0$ cardinality:
$\|D^{-1/2} z\|_0 = \|z\|_0$. -/
@[simp] theorem l0Norm_diagScaleInvSqrt {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace.l0Norm (diagScaleInvSqrt d z) = EuclideanSpace.l0Norm z := by
  rw [← card_activeSupport_eq_l0Norm, ← card_activeSupport_eq_l0Norm,
    activeSupport_diagScaleInvSqrt hd]

/-- Positive diagonal square-root scaling preserves membership in $C_s$:
$D^{1/2} x \in C_s \iff x \in C_s$. -/
theorem mem_sparseSet_diagScaleSqrt_iff {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (s : ℕ) (x : EuclideanSpace ℝ ι) :
    diagScaleSqrt d x ∈ sparseSet ι s ↔ x ∈ sparseSet ι s := by
  rw [mem_sparseSet_iff, mem_sparseSet_iff, l0Norm_diagScaleSqrt hd]

/-- Positive inverse diagonal square-root scaling preserves membership in $C_s$:
$D^{-1/2} z \in C_s \iff z \in C_s$. -/
theorem mem_sparseSet_diagScaleInvSqrt_iff {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (s : ℕ) (z : EuclideanSpace ℝ ι) :
    diagScaleInvSqrt d z ∈ sparseSet ι s ↔ z ∈ sparseSet ι s := by
  rw [mem_sparseSet_iff, mem_sparseSet_iff, l0Norm_diagScaleInvSqrt hd]

/-- Exact completing-the-square identity for the diagonally scaled quadratic subproblem:
for $d > 0$,
$\langle g, y - x \rangle + \frac{1}{2} \|y - x\|_D^2 =
\frac{1}{2} \|D^{1/2} y - (D^{1/2} x - D^{-1/2} g)\|_2^2 - \frac{1}{2} \|D^{-1/2} g\|_2^2$. -/
theorem inner_add_half_diagQuad_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (g x y : EuclideanSpace ℝ ι) :
    ⟪g, y - x⟫_ℝ + (1 / 2) * diagQuad d (y - x) =
      (1 / 2) * ‖diagScaleSqrt d y - (diagScaleSqrt d x - diagScaleInvSqrt d g)‖ ^ 2 -
        (1 / 2) * ‖diagScaleInvSqrt d g‖ ^ 2 := by
  rw [PiLp.inner_apply, diagQuad_def, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq_pos : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr (hd i)
  have hsq2 : (Real.sqrt (d i)) ^ 2 = d i := Real.sq_sqrt (hd i).le
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, diagScaleSqrt_apply,
    diagScaleInvSqrt_apply]
  field_simp [hsq_pos.ne']
  rw [hsq2]
  ring

/-- Exact equivalence between minimizing the diagonally scaled quadratic surrogate over $C_s$
and projecting $D^{1/2} x - D^{-1/2} g$ onto $C_s$:
$y^* \in \arg\min_{y \in C_s} \langle g, y - x \rangle + \frac{1}{2} \|y - x\|_D^2$ if and only if
$D^{1/2} y^* \in \mathcal{P}_{C_s}(D^{1/2} x - D^{-1/2} g)$. -/
theorem isMinOn_diagQuad_subproblem_iff_isSparseProj {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (s : ℕ) (g x yStar : EuclideanSpace ℝ ι) :
    (yStar ∈ sparseSet ι s ∧
      IsMinOn (fun y ↦ ⟪g, y - x⟫_ℝ + (1 / 2) * diagQuad d (y - x)) (sparseSet ι s) yStar) ↔
      IsSparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d g) (diagScaleSqrt d yStar) := by
  rw [isSparseProj_iff, mem_sparseSet_diagScaleSqrt_iff hd]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin u hu
    have hu' : diagScaleInvSqrt d u ∈ sparseSet ι s :=
      (mem_sparseSet_diagScaleInvSqrt_iff hd s u).mpr hu
    have hle :
        ⟪g, yStar - x⟫_ℝ + (1 / 2) * diagQuad d (yStar - x) ≤
          ⟪g, diagScaleInvSqrt d u - x⟫_ℝ + (1 / 2) * diagQuad d (diagScaleInvSqrt d u - x) :=
      hmin hu'
    rw [inner_add_half_diagQuad_eq hd g x yStar,
      inner_add_half_diagQuad_eq hd g x (diagScaleInvSqrt d u),
      diagScaleSqrt_diagScaleInvSqrt hd u] at hle
    linarith
  · intro hproj y hy
    have hle := hproj (diagScaleSqrt d y) ((mem_sparseSet_diagScaleSqrt_iff hd s y).mpr hy)
    change ⟪g, yStar - x⟫_ℝ + (1 / 2) * diagQuad d (yStar - x) ≤
      ⟪g, y - x⟫_ℝ + (1 / 2) * diagQuad d (y - x)
    rw [inner_add_half_diagQuad_eq hd g x yStar, inner_add_half_diagQuad_eq hd g x y]
    linarith

/-- Dual-variable formulation of the diagonally scaled quadratic subproblem equivalence:
$z^* \in \mathcal{P}_{C_s}(D^{1/2} x - D^{-1/2} g)$ if and only if
$y^* = D^{-1/2} z^* \in C_s$ minimizes
$y \mapsto \langle g, y - x \rangle + \frac{1}{2} \|y - x\|_D^2$ over $C_s$. -/
theorem isSparseProj_iff_isMinOn_diagQuad_subproblem {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (s : ℕ) (g x zStar : EuclideanSpace ℝ ι) :
    IsSparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d g) zStar ↔
      (diagScaleInvSqrt d zStar ∈ sparseSet ι s ∧
        IsMinOn (fun y ↦ ⟪g, y - x⟫_ℝ + (1 / 2) * diagQuad d (y - x))
          (sparseSet ι s) (diagScaleInvSqrt d zStar)) := by
  have h := (isMinOn_diagQuad_subproblem_iff_isSparseProj hd s g x (diagScaleInvSqrt d zStar)).symm
  rwa [diagScaleSqrt_diagScaleInvSqrt hd zStar] at h

/-- Membership-assumed variant of `isMinOn_diagQuad_subproblem_iff_isSparseProj`:
given $y^* \in C_s$, $y^*$ minimizes
$y \mapsto \langle g, y - x \rangle + \frac{1}{2} \|y - x\|_D^2$
over $C_s$ if and only if $D^{1/2} y^* \in \mathcal{P}_{C_s}(D^{1/2} x - D^{-1/2} g)$. -/
theorem IsMinOn.diagQuad_subproblem_iff_isSparseProj {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {s : ℕ} {g x yStar : EuclideanSpace ℝ ι}
    (hyStar : yStar ∈ sparseSet ι s) :
    IsMinOn (fun y ↦ ⟪g, y - x⟫_ℝ + (1 / 2) * diagQuad d (y - x)) (sparseSet ι s) yStar ↔
      IsSparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d g) (diagScaleSqrt d yStar) := by
  rw [← isMinOn_diagQuad_subproblem_iff_isSparseProj hd s g x yStar]
  exact (and_iff_right hyStar).symm

/-! ### 4. Concrete `Fin 2` non-vacuity and diagonal scaling witness -/

/-- Concrete `Fin 2` witness confirming non-vacuity of `sparseSet`, `IsSparseProj`,
`sLargestAbs`, and the diagonally scaled quadratic subproblem equivalence with distinct positive
weights $d = (4, 1)$. -/
theorem exists_fin_two_sparseProj_witness :
    ∃ (d g x : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < d i) ∧
      let yStar := diagScaleInvSqrt d (sparseProj 1 (diagScaleSqrt d x - diagScaleInvSqrt d g))
      yStar ∈ sparseSet (Fin 2) 1 ∧
      IsMinOn (fun y ↦ ⟪g, y - x⟫_ℝ + (1 / 2) * diagQuad d (y - x))
        (sparseSet (Fin 2) 1) yStar ∧
      sLargestAbs 1 (diagScaleSqrt d yStar) = 5 := by
  set d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  set g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 5]
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  set w : EuclideanSpace ℝ (Fin 2) := diagScaleSqrt d x - diagScaleInvSqrt d g
  have hw0 : w 0 = 3 := by
    change Real.sqrt (d 0) * x 0 - g 0 / Real.sqrt (d 0) = 3
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [d, x, g, h4]
    norm_num
  have hw1 : w 1 = -5 := by
    change Real.sqrt (d 1) * x 1 - g 1 / Real.sqrt (d 1) = -5
    simp [d, x, g]
  set zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -5]
  have hzStar_mem : zStar ∈ sparseSet (Fin 2) 1 := by
    rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
    have hsub : activeSupport zStar ⊆ {1} := fun i hi ↦ by
      fin_cases i
      · simp [zStar] at hi
      · simp
    exact (Finset.card_le_card hsub).trans (by simp)
  have hzStar_proj : IsSparseProj 1 w zStar := by
    rw [isSparseProj_iff_support_and_le]
    refine ⟨hzStar_mem, ?_, ?_, ?_⟩
    · intro i hi
      fin_cases i
      · simp [zStar] at hi
      · simp [zStar, hw1]
    · intro hlt
      have h1 : (1 : Fin 2) ∈ activeSupport zStar := by simp [zStar]
      have hcard : 1 ≤ EuclideanSpace.l0Norm zStar := by
        rw [← card_activeSupport_eq_l0Norm]
        exact Finset.one_le_card.mpr ⟨1, h1⟩
      omega
    · intro _ i hi j hj
      fin_cases i <;> fin_cases j <;> simp [zStar, hw0, hw1] at hi hj ⊢
      norm_num
  have hproj_eq : sparseProj 1 w = zStar := by
    have hp := isSparseProj_sparseProj 1 w
    rw [isSparseProj_iff_support_and_le] at hp
    rcases hp with ⟨hp_mem, hp_act, hp_lt, hp_eq⟩
    rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hp_mem) with hlt | heq
    · have hpw := hp_lt hlt
      have h0 : (0 : Fin 2) ∈ activeSupport (sparseProj 1 w) := by simp [hpw, hw0]
      have h1 : (1 : Fin 2) ∈ activeSupport (sparseProj 1 w) := by simp [hpw, hw1]
      have hcard : 2 ≤ EuclideanSpace.l0Norm (sparseProj 1 w) := by
        rw [← card_activeSupport_eq_l0Norm]
        exact Finset.one_lt_card.mpr ⟨0, h0, 1, h1, by decide⟩
      omega
    · have hnot0 : (0 : Fin 2) ∉ activeSupport (sparseProj 1 w) := by
        intro h0
        have h1 : (1 : Fin 2) ∈ activeSupport (sparseProj 1 w) := by
          by_contra h1_not
          have hle := hp_eq heq 0 h0 1 (notMem_activeSupport_iff.mp h1_not)
          rw [hw0, hw1] at hle
          norm_num at hle
        have hcard : 2 ≤ EuclideanSpace.l0Norm (sparseProj 1 w) := by
          rw [← card_activeSupport_eq_l0Norm]
          exact Finset.one_lt_card.mpr ⟨0, h0, 1, h1, by decide⟩
        omega
      have h1 : (1 : Fin 2) ∈ activeSupport (sparseProj 1 w) := by
        by_contra h1_not
        have hsub : activeSupport (sparseProj 1 w) = ∅ := by
          ext i
          fin_cases i
          · simp [hnot0]
          · simp [h1_not]
        have hcard0 : EuclideanSpace.l0Norm (sparseProj 1 w) = 0 := by
          rw [← card_activeSupport_eq_l0Norm, hsub, Finset.card_empty]
        omega
      ext i
      fin_cases i
      · have hp0 : sparseProj 1 w 0 = 0 :=
          mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hnot0)
        simp [hp0, zStar]
      · have hp1 : sparseProj 1 w 1 = w 1 := hp_act 1 h1
        simp [hp1, hw1, zStar]
  refine ⟨d, g, x, hd, ?_⟩
  dsimp only
  rw [hproj_eq]
  have hmin := (isSparseProj_iff_isMinOn_diagQuad_subproblem hd 1 g x zStar).mp hzStar_proj
  refine ⟨hmin.1, hmin.2, ?_⟩
  rw [diagScaleSqrt_diagScaleInvSqrt hd zStar]
  have hact_eq : activeSupport zStar = {1} := by
    ext i
    fin_cases i <;> simp [zStar]
  have hl0_z : EuclideanSpace.l0Norm zStar = 1 := by
    rw [← card_activeSupport_eq_l0Norm, hact_eq, Finset.card_singleton]
  have hinf := (sLargestAbs_eq_inf'_of_l0Norm_eq Nat.zero_lt_one hl0_z).1
  rw [hinf]
  have hle : ({1} : Finset (Fin 2)).inf' (Finset.singleton_nonempty 1) (fun i ↦ |zStar i|) ≤ 5 := by
    simp [zStar]
  have hge : 5 ≤ ({1} : Finset (Fin 2)).inf' (Finset.singleton_nonempty 1) (fun i ↦ |zStar i|) := by
    refine Finset.le_inf' _ _ fun i hi ↦ ?_
    rw [Finset.mem_singleton.mp hi]
    simp [zStar]
  have heq_inf : (activeSupport zStar).inf'
      (activeSupport_nonempty_of_l0Norm_pos (hl0_z ▸ Nat.zero_lt_one)) (fun i ↦ |zStar i|) =
      ({1} : Finset (Fin 2)).inf' (Finset.singleton_nonempty 1) (fun i ↦ |zStar i|) := by
    congr 1
  rw [heq_inf]
  exact le_antisymm hle hge

end Papers.arxiv_2409_12343
