module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import PaperLib.Optimization.FirstOrder.HolderSmoothness
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sparsity Geometry, Hard Thresholding, and $L$-Stationarity

This module formalizes the sparsity-constrained feasible set, active and inactive coordinate sets,
super-supports, sorting permutations, magnitude order statistics, orthogonal coordinate-subspace
projections, nonconvex hard-thresholding projections, and the hierarchy of first-order optimality
conditions (basic feasibility and $L$-stationarity) for cardinality-constrained smooth optimization
in Lean with standard axioms.

## Main declarations

- **Sparsity, supports, and coordinate operations**:
  `Papers.arxiv_2409_01413.sparseSet`, `Papers.arxiv_2409_01413.isClosed_sparseSet`,
  `Papers.arxiv_2409_01413.activeSet`, `Papers.arxiv_2409_01413.inactiveSet`,
  `Papers.arxiv_2409_01413.IsSuperSupport`, `Papers.arxiv_2409_01413.exists_isSuperSupport`,
  `Papers.arxiv_2409_01413.permVec`, `Papers.arxiv_2409_01413.absVec`.
- **Sorting permutations and magnitude order statistics**:
  `Papers.arxiv_2409_01413.sortingPerms`, `Papers.arxiv_2409_01413.sortingPerms_nonempty`,
  `Papers.arxiv_2409_01413.mem_sortingPerms_of_tendsto`,
  `Papers.arxiv_2409_01413.nthLargestAbs`,
  `Papers.arxiv_2409_01413.nthLargestAbs_eq_abs_apply_of_mem_sortingPerms`,
  `Papers.arxiv_2409_01413.kthLargestAbs`, `Papers.arxiv_2409_01413.topKIndices`,
  `Papers.arxiv_2409_01413.inactiveSet_subset_topKIndices_of_mem_sortingPerms_absVec`,
  `Papers.arxiv_2409_01413.inactiveSet_subset_topKIndices_of_mem_sortingPerms`.
- **Coordinate-subspace and hard-thresholding projections**:
  `Papers.arxiv_2409_01413.subspaceProj`, `Papers.arxiv_2409_01413.sparseProj`,
  `Papers.arxiv_2409_01413.hardThreshold`,
  `Papers.arxiv_2409_01413.mem_sparseProj_iff_exists_sortingPerm`,
  `Papers.arxiv_2409_01413.sparseProj_nonempty`,
  `Papers.arxiv_2409_01413.sparseProj_three_one_one_example`.
- **Optimality conditions and Iterative Hard Thresholding**:
  `Papers.arxiv_2409_01413.IsBasicFeasible`,
  `Papers.arxiv_2409_01413.isBasicFeasible_iff_forall_inactive`,
  `Papers.arxiv_2409_01413.isBasicFeasible_of_isMinOn`,
  `Papers.arxiv_2409_01413.IsLStationary`, `Papers.arxiv_2409_01413.isLStationary_iff`,
  `Papers.arxiv_2409_01413.IsLStationary.isBasicFeasible`,
  `Papers.arxiv_2409_01413.IsBasicFeasible.exists_isLStationary`,
  `Papers.arxiv_2409_01413.isLStationary_of_isMinOn`,
  `Papers.arxiv_2409_01413.bf_not_isLStationary_example`,
  `Papers.arxiv_2409_01413.IsIHTSequence`,
  `Papers.arxiv_2409_01413.isLStationary_of_isIHTSequence_fixedPoint`.

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`), Section 1
and Section 2 (`\label{sec:background}`, lines 129–362), plus sorting-permutation preliminaries from
Section 3:
- `\label{eq:prob}`: `sparseSet`, `isClosed_sparseSet`.
- Section 2 preliminaries (lines 186–203): `activeSet`, `inactiveSet`, `IsSuperSupport`,
  `exists_isSuperSupport`, `permVec`, `absVec`, `sortingPerms`, `sortingPerms_nonempty`,
  `mem_sortingPerms_of_tendsto`, `nthLargestAbs`, `kthLargestAbs`, `topKIndices`, `subspaceProj`,
  `sparseProj`, `mem_sparseProj_iff_exists_sortingPerm`, `sparseProj_three_one_one_example`.
- `\label{def:bf}` (Definition 1) and Fermat necessity (line 226): `IsBasicFeasible`,
  `isBasicFeasible_iff_forall_inactive`, `isBasicFeasible_of_isMinOn`.
- `\label{def:ls}` (Definition 2): `IsLStationary`.
- `\label{lem:lstatb}` (Lemma 1): `isLStationary_iff`.
- Corollary 1 (line 245) and basic-feasible stationarity converse (lines 1111–1117):
  `IsLStationary.isBasicFeasible`, `IsBasicFeasible.exists_isLStationary`.
- Theorem 1 (line 251): `isLStationary_of_isMinOn`.
- Separation example (line 323): `bf_not_isLStationary_example`.
- `\label{eq:hardth}`, `\label{eq:IHTscheme}`: `hardThreshold`, `IsIHTSequence`,
  `isLStationary_of_isIHTSequence_fixedPoint`.

## Implementation notes

- In Section 2 (line 198), the formula for $P_{C_K}(x)$ writes $[z]_{\sigma^O(i)} = M_i(x)$ for
  $i \le K$; since $M_i(x) \ge 0$, keeping the top-$K$ magnitude entries of a signed vector $x$
  yields $[z]_{\sigma^O(i)} = [x]_{\sigma^O(i)}$ (whose magnitude is $|[x]_{\sigma^O(i)}| =
  M_i(x)$), formalized faithfully via `subspaceProj (topKIndices K σ) x` in
  `mem_sparseProj_iff_exists_sortingPerm`.
- In Theorem 4 (lines 1097–1102), passing from $\sigma^* \in \tilde{\Sigma}(x^*)$ to
  $I_{\mathcal{I}}(x^*) \subseteq I^*$ requires sorting magnitudes $|x^*|$ when $x^*$ has negative
  entries (whereas if $x^*$ has nonnegative entries or if $\sigma^* \in \tilde{\Sigma}(|x^*|)$,
  inclusion holds unconditionally); both lemmas are provided here.
- `sparseSet`, `sparseProj`, and the smooth quadratic bound reuse
  `PaperLib.Optimization.SparseSphere.Basic` (`EuclideanSpace.l0Norm`),
  `PaperLib.Analysis.Normed.BestApproximation` (`NormedSpace.metricProjSet`), and
  `PaperLib.Optimization.FirstOrder.HolderSmoothness` (`Optimization.HasHolderGradOn`);
  `PaperLib.Optimization.TailedL0.Basic` is currently unbuildable at upstream revision due to
  `PaperLib/Analysis/Matrix/MetricProjection.lean:838,840` (`unusedSimpArgs`).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2409_01413

/-! ### 1. Sparsity set, active/inactive supports, and super-supports -/

section SparsityAndSupports

/-- The cardinality-constrained feasible set $C_K = \{x \in \mathbb{R}^n : \|x\|_0 \le K\}$. -/
def sparseSet (n K : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x.l0Norm ≤ K}

/-- Definitional unfolding of `sparseSet`. -/
lemma sparseSet_def (n K : ℕ) :
    sparseSet n K = {x : EuclideanSpace ℝ (Fin n) | x.l0Norm ≤ K} := by rfl

@[simp, grind =]
lemma mem_sparseSet_iff {n K : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sparseSet n K ↔ x.l0Norm ≤ K := by rfl

lemma zero_mem_sparseSet (n K : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ sparseSet n K := by
  simp

lemma sparseSet_mono {n K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) : sparseSet n K₁ ⊆ sparseSet n K₂ :=
  fun _ hx ↦ le_trans (mem_sparseSet_iff.mp hx) hK

lemma sparseSet_eq_univ_of_le {n K : ℕ} (hK : n ≤ K) :
    sparseSet n K = Set.univ := by
  ext x
  simp only [mem_sparseSet_iff, Set.mem_univ, iff_true]
  exact le_trans ((EuclideanSpace.l0Norm_le_card x).trans_eq (Fintype.card_fin n)) hK

/-- The active coordinate set $I_{\mathcal{A}}(x) = \{i \in \mathrm{Fin}\,n : x_i = 0\}$. -/
noncomputable def activeSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i : Fin n ↦ x i = 0)

/-- Definitional unfolding of `activeSet`. -/
lemma activeSet_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred (fun i : Fin n ↦ x i = 0)] :
    activeSet x = Finset.univ.filter (fun i : Fin n ↦ x i = 0) := by
  classical unfold activeSet; congr

@[simp, grind =]
lemma mem_activeSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ activeSet x ↔ x i = 0 := by
  classical simp [activeSet]

/-- The inactive (support) coordinate set
$I_{\mathcal{I}}(x) = \{i \in \mathrm{Fin}\,n : x_i \ne 0\}$. -/
noncomputable def inactiveSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)

/-- Definitional unfolding of `inactiveSet`. -/
lemma inactiveSet_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred (fun i : Fin n ↦ x i ≠ 0)] :
    inactiveSet x = Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) := by
  classical unfold inactiveSet; congr

@[simp, grind =]
lemma mem_inactiveSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ inactiveSet x ↔ x i ≠ 0 := by
  classical simp [inactiveSet]

@[simp, grind =]
lemma card_inactiveSet_eq_l0Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (inactiveSet x).card = x.l0Norm := by
  classical rw [inactiveSet_def, EuclideanSpace.l0Norm_def]

lemma disjoint_activeSet_inactiveSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (activeSet x) (inactiveSet x) :=
  Finset.disjoint_left.mpr fun _ ha hi ↦ (mem_inactiveSet_iff.mp hi) (mem_activeSet_iff.mp ha)

lemma activeSet_union_inactiveSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    activeSet x ∪ inactiveSet x = Finset.univ := by
  ext i; simp [em (x i = 0)]

lemma card_activeSet_add_l0Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (activeSet x).card + x.l0Norm = n := by
  rw [← card_inactiveSet_eq_l0Norm,
    ← Finset.card_union_of_disjoint (disjoint_activeSet_inactiveSet x),
    activeSet_union_inactiveSet, Finset.card_fin]

/-- The sparsity constraint set $C_K = \{x \in \mathbb{R}^n : \|x\|_0 \le K\}$ is topologically
closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_sparseSet (n K : ℕ) : IsClosed (sparseSet n K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hgt : K < (inactiveSet x).card := by
    rw [card_inactiveSet_eq_l0Norm]; exact not_le.mp (hx ∘ mem_sparseSet_iff.mpr)
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i ∈ inactiveSet x, y i ≠ 0} := by
    have hEq : {y : EuclideanSpace ℝ (Fin n) | ∀ i ∈ inactiveSet x, y i ≠ 0} =
        ⋂ i ∈ inactiveSet x, {y : EuclideanSpace ℝ (Fin n) | y i ≠ 0} := by ext y; simp
    rw [hEq]
    exact isOpen_biInter_finset fun i _ ↦ isOpen_ne_fun (PiLp.continuous_apply 2 _ i)
      continuous_const
  have hx_mem : x ∈ {y : EuclideanSpace ℝ (Fin n) | ∀ i ∈ inactiveSet x, y i ≠ 0} :=
    fun _ hi ↦ mem_inactiveSet_iff.mp hi
  refine Filter.mem_of_superset (hopen.mem_nhds hx_mem) fun y hy hyK ↦ ?_
  have hcard : (inactiveSet x).card ≤ y.l0Norm := by
    rw [← card_inactiveSet_eq_l0Norm]
    exact Finset.card_le_card fun i hi ↦ mem_inactiveSet_iff.mpr (hy i hi)
  exact not_lt_of_ge (mem_sparseSet_iff.mp hyK) (lt_of_lt_of_le hgt hcard)

/-- A finite index set $T \subseteq \mathrm{Fin}\,n$ is a super-support of $x$ of size $K$ if
$I_{\mathcal{I}}(x) \subseteq T$ and $|T| = K$. -/
def IsSuperSupport {n : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) (T : Finset (Fin n)) : Prop :=
  inactiveSet x ⊆ T ∧ T.card = K

/-- Definitional unfolding of `IsSuperSupport`. -/
lemma isSuperSupport_def {n : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) (T : Finset (Fin n)) :
    IsSuperSupport K x T = (inactiveSet x ⊆ T ∧ T.card = K) := by rfl

@[grind =]
lemma isSuperSupport_iff {n : ℕ} {K : ℕ} {x : EuclideanSpace ℝ (Fin n)} {T : Finset (Fin n)} :
    IsSuperSupport K x T ↔ inactiveSet x ⊆ T ∧ T.card = K := by rfl

/-- Every feasible vector $x \in C_K$ with $K \le n$ admits at least one super-support of
cardinality $K$. -/
theorem exists_isSuperSupport {n K : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseSet n K) (hKn : K ≤ n) :
    ∃ T : Finset (Fin n), IsSuperSupport K x T := by
  have hx_le : x.l0Norm ≤ K := mem_sparseSet_iff.mp hx
  have hact_card := card_activeSet_add_l0Norm x
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (s := activeSet x)
    (n := K - x.l0Norm) (by omega)
  refine ⟨inactiveSet x ∪ A, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint (inactiveSet x) A :=
    (disjoint_activeSet_inactiveSet x).symm.mono_right hAsub
  rw [Finset.card_union_of_disjoint hdisj, card_inactiveSet_eq_l0Norm, hAcard]
  omega

end SparsityAndSupports

/-! ### 2. Coordinate permutations, componentwise magnitudes, and sorting permutations -/

section PermutationsAndSorting

/-- Coordinate permutation $x^\sigma \in \mathbb{R}^n$ with $[x^\sigma]_i = x_{\sigma(i)}$. -/
def permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ x (σ i))

/-- Definitional unfolding of `permVec`. -/
lemma permVec_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permVec σ x = WithLp.toLp 2 (fun i : Fin n ↦ x (σ i)) := by rfl

@[simp, grind =]
lemma permVec_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permVec σ x i = x (σ i) := by rfl

/-- Coordinate permutation preserves the Euclidean $\ell_2$ norm. -/
@[simp]
theorem norm_permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖permVec σ x‖ = ‖x‖ := by
  have hsq : ‖permVec σ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp σ (fun i ↦ (x i) ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Componentwise absolute-value vector $|x| \in \mathbb{R}^n$ with $[|x|]_i = |x_i|$. -/
def absVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ |x i|)

/-- Definitional unfolding of `absVec`. -/
lemma absVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    absVec x = WithLp.toLp 2 (fun i : Fin n ↦ |x i|) := by rfl

@[simp, grind =]
lemma absVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    absVec x i = |x i| := by rfl

/-- Taking componentwise absolute values preserves the Euclidean $\ell_2$ norm. -/
@[simp]
theorem norm_absVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖absVec x‖ = ‖x‖ := by
  have hsq : ‖absVec x‖ ^ 2 = ‖x‖ ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Continuity of `absVec`. -/
@[continuity, fun_prop]
theorem continuous_absVec {n : ℕ} :
    Continuous (absVec : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  rw [show (absVec : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
    fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ |x i|) from funext absVec_def]
  fun_prop

/-- The set $\tilde{\Sigma}(v)$ of sorting permutations placing the coordinates of $v$ in
nonincreasing order $v_{\sigma(0)} \ge v_{\sigma(1)} \ge \dots \ge v_{\sigma(n-1)}$. -/
def sortingPerms {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Set (Equiv.Perm (Fin n)) :=
  {σ | Antitone (fun i : Fin n ↦ v (σ i))}

/-- Definitional unfolding of `sortingPerms`. -/
lemma sortingPerms_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    sortingPerms v = {σ : Equiv.Perm (Fin n) | Antitone (fun i : Fin n ↦ v (σ i))} := by rfl

@[simp, grind =]
lemma mem_sortingPerms_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ sortingPerms v ↔ Antitone (fun i : Fin n ↦ v (σ i)) := by rfl

/-- Every vector $v \in \mathbb{R}^n$ admits at least one descending sorting permutation, witnessed
by `Tuple.sortDesc`. -/
theorem sortingPerms_nonempty {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (sortingPerms v).Nonempty :=
  ⟨Tuple.sortDesc (fun i : Fin n ↦ v i), Tuple.antitone_sortDesc (fun i : Fin n ↦ v i)⟩

/-- Closed-graph stability of `sortingPerms`: if $u_k \to v$ along a nontrivial filter $l$ and a
fixed permutation $\sigma$ sorts $u_k$ eventually along $l$, then $\sigma$ also sorts the limit
vector $v$. -/
theorem mem_sortingPerms_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ}
    {u : α → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hu : Tendsto u l (𝓝 v)) (hσ : ∀ᶠ k in l, σ ∈ sortingPerms (u k)) :
    σ ∈ sortingPerms v := by
  rw [mem_sortingPerms_iff]
  intro i j hij
  have hlim_i : Tendsto (fun k ↦ u k (σ i)) l (𝓝 (v (σ i))) :=
    ((PiLp.continuous_apply 2 _ (σ i)).tendsto v).comp hu
  have hlim_j : Tendsto (fun k ↦ u k (σ j)) l (𝓝 (v (σ j))) :=
    ((PiLp.continuous_apply 2 _ (σ j)).tendsto v).comp hu
  exact le_of_tendsto_of_tendsto hlim_j hlim_i (hσ.mono fun k hk ↦ mem_sortingPerms_iff.mp hk hij)

end PermutationsAndSorting

/-! ### 3. Magnitude order statistics and top-$K$ index selection -/

section OrderStatistics

/-- The $i$-th largest coordinate magnitude $M_i(x)$ (0-indexed by `i : Fin n`), defined via the
canonical descending sort of `j ↦ |x j|`. -/
noncomputable def nthLargestAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  |x (Tuple.sortDesc (fun j : Fin n ↦ |x j|) i)|

/-- Definitional unfolding of `nthLargestAbs`. -/
lemma nthLargestAbs_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nthLargestAbs x i = |x (Tuple.sortDesc (fun j : Fin n ↦ |x j|) i)| := by rfl

/-- `nthLargestAbs x` agrees with `i ↦ |x (σ i)|` for every magnitude-sorting permutation
$\sigma \in \tilde{\Sigma}(|x|)$. -/
theorem nthLargestAbs_eq_abs_apply_of_mem_sortingPerms {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sortingPerms (absVec x)) (i : Fin n) :
    nthLargestAbs x i = |x (σ i)| := by
  let f : Fin n → ℝ := fun j ↦ |x j|
  have hσ' : Antitone (f ∘ σ) := fun a b hab ↦ by
    simpa [f] using mem_sortingPerms_iff.mp hσ hab
  exact congr_fun (Tuple.unique_antitone (Tuple.antitone_sortDesc f) hσ') i

/-- `nthLargestAbs x` is nonincreasing (`Antitone`) in the index `i : Fin n`. -/
theorem antitone_nthLargestAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Antitone (nthLargestAbs x) :=
  Tuple.antitone_sortDesc (fun j : Fin n ↦ |x j|)

lemma nthLargestAbs_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ nthLargestAbs x i := abs_nonneg _

/-- The $K$-th largest coordinate magnitude $M_K(x)$ (1-indexed for $1 \le K \le n$, returning $0$
outside $1 \le K \le n$). -/
noncomputable def kthLargestAbs {n : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 1 ≤ K ∧ K ≤ n then nthLargestAbs x ⟨K - 1, by omega⟩ else 0

/-- Definitional unfolding of `kthLargestAbs`. -/
lemma kthLargestAbs_def {n : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    kthLargestAbs K x =
      if h : 1 ≤ K ∧ K ≤ n then nthLargestAbs x ⟨K - 1, by omega⟩ else 0 := by rfl

lemma kthLargestAbs_eq_nthLargestAbs {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    kthLargestAbs K x = nthLargestAbs x ⟨K - 1, by omega⟩ := by
  rw [kthLargestAbs_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hK1, hKn⟩ h

lemma kthLargestAbs_eq_abs_apply_of_mem_sortingPerms {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sortingPerms (absVec x)) :
    kthLargestAbs K x = |x (σ ⟨K - 1, by omega⟩)| := by
  rw [kthLargestAbs_eq_nthLargestAbs hK1 hKn, nthLargestAbs_eq_abs_apply_of_mem_sortingPerms hσ]

lemma kthLargestAbs_nonneg {n K : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ kthLargestAbs K x := by
  rw [kthLargestAbs_def]; split_ifs <;> [exact nthLargestAbs_nonneg x _; exact le_rfl]

private lemma card_pos_nthLargestAbs_eq_l0Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred (fun j : Fin n ↦ 0 < nthLargestAbs x j)] :
    (Finset.univ.filter (fun j : Fin n ↦ 0 < nthLargestAbs x j)).card = x.l0Norm := by
  classical
  let σ := Tuple.sortDesc (fun j : Fin n ↦ |x j|)
  have hσ : σ ∈ sortingPerms (absVec x) :=
    mem_sortingPerms_iff.mpr (Tuple.antitone_sortDesc (fun j : Fin n ↦ |x j|))
  rw [← card_inactiveSet_eq_l0Norm, inactiveSet_def]
  refine Finset.card_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun _ _ _ _ hij ↦ σ.injective hij)
    (fun i hi ↦ ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [nthLargestAbs_eq_abs_apply_of_mem_sortingPerms hσ] at hj; exact abs_pos.mp hj
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [nthLargestAbs_eq_abs_apply_of_mem_sortingPerms hσ, σ.apply_symm_apply]
    exact abs_pos.mpr hi

/-- For $1 \le K \le n$, $0 < M_K(x)$ if and only if $K \le \|x\|_0$. -/
theorem kthLargestAbs_pos_iff_le_l0Norm {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < kthLargestAbs K x ↔ K ≤ x.l0Norm := by
  classical
  rw [kthLargestAbs_eq_nthLargestAbs hK1 hKn]
  have hlt := Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := (⟨K - 1, by omega⟩ : Fin n))
    (a := (0 : ℝ)) (antitone_nthLargestAbs x)
  rw [card_pos_nthLargestAbs_eq_l0Norm] at hlt
  simpa [Nat.sub_lt_iff_lt_add hK1] using hlt.symm

/-- For $1 \le K \le n$, $M_K(x) = 0$ if and only if $\|x\|_0 < K$. -/
theorem kthLargestAbs_eq_zero_iff_l0Norm_lt {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    kthLargestAbs K x = 0 ↔ x.l0Norm < K := by
  have hnonneg := kthLargestAbs_nonneg (K := K) x
  rw [← not_le, ← kthLargestAbs_pos_iff_le_l0Norm hK1 hKn]
  exact ⟨fun h0 hpos ↦ hpos.ne' h0, fun hnotpos ↦ le_antisymm (not_lt.mp hnotpos) hnonneg⟩

/-- When $\|x\|_0 \le K$ (and $1 \le K \le n$), every nonzero coordinate of $x$ has magnitude at
least $M_K(x)$. -/
theorem kthLargestAbs_le_abs_of_mem_inactiveSet {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K) {i : Fin n} (hi : i ∈ inactiveSet x) :
    kthLargestAbs K x ≤ |x i| := by
  classical
  rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hx) with hlt | heq
  · rw [(kthLargestAbs_eq_zero_iff_l0Norm_lt hK1 hKn x).mpr hlt]; exact abs_nonneg _
  · obtain ⟨σ, hσ⟩ := sortingPerms_nonempty (absVec x)
    rw [kthLargestAbs_eq_abs_apply_of_mem_sortingPerms hK1 hKn hσ]
    have hpos : 0 < nthLargestAbs x (σ.symm i) := by
      rw [nthLargestAbs_eq_abs_apply_of_mem_sortingPerms hσ, σ.apply_symm_apply]
      exact abs_pos.mpr (mem_inactiveSet_iff.mp hi)
    have hlt_card : (σ.symm i : ℕ) < K := by
      have hlt' := (Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := σ.symm i) (a := (0 : ℝ))
        (antitone_nthLargestAbs x)).mpr hpos
      rwa [card_pos_nthLargestAbs_eq_l0Norm, heq] at hlt'
    have hle_idx : σ.symm i ≤ ⟨K - 1, by omega⟩ := by change (σ.symm i : ℕ) ≤ K - 1; omega
    simpa only [absVec_apply, σ.apply_symm_apply] using mem_sortingPerms_iff.mp hσ hle_idx

/-- When $\|x\|_0 = K$ with $1 \le K \le n$, some support index $i \in I_{\mathcal{I}}(x)$ attains
$|x_i| = M_K(x)$. -/
theorem exists_mem_inactiveSet_abs_eq_kthLargestAbs {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x.l0Norm = K) :
    ∃ i ∈ inactiveSet x, |x i| = kthLargestAbs K x := by
  obtain ⟨σ, hσ⟩ := sortingPerms_nonempty (absVec x)
  let j0 : Fin n := ⟨K - 1, by omega⟩
  have hpos : 0 < kthLargestAbs K x := (kthLargestAbs_pos_iff_le_l0Norm hK1 hKn x).mpr hx.symm.le
  have heq : kthLargestAbs K x = |x (σ j0)| :=
    kthLargestAbs_eq_abs_apply_of_mem_sortingPerms hK1 hKn hσ
  have hpos' : 0 < |x (σ j0)| := heq ▸ hpos
  exact ⟨σ j0, mem_inactiveSet_iff.mpr (abs_pos.mp hpos'), heq.symm⟩

/-- The set $I_k = \{\sigma(r) : r < K\}$ of the first $K$ indices selected by a permutation
$\sigma \in \Sigma_n$. -/
def topKIndices {n : ℕ} (K : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ (σ.symm j : ℕ) < K)

/-- Definitional unfolding of `topKIndices`. -/
lemma topKIndices_def {n : ℕ} (K : ℕ) (σ : Equiv.Perm (Fin n)) :
    topKIndices K σ = Finset.univ.filter (fun j : Fin n ↦ (σ.symm j : ℕ) < K) := by rfl

@[simp, grind =]
lemma mem_topKIndices_iff {n K : ℕ} {σ : Equiv.Perm (Fin n)} {j : Fin n} :
    j ∈ topKIndices K σ ↔ (σ.symm j : ℕ) < K := by simp [topKIndices_def]

lemma mem_topKIndices_iff_exists {n K : ℕ} {σ : Equiv.Perm (Fin n)} {j : Fin n} :
    j ∈ topKIndices K σ ↔ ∃ r : Fin n, (r : ℕ) < K ∧ σ r = j := by
  rw [mem_topKIndices_iff]
  exact ⟨fun h ↦ ⟨σ.symm j, h, σ.apply_symm_apply j⟩, by rintro ⟨r, hr, rfl⟩; simpa using hr⟩

lemma topKIndices_eq_univ_of_le {n K : ℕ} (hK : n ≤ K) (σ : Equiv.Perm (Fin n)) :
    topKIndices K σ = Finset.univ := by
  ext j; simp [lt_of_lt_of_le (σ.symm j).isLt hK]

/-- The cardinality of `topKIndices K σ` is $\min(K, n)$. -/
theorem card_topKIndices {n K : ℕ} (σ : Equiv.Perm (Fin n)) :
    (topKIndices K σ).card = min K n := by
  have hbij : (topKIndices K σ).card = (Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < K)).card := by
    refine Finset.card_bij (fun j _ ↦ σ.symm j)
      (fun j hj ↦ by simpa using mem_topKIndices_iff.mp hj)
      (fun _ _ _ _ hij ↦ σ.symm.injective hij)
      (fun r hr ↦ ⟨σ r, ?_, σ.symm_apply_apply r⟩)
    simpa [mem_topKIndices_iff] using hr
  rw [hbij]
  rcases le_total K n with hKn | hnK
  · rw [min_eq_left hKn]
    have hEq : (Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < K)).card =
        (Finset.univ : Finset (Fin K)).card := by
      refine Finset.card_bij (fun r hr ↦ (⟨(r : ℕ), (Finset.mem_filter.mp hr).2⟩ : Fin K))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
        (fun s _ ↦ ⟨⟨s.val, lt_of_lt_of_le s.isLt hKn⟩, by simp [s.isLt], rfl⟩)
    simpa using hEq
  · rw [min_eq_right hnK]
    have hAll : Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < K) = Finset.univ := by
      ext r; simp [lt_of_lt_of_le r.isLt hnK]
    rw [hAll, Finset.card_fin]

@[simp]
theorem card_topKIndices_of_le {n K : ℕ} (hK : K ≤ n) (σ : Equiv.Perm (Fin n)) :
    (topKIndices K σ).card = K := by rw [card_topKIndices, min_eq_left hK]

/-- For every feasible vector $x \in C_K$ and every magnitude-sorting permutation
$\sigma \in \tilde{\Sigma}(|x|)$, the support $I_{\mathcal{I}}(x)$ is contained in
`topKIndices K σ`. -/
theorem inactiveSet_subset_topKIndices_of_mem_sortingPerms_absVec {n K : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec x)) :
    inactiveSet x ⊆ topKIndices K σ := by
  classical
  intro j hj
  rw [mem_topKIndices_iff]
  have hpos : 0 < nthLargestAbs x (σ.symm j) := by
    rw [nthLargestAbs_eq_abs_apply_of_mem_sortingPerms hσ, σ.apply_symm_apply]
    exact abs_pos.mpr (mem_inactiveSet_iff.mp hj)
  have hlt := (Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := σ.symm j) (a := (0 : ℝ))
    (antitone_nthLargestAbs x)).mpr hpos
  rw [card_pos_nthLargestAbs_eq_l0Norm] at hlt
  exact lt_of_lt_of_le hlt (mem_sparseSet_iff.mp hx)

/-- For a nonnegative feasible vector $x \in C_K$ ($x_i \ge 0$ for all $i$) and any signed sorting
permutation $\sigma \in \tilde{\Sigma}(x)$, the support $I_{\mathcal{I}}(x)$ is contained in
`topKIndices K σ`. -/
theorem inactiveSet_subset_topKIndices_of_mem_sortingPerms {n K : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K) (hnonneg : ∀ i, 0 ≤ x i)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sortingPerms x) :
    inactiveSet x ⊆ topKIndices K σ := by
  have hEq : absVec x = x := by ext i; simp [abs_of_nonneg (hnonneg i)]
  exact inactiveSet_subset_topKIndices_of_mem_sortingPerms_absVec hx (hEq.symm ▸ hσ)

end OrderStatistics

/-! ### 4. Coordinate-subspace projection and hard-thresholding projection -/

section Projections

private lemma sum_sdiff_add_sum_inter {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) :
    ∑ i ∈ s \ t, f i + ∑ i ∈ s ∩ t, f i = ∑ i ∈ s, f i := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]

/-- Orthogonal projection $P_I(v)$ onto the coordinate subspace supported on
$I \subseteq \mathrm{Fin}\,n$, zeroing out coordinates outside $I$. -/
def subspaceProj {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ I then v i else 0)

/-- Definitional unfolding of `subspaceProj`. -/
lemma subspaceProj_def {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    subspaceProj I v = WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ I then v i else 0) := by rfl

@[simp, grind =]
lemma subspaceProj_apply {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    subspaceProj I v i = if i ∈ I then v i else 0 := by rfl

@[simp]
lemma subspaceProj_zero {n : ℕ} (I : Finset (Fin n)) :
    subspaceProj I (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; simp

@[simp]
lemma subspaceProj_univ {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    subspaceProj Finset.univ v = v := by ext i; simp

lemma subspaceProj_add {n : ℕ} (I : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    subspaceProj I (u + v) = subspaceProj I u + subspaceProj I v := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

lemma subspaceProj_sub {n : ℕ} (I : Finset (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    subspaceProj I (u - v) = subspaceProj I u - subspaceProj I v := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

lemma subspaceProj_smul {n : ℕ} (I : Finset (Fin n)) (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    subspaceProj I (c • v) = c • subspaceProj I v := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

@[simp]
lemma subspaceProj_idem {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    subspaceProj I (subspaceProj I v) = subspaceProj I v := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

/-- Squared Euclidean norm of `subspaceProj I v` as the sum of squares over $I$. -/
theorem norm_subspaceProj_sq {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖subspaceProj I v‖ ^ 2 = ∑ i ∈ I, (v i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hEq : ∀ i : Fin n, (subspaceProj I v i) ^ 2 = if i ∈ I then (v i) ^ 2 else 0 := by
    intro i; by_cases hi : i ∈ I <;> simp [hi]
  simp_rw [hEq]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Squared distance from `v` to `subspaceProj I v` as the sum of squares outside $I$. -/
theorem norm_sub_subspaceProj_sq {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖v - subspaceProj I v‖ ^ 2 = ∑ i ∈ Iᶜ, (v i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hEq : ∀ i : Fin n, ((v - subspaceProj I v) i) ^ 2 = if i ∈ Iᶜ then (v i) ^ 2 else 0 := by
    intro i
    by_cases hi : i ∈ I
    · simp [hi, Finset.notMem_compl.mpr hi]
    · simp [hi, Finset.mem_compl.mpr hi]
  simp_rw [hEq]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Orthogonal Pythagorean decomposition $‖v‖^2 = ‖P_I(v)‖^2 + ‖v - P_I(v)‖^2$. -/
theorem norm_sq_eq_norm_subspaceProj_sq_add {n : ℕ} (I : Finset (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ‖subspaceProj I v‖ ^ 2 + ‖v - subspaceProj I v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, norm_subspaceProj_sq, norm_sub_subspaceProj_sq,
    Finset.sum_add_sum_compl]

/-- Inner product with `subspaceProj I u` on the left equals the coordinate sum over $I$. -/
theorem inner_subspaceProj_left {n : ℕ} (I : Finset (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪subspaceProj I u, v⟫_ℝ = ∑ i ∈ I, u i * v i := by
  rw [PiLp.inner_apply]
  have hEq : ∀ i : Fin n, ⟪subspaceProj I u i, v i⟫_ℝ = if i ∈ I then u i * v i else 0 := by
    intro i; by_cases hi : i ∈ I <;> simp [hi, mul_comm]
  simp_rw [hEq]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Inner product with `subspaceProj I v` on the right equals the coordinate sum over $I$. -/
theorem inner_subspaceProj_right {n : ℕ} (I : Finset (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, subspaceProj I v⟫_ℝ = ∑ i ∈ I, u i * v i := by
  rw [real_inner_comm, inner_subspaceProj_left]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Self-adjointness of `subspaceProj I`. -/
theorem inner_subspaceProj_self_eq {n : ℕ} (I : Finset (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪subspaceProj I u, subspaceProj I v⟫_ℝ = ⟪subspaceProj I u, v⟫_ℝ := by
  rw [inner_subspaceProj_left, inner_subspaceProj_left]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

/-- Nonexpansiveness of `subspaceProj I` in the Euclidean norm. -/
theorem norm_subspaceProj_le {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖subspaceProj I v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_subspaceProj_sq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ ↦ sq_nonneg _

/-- Continuity of `subspaceProj I`. -/
@[continuity, fun_prop]
theorem continuous_subspaceProj {n : ℕ} (I : Finset (Fin n)) :
    Continuous (subspaceProj I : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
  simpa [dist_eq_norm, ← subspaceProj_sub] using norm_subspaceProj_le I (u - v)

/-- The $\ell_0$ support of `subspaceProj I v` has cardinality at most $|I|$. -/
theorem l0Norm_subspaceProj_le {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    (subspaceProj I v).l0Norm ≤ I.card := by
  rw [← card_inactiveSet_eq_l0Norm]
  refine Finset.card_le_card fun i hi ↦ ?_
  by_contra hni
  exact (mem_inactiveSet_iff.mp hi) (by simp [hni])

/-- Whenever $|I| \le K$, `subspaceProj I v` lies in `sparseSet n K`. -/
theorem subspaceProj_mem_sparseSet {n K : ℕ} {I : Finset (Fin n)} (hI : I.card ≤ K)
    (v : EuclideanSpace ℝ (Fin n)) :
    subspaceProj I v ∈ sparseSet n K :=
  mem_sparseSet_iff.mpr ((l0Norm_subspaceProj_le I v).trans hI)

/-- Variational optimality of `subspaceProj I v` among all vectors supported in $I$, with exact
Pythagorean residual `‖subspaceProj I v - w‖ ^ 2`. -/
theorem norm_sub_subspaceProj_sq_add_norm_sq {n : ℕ} (I : Finset (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i ∉ I, w i = 0) :
    ‖v - w‖ ^ 2 = ‖v - subspaceProj I v‖ ^ 2 + ‖subspaceProj I v - w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I <;> simp [hi, hw i]

/-- `subspaceProj I v` minimizes $\|v - w\|$ over all vectors $w$ vanishing outside $I$. -/
theorem norm_sub_subspaceProj_le {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i ∉ I, w i = 0) :
    ‖v - subspaceProj I v‖ ≤ ‖v - w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_subspaceProj_sq_add_norm_sq I v hw]
  linarith [sq_nonneg ‖subspaceProj I v - w‖]

/-- The set-valued orthogonal projection $P_{C_K}(x) = \arg\min_{z \in C_K} \|z - x\|$ onto the
sparsity constraint set $C_K$. -/
noncomputable abbrev sparseProj {n : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  NormedSpace.metricProjSet (sparseSet n K) x

/-- Definitional unfolding of `sparseProj`. -/
lemma sparseProj_def {n : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    sparseProj K x = {z ∈ sparseSet n K | ∀ w ∈ sparseSet n K, ‖z - x‖ ≤ ‖w - x‖} := by
  rw [sparseProj]
  ext z
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, zero_mem_sparseSet n K⟩]
  simp [norm_sub_rev]

/-- The hard-thresholding operator $\mathbf{HT}(v) = P_{C_K}(v)$ projecting $v$ onto $C_K$. -/
noncomputable abbrev hardThreshold {n : ℕ} (K : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  sparseProj K v

@[grind =]
lemma mem_sparseProj_iff {n K : ℕ} {x z : EuclideanSpace ℝ (Fin n)} :
    z ∈ sparseProj K x ↔ z ∈ sparseSet n K ∧ ∀ w ∈ sparseSet n K, ‖z - x‖ ≤ ‖w - x‖ := by
  rw [sparseProj,
    NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, zero_mem_sparseSet n K⟩]
  simp_rw [norm_sub_rev]

/-- Squared-norm formulation of `sparseProj K x`. -/
theorem mem_sparseProj_iff_sq {n K : ℕ} {x z : EuclideanSpace ℝ (Fin n)} :
    z ∈ sparseProj K x ↔
      z ∈ sparseSet n K ∧ ∀ w ∈ sparseSet n K, ‖z - x‖ ^ 2 ≤ ‖w - x‖ ^ 2 := by
  simp_rw [mem_sparseProj_iff, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- When $n \le K$, $C_K = \mathbb{R}^n$ and `sparseProj K x` is the singleton $\{x\}$. -/
theorem sparseProj_eq_singleton_of_le {n K : ℕ} (hK : n ≤ K) (x : EuclideanSpace ℝ (Fin n)) :
    sparseProj K x = {x} := by
  ext z
  rw [mem_sparseProj_iff, sparseSet_eq_univ_of_le hK]
  simp only [Set.mem_univ, true_and, Set.mem_singleton_iff]
  refine ⟨fun h ↦ sub_eq_zero.mp (norm_le_zero_iff.mp ?_), by rintro rfl w _; simp⟩
  simpa using h x trivial

private lemma sum_sq_subset_le_sum_sq_topKIndices {n K : ℕ} (hKn : K ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sortingPerms (absVec x))
    {T : Finset (Fin n)} (hT : T.card ≤ K) :
    ∑ i ∈ T, (x i) ^ 2 ≤ ∑ i ∈ topKIndices K σ, (x i) ^ 2 := by
  have hsplit_T := (sum_sdiff_add_sum_inter T (topKIndices K σ) (fun i ↦ (x i) ^ 2)).symm
  have hsplit_I := (sum_sdiff_add_sum_inter (topKIndices K σ) T (fun i ↦ (x i) ^ 2)).symm
  rw [Finset.inter_comm] at hsplit_I
  rw [hsplit_T, hsplit_I, add_le_add_iff_right]
  rcases Finset.eq_empty_or_nonempty (T \ topKIndices K σ) with hempty | hne
  · rw [hempty, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hKpos : 1 ≤ K := by
      rcases Nat.eq_zero_or_pos K with rfl | hpos
      · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)] at hne; simp at hne
      · exact hpos
    let c : ℝ := (x (σ ⟨K - 1, by omega⟩)) ^ 2
    have hcard_le : (T \ topKIndices K σ).card ≤ (topKIndices K σ \ T).card := by
      have h1 := Finset.card_inter_add_card_sdiff T (topKIndices K σ)
      have h2 := Finset.card_inter_add_card_sdiff (topKIndices K σ) T
      rw [Finset.inter_comm] at h2
      have hIcard := card_topKIndices_of_le hKn σ
      omega
    have hupper : ∀ i ∈ T \ topKIndices K σ, (x i) ^ 2 ≤ c := fun i hi ↦ by
      have hni : ¬ (σ.symm i : ℕ) < K :=
        by simpa [mem_topKIndices_iff] using (Finset.mem_sdiff.mp hi).2
      have hle_idx : (⟨K - 1, by omega⟩ : Fin n) ≤ σ.symm i := by
        change K - 1 ≤ (σ.symm i : ℕ); omega
      have hanti := mem_sortingPerms_iff.mp hσ hle_idx
      simp only [absVec_apply, σ.apply_symm_apply] at hanti
      exact sq_le_sq.mpr (by simpa using hanti)
    have hlower : ∀ i ∈ topKIndices K σ \ T, c ≤ (x i) ^ 2 := fun i hi ↦ by
      have hlt_idx : (σ.symm i : ℕ) < K := mem_topKIndices_iff.mp (Finset.mem_sdiff.mp hi).1
      have hle_idx : σ.symm i ≤ ⟨K - 1, by omega⟩ := by change (σ.symm i : ℕ) ≤ K - 1; omega
      have hanti := mem_sortingPerms_iff.mp hσ hle_idx
      simp only [absVec_apply, σ.apply_symm_apply] at hanti
      exact sq_le_sq.mpr (by simpa using hanti)
    calc ∑ i ∈ T \ topKIndices K σ, (x i) ^ 2
        ≤ ∑ _i ∈ T \ topKIndices K σ, c := Finset.sum_le_sum hupper
      _ = (T \ topKIndices K σ).card * c := by simp
      _ ≤ (topKIndices K σ \ T).card * c :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (sq_nonneg _)
      _ = ∑ _i ∈ topKIndices K σ \ T, c := by simp
      _ ≤ ∑ i ∈ topKIndices K σ \ T, (x i) ^ 2 := Finset.sum_le_sum hlower

private lemma exists_sortingPerm_of_card_eq_and_sum_sq_eq {n K : ℕ} (hKn : K ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {T : Finset (Fin n)} (hTcard : T.card = K)
    {σ₀ : Equiv.Perm (Fin n)} (hσ₀ : σ₀ ∈ sortingPerms (absVec x))
    (hsum : ∑ i ∈ T, (x i) ^ 2 = ∑ i ∈ topKIndices K σ₀, (x i) ^ 2) :
    ∃ σ ∈ sortingPerms (absVec x), topKIndices K σ = T := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · exact ⟨σ₀, hσ₀, by rw [Finset.card_eq_zero.mp hTcard]; ext j; simp⟩
  · let A : Finset (Fin n) := topKIndices K σ₀ \ T
    let B : Finset (Fin n) := T \ topKIndices K σ₀
    rcases Finset.eq_empty_or_nonempty B with hempty | hne
    · refine ⟨σ₀, hσ₀, ?_⟩
      have hsub : T ⊆ topKIndices K σ₀ := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [hTcard, card_topKIndices_of_le hKn])).symm
    · let c : ℝ := |x (σ₀ ⟨K - 1, by omega⟩)|
      have hcard_eq : B.card = A.card := by
        have h1 : (T ∩ topKIndices K σ₀).card + B.card = T.card :=
          Finset.card_inter_add_card_sdiff T (topKIndices K σ₀)
        have h2 : (T ∩ topKIndices K σ₀).card + A.card = (topKIndices K σ₀).card := by
          simpa [Finset.inter_comm] using Finset.card_inter_add_card_sdiff (topKIndices K σ₀) T
        have hIcard := card_topKIndices_of_le hKn σ₀
        omega
      have hsum_sdiff : ∑ i ∈ B, (x i) ^ 2 = ∑ i ∈ A, (x i) ^ 2 := by
        have hsplit_T := (sum_sdiff_add_sum_inter T (topKIndices K σ₀) (fun i ↦ (x i) ^ 2)).symm
        have hsplit_I := (sum_sdiff_add_sum_inter (topKIndices K σ₀) T (fun i ↦ (x i) ^ 2)).symm
        rw [Finset.inter_comm] at hsplit_I; linarith
      have hupper : ∀ i ∈ B, (x i) ^ 2 ≤ c ^ 2 := fun i hi ↦ by
        have hni : ¬ (σ₀.symm i : ℕ) < K :=
          by simpa [mem_topKIndices_iff] using (Finset.mem_sdiff.mp hi).2
        have hle_idx : (⟨K - 1, by omega⟩ : Fin n) ≤ σ₀.symm i := by
          change K - 1 ≤ (σ₀.symm i : ℕ); omega
        have hanti := mem_sortingPerms_iff.mp hσ₀ hle_idx
        simp only [absVec_apply, σ₀.apply_symm_apply] at hanti
        exact sq_le_sq.mpr (by simpa [c] using hanti)
      have hlower : ∀ i ∈ A, c ^ 2 ≤ (x i) ^ 2 := fun i hi ↦ by
        have hlt_idx : (σ₀.symm i : ℕ) < K := mem_topKIndices_iff.mp (Finset.mem_sdiff.mp hi).1
        have hle_idx : σ₀.symm i ≤ ⟨K - 1, by omega⟩ := by
          change (σ₀.symm i : ℕ) ≤ K - 1; omega
        have hanti := mem_sortingPerms_iff.mp hσ₀ hle_idx
        simp only [absVec_apply, σ₀.apply_symm_apply] at hanti
        exact sq_le_sq.mpr (by simpa [c] using hanti)
      have hsum_c1 : ∑ i ∈ B, (x i) ^ 2 = ∑ _i ∈ B, c ^ 2 := by
        refine le_antisymm (Finset.sum_le_sum hupper) ?_
        calc ∑ _i ∈ B, c ^ 2 = B.card * c ^ 2 := by simp
          _ = A.card * c ^ 2 := by rw [hcard_eq]
          _ = ∑ _i ∈ A, c ^ 2 := by simp
          _ ≤ ∑ i ∈ A, (x i) ^ 2 := Finset.sum_le_sum hlower
          _ = ∑ i ∈ B, (x i) ^ 2 := hsum_sdiff.symm
      have hsum_c2 : ∑ i ∈ A, (x i) ^ 2 = ∑ _i ∈ A, c ^ 2 := by
        rw [← hsum_sdiff, hsum_c1]; simp [hcard_eq]
      have habs_eq1 : ∀ i ∈ B, |x i| = c := fun i hi ↦ by
        have hsub_zero : ∑ j ∈ B, (c ^ 2 - (x j) ^ 2) = 0 := by
          rw [Finset.sum_sub_distrib, hsum_c1, sub_self]
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj ↦ sub_nonneg.mpr (hupper j hj))).mp hsub_zero i hi
        exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs]; linarith)
      have habs_eq2 : ∀ i ∈ A, |x i| = c := fun i hi ↦ by
        have hsub_zero : ∑ j ∈ A, ((x j) ^ 2 - c ^ 2) = 0 := by
          rw [Finset.sum_sub_distrib, hsum_c2, sub_self]
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj ↦ sub_nonneg.mpr (hlower j hj))).mp hsub_zero i hi
        exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs]; linarith)
      obtain ⟨e⟩ : Nonempty (↥A ≃ ↥B) :=
        Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hcard_eq])
      let τFun : Fin n → Fin n := fun i ↦
        if h1 : i ∈ A then (e ⟨i, h1⟩).1
        else if h2 : i ∈ B then (e.symm ⟨i, h2⟩).1
        else i
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hiA hiB ↦
        (Finset.mem_sdiff.mp hiA).2 (Finset.mem_sdiff.mp hiB).1
      have hτ_A : ∀ (i : Fin n) (h1 : i ∈ A), τFun i = (e ⟨i, h1⟩).1 := fun i h1 ↦ dite_eq_left h1
      have hτ_B : ∀ (i : Fin n) (h2 : i ∈ B), τFun i = (e.symm ⟨i, h2⟩).1 := fun i h2 ↦ by
        have h1 : i ∉ A := Finset.disjoint_right.mp hdisj h2
        change (if h1' : i ∈ A then (e ⟨i, h1'⟩).1
          else if h2' : i ∈ B then (e.symm ⟨i, h2'⟩).1 else i) = _
        rw [dite_eq_right h1, dite_eq_left h2]
      have hτ_other : ∀ (i : Fin n), i ∉ A → i ∉ B → τFun i = i := fun i h1 h2 ↦ by
        change (if h1' : i ∈ A then (e ⟨i, h1'⟩).1
          else if h2' : i ∈ B then (e.symm ⟨i, h2'⟩).1 else i) = i
        rw [dite_eq_right h1, dite_eq_right h2]
      have hτ_inv : ∀ i : Fin n, τFun (τFun i) = i := fun i ↦ by
        by_cases h1 : i ∈ A
        · rw [hτ_A i h1, hτ_B _ (e ⟨i, h1⟩).2]; simp
        · by_cases h2 : i ∈ B
          · rw [hτ_B i h2, hτ_A _ (e.symm ⟨i, h2⟩).2]; simp
          · rw [hτ_other i h1 h2, hτ_other i h1 h2]
      let τ : Equiv.Perm (Fin n) :=
        { toFun := τFun, invFun := τFun, left_inv := hτ_inv, right_inv := hτ_inv }
      have hτ_abs : ∀ i : Fin n, |x (τ i)| = |x i| := fun i ↦ by
        change |x (τFun i)| = |x i|
        by_cases h1 : i ∈ A
        · rw [hτ_A i h1, habs_eq1 _ (e ⟨i, h1⟩).2, habs_eq2 i h1]
        · by_cases h2 : i ∈ B
          · rw [hτ_B i h2, habs_eq2 _ (e.symm ⟨i, h2⟩).2, habs_eq1 i h2]
          · rw [hτ_other i h1 h2]
      refine ⟨σ₀.trans τ, ?_, ?_⟩
      · rw [mem_sortingPerms_iff]
        intro i j hij
        simp only [Equiv.trans_apply, absVec_apply]
        rw [hτ_abs (σ₀ j), hτ_abs (σ₀ i)]
        exact mem_sortingPerms_iff.mp hσ₀ hij
      · ext j
        rw [mem_topKIndices_iff]
        have hsymm : (σ₀.trans τ).symm j = σ₀.symm (τFun j) := rfl
        rw [hsymm, ← mem_topKIndices_iff]
        by_cases hjT : j ∈ T
        · simp only [hjT, iff_true]
          by_cases hjI : j ∈ topKIndices K σ₀
          · rw [hτ_other j (fun h ↦ (Finset.mem_sdiff.mp h).2 hjT)
              (fun h ↦ (Finset.mem_sdiff.mp h).2 hjI)]
            exact hjI
          · have h2 : j ∈ B := Finset.mem_sdiff.mpr ⟨hjT, hjI⟩
            rw [hτ_B j h2]; exact (Finset.mem_sdiff.mp (e.symm ⟨j, h2⟩).2).1
        · simp only [hjT, iff_false]
          by_cases hjI : j ∈ topKIndices K σ₀
          · have h1 : j ∈ A := Finset.mem_sdiff.mpr ⟨hjI, hjT⟩
            rw [hτ_A j h1]; exact (Finset.mem_sdiff.mp (e ⟨j, h1⟩).2).2
          · rw [hτ_other j (fun h ↦ hjI (Finset.mem_sdiff.mp h).1)
              (fun h ↦ hjT (Finset.mem_sdiff.mp h).1)]
            exact hjI

/-- Signed sorting characterization of hard thresholding: for $K \le n$, a vector $z$ belongs to
$P_{C_K}(x)$ if and only if $z = P_{I_k}(x)$ where $I_k$ consists of the first $K$ indices of some
magnitude-sorting permutation $\sigma \in \tilde{\Sigma}(|x|)$. -/
theorem mem_sparseProj_iff_exists_sortingPerm {n K : ℕ} (hKn : K ≤ n)
    {x z : EuclideanSpace ℝ (Fin n)} :
    z ∈ sparseProj K x ↔
      ∃ σ ∈ sortingPerms (absVec x), z = subspaceProj (topKIndices K σ) x := by
  rw [mem_sparseProj_iff_sq]
  constructor
  · rintro ⟨hzK, hmin⟩
    obtain ⟨T, hIT, hTcard⟩ := exists_isSuperSupport hzK hKn
    obtain ⟨σ₀, hσ₀⟩ := sortingPerms_nonempty (absVec x)
    have hz_supp : ∀ i ∉ T, z i = 0 := fun i hi ↦ by
      by_contra hnz; exact hi (hIT (mem_inactiveSet_iff.mpr hnz))
    have hpyth_z := norm_sub_subspaceProj_sq_add_norm_sq T x hz_supp
    have hI₀_mem : subspaceProj (topKIndices K σ₀) x ∈ sparseSet n K :=
      subspaceProj_mem_sparseSet (card_topKIndices_of_le hKn σ₀).le x
    have hle_I₀ : ‖x - z‖ ^ 2 ≤ ‖x - subspaceProj (topKIndices K σ₀) x‖ ^ 2 := by
      simpa [norm_sub_rev] using hmin (subspaceProj (topKIndices K σ₀) x) hI₀_mem
    have hsum_le := sum_sq_subset_le_sum_sq_topKIndices hKn x hσ₀ hTcard.le
    have hpyth_T := norm_sq_eq_norm_subspaceProj_sq_add T x
    have hpyth_I₀ := norm_sq_eq_norm_subspaceProj_sq_add (topKIndices K σ₀) x
    rw [norm_subspaceProj_sq] at hpyth_T hpyth_I₀
    have hzero_res : ‖subspaceProj T x - z‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖subspaceProj T x - z‖]
    have hz_eq : z = subspaceProj T x :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_res))).symm
    obtain ⟨σ, hσ, rfl⟩ :=
      exists_sortingPerm_of_card_eq_and_sum_sq_eq hKn x hTcard hσ₀ (by linarith)
    exact ⟨σ, hσ, hz_eq⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨subspaceProj_mem_sparseSet (card_topKIndices_of_le hKn σ).le x, fun w hw ↦ ?_⟩
    obtain ⟨T, hIT, hTcard⟩ := exists_isSuperSupport hw hKn
    have hw_supp : ∀ i ∉ T, w i = 0 := fun i hi ↦ by
      by_contra hnz; exact hi (hIT (mem_inactiveSet_iff.mpr hnz))
    have hpyth_w := norm_sub_subspaceProj_sq_add_norm_sq T x hw_supp
    have hsum_le := sum_sq_subset_le_sum_sq_topKIndices hKn x hσ hTcard.le
    have hpyth_T := norm_sq_eq_norm_subspaceProj_sq_add T x
    have hpyth_I := norm_sq_eq_norm_subspaceProj_sq_add (topKIndices K σ) x
    rw [norm_subspaceProj_sq] at hpyth_T hpyth_I
    rw [norm_sub_rev (subspaceProj (topKIndices K σ) x) x, norm_sub_rev w x]
    linarith [sq_nonneg ‖subspaceProj T x - w‖]

/-- Every vector $x \in \mathbb{R}^n$ admits at least one sparse projection onto $C_K$ for every
$K \in \mathbb{N}$. -/
theorem sparseProj_nonempty {n : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (sparseProj K x).Nonempty :=
  (isClosed_sparseSet n K).isProximinal ⟨0, zero_mem_sparseSet n K⟩ x

/-- Non-uniqueness tie benchmark: projecting $(3, 1, 1)^T \in \mathbb{R}^3$ onto $C_2$ yields the
exact two-element set $\{(3, 1, 0)^T, (3, 0, 1)^T\}$. -/
theorem sparseProj_three_one_one_example :
    sparseProj 2 ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![3, 1, 1]) =
      {(EuclideanSpace.equiv (Fin 3) ℝ).symm ![3, 1, 0],
       (EuclideanSpace.equiv (Fin 3) ℝ).symm ![3, 0, 1]} := by
  let x : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![3, 1, 1]
  let z₁ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![3, 1, 0]
  let z₂ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![3, 0, 1]
  change sparseProj 2 x = {z₁, z₂}
  ext z
  rw [mem_sparseProj_iff_exists_sortingPerm (by decide : 2 ≤ 3)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have h0 : σ 0 = 0 := by
      by_contra hne
      have hpos : (0 : Fin 3) < σ.symm 0 := Fin.pos_iff_ne_zero.mpr fun hs ↦
        hne (by simpa using congr_arg σ hs.symm)
      have hle := mem_sortingPerms_iff.mp hσ hpos.le
      simp only [absVec_apply, σ.apply_symm_apply] at hle
      have hx0 : |x 0| = 3 := by norm_num [x]
      have hxj : ∀ j : Fin 3, j ≠ 0 → |x j| = 1 := by
        intro j hj; fin_cases j
        · exact absurd rfl hj
        · norm_num [x]
        · norm_num [x]
      linarith [hxj (σ 0) hne]
    have h0_mem : (0 : Fin 3) ∈ topKIndices 2 σ :=
      mem_topKIndices_iff_exists.mpr ⟨0, by decide, h0⟩
    have hcard := card_topKIndices_of_le (by decide : 2 ≤ 3) σ
    by_cases h1_mem : (1 : Fin 3) ∈ topKIndices 2 σ
    · left
      have hEq : topKIndices 2 σ = {0, 1} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard]; decide)).symm
        intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact h0_mem
        · rw [Finset.mem_singleton.mp hi']; exact h1_mem
      rw [hEq]; ext i; fin_cases i <;> simp [x, z₁]
    · right
      have h2_mem : (2 : Fin 3) ∈ topKIndices 2 σ := by
        by_contra h2_not
        have hsub : topKIndices 2 σ ⊆ {0} := fun i hi ↦ by
          fin_cases i
          · simp
          · exact absurd hi h1_mem
          · exact absurd hi h2_not
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle; exact absurd hle (by decide)
      have hEq : topKIndices 2 σ = {0, 2} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard]; decide)).symm
        intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact h0_mem
        · rw [Finset.mem_singleton.mp hi']; exact h2_mem
      rw [hEq]; ext i; fin_cases i <;> simp [x, z₂]
  · rintro (rfl | rfl)
    · refine ⟨Equiv.refl (Fin 3), ?_, ?_⟩
      · rw [mem_sortingPerms_iff]
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [x]
      · ext i; fin_cases i <;> simp [x, z₁, topKIndices_def]
    · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
      · rw [mem_sortingPerms_iff]
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | norm_num [x, Equiv.swap_apply_def]
      · ext i; fin_cases i <;> simp [x, z₂, topKIndices_def, Equiv.swap_apply_def]

end Projections

/-! ### 5. Basic feasibility, $L$-stationarity, and Iterative Hard Thresholding -/

section OptimalityConditions

/-- A feasible vector $x^* \in C_K$ is *Basic Feasible* (BF) for minimizing $f$ over $C_K$ if
$\nabla f(x^*) = 0$ whenever $\|x^*\|_0 < K$, and $[\nabla f(x^*)]_i = 0$ for all
$i \in I_{\mathcal{I}}(x^*)$ whenever $\|x^*\|_0 = K$. -/
def IsBasicFeasible {n : ℕ} (K : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ sparseSet n K ∧
    (xStar.l0Norm < K → gradient f xStar = 0) ∧
    (xStar.l0Norm = K → ∀ i ∈ inactiveSet xStar, gradient f xStar i = 0)

/-- Definitional unfolding of `IsBasicFeasible`. -/
lemma isBasicFeasible_def {n : ℕ} (K : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsBasicFeasible K f xStar =
      (xStar ∈ sparseSet n K ∧
        (xStar.l0Norm < K → gradient f xStar = 0) ∧
        (xStar.l0Norm = K → ∀ i ∈ inactiveSet xStar, gradient f xStar i = 0)) := by rfl

/-- Equivalent characterization of `IsBasicFeasible` avoiding the equality guard on the support
stationarity clause. -/
theorem isBasicFeasible_iff_forall_inactive {n K : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsBasicFeasible K f xStar ↔
      xStar ∈ sparseSet n K ∧
        (xStar.l0Norm < K → gradient f xStar = 0) ∧
        (∀ i ∈ inactiveSet xStar, gradient f xStar i = 0) := by
  rw [isBasicFeasible_def]
  refine ⟨fun ⟨hfeas, hlt, heq⟩ ↦ ⟨hfeas, hlt, fun i hi ↦ ?_⟩,
    fun ⟨hfeas, hlt, hinact⟩ ↦ ⟨hfeas, hlt, fun _ ↦ hinact⟩⟩
  rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hfeas) with h | h
  · simp [hlt h]
  · exact heq h i hi

private lemma l0Norm_add_single_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    (x + EuclideanSpace.single i t).l0Norm ≤
      if x i = 0 then x.l0Norm + 1 else x.l0Norm := by
  rw [← card_inactiveSet_eq_l0Norm, ← card_inactiveSet_eq_l0Norm x]
  split_ifs with hxi
  · have hsub : inactiveSet (x + EuclideanSpace.single i t) ⊆ insert i (inactiveSet x) := by
      intro j hj; rw [Finset.mem_insert]
      by_cases hji : j = i
      · exact Or.inl hji
      · right; rw [mem_inactiveSet_iff] at hj ⊢; simpa [PiLp.single_apply, hji] using hj
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le i (inactiveSet x))
  · refine Finset.card_le_card fun j hj ↦ ?_
    rw [mem_inactiveSet_iff] at hj ⊢
    by_cases hji : j = i
    · rwa [hji]
    · simpa [PiLp.single_apply, hji] using hj

/-- Every local/global minimizer $x^* \in C_K$ of a differentiable objective $f$ on $C_K$ is Basic
Feasible. -/
theorem isBasicFeasible_of_isMinOn {n K : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hDiff : DifferentiableAt ℝ f xStar)
    (hFeas : xStar ∈ sparseSet n K) (hMin : IsMinOn f (sparseSet n K) xStar) :
    IsBasicFeasible K f xStar := by
  have hcoord_zero : ∀ i : Fin n,
      (∀ t : ℝ, xStar + EuclideanSpace.single i t ∈ sparseSet n K) →
      gradient f xStar i = 0 := by
    intro i hline_feas
    let φ : ℝ → ℝ := fun t ↦ f (xStar + t • EuclideanSpace.single i (1 : ℝ))
    have hsingle_eq : ∀ t : ℝ, t • EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single i t := by
      intro t; ext j; simp [PiLp.single_apply]
    have hloc : IsLocalMin φ 0 := Eventually.of_forall fun t ↦ by
      change f (xStar + (0 : ℝ) • EuclideanSpace.single i 1) ≤
        f (xStar + t • EuclideanSpace.single i 1)
      rw [zero_smul, add_zero, hsingle_eq]; exact hMin (hline_feas t)
    have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add xStar
    have hd : HasDerivAt φ ⟪gradient f xStar, EuclideanSpace.single i (1 : ℝ)⟫_ℝ 0 := by
      have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f xStar))
          (xStar + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
        simpa using hDiff.hasGradientAt.hasFDerivAt
      simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
    have hinner : ⟪gradient f xStar, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = gradient f xStar i := by
      rw [PiLp.inner_apply, Fintype.sum_eq_single i]
      · simp
      · intro j hji; simp [hji]
    rw [hinner] at hd
    exact hloc.hasDerivAt_eq_zero hd
  rw [isBasicFeasible_iff_forall_inactive]
  refine ⟨hFeas, fun hlt ↦ ?_, fun i hi ↦ ?_⟩
  · ext i; simp only [PiLp.zero_apply]
    refine hcoord_zero i fun t ↦ ?_
    have hle := l0Norm_add_single_le xStar i t
    rw [mem_sparseSet_iff]; split_ifs at hle <;> omega
  · refine hcoord_zero i fun t ↦ ?_
    have hle := l0Norm_add_single_le xStar i t
    rw [ite_eq_right (mem_inactiveSet_iff.mp hi)] at hle
    exact mem_sparseSet_iff.mpr (hle.trans (mem_sparseSet_iff.mp hFeas))

/-- For $L > 0$, a feasible point $x^* \in C_K$ is *$L$-stationary* for minimizing $f$ over $C_K$
if $x^* \in P_{C_K}(x^* - \frac{1}{L} \nabla f(x^*))$. -/
def IsLStationary {n : ℕ} (K : ℕ) (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ sparseSet n K ∧ xStar ∈ sparseProj K (xStar - (1 / L) • gradient f xStar)

/-- Definitional unfolding of `IsLStationary`. -/
lemma isLStationary_def {n : ℕ} (K : ℕ) (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsLStationary K L f xStar =
      (xStar ∈ sparseSet n K ∧
        xStar ∈ sparseProj K (xStar - (1 / L) • gradient f xStar)) := by rfl

@[grind =]
lemma isLStationary_iff_def {n K : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsLStationary K L f xStar ↔
      xStar ∈ sparseSet n K ∧ xStar ∈ sparseProj K (xStar - (1 / L) • gradient f xStar) := by rfl

/-- Componentwise characterization of $L$-stationarity: for $1 \le K \le n$ and $L > 0$, $x^*$ is
$L$-stationary if and only if $x^* \in C_K$, $|[\nabla f(x^*)]_i| \le L M_K(x^*)$ for all
$i \in I_{\mathcal{A}}(x^*)$, and $[\nabla f(x^*)]_i = 0$ for all $i \in I_{\mathcal{I}}(x^*)$. -/
theorem isLStationary_iff {n K : ℕ} {L : ℝ} (hK1 : 1 ≤ K) (hKn : K ≤ n) (hL : 0 < L)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsLStationary K L f xStar ↔
      xStar ∈ sparseSet n K ∧
        (∀ i ∈ activeSet xStar, |gradient f xStar i| ≤ L * kthLargestAbs K xStar) ∧
        (∀ i ∈ inactiveSet xStar, gradient f xStar i = 0) := by
  let y : EuclideanSpace ℝ (Fin n) := xStar - (1 / L) • gradient f xStar
  constructor
  · rintro ⟨hFeas, hProj⟩
    change xStar ∈ sparseProj K y at hProj
    rw [mem_sparseProj_iff_exists_sortingPerm hKn] at hProj
    obtain ⟨σ, hσ, hx_eq⟩ := hProj
    have hinact_mem : ∀ i ∈ inactiveSet xStar, i ∈ topKIndices K σ := fun i hi ↦ by
      by_contra hni
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx_eq
      exact (mem_inactiveSet_iff.mp hi) (by simpa [hni] using this)
    have hinact_grad : ∀ i ∈ inactiveSet xStar, gradient f xStar i = 0 := fun i hi ↦ by
      have hiI := hinact_mem i hi
      have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx_eq
      rw [subspaceProj_apply, ite_eq_left hiI] at hcoord
      have hy_i : y i = xStar i - (1 / L) * gradient f xStar i := by simp [y]
      exact (mul_eq_zero.mp (by linarith : (1 / L) * gradient f xStar i = 0)).resolve_left
        (one_div_ne_zero hL.ne')
    have hact_not_mem : ∀ i ∈ activeSet xStar, i ∈ topKIndices K σ → gradient f xStar i = 0 :=
      fun i ha hiI ↦ by
        have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx_eq
        rw [mem_activeSet_iff.mp ha, subspaceProj_apply, ite_eq_left hiI] at hcoord
        have hy_i : y i = -(1 / L * gradient f xStar i) := by simp [y, mem_activeSet_iff.mp ha]
        exact (mul_eq_zero.mp (by linarith : (1 / L) * gradient f xStar i = 0)).resolve_left
          (one_div_ne_zero hL.ne')
    refine ⟨hFeas, fun i ha ↦ ?_, hinact_grad⟩
    by_cases hiI : i ∈ topKIndices K σ
    · rw [hact_not_mem i ha hiI, abs_zero]
      exact mul_nonneg hL.le (kthLargestAbs_nonneg xStar)
    · have hy_i : |y i| = (1 / L) * |gradient f xStar i| := by
        have h1 : y i = -(1 / L * gradient f xStar i) := by simp [y, mem_activeSet_iff.mp ha]
        rw [h1, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hL)]
      rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hFeas) with hlt | heq
      · have hexists_j : ∃ j ∈ topKIndices K σ, j ∈ activeSet xStar := by
          by_contra! hnot
          have hsub : topKIndices K σ ⊆ inactiveSet xStar := fun j hj ↦ by
            by_contra hnj; exact hnot j hj (mem_activeSet_iff.mpr (by simpa using hnj))
          have hcard := Finset.card_le_card hsub
          rw [card_topKIndices_of_le hKn, card_inactiveSet_eq_l0Norm] at hcard; omega
        obtain ⟨j, hjI, hja⟩ := hexists_j
        have hy_j : |y j| = 0 := by simp [y, mem_activeSet_iff.mp hja, hact_not_mem j hja hjI]
        have hlt_j : (σ.symm j : ℕ) < K := mem_topKIndices_iff.mp hjI
        have hge_i : K ≤ (σ.symm i : ℕ) := not_lt.mp (hiI ∘ mem_topKIndices_iff.mpr)
        have hle_idx : σ.symm j ≤ σ.symm i := by change (σ.symm j : ℕ) ≤ (σ.symm i : ℕ); omega
        have hanti := mem_sortingPerms_iff.mp hσ hle_idx
        simp only [absVec_apply, σ.apply_symm_apply] at hanti
        rw [hy_i, hy_j] at hanti
        rw [(kthLargestAbs_eq_zero_iff_l0Norm_lt hK1 hKn xStar).mpr hlt, mul_zero]
        nlinarith [one_div_pos.mpr hL]
      · have hEq_set : inactiveSet xStar = topKIndices K σ :=
          Finset.eq_of_subset_of_card_le hinact_mem
            (by rw [card_topKIndices_of_le hKn, card_inactiveSet_eq_l0Norm, heq])
        let kIdx : Fin n := ⟨K - 1, by omega⟩
        let j0 : Fin n := σ kIdx
        have hkIdx_lt : (kIdx : ℕ) < K := by change K - 1 < K; omega
        have hj0_inact : j0 ∈ inactiveSet xStar :=
          hEq_set.symm ▸ mem_topKIndices_iff_exists.mpr ⟨kIdx, hkIdx_lt, rfl⟩
        have hy_eq_x_on_I : ∀ j ∈ inactiveSet xStar, y j = xStar j := fun j hj ↦ by
          simp [y, hinact_grad j hj]
        have hge_i : K ≤ (σ.symm i : ℕ) := not_lt.mp (hiI ∘ mem_topKIndices_iff.mpr)
        have hle_idx : kIdx ≤ σ.symm i := by change K - 1 ≤ (σ.symm i : ℕ); omega
        have hanti := mem_sortingPerms_iff.mp hσ hle_idx
        simp only [absVec_apply, σ.apply_symm_apply] at hanti
        obtain ⟨m, hm_inact, hm_eq⟩ := exists_mem_inactiveSet_abs_eq_kthLargestAbs hK1 hKn heq
        have hm_lt : (σ.symm m : ℕ) < K := mem_topKIndices_iff.mp (hEq_set ▸ hm_inact)
        have hm_le : σ.symm m ≤ kIdx := by change (σ.symm m : ℕ) ≤ K - 1; omega
        have hanti_m := mem_sortingPerms_iff.mp hσ hm_le
        simp only [absVec_apply, σ.apply_symm_apply] at hanti_m
        have hy_m : |y m| = kthLargestAbs K xStar := by rw [hy_eq_x_on_I m hm_inact, hm_eq]
        have hbound : (1 / L) * |gradient f xStar i| ≤ kthLargestAbs K xStar := by
          calc (1 / L) * |gradient f xStar i| = |y i| := hy_i.symm
            _ ≤ |y j0| := hanti
            _ ≤ |y m| := hanti_m
            _ = kthLargestAbs K xStar := hy_m
        calc |gradient f xStar i|
            = L * ((1 / L) * |gradient f xStar i|) := by field_simp [hL.ne']
          _ ≤ L * kthLargestAbs K xStar := mul_le_mul_of_nonneg_left hbound hL.le
  · rintro ⟨hFeas, hAct, hInact⟩
    refine ⟨hFeas, ?_⟩
    change xStar ∈ sparseProj K y
    rw [mem_sparseProj_iff_sq]
    refine ⟨hFeas, fun w hw ↦ ?_⟩
    rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hFeas) with hlt | heq
    · have hMK0 : kthLargestAbs K xStar = 0 :=
        (kthLargestAbs_eq_zero_iff_l0Norm_lt hK1 hKn xStar).mpr hlt
      have hgrad0 : gradient f xStar = 0 := by
        ext i
        by_cases hxi : xStar i = 0
        · have hle := hAct i (mem_activeSet_iff.mpr hxi)
          rw [hMK0, mul_zero] at hle; exact abs_nonpos_iff.mp hle
        · exact hInact i (mem_inactiveSet_iff.mpr hxi)
      have hy_eq : y = xStar := by simp [y, hgrad0]
      simp [hy_eq]
    · obtain ⟨T, hIT, hTcard⟩ := exists_isSuperSupport hw hKn
      have hw_zero_off_T : ∀ i ∉ T, w i = 0 := fun i hi ↦ by
        by_contra hnz; exact hi (hIT (mem_inactiveSet_iff.mpr hnz))
      have hsplit_w : ‖w - y‖ ^ 2 =
          ∑ i ∈ activeSet xStar, (w i - y i) ^ 2 + ∑ i ∈ inactiveSet xStar, (w i - y i) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, ← activeSet_union_inactiveSet xStar,
          Finset.sum_union (disjoint_activeSet_inactiveSet xStar)]; rfl
      have hsplit_x : ‖xStar - y‖ ^ 2 =
          ∑ i ∈ activeSet xStar, (xStar i - y i) ^ 2 +
            ∑ i ∈ inactiveSet xStar, (xStar i - y i) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, ← activeSet_union_inactiveSet xStar,
          Finset.sum_union (disjoint_activeSet_inactiveSet xStar)]; rfl
      have hinact_x : ∑ i ∈ inactiveSet xStar, (xStar i - y i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [y, hInact i hi]
      have hact_diff : ∑ i ∈ activeSet xStar \ T, (w i - y i) ^ 2 =
          ∑ i ∈ activeSet xStar \ T, (xStar i - y i) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hw_zero_off_T i (Finset.mem_sdiff.mp hi).2,
            mem_activeSet_iff.mp (Finset.mem_sdiff.mp hi).1]
      have hact_inter : ∀ i ∈ activeSet xStar ∩ T,
          (xStar i - y i) ^ 2 - (w i - y i) ^ 2 ≤ (kthLargestAbs K xStar) ^ 2 := fun i hi ↦ by
        have ha := (Finset.mem_inter.mp hi).1
        have hxi0 : xStar i = 0 := mem_activeSet_iff.mp ha
        have hy_abs : |y i| ≤ kthLargestAbs K xStar := by
          have hbound := hAct i ha
          have hy_eq : |y i| = (1 / L) * |gradient f xStar i| := by
            have h1 : y i = -(1 / L * gradient f xStar i) := by simp [y, hxi0]
            rw [h1, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hL)]
          rw [hy_eq, one_div_mul_eq_div, div_le_iff₀ hL]; linarith
        calc (xStar i - y i) ^ 2 - (w i - y i) ^ 2
            ≤ (0 - y i) ^ 2 - 0 := by rw [hxi0]; linarith [sq_nonneg (w i - y i)]
          _ = |y i| ^ 2 := by simp [sq_abs]
          _ ≤ (kthLargestAbs K xStar) ^ 2 :=
              (sq_le_sq₀ (abs_nonneg _) (kthLargestAbs_nonneg _)).mpr hy_abs
      have hinact_sdiff : ∀ i ∈ inactiveSet xStar \ T,
          (kthLargestAbs K xStar) ^ 2 ≤ (w i - y i) ^ 2 := fun i hi ↦ by
        have hin := (Finset.mem_sdiff.mp hi).1
        have hwy : w i - y i = -xStar i := by
          simp [hw_zero_off_T i (Finset.mem_sdiff.mp hi).2, y, hInact i hin]
        have hge := kthLargestAbs_le_abs_of_mem_inactiveSet hK1 hKn hFeas hin
        calc (kthLargestAbs K xStar) ^ 2
            ≤ |xStar i| ^ 2 := (sq_le_sq₀ (kthLargestAbs_nonneg _) (abs_nonneg _)).mpr hge
          _ = (w i - y i) ^ 2 := by rw [hwy]; simp [sq_abs]
      have hcard_eq : (activeSet xStar ∩ T).card = (inactiveSet xStar \ T).card := by
        have hpart : T = (activeSet xStar ∩ T) ∪ (inactiveSet xStar ∩ T) := by
          ext i; simp only [Finset.mem_union, Finset.mem_inter]
          refine ⟨fun hiT ↦ ?_, fun h ↦ h.elim And.right And.right⟩
          by_cases hxi : xStar i = 0
          · exact Or.inl ⟨mem_activeSet_iff.mpr hxi, hiT⟩
          · exact Or.inr ⟨mem_inactiveSet_iff.mpr hxi, hiT⟩
        have hdisj_T : Disjoint (activeSet xStar ∩ T) (inactiveSet xStar ∩ T) :=
          (disjoint_activeSet_inactiveSet xStar).mono Finset.inter_subset_left
            Finset.inter_subset_left
        have hcard_T : T.card = (activeSet xStar ∩ T).card + (inactiveSet xStar ∩ T).card := by
          conv_lhs => rw [hpart]
          exact Finset.card_union_of_disjoint hdisj_T
        have hcard_I := Finset.card_inter_add_card_sdiff (inactiveSet xStar) T
        rw [card_inactiveSet_eq_l0Norm, heq] at hcard_I; omega
      have hsum_act_split_x := (sum_sdiff_add_sum_inter (activeSet xStar) T
        (fun i ↦ (xStar i - y i) ^ 2)).symm
      have hsum_act_split_w := (sum_sdiff_add_sum_inter (activeSet xStar) T
        (fun i ↦ (w i - y i) ^ 2)).symm
      have hsum_inact_split_w := (sum_sdiff_add_sum_inter (inactiveSet xStar) T
        (fun i ↦ (w i - y i) ^ 2)).symm
      have hnonneg_inact_inter : 0 ≤ ∑ i ∈ inactiveSet xStar ∩ T, (w i - y i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hbridge : ∑ i ∈ activeSet xStar ∩ T, ((xStar i - y i) ^ 2 - (w i - y i) ^ 2) ≤
          ∑ i ∈ inactiveSet xStar \ T, (w i - y i) ^ 2 := by
        calc ∑ i ∈ activeSet xStar ∩ T, ((xStar i - y i) ^ 2 - (w i - y i) ^ 2)
            ≤ ∑ _i ∈ activeSet xStar ∩ T, (kthLargestAbs K xStar) ^ 2 :=
              Finset.sum_le_sum hact_inter
          _ = (activeSet xStar ∩ T).card * (kthLargestAbs K xStar) ^ 2 := by simp
          _ = (inactiveSet xStar \ T).card * (kthLargestAbs K xStar) ^ 2 := by rw [hcard_eq]
          _ = ∑ _i ∈ inactiveSet xStar \ T, (kthLargestAbs K xStar) ^ 2 := by simp
          _ ≤ ∑ i ∈ inactiveSet xStar \ T, (w i - y i) ^ 2 := Finset.sum_le_sum hinact_sdiff
      rw [Finset.sum_sub_distrib] at hbridge
      linarith

/-- Every $L$-stationary point (with $1 \le K \le n$ and $L > 0$) is Basic Feasible. -/
theorem IsLStationary.isBasicFeasible {n K : ℕ} {L : ℝ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    (hL : 0 < L) {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsLStationary K L f xStar) :
    IsBasicFeasible K f xStar := by
  obtain ⟨hFeas, hAct, hInact⟩ := (isLStationary_iff hK1 hKn hL f xStar).mp h
  rw [isBasicFeasible_iff_forall_inactive]
  refine ⟨hFeas, fun hlt ↦ ?_, hInact⟩
  have hMK0 := (kthLargestAbs_eq_zero_iff_l0Norm_lt hK1 hKn xStar).mpr hlt
  ext i; simp only [PiLp.zero_apply]
  by_cases hxi : xStar i = 0
  · have hle := hAct i (mem_activeSet_iff.mpr hxi)
    rw [hMK0, mul_zero] at hle; exact abs_nonpos_iff.mp hle
  · exact hInact i (mem_inactiveSet_iff.mpr hxi)

/-- Every Basic Feasible point $x^* \in C_K$ (with $1 \le K \le n$) is $\bar{L}$-stationary for
some $\bar{L} > 0$. -/
theorem IsBasicFeasible.exists_isLStationary {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsBasicFeasible K f xStar) :
    ∃ LBar > 0, IsLStationary K LBar f xStar := by
  obtain ⟨hFeas, hlt_grad, hInact⟩ := isBasicFeasible_iff_forall_inactive.mp h
  rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hFeas) with hlt | heq
  · refine ⟨1, zero_lt_one, (isLStationary_iff hK1 hKn zero_lt_one f xStar).mpr ?_⟩
    have hg0 := hlt_grad hlt
    exact ⟨hFeas, fun i _ ↦ by simp [hg0, kthLargestAbs_nonneg], fun i _ ↦ by simp [hg0]⟩
  · have hMK_pos : 0 < kthLargestAbs K xStar :=
      (kthLargestAbs_pos_iff_le_l0Norm hK1 hKn xStar).mpr heq.symm.le
    let S : ℝ := ∑ j ∈ activeSet xStar, |gradient f xStar j|
    let LBar : ℝ := 1 + S / kthLargestAbs K xStar
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hLBar_pos : 0 < LBar := by linarith [div_nonneg hS_nonneg hMK_pos.le]
    refine ⟨LBar, hLBar_pos, (isLStationary_iff hK1 hKn hLBar_pos f xStar).mpr ?_⟩
    refine ⟨hFeas, fun i hi ↦ ?_, hInact⟩
    have hi_le : |gradient f xStar i| ≤ S :=
      Finset.single_le_sum (f := fun j : Fin n ↦ |gradient f xStar j|)
        (fun _ _ ↦ abs_nonneg _) hi
    calc |gradient f xStar i| ≤ S := hi_le
      _ = (S / kthLargestAbs K xStar) * kthLargestAbs K xStar :=
          (div_mul_cancel₀ S hMK_pos.ne').symm
      _ ≤ LBar * kthLargestAbs K xStar := by nlinarith [hMK_pos]

private lemma quadratic_upper_bound_of_lipschitz_gradient {n : ℕ} {Lf : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hDiff : Differentiable ℝ f)
    (hLip : LipschitzWith (Real.toNNReal Lf) (gradient f)) (hLf : 0 ≤ Lf)
    (x z : EuclideanSpace ℝ (Fin n)) :
    f z ≤ f x + ⟪gradient f x, z - x⟫_ℝ + (Lf / 2) * ‖z - x‖ ^ 2 := by
  have hSmooth : Optimization.HasHolderGradOn 1 Lf f (gradient f) Set.univ :=
    ⟨zero_le_one, le_rfl, hLf, fun u _ ↦ (hDiff u).hasGradientAt.hasFDerivAt, fun u _ v _ ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal Lf hLf] using hLip.dist_le_mul v u⟩
  have hle := (hSmooth.hasHolderCurvatureOn convex_univ).apply_le (Set.mem_univ x) (Set.mem_univ z)
  have hnorm : ‖x - z‖ ^ (1 + (1 : ℝ)) = ‖z - x‖ ^ 2 := by
    rw [norm_sub_rev, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hnorm] at hle; linarith

/-- Every global minimizer $x^* \in C_K$ of an $L(f)$-smooth objective $f$ over $C_K$ is
$L$-stationary for every $L > L(f)$. -/
theorem isLStationary_of_isMinOn {n K : ℕ} {Lf L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hDiff : Differentiable ℝ f)
    (hLip : LipschitzWith (Real.toNNReal Lf) (gradient f)) (hLf : 0 < Lf) (hLLf : Lf < L)
    (hFeas : xStar ∈ sparseSet n K) (hMin : IsMinOn f (sparseSet n K) xStar) :
    IsLStationary K L f xStar := by
  have hLpos : 0 < L := lt_trans hLf hLLf
  refine ⟨hFeas, ?_⟩
  let g : EuclideanSpace ℝ (Fin n) := gradient f xStar
  let y : EuclideanSpace ℝ (Fin n) := xStar - (1 / L) • g
  change xStar ∈ sparseProj K y
  rw [mem_sparseProj_iff_sq]
  refine ⟨hFeas, fun z hz ↦ ?_⟩
  have hquad := quadratic_upper_bound_of_lipschitz_gradient hDiff hLip hLf.le xStar z
  have hf_min : f xStar ≤ f z := hMin hz
  have hstrict_L : (Lf / 2) * ‖z - xStar‖ ^ 2 ≤ (L / 2) * ‖z - xStar‖ ^ 2 := by
    nlinarith [sq_nonneg ‖z - xStar‖]
  have hstep1 : 0 ≤ ⟪g, z - xStar⟫_ℝ + (L / 2) * ‖z - xStar‖ ^ 2 := by
    change f z ≤ f xStar + ⟪g, z - xStar⟫_ℝ + (Lf / 2) * ‖z - xStar‖ ^ 2 at hquad; linarith
  have hzy_eq : z - y = (z - xStar) + (1 / L) • g := by change z - (xStar - (1 / L) • g) = _; abel
  have hsq_zy : ‖z - y‖ ^ 2 =
      ‖z - xStar‖ ^ 2 + (2 / L) * ⟪g, z - xStar⟫_ℝ + (1 / L ^ 2) * ‖g‖ ^ 2 := by
    rw [hzy_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hLpos).le,
      real_inner_smul_right, real_inner_comm (z - xStar) g]
    ring
  have hsq_xy : ‖xStar - y‖ ^ 2 = (1 / L ^ 2) * ‖g‖ ^ 2 := by
    have hxy_eq : xStar - y = (1 / L) • g := by change xStar - (xStar - (1 / L) • g) = _; abel
    rw [hxy_eq, norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hLpos).le]
    ring
  have hdiff : (L / 2) * (‖z - y‖ ^ 2 - ‖xStar - y‖ ^ 2) =
      ⟪g, z - xStar⟫_ℝ + (L / 2) * ‖z - xStar‖ ^ 2 := by
    rw [hsq_zy, hsq_xy]; field_simp [hLpos.ne']; ring
  nlinarith

/-- Concrete separation between Basic Feasibility and $L$-stationarity: on $\mathbb{R}^2$ with
$K = 1$, $x^* = (0, 1)^T$, and $f(x) = -4 x_0$ (so $\nabla f(x^*) = (-4, 0)^T$), $x^*$ is Basic
Feasible, yet fails to be $L$-stationary for every $0 < L < 4$. -/
theorem bf_not_isLStationary_example :
    let xStar : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -4 * x 0
    IsBasicFeasible 1 f xStar ∧ ∀ L : ℝ, 0 < L → L < 4 → ¬ IsLStationary 1 L f xStar := by
  intro xStar f
  let gVec : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-4, 0]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt f gVec x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : f = ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gVec) := by
      ext u; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [f, gVec]; ring
    rw [hlin]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gVec).hasFDerivAt
  have hgrad_xStar : gradient f xStar = gVec := (hgrad xStar).gradient
  have hx_l0 : xStar.l0Norm = 1 := by
    rw [← card_inactiveSet_eq_l0Norm]
    have hEq : inactiveSet xStar = {1} := by ext i; fin_cases i <;> simp [xStar]
    rw [hEq, Finset.card_singleton]
  have hFeas : xStar ∈ sparseSet 2 1 := mem_sparseSet_iff.mpr hx_l0.le
  refine ⟨?_, fun L hLpos hLlt4 hLStat ↦ ?_⟩
  · rw [isBasicFeasible_iff_forall_inactive]
    refine ⟨hFeas, fun hlt ↦ by omega, fun i hi ↦ ?_⟩
    fin_cases i
    · simp [xStar] at hi
    · simp [hgrad_xStar, gVec]
  · obtain ⟨_, hAct, _⟩ := (isLStationary_iff (by decide) (by decide) hLpos f xStar).mp hLStat
    have hbound := hAct 0 (by simp [xStar])
    have hg0 : |gradient f xStar 0| = 4 := by rw [hgrad_xStar]; norm_num [gVec]
    have hMK : kthLargestAbs 1 xStar = 1 := by
      have hσ : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ∈ sortingPerms (absVec xStar) := by
        rw [mem_sortingPerms_iff]
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | norm_num [xStar, Equiv.swap_apply_def]
      rw [kthLargestAbs_eq_abs_apply_of_mem_sortingPerms (by decide) (by decide) hσ]
      norm_num [xStar, Equiv.swap_apply_def]
    rw [hg0, hMK, mul_one] at hbound
    linarith

/-- An Iterative Hard Thresholding (IHT) sequence $(x_k)_{k \in \mathbb{N}}$ with stepsize
$\alpha$ satisfies $x_{k + 1} \in P_{C_K}(x_k - \alpha \nabla f(x_k))$ for every $k \in \mathbb{N}$.
-/
def IsIHTSequence {n : ℕ} (K : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ sparseProj K (x k - α • gradient f (x k))

/-- Definitional unfolding of `IsIHTSequence`. -/
lemma isIHTSequence_def {n : ℕ} (K : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsIHTSequence K α f x =
      ∀ k : ℕ, x (k + 1) ∈ sparseProj K (x k - α • gradient f (x k)) := by rfl

@[grind =]
lemma isIHTSequence_iff {n K : ℕ} {α : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsIHTSequence K α f x ↔
      ∀ k : ℕ, x (k + 1) ∈ sparseProj K (x k - α • gradient f (x k)) := by rfl

lemma IsIHTSequence.succ_mem_sparseSet {n K : ℕ} {α : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (h : IsIHTSequence K α f x) (k : ℕ) :
    x (k + 1) ∈ sparseSet n K :=
  (mem_sparseProj_iff.mp (isIHTSequence_iff.mp h k)).1

/-- Any fixed-point step $x_{k + 1} = x_k$ of an IHT sequence with positive stepsize $\alpha > 0$
satisfies the $(1 / \alpha)$-stationarity relation. -/
theorem isLStationary_of_isIHTSequence_fixedPoint {n K : ℕ} {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hIHT : IsIHTSequence K α f x) {k : ℕ} (hfix : x (k + 1) = x k) :
    IsLStationary K (1 / α) f (x k) := by
  have hk := isIHTSequence_iff.mp hIHT k
  rw [hfix] at hk
  have hinv : 1 / (1 / α) = α :=
    (div_eq_iff (one_div_ne_zero hα.ne')).mpr (mul_one_div_cancel hα.ne').symm
  rw [isLStationary_iff_def, hinv]
  exact ⟨(mem_sparseProj_iff.mp hk).1, hk⟩

/-- Constant sequence characterization of `IsIHTSequence`: for $\alpha > 0$, the constant
sequence $(x^*)_{k \in \mathbb{N}}$ is an IHT sequence with stepsize $\alpha$ if and only if
$x^*$ satisfies `IsLStationary K (1 / α) f xStar`. -/
theorem isIHTSequence_const_iff {n K : ℕ} {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsIHTSequence K α f (fun _ ↦ xStar) ↔ IsLStationary K (1 / α) f xStar := by
  refine ⟨fun h ↦ isLStationary_of_isIHTSequence_fixedPoint hα (k := 0) h rfl, fun h ↦ ?_⟩
  rw [isIHTSequence_iff]
  intro _
  have hinv : 1 / (1 / α) = α :=
    (div_eq_iff (one_div_ne_zero hα.ne')).mpr (mul_one_div_cancel hα.ne').symm
  rw [isLStationary_iff_def, hinv] at h
  exact h.2

end OptimalityConditions

end Papers.arxiv_2409_01413
