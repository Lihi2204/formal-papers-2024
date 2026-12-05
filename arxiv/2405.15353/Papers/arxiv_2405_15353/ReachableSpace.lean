module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
   Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, Xuding Zhu, "Sharing tea
   on a graph", arXiv:2405.15353, https://arxiv.org/abs/2405.15353v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, and Xuding Zhu,
"Sharing tea on a graph", arXiv:2405.15353 (v2), https://arxiv.org/abs/2405.15353v2.
Original paper copyright (c) 2025 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_15353/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.AmemiyaAndo
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2405_15353.Approximation

/-!
# The Space of Reachable Weight Distributions

Topological and operator-theoretic structure of the reachable weight space $\mathcal{R}(w)$ under
tea-sharing moves on simple graphs, formalizing Section 4 of J. P. Gollin, K. Hendrey, H. Huang,
T. Huynh, B. Mohar, S. Oum, N. Yang, W.-H. Yu, and X. Zhu, *Sharing tea on a graph*
(`arXiv:2405.15353v2`).

For finite graphs, each sharing move acts as a symmetric idempotent doubly stochastic matrix whose
associated continuous linear operator on `EuclideanSpace ℝ V` is the orthogonal projection onto the
subspace of vectors constant on that move, and hence a paracontraction. Combining the
finite-dimensional Amemiya--Ando theorem with hypergraph component averaging and Zorn's lemma shows
that $\mathcal{R}(w)$ is compact for every finite graph, guaranteeing the attainment of continuous
suprema, $(w, v)$-optimal move sequences, and optimal subset weights. On the countable star
$K_{1, \aleph_0}$, strictly positive geometric leaf weights admit no optimal finite sequence and
have non-compact reachable sets.

All declarations live in `namespace Papers.arxiv_2405_15353

open SimpleGraph`.

## Main declarations

- **Sharing matrices and reachable operator monoid**:
  - `sharingMatrix`: the symmetric averaging matrix $A_T$ of a vertex subset $T$,
    together with `isSymm_sharingMatrix`, `sharingMatrix_mul_self`,
    `sharingMatrix_mem_doublyStochastic`, and `sharingMatrix_mulVec`.
  - `movesMatrix`, `reachableMatrices`: matrix products
    $A_{T_\ell} \cdots A_{T_1}$ and the countable set $\mathcal{R}$ of reachable doubly stochastic
    matrices, with `reachableMatrices_countable`,
    `reachableMatrices_subset_doublyStochastic`,
    `shareReachableSet_eq_image_reachableMatrices`, and
    `exists_countable_doublyStochastic_shareReachableSet`.
- **Euclidean paracontractivity and Amemiya--Ando convergence**:
  - `constOnSubmodule`: the submodule of `EuclideanSpace ℝ V` constant on $T$, with
    `toEuclideanCLM_sharingMatrix_eq_starProjection`.
  - `isParacontraction_toEuclideanCLM_of_mem_reachableMatrices`,
    `norm_toEuclideanCLM_le_of_mem_reachableMatrices`,
    `norm_toEuclideanCLM_eq_iff_of_mem_reachableMatrices`,
    `norm_toLp_mulVec_le_of_mem_reachableMatrices`,
    `norm_toLp_mulVec_eq_iff_of_mem_reachableMatrices`: strict Euclidean $L^2$ norm
    decay of reachable matrices outside their fixed subspaces.
  - `tendsto_leftProd_toEuclideanCLM_sharingMatrix`,
    `tendsto_leftProd_toEuclideanCLM_sharingMatrix_apply`: operator-norm and strong
    convergence of recurrent infinite products of sharing matrices.
  - `exists_tendsto_and_isShareReachable_of_chain`: every reachable chain
    $(w_i)_{i \in \mathbb{N}}$ on a finite graph converges to a limit reachable from $w_0$.
- **Compactness and attainment on finite graphs**:
  - `IsShareReachable.antisymm`: antisymmetry of share-reachability on finite graphs.
  - `isCompact_shareReachableSet`: compactness of $\mathcal{R}(w)$ on finite graphs.
  - `exists_mem_shareReachableSet_eq_sSup_of_continuous`,
    `exists_isOptimalSeq`,
    `exists_mem_shareReachableSet_setWeightReal_eq_sSup`: attainment of continuous
    suprema, $(w, v)$-optimal sequences, and subset-weight suprema on finite graphs.
- **Infinite star counterexamples**:
  - `infiniteStarWeight`, `infiniteStarWeightShift`: geometric leaf weight
    distributions on the countable star `starGraph (none : Option ℕ)`.
  - `not_exists_isOptimalSeq_starGraph_option_nat`,
    `not_exists_isOptimalSeq_infiniteStarWeight`,
    `not_exists_isOptimalSeq_infiniteStarWeightShift`,
    `not_isCompact_shareReachableSet_infiniteStarWeight`,
    `not_isCompact_shareReachableSet_infiniteStarWeightShift`: non-existence of optimal
    sequences and failure of compactness of $\mathcal{R}(w)$ on $K_{1, \aleph_0}$.

## Source correspondence

- `arXivVersion2.tex`, §4 (`\label{sec:reachable}`,
  `lines 636–915`):
  - `\label{fig:matrix}`, `\label{lem:matrices}` (`lines 642–668`):
    `sharingMatrix`, `movesMatrix`, `reachableMatrices`,
    `reachableMatrices_countable`,
    `reachableMatrices_subset_doublyStochastic`,
    `shareReachableSet_eq_image_reachableMatrices`,
    `exists_countable_doublyStochastic_shareReachableSet`.
  - `\label{obs:normdecreasing}` (`lines 670–679`):
    `constOnSubmodule`,
    `toEuclideanCLM_sharingMatrix_eq_starProjection`,
    `isParacontraction_toEuclideanCLM_of_mem_reachableMatrices`,
    `norm_toEuclideanCLM_le_of_mem_reachableMatrices`,
    `norm_toEuclideanCLM_eq_iff_of_mem_reachableMatrices`,
    `norm_toLp_mulVec_le_of_mem_reachableMatrices`,
    `norm_toLp_mulVec_eq_iff_of_mem_reachableMatrices`.
  - `\label{lem:aa}` (`lines 683–685`):
    `tendsto_leftProd_toEuclideanCLM_sharingMatrix`,
    `tendsto_leftProd_toEuclideanCLM_sharingMatrix_apply`.
  - `\label{converge}` (`lines 686–701`):
    `exists_tendsto_and_isShareReachable_of_chain`.
  - `\label{thm:compactness}` (`lines 792–853`):
    `IsShareReachable.antisymm`, `isCompact_shareReachableSet`.
  - `\label{cor:supremum}` (`lines 857–861`):
    `exists_isMaxOn_shareReachableSet_of_continuous`,
    `exists_mem_shareReachableSet_eq_sSup_of_continuous`.
  - `\label{cor:wvoptimal}` (`lines 869–877`):
    `exists_isOptimalSeq`.
  - Subset-weight corollary (`lines 881–888`):
    `exists_mem_shareReachableSet_setWeightReal_eq_sSup`.
  - `\label{prop:infinitestar}` and non-compactness remark (`lines 893–915`):
    `infiniteStarWeight`, `infiniteStarWeightShift`,
    `not_exists_isOptimalSeq_starGraph_option_nat`,
    `not_exists_isOptimalSeq_infiniteStarWeight`,
    `not_exists_isOptimalSeq_infiniteStarWeightShift`,
    `not_isCompact_shareReachableSet_infiniteStarWeight`,
    `not_isCompact_shareReachableSet_infiniteStarWeightShift`.

## Formalization Notes

- In `\label{prop:infinitestar}` (`lines 895, 900`), the paper uses the positive-integer convention
  $\mathbb{N} = \{1, 2, \dots\}$ so that $w(v_i) = 2^{-i}$ sums to $w(G) = 1$. Under Lean's
  zero-indexed `ℕ = {0, 1, 2, ...}`, we provide both the unshifted geometric distribution
  `infiniteStarWeight` (`some i ↦ 2⁻ⁱ`, total weight `2`) and the shifted distribution
  `infiniteStarWeightShift` (`some i ↦ 2⁻⁽ⁱ⁺¹⁾`, total weight `1`), deriving both from
  the general theorem `not_exists_isOptimalSeq_starGraph_option_nat` valid for any
  strictly positive leaf weights with zero center weight.
-/

@[expose] public section

open Filter Metric Set Topology WithLp PaperLib
open scoped NNReal ENNReal Matrix InnerProductSpace

namespace Papers.arxiv_2405_15353

open SimpleGraph

/-! ### 1. Sharing Matrices and Reachable Doubly Stochastic Matrices -/

section SharingMatrix

variable {V : Type*}

/-- The symmetric matrix $A_T \in \mathbb{R}^{V \times V}$ associated with averaging on a subset
`T : Set V`: when `T` is finite, $A_T(x, y) = 1 / |T|$ for $x, y \in T$, $A_T(x, x) = 1$ for
$x \notin T$, and $A_T(x, y) = 0$ otherwise; when `T` is infinite, $A_T$ is the identity matrix. -/
noncomputable def sharingMatrix (T : Set V) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun x y ↦
    if T.Finite then
      if x ∈ T ∧ y ∈ T then (1 : ℝ) / (T.ncard : ℝ)
      else if x = y then 1 else 0
    else if x = y then 1 else 0

lemma sharingMatrix_def (T : Set V) [Decidable T.Finite] [∀ v, Decidable (v ∈ T)]
    [DecidableEq V] :
    sharingMatrix T = Matrix.of fun x y ↦
      if T.Finite then
        if x ∈ T ∧ y ∈ T then (1 : ℝ) / (T.ncard : ℝ)
        else if x = y then 1 else 0
      else if x = y then 1 else 0 := by
  unfold sharingMatrix
  congr!

lemma sharingMatrix_apply_of_mem {T : Set V} (hT : T.Finite) {x y : V} (hx : x ∈ T) (hy : y ∈ T) :
    sharingMatrix T x y = (1 : ℝ) / (T.ncard : ℝ) := by
  unfold sharingMatrix
  simp [hT, hx, hy]

@[simp, grind =]
lemma sharingMatrix_apply_diag_of_notMem {T : Set V} {x : V} (hx : x ∉ T) :
    sharingMatrix T x x = 1 := by
  unfold sharingMatrix
  split_ifs <;> simp_all

lemma sharingMatrix_apply_of_ne_of_not_and {T : Set V} {x y : V} (hxy : x ≠ y)
    (h : ¬ (x ∈ T ∧ y ∈ T)) : sharingMatrix T x y = 0 := by
  unfold sharingMatrix
  split_ifs <;> simp_all

lemma sharingMatrix_apply_of_ne_of_notMem_left {T : Set V} {x y : V} (hxy : x ≠ y) (hx : x ∉ T) :
    sharingMatrix T x y = 0 :=
  sharingMatrix_apply_of_ne_of_not_and hxy fun h ↦ hx h.1

lemma sharingMatrix_apply_of_ne_of_notMem_right {T : Set V} {x y : V} (hxy : x ≠ y) (hy : y ∉ T) :
    sharingMatrix T x y = 0 :=
  sharingMatrix_apply_of_ne_of_not_and hxy fun h ↦ hy h.2

lemma sharingMatrix_entry_nonneg (T : Set V) (x y : V) : 0 ≤ sharingMatrix T x y := by
  unfold sharingMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> positivity

/-- Every sharing matrix `sharingMatrix T` is symmetric. -/
theorem isSymm_sharingMatrix (T : Set V) : (sharingMatrix T).IsSymm := by
  ext x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · by_cases hT : T.Finite
    · by_cases h : x ∈ T ∧ y ∈ T
      · rw [Matrix.transpose_apply, sharingMatrix_apply_of_mem hT h.2 h.1,
          sharingMatrix_apply_of_mem hT h.1 h.2]
      · have h' : ¬ (y ∈ T ∧ x ∈ T) := fun ⟨hy, hx⟩ ↦ h ⟨hx, hy⟩
        rw [Matrix.transpose_apply, sharingMatrix_apply_of_ne_of_not_and hxy.symm h',
          sharingMatrix_apply_of_ne_of_not_and hxy h]
    · unfold sharingMatrix
      simp [Matrix.transpose_apply, hT, hxy, hxy.symm]

@[simp]
lemma sharingMatrix_transpose (T : Set V) : (sharingMatrix T)ᵀ = sharingMatrix T :=
  isSymm_sharingMatrix T

@[simp]
lemma sharingMatrix_empty [DecidableEq V] : sharingMatrix (∅ : Set V) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [sharingMatrix_apply_of_ne_of_notMem_left hxy (Set.notMem_empty x),
      Matrix.one_apply_ne hxy]

@[simp]
lemma sharingMatrix_singleton [DecidableEq V] (z : V) : sharingMatrix ({z} : Set V) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = z
    · subst hx
      rw [sharingMatrix_apply_of_mem (Set.finite_singleton x) rfl rfl]
      simp
    · rw [sharingMatrix_apply_diag_of_notMem (by simpa using hx), Matrix.one_apply_eq]
  · rw [sharingMatrix_apply_of_ne_of_not_and hxy, Matrix.one_apply_ne hxy]
    rintro ⟨rfl, rfl⟩
    exact hxy rfl

end SharingMatrix

section SharingMatrixFintype

variable {V : Type*} [Fintype V]

/-- Applying `sharingMatrix T` to a vector `c : V → ℝ` coincides with `shareOnReal T c`. -/
@[simp, grind =]
theorem sharingMatrix_mulVec (T : Set V) (c : V → ℝ) :
    sharingMatrix T *ᵥ c = shareOnReal T c := by
  classical
  have hT : T.Finite := Set.toFinite T
  ext x
  rw [Matrix.mulVec, dotProduct]
  by_cases hx : x ∈ T
  · rw [shareOnReal_apply_of_mem hT c hx]
    have hsplit : ∑ y : V, sharingMatrix T x y * c y =
        ∑ y ∈ hT.toFinset, sharingMatrix T x y * c y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
      have hyT : y ∉ T := fun h ↦ hy (hT.mem_toFinset.mpr h)
      have hne : x ≠ y := fun h ↦ hyT (h ▸ hx)
      rw [sharingMatrix_apply_of_ne_of_notMem_right hne hyT, zero_mul]
    rw [hsplit]
    have hcongr : ∀ y ∈ hT.toFinset,
        sharingMatrix T x y * c y = ((1 : ℝ) / (hT.toFinset.card : ℝ)) * c y := fun y hy ↦ by
      rw [sharingMatrix_apply_of_mem hT hx (hT.mem_toFinset.mp hy),
        Set.ncard_eq_toFinset_card T hT]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, one_div, inv_mul_eq_div]
  · rw [shareOnReal_apply_of_notMem c hx, Finset.sum_eq_single x]
    · rw [sharingMatrix_apply_diag_of_notMem hx, one_mul]
    · intro y _ hyx
      rw [sharingMatrix_apply_of_ne_of_notMem_left hyx.symm hx, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ x))

/-- Every sharing matrix is idempotent: `sharingMatrix T * sharingMatrix T = sharingMatrix T`. -/
@[simp]
theorem sharingMatrix_mul_self (T : Set V) :
    sharingMatrix T * sharingMatrix T = sharingMatrix T := by
  classical
  ext x y
  have hvec := congr_fun
    (calc (sharingMatrix T * sharingMatrix T) *ᵥ Pi.single y (1 : ℝ)
        = sharingMatrix T *ᵥ (sharingMatrix T *ᵥ Pi.single y 1) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = sharingMatrix T *ᵥ Pi.single y 1 := by
          rw [sharingMatrix_mulVec, sharingMatrix_mulVec, shareOnReal_idem]) x
  simpa [Matrix.mulVec_single_one] using hvec

end SharingMatrixFintype

section DoublyStochasticAndMovesMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every sharing matrix `sharingMatrix T` is doubly stochastic. -/
theorem sharingMatrix_mem_doublyStochastic (T : Set V) :
    sharingMatrix T ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic]
  have hone : sharingMatrix T *ᵥ (1 : V → ℝ) = 1 := by
    change sharingMatrix T *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)
    rw [sharingMatrix_mulVec, shareOnReal_const]
  refine ⟨sharingMatrix_entry_nonneg T, hone, ?_⟩
  ext y
  calc (1 ᵥ* sharingMatrix T) y
      = ∑ x : V, 1 * sharingMatrix T x y := rfl
    _ = ∑ x : V, sharingMatrix T y x * 1 := Finset.sum_congr rfl fun x _ ↦ by
        rw [one_mul, mul_one, (isSymm_sharingMatrix T).apply x y]
    _ = (sharingMatrix T *ᵥ 1) y := rfl
    _ = 1 := congr_fun hone y

/-- Product matrix $A_{T_\ell} \cdots A_{T_1}$ associated with a finite list
`ms = [T₁, ..., T_ℓ]` of sharing moves on `G`. -/
noncomputable def movesMatrix (G : SimpleGraph V) (ms : List (SharingMove G)) : Matrix V V ℝ :=
  ms.foldl (fun M T ↦ sharingMatrix T.1 * M) 1

lemma movesMatrix_def (G : SimpleGraph V) (ms : List (SharingMove G)) :
    movesMatrix G ms = ms.foldl (fun M T ↦ sharingMatrix T.1 * M) 1 := rfl

private lemma foldl_sharingMatrix_mul (G : SimpleGraph V) (ms : List (SharingMove G))
    (M : Matrix V V ℝ) :
    ms.foldl (fun N (T : SharingMove G) ↦ sharingMatrix T.1 * N) M = movesMatrix G ms * M := by
  induction ms generalizing M with
  | nil => simp [movesMatrix]
  | cons T ms ih =>
    simp only [movesMatrix, List.foldl_cons]
    rw [ih (sharingMatrix T.1 * M), ih (sharingMatrix T.1 * 1), mul_one, mul_assoc]

@[simp, grind =]
lemma movesMatrix_nil (G : SimpleGraph V) : movesMatrix G [] = 1 := rfl

@[simp, grind =]
lemma movesMatrix_cons (G : SimpleGraph V) (T : SharingMove G) (ms : List (SharingMove G)) :
    movesMatrix G (T :: ms) = movesMatrix G ms * sharingMatrix T.1 := by
  rw [movesMatrix, List.foldl_cons, mul_one, foldl_sharingMatrix_mul]

lemma movesMatrix_singleton (G : SimpleGraph V) (T : SharingMove G) :
    movesMatrix G [T] = sharingMatrix T.1 := by
  simp

@[simp]
lemma movesMatrix_append (G : SimpleGraph V) (ms₁ ms₂ : List (SharingMove G)) :
    movesMatrix G (ms₁ ++ ms₂) = movesMatrix G ms₂ * movesMatrix G ms₁ := by
  induction ms₁ with
  | nil => simp
  | cons T ms₁ ih => rw [List.cons_append, movesMatrix_cons, ih, movesMatrix_cons, mul_assoc]

/-- Left-multiplying `c : V → ℝ` by `movesMatrix G ms` coincides with `applyMovesReal G ms c`. -/
@[simp, grind =]
theorem movesMatrix_mulVec (G : SimpleGraph V) (ms : List (SharingMove G)) (c : V → ℝ) :
    movesMatrix G ms *ᵥ c = applyMovesReal G ms c := by
  induction ms generalizing c with
  | nil => simp
  | cons T ms ih =>
    rw [movesMatrix_cons, applyMovesReal_cons, ← Matrix.mulVec_mulVec, sharingMatrix_mulVec, ih]

/-- Coercion of `applyMoves G ms w` to `V → ℝ` equals `movesMatrix G ms *ᵥ (w ·)`. -/
theorem coe_applyMoves_eq_movesMatrix_mulVec (G : SimpleGraph V) (ms : List (SharingMove G))
    (w : V → ℝ≥0) :
    (fun v ↦ (applyMoves G ms w v : ℝ)) = movesMatrix G ms *ᵥ fun v ↦ (w v : ℝ) := by
  rw [movesMatrix_mulVec]
  ext v
  exact coe_applyMoves_apply G ms w v

/-- Every product matrix `movesMatrix G ms` of sharing moves is doubly stochastic. -/
theorem movesMatrix_mem_doublyStochastic (G : SimpleGraph V) (ms : List (SharingMove G)) :
    movesMatrix G ms ∈ doublyStochastic ℝ V := by
  induction ms with
  | nil => exact (doublyStochastic ℝ V).one_mem
  | cons T ms ih =>
    rw [movesMatrix_cons]
    exact (doublyStochastic ℝ V).mul_mem ih (sharingMatrix_mem_doublyStochastic T.1)

/-- The set $\mathcal{R}$ of all product matrices `movesMatrix G ms` over finite sequences `ms` of
sharing moves on `G`. -/
noncomputable def reachableMatrices (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  Set.range (movesMatrix G)

lemma reachableMatrices_def (G : SimpleGraph V) :
    reachableMatrices G = Set.range (movesMatrix G) := rfl

@[simp, grind =]
lemma mem_reachableMatrices_iff {G : SimpleGraph V} {A : Matrix V V ℝ} :
    A ∈ reachableMatrices G ↔ ∃ ms : List (SharingMove G), movesMatrix G ms = A := Iff.rfl

lemma one_mem_reachableMatrices (G : SimpleGraph V) : (1 : Matrix V V ℝ) ∈ reachableMatrices G :=
  ⟨[], movesMatrix_nil G⟩

lemma reachableMatrices_nonempty (G : SimpleGraph V) : (reachableMatrices G).Nonempty :=
  ⟨1, one_mem_reachableMatrices G⟩

lemma mul_mem_reachableMatrices {G : SimpleGraph V} {A B : Matrix V V ℝ}
    (hA : A ∈ reachableMatrices G) (hB : B ∈ reachableMatrices G) :
    A * B ∈ reachableMatrices G := by
  rcases hA with ⟨msA, rfl⟩
  rcases hB with ⟨msB, rfl⟩
  exact ⟨msB ++ msA, movesMatrix_append G msB msA⟩

/-- On a finite graph `G`, the set `reachableMatrices G` is countable. -/
theorem reachableMatrices_countable (G : SimpleGraph V) : (reachableMatrices G).Countable :=
  Set.countable_range (movesMatrix G)

/-- Every matrix in `reachableMatrices G` is doubly stochastic. -/
theorem reachableMatrices_subset_doublyStochastic (G : SimpleGraph V) :
    reachableMatrices G ⊆ (doublyStochastic ℝ V : Set (Matrix V V ℝ)) := by
  rintro _ ⟨ms, rfl⟩
  exact movesMatrix_mem_doublyStochastic G ms

/-- A weight distribution `u : V → ℝ≥0` belongs to `shareReachableSet G w` if and only if its real
coercion equals `A *ᵥ (w ·)` for some `A ∈ reachableMatrices G`. -/
theorem mem_shareReachableSet_iff_exists_reachableMatrices (G : SimpleGraph V) (w u : V → ℝ≥0) :
    u ∈ shareReachableSet G w ↔
      ∃ A ∈ reachableMatrices G, (fun v ↦ (u v : ℝ)) = A *ᵥ fun v ↦ (w v : ℝ) := by
  rw [mem_shareReachableSet_iff, isShareReachable_def]
  constructor
  · rintro ⟨ms, rfl⟩
    exact ⟨movesMatrix G ms, ⟨ms, rfl⟩, coe_applyMoves_eq_movesMatrix_mulVec G ms w⟩
  · rintro ⟨_, ⟨ms, rfl⟩, heq⟩
    refine ⟨ms, ?_⟩
    ext v
    exact congr_fun ((coe_applyMoves_eq_movesMatrix_mulVec G ms w).trans heq.symm) v

/-- On a finite graph `G`, the image of `shareReachableSet G w` in `V → ℝ` equals the orbit of `w`
under left-multiplication by `reachableMatrices G`. -/
theorem shareReachableSet_eq_image_reachableMatrices (G : SimpleGraph V) (w : V → ℝ≥0) :
    (fun (u : V → ℝ≥0) v ↦ (u v : ℝ)) '' shareReachableSet G w =
      (fun A : Matrix V V ℝ ↦ A *ᵥ fun v ↦ (w v : ℝ)) '' reachableMatrices G := by
  ext c
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨A, hA, heq⟩ := (mem_shareReachableSet_iff_exists_reachableMatrices G w u).mp hu
    exact ⟨A, hA, heq.symm⟩
  · rintro ⟨A, ⟨ms, rfl⟩, rfl⟩
    exact ⟨applyMoves G ms w, ⟨ms, rfl⟩, coe_applyMoves_eq_movesMatrix_mulVec G ms w⟩

/-- For every finite graph `G`, there exists a countable set `R` of doubly stochastic `V × V`
matrices such that for every weight distribution `w`, the reachable set `shareReachableSet G w`
consists precisely of the distributions `A *ᵥ w` for `A ∈ R`. -/
theorem exists_countable_doublyStochastic_shareReachableSet (G : SimpleGraph V) :
    ∃ R : Set (Matrix V V ℝ),
      R.Countable ∧ R ⊆ (doublyStochastic ℝ V : Set (Matrix V V ℝ)) ∧
        ∀ w : V → ℝ≥0,
          (fun (u : V → ℝ≥0) v ↦ (u v : ℝ)) '' shareReachableSet G w =
            (fun A : Matrix V V ℝ ↦ A *ᵥ fun v ↦ (w v : ℝ)) '' R :=
  ⟨reachableMatrices G, reachableMatrices_countable G,
    reachableMatrices_subset_doublyStochastic G, shareReachableSet_eq_image_reachableMatrices G⟩

end DoublyStochasticAndMovesMatrix

/-! ### 2. Euclidean Paracontractivity and Amemiya--Ando Convergence -/

section EuclideanParacontraction

variable {V : Type*}

/-- The submodule of `EuclideanSpace ℝ V` consisting of vectors constant on `T : Set V`. -/
def constOnSubmodule (T : Set V) : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := { x | ∀ u ∈ T, ∀ v ∈ T, x u = x v }
  add_mem' ha hb u hu v hv := by simp [ha u hu v hv, hb u hu v hv]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c _ hx u hu v hv := by simp [hx u hu v hv]

lemma constOnSubmodule_def (T : Set V) :
    (constOnSubmodule T : Set (EuclideanSpace ℝ V)) =
      { x | ∀ u ∈ T, ∀ v ∈ T, x u = x v } := rfl

@[simp, grind =]
lemma mem_constOnSubmodule_iff {T : Set V} {x : EuclideanSpace ℝ V} :
    x ∈ constOnSubmodule T ↔ ∀ u ∈ T, ∀ v ∈ T, x u = x v := Iff.rfl

variable [Fintype V] [DecidableEq V]

/-- As a continuous linear endomorphism of `EuclideanSpace ℝ V`, `sharingMatrix T` is the
orthogonal projection onto `constOnSubmodule T`. -/
theorem toEuclideanCLM_sharingMatrix_eq_starProjection (T : Set V) :
    Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix T) =
      (constOnSubmodule T).starProjection := by
  ext1 x
  symm
  have hT : T.Finite := Set.toFinite T
  let y : EuclideanSpace ℝ V := Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix T) x
  have hy_apply : ∀ v : V, y v = shareOnReal T x.ofLp v := fun v ↦ by
    have h1 : y.ofLp = sharingMatrix T *ᵥ x.ofLp := Matrix.ofLp_toEuclideanCLM (sharingMatrix T) x
    exact congr_fun (h1.trans (sharingMatrix_mulVec T x.ofLp)) v
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [mem_constOnSubmodule_iff]
    intro u hu v hv
    rw [hy_apply u, hy_apply v, shareOnReal_apply_of_mem hT _ hu, shareOnReal_apply_of_mem hT _ hv]
  · intro z hz
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    let F : Finset V := hT.toFinset
    have hsplit : ∑ v : V, z v * (x v - y v) = ∑ v ∈ F, z v * (x v - y v) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvF ↦ ?_
      have hvT : v ∉ T := fun h ↦ hvF (hT.mem_toFinset.mpr h)
      rw [hy_apply v, shareOnReal_apply_of_notMem _ hvT, sub_self, mul_zero]
    rw [hsplit]
    rcases F.eq_empty_or_nonempty with hF_empty | ⟨v₀, hv₀F⟩
    · simp [hF_empty]
    · have hv₀T : v₀ ∈ T := hT.mem_toFinset.mp hv₀F
      have hconst : ∀ v ∈ F, z v * (x v - y v) = z v₀ * (x v - y v) := fun v hvF ↦ by
        rw [mem_constOnSubmodule_iff.mp hz v (hT.mem_toFinset.mp hvF) v₀ hv₀T]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hsum_y : ∑ v ∈ F, y v = ∑ v ∈ F, x v := by
        have hy_mem : ∀ v ∈ F, y v = (∑ u ∈ F, x u) / (F.card : ℝ) := fun v hvF ↦ by
          rw [hy_apply v, shareOnReal_apply_of_mem hT _ (hT.mem_toFinset.mp hvF)]
        rw [Finset.sum_congr rfl hy_mem, Finset.sum_const, nsmul_eq_mul]
        have hcard : (F.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨v₀, hv₀F⟩).ne'
        exact mul_div_cancel₀ _ hcard
      rw [hsum_y, sub_self, mul_zero]

@[simp, grind =]
lemma fixedSubmodule_toEuclideanCLM_sharingMatrix (T : Set V) :
    (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix T)).fixedSubmodule =
      constOnSubmodule T := by
  rw [toEuclideanCLM_sharingMatrix_eq_starProjection, Submodule.fixedSubmodule_starProjection]

/-- The Euclidean operator of `sharingMatrix T` is symmetric with respect to the inner product. -/
theorem inner_toEuclideanCLM_sharingMatrix_symm (T : Set V) (x y : EuclideanSpace ℝ V) :
    ⟪Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix T) x, y⟫_ℝ =
      ⟪x, Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix T) y⟫_ℝ := by
  rw [toEuclideanCLM_sharingMatrix_eq_starProjection]
  exact (constOnSubmodule T).inner_starProjection_symm x y

/-- The Euclidean operator of `sharingMatrix T` is a paracontraction on `EuclideanSpace ℝ V`. -/
theorem isParacontraction_toEuclideanCLM_sharingMatrix (T : Set V) :
    (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix T)).IsParacontraction := by
  rw [toEuclideanCLM_sharingMatrix_eq_starProjection]
  exact (constOnSubmodule T).isParacontraction_starProjection

/-- For every finite sequence `ms` of sharing moves on `G`, the Euclidean operator of
`movesMatrix G ms` is a paracontraction on `EuclideanSpace ℝ V`. -/
theorem isParacontraction_toEuclideanCLM_movesMatrix (G : SimpleGraph V)
    (ms : List (SharingMove G)) :
    (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (movesMatrix G ms)).IsParacontraction := by
  induction ms with
  | nil =>
    rw [movesMatrix_nil, map_one]
    exact ContinuousLinearMap.isParacontraction_id
  | cons T ms ih =>
    rw [movesMatrix_cons, map_mul]
    exact ih.comp (isParacontraction_toEuclideanCLM_sharingMatrix T.1)

/-- Every matrix `A ∈ reachableMatrices G` defines a paracontraction on `EuclideanSpace ℝ V`. -/
theorem isParacontraction_toEuclideanCLM_of_mem_reachableMatrices {G : SimpleGraph V}
    {A : Matrix V V ℝ} (hA : A ∈ reachableMatrices G) :
    (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A).IsParacontraction := by
  rcases hA with ⟨ms, rfl⟩
  exact isParacontraction_toEuclideanCLM_movesMatrix G ms

/-- Every matrix `A ∈ reachableMatrices G` is nonexpansive in the Euclidean $L^2$ norm on
`EuclideanSpace ℝ V`. -/
theorem norm_toEuclideanCLM_le_of_mem_reachableMatrices {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ reachableMatrices G) (x : EuclideanSpace ℝ V) :
    ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A x‖ ≤ ‖x‖ :=
  (isParacontraction_toEuclideanCLM_of_mem_reachableMatrices hA).norm_apply_le x

/-- For `A ∈ reachableMatrices G` and `x : EuclideanSpace ℝ V`, equality
`‖Matrix.toEuclideanCLM A x‖ = ‖x‖` holds if and only if `Matrix.toEuclideanCLM A x = x`. -/
theorem norm_toEuclideanCLM_eq_iff_of_mem_reachableMatrices {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ reachableMatrices G) (x : EuclideanSpace ℝ V) :
    ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A x‖ = ‖x‖ ↔
      Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) A x = x :=
  (isParacontraction_toEuclideanCLM_of_mem_reachableMatrices hA).norm_apply_eq_iff x

/-- Coordinate form of Euclidean $L^2$ nonexpansiveness: for all `A ∈ reachableMatrices G` and
`c : V → ℝ`, `‖toLp 2 (A *ᵥ c)‖ ≤ ‖toLp 2 c‖`. -/
theorem norm_toLp_mulVec_le_of_mem_reachableMatrices {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ reachableMatrices G) (c : V → ℝ) :
    ‖toLp 2 (A *ᵥ c)‖ ≤ ‖toLp 2 c‖ := by
  rw [← Matrix.toEuclideanCLM_toLp]
  exact norm_toEuclideanCLM_le_of_mem_reachableMatrices hA (toLp 2 c)

/-- Coordinate form of Euclidean $L^2$ strict norm decay: for all `A ∈ reachableMatrices G` and
`c : V → ℝ`, `‖toLp 2 (A *ᵥ c)‖ = ‖toLp 2 c‖` holds if and only if `A *ᵥ c = c`. -/
theorem norm_toLp_mulVec_eq_iff_of_mem_reachableMatrices {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ reachableMatrices G) (c : V → ℝ) :
    ‖toLp 2 (A *ᵥ c)‖ = ‖toLp 2 c‖ ↔ A *ᵥ c = c := by
  rw [← Matrix.toEuclideanCLM_toLp,
    norm_toEuclideanCLM_eq_iff_of_mem_reachableMatrices hA (toLp 2 c), Matrix.toEuclideanCLM_toLp]
  exact ⟨congr_arg ofLp, congr_arg (toLp 2)⟩

/-- Left-accumulated operator product of `(Matrix.toEuclideanCLM (sharingMatrix (T k).1))` over the
first `n` moves equals `Matrix.toEuclideanCLM (movesMatrix G (List.ofFn ...))`. -/
theorem toEuclideanCLM_movesMatrix_ofFn (G : SimpleGraph V) (T : ℕ → SharingMove G) (n : ℕ) :
    Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (movesMatrix G (List.ofFn fun i : Fin n ↦ T i)) =
      ContinuousLinearMap.leftProd
        (fun k ↦ Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix (T k).1)) n := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, movesMatrix_nil, map_one, ContinuousLinearMap.leftProd_zero]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, movesMatrix_append, movesMatrix_singleton, map_mul,
      ContinuousLinearMap.leftProd_succ]
    have hcast : (fun i : Fin n ↦ T i.castSucc) = fun i : Fin n ↦ T i := rfl
    rw [hcast, ih]
    rfl

/-- **Amemiya--Ando Convergence for Sharing Moves (Operator-Norm Form)**: if `T : ℕ → SharingMove G`
is an infinite sequence of sharing moves on a finite graph `G` in which every `T k` appears
infinitely often, then the left-accumulated operator products $A_{T_{n-1}} \cdots A_{T_0}$ converge
in operator norm on `EuclideanSpace ℝ V` to the orthogonal projection onto
`⨅ k, (Matrix.toEuclideanCLM (sharingMatrix (T k).1)).fixedSubmodule`. -/
theorem tendsto_leftProd_toEuclideanCLM_sharingMatrix {G : SimpleGraph V} {T : ℕ → SharingMove G}
    (hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, T n = T k) :
    Tendsto (ContinuousLinearMap.leftProd fun n ↦
        Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix (T n).1))
      atTop
      (𝓝 (⨅ k : ℕ, (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ)
        (sharingMatrix (T k).1)).fixedSubmodule).starProjection) :=
  ContinuousLinearMap.tendsto_leftProd_starProjection
    (fun n ↦ isParacontraction_toEuclideanCLM_sharingMatrix (T n).1)
    (fun n ↦ inner_toEuclideanCLM_sharingMatrix_symm (T n).1)
    ((Set.finite_range fun M : SharingMove G ↦
      Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix M.1)).subset <| by
        rintro _ ⟨n, rfl⟩; exact ⟨T n, rfl⟩)
    (fun k ↦ (hfreq k).mono fun _ hn ↦
      congr_arg (fun M : SharingMove G ↦
        Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix M.1)) hn)

/-- **Amemiya--Ando Convergence for Sharing Moves (Pointwise Form)**: under the hypotheses of
`tendsto_leftProd_toEuclideanCLM_sharingMatrix`, for every `x : EuclideanSpace ℝ V` the sequence
`leftProd (fun n ↦ Matrix.toEuclideanCLM (sharingMatrix (T n).1)) n x` converges to the orthogonal
projection of `x` onto the common fixed-point subspace. -/
theorem tendsto_leftProd_toEuclideanCLM_sharingMatrix_apply {G : SimpleGraph V}
    {T : ℕ → SharingMove G} (hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, T n = T k)
    (x : EuclideanSpace ℝ V) :
    Tendsto (fun n ↦ ContinuousLinearMap.leftProd
        (fun m ↦ Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix (T m).1)) n x) atTop
      (𝓝 ((⨅ k : ℕ, (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ)
        (sharingMatrix (T k).1)).fixedSubmodule).starProjection x)) :=
  ContinuousLinearMap.tendsto_iff_forall_apply_tendsto.mp
    (tendsto_leftProd_toEuclideanCLM_sharingMatrix hfreq) x

end EuclideanParacontraction

/-! ### 3. Convergence of Reachable Chains on Finite Graphs -/

section ChainConvergence

variable {V : Type*}

private lemma applyMoves_apply_eq_shareOn_of_pairwise_disjoint {G : SimpleGraph V}
    {L : List (SharingMove G)} (hpair : L.Pairwise fun M₁ M₂ ↦ Disjoint M₁.1 M₂.1)
    {M : SharingMove G} (hM : M ∈ L) (u : V → ℝ≥0) {x : V} (hx : x ∈ M.1) :
    applyMoves G L u x = shareOn M.1 u x := by
  induction L generalizing u with
  | nil => cases hM
  | cons M₀ rest ih =>
    obtain ⟨hdisj, hrest⟩ := List.pairwise_cons.mp hpair
    rcases List.mem_cons.mp hM with rfl | hM'
    · rw [applyMoves_cons, applyMoves_apply_of_forall_notMem]
      intro M' hM' hx'
      exact Set.disjoint_left.mp (hdisj M' hM') hx hx'
    · rw [applyMoves_cons, ih hrest hM' (shareOn M₀.1 u),
        shareOn_apply_of_mem M.finite _ hx, shareOn_apply_of_mem M.finite u hx]
      congr 1
      refine Finset.sum_congr rfl fun y hy ↦ shareOn_apply_of_notMem u fun hy₀ ↦ ?_
      exact Set.disjoint_left.mp (hdisj M hM') hy₀ (M.finite.mem_toFinset.mp hy)

private lemma singleStep_traj_eq_applyMoves {G : SimpleGraph V} (T : ℕ → SharingMove G)
    (u : ℕ → V → ℝ≥0) (hu_step : ∀ n : ℕ, u (n + 1) = shareOn (T n).1 (u n))
    (L : List (SharingMove G)) (k : ℕ) (v : V → ℝ≥0) (huk : u k = v)
    (hT : ∀ j : Fin L.length, T (k + j) = L[j]) :
    u (k + L.length) = applyMoves G L v := by
  induction L generalizing k v with
  | nil => simpa using huk
  | cons M rest ih =>
    have h0 : T k = M := by simpa using hT ⟨0, Nat.succ_pos _⟩
    have huk1 : u (k + 1) = shareOn M.1 v := by rw [hu_step k, h0, huk]
    have hT_rest : ∀ j : Fin rest.length, T (k + 1 + j) = rest[j] := fun j ↦ by
      have hidx : k + 1 + (j : ℕ) = k + (j.succ : ℕ) := by rw [Fin.val_succ]; omega
      rw [hidx]
      exact hT j.succ
    have hlen : k + (M :: rest).length = k + 1 + rest.length := by
      simp only [List.length_cons]; omega
    rw [hlen, applyMoves_cons]
    exact ih (k + 1) (shareOn M.1 v) huk1 hT_rest

private def moveHypergraphSetoid {G : SimpleGraph V} (I : Set (SharingMove G)) : Setoid V where
  r := Relation.ReflTransGen fun a b ↦ ∃ M ∈ I, a ∈ M.1 ∧ b ∈ M.1
  iseqv :=
    { refl := fun _ ↦ Relation.ReflTransGen.refl
      symm := fun hab ↦ by
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ h_cd ih =>
          rcases h_cd with ⟨M, hM, hc, hd⟩
          exact (Relation.ReflTransGen.single ⟨M, hM, hd, hc⟩).trans ih
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

private lemma isSharingSet_quotientClass [Finite V] {G : SimpleGraph V} (I : Set (SharingMove G))
    (q : Quotient (moveHypergraphSetoid I)) :
    IsSharingSet G { x : V | Quotient.mk (moveHypergraphSetoid I) x = q } := by
  let s := moveHypergraphSetoid I
  let C : Set V := { x : V | Quotient.mk s x = q }
  have hreach : ∀ {a b : V}, s.r a b → (ha : a ∈ C) →
      ∃ hb : b ∈ C, Reachable (G.induce C) ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab ha
    induction hab with
    | refl => exact ⟨ha, Reachable.refl _⟩
    | @tail c d _ h_cd ih =>
      obtain ⟨hc, hreach_ac⟩ := ih
      rcases h_cd with ⟨M, hM, hcM, hdM⟩
      have hsub : M.1 ⊆ C := fun t ht ↦ by
        have hct : s.r c t := Relation.ReflTransGen.single ⟨M, hM, hcM, ht⟩
        exact (Quotient.sound hct).symm.trans hc
      have hd : d ∈ C := hsub hdM
      obtain ⟨p⟩ := M.connected ⟨c, hcM⟩ ⟨d, hdM⟩
      let hom : G.induce M.1 →g G.induce C :=
        { toFun := fun z ↦ ⟨z.1, hsub z.2⟩
          map_rel' := fun h ↦ h }
      exact ⟨hd, hreach_ac.trans (p.map hom).reachable⟩
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep q
  refine ⟨Set.toFinite C, ⟨x₀, hx₀⟩,
    (connected_iff_exists_forall_reachable (G := G.induce C)).mpr ⟨⟨x₀, hx₀⟩, ?_⟩⟩
  rintro ⟨y, hy⟩
  obtain ⟨_, hr⟩ := hreach (Quotient.exact (hx₀.trans hy.symm)) hx₀
  exact hr

private lemma isShareReachable_and_tendsto_of_singleStep [Finite V]
    (G : SimpleGraph V) (T : ℕ → SharingMove G) (u : ℕ → V → ℝ≥0)
    (hu_step : ∀ n : ℕ, u (n + 1) = shareOn (T n).1 (u n)) :
    ∃ w_lim : V → ℝ≥0, Tendsto u atTop (𝓝 w_lim) ∧ IsShareReachable G (u 0) w_lim := by
  cases nonempty_fintype V
  classical
  let I : Set (SharingMove G) := { M : SharingMove G | ∃ᶠ n in atTop, T n = M }
  have hev_I : ∀ᶠ n in atTop, T n ∈ I := by
    have hcompl : ∀ M ∈ Iᶜ, ∀ᶠ n in atTop, T n ≠ M := fun M hM ↦ Filter.not_frequently.mp hM
    have hall : ∀ᶠ n in atTop, ∀ M ∈ Iᶜ, T n ≠ M :=
      (Set.Finite.eventually_all (Set.toFinite Iᶜ)).mpr hcompl
    exact hall.mono fun n hn ↦ Classical.not_not.mp fun hnI ↦ hn (T n) hnI rfl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_I
  let T' : ℕ → SharingMove G := fun k ↦ T (N + k)
  have hT'_mem : ∀ k : ℕ, T' k ∈ I := fun k ↦ hN (N + k) (Nat.le_add_right N k)
  have hI_freq_T' : ∀ M ∈ I, ∃ᶠ m in atTop, T' m = M := by
    intro M hM
    change ∃ᶠ n in atTop, T n = M at hM
    rw [Filter.frequently_atTop] at hM ⊢
    intro R
    obtain ⟨n, hn, rfl⟩ := hM (N + R)
    exact ⟨n - N, by omega, by dsimp [T']; congr 1; omega⟩
  have hT'_freq : ∀ k : ℕ, ∃ᶠ m in atTop, T' m = T' k := fun k ↦ hI_freq_T' (T' k) (hT'_mem k)
  let s : Setoid V := moveHypergraphSetoid I
  let C : Quotient s → Set V := fun q ↦ { x : V | Quotient.mk s x = q }
  let moveOfClass : Quotient s → SharingMove G := fun q ↦ ⟨C q, isSharingSet_quotientClass I q⟩
  let _ : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
  let qs : List (Quotient s) := (Finset.univ : Finset (Quotient s)).toList
  have hqs_nodup : qs.Nodup := Finset.nodup_toList _
  have hqs_mem : ∀ q : Quotient s, q ∈ qs := fun q ↦ Finset.mem_toList.mpr (Finset.mem_univ q)
  let compMoves : List (SharingMove G) := qs.map moveOfClass
  have hcomp_pair : compMoves.Pairwise fun M₁ M₂ ↦ Disjoint M₁.1 M₂.1 := by
    refine hqs_nodup.pairwise_of_forall_ne (fun q₁ _ q₂ _ hne ↦ ?_) |>.map moveOfClass
      fun q₁ q₂ h ↦ h
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  let w_lim : V → ℝ≥0 := applyMoves G compMoves (u N)
  have hw_lim_apply : ∀ (q : Quotient s) {x : V}, x ∈ C q → w_lim x = shareOn (C q) (u N) x := by
    intro q x hx
    exact applyMoves_apply_eq_shareOn_of_pairwise_disjoint hcomp_pair
      (List.mem_map.mpr ⟨q, hqs_mem q, rfl⟩) (u N) hx
  let toEuc : (V → ℝ≥0) → EuclideanSpace ℝ V := fun v ↦ toLp 2 fun x ↦ (v x : ℝ)
  let U_T' : Submodule ℝ (EuclideanSpace ℝ V) :=
    ⨅ k : ℕ, (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix (T' k).1)).fixedSubmodule
  have hU_mem : ∀ z : EuclideanSpace ℝ V, z ∈ U_T' ↔ ∀ a b : V, s.r a b → z a = z b := by
    intro z
    rw [Submodule.mem_iInf]
    simp_rw [fixedSubmodule_toEuclideanCLM_sharingMatrix, mem_constOnSubmodule_iff]
    constructor
    · intro hz a b hab
      induction hab with
      | refl => rfl
      | @tail c d _ h_cd ih =>
        rcases h_cd with ⟨M, hM, hcM, hdM⟩
        obtain ⟨k, _, rfl⟩ := Filter.frequently_atTop.mp (hI_freq_T' M hM) 0
        exact ih.trans (hz k c hcM d hdM)
    · intro hz k a ha b hb
      exact hz a b (Relation.ReflTransGen.single ⟨T' k, hT'_mem k, ha, hb⟩)
  have hproj_eq : U_T'.starProjection (toEuc (u N)) = toEuc w_lim := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · rw [hU_mem]
      intro a b hab
      let q : Quotient s := Quotient.mk s a
      have ha : a ∈ C q := rfl
      have hb : b ∈ C q := (Quotient.sound hab).symm
      change (w_lim a : ℝ) = (w_lim b : ℝ)
      rw [hw_lim_apply q ha, hw_lim_apply q hb,
        shareOn_apply_of_mem (Set.toFinite (C q)) (u N) ha,
        shareOn_apply_of_mem (Set.toFinite (C q)) (u N) hb]
    · intro z hz
      have hz' := (hU_mem z).mp hz
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun x : V ↦ Quotient.mk s x)]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep q
      let Fq : Finset V := Finset.univ.filter fun x : V ↦ Quotient.mk s x = q
      have hFq_coe : (Fq : Set V) = C q := by ext x; simp [Fq, C]
      have hz_const : ∀ x ∈ Fq,
          z x * ((toEuc (u N) x : ℝ) - (toEuc w_lim x : ℝ)) =
            z x₀ * ((u N x : ℝ) - (w_lim x : ℝ)) := fun x hxF ↦ by
        have hxq : Quotient.mk s x = q := (Finset.mem_filter.mp hxF).2
        rw [hz' x x₀ (Quotient.exact (hxq.trans hx₀.symm))]
      rw [Finset.sum_congr rfl hz_const, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hw_sum : ∑ x ∈ Fq, (w_lim x : ℝ) = ∑ x ∈ Fq, (u N x : ℝ) := by
        have hpt : ∀ x ∈ Fq, (w_lim x : ℝ) = (shareOn (Fq : Set V) (u N) x : ℝ) := fun x hxF ↦ by
          rw [hFq_coe, hw_lim_apply q (Finset.mem_filter.mp hxF).2]
        rw [Finset.sum_congr rfl hpt, ← coe_finsetWeight, finsetWeight_shareOn_self,
          coe_finsetWeight]
      rw [hw_sum, sub_self, mul_zero]
  have hleftProd_u : ∀ m : ℕ,
      ContinuousLinearMap.leftProd
        (fun k ↦ Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (sharingMatrix (T' k).1)) m
        (toEuc (u N)) = toEuc (u (N + m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ContinuousLinearMap.leftProd_succ, ContinuousLinearMap.comp_apply, ih,
        Nat.add_succ, hu_step (N + m)]
      dsimp only [toEuc, T']
      rw [Matrix.toEuclideanCLM_toLp, sharingMatrix_mulVec]
      congr 1
      ext x
      exact (coe_shareOn_apply (T (N + m)).1 (u (N + m)) x).symm
  have htendsto_euc : Tendsto (fun m ↦ toEuc (u (N + m))) atTop (𝓝 (toEuc w_lim)) := by
    have h := tendsto_leftProd_toEuclideanCLM_sharingMatrix_apply hT'_freq (toEuc (u N))
    rw [hproj_eq] at h
    exact h.congr hleftProd_u
  have htendsto_shift : Tendsto (fun m ↦ u (N + m)) atTop (𝓝 w_lim) := by
    rw [tendsto_pi_nhds]
    intro x
    rw [← NNReal.tendsto_coe]
    have hcoord := (PiLp.continuous_apply 2 (fun _ : V ↦ ℝ) x).tendsto (toEuc w_lim)
    exact hcoord.comp htendsto_euc
  have htendsto_u : Tendsto u atTop (𝓝 w_lim) := by
    simpa only [Nat.add_comm N] using
      (Filter.tendsto_add_atTop_iff_nat N).mp (by simpa only [Nat.add_comm] using htendsto_shift)
  have hreach_u0_uN : ∀ n : ℕ, IsShareReachable G (u 0) (u n) := by
    intro n
    induction n with
    | zero => exact IsShareReachable.refl _
    | succ n ih =>
      rw [hu_step n]
      exact ih.trans ⟨[T n], rfl⟩
  exact ⟨w_lim, htendsto_u, (hreach_u0_uN N).trans ⟨compMoves, rfl⟩⟩

/-- Every sequence `(w i)` of weight distributions on a finite graph `G` such that `w (i + 1)` is
share-reachable from `w i` for every `i : ℕ` converges to a limit distribution `w_lim`, and `w_lim`
is share-reachable from `w 0`. -/
theorem exists_tendsto_and_isShareReachable_of_chain [Finite V] (G : SimpleGraph V)
    (w : ℕ → V → ℝ≥0) (hw : ∀ i : ℕ, IsShareReachable G (w i) (w (i + 1))) :
    ∃ w_lim : V → ℝ≥0, Tendsto w atTop (𝓝 w_lim) ∧ IsShareReachable G (w 0) w_lim := by
  cases nonempty_fintype V
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    let M₀ : SharingMove G := ⟨{v₀}, isSharingSet_singleton G v₀⟩
    choose rawMs hrawMs using fun i ↦ (isShareReachable_def G (w i) (w (i + 1))).mp (hw i)
    let ms : ℕ → List (SharingMove G) := fun i ↦ if rawMs i = [] then [M₀] else rawMs i
    have hms_pos : ∀ i : ℕ, 0 < (ms i).length := fun i ↦ by
      dsimp only [ms]
      split_ifs with h
      · simp
      · exact List.length_pos_of_ne_nil h
    have hms_apply : ∀ i : ℕ, applyMoves G (ms i) (w i) = w (i + 1) := fun i ↦ by
      dsimp only [ms]
      split_ifs with h
      · rw [applyMoves_cons, applyMoves_nil, shareOn_singleton, ← hrawMs i, h, applyMoves_nil]
      · exact hrawMs i
    let idx : ℕ → ℕ := fun i ↦ ∑ k ∈ Finset.range i, (ms k).length
    have hidx_zero : idx 0 = 0 := Finset.sum_range_zero _
    have hidx_succ : ∀ i : ℕ, idx (i + 1) = idx i + (ms i).length := Finset.sum_range_succ _
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun i ↦ by
      rw [hidx_succ]; exact Nat.lt_add_of_pos_right (hms_pos i)
    have hex_blk : ∀ n : ℕ, ∃ i : ℕ, n < idx (i + 1) := fun n ↦
      ⟨n, Nat.lt_of_le_of_lt (hidx_mono.id_le n) (hidx_mono (Nat.lt_succ_self n))⟩
    let blk : ℕ → ℕ := fun n ↦ Nat.find (hex_blk n)
    have hblk_upper : ∀ n : ℕ, n < idx (blk n + 1) := fun n ↦ Nat.find_spec (hex_blk n)
    let T : ℕ → SharingMove G := fun n ↦ (ms (blk n))[n - idx (blk n)]?.getD M₀
    have hT_block : ∀ (i : ℕ) (j : Fin (ms i).length), T (idx i + j) = (ms i)[j] := by
      intro i j
      have hblk_eq : blk (idx i + j) = i := by
        apply le_antisymm
        · refine Nat.find_min' (hex_blk (idx i + j)) ?_
          rw [hidx_succ]
          exact Nat.add_lt_add_left j.isLt (idx i)
        · by_contra! hlt
          have hle : blk (idx i + j) + 1 ≤ i := hlt
          have h1 := hblk_upper (idx i + j)
          have h2 : idx (blk (idx i + j) + 1) ≤ idx i := hidx_mono.monotone hle
          omega
      dsimp only [T]
      rw [hblk_eq, Nat.add_sub_cancel_left, List.getElem?_eq_getElem j.isLt, Option.getD_some]
      rfl
    let u : ℕ → V → ℝ≥0 := fun n ↦ Nat.rec (w 0) (fun k uk ↦ shareOn (T k).1 uk) n
    have hu_zero : u 0 = w 0 := rfl
    have hu_step : ∀ n : ℕ, u (n + 1) = shareOn (T n).1 (u n) := fun _ ↦ rfl
    have hu_idx : ∀ i : ℕ, u (idx i) = w i := by
      intro i
      induction i with
      | zero => rw [hidx_zero, hu_zero]
      | succ i ih =>
        rw [hidx_succ, singleStep_traj_eq_applyMoves T u hu_step (ms i) (idx i) (w i) ih
          (hT_block i), hms_apply]
    obtain ⟨w_lim, hu_tendsto, hreach⟩ :=
      isShareReachable_and_tendsto_of_singleStep G T u hu_step
    refine ⟨w_lim, ?_, hu_zero ▸ hreach⟩
    exact (hu_tendsto.comp hidx_mono.tendsto_atTop).congr hu_idx
  · have : IsEmpty V := not_nonempty_iff.mp hV
    refine ⟨w 0, tendsto_const_nhds.congr fun i ↦ Subsingleton.elim _ _, IsShareReachable.refl _⟩

end ChainConvergence

/-! ### 4. Compactness and Attainment on Finite Graphs -/

section Compactness

variable {V : Type*}

/-- Share-reachability on a finite graph is antisymmetric: if `u'` is reachable from `u` and `u`
is reachable from `u'`, then `u = u'`. -/
theorem IsShareReachable.antisymm [Finite V] {G : SimpleGraph V} {u u' : V → ℝ≥0}
    (h₁ : IsShareReachable G u u') (h₂ : IsShareReachable G u' u) : u = u' := by
  cases nonempty_fintype V
  classical
  obtain ⟨ms₁, rfl⟩ := (isShareReachable_def G u u').mp h₁
  obtain ⟨ms₂, hms₂⟩ := (isShareReachable_def G _ u).mp h₂
  let x : EuclideanSpace ℝ V := toLp 2 fun v ↦ (u v : ℝ)
  let y : EuclideanSpace ℝ V := toLp 2 fun v ↦ (applyMoves G ms₁ u v : ℝ)
  have hy : y = Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (movesMatrix G ms₁) x := by
    dsimp only [x, y]
    rw [Matrix.toEuclideanCLM_toLp, ← coe_applyMoves_eq_movesMatrix_mulVec]
  have hx : x = Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (movesMatrix G ms₂) y := by
    dsimp only [x, y]
    rw [Matrix.toEuclideanCLM_toLp, ← coe_applyMoves_eq_movesMatrix_mulVec]
    congr 1
    ext v
    exact congr_arg NNReal.toReal (congr_fun hms₂ v).symm
  have hle₁ : ‖y‖ ≤ ‖x‖ :=
    hy ▸ (isParacontraction_toEuclideanCLM_movesMatrix G ms₁).norm_apply_le x
  have hle₂ : ‖x‖ ≤ ‖y‖ :=
    hx ▸ (isParacontraction_toEuclideanCLM_movesMatrix G ms₂).norm_apply_le y
  have hnorm_eq : ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (movesMatrix G ms₁) x‖ = ‖x‖ :=
    hy ▸ le_antisymm hle₁ hle₂
  have hyx : y = x := hy.trans
    (((isParacontraction_toEuclideanCLM_movesMatrix G ms₁).norm_apply_eq_iff x).mp hnorm_eq)
  ext v
  exact (congr_arg (fun z : EuclideanSpace ℝ V ↦ z v) hyx).symm

/-- On a finite graph `G`, the set `shareReachableSet G w` of reachable weight distributions is
countable. -/
theorem countable_shareReachableSet [Finite V] (G : SimpleGraph V) (w : V → ℝ≥0) :
    (shareReachableSet G w).Countable := by
  have heq : shareReachableSet G w =
      Set.range (fun ms : List (SharingMove G) ↦ applyMoves G ms w) :=
    Set.ext fun u ↦ by rw [mem_shareReachableSet_iff, isShareReachable_def]; rfl
  rw [heq]
  exact Set.countable_range _

private lemma mem_shareReachableSet_eq_or_exists_first_move {G : SimpleGraph V} {w' u : V → ℝ≥0}
    (hu : u ∈ shareReachableSet G w') :
    u = w' ∨
      ∃ T : SharingMove G, shareOn T.1 w' ≠ w' ∧ u ∈ shareReachableSet G (shareOn T.1 w') := by
  obtain ⟨ms, rfl⟩ := (isShareReachable_def G w' u).mp hu
  induction ms with
  | nil => exact Or.inl rfl
  | cons T rest ih =>
    by_cases hTw' : shareOn T.1 w' = w'
    · rw [applyMoves_cons, hTw']
      exact ih ⟨rest, rfl⟩
    · exact Or.inr ⟨T, hTw', ⟨rest, rfl⟩⟩

private lemma exists_maximal_in_set_of_chain_closed [Finite V] {G : SimpleGraph V}
    {P : Set (V → ℝ≥0)} (hP_ne : P.Nonempty) (hP_count : P.Countable)
    (hP_lim : ∀ f : ℕ → V → ℝ≥0, (∀ n, f n ∈ P) → (∀ n, IsShareReachable G (f n) (f (n + 1))) →
      ∀ u, Tendsto f atTop (𝓝 u) → IsShareReachable G (f 0) u → u ∈ P) :
    ∃ w' ∈ P, ∀ u ∈ P, IsShareReachable G w' u → u = w' := by
  classical
  have : Nonempty P := hP_ne.to_subtype
  have : Countable P := hP_count.to_subtype
  let relP : P → P → Prop := fun a b ↦ IsShareReachable G a.1 b.1
  have hchains : ∀ c : Set P, IsChain relP c → c.Nonempty → ∃ ub : P, ∀ a ∈ c, relP a ub := by
    intro c hc hc_ne
    have : Nonempty c := hc_ne.to_subtype
    have : Countable c := Subtype.countable
    obtain ⟨e, he_surj⟩ := exists_surjective_nat c
    let seq : ℕ → c := fun n ↦
      Nat.rec (e 0) (fun k cur ↦ if relP cur.1 (e (k + 1)).1 then e (k + 1) else cur) n
    have hseq_zero : seq 0 = e 0 := rfl
    have hseq_succ : ∀ n : ℕ,
        seq (n + 1) = if relP (seq n).1 (e (n + 1)).1 then e (n + 1) else seq n := fun _ ↦ rfl
    have hseq_step : ∀ n : ℕ, IsShareReachable G (seq n).1.1 (seq (n + 1)).1.1 := fun n ↦ by
      rw [hseq_succ]
      split_ifs with h
      · exact h
      · exact IsShareReachable.refl _
    have hseq_cofinal : ∀ n : ℕ, IsShareReachable G (e n).1.1 (seq n).1.1 := by
      intro n
      cases n with
      | zero => rw [hseq_zero]
      | succ k =>
        rw [hseq_succ]
        split_ifs with h
        · exact IsShareReachable.refl _
        · have hne : (seq k).1 ≠ (e (k + 1)).1 := fun heq ↦
            h (heq ▸ IsShareReachable.refl _)
          rcases hc (seq k).2 (e (k + 1)).2 hne with h1 | h2
          · exact False.elim (h h1)
          · exact h2
    obtain ⟨u, hu_tendsto, hu_reach0⟩ := exists_tendsto_and_isShareReachable_of_chain G
      (fun n ↦ (seq n).1.1) hseq_step
    have hseq_to_u : ∀ k : ℕ, IsShareReachable G (seq k).1.1 u := by
      intro k
      obtain ⟨uk, huk_tendsto, huk_reach⟩ := exists_tendsto_and_isShareReachable_of_chain G
        (fun m ↦ (seq (k + m)).1.1) fun m ↦ by
          simpa only [Nat.add_assoc] using hseq_step (k + m)
      have hu_shift : Tendsto (fun m ↦ (seq (k + m)).1.1) atTop (𝓝 u) := by
        simpa only [Nat.add_comm k] using (Filter.tendsto_add_atTop_iff_nat k).mpr hu_tendsto
      rwa [tendsto_nhds_unique huk_tendsto hu_shift] at huk_reach
    have huP : u ∈ P := hP_lim (fun n ↦ (seq n).1.1) (fun n ↦ (seq n).1.2) hseq_step
      u hu_tendsto hu_reach0
    refine ⟨⟨u, huP⟩, fun a ha ↦ ?_⟩
    obtain ⟨k, hk⟩ := he_surj ⟨a, ha⟩
    have ha_eq : (e k).1 = a := congr_arg Subtype.val hk
    exact ha_eq ▸ (hseq_cofinal k).trans (hseq_to_u k)
  obtain ⟨⟨w', hw'⟩, hm_max⟩ :=
    exists_maximal_of_nonempty_chains_bounded hchains (fun h₁ h₂ ↦ h₁.trans h₂)
  exact ⟨w', hw', fun u hu hstep ↦ (hm_max ⟨u, hu⟩ hstep).antisymm hstep⟩

private lemma exists_sharingMove_sInf_eq_zero [Finite V] {G : SimpleGraph V}
    {distHat : (V → ℝ≥0) → ℝ} (hdist_nonneg : ∀ x, 0 ≤ distHat x) {w' : V → ℝ≥0}
    (hdist_pos : 0 < distHat w')
    (hσ_w' : sInf (distHat '' shareReachableSet G w') = 0) :
    ∃ T : SharingMove G,
      shareOn T.1 w' ≠ w' ∧ sInf (distHat '' shareReachableSet G (shareOn T.1 w')) = 0 := by
  let _ : Fintype (SharingMove G) := Fintype.ofFinite (SharingMove G)
  classical
  have hσ_bdd : ∀ x : V → ℝ≥0, BddBelow (distHat '' shareReachableSet G x) := fun x ↦
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact hdist_nonneg u⟩
  have hσ_ne : ∀ x : V → ℝ≥0, (distHat '' shareReachableSet G x).Nonempty := fun x ↦
    (shareReachableSet_nonempty G x).image distHat
  have hσ_nonneg : ∀ x : V → ℝ≥0, 0 ≤ sInf (distHat '' shareReachableSet G x) := fun x ↦
    le_csInf (hσ_ne x) (by rintro _ ⟨u, -, rfl⟩; exact hdist_nonneg u)
  by_contra! hall
  let val : SharingMove G → ℝ := fun T ↦
    if shareOn T.1 w' = w' then distHat w'
    else sInf (distHat '' shareReachableSet G (shareOn T.1 w'))
  have hval_pos : ∀ T : SharingMove G, 0 < val T := fun T ↦ by
    dsimp only [val]
    split_ifs with h
    · exact hdist_pos
    · exact lt_of_le_of_ne (hσ_nonneg _) (hall T h).symm
  let F : Finset ℝ := insert (distHat w') (Finset.univ.image val)
  let δ : ℝ := F.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hdist_pos
    · obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hr'
      exact hval_pos T
  have hδ_le : δ ≤ sInf (distHat '' shareReachableSet G w') := by
    refine le_csInf (hσ_ne w') ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases mem_shareReachableSet_eq_or_exists_first_move hu with hu_eq | ⟨T, hTw', huT⟩
    · rw [hu_eq]
      exact Finset.min'_le F (distHat w') (Finset.mem_insert_self _ _)
    · have hmemF : val T ∈ F :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem val (Finset.mem_univ T))
      have h1 : δ ≤ val T := Finset.min'_le F (val T) hmemF
      have h2 : val T = sInf (distHat '' shareReachableSet G (shareOn T.1 w')) := by
        simp [val, hTw']
      have h3 : sInf (distHat '' shareReachableSet G (shareOn T.1 w')) ≤ distHat u :=
        csInf_le (hσ_bdd (shareOn T.1 w')) ⟨u, huT, rfl⟩
      exact (h1.trans_eq h2).trans h3
  linarith

private noncomputable def toEuclideanWeight (x : V → ℝ≥0) : EuclideanSpace ℝ V :=
  toLp 2 fun v ↦ (x v : ℝ)

private lemma continuous_toEuclideanWeight :
    Continuous (toEuclideanWeight (V := V)) :=
  (PiLp.continuous_toLp 2 (fun _ : V ↦ ℝ)).comp
    (continuous_pi fun v ↦ NNReal.continuous_coe.comp (continuous_apply v))

private noncomputable def reachInfDist [Fintype V] (G : SimpleGraph V) (wHat x : V → ℝ≥0) : ℝ :=
  sInf ((fun u ↦ ‖toEuclideanWeight u - toEuclideanWeight wHat‖) '' shareReachableSet G x)

private lemma reachInfDist_bddBelow [Fintype V] (G : SimpleGraph V) (wHat x : V → ℝ≥0) :
    BddBelow
      ((fun u ↦ ‖toEuclideanWeight u - toEuclideanWeight wHat‖) '' shareReachableSet G x) :=
  ⟨0, by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _⟩

private lemma reachInfDist_nonneg [Fintype V] (G : SimpleGraph V) (wHat x : V → ℝ≥0) :
    0 ≤ reachInfDist G wHat x :=
  le_csInf ((shareReachableSet_nonempty G x).image _)
    (by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _)

private lemma reachInfDist_eq_zero_of_mem_closure [Fintype V] {G : SimpleGraph V}
    {w wHat : V → ℝ≥0} (hwHat : wHat ∈ closure (shareReachableSet G w)) :
    reachInfDist G wHat w = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (reachInfDist_nonneg G wHat w)
  rw [zero_add]
  have hcont : Continuous (fun u : V → ℝ≥0 ↦ ‖toEuclideanWeight u - toEuclideanWeight wHat‖) :=
    (continuous_toEuclideanWeight.sub continuous_const).norm
  have hopen : IsOpen { u : V → ℝ≥0 | ‖toEuclideanWeight u - toEuclideanWeight wHat‖ < ε } :=
    isOpen_lt hcont continuous_const
  have hmem : wHat ∈ { u : V → ℝ≥0 | ‖toEuclideanWeight u - toEuclideanWeight wHat‖ < ε } := by
    simpa using hε
  obtain ⟨u, hu_lt, hu_R⟩ := mem_closure_iff.mp hwHat _ hopen hmem
  exact (csInf_le (reachInfDist_bddBelow G wHat w) ⟨u, hu_R, rfl⟩).trans hu_lt.le

private lemma abs_reachInfDist_sub_le [Fintype V] (G : SimpleGraph V) (wHat x y : V → ℝ≥0) :
    |reachInfDist G wHat x - reachInfDist G wHat y| ≤
      ‖toEuclideanWeight x - toEuclideanWeight y‖ := by
  classical
  have hle : ∀ a b : V → ℝ≥0,
      reachInfDist G wHat a - ‖toEuclideanWeight a - toEuclideanWeight b‖ ≤
        reachInfDist G wHat b := by
    intro a b
    refine le_csInf ((shareReachableSet_nonempty G b).image _) ?_
    rintro _ ⟨ub, hub, rfl⟩
    obtain ⟨ms, rfl⟩ := (isShareReachable_def G b ub).mp hub
    let ua : V → ℝ≥0 := applyMoves G ms a
    have hσa : reachInfDist G wHat a ≤ ‖toEuclideanWeight ua - toEuclideanWeight wHat‖ :=
      csInf_le (reachInfDist_bddBelow G wHat a) ⟨ua, ⟨ms, rfl⟩, rfl⟩
    have hvec : toEuclideanWeight ua - toEuclideanWeight (applyMoves G ms b) =
        toLp 2 (movesMatrix G ms *ᵥ (fun v ↦ (a v : ℝ) - (b v : ℝ))) := by
      ext v
      simp only [toEuclideanWeight, PiLp.sub_apply]
      have ha := congr_fun (coe_applyMoves_eq_movesMatrix_mulVec G ms a) v
      have hb := congr_fun (coe_applyMoves_eq_movesMatrix_mulVec G ms b) v
      have hsub := congr_fun (Matrix.mulVec_sub (movesMatrix G ms)
        (fun z ↦ (a z : ℝ)) (fun z ↦ (b z : ℝ))) v
      exact (congr_arg₂ Sub.sub ha hb).trans hsub.symm
    have hcontr : ‖toEuclideanWeight ua - toEuclideanWeight (applyMoves G ms b)‖ ≤
        ‖toEuclideanWeight a - toEuclideanWeight b‖ := by
      rw [hvec]
      exact norm_toLp_mulVec_le_of_mem_reachableMatrices ⟨ms, rfl⟩ _
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (toEuclideanWeight ua) (toEuclideanWeight (applyMoves G ms b)) (toEuclideanWeight wHat)
    linarith
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hle x y], ?_⟩
  have hswap : ‖toEuclideanWeight y - toEuclideanWeight x‖ =
      ‖toEuclideanWeight x - toEuclideanWeight y‖ := norm_sub_rev _ _
  linarith [hle y x, hswap]

private lemma continuous_reachInfDist [Fintype V] (G : SimpleGraph V) (wHat : V → ℝ≥0) :
    Continuous (reachInfDist G wHat) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont_at : ContinuousAt (fun x ↦ ‖toEuclideanWeight x - toEuclideanWeight x₀‖) x₀ :=
    ((continuous_toEuclideanWeight.sub continuous_const).norm).continuousAt
  have hev : ∀ᶠ x in 𝓝 x₀, ‖toEuclideanWeight x - toEuclideanWeight x₀‖ < ε := by
    have h0 : (fun x ↦ ‖toEuclideanWeight x - toEuclideanWeight x₀‖) x₀ = 0 := by simp
    exact hcont_at.eventually (gt_mem_nhds (h0.symm ▸ hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_reachInfDist_sub_le G wHat x x₀).trans_lt (hball hx)

/-- On a finite graph `G`, the reachable weight space `shareReachableSet G w` is closed in the
product topology on `V → ℝ≥0`. -/
theorem isClosed_shareReachableSet [Finite V] (G : SimpleGraph V) (w : V → ℝ≥0) :
    IsClosed (shareReachableSet G w) := by
  let _ := Fintype.ofFinite V
  rw [← closure_subset_iff_isClosed]
  intro wHat hwHat
  have hcont_σ : Continuous (reachInfDist G wHat) := continuous_reachInfDist G wHat
  let P : Set (V → ℝ≥0) := { u ∈ shareReachableSet G w | reachInfDist G wHat u = 0 }
  obtain ⟨w', ⟨hw'_mem, hσ_w'⟩, hmax⟩ := exists_maximal_in_set_of_chain_closed (P := P)
    ⟨w, self_mem_shareReachableSet G w, reachInfDist_eq_zero_of_mem_closure hwHat⟩
    ((countable_shareReachableSet G w).mono (Set.sep_subset _ _))
    (fun f hfP _ u hu_tendsto hu_reach0 ↦
      ⟨(hfP 0).1.trans hu_reach0,
        tendsto_nhds_unique ((hcont_σ.tendsto u).comp hu_tendsto)
          (tendsto_const_nhds.congr fun n ↦ (hfP n).2.symm)⟩)
  suffices hEq : wHat = w' from hEq ▸ hw'_mem
  by_contra hne_hat
  have hdist_pos : 0 < ‖toEuclideanWeight w' - toEuclideanWeight wHat‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    apply hne_hat
    ext v
    exact congr_arg (fun z : EuclideanSpace ℝ V ↦ z v) heq.symm
  obtain ⟨T, hTw'_ne, hσ_Tw'⟩ :=
    exists_sharingMove_sInf_eq_zero
      (distHat := fun u ↦ ‖toEuclideanWeight u - toEuclideanWeight wHat‖)
      (fun _ ↦ norm_nonneg _) hdist_pos hσ_w'
  have hstep : IsShareReachable G w' (shareOn T.1 w') := ⟨[T], rfl⟩
  exact hTw'_ne (hmax (shareOn T.1 w') ⟨hw'_mem.trans hstep, hσ_Tw'⟩ hstep)

/-- For every finite graph `G` and every weight distribution `w : V → ℝ≥0`, the set
`shareReachableSet G w` of reachable weight distributions is compact. -/
theorem isCompact_shareReachableSet [Finite V] (G : SimpleGraph V) (w : V → ℝ≥0) :
    IsCompact (shareReachableSet G w) := by
  let _ := Fintype.ofFinite V
  let B : ℝ≥0 := finsetWeight w Finset.univ
  have hbox : IsCompact (Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ≥0) B) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_shareReachableSet G w)
    fun u hu v _ ↦ ⟨zero_le, ?_⟩
  have hle : (u v : ℝ≥0∞) ≤ (B : ℝ≥0∞) := by
    calc (u v : ℝ≥0∞) ≤ totalWeightENNReal u := le_totalWeightENNReal u v
      _ = totalWeightENNReal w := hu.totalWeightENNReal_eq
      _ = (B : ℝ≥0∞) := totalWeightENNReal_fintype w
  exact ENNReal.coe_le_coe.mp hle

/-- Every continuous real-valued function `f` on `V → ℝ≥0` attains a maximum on
`shareReachableSet G w` when `V` is finite. -/
theorem exists_isMaxOn_shareReachableSet_of_continuous [Finite V] (G : SimpleGraph V)
    (w : V → ℝ≥0) {f : (V → ℝ≥0) → ℝ} (hf : Continuous f) :
    ∃ w' ∈ shareReachableSet G w, IsMaxOn f (shareReachableSet G w) w' :=
  (isCompact_shareReachableSet G w).exists_isMaxOn (shareReachableSet_nonempty G w) hf.continuousOn

/-- For every finite graph `G`, weight distribution `w : V → ℝ≥0`, and continuous function
`f : (V → ℝ≥0) → ℝ`, there exists `w' ∈ shareReachableSet G w` attaining
`sSup (f '' shareReachableSet G w) = f w'`. -/
theorem exists_mem_shareReachableSet_eq_sSup_of_continuous [Finite V] (G : SimpleGraph V)
    (w : V → ℝ≥0) {f : (V → ℝ≥0) → ℝ} (hf : Continuous f) :
    ∃ w' ∈ shareReachableSet G w, sSup (f '' shareReachableSet G w) = f w' := by
  obtain ⟨w', hw', hmax⟩ := exists_isMaxOn_shareReachableSet_of_continuous G w hf
  refine ⟨w', hw', IsGreatest.csSup_eq ⟨⟨w', hw', rfl⟩, ?_⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hmax hu

/-- For every finite graph `G`, weight distribution `w : V → ℝ≥0`, and vertex `v : V`, there exists
a `(w, v)`-optimal finite sequence of sharing moves. -/
theorem exists_isOptimalSeq [Finite V] (G : SimpleGraph V) (w : V → ℝ≥0) (v : V) :
    ∃ ms : List (SharingMove G), IsOptimalSeq G w v ms := by
  have hf : Continuous (fun u : V → ℝ≥0 ↦ (u v : ℝ)) :=
    NNReal.continuous_coe.comp (continuous_apply v)
  obtain ⟨w', hw', hsup⟩ := exists_mem_shareReachableSet_eq_sSup_of_continuous G w hf
  obtain ⟨ms, rfl⟩ := (isShareReachable_def G w w').mp hw'
  refine ⟨ms, (isOptimalSeq_iff_apply_eq_maxWeight_of_finite).mpr ?_⟩
  rw [maxWeight_def, hsup]

/-- For every finite graph `G`, weight distribution `w : V → ℝ≥0`, and vertex subset `X : Set V`,
there exists `w' ∈ shareReachableSet G w` attaining the supremum subset weight on `X`. -/
theorem exists_mem_shareReachableSet_setWeightReal_eq_sSup [Finite V] (G : SimpleGraph V)
    (w : V → ℝ≥0) (X : Set V) :
    ∃ w' ∈ shareReachableSet G w,
      setWeightReal w' X =
        sSup ((fun u : V → ℝ≥0 ↦ setWeightReal u X) '' shareReachableSet G w) := by
  obtain ⟨w', hw', hsup⟩ :=
    exists_mem_shareReachableSet_eq_sSup_of_continuous G w (continuous_setWeightReal X)
  exact ⟨w', hw', hsup.symm⟩

end Compactness

/-! ### 5. Non-Existence of Optimal Sequences and Non-Compactness on the Countable Star -/

section InfiniteStar

private lemma applyMoves_pos_of_pos {V : Type*} {G : SimpleGraph V} (ms : List (SharingMove G))
    {u : V → ℝ≥0} {v : V} (hv : 0 < u v) : 0 < applyMoves G ms u v := by
  induction ms generalizing u with
  | nil => exact hv
  | cons T rest ih =>
    rw [applyMoves_cons]
    refine ih ?_
    by_cases hmem : v ∈ T.1
    · rw [shareOn_apply_of_mem T.finite u hmem]
      have hvF : v ∈ T.finite.toFinset := T.finite.mem_toFinset.mpr hmem
      have hsum_pos : 0 < ∑ x ∈ T.finite.toFinset, u x :=
        lt_of_lt_of_le hv (Finset.single_le_sum (fun _ _ ↦ zero_le) hvF)
      have hcard_pos : (0 : ℝ≥0) < (T.finite.toFinset.card : ℝ≥0) := by
        exact_mod_cast Finset.card_pos.mpr ⟨v, hvF⟩
      exact div_pos hsum_pos hcard_pos
    · rwa [shareOn_apply_of_notMem u hmem]

private lemma applyMoves_eq_of_eq_off_notMem {V : Type*} {G : SimpleGraph V}
    {ms : List (SharingMove G)} {z : V} (hz : ∀ T ∈ ms, z ∉ T.1) {u₁ u₂ : V → ℝ≥0}
    (heq : ∀ x ≠ z, u₁ x = u₂ x) :
    ∀ x ≠ z, applyMoves G ms u₁ x = applyMoves G ms u₂ x := by
  induction ms generalizing u₁ u₂ with
  | nil => exact heq
  | cons T rest ih =>
    have hzT : z ∉ T.1 := hz T List.mem_cons_self
    intro x hxz
    rw [applyMoves_cons, applyMoves_cons]
    refine ih (fun T' hT' ↦ hz T' (List.mem_cons_of_mem T hT')) ?_ x hxz
    intro w hwz
    by_cases hwT : w ∈ T.1
    · rw [shareOn_apply_of_mem T.finite u₁ hwT, shareOn_apply_of_mem T.finite u₂ hwT]
      congr 1
      refine Finset.sum_congr rfl fun y hy ↦
        heq y fun hyz ↦ hzT (hyz ▸ T.finite.mem_toFinset.mp hy)
    · rw [shareOn_apply_of_notMem u₁ hwT, shareOn_apply_of_notMem u₂ hwT]
      exact heq w hwz

/-- On the countable star `starGraph (none : Option ℕ)` centered at `none`, any weight distribution
`w` with `w none = 0` and `0 < w (some i)` for every leaf `some i` admits no `(w, none)`-optimal
finite sequence of sharing moves. -/
theorem not_exists_isOptimalSeq_starGraph_option_nat {w : Option ℕ → ℝ≥0}
    (hw_none : w none = 0) (hw_pos : ∀ i : ℕ, 0 < w (some i)) :
    ¬ ∃ ms : List (SharingMove (starGraph (none : Option ℕ))),
      IsOptimalSeq (starGraph (none : Option ℕ)) w none ms := by
  let G : SimpleGraph (Option ℕ) := starGraph none
  rintro ⟨ms, hopt⟩
  let U : Set (Option ℕ) := ⋃ T ∈ ms, T.1
  have hU_fin : U.Finite := Set.Finite.biUnion (List.finite_toSet ms) fun T _ ↦ T.finite
  have hpre_fin : (some ⁻¹' U : Set ℕ).Finite :=
    hU_fin.preimage (Option.some_injective ℕ).injOn
  let i₀ : ℕ := hpre_fin.toFinset.sup id + 1
  have hi₀_notMem : some i₀ ∉ U := fun hmem ↦ by
    have hiF : i₀ ∈ hpre_fin.toFinset := hpre_fin.mem_toFinset.mpr hmem
    have hle : i₀ ≤ hpre_fin.toFinset.sup id := Finset.le_sup (f := id) hiF
    dsimp only [i₀, id] at hle
    omega
  have hz_notMem : ∀ T ∈ ms, some i₀ ∉ T.1 := fun T hT h ↦
    hi₀_notMem (Set.mem_iUnion₂.mpr ⟨T, hT, h⟩)
  have hadj : G.Adj none (some i₀) := starGraph_center_adj (by simp)
  let T₀ : SharingMove G := ⟨{none, some i₀}, isSharingSet_pair hadj⟩
  let c : ℝ≥0 := w (some i₀) / 2
  have hc_pos : 0 < c := div_pos (hw_pos i₀) two_pos
  let w' : Option ℕ → ℝ≥0 := w + c • unitWeight (none : Option ℕ)
  have heq_off : ∀ x ≠ some i₀, shareOn T₀.1 w x = w' x := by
    intro x hx
    cases x with
    | none =>
      change shareOn {none, some i₀} w none = w none + c * unitWeight (none : Option ℕ) none
      rw [shareOn_pair_left (by simp), hw_none, zero_add, zero_add, unitWeight_self, mul_one]
    | some j =>
      have hj : some j ≠ some i₀ := hx
      change shareOn {none, some i₀} w (some j) =
        w (some j) + c * unitWeight (none : Option ℕ) (some j)
      rw [shareOn_pair_of_ne (by simp) hj, unitWeight_of_ne (by simp), mul_zero, add_zero]
  have hval : applyMoves G (T₀ :: ms) w none =
      applyMoves G ms w none + c * applyMoves G ms (unitWeight (none : Option ℕ)) none := by
    rw [applyMoves_cons, applyMoves_eq_of_eq_off_notMem hz_notMem heq_off none (by simp)]
    dsimp only [w']
    rw [applyMoves_add, applyMoves_smul]
    rfl
  have hunit_pos : 0 < applyMoves G ms (unitWeight none) none :=
    applyMoves_pos_of_pos ms (by simp)
  have hlt : applyMoves G ms w none < applyMoves G (T₀ :: ms) w none := by
    rw [hval]
    exact lt_add_of_pos_right _ (mul_pos hc_pos hunit_pos)
  have hle : applyMoves G (T₀ :: ms) w none ≤ applyMoves G ms w none :=
    (isOptimalSeq_iff_forall_le).mp hopt (applyMoves G (T₀ :: ms) w) ⟨T₀ :: ms, rfl⟩
  exact hlt.not_ge hle

/-- On the countable star `starGraph (none : Option ℕ)`, if `w none = 0` and `0 < w (some i)` for
all `i : ℕ`, then `shareReachableSet w` is not compact. -/
theorem not_isCompact_shareReachableSet_starGraph_option_nat {w : Option ℕ → ℝ≥0}
    (hw_none : w none = 0) (hw_pos : ∀ i : ℕ, 0 < w (some i)) :
    ¬ IsCompact (shareReachableSet (starGraph (none : Option ℕ)) w) := by
  let G : SimpleGraph (Option ℕ) := starGraph none
  intro hcomp
  obtain ⟨w', hw', hmax⟩ := hcomp.exists_isMaxOn (shareReachableSet_nonempty G w)
    (continuous_apply none).continuousOn
  obtain ⟨ms, rfl⟩ := (isShareReachable_def G w w').mp hw'
  exact not_exists_isOptimalSeq_starGraph_option_nat hw_none hw_pos
    ⟨ms, (isOptimalSeq_iff_forall_le).mpr fun u hu ↦ hmax hu⟩

/-- Unshifted geometric weight distribution on `Option ℕ` assigning `0` to the center `none` and
`2⁻ⁱ` to leaf `some i` for each `i : ℕ`. -/
noncomputable def infiniteStarWeight : Option ℕ → ℝ≥0
  | none => 0
  | some i => (2 : ℝ≥0)⁻¹ ^ i

lemma infiniteStarWeight_def (x : Option ℕ) :
    infiniteStarWeight x =
      match x with
      | none => 0
      | some i => (2 : ℝ≥0)⁻¹ ^ i := by
  cases x <;> rfl

@[simp, grind =]
lemma infiniteStarWeight_none : infiniteStarWeight none = 0 := rfl

@[simp, grind =]
lemma infiniteStarWeight_some (i : ℕ) : infiniteStarWeight (some i) = (2 : ℝ≥0)⁻¹ ^ i := rfl

/-- Shifted geometric weight distribution on `Option ℕ` assigning `0` to the center `none` and
`2⁻⁽ⁱ⁺¹⁾` to leaf `some i` for each `i : ℕ`, normalized so that the total graph weight is `1`. -/
noncomputable def infiniteStarWeightShift : Option ℕ → ℝ≥0
  | none => 0
  | some i => (2 : ℝ≥0)⁻¹ ^ (i + 1)

lemma infiniteStarWeightShift_def (x : Option ℕ) :
    infiniteStarWeightShift x =
      match x with
      | none => 0
      | some i => (2 : ℝ≥0)⁻¹ ^ (i + 1) := by
  cases x <;> rfl

@[simp, grind =]
lemma infiniteStarWeightShift_none : infiniteStarWeightShift none = 0 := rfl

@[simp, grind =]
lemma infiniteStarWeightShift_some (i : ℕ) :
    infiniteStarWeightShift (some i) = (2 : ℝ≥0)⁻¹ ^ (i + 1) := rfl

lemma infiniteStarWeightShift_eq_smul :
    infiniteStarWeightShift = (2 : ℝ≥0)⁻¹ • infiniteStarWeight := by
  ext (_ | i)
  · simp
  · simp [pow_succ']

/-- The total graph weight of `infiniteStarWeight` on `Option ℕ` is `2`. -/
@[simp]
theorem totalWeightENNReal_infiniteStarWeight :
    totalWeightENNReal infiniteStarWeight = 2 := by
  rw [totalWeightENNReal_def,
    ← (Option.some_injective ℕ).tsum_eq
      (by rintro (_ | i) h; exacts [by simp at h, ⟨i, rfl⟩])]
  simp only [infiniteStarWeight_some, ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero,
    ENNReal.coe_ofNat]
  rw [ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    simpa only [one_div] using ENNReal.sub_half ENNReal.one_ne_top
  rw [hsub, inv_inv]

/-- The total graph weight of `infiniteStarWeightShift` on `Option ℕ` is `1`. -/
@[simp]
theorem totalWeightENNReal_infiniteStarWeightShift :
    totalWeightENNReal infiniteStarWeightShift = 1 := by
  rw [infiniteStarWeightShift_eq_smul, totalWeightENNReal_smul,
    totalWeightENNReal_infiniteStarWeight, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- On the countable star `starGraph (none : Option ℕ)`, the supremum weight achievable at `none`
from `infiniteStarWeight` is finite (`≠ ⊤`). -/
theorem maxWeightENNReal_infiniteStarWeight_ne_top :
    maxWeightENNReal (starGraph (none : Option ℕ)) infiniteStarWeight none ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp)
    (maxWeightENNReal_le_totalWeightENNReal (starGraph (none : Option ℕ)) infiniteStarWeight none)

/-- On the countable star `starGraph (none : Option ℕ)`, the supremum weight achievable at `none`
from `infiniteStarWeightShift` is finite (`≠ ⊤`). -/
theorem maxWeightENNReal_infiniteStarWeightShift_ne_top :
    maxWeightENNReal (starGraph (none : Option ℕ)) infiniteStarWeightShift none ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp)
    (maxWeightENNReal_le_totalWeightENNReal (starGraph (none : Option ℕ))
      infiniteStarWeightShift none)

/-- On the countable star `starGraph (none : Option ℕ)`, there is no
`(infiniteStarWeight, none)`-optimal finite sequence of sharing moves. -/
theorem not_exists_isOptimalSeq_infiniteStarWeight :
    ¬ ∃ ms : List (SharingMove (starGraph (none : Option ℕ))),
      IsOptimalSeq (starGraph (none : Option ℕ)) infiniteStarWeight none ms :=
  not_exists_isOptimalSeq_starGraph_option_nat rfl fun i ↦ by simp

/-- On the countable star `starGraph (none : Option ℕ)`, there is no
`(infiniteStarWeightShift, none)`-optimal finite sequence of sharing moves (even though the total
weight is `1`). -/
theorem not_exists_isOptimalSeq_infiniteStarWeightShift :
    ¬ ∃ ms : List (SharingMove (starGraph (none : Option ℕ))),
      IsOptimalSeq (starGraph (none : Option ℕ)) infiniteStarWeightShift none ms :=
  not_exists_isOptimalSeq_starGraph_option_nat rfl fun i ↦ by simp

/-- On the countable star `starGraph (none : Option ℕ)`, the reachable set
`shareReachableSet infiniteStarWeight` is not compact. -/
theorem not_isCompact_shareReachableSet_infiniteStarWeight :
    ¬ IsCompact (shareReachableSet (starGraph (none : Option ℕ)) infiniteStarWeight) :=
  not_isCompact_shareReachableSet_starGraph_option_nat rfl fun i ↦ by simp

/-- On the countable star `starGraph (none : Option ℕ)`, the reachable set
`shareReachableSet infiniteStarWeightShift` is not compact. -/
theorem not_isCompact_shareReachableSet_infiniteStarWeightShift :
    ¬ IsCompact (shareReachableSet (starGraph (none : Option ℕ)) infiniteStarWeightShift) :=
  not_isCompact_shareReachableSet_starGraph_option_nat rfl fun i ↦ by simp

end InfiniteStar

end Papers.arxiv_2405_15353
