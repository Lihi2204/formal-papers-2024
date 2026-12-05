module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v1), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19710.RankDecomposition
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import PaperLib.Topology.BorsukUlam.KuhnParity

/-!
# Topological Destruction in Low-Rank Regions of Feedforward ReLU Neural Networks

This module formalizes the topological non-homeomorphism results for linear, affine, and piecewise-
affine feedforward ReLU neural networks from Section 2.2, Section 3, and Appendix Section 6.2 of
Beshkov and Einevoll (arXiv:2404.19710v1), together with concrete intended-domain witnesses (via
Brouwer's Invariance of Domain and the Borsuk–Ulam theorem) and sharp analyses of Theorem 2 and
Corollary 1:

1. **Minimal embedding dimension and intended-domain witnesses**: the predicate
   `HasMinEmbeddingDim M` stating that $\mathcal{M} \subseteq \mathbb{R}^m$ admits no topological
   embedding into $\mathbb{R}^k$ for $k < m$, the infimum characterization
   $\inf\{k \in \mathbb{N} \mid \mathcal{M} \hookrightarrow \mathbb{R}^k\} = m$, monotonicity under
   set inclusion, witnesses for every subset of $\mathbb{R}^m$ with nonempty interior (including
   $\mathbb{R}^m$, open balls, and closed balls of positive radius) via Brouwer's Invariance of
   Domain, and compactness plus minimal embedding dimension $m + 1$ for the unit sphere
   $S^m \subset \mathbb{R}^{m+1}$ (which has empty interior in $\mathbb{R}^{m+1}$) via the
   Borsuk–Ulam theorem.
2. **Linear and affine homeomorphism characterization**: the rank-nullity identities
   $\mathrm{rank}(T) + \dim(\ker T) = m$ and $\dim(\ker T) = m - \mathrm{rank}(T)$, and the theorem
   that for any $\mathcal{M} \subseteq \mathbb{R}^m$ with minimal embedding dimension $m$ and any
   linear map $T : \mathbb{R}^m \to \mathbb{R}^n$ (or affine map $x \mapsto W x + c$), the
   restriction $T|_{\mathcal{M}} : \mathcal{M} \to T(\mathcal{M})$ is a homeomorphism if and only
   if $\mathrm{rank}(T) \ge m$.
3. **Topological destruction in low-rank regions of ReLU networks**: the single-polytope-piece form
   for $\mathcal{N} \subseteq C_J$ with `HasMinEmbeddingDim N`, the multi-region rank-decomposition
   form when $\mathrm{int}(\mathcal{M}) \neq \emptyset$ and $\mathrm{int}(\mathcal{M}) \subseteq
   \bigcup_{n < m} \Omega_n^K$ (in particular when $\Omega_n^K \cap \mathcal{M} = \mathcal{M}$ for
   $n < m$), the sharp empty-interior repairs when $n = 0$ ($2 \le m$) or output dimension
   $n_K < m$, and the explicit 2-layer ReLU counterexample `circleSquareNet` on $S^1 \subset
   \mathbb{R}^2$ showing that $\Omega_1^2 \cap S^1 = S^1$ ($1 < 2$) need not break
   homeomorphicity when $\mathrm{int}(\mathcal{M}) = \emptyset$.
4. **Submanifold low-rank intersection corollaries and boundary-point counterexample**: the
   submanifold non-homeomorphism corollaries when a submanifold $\mathcal{N} \subseteq \mathcal{M}$
   intersects a low-rank codeword region in a subset of minimal embedding dimension $m$ or
   intersects a low-rank region $\Omega_n^K$ ($n < m$) in a subset with nonempty interior, paired
   with a compiling counterexample showing that a single boundary-point intersection with
   $\Omega_0^1$ does not prevent $\Phi^1|_{\mathcal{N}}$ from being a global homeomorphism.

## Main declarations

* `Papers.arxiv_2404_19710.HasMinEmbeddingDim`,
  `Papers.arxiv_2404_19710.sInf_embeddingDim_eq_of_hasMinEmbeddingDim`: minimal embedding
  dimension $m$ for subsets $\mathcal{M} \subseteq \mathbb{R}^m$.
* `Papers.arxiv_2404_19710.hasMinEmbeddingDim_of_interior_nonempty`,
  `Papers.arxiv_2404_19710.hasMinEmbeddingDim_univ`,
  `Papers.arxiv_2404_19710.hasMinEmbeddingDim_ball`,
  `Papers.arxiv_2404_19710.hasMinEmbeddingDim_closedBall`: Brouwer Invariance of Domain witnesses
  for subsets of $\mathbb{R}^m$ with nonempty interior.
* `Papers.arxiv_2404_19710.euclideanUnitSphere`,
  `Papers.arxiv_2404_19710.interior_euclideanUnitSphere_eq_empty`,
  `Papers.arxiv_2404_19710.hasMinEmbeddingDim_euclideanUnitSphere`,
  `Papers.arxiv_2404_19710.isCompact_euclideanUnitSphere`,
  `Papers.arxiv_2404_19710.compactSpace_euclideanUnitSphere`: Borsuk–Ulam witness and compactness
  for the unit sphere $S^{m-1} \subset \mathbb{R}^m$, showing that $S^m$ has empty interior in
  $\mathbb{R}^{m+1}$ and minimal embedding dimension $m + 1$.
* `Papers.arxiv_2404_19710.finrank_range_add_finrank_ker_eq`,
  `Papers.arxiv_2404_19710.finrank_ker_eq_sub_finrank_range`,
  `Papers.arxiv_2404_19710.isHomeomorph_restrict_linearMap_iff_le_rank`,
  `Papers.arxiv_2404_19710.isHomeomorph_restrict_matrix_iff_le_rank`,
  `Papers.arxiv_2404_19710.isHomeomorph_restrict_affine_iff_le_rank`: rank-nullity identities and
  the equivalence between $T|_{\mathcal{M}} : \mathcal{M} \to T(\mathcal{M})$ being a homeomorphism
  and $\mathrm{rank}(T) \ge m$.
* `Papers.arxiv_2404_19710.not_isHomeomorph_of_globalCodewordRegion_rank_lt`,
  `Papers.arxiv_2404_19710.exists_nonempty_isOpen_subset_closure_of_finite_cover`,
  `Papers.arxiv_2404_19710.not_injOn_and_not_isHomeomorph_of_rankRegion_inter_eq`,
  `Papers.arxiv_2404_19710.not_isHomeomorph_of_rankRegion_inter_eq`,
  `Papers.arxiv_2404_19710.not_isHomeomorph_of_rankRegion_zero_inter_eq`,
  `Papers.arxiv_2404_19710.not_isHomeomorph_of_outputDim_lt`: single-piece, interior-domain,
  rank-$0$ ($2 \le m$), and narrow-output ($n_K < m$) non-homeomorphism theorems for ReLU networks.
* `Papers.arxiv_2404_19710.circleSquareLayer1`, `Papers.arxiv_2404_19710.circleSquareLayer2`,
  `Papers.arxiv_2404_19710.circleSquareNet`,
  `Papers.arxiv_2404_19710.circleSquareLayer2_affineEval`,
  `Papers.arxiv_2404_19710.circleSquareNet_localRank_eq_one`,
  `Papers.arxiv_2404_19710.circleSquareNet_rankRegion_one_inter_eq`,
  `Papers.arxiv_2404_19710.circleSquareNet_injOn_sphere`,
  `Papers.arxiv_2404_19710.isHomeomorph_circleSquareNet_sphere`,
  `Papers.arxiv_2404_19710.theorem2_circle_counterexample`: explicit 2-layer ReLU counterexample
  on $S^1 \subset \mathbb{R}^2$ showing that $\Omega_1^2 \cap S^1 = S^1$ ($1 < 2$) does not preclude
  a global homeomorphism onto its image when $\mathrm{int}(\mathcal{M}) = \emptyset$.
* `Papers.arxiv_2404_19710.not_isHomeomorph_submanifold_of_hasMinEmbeddingDim_inter_codeword`,
  `Papers.arxiv_2404_19710.not_isHomeomorph_submanifold_of_interior_inter_rankRegion_nonempty`,
  `Papers.arxiv_2404_19710.absSplitLayer`, `Papers.arxiv_2404_19710.absSplitNet`,
  `Papers.arxiv_2404_19710.corollary1_boundary_intersection_counterexample`: submanifold
  non-homeomorphism corollaries and the explicit 1-layer ReLU counterexample for single-point
  boundary intersection with $\Omega_0^1$.

## Source correspondence

* Section 2.2 (lines 137–139) and Section 6.2 (lines 335–352): `HasMinEmbeddingDim`,
  `hasMinEmbeddingDim_of_interior_nonempty`, `hasMinEmbeddingDim_euclideanUnitSphere`,
  `isCompact_euclideanUnitSphere`, `compactSpace_euclideanUnitSphere`,
  `finrank_range_add_finrank_ker_eq`, `finrank_ker_eq_sub_finrank_range`,
  `isHomeomorph_restrict_linearMap_iff_le_rank`, `isHomeomorph_restrict_matrix_iff_le_rank`,
  `isHomeomorph_restrict_affine_iff_le_rank`.
* Section 3 (line 213) and Section 6.2 (lines 355–362):
  `not_isHomeomorph_of_globalCodewordRegion_rank_lt`,
  `exists_nonempty_isOpen_subset_closure_of_finite_cover`,
  `ReluNetwork.eval_eq_affine_of_mem_closure_globalCodewordRegion`,
  `not_injOn_and_not_isHomeomorph_of_interior_subset_lowRank`,
  `not_injOn_and_not_isHomeomorph_of_rankRegion_inter_eq`,
  `not_isHomeomorph_of_rankRegion_inter_eq`,
  `not_isHomeomorph_of_rankRegion_zero_inter_eq`, `not_isHomeomorph_of_outputDim_lt`,
  `circleSquareLayer1`, `circleSquareLayer2`, `circleSquareNet`,
  `circleSquareLayer2_affineEval`, `circleSquareNet_localRank_eq_one`,
  `circleSquareNet_rankRegion_one_inter_eq`, `circleSquareNet_injOn_sphere`,
  `isHomeomorph_circleSquareNet_sphere`, `theorem2_circle_counterexample`.
* Section 6.2 (lines 364–371):
  `not_isHomeomorph_submanifold_of_hasMinEmbeddingDim_inter_codeword`,
  `not_isHomeomorph_submanifold_of_interior_inter_rankRegion_nonempty`,
  `absSplitLayer`, `absSplitNet`, `corollary1_boundary_intersection_counterexample`.

## Formalization Notes

* In Appendix Section 6.2 (arXiv:2404.19710v1, lines 355–362), Theorem 2
  asserts that for any $\mathcal{M} \subset \mathbb{R}^m$ with minimal embedding dimension $m$,
  $\Omega_n \cap \mathcal{M} = \mathcal{M}$ for $n < m$ forces $\Phi|_{\mathcal{M}}$ to be
  non-homeomorphic, arguing that $\Phi$ applies rank-$n$ affine maps projecting subsets of
  $\mathcal{M}$ to $\mathbb{R}^n$. When $\mathrm{int}(\mathcal{M}) = \emptyset$, however, distinct
  codeword pieces can map into *different* $n$-dimensional affine subspaces of $\mathbb{R}^{n_K}$
  (with $n_K \ge m$) without collapsing $\mathcal{M}$. Explicitly, on the circle $S^1 =
  \mathrm{euclideanUnitSphere}\,2 \subset \mathbb{R}^2$ (which has minimal embedding dimension $2$
  and empty interior in $\mathbb{R}^2$), the 2-layer ReLU network `circleSquareNet` ($\Phi^2 :
  \mathbb{R}^2 \to \mathbb{R}^4$) satisfies $\Omega_1^2 \cap S^1 = S^1$ ($1 < 2$) yet maps $S^1$
  homeomorphically onto a square loop in $\mathbb{R}^4$ (`theorem2_circle_counterexample`). The
  conclusion holds sharply whenever $\mathrm{int}(\mathcal{M}) \neq \emptyset$
  (`not_isHomeomorph_of_rankRegion_inter_eq`), or without nonempty interior when $n = 0$ and
  $2 \le m$ (`not_isHomeomorph_of_rankRegion_zero_inter_eq`), or when the ambient output dimension
  satisfies $n_K < m$ (`not_isHomeomorph_of_outputDim_lt`).
* In Appendix Section 6.2 (arXiv:2404.19710v1, lines 364–371), the submanifold corollary states
  that $\Phi$ is non-homeomorphic on any submanifold $\mathcal{N} \subseteq \mathcal{M}$ of minimal
  embedding dimension $m$ that intersects $\Omega_n$ for $n < m$, with proof "Simply apply Theorem
  2 to such submanifolds of $\mathcal{M}$." Applying the low-rank theorem to the intersection
  requires the intersection itself to retain minimal embedding dimension $m$ (or nonempty interior
  in $\mathbb{R}^m$), rather than merely being nonempty at a single boundary point where the ReLU
  activation switches. Indeed, for the 1-layer ReLU network $\Phi^1 : \mathbb{R}^1 \to \mathbb{R}^2$
  (`absSplitNet`) with weight matrix $W = \begin{pmatrix} 1 \\ -1 \end{pmatrix}$ and bias $b = 0$,
  we have $\Phi^1(x) = (\max\{0, x\}, \max\{0, -x\})$, so at $x = 0$ both neurons are inactive and
  $\mathrm{rank}(\Phi^1(0)) = 0 < 1$, whence $0 \in \mathcal{N} \cap \Omega_0^1$ for
  $\mathcal{N} = \mathcal{M} = \mathbb{R}^1$. Nevertheless, $(y_1, y_2) \mapsto y_1 - y_2$ is a
  continuous left inverse to $\Phi^1$ on all of $\mathbb{R}^1$, so $\Phi^1|_{\mathcal{N}} :
  \mathcal{N} \to \Phi^1(\mathcal{N})$ is a global homeomorphism
  (`corollary1_boundary_intersection_counterexample`). We formalize both this counterexample and
  the sharp repaired submanifold theorems
  (`not_isHomeomorph_submanifold_of_hasMinEmbeddingDim_inter_codeword` and
  `not_isHomeomorph_submanifold_of_interior_inter_rankRegion_nonempty`).
-/

public section

namespace Papers.arxiv_2404_19710

open Matrix BigOperators Topology NeuralNetwork

/-! ### 1. Minimal Embedding Dimension and Intended-Domain Witnesses -/

/-- A subset $\mathcal{M} \subseteq \mathbb{R}^m$ has minimal embedding dimension $m$ if there does
not exist a topological embedding of $\mathcal{M}$ into $\mathbb{R}^k$ for any $k < m$. -/
def HasMinEmbeddingDim {m : ℕ} (M : Set (Fin m → ℝ)) : Prop :=
  ∀ k < m, ¬ ∃ f : M → (Fin k → ℝ), Topology.IsEmbedding f

theorem hasMinEmbeddingDim_def {m : ℕ} (M : Set (Fin m → ℝ)) :
    HasMinEmbeddingDim M = ∀ k < m, ¬ ∃ f : M → (Fin k → ℝ), Topology.IsEmbedding f := by rfl

theorem hasMinEmbeddingDim_iff {m : ℕ} {M : Set (Fin m → ℝ)} :
    HasMinEmbeddingDim M ↔ ∀ k < m, ¬ ∃ f : M → (Fin k → ℝ), Topology.IsEmbedding f := by
  exact Iff.rfl

/-- Every subset $\mathcal{M} \subseteq \mathbb{R}^m$ embeds topologically into $\mathbb{R}^m$ via
the canonical subspace inclusion. -/
private theorem isEmbedding_subtypeVal {m : ℕ} (M : Set (Fin m → ℝ)) :
    Topology.IsEmbedding (Subtype.val : M → (Fin m → ℝ)) :=
  Topology.IsEmbedding.subtypeVal

theorem exists_isEmbedding_self {m : ℕ} (M : Set (Fin m → ℝ)) :
    ∃ f : M → (Fin m → ℝ), Topology.IsEmbedding f :=
  ⟨Subtype.val, isEmbedding_subtypeVal M⟩

/-- For any inclusion $\mathcal{N} \subseteq \mathcal{M}$ of subsets of a topological space $X$,
the canonical inclusion map `Set.inclusion` is a topological embedding. -/
private theorem isEmbedding_inclusion {X : Type*} [TopologicalSpace X] {N M : Set X} (hNM : N ⊆ M) :
    Topology.IsEmbedding (Set.inclusion hNM) :=
  Topology.IsEmbedding.of_comp (continuous_inclusion hNM) continuous_subtype_val
    Topology.IsEmbedding.subtypeVal

/-- Any topological embedding of $\mathcal{M} \subseteq \mathbb{R}^m$ with minimal embedding
dimension $m$ into $\mathbb{R}^k$ forces $m \le k$. -/
theorem HasMinEmbeddingDim.le_of_isEmbedding {m k : ℕ} {M : Set (Fin m → ℝ)}
    (hM : HasMinEmbeddingDim M) {f : M → (Fin k → ℝ)} (hf : Topology.IsEmbedding f) :
    m ≤ k := by
  by_contra hlt
  exact hM k (not_le.mp hlt) ⟨f, hf⟩

/-- When $\mathcal{M} \subseteq \mathbb{R}^m$ has minimal embedding dimension $m$, the infimum of
all ambient dimensions $k \in \mathbb{N}$ into which $\mathcal{M}$ embeds topologically is $m$. -/
theorem sInf_embeddingDim_eq_of_hasMinEmbeddingDim {m : ℕ} {M : Set (Fin m → ℝ)}
    (hM : HasMinEmbeddingDim M) :
    sInf {k : ℕ | ∃ f : M → (Fin k → ℝ), Topology.IsEmbedding f} = m := by
  refine le_antisymm (Nat.sInf_le (exists_isEmbedding_self M)) ?_
  exact le_csInf ⟨m, exists_isEmbedding_self M⟩ fun k ⟨f, hf⟩ ↦ hM.le_of_isEmbedding hf

/-- Monotonicity of minimal embedding dimension: if $\mathcal{N} \subseteq \mathcal{M} \subseteq
\mathbb{R}^m$ and $\mathcal{N}$ has minimal embedding dimension $m$, then $\mathcal{M}$ also has
minimal embedding dimension $m$. -/
theorem HasMinEmbeddingDim.mono {m : ℕ} {N M : Set (Fin m → ℝ)} (hNM : N ⊆ M)
    (hN : HasMinEmbeddingDim N) : HasMinEmbeddingDim M := by
  intro k hk ⟨f, hf⟩
  exact hN k hk ⟨f ∘ Set.inclusion hNM, hf.comp (isEmbedding_inclusion hNM)⟩

/-- Any subset $\mathcal{M} \subseteq \mathbb{R}^m$ ($m > 0$) with minimal embedding dimension $m$
is nonempty. -/
theorem HasMinEmbeddingDim.nonempty {m : ℕ} {M : Set (Fin m → ℝ)} (hm : 0 < m)
    (hM : HasMinEmbeddingDim M) : M.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  subst hempty
  let e : (∅ : Set (Fin m → ℝ)) ≃ₜ (∅ : Set (Fin 0 → ℝ)) :=
    { toFun := fun x ↦ False.elim x.2
      invFun := fun y ↦ False.elim y.2
      left_inv := fun x ↦ False.elim x.2
      right_inv := fun y ↦ False.elim y.2
      continuous_toFun := continuous_def.mpr fun _ _ ↦ by
        convert isOpen_empty
        exact Set.eq_empty_of_forall_notMem fun x _ ↦ x.2
      continuous_invFun := continuous_def.mpr fun _ _ ↦ by
        convert isOpen_empty
        exact Set.eq_empty_of_forall_notMem fun x _ ↦ x.2 }
  exact hM 0 hm ⟨Subtype.val ∘ e, Topology.IsEmbedding.subtypeVal.comp e.isEmbedding⟩

/-- **Brouwer Invariance of Domain witness for `HasMinEmbeddingDim`**: every subset
$\mathcal{M} \subseteq \mathbb{R}^m$ with nonempty interior in $\mathbb{R}^m$ has minimal embedding
dimension $m$. -/
theorem hasMinEmbeddingDim_of_interior_nonempty {m : ℕ} {M : Set (Fin m → ℝ)}
    (hM : (interior M).Nonempty) : HasMinEmbeddingDim M := by
  intro k hk ⟨f, hf⟩
  have hne : Nonempty (interior M) := hM.to_subtype
  have hinc : Topology.IsEmbedding (Set.inclusion (interior_subset (s := M))) :=
    isEmbedding_inclusion interior_subset
  have hopen : Topology.IsOpenEmbedding (Subtype.val : interior M → (Fin m → ℝ)) :=
    isOpen_interior.isOpenEmbedding_subtypeVal
  have hle := hopen.finrank_le_of_isEmbedding (hf.comp hinc)
  rw [Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hle
  exact not_lt_of_ge hle hk

/-- Every nonempty open subset $U \subseteq \mathbb{R}^m$ has minimal embedding dimension $m$. -/
theorem hasMinEmbeddingDim_of_isOpen {m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) : HasMinEmbeddingDim U :=
  hasMinEmbeddingDim_of_interior_nonempty (by rwa [hU.interior_eq])

/-- The full ambient space $\mathbb{R}^m$ has minimal embedding dimension $m$. -/
theorem hasMinEmbeddingDim_univ (m : ℕ) : HasMinEmbeddingDim (Set.univ : Set (Fin m → ℝ)) :=
  hasMinEmbeddingDim_of_isOpen isOpen_univ Set.univ_nonempty

/-- Every open metric ball of positive radius in $\mathbb{R}^m$ has minimal embedding dimension
$m$. -/
theorem hasMinEmbeddingDim_ball {m : ℕ} (x : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    HasMinEmbeddingDim (Metric.ball x r) :=
  hasMinEmbeddingDim_of_isOpen Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)

/-- Every closed metric ball of positive radius in $\mathbb{R}^m$ has minimal embedding dimension
$m$. -/
theorem hasMinEmbeddingDim_closedBall {m : ℕ} (x : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    HasMinEmbeddingDim (Metric.closedBall x r) :=
  (hasMinEmbeddingDim_ball x hr).mono Metric.ball_subset_closedBall

/-- The unit Euclidean sphere $S^{m-1} = \{x \in \mathbb{R}^m \mid \sum_{i=1}^m x_i^2 = 1\}$
embedded in $\mathbb{R}^m$. -/
def euclideanUnitSphere (m : ℕ) : Set (Fin m → ℝ) :=
  {x : Fin m → ℝ | ∑ i : Fin m, (x i) ^ 2 = 1}

theorem euclideanUnitSphere_def (m : ℕ) :
    euclideanUnitSphere m = {x : Fin m → ℝ | ∑ i : Fin m, (x i) ^ 2 = 1} := by rfl

@[simp] theorem mem_euclideanUnitSphere_iff {m : ℕ} (x : Fin m → ℝ) :
    x ∈ euclideanUnitSphere m ↔ ∑ i : Fin m, (x i) ^ 2 = 1 := by exact Iff.rfl

theorem mem_euclideanUnitSphere_iff_sphereFunction {m : ℕ} (x : Fin m → ℝ) :
    x ∈ euclideanUnitSphere m ↔ sphereFunction x = 1 := by
  rw [mem_euclideanUnitSphere_iff, sphereFunction_def]

/-- The unit sphere $S^m \subset \mathbb{R}^{m+1}$ has empty interior in $\mathbb{R}^{m+1}$. -/
theorem interior_euclideanUnitSphere_eq_empty (m : ℕ) :
    interior (euclideanUnitSphere (m + 1)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  rcases hx with ⟨ε, hε, hball⟩
  have hx_mem : x ∈ euclideanUnitSphere (m + 1) :=
    hball (Metric.mem_ball_self hε)
  rw [mem_euclideanUnitSphere_iff] at hx_mem
  let c : ℝ := 1 + ε / 2
  have hc_pos : 1 < c := by dsimp [c]; linarith
  have hcx_ball : c • x ∈ Metric.ball x ε := by
    have hnorm : ‖x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      calc (x i) ^ 2 ≤ ∑ j : Fin (m + 1), (x j) ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
        _ = 1 := hx_mem
    have hdist : dist (c • x) x = (ε / 2) * ‖x‖ := by
      have hsub : c • x - x = (ε / 2) • x := by
        ext i; dsimp [c]; ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
    rw [Metric.mem_ball, hdist]
    calc (ε / 2) * ‖x‖ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hnorm (half_pos hε).le
      _ < ε := by linarith
  have hcx_mem : ∑ i : Fin (m + 1), ((c • x) i) ^ 2 = 1 :=
    (mem_euclideanUnitSphere_iff (c • x)).mp (hball hcx_ball)
  have hcx_sum : ∑ i : Fin (m + 1), ((c • x) i) ^ 2 = c ^ 2 := by
    have hmul : (∑ i : Fin (m + 1), ((c • x) i) ^ 2) =
        c ^ 2 * ∑ i : Fin (m + 1), (x i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Pi.smul_apply, mul_pow]
    rw [hmul, hx_mem, mul_one]
  have hc_sq : 1 < c ^ 2 := by nlinarith
  linarith

/-- Helper padding map embedding $\mathbb{R}^k$ into $\mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\,m)$ by zero-extension. -/
private def padToEuclidean {k m : ℕ} (v : Fin k → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ if h : i.1 < k then v ⟨i.1, h⟩ else 0)

private theorem continuous_padToEuclidean (k m : ℕ) :
    Continuous (@padToEuclidean k m) := by
  unfold padToEuclidean
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases h : i.1 < k
  · simp only [h, ↓reduceDIte]
    exact continuous_apply (⟨i.1, h⟩ : Fin k)
  · simp only [h, ↓reduceDIte]
    exact continuous_const

private theorem injective_padToEuclidean {k m : ℕ} (hkm : k ≤ m) :
    Function.Injective (@padToEuclidean k m) := by
  intro v₁ v₂ heq
  ext j
  have hj : j.1 < m := lt_of_lt_of_le j.2 hkm
  have hcoord := congr_fun (congrArg WithLp.ofLp heq) ⟨j.1, hj⟩
  simpa [padToEuclidean, j.2] using hcoord

/-- **Borsuk–Ulam witness for `HasMinEmbeddingDim`**: for every $m \in \mathbb{N}$, the unit sphere
$S^m = \mathrm{euclideanUnitSphere}\,(m + 1) \subset \mathbb{R}^{m+1}$ has minimal embedding
dimension $m + 1$ (even though its interior in $\mathbb{R}^{m+1}$ is empty). -/
theorem hasMinEmbeddingDim_euclideanUnitSphere (m : ℕ) :
    HasMinEmbeddingDim (euclideanUnitSphere (m + 1)) := by
  intro k hk ⟨f, hf⟩
  have hkm : k ≤ m := Nat.le_of_lt_succ hk
  let φ : AntipodalSphere (m + 1) → euclideanUnitSphere (m + 1) :=
    fun x ↦ ⟨x.1.ofLp, AntipodalSphere.sum_sq_val x⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk ((PiLp.continuous_ofLp 2 _).comp AntipodalSphere.continuous_val) _
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    AntipodalSphere.ext fun i ↦ congr_fun (congrArg Subtype.val hxy) i
  let g₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg₀_ne : g₀ ≠ 1 := by decide
  have hg₀_mul : g₀ * g₀ = 1 := by decide
  let ψ : AntipodalSphere (m + 1) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ padToEuclidean (f (φ x))
  have hψ_cont : Continuous ψ :=
    (continuous_padToEuclidean k m).comp (hf.continuous.comp hφ_cont)
  have hψ_inj : Function.Injective ψ :=
    (injective_padToEuclidean hkm).comp (hf.injective.comp hφ_inj)
  let d : AntipodalSphere (m + 1) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ ψ x - ψ (g₀ • x)
  have hd_cont : Continuous d :=
    hψ_cont.sub (hψ_cont.comp (continuous_const_smul g₀))
  have hd_ne : ∀ x : AntipodalSphere (m + 1), d x ≠ 0 := by
    intro x h0
    have hgx : g₀ • x = x := hψ_inj (sub_eq_zero.mp h0).symm
    exact hg₀_ne (AntipodalSphere.isFreeAction_zmod2 hgx)
  have hd_smul : ∀ x : AntipodalSphere (m + 1), d (g₀ • x) = - d x := by
    intro x
    dsimp [d]
    rw [← mul_smul, hg₀_mul, one_smul, neg_sub]
  let F : AntipodalSphere (m + 1) → AntipodalSphere m :=
    fun x ↦ ⟨‖d x‖⁻¹ • d x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hd_ne x))]⟩
  have hF_cont : Continuous F :=
    Continuous.subtype_mk
      ((Continuous.inv₀ hd_cont.norm (fun x ↦ norm_ne_zero_iff.mpr (hd_ne x))).smul hd_cont) _
  have hF_anti : ∀ g : Multiplicative (ZMod 2), ∀ x : AntipodalSphere (m + 1),
      F (g • x) = g • F x := by
    intro g x
    have hg_cases : g = 1 ∨ g = g₀ := by
      revert g; decide
    rcases hg_cases with rfl | rfl
    · rw [one_smul, one_smul]
    · ext i
      change (‖d (g₀ • x)‖⁻¹ • d (g₀ • x)) i =
        zmod2Sign g₀ * (‖d x‖⁻¹ • d x) i
      have hsign : zmod2Sign g₀ = -1 :=
        SignCharacter.zmod2Sign_of_ne_one hg₀_ne
      rw [hd_smul x, norm_neg, hsign]
      simp [PiLp.smul_apply]
  exact no_antipodal_map_sphere_succ m F hF_cont hF_anti

/-- The unit Euclidean sphere $S^{m-1} \subset \mathbb{R}^m$ is compact. -/
theorem isCompact_euclideanUnitSphere (m : ℕ) : IsCompact (euclideanUnitSphere m) := by
  have hclosed : IsClosed (euclideanUnitSphere m) := by
    have hsum : ∀ s : Finset (Fin m),
        Continuous (fun x : Fin m → ℝ ↦ ∑ i ∈ s, (x i) ^ 2) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons i s hi ih =>
          simp only [Finset.sum_cons]
          exact ((continuous_apply i).pow 2).add ih
    exact isClosed_singleton.preimage (hsum Finset.univ)
  have hsub : euclideanUnitSphere m ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [mem_euclideanUnitSphere_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    calc (x i) ^ 2 ≤ ∑ j : Fin m, (x j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      _ = 1 := hx
  exact (isCompact_closedBall (0 : Fin m → ℝ) 1).of_isClosed_subset hclosed hsub

/-- The unit Euclidean sphere $S^{m-1} \subset \mathbb{R}^m$ is a compact topological space. -/
theorem compactSpace_euclideanUnitSphere (m : ℕ) : CompactSpace (euclideanUnitSphere m) :=
  isCompact_iff_compactSpace.mp (isCompact_euclideanUnitSphere m)

/-! ### 2. Linear and Affine Transformations on $\mathcal{M} \subseteq \mathbb{R}^m$ -/

/-- Rank-nullity identity for a linear map $T : \mathbb{R}^m \to \mathbb{R}^n$:
$\mathrm{rank}(T) + \dim(\ker T) = m$. -/
theorem finrank_range_add_finrank_ker_eq {m n : ℕ}
    (T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ (LinearMap.ker T) = m := by
  simpa [Module.finrank_fin_fun ℝ] using LinearMap.finrank_range_add_finrank_ker T

/-- Rearranged rank-nullity identity $\dim(\ker T) = m - \mathrm{rank}(T)$ for a linear map
$T : \mathbb{R}^m \to \mathbb{R}^n$. -/
theorem finrank_ker_eq_sub_finrank_range {m n : ℕ}
    (T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    Module.finrank ℝ (LinearMap.ker T) = m - Module.finrank ℝ (LinearMap.range T) := by
  have h := finrank_range_add_finrank_ker_eq T
  omega

/-- The rank of a linear map $T : \mathbb{R}^m \to \mathbb{R}^n$ is at most the domain dimension
$m$. -/
theorem finrank_range_le_domain {m n : ℕ} (T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    Module.finrank ℝ (LinearMap.range T) ≤ m := by
  have h := finrank_range_add_finrank_ker_eq T
  omega

/-- A linear map $T : \mathbb{R}^m \to \mathbb{R}^n$ is injective if and only if
$m \le \mathrm{rank}(T)$. -/
theorem injective_linearMap_iff_le_finrank_range {m n : ℕ}
    (T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    Function.Injective T ↔ m ≤ Module.finrank ℝ (LinearMap.range T) := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero,
    finrank_ker_eq_sub_finrank_range T, Nat.sub_eq_zero_iff_le]

/-- A linear map $T : \mathbb{R}^m \to \mathbb{R}^n$ is injective if and only if
$\mathrm{rank}(T) = m$. -/
theorem injective_linearMap_iff_finrank_range_eq {m n : ℕ}
    (T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    Function.Injective T ↔ Module.finrank ℝ (LinearMap.range T) = m := by
  rw [injective_linearMap_iff_le_finrank_range]
  have hle := finrank_range_le_domain T
  omega

/-- Rank-nullity identity for a matrix $W \in \mathbb{R}^{n \times m}$:
$\mathrm{rank}(W) + \dim(\ker W) = m$. -/
theorem rank_add_finrank_ker_mulVecLin_eq {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    W.rank + Module.finrank ℝ (LinearMap.ker W.mulVecLin) = m :=
  finrank_range_add_finrank_ker_eq W.mulVecLin

/-- Rearranged matrix rank-nullity identity $\dim(\ker W) = m - \mathrm{rank}(W)$. -/
theorem finrank_ker_mulVecLin_eq_sub_rank {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    Module.finrank ℝ (LinearMap.ker W.mulVecLin) = m - W.rank :=
  finrank_ker_eq_sub_finrank_range W.mulVecLin

/-- Matrix-vector multiplication $x \mapsto W x$ is injective on $\mathbb{R}^m$ if and only if
$m \le \mathrm{rank}(W)$. -/
theorem injective_mulVec_iff_le_rank {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    Function.Injective W.mulVec ↔ m ≤ W.rank :=
  injective_linearMap_iff_le_finrank_range W.mulVecLin

/-- Matrix-vector multiplication $x \mapsto W x$ is injective on $\mathbb{R}^m$ if and only if
$\mathrm{rank}(W) = m$. -/
theorem injective_mulVec_iff_rank_eq {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    Function.Injective W.mulVec ↔ W.rank = m :=
  injective_linearMap_iff_finrank_range_eq W.mulVecLin

/-- For any map $g : X \to Y$ between topological spaces, its range factorization
`Set.rangeFactorization g : X → Set.range g` is a homeomorphism if and only if $g$ is a topological
embedding. -/
theorem isHomeomorph_rangeFactorization_iff_isEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (g : X → Y) :
    IsHomeomorph (Set.rangeFactorization g) ↔ Topology.IsEmbedding g := by
  rw [isHomeomorph_iff_isEmbedding_surjective]
  have hcomp : (Subtype.val : Set.range g → Y) ∘ Set.rangeFactorization g = g := rfl
  constructor
  · rintro ⟨hemb, _⟩
    rw [← hcomp]
    exact Topology.IsEmbedding.subtypeVal.comp hemb
  · intro hemb
    refine ⟨?_, fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
    exact Topology.IsEmbedding.of_comp
      (Continuous.subtype_mk hemb.continuous _) continuous_subtype_val hemb

/-- When a linear map $T : \mathbb{R}^m \to \mathbb{R}^n$ has $\mathrm{rank}(T) \ge m$, its
restriction to any subset $\mathcal{M} \subseteq \mathbb{R}^m$ is a topological embedding. -/
theorem isEmbedding_domRestrict_linearMap_of_le_finrank_range {m n : ℕ} (M : Set (Fin m → ℝ))
    (T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hrank : m ≤ Module.finrank ℝ (LinearMap.range T)) :
    Topology.IsEmbedding (M.domRestrict T) := by
  have hinj : Function.Injective T :=
    (injective_linearMap_iff_le_finrank_range T).mpr hrank
  have hT : Topology.IsEmbedding T :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).isEmbedding
  exact hT.comp Topology.IsEmbedding.subtypeVal

/-- Given a subset $\mathcal{M} \subseteq \mathbb{R}^m$ with minimal embedding dimension $m$ and a
linear transformation $T : \mathbb{R}^m \to \mathbb{R}^n$, the restricted map $T|_{\mathcal{M}}$ is
a topological embedding if and only if $\mathrm{rank}(T) \ge m$. -/
theorem isEmbedding_domRestrict_linearMap_iff_le_rank {m n : ℕ} {M : Set (Fin m → ℝ)}
    (hM : HasMinEmbeddingDim M) (T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    Topology.IsEmbedding (M.domRestrict T) ↔ m ≤ Module.finrank ℝ (LinearMap.range T) := by
  constructor
  · intro hemb
    let r := Module.finrank ℝ (LinearMap.range T)
    let e : LinearMap.range T ≃ₗ[ℝ] (Fin r → ℝ) :=
      LinearEquiv.ofFinrankEq (LinearMap.range T) (Fin r → ℝ) (by simp [r])
    let eH : LinearMap.range T ≃ₜ (Fin r → ℝ) := e.toContinuousLinearEquiv.toHomeomorph
    let g : M → LinearMap.range T := fun x ↦ ⟨T x.1, LinearMap.mem_range_self T x.1⟩
    have hg : Topology.IsEmbedding g :=
      Topology.IsEmbedding.of_comp (Continuous.subtype_mk hemb.continuous _)
        continuous_subtype_val hemb
    exact hM.le_of_isEmbedding (eH.isEmbedding.comp hg)
  · exact isEmbedding_domRestrict_linearMap_of_le_finrank_range M T

/-- Given a subset $\mathcal{M} \subseteq \mathbb{R}^m$ with minimal embedding dimension $m$ and a
linear transformation $T : \mathbb{R}^m \to \mathbb{R}^n$, the restricted map onto its image
$T|_{\mathcal{M}} : \mathcal{M} \to T(\mathcal{M})$ is a homeomorphism if and only if
$\mathrm{rank}(T) \ge m$. -/
theorem isHomeomorph_restrict_linearMap_iff_le_rank {m n : ℕ} {M : Set (Fin m → ℝ)}
    (hM : HasMinEmbeddingDim M) (T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    IsHomeomorph (Set.rangeFactorization (M.domRestrict T)) ↔
      m ≤ Module.finrank ℝ (LinearMap.range T) := by
  rw [isHomeomorph_rangeFactorization_iff_isEmbedding,
    isEmbedding_domRestrict_linearMap_iff_le_rank hM T]

/-- Matrix version of the linear homeomorphism characterization: for $\mathcal{M} \subseteq
\mathbb{R}^m$ with minimal embedding dimension $m$ and $W \in \mathbb{R}^{n \times m}$, the
restriction of $x \mapsto W x$ to $\mathcal{M}$ is a homeomorphism onto its image if and only if
$\mathrm{rank}(W) \ge m$. -/
theorem isHomeomorph_restrict_matrix_iff_le_rank {m n : ℕ} {M : Set (Fin m → ℝ)}
    (hM : HasMinEmbeddingDim M) (W : Matrix (Fin n) (Fin m) ℝ) :
    IsHomeomorph (Set.rangeFactorization (M.domRestrict W.mulVec)) ↔ m ≤ W.rank :=
  isHomeomorph_restrict_linearMap_iff_le_rank hM W.mulVecLin

/-- Affine map generalization: for $\mathcal{M} \subseteq \mathbb{R}^m$ with minimal embedding
dimension $m$, any matrix $W \in \mathbb{R}^{n \times m}$, and any bias vector $c \in
\mathbb{R}^n$, the restriction of $x \mapsto W x + c$ to $\mathcal{M}$ is a topological embedding if
and only if $\mathrm{rank}(W) \ge m$. -/
theorem isEmbedding_domRestrict_affine_iff_le_rank {m n : ℕ} {M : Set (Fin m → ℝ)}
    (hM : HasMinEmbeddingDim M) (W : Matrix (Fin n) (Fin m) ℝ) (c : Fin n → ℝ) :
    Topology.IsEmbedding (M.domRestrict (fun x ↦ W.mulVec x + c)) ↔ m ≤ W.rank := by
  have hcomp : M.domRestrict (fun x ↦ W.mulVec x + c) =
      (Homeomorph.addRight c) ∘ (M.domRestrict W.mulVec) := rfl
  rw [hcomp, (Homeomorph.addRight c).isEmbedding.of_comp_iff,
    ← isHomeomorph_rangeFactorization_iff_isEmbedding,
    isHomeomorph_restrict_matrix_iff_le_rank hM W]

/-- Affine map generalization of the homeomorphism characterization: for $\mathcal{M} \subseteq
\mathbb{R}^m$ with minimal embedding dimension $m$, any matrix $W \in \mathbb{R}^{n \times m}$, and
any bias vector $c \in \mathbb{R}^n$, the restriction of $x \mapsto W x + c$ to $\mathcal{M}$ is a
homeomorphism onto its image if and only if $\mathrm{rank}(W) \ge m$. -/
theorem isHomeomorph_restrict_affine_iff_le_rank {m n : ℕ} {M : Set (Fin m → ℝ)}
    (hM : HasMinEmbeddingDim M) (W : Matrix (Fin n) (Fin m) ℝ) (c : Fin n → ℝ) :
    IsHomeomorph (Set.rangeFactorization (M.domRestrict (fun x ↦ W.mulVec x + c))) ↔
      m ≤ W.rank := by
  rw [isHomeomorph_rangeFactorization_iff_isEmbedding,
    isEmbedding_domRestrict_affine_iff_le_rank hM W c]

/-! ### 3. Topological Destruction in Low-Rank Regions of ReLU Neural Networks -/

/-- If a map $f$ restricts to a homeomorphism on $\mathcal{M}$, then it restricts to a
homeomorphism on every subset $\mathcal{N} \subseteq \mathcal{M}$. -/
theorem isHomeomorph_domRestrict_of_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {N M : Set X} (hNM : N ⊆ M) {f : X → Y}
    (hf : IsHomeomorph (Set.rangeFactorization (M.domRestrict f))) :
    IsHomeomorph (Set.rangeFactorization (N.domRestrict f)) := by
  rw [isHomeomorph_rangeFactorization_iff_isEmbedding] at hf ⊢
  exact hf.comp (isEmbedding_inclusion hNM)

/-- Within a single global codeword region $C_J \subseteq \mathcal{M}$, the restriction of $\Phi^K$
to any subset $\mathcal{N} \subseteq C_J$ with minimal embedding dimension $m$ is a homeomorphism
onto its image if and only if $m \le \mathrm{rank}\left(\prod_{k=1}^K Q_{J_k} W_k\right)$. -/
theorem isHomeomorph_domRestrict_eval_iff_le_rank_of_subset_globalCodewordRegion {m nK : ℕ}
    (net : ReluNetwork m nK) {M N : Set (Fin m → ℝ)} {J : net.GlobalCodeword}
    (hNJ : N ⊆ net.globalCodewordRegion M J) (hN : HasMinEmbeddingDim N) :
    IsHomeomorph (Set.rangeFactorization (N.domRestrict net.eval)) ↔
      m ≤ (net.linearMatrixOfCodeword J).rank := by
  have heq : N.domRestrict net.eval =
      N.domRestrict
        (fun x ↦ (net.linearMatrixOfCodeword J).mulVec x + net.offsetOfCodeword J) := by
    ext x : 1
    exact net.eval_eq_affine_of_mem_globalCodewordRegion M (hNJ x.2)
  rw [heq, isHomeomorph_restrict_affine_iff_le_rank hN]

/-- **Single-codeword low-rank non-homeomorphism**: if a global codeword region
$C_J \subseteq \mathcal{M}$ of a ReLU network $\Phi^K$ contains a subset $\mathcal{N} \subseteq C_J$
with minimal embedding dimension $m$, and the codeword matrix $\prod_{k=1}^K Q_{J_k} W_k$ has rank
strictly less than $m$, then $\Phi^K|_{\mathcal{M}} : \mathcal{M} \to \Phi^K(\mathcal{M})$ is not a
homeomorphism. -/
theorem not_isHomeomorph_of_globalCodewordRegion_rank_lt {m nK : ℕ}
    (net : ReluNetwork m nK) {M N : Set (Fin m → ℝ)} {J : net.GlobalCodeword}
    (hNJ : N ⊆ net.globalCodewordRegion M J) (hN : HasMinEmbeddingDim N)
    (hrank : (net.linearMatrixOfCodeword J).rank < m) :
    ¬ IsHomeomorph (Set.rangeFactorization (M.domRestrict net.eval)) := by
  intro hM_homeo
  have hNM : N ⊆ M := hNJ.trans (net.globalCodewordRegion_subset M J)
  have hN_homeo := isHomeomorph_domRestrict_of_subset hNM hM_homeo
  have hle :=
    (isHomeomorph_domRestrict_eval_iff_le_rank_of_subset_globalCodewordRegion
      net hNJ hN).mp hN_homeo
  exact not_lt_of_ge hle hrank

/-- **Finite closed cover lemma**: if a nonempty open set $U$ in a topological space $X$ is covered
by finitely many subsets $\bigcup_{i \in s} A_i$, then there exist an index $i \in s$ and a
nonempty open subset $V \subseteq U$ such that $V \subseteq \overline{A_i}$. -/
theorem exists_nonempty_isOpen_subset_closure_of_finset_cover {X ι : Type*}
    [TopologicalSpace X] {s : Finset ι} {A : ι → Set X} {U : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) (hcov : U ⊆ ⋃ i ∈ s, A i) :
    ∃ i ∈ s, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ closure (A i) := by
  classical
  have haux : ∀ (t : Finset ι) {W : Set X}, IsOpen W → W.Nonempty →
      (W ⊆ ⋃ i ∈ t, closure (A i)) →
      ∃ i ∈ t, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧ V ⊆ closure (A i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro W _ hWne hWcov
        rcases hWne with ⟨x, hx⟩
        have hx' := hWcov hx
        simp at hx'
    | @insert a t ha ih =>
        intro W hW hWne hWcov
        by_cases hsub : W ⊆ closure (A a)
        · exact ⟨a, Finset.mem_insert_self a t, W, hW, hWne, subset_rfl, hsub⟩
        · obtain ⟨x, hxW, hxa⟩ := Set.not_subset.mp hsub
          let W' : Set X := W \ closure (A a)
          have hW'_open : IsOpen W' := hW.sdiff isClosed_closure
          have hW'_ne : W'.Nonempty := ⟨x, hxW, hxa⟩
          have hW'_cov : W' ⊆ ⋃ i ∈ t, closure (A i) := by
            intro y ⟨hyW, hya⟩
            have hy := hWcov hyW
            rw [Finset.set_biUnion_insert, Set.mem_union] at hy
            exact hy.resolve_left hya
          obtain ⟨i, hit, V, hV_open, hV_ne, hVW', hV_cl⟩ :=
            ih hW'_open hW'_ne hW'_cov
          exact ⟨i, Finset.mem_insert_of_mem hit, V, hV_open, hV_ne,
            hVW'.trans Set.sdiff_subset, hV_cl⟩
  refine haux s hU hUne (hcov.trans ?_)
  exact Set.iUnion₂_mono fun i _ ↦ subset_closure

/-- If a nonempty open set $U \subseteq X$ is covered by a finite family $\bigcup_{i : \iota} A_i$,
there exist $i : \iota$ and a nonempty open subset $V \subseteq U$ such that
$V \subseteq \overline{A_i}$. -/
theorem exists_nonempty_isOpen_subset_closure_of_finite_cover {X ι : Type*}
    [TopologicalSpace X] [Finite ι] {A : ι → Set X} {U : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) (hcov : U ⊆ ⋃ i : ι, A i) :
    ∃ (i : ι) (V : Set X), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ closure (A i) := by
  have := Fintype.ofFinite ι
  have hcov' : U ⊆ ⋃ i ∈ (Finset.univ : Finset ι), A i := by
    simpa using hcov
  obtain ⟨i, _, V, hV⟩ := exists_nonempty_isOpen_subset_closure_of_finset_cover hU hUne hcov'
  exact ⟨i, V, hV⟩

/-- By continuity of $\Phi^K$, the piecewise-affine expansion formula associated to a global
codeword $J$ extends from $C_J$ to its closure $\overline{C_J}$. -/
theorem ReluNetwork.eval_eq_affine_of_mem_closure_globalCodewordRegion {m nK : ℕ}
    (net : ReluNetwork m nK) (M : Set (Fin m → ℝ)) {J : net.GlobalCodeword} {x : Fin m → ℝ}
    (hx : x ∈ closure (net.globalCodewordRegion M J)) :
    net.eval x = (net.linearMatrixOfCodeword J).mulVec x + net.offsetOfCodeword J := by
  have hclosed : IsClosed
      {y : Fin m → ℝ | net.eval y =
        (net.linearMatrixOfCodeword J).mulVec y + net.offsetOfCodeword J} := by
    refine isClosed_eq net.continuous_eval ?_
    exact (AffineLayer.continuous_eval
      ⟨net.linearMatrixOfCodeword J, net.offsetOfCodeword J⟩)
  exact hclosed.closure_subset_iff.mpr
    (fun y hy ↦ net.eval_eq_affine_of_mem_globalCodewordRegion M hy) hx

/-- If $V \subseteq \mathbb{R}^m$ is a nonempty open set and $A \in \mathbb{R}^{n \times m}$ has
$\mathrm{rank}(A) < m$, then the affine map $x \mapsto A x + c$ is not injective on $V$. -/
theorem not_injOn_affine_of_isOpen_of_rank_lt {m n : ℕ} {V : Set (Fin m → ℝ)}
    (hV : IsOpen V) (hVne : V.Nonempty) (A : Matrix (Fin n) (Fin m) ℝ) (c : Fin n → ℝ)
    (hrank : A.rank < m) :
    ¬ Set.InjOn (fun x ↦ A.mulVec x + c) V := by
  intro hinj
  have hnot_inj : ¬ Function.Injective A.mulVec := by
    rw [injective_mulVec_iff_le_rank]
    exact not_le_of_gt hrank
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨w, hw_ker, hw_ne⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw_ker
  rcases hVne with ⟨x₀, hx₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let t : ℝ := (ε / 2) / ‖w‖
  have ht_pos : 0 < t := div_pos (half_pos hε) hnorm_pos
  let x₁ : Fin m → ℝ := x₀ + t • w
  have hx₁_ball : x₁ ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
      div_mul_cancel₀ _ hnorm_pos.ne']
    exact half_lt_self hε
  have hx₁_V : x₁ ∈ V := hball hx₁_ball
  have heval : A.mulVec x₁ + c = A.mulVec x₀ + c := by
    dsimp [x₁]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw_ker, smul_zero, add_zero]
  have hx_eq : x₀ + t • w = x₀ := hinj hx₁_V hx₀ heval
  have htw : t • w = 0 := add_eq_left.mp hx_eq
  rcases smul_eq_zero.mp htw with ht0 | hw0
  · exact ht_pos.ne' ht0
  · exact hw_ne hw0

/-- **Multi-region low-rank non-injectivity and non-homeomorphism**: if $\mathcal{M} \subseteq
\mathbb{R}^m$ has nonempty interior in $\mathbb{R}^m$ and $\mathrm{int}(\mathcal{M}) \subseteq
\bigcup_{n < m} \Omega_n^K$, then $\Phi^K$ is neither injective on $\mathcal{M}$ nor a
homeomorphism from $\mathcal{M}$ onto $\Phi^K(\mathcal{M})$. -/
theorem not_injOn_and_not_isHomeomorph_of_interior_subset_lowRank {m nK : ℕ}
    (net : ReluNetwork m nK) {M : Set (Fin m → ℝ)} (hM : (interior M).Nonempty)
    (hlow : interior M ⊆ ⋃ n < m, net.rankRegion M n) :
    ¬ Set.InjOn net.eval M ∧ ¬ IsHomeomorph (Set.rangeFactorization (M.domRestrict net.eval)) := by
  have hcov : interior M ⊆
      ⋃ J ∈ Finset.univ.filter
        (fun J : net.GlobalCodeword ↦ (net.linearMatrixOfCodeword J).rank < m),
        net.globalCodewordRegion M J := by
    intro x hx
    have hx' := hlow hx
    simp only [Set.mem_iUnion, ReluNetwork.mem_rankRegion_iff] at hx'
    rcases hx' with ⟨n, hnm, hxM, hrank⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      ReluNetwork.mem_globalCodewordRegion_iff]
    refine ⟨net.globalCodewordOf x, ?_, hxM, rfl⟩
    rw [← ReluNetwork.localMatrix_def, ← ReluNetwork.localRank_def, hrank]
    exact hnm
  obtain ⟨J, hJ, V, hV_open, hV_ne, hV_sub, hV_cl⟩ :=
    exists_nonempty_isOpen_subset_closure_of_finset_cover isOpen_interior hM hcov
  rw [Finset.mem_filter] at hJ
  have hV_M : V ⊆ M := hV_sub.trans interior_subset
  have hnot_injV : ¬ Set.InjOn net.eval V := by
    intro hinjV
    refine not_injOn_affine_of_isOpen_of_rank_lt hV_open hV_ne
      (net.linearMatrixOfCodeword J) (net.offsetOfCodeword J) hJ.2 ?_
    intro x hx y hy hxy
    have h1 := net.eval_eq_affine_of_mem_closure_globalCodewordRegion M (hV_cl hx)
    have h2 := net.eval_eq_affine_of_mem_closure_globalCodewordRegion M (hV_cl hy)
    exact hinjV hx hy (h1.trans (hxy.trans h2.symm))
  have hnot_injM : ¬ Set.InjOn net.eval M :=
    fun hinjM ↦ hnot_injV (hinjM.mono hV_M)
  refine ⟨hnot_injM, fun hhomeo ↦ hnot_injM ?_⟩
  rw [isHomeomorph_rangeFactorization_iff_isEmbedding] at hhomeo
  exact Set.injOn_iff_injective.mpr hhomeo.injective

/-- **Multi-region low-rank non-injectivity and non-homeomorphism for a single low-rank level
$\Omega_n^K$**: if $\mathcal{M} \subseteq \mathbb{R}^m$ has nonempty interior in $\mathbb{R}^m$
(which implies `HasMinEmbeddingDim M`) and $\Omega_n^K \cap \mathcal{M} = \mathcal{M}$ for some
$n < m$, then $\Phi^K$ is neither injective on $\mathcal{M}$ nor a homeomorphism from $\mathcal{M}$
onto $\Phi^K(\mathcal{M})$. -/
theorem not_injOn_and_not_isHomeomorph_of_rankRegion_inter_eq {m nK : ℕ}
    (net : ReluNetwork m nK) {M : Set (Fin m → ℝ)} (hM : (interior M).Nonempty)
    {n : ℕ} (hn : n < m) (hΩ : net.rankRegion M n ∩ M = M) :
    ¬ Set.InjOn net.eval M ∧ ¬ IsHomeomorph (Set.rangeFactorization (M.domRestrict net.eval)) := by
  refine not_injOn_and_not_isHomeomorph_of_interior_subset_lowRank net hM ?_
  intro x hx
  have hxM : x ∈ M := interior_subset hx
  rw [← hΩ] at hxM
  exact Set.mem_iUnion₂.mpr ⟨n, hn, hxM.1⟩

/-- **Low-rank non-homeomorphism across the rank decomposition**: if $\mathcal{M} \subseteq
\mathbb{R}^m$ has nonempty interior in $\mathbb{R}^m$ and $\Omega_n^K \cap \mathcal{M} =
\mathcal{M}$ for some $n < m$, then $\Phi^K|_{\mathcal{M}} : \mathcal{M} \to \Phi^K(\mathcal{M})$
is not a homeomorphism. -/
theorem not_isHomeomorph_of_rankRegion_inter_eq {m nK : ℕ}
    (net : ReluNetwork m nK) {M : Set (Fin m → ℝ)} (hM : (interior M).Nonempty)
    {n : ℕ} (hn : n < m) (hΩ : net.rankRegion M n ∩ M = M) :
    ¬ IsHomeomorph (Set.rangeFactorization (M.domRestrict net.eval)) :=
  (not_injOn_and_not_isHomeomorph_of_rankRegion_inter_eq net hM hn hΩ).2

/-- **Rank-$0$ non-homeomorphism without nonempty interior**: for every $m \ge 2$, if
$\mathcal{M} \subseteq \mathbb{R}^m$ has minimal embedding dimension $m$ (even with empty interior
in $\mathbb{R}^m$) and $\Omega_0^K \cap \mathcal{M} = \mathcal{M}$, then
$\Phi^K|_{\mathcal{M}} : \mathcal{M} \to \Phi^K(\mathcal{M})$ is not a homeomorphism. Here $m \ge 2$
is sharp because any finite discrete subset of $\mathbb{R}^1$ embeds into $\mathbb{R}^1$ but not
into $\mathbb{R}^0$. -/
theorem not_isHomeomorph_of_rankRegion_zero_inter_eq {m nK : ℕ} (hm : 2 ≤ m)
    (net : ReluNetwork m nK) {M : Set (Fin m → ℝ)} (hM : HasMinEmbeddingDim M)
    (hΩ : net.rankRegion M 0 ∩ M = M) :
    ¬ IsHomeomorph (Set.rangeFactorization (M.domRestrict net.eval)) := by
  intro hhomeo
  have hsub : Set.range (M.domRestrict net.eval) ⊆ Set.range net.offsetOfCodeword := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    refine ⟨net.globalCodewordOf x, ?_⟩
    have hxM : x ∈ net.rankRegion M 0 ∩ M := hΩ.symm ▸ hx
    have hrank0 : (net.localMatrix x).rank = 0 :=
      ReluNetwork.localRank_def net x ▸ ((ReluNetwork.mem_rankRegion_iff _ _ _ _).mp hxM.1).2
    have hlin0 : (net.localMatrix x).mulVecLin = 0 := by
      rwa [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hrank0
    have hmul0 : (net.localMatrix x).mulVec x = 0 := LinearMap.congr_fun hlin0 x
    change net.offsetOfCodeword (net.globalCodewordOf x) = net.eval x
    rw [net.eval_eq_localMatrix_add_localOffset, hmul0, zero_add, ReluNetwork.localOffset_def]
  have hfin_range : Set.Finite (Set.range (M.domRestrict net.eval)) :=
    (Set.finite_range net.offsetOfCodeword).subset hsub
  have : Finite (Set.range (M.domRestrict net.eval)) := hfin_range.to_subtype
  have : Finite M := Finite.of_injective _ hhomeo.injective
  have : DiscreteTopology M := Finite.instDiscreteTopology
  have : CompactSpace M := Finite.compactSpace
  have : Fintype M := Fintype.ofFinite M
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let f : M → (Fin 1 → ℝ) := fun x _ ↦ ((e x).1 : ℝ)
  have hf_cont : Continuous f := continuous_of_discreteTopology
  have hf_inj : Function.Injective f := fun x y hxy ↦
    e.injective (Fin.ext (Nat.cast_injective (congr_fun hxy 0)))
  have hf_emb : Topology.IsEmbedding f := (hf_cont.isClosedEmbedding hf_inj).isEmbedding
  exact hM 1 (by omega) ⟨f, hf_emb⟩

/-- **Narrow-output non-homeomorphism without nonempty interior**: if $\mathcal{M} \subseteq
\mathbb{R}^m$ has minimal embedding dimension $m$ and the network output dimension satisfies
$n_K < m$, then $\Phi^K|_{\mathcal{M}} : \mathcal{M} \to \Phi^K(\mathcal{M})$ is not a
homeomorphism. -/
theorem not_isHomeomorph_of_outputDim_lt {m nK : ℕ} (net : ReluNetwork m nK)
    {M : Set (Fin m → ℝ)} (hM : HasMinEmbeddingDim M) (hn : nK < m) :
    ¬ IsHomeomorph (Set.rangeFactorization (M.domRestrict net.eval)) := by
  rw [isHomeomorph_rangeFactorization_iff_isEmbedding]
  intro hemb
  exact hM nK hn ⟨M.domRestrict net.eval, hemb⟩

/-! ### 3b. Counterexample on $S^1$ for Empty-Interior Rank-$1$ Decomposition -/

/-- First affine layer $L_1 : \mathbb{R}^2 \to \mathbb{R}^4$ whose ReLU evaluation splits
$(x_0, x_1)$ into $(\max\{0, x_0\}, \max\{0, -x_0\}, \max\{0, x_1\}, \max\{0, -x_1\})$. -/
def circleSquareLayer1 : AffineLayer 2 4 where
  weight := !![1, 0; -1, 0; 0, 1; 0, -1]
  bias := 0

/-- Second affine layer $L_2 : \mathbb{R}^4 \to \mathbb{R}^4$ mapping the split coordinates onto
the four edges of a square in $\mathbb{R}^4$. -/
noncomputable def circleSquareLayer2 : AffineLayer 4 4 where
  weight :=
    !![(1 / 2 : ℝ), -1 / 2, -1 / 2, -1 / 2;
       -1 / 2, -1 / 2, 1 / 2, -1 / 2;
       -1 / 2, 1 / 2, -1 / 2, -1 / 2;
       -1 / 2, -1 / 2, -1 / 2, 1 / 2]
  bias := fun _ ↦ 1 / 2

/-- Explicit 2-layer ReLU network $\Phi^2 = T_2 \circ T_1 : \mathbb{R}^2 \to \mathbb{R}^4$ with
local rank $1$ everywhere on $S^1$ that nevertheless embeds $S^1$ homeomorphically into
$\mathbb{R}^4$. -/
noncomputable def circleSquareNet : ReluNetwork 2 4 :=
  (ReluNetwork.ofLayer circleSquareLayer1).snoc circleSquareLayer2

theorem circleSquareLayer1_eval_zero (x : Fin 2 → ℝ) :
    reluLayerEval circleSquareLayer1 x 0 = max 0 (x 0) := by
  rw [reluLayerEval_apply_max]; simp [circleSquareLayer1, Matrix.mulVec, dotProduct]

theorem circleSquareLayer1_eval_one (x : Fin 2 → ℝ) :
    reluLayerEval circleSquareLayer1 x 1 = max 0 (-x 0) := by
  rw [reluLayerEval_apply_max]; simp [circleSquareLayer1, Matrix.mulVec, dotProduct]

theorem circleSquareLayer1_eval_two (x : Fin 2 → ℝ) :
    reluLayerEval circleSquareLayer1 x 2 = max 0 (x 1) := by
  rw [reluLayerEval_apply_max]; simp [circleSquareLayer1, Matrix.mulVec, dotProduct]

theorem circleSquareLayer1_eval_three (x : Fin 2 → ℝ) :
    reluLayerEval circleSquareLayer1 x 3 = max 0 (-x 1) := by
  rw [reluLayerEval_apply_max]; simp [circleSquareLayer1, Matrix.mulVec, dotProduct]

private theorem max_sub_max_neg (t : ℝ) : max 0 t - max 0 (-t) = t := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht), sub_zero]
  · rw [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht), zero_sub, neg_neg]

private theorem max_add_max_neg (t : ℝ) : max 0 t + max 0 (-t) = |t| := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht), add_zero, abs_of_nonneg ht]
  · rw [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht), zero_add, abs_of_nonpos ht]

/-- Closed-form affine evaluations of `circleSquareLayer2` after `reluLayerEval circleSquareLayer1`
on all of $\mathbb{R}^2$. -/
theorem circleSquareLayer2_affineEval (x : Fin 2 → ℝ) :
    circleSquareLayer2.eval (reluLayerEval circleSquareLayer1 x) =
      ![(x 0 - |x 1| + 1) / 2, (x 1 - |x 0| + 1) / 2,
        (-x 0 - |x 1| + 1) / 2, (-x 1 - |x 0| + 1) / 2] := by
  have h0 := circleSquareLayer1_eval_zero x
  have h1 := circleSquareLayer1_eval_one x
  have h2 := circleSquareLayer1_eval_two x
  have h3 := circleSquareLayer1_eval_three x
  have hs0 := max_sub_max_neg (x 0)
  have ha0 := max_add_max_neg (x 0)
  have hs1 := max_sub_max_neg (x 1)
  have ha1 := max_add_max_neg (x 1)
  ext i
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h1, h2, h3]
  fin_cases i <;> simp [circleSquareLayer2] <;> linarith

theorem circleSquareNet_eval_zero (x : Fin 2 → ℝ) :
    circleSquareNet.eval x 0 = max 0 ((x 0 - |x 1| + 1) / 2) := by
  rw [circleSquareNet, ReluNetwork.eval_snoc, ReluNetwork.eval_ofLayer, reluLayerEval_def,
    multidimAct_apply, relu_def, circleSquareLayer2_affineEval, max_comm]
  rfl

theorem circleSquareNet_eval_one (x : Fin 2 → ℝ) :
    circleSquareNet.eval x 1 = max 0 ((x 1 - |x 0| + 1) / 2) := by
  rw [circleSquareNet, ReluNetwork.eval_snoc, ReluNetwork.eval_ofLayer, reluLayerEval_def,
    multidimAct_apply, relu_def, circleSquareLayer2_affineEval, max_comm]
  rfl

theorem circleSquareNet_eval_two (x : Fin 2 → ℝ) :
    circleSquareNet.eval x 2 = max 0 ((-x 0 - |x 1| + 1) / 2) := by
  rw [circleSquareNet, ReluNetwork.eval_snoc, ReluNetwork.eval_ofLayer, reluLayerEval_def,
    multidimAct_apply, relu_def, circleSquareLayer2_affineEval, max_comm]
  rfl

theorem circleSquareNet_eval_three (x : Fin 2 → ℝ) :
    circleSquareNet.eval x 3 = max 0 ((-x 1 - |x 0| + 1) / 2) := by
  rw [circleSquareNet, ReluNetwork.eval_snoc, ReluNetwork.eval_ofLayer, reluLayerEval_def,
    multidimAct_apply, relu_def, circleSquareLayer2_affineEval, max_comm]
  rfl

private theorem rank_pos_of_mulVec_ne_zero {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) {y : Fin m → ℝ} (hy : A.mulVec y ≠ 0) : 0 < A.rank := by
  by_contra h0
  have hzero : A.rank = 0 := Nat.eq_zero_of_not_pos h0
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hzero
  exact hy (LinearMap.congr_fun hzero y)

private theorem rank_eq_one_of_range_le_span_of_mulVec_ne_zero {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) {v : Fin n → ℝ} (hv : v ≠ 0)
    (hle : LinearMap.range A.mulVecLin ≤ Submodule.span ℝ {v})
    {y : Fin m → ℝ} (hy : A.mulVec y ≠ 0) : A.rank = 1 := by
  have hle1 : A.rank ≤ 1 := by
    rw [Matrix.rank, ← finrank_span_singleton (K := ℝ) hv]
    exact Submodule.finrank_mono hle
  have hpos := rank_pos_of_mulVec_ne_zero A hy
  omega

private theorem circleSquareNet_localMatrix_eq (x : Fin 2 → ℝ) :
    circleSquareNet.localMatrix x =
      (Matrix.diagonal (codewordToReal (circleSquareNet.layerCodeword x)) *
          circleSquareLayer2.weight) *
        (Matrix.diagonal
            (codewordToReal ((ReluNetwork.ofLayer circleSquareLayer1).layerCodeword x)) *
          circleSquareLayer1.weight) := by
  rw [circleSquareNet, ReluNetwork.localMatrix_snoc, ReluNetwork.ofLayer_def,
    ReluNetwork.localMatrix_snoc, ReluNetwork.localMatrix_nil, Matrix.mul_one,
    diagCodeword_def, diagCodeword_def]

private theorem circleSquareLayer1_layerCodeword_apply (x : Fin 2 → ℝ) :
    (ReluNetwork.ofLayer circleSquareLayer1).layerCodeword x =
      ![decide (0 < x 0), decide (0 < -x 0), decide (0 < x 1), decide (0 < -x 1)] := by
  ext i
  rw [ReluNetwork.ofLayer_def, ReluNetwork.layerCodeword_snoc_eq_affineEval,
    ReluNetwork.eval_nil, activationCodeword_apply, AffineLayer.eval_apply]
  fin_cases i <;> simp [circleSquareLayer1, Matrix.mulVec, dotProduct, activationBit_def]

private theorem circleSquareLayer2_layerCodeword_apply (x : Fin 2 → ℝ) :
    circleSquareNet.layerCodeword x =
      ![decide (0 < (x 0 - |x 1| + 1) / 2), decide (0 < (x 1 - |x 0| + 1) / 2),
        decide (0 < (-x 0 - |x 1| + 1) / 2), decide (0 < (-x 1 - |x 0| + 1) / 2)] := by
  ext i
  rw [circleSquareNet, ReluNetwork.layerCodeword_snoc_eq_affineEval,
    ReluNetwork.eval_ofLayer, circleSquareLayer2_affineEval,
    activationCodeword_apply, activationBit_def]
  fin_cases i <;> rfl

private theorem mem_sphere_two_cases {x : Fin 2 → ℝ} (hx : x ∈ euclideanUnitSphere 2) :
    x = ![1, 0] ∨ x = ![-1, 0] ∨ x = ![0, 1] ∨ x = ![0, -1] ∨
      (0 < x 0 ∧ 0 < x 1) ∨ (x 0 < 0 ∧ 0 < x 1) ∨
      (x 0 < 0 ∧ x 1 < 0) ∨ (0 < x 0 ∧ x 1 < 0) := by
  rw [mem_euclideanUnitSphere_iff, Fin.sum_univ_two] at hx
  by_cases h0 : x 0 = 0
  · have h1sq : x 1 ^ 2 = 1 := by rw [h0] at hx; linarith
    rcases sq_eq_one_iff.mp h1sq with h1 | h1
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · by_cases h1 : x 1 = 0
    · have h0sq : x 0 ^ 2 = 1 := by rw [h1] at hx; linarith
      rcases sq_eq_one_iff.mp h0sq with h0' | h0'
      · left; ext i; fin_cases i <;> simp [h0', h1]
      · right; left; ext i; fin_cases i <;> simp [h0', h1]
    · rcases lt_or_gt_of_ne h0 with h0lt | h0gt <;>
        rcases lt_or_gt_of_ne h1 with h1lt | h1gt
      · right; right; right; right; right; right; left; exact ⟨h0lt, h1lt⟩
      · right; right; right; right; right; left; exact ⟨h0lt, h1gt⟩
      · right; right; right; right; right; right; right; exact ⟨h0gt, h1lt⟩
      · right; right; right; right; left; exact ⟨h0gt, h1gt⟩

private theorem abs_bounds_of_mem_sphere_ne {x : Fin 2 → ℝ}
    (hx : x ∈ euclideanUnitSphere 2) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    |x 0| < 1 ∧ |x 1| < 1 ∧ 1 < |x 0| + |x 1| := by
  rw [mem_euclideanUnitSphere_iff, Fin.sum_univ_two] at hx
  have h0pos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
  have h1pos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
  have h0sq : |x 0| ^ 2 < 1 := by rw [sq_abs]; linarith
  have h1sq : |x 1| ^ 2 < 1 := by rw [sq_abs]; linarith
  have h0lt : |x 0| < 1 := by nlinarith [abs_nonneg (x 0)]
  have h1lt : |x 1| < 1 := by nlinarith [abs_nonneg (x 1)]
  have hsumsq : 1 < (|x 0| + |x 1|) ^ 2 := by
    have hp : 0 < |x 0| * |x 1| := mul_pos (abs_pos.mpr h0) (abs_pos.mpr h1)
    calc 1 = |x 0| ^ 2 + |x 1| ^ 2 := by rw [sq_abs, sq_abs, hx]
      _ < |x 0| ^ 2 + |x 1| ^ 2 + 2 * (|x 0| * |x 1|) := by linarith
      _ = (|x 0| + |x 1|) ^ 2 := by ring
  have hsum : 1 < |x 0| + |x 1| := by nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  exact ⟨h0lt, h1lt, hsum⟩

private theorem circleSquareNet_localRank_of_axial {x : Fin 2 → ℝ}
    (hcode1 : codewordSize ((ReluNetwork.ofLayer circleSquareLayer1).layerCodeword x) = 1)
    {y : Fin 2 → ℝ} (hy : (circleSquareNet.localMatrix x).mulVec y ≠ 0) :
    circleSquareNet.localRank x = 1 := by
  have hle1 : circleSquareNet.localRank x ≤ 1 := by
    calc circleSquareNet.localRank x
        ≤ (ReluNetwork.ofLayer circleSquareLayer1).localRank x :=
          ReluNetwork.localRank_snoc_le_prev _ _ x
      _ ≤ codewordSize ((ReluNetwork.ofLayer circleSquareLayer1).layerCodeword x) := by
          rw [ReluNetwork.ofLayer_def]
          exact ReluNetwork.localRank_snoc_le_codewordSize _ _ x
      _ = 1 := hcode1
  have hpos := rank_pos_of_mulVec_ne_zero (circleSquareNet.localMatrix x) hy
  rw [ReluNetwork.localRank_def] at hle1 ⊢
  omega

/-- Every point on the unit circle $S^1 \subset \mathbb{R}^2$ has local rank $1$ under
`circleSquareNet`. -/
theorem circleSquareNet_localRank_eq_one {x : Fin 2 → ℝ} (hx : x ∈ euclideanUnitSphere 2) :
    circleSquareNet.localRank x = 1 := by
  rcases mem_sphere_two_cases hx with
    rfl | rfl | rfl | rfl | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hc1 : (ReluNetwork.ofLayer circleSquareLayer1).layerCodeword ![1, 0] =
        ![true, false, false, false] := by
      rw [circleSquareLayer1_layerCodeword_apply]; ext i; fin_cases i <;> norm_num
    have hc2 : circleSquareNet.layerCodeword ![1, 0] = ![true, false, false, false] := by
      rw [circleSquareLayer2_layerCodeword_apply]; ext i; fin_cases i <;> norm_num
    have hm : circleSquareNet.localMatrix ![1, 0] = !![1 / 2, 0; 0, 0; 0, 0; 0, 0] := by
      rw [circleSquareNet_localMatrix_eq, hc1, hc2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [circleSquareLayer1, circleSquareLayer2, Matrix.mul_apply, Fin.sum_univ_four]
    refine circleSquareNet_localRank_of_axial
      (by rw [hc1, codewordSize_def]; decide) (y := ![1, 0]) ?_
    rw [hm]; intro h; have h0 := congr_fun h 0
    simp [Matrix.mulVec, dotProduct] at h0
  · have hc1 : (ReluNetwork.ofLayer circleSquareLayer1).layerCodeword ![-1, 0] =
        ![false, true, false, false] := by
      rw [circleSquareLayer1_layerCodeword_apply]; ext i; fin_cases i <;> norm_num
    have hc2 : circleSquareNet.layerCodeword ![-1, 0] = ![false, false, true, false] := by
      rw [circleSquareLayer2_layerCodeword_apply]; ext i; fin_cases i <;> norm_num
    have hm : circleSquareNet.localMatrix ![-1, 0] = !![0, 0; 0, 0; -1 / 2, 0; 0, 0] := by
      rw [circleSquareNet_localMatrix_eq, hc1, hc2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [circleSquareLayer1, circleSquareLayer2, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
    refine circleSquareNet_localRank_of_axial
      (by rw [hc1, codewordSize_def]; decide) (y := ![1, 0]) ?_
    rw [hm]; intro h; have h2 := congr_fun h 2
    simp [Matrix.mulVec, dotProduct] at h2
  · have hc1 : (ReluNetwork.ofLayer circleSquareLayer1).layerCodeword ![0, 1] =
        ![false, false, true, false] := by
      rw [circleSquareLayer1_layerCodeword_apply]; ext i; fin_cases i <;> norm_num
    have hc2 : circleSquareNet.layerCodeword ![0, 1] = ![false, true, false, false] := by
      rw [circleSquareLayer2_layerCodeword_apply]; ext i; fin_cases i <;> norm_num
    have hm : circleSquareNet.localMatrix ![0, 1] = !![0, 0; 0, 1 / 2; 0, 0; 0, 0] := by
      rw [circleSquareNet_localMatrix_eq, hc1, hc2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [circleSquareLayer1, circleSquareLayer2, Matrix.mul_apply, Fin.sum_univ_four]
    refine circleSquareNet_localRank_of_axial
      (by rw [hc1, codewordSize_def]; decide) (y := ![0, 1]) ?_
    rw [hm]; intro h; have h1 := congr_fun h 1
    simp [Matrix.mulVec, dotProduct] at h1
  · have hc1 : (ReluNetwork.ofLayer circleSquareLayer1).layerCodeword ![0, -1] =
        ![false, false, false, true] := by
      rw [circleSquareLayer1_layerCodeword_apply]; ext i; fin_cases i <;> norm_num
    have hc2 : circleSquareNet.layerCodeword ![0, -1] = ![false, false, false, true] := by
      rw [circleSquareLayer2_layerCodeword_apply]; ext i; fin_cases i <;> norm_num
    have hm : circleSquareNet.localMatrix ![0, -1] = !![0, 0; 0, 0; 0, 0; 0, -1 / 2] := by
      rw [circleSquareNet_localMatrix_eq, hc1, hc2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [circleSquareLayer1, circleSquareLayer2, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
    refine circleSquareNet_localRank_of_axial
      (by rw [hc1, codewordSize_def]; decide) (y := ![0, 1]) ?_
    rw [hm]; intro h; have h3 := congr_fun h 3
    simp [Matrix.mulVec, dotProduct] at h3
  · obtain ⟨ha0, ha1, hsum⟩ := abs_bounds_of_mem_sphere_ne hx h0.ne' h1.ne'
    rw [abs_of_pos h0] at ha0 hsum; rw [abs_of_pos h1] at ha1 hsum
    have hc1 : (ReluNetwork.ofLayer circleSquareLayer1).layerCodeword x =
        ![true, false, true, false] := by
      rw [circleSquareLayer1_layerCodeword_apply]; ext i; fin_cases i <;> simp <;> linarith
    have hc2 : circleSquareNet.layerCodeword x = ![true, true, false, false] := by
      rw [circleSquareLayer2_layerCodeword_apply, abs_of_pos h0, abs_of_pos h1]
      ext i; fin_cases i <;> simp <;> linarith
    have hm : circleSquareNet.localMatrix x =
        !![1 / 2, -1 / 2; -1 / 2, 1 / 2; 0, 0; 0, 0] := by
      rw [circleSquareNet_localMatrix_eq, hc1, hc2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [circleSquareLayer1, circleSquareLayer2, Matrix.mul_apply,
          Fin.sum_univ_four]
    rw [ReluNetwork.localRank_def, hm]
    refine rank_eq_one_of_range_le_span_of_mulVec_ne_zero _ (v := ![1, -1, 0, 0]) ?_ ?_
        (y := ![1, 0]) ?_
    · intro h; have := congr_fun h 0; simp at this
    · rintro _ ⟨y, rfl⟩; rw [Submodule.mem_span_singleton]
      refine ⟨(1 / 2) * (y 0 - y 1), ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> ring
    · intro h; have h0' := congr_fun h 0
      simp [Matrix.mulVec, dotProduct] at h0'
  · obtain ⟨ha0, ha1, hsum⟩ := abs_bounds_of_mem_sphere_ne hx h0.ne h1.ne'
    rw [abs_of_neg h0] at ha0 hsum; rw [abs_of_pos h1] at ha1 hsum
    have hc1 : (ReluNetwork.ofLayer circleSquareLayer1).layerCodeword x =
        ![false, true, true, false] := by
      rw [circleSquareLayer1_layerCodeword_apply]; ext i; fin_cases i <;> simp <;> linarith
    have hc2 : circleSquareNet.layerCodeword x = ![false, true, true, false] := by
      rw [circleSquareLayer2_layerCodeword_apply, abs_of_neg h0, abs_of_pos h1]
      ext i; fin_cases i <;> simp <;> linarith
    have hm : circleSquareNet.localMatrix x =
        !![0, 0; 1 / 2, 1 / 2; -1 / 2, -1 / 2; 0, 0] := by
      rw [circleSquareNet_localMatrix_eq, hc1, hc2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [circleSquareLayer1, circleSquareLayer2, Matrix.mul_apply,
          Fin.sum_univ_four] <;> norm_num
    rw [ReluNetwork.localRank_def, hm]
    refine rank_eq_one_of_range_le_span_of_mulVec_ne_zero _ (v := ![0, 1, -1, 0]) ?_ ?_
        (y := ![1, 0]) ?_
    · intro h; have := congr_fun h 1; simp at this
    · rintro _ ⟨y, rfl⟩; rw [Submodule.mem_span_singleton]
      refine ⟨(1 / 2) * (y 0 + y 1), ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> ring
    · intro h; have h1' := congr_fun h 1
      simp [Matrix.mulVec, dotProduct] at h1'
  · obtain ⟨ha0, ha1, hsum⟩ := abs_bounds_of_mem_sphere_ne hx h0.ne h1.ne
    rw [abs_of_neg h0] at ha0 hsum; rw [abs_of_neg h1] at ha1 hsum
    have hc1 : (ReluNetwork.ofLayer circleSquareLayer1).layerCodeword x =
        ![false, true, false, true] := by
      rw [circleSquareLayer1_layerCodeword_apply]; ext i; fin_cases i <;> simp <;> linarith
    have hc2 : circleSquareNet.layerCodeword x = ![false, false, true, true] := by
      rw [circleSquareLayer2_layerCodeword_apply, abs_of_neg h0, abs_of_neg h1]
      ext i; fin_cases i <;> simp <;> linarith
    have hm : circleSquareNet.localMatrix x =
        !![0, 0; 0, 0; -1 / 2, 1 / 2; 1 / 2, -1 / 2] := by
      rw [circleSquareNet_localMatrix_eq, hc1, hc2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [circleSquareLayer1, circleSquareLayer2, Matrix.mul_apply,
          Fin.sum_univ_four] <;> norm_num
    rw [ReluNetwork.localRank_def, hm]
    refine rank_eq_one_of_range_le_span_of_mulVec_ne_zero _ (v := ![0, 0, 1, -1]) ?_ ?_
        (y := ![1, 0]) ?_
    · intro h; have := congr_fun h 2; simp at this
    · rintro _ ⟨y, rfl⟩; rw [Submodule.mem_span_singleton]
      refine ⟨(1 / 2) * (-y 0 + y 1), ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> ring
    · intro h; have h2' := congr_fun h 2
      simp [Matrix.mulVec, dotProduct] at h2'
  · obtain ⟨ha0, ha1, hsum⟩ := abs_bounds_of_mem_sphere_ne hx h0.ne' h1.ne
    rw [abs_of_pos h0] at ha0 hsum; rw [abs_of_neg h1] at ha1 hsum
    have hc1 : (ReluNetwork.ofLayer circleSquareLayer1).layerCodeword x =
        ![true, false, false, true] := by
      rw [circleSquareLayer1_layerCodeword_apply]; ext i; fin_cases i <;> simp <;> linarith
    have hc2 : circleSquareNet.layerCodeword x = ![true, false, false, true] := by
      rw [circleSquareLayer2_layerCodeword_apply, abs_of_pos h0, abs_of_neg h1]
      ext i; fin_cases i <;> simp <;> linarith
    have hm : circleSquareNet.localMatrix x =
        !![1 / 2, 1 / 2; 0, 0; 0, 0; -1 / 2, -1 / 2] := by
      rw [circleSquareNet_localMatrix_eq, hc1, hc2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [circleSquareLayer1, circleSquareLayer2, Matrix.mul_apply,
          Fin.sum_univ_four] <;> norm_num
    rw [ReluNetwork.localRank_def, hm]
    refine rank_eq_one_of_range_le_span_of_mulVec_ne_zero _ (v := ![1, 0, 0, -1]) ?_ ?_
        (y := ![1, 0]) ?_
    · intro h; have := congr_fun h 0; simp at this
    · rintro _ ⟨y, rfl⟩; rw [Submodule.mem_span_singleton]
      refine ⟨(1 / 2) * (y 0 + y 1), ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> ring
    · intro h; have h0' := congr_fun h 0
      simp [Matrix.mulVec, dotProduct] at h0'

/-- On $S^1 \subset \mathbb{R}^2$, the rank-$1$ region of `circleSquareNet` covers all of $S^1$:
$\Omega_1^2 \cap S^1 = S^1$. -/
theorem circleSquareNet_rankRegion_one_inter_eq :
    circleSquareNet.rankRegion (euclideanUnitSphere 2) 1 ∩ euclideanUnitSphere 2 =
      euclideanUnitSphere 2 := by
  ext x
  simp only [Set.mem_inter_iff, ReluNetwork.mem_rankRegion_iff]
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨⟨hx, circleSquareNet_localRank_eq_one hx⟩, hx⟩⟩

private theorem sphere_two_coord_bounds {x : Fin 2 → ℝ} (hx : x ∈ euclideanUnitSphere 2) :
    |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ 1 ≤ |x 0| + |x 1| := by
  rw [mem_euclideanUnitSphere_iff, Fin.sum_univ_two] at hx
  have h0sq : |x 0| ^ 2 ≤ 1 := by rw [sq_abs]; linarith [sq_nonneg (x 1)]
  have h1sq : |x 1| ^ 2 ≤ 1 := by rw [sq_abs]; linarith [sq_nonneg (x 0)]
  have h0le : |x 0| ≤ 1 := by nlinarith [abs_nonneg (x 0)]
  have h1le : |x 1| ≤ 1 := by nlinarith [abs_nonneg (x 1)]
  have hsumsq : 1 ≤ (|x 0| + |x 1|) ^ 2 := by
    have hp : 0 ≤ |x 0| * |x 1| := mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))
    calc 1 = |x 0| ^ 2 + |x 1| ^ 2 := by rw [sq_abs, sq_abs, hx]
      _ ≤ |x 0| ^ 2 + |x 1| ^ 2 + 2 * (|x 0| * |x 1|) := by linarith
      _ = (|x 0| + |x 1|) ^ 2 := by ring
  have hsum : 1 ≤ |x 0| + |x 1| := by nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  exact ⟨h0le, h1le, hsum⟩

private theorem abs_max_sub_max_of_bounds (a b : ℝ) (hb : b ≤ 1) (hsum : 1 ≤ |a| + b) :
    |max 0 ((a - b + 1) / 2) - max 0 ((-a - b + 1) / 2)| = (|a| - b + 1) / 2 ∧
      (0 < max 0 ((a - b + 1) / 2) - max 0 ((-a - b + 1) / 2) ↔ 0 < a) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [abs_of_neg ha] at hsum ⊢
    have hlo : (a - b + 1) / 2 ≤ 0 := by linarith
    have hhi : 0 < (-a - b + 1) / 2 := by linarith
    rw [max_eq_left hlo, max_eq_right hhi.le, zero_sub, abs_neg, abs_of_pos hhi]
    exact ⟨rfl, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  · rw [abs_zero] at hsum ⊢
    have hb1 : b = 1 := by linarith
    subst hb1
    norm_num
  · rw [abs_of_pos ha] at hsum ⊢
    have hhi : 0 < (a - b + 1) / 2 := by linarith
    have hlo : (-a - b + 1) / 2 ≤ 0 := by linarith
    rw [max_eq_right hhi.le, max_eq_left hlo, sub_zero, abs_of_pos hhi]
    exact ⟨rfl, ⟨fun _ ↦ ha, fun _ ↦ hhi⟩⟩

private theorem coord_eq_of_abs_eq_of_pos_iff {a b : ℝ} (hab : |a| = |b|)
    (hp : 0 < a ↔ 0 < b) : a = b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hb_not_pos : ¬ (0 < b) := fun hb ↦ absurd (hp.mpr hb) (not_lt_of_gt ha)
    have hb_le : b ≤ 0 := le_of_not_gt hb_not_pos
    rw [abs_of_neg ha, abs_of_nonpos hb_le] at hab
    linarith only [hab]
  · rw [abs_zero] at hab
    exact (abs_eq_zero.mp hab.symm).symm
  · have hb : 0 < b := hp.mp ha
    rw [abs_of_pos ha, abs_of_pos hb] at hab
    exact hab

/-- The evaluation map of `circleSquareNet` is injective on the unit circle $S^1$. -/
theorem circleSquareNet_injOn_sphere : Set.InjOn circleSquareNet.eval (euclideanUnitSphere 2) := by
  intro x hx y hy hxy
  obtain ⟨hx0_le, hx1_le, hx_sum⟩ := sphere_two_coord_bounds hx
  obtain ⟨hy0_le, hy1_le, hy_sum⟩ := sphere_two_coord_bounds hy
  have hux := abs_max_sub_max_of_bounds (x 0) |x 1| hx1_le hx_sum
  have hvx := abs_max_sub_max_of_bounds (x 1) |x 0| hx0_le (by linarith only [hx_sum])
  have huy := abs_max_sub_max_of_bounds (y 0) |y 1| hy1_le hy_sum
  have hvy := abs_max_sub_max_of_bounds (y 1) |y 0| hy0_le (by linarith only [hy_sum])
  have hu_eq : max 0 ((x 0 - |x 1| + 1) / 2) - max 0 ((-x 0 - |x 1| + 1) / 2) =
      max 0 ((y 0 - |y 1| + 1) / 2) - max 0 ((-y 0 - |y 1| + 1) / 2) := by
    have h0 := congr_fun hxy 0
    have h2 := congr_fun hxy 2
    rw [circleSquareNet_eval_zero, circleSquareNet_eval_zero] at h0
    rw [circleSquareNet_eval_two, circleSquareNet_eval_two] at h2
    linarith only [h0, h2]
  have hv_eq : max 0 ((x 1 - |x 0| + 1) / 2) - max 0 ((-x 1 - |x 0| + 1) / 2) =
      max 0 ((y 1 - |y 0| + 1) / 2) - max 0 ((-y 1 - |y 0| + 1) / 2) := by
    have h1 := congr_fun hxy 1
    have h3 := congr_fun hxy 3
    rw [circleSquareNet_eval_one, circleSquareNet_eval_one] at h1
    rw [circleSquareNet_eval_three, circleSquareNet_eval_three] at h3
    linarith only [h1, h3]
  have habs_u : |max 0 ((x 0 - |x 1| + 1) / 2) - max 0 ((-x 0 - |x 1| + 1) / 2)| =
      |max 0 ((y 0 - |y 1| + 1) / 2) - max 0 ((-y 0 - |y 1| + 1) / 2)| := congr_arg abs hu_eq
  have habs_v : |max 0 ((x 1 - |x 0| + 1) / 2) - max 0 ((-x 1 - |x 0| + 1) / 2)| =
      |max 0 ((y 1 - |y 0| + 1) / 2) - max 0 ((-y 1 - |y 0| + 1) / 2)| := congr_arg abs hv_eq
  have hdiff : |x 0| - |x 1| = |y 0| - |y 1| := by
    linarith only [hux.1, hvx.1, huy.1, hvy.1, habs_u, habs_v]
  have hx_sq : |x 0| ^ 2 + |x 1| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]
    simpa [mem_euclideanUnitSphere_iff, Fin.sum_univ_two] using hx
  have hy_sq : |y 0| ^ 2 + |y 1| ^ 2 = 1 := by
    rw [sq_abs, sq_abs]
    simpa [mem_euclideanUnitSphere_iff, Fin.sum_univ_two] using hy
  have hsum_sq : (|x 0| + |x 1|) ^ 2 = (|y 0| + |y 1|) ^ 2 := by
    calc (|x 0| + |x 1|) ^ 2 = 2 * (|x 0| ^ 2 + |x 1| ^ 2) - (|x 0| - |x 1|) ^ 2 := by ring
      _ = 2 * (|y 0| ^ 2 + |y 1| ^ 2) - (|y 0| - |y 1|) ^ 2 := by rw [hx_sq, hy_sq, hdiff]
      _ = (|y 0| + |y 1|) ^ 2 := by ring
  have hsum_eq : |x 0| + |x 1| = |y 0| + |y 1| := by
    nlinarith only [hsum_sq, abs_nonneg (x 0), abs_nonneg (x 1),
      abs_nonneg (y 0), abs_nonneg (y 1)]
  have habs0 : |x 0| = |y 0| := by linarith only [hdiff, hsum_eq]
  have habs1 : |x 1| = |y 1| := by linarith only [hdiff, hsum_eq]
  have hpos0 : 0 < x 0 ↔ 0 < y 0 := by rw [← hux.2, hu_eq, huy.2]
  have hpos1 : 0 < x 1 ↔ 0 < y 1 := by rw [← hvx.2, hv_eq, hvy.2]
  ext i
  fin_cases i
  · exact coord_eq_of_abs_eq_of_pos_iff habs0 hpos0
  · exact coord_eq_of_abs_eq_of_pos_iff habs1 hpos1

/-- The restriction of `circleSquareNet.eval` to $S^1 \subset \mathbb{R}^2$ is a global
homeomorphism onto its image in $\mathbb{R}^4$. -/
theorem isHomeomorph_circleSquareNet_sphere :
    IsHomeomorph
      (Set.rangeFactorization ((euclideanUnitSphere 2).domRestrict circleSquareNet.eval)) := by
  rw [isHomeomorph_rangeFactorization_iff_isEmbedding]
  have : CompactSpace (euclideanUnitSphere 2) := compactSpace_euclideanUnitSphere 2
  have hcont : Continuous ((euclideanUnitSphere 2).domRestrict circleSquareNet.eval) :=
    circleSquareNet.continuous_eval.comp continuous_subtype_val
  have hinj : Function.Injective ((euclideanUnitSphere 2).domRestrict circleSquareNet.eval) :=
    fun x y hxy ↦ Subtype.ext (circleSquareNet_injOn_sphere x.2 y.2 hxy)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- **Counterexample to unguarded low-rank non-homeomorphism without nonempty interior**: the
unit circle $M = S^1 \subset \mathbb{R}^2$ has minimal embedding dimension $2$, and the 2-layer
ReLU network `circleSquareNet` ($\Phi^2 : \mathbb{R}^2 \to \mathbb{R}^4$) satisfies
$\Omega_1^2 \cap M = M$ with $1 < 2$, yet $\Phi^2|_M : M \to \Phi^2(M)$ is a homeomorphism. -/
theorem theorem2_circle_counterexample :
    let M : Set (Fin 2 → ℝ) := euclideanUnitSphere 2
    HasMinEmbeddingDim M ∧ (1 : ℕ) < 2 ∧
      circleSquareNet.rankRegion M 1 ∩ M = M ∧
      IsHomeomorph (Set.rangeFactorization (M.domRestrict circleSquareNet.eval)) :=
  ⟨hasMinEmbeddingDim_euclideanUnitSphere 1, Nat.one_lt_two,
    circleSquareNet_rankRegion_one_inter_eq, isHomeomorph_circleSquareNet_sphere⟩

/-! ### 4. Submanifold Low-Rank Intersection Corollaries and Boundary Counterexample -/

/-- For any subset $\mathcal{N} \subseteq \mathcal{M} \subseteq \mathbb{R}^m$ and global codeword
$J$, intersecting $\mathcal{N}$ with $C_J(\mathcal{M})$ yields $C_J(\mathcal{N})$. -/
theorem ReluNetwork.inter_globalCodewordRegion_eq_of_subset {m nK : ℕ}
    (net : ReluNetwork m nK) {M N : Set (Fin m → ℝ)} (hNM : N ⊆ M) (J : net.GlobalCodeword) :
    N ∩ net.globalCodewordRegion M J = net.globalCodewordRegion N J := by
  ext x
  simp only [Set.mem_inter_iff, mem_globalCodewordRegion_iff]
  exact ⟨fun ⟨hxN, _, hxJ⟩ ↦ ⟨hxN, hxJ⟩, fun ⟨hxN, hxJ⟩ ↦ ⟨hxN, hNM hxN, hxJ⟩⟩

/-- For any subset $\mathcal{N} \subseteq \mathcal{M} \subseteq \mathbb{R}^m$ and rank $n$,
intersecting $\mathcal{N}$ with $\Omega_n^K(\mathcal{M})$ yields $\Omega_n^K(\mathcal{N})$. -/
theorem ReluNetwork.inter_rankRegion_eq_of_subset {m nK : ℕ}
    (net : ReluNetwork m nK) {M N : Set (Fin m → ℝ)} (hNM : N ⊆ M) (n : ℕ) :
    N ∩ net.rankRegion M n = net.rankRegion N n := by
  ext x
  simp only [Set.mem_inter_iff, mem_rankRegion_iff]
  exact ⟨fun ⟨hxN, _, hxn⟩ ↦ ⟨hxN, hxn⟩, fun ⟨hxN, hxn⟩ ↦ ⟨hxN, hNM hxN, hxn⟩⟩

/-- **Submanifold low-rank non-homeomorphism (codeword-intersection form)**: if a submanifold
or subset $\mathcal{N} \subseteq \mathcal{M} \subseteq \mathbb{R}^m$ intersects a global codeword
region $C_J$ of rank $n < m$ in a subset $\mathcal{N} \cap C_J$ of minimal embedding dimension $m$,
then $\Phi^K|_{\mathcal{N}} : \mathcal{N} \to \Phi^K(\mathcal{N})$ is not a homeomorphism. -/
theorem not_isHomeomorph_submanifold_of_hasMinEmbeddingDim_inter_codeword {m nK : ℕ}
    (net : ReluNetwork m nK) {M N : Set (Fin m → ℝ)} (hNM : N ⊆ M)
    {n : ℕ} (hn : n < m) {J : net.GlobalCodeword}
    (hJ : (net.linearMatrixOfCodeword J).rank = n)
    (hinter : HasMinEmbeddingDim (N ∩ net.globalCodewordRegion M J)) :
    ¬ IsHomeomorph (Set.rangeFactorization (N.domRestrict net.eval)) := by
  rw [net.inter_globalCodewordRegion_eq_of_subset hNM J] at hinter
  exact not_isHomeomorph_of_globalCodewordRegion_rank_lt net subset_rfl hinter (hJ.symm ▸ hn)

/-- **Submanifold low-rank non-homeomorphism (interior-intersection form)**: if a submanifold or
subset $\mathcal{N} \subseteq \mathcal{M} \subseteq \mathbb{R}^m$ intersects a low-rank region
$\Omega_n^K$ ($n < m$) in a subset with nonempty interior in $\mathbb{R}^m$, then $\Phi^K$ is
neither injective on $\mathcal{N}$ nor a homeomorphism from $\mathcal{N}$ onto
$\Phi^K(\mathcal{N})$. -/
theorem not_injOn_and_not_isHomeomorph_submanifold_of_interior_inter_rankRegion_nonempty
    {m nK : ℕ} (net : ReluNetwork m nK) {M N : Set (Fin m → ℝ)} (hNM : N ⊆ M)
    {n : ℕ} (hn : n < m) (hinter : (interior (N ∩ net.rankRegion M n)).Nonempty) :
    ¬ Set.InjOn net.eval N ∧ ¬ IsHomeomorph (Set.rangeFactorization (N.domRestrict net.eval)) := by
  rw [net.inter_rankRegion_eq_of_subset hNM n] at hinter
  let S : Set (Fin m → ℝ) := net.rankRegion N n
  have hSN : S ⊆ N := net.rankRegion_subset N n
  have hΩS : net.rankRegion S n ∩ S = S := by
    ext x
    simp only [Set.mem_inter_iff, ReluNetwork.mem_rankRegion_iff, and_iff_right_iff_imp]
    intro hxS
    exact ⟨hxS, ((ReluNetwork.mem_rankRegion_iff net N n x).mp hxS).2⟩
  have hS := not_injOn_and_not_isHomeomorph_of_rankRegion_inter_eq net hinter hn hΩS
  exact ⟨fun hinj ↦ hS.1 (hinj.mono hSN),
    fun hhomeo ↦ hS.2 (isHomeomorph_domRestrict_of_subset hSN hhomeo)⟩

/-- If a submanifold or subset $\mathcal{N} \subseteq \mathcal{M} \subseteq \mathbb{R}^m$
intersects $\Omega_n^K$ ($n < m$) in a subset with nonempty interior in $\mathbb{R}^m$, then
$\Phi^K|_{\mathcal{N}} : \mathcal{N} \to \Phi^K(\mathcal{N})$ is not a homeomorphism. -/
theorem not_isHomeomorph_submanifold_of_interior_inter_rankRegion_nonempty
    {m nK : ℕ} (net : ReluNetwork m nK) {M N : Set (Fin m → ℝ)} (hNM : N ⊆ M)
    {n : ℕ} (hn : n < m) (hinter : (interior (N ∩ net.rankRegion M n)).Nonempty) :
    ¬ IsHomeomorph (Set.rangeFactorization (N.domRestrict net.eval)) :=
  (not_injOn_and_not_isHomeomorph_submanifold_of_interior_inter_rankRegion_nonempty
    net hNM hn hinter).2

/-- Explicit 1-layer affine map $L_1 : \mathbb{R}^1 \to \mathbb{R}^2$ with weight matrix
$W = \begin{pmatrix} 1 \\ -1 \end{pmatrix}$ and zero bias, whose ReLU evaluation splits
$x \in \mathbb{R}$ into $(\max\{0, x\}, \max\{0, -x\})$. -/
def absSplitLayer : AffineLayer 1 2 where
  weight := fun i _ ↦ if i = 0 then 1 else -1
  bias := 0

/-- The 1-layer ReLU network $\Phi^1 = T_1 : \mathbb{R}^1 \to \mathbb{R}^2$ built from
`absSplitLayer`. -/
def absSplitNet : ReluNetwork 1 2 := ReluNetwork.ofLayer absSplitLayer

@[simp] theorem absSplitNet_eval_zero (x : Fin 1 → ℝ) :
    absSplitNet.eval x 0 = max 0 (x 0) := by
  rw [absSplitNet, ReluNetwork.eval_ofLayer, reluLayerEval_apply_max]
  simp [absSplitLayer, Matrix.mulVec, dotProduct]

@[simp] theorem absSplitNet_eval_one (x : Fin 1 → ℝ) :
    absSplitNet.eval x 1 = max 0 (- x 0) := by
  rw [absSplitNet, ReluNetwork.eval_ofLayer, reluLayerEval_apply_max]
  simp [absSplitLayer, Matrix.mulVec, dotProduct, show (1 : Fin 2) ≠ 0 by decide]

/-- The linear reconstruction $(y_0, y_1) \mapsto y_0 - y_1$ recovers $x_0$ from
$\Phi^1(x) = (\max\{0, x_0\}, \max\{0, -x_0\})$ at every $x \in \mathbb{R}^1$. -/
theorem absSplitNet_eval_sub (x : Fin 1 → ℝ) :
    absSplitNet.eval x 0 - absSplitNet.eval x 1 = x 0 := by
  rw [absSplitNet_eval_zero, absSplitNet_eval_one]
  rcases le_total 0 (x 0) with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- At the boundary point $x = 0 \in \mathbb{R}^1$, both neurons of `absSplitNet` have
non-positive pre-activation, so the local linear matrix is $0$. -/
theorem absSplitNet_localMatrix_zero :
    absSplitNet.localMatrix (0 : Fin 1 → ℝ) = 0 := by
  have hcode : absSplitNet.layerCodeword (0 : Fin 1 → ℝ) = fun _ ↦ false := by
    ext k
    rw [absSplitNet, ReluNetwork.ofLayer_def, ReluNetwork.layerCodeword_snoc_eq_affineEval,
      ReluNetwork.eval_nil, activationCodeword_apply, AffineLayer.eval_apply, absSplitLayer]
    simp [Matrix.mulVec, dotProduct]
  have hdiag : diagCodeword (fun _ : Fin 2 ↦ false) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; rw [diagCodeword_apply_self, codewordToReal_apply]; simp
    · simp [diagCodeword_apply_ne _ hij]
  rw [absSplitNet, ReluNetwork.ofLayer_def, ReluNetwork.localMatrix_snoc,
    ReluNetwork.localMatrix_nil, Matrix.mul_one, ← ReluNetwork.ofLayer_def,
    ← absSplitNet, hcode, hdiag, Matrix.zero_mul]

/-- At $x = 0 \in \mathbb{R}^1$, the local rank of `absSplitNet` is $0 < 1$. -/
theorem absSplitNet_localRank_zero :
    absSplitNet.localRank (0 : Fin 1 → ℝ) = 0 := by
  rw [ReluNetwork.localRank_def, absSplitNet_localMatrix_zero, Matrix.rank_zero]

/-- The origin $0 \in \mathbb{R}^1$ belongs to the rank-$0$ region $\Omega_0^1$ of `absSplitNet`. -/
theorem zero_mem_rankRegion_absSplitNet :
    (0 : Fin 1 → ℝ) ∈ absSplitNet.rankRegion Set.univ 0 :=
  (ReluNetwork.mem_rankRegion_iff _ _ _ _).mpr ⟨Set.mem_univ 0, absSplitNet_localRank_zero⟩

/-- The evaluation map $\Phi^1 : \mathbb{R}^1 \to \mathbb{R}^2$ of `absSplitNet` is a global
topological embedding. -/
theorem isEmbedding_absSplitNet_eval : Topology.IsEmbedding absSplitNet.eval := by
  let g : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun y _ ↦ y 0 - y 1
  have hg_cont : Continuous g :=
    continuous_pi fun _ ↦ (continuous_apply 0).sub (continuous_apply 1)
  have hleft : Function.LeftInverse g absSplitNet.eval := by
    intro x
    ext i
    fin_cases i
    exact absSplitNet_eval_sub x
  exact hleft.isEmbedding hg_cont absSplitNet.continuous_eval

/-- **Counterexample to unguarded single-point boundary intersection in the submanifold
corollary**: for $m = 1$ and $\mathcal{M} = \mathcal{N} = \mathbb{R}^1$, both $\mathcal{M}$ and
$\mathcal{N}$ have minimal embedding dimension $1$, and $\mathcal{N}$ intersects the rank-$0$
region $\Omega_0^1$ ($n = 0 < 1 = m$) of `absSplitNet` at the boundary point $0 \in \mathbb{R}^1$,
yet $\Phi^1|_{\mathcal{N}} : \mathcal{N} \to \Phi^1(\mathcal{N})$ is a homeomorphism. -/
theorem corollary1_boundary_intersection_counterexample :
    let M : Set (Fin 1 → ℝ) := Set.univ
    let N : Set (Fin 1 → ℝ) := Set.univ
    HasMinEmbeddingDim M ∧ N ⊆ M ∧ HasMinEmbeddingDim N ∧ (0 : ℕ) < 1 ∧
      (N ∩ absSplitNet.rankRegion M 0).Nonempty ∧
      IsHomeomorph (Set.rangeFactorization (N.domRestrict absSplitNet.eval)) := by
  refine ⟨hasMinEmbeddingDim_univ 1, subset_rfl, hasMinEmbeddingDim_univ 1, Nat.zero_lt_one,
    ⟨0, Set.mem_univ 0, zero_mem_rankRegion_absSplitNet⟩, ?_⟩
  rw [isHomeomorph_rangeFactorization_iff_isEmbedding]
  exact isEmbedding_absSplitNet_eval.comp Topology.IsEmbedding.subtypeVal

end Papers.arxiv_2404_19710
