module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Filipovski, Darko Dimitrov, Martin
   Knor, and Riste Škrekovski, "Some results on $\sigma_{t}$-irregularity", arXiv:2411.04881 (v1),
   https://arxiv.org/abs/2411.04881. Original paper copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import Papers.arxiv_2411_04881.Defs

/-!
# $\sigma$-Irregularity Versus $\sigma_t$-Irregularity via Laplacian Eigenvalues and Conjectures

Formalizes Sections 5 and 6 of *Some results on $\sigma_t$-irregularity* (`arXiv:2411.04881v1`) by
Slobodan Filipovski, Darko Dimitrov, Martin Knor, and Riste Škrekovski:

1. **Laplacian and total pair-difference quadratic forms**: edge-sum representation
   $x^T L x = \sum_{uv \in E(G)} (x(u) - x(v))^2$ of `SimpleGraph.lapMatrix`, specialization to the
   degree vector giving $\sigma(G)$, nonconstant vector predicate `IsNonconstantVec`, and total
   pair-difference sum `pairSqSum` bridged to `Matrix.centeringProj` and $\sigma_t(G)$.
2. **Fiedler's extremal characterizations of $\mu_n$ and $\mu_2$**: pointwise Rayleigh bounds and
   exact `IsGreatest` / `IsLeast` attainment characterizations of `SimpleGraph.maxLapEigenvalue`
   and `SimpleGraph.algebraicConnectivity` over nonconstant vectors $x : V \to \mathbb{R}$.
3. **Spectral comparison bounds between $\sigma(G)$ and $\sigma_t(G)$**: upper bound
   $\sigma(G) \le \frac{\mu_n}{n}\,\sigma_t(G)$ via `SimpleGraph.maxLapEigenvalue` and connected
   upper bound $\sigma_t(G) \le \frac{n}{\mu_2}\,\sigma(G)$ via `SimpleGraph.algebraicConnectivity`
   (with explicit $\mu_2 > 0$ guard on nontrivial connected graphs).
4. **Characterization of $\sigma(G) = \sigma_t(G)$**: exact equivalence
   $\sigma(G) = \sigma_t(G) \iff \text{generalized complete } k\text{-partite}$, together with the
   inline characterizations for irregular bipartite graphs (`SimpleGraph.IsCompleteBipartite`) and
   trees (`SimpleGraph.starGraph`).
5. **Open conjectures and unconditionally verified cases**: exact `Prop` formulations of the
   connected triangle-free complete-bipartite maximization conjecture and the tree bound conjecture
   $\sigma_t(T) \le (n - 2)\,\sigma(T)$ (with equality iff $T \cong P_n$), together with
   unconditional proofs for $2 \le n \le 7$, all path graphs $P_n$, all star graphs $S_n$, and all
   trees of order $1 \le n \le 4$.

## Main declarations

- **Quadratic forms and nonconstant vectors**:
  `dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset`,
  `dotProduct_lapMatrix_mulVec_degree_eq_sigmaIrregularity`, `IsNonconstantVec`, `pairSqSum`,
  `pairSqSum_eq_card_mul_dotProduct_centeringProj`, `pairSqSum_pos_iff_isNonconstantVec`,
  `pairSqSum_degree_eq_sigmaTotalIrregularity`.
- **Fiedler's characterizations and spectral bounds**:
  `algebraicConnectivity_le_card_mul_lapMatrix_div_pairSqSum`,
  `card_mul_lapMatrix_div_pairSqSum_le_maxLapEigenvalue`,
  `isGreatest_maxLapEigenvalue_nonconstantVec`, `isLeast_algebraicConnectivity_nonconstantVec`,
  `Connected.isGreatest_maxLapEigenvalue_edgeSum`,
  `Connected.isLeast_algebraicConnectivity_edgeSum`,
  `sigmaIrregularity_le_maxLapEigenvalue_div_card_mul_sigmaTotalIrregularity`,
  `Connected.sigmaIrregularity_le_maxLapEigenvalue_div_card_mul_sigmaTotalIrregularity`,
  `Connected.algebraicConnectivity_pos`,
  `Connected.sigmaTotalIrregularity_le_card_div_algebraicConnectivity_mul_sigmaIrregularity`.
- **Equality $\sigma(G) = \sigma_t(G)$ and generalized complete $k$-partite characterizations**:
  `sigmaIrregularity_eq_sigmaTotalIrregularity_iff_isGeneralizedCompleteMultipartite`,
  `isGeneralizedCompleteMultipartite_iff_isCompleteBipartite_of_isBipartite`,
  `IsTree.isGeneralizedCompleteMultipartite_iff_exists_starGraph`.
- **Open conjectures and unconditionally proved special cases**:
  `TriangleFreeCompleteBipartiteMaxAt`, `TriangleFreeCompleteBipartiteMaxConjecture`,
  `triangleFreeCompleteBipartiteMaxAt_of_le_seven`, `TreeSigmaTotalBoundAt`,
  `TreeSigmaTotalBoundConjecture`,
  `sigmaTotalIrregularity_pathGraph_eq_sub_two_mul_sigmaIrregularity`,
  `sigmaTotalIrregularity_starGraph_le_sub_two_mul_sigmaIrregularity`,
  `sigmaTotalIrregularity_starGraph_eq_sub_two_mul_iff_iso_pathGraph`,
  `treeSigmaTotalBoundAt_of_le_four`.

## Source correspondence

- Section 5 (`\eqref{laplacian}`, `\eqref{relation}`, and inline characterizations at
  `main.tex:834-835`,
  `arXiv:2411.04881v1`): `dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset`,
  `dotProduct_lapMatrix_mulVec_degree_eq_sigmaIrregularity`,
  `isGreatest_maxLapEigenvalue_nonconstantVec`, `isLeast_algebraicConnectivity_nonconstantVec`,
  `Connected.isGreatest_maxLapEigenvalue_edgeSum`,
  `Connected.isLeast_algebraicConnectivity_edgeSum`,
  `Connected.sigmaIrregularity_le_maxLapEigenvalue_div_card_mul_sigmaTotalIrregularity`,
  `Connected.sigmaTotalIrregularity_le_card_div_algebraicConnectivity_mul_sigmaIrregularity`,
  `sigmaIrregularity_eq_sigmaTotalIrregularity_iff_isGeneralizedCompleteMultipartite`,
  `isGeneralizedCompleteMultipartite_iff_isCompleteBipartite_of_isBipartite`,
  `IsTree.isGeneralizedCompleteMultipartite_iff_exists_starGraph`.
- Section 6 (`\label{c1}` and `\label{conj}`, `arXiv:2411.04881v1`):
  `TriangleFreeCompleteBipartiteMaxAt`, `TriangleFreeCompleteBipartiteMaxConjecture`,
  `triangleFreeCompleteBipartiteMaxAt_of_le_seven`, `TreeSigmaTotalBoundAt`,
  `TreeSigmaTotalBoundConjecture`,
  `sigmaTotalIrregularity_pathGraph_eq_sub_two_mul_sigmaIrregularity`,
  `sigmaTotalIrregularity_starGraph_le_sub_two_mul_sigmaIrregularity`,
  `sigmaTotalIrregularity_starGraph_eq_sub_two_mul_iff_iso_pathGraph`,
  `treeSigmaTotalBoundAt_of_le_four`.

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2411_04881

/-! ### 1. Laplacian Quadratic Form and Total Pair-Difference Quadratic Form -/

section LaplacianQuadraticForms
variable {V : Type*}

private lemma sum_if_adj_eq_two_mul_sum_edgeFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    (∑ u : V, ∑ v : V, if G.Adj u v then w u v else 0) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e := by
  classical
  let f : Sym2 V → ℝ := Sym2.lift ⟨w, hw⟩
  have hdart : (∑ u : V, ∑ v : V, if G.Adj u v then w u v else 0) =
      ∑ d : G.Dart, f d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : G.Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg SimpleGraph.Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
      fun _ _ ↦ rfl
  have hfiber : ∑ d : G.Dart, f d.edge = 2 * ∑ e ∈ G.edgeFinset, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]), Finset.sum_const,
      G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), nsmul_eq_mul, Nat.cast_ofNat]
  exact hdart.trans hfiber

/-- Edge-sum identity $x^T L x = \sum_{uv \in E(G)} (x(u) - x(v))^2$ for the combinatorial graph
Laplacian `G.lapMatrix ℝ`. -/
theorem dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun _ _ ↦ by ring⟩ e := by
  rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ x,
    sum_if_adj_eq_two_mul_sum_edgeFinset G (fun u v ↦ (x u - x v) ^ 2) (fun _ _ ↦ by ring)]
  ring

/-- Directed-neighbor representation
$x^T L x = \frac{1}{2}\sum_{u \in V}\sum_{v \sim u} (x_u - x_v)^2$ of the Laplacian quadratic
form. -/
theorem dotProduct_lapMatrix_mulVec_eq_sum_neighborFinset_div_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      (∑ u : V, ∑ v ∈ G.neighborFinset u, (x u - x v) ^ 2) / 2 := by
  rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ x]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (Finset.ext fun v ↦ by simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

/-- Evaluating the Laplacian quadratic form $x^T L x$ at the degree vector $d(u) = \deg_G(u)$
yields `G.sigmaIrregularity`. -/
theorem dotProduct_lapMatrix_mulVec_degree_eq_sigmaIrregularity [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fun u : V ↦ (G.degree u : ℝ)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun u : V ↦ (G.degree u : ℝ)) =
      G.sigmaIrregularity := by
  rw [dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset, G.sigmaIrregularity_eq_sum_edgeFinset]

/-- Predicate asserting that a real vertex vector `x : V → ℝ` is nonconstant. -/
def IsNonconstantVec (x : V → ℝ) : Prop := ∃ u v : V, x u ≠ x v

/-- Definitional expansion of `IsNonconstantVec`. -/
theorem isNonconstantVec_def (x : V → ℝ) : IsNonconstantVec x ↔ ∃ u v : V, x u ≠ x v := by rfl

@[simp, grind =]
theorem isNonconstantVec_iff (x : V → ℝ) : IsNonconstantVec x ↔ ∃ u v : V, x u ≠ x v := by rfl

/-- The degree vector of a finite graph `G` is nonconstant if and only if `G` is irregular
(`¬ G.IsRegular`). -/
theorem isNonconstantVec_degree_iff_not_isRegular [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsNonconstantVec (fun u : V ↦ (G.degree u : ℝ)) ↔ ¬ G.IsRegular := by
  rw [isNonconstantVec_iff, SimpleGraph.isRegular_iff]
  cases isEmpty_or_nonempty V
  · exact ⟨fun ⟨u, _⟩ ↦ IsEmpty.elim ‹IsEmpty V› u,
      fun h ↦ (h ⟨0, fun u ↦ IsEmpty.elim ‹IsEmpty V› u⟩).elim⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨fun ⟨u, v, huv⟩ ⟨d, hd⟩ ↦ huv (by rw [hd u, hd v]), fun h ↦ ?_⟩
    by_contra! hall
    exact h ⟨G.degree v₀, fun u ↦ Nat.cast_injective (R := ℝ) (hall u v₀)⟩

/-- Total unordered pair-difference quadratic form
$\sum_{\{u, v\} \subseteq V} (x(u) - x(v))^2$ summed over `(⊤ : SimpleGraph V).edgeFinset`. -/
def pairSqSum [Fintype V] [DecidableEq V] (x : V → ℝ) : ℝ :=
  ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
    Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun _ _ ↦ by ring⟩ e

/-- Definitional expansion of `pairSqSum`. -/
theorem pairSqSum_def [Fintype V] [DecidableEq V] (x : V → ℝ) :
    pairSqSum x =
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun _ _ ↦ by ring⟩ e := by rfl

/-- Ordered-pair identity
$2\,\sum_{\{u,v\} \subseteq V} (x_u - x_v)^2 = \sum_{u,v \in V} (x_u - x_v)^2$. -/
theorem two_mul_pairSqSum_eq_sum_pairs [Fintype V] [DecidableEq V] (x : V → ℝ) :
    2 * pairSqSum x = ∑ u : V, ∑ v : V, (x u - x v) ^ 2 := by
  rw [pairSqSum_def,
    ← sum_if_adj_eq_two_mul_sum_edgeFinset (⊤ : SimpleGraph V)
      (fun u v ↦ (x u - x v) ^ 2) (fun _ _ ↦ by ring)]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rcases eq_or_ne u v with rfl | huv
  · simp
  · simp [huv]

/-- Every vector has nonnegative `pairSqSum`. -/
theorem pairSqSum_nonneg [Fintype V] [DecidableEq V] (x : V → ℝ) : 0 ≤ pairSqSum x := by
  have h2 : 0 ≤ 2 * pairSqSum x := by
    rw [two_mul_pairSqSum_eq_sum_pairs]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Centering-projection identity:
$\sum_{\{u,v\} \subseteq V} (x_u - x_v)^2 = |V| \cdot \|M x\|_2^2$, where $M$ is
`Matrix.centeringProj V`. -/
theorem pairSqSum_eq_card_mul_dotProduct_centeringProj [Fintype V] [DecidableEq V] (x : V → ℝ) :
    pairSqSum x =
      (Fintype.card V : ℝ) * ((Matrix.centeringProj V *ᵥ x) ⬝ᵥ (Matrix.centeringProj V *ᵥ x)) := by
  set y : V → ℝ := Matrix.centeringProj V *ᵥ x
  have hy_sum : ∑ u : V, y u = 0 := Matrix.sum_centeringProj_mulVec V x
  have hy_diff : ∀ u v : V, x u - x v = y u - y v := fun u v ↦ by
    simp only [y, Matrix.centeringProj_mulVec_apply]; ring
  have h2 := two_mul_pairSqSum_eq_sum_pairs x
  have hexp : ∑ u : V, ∑ v : V, (x u - x v) ^ 2 =
      ∑ u : V, ∑ v : V, (y u ^ 2 + y v ^ 2 - 2 * y u * y v) :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [hy_diff u v]; ring
  have hinner : ∀ u : V, ∑ v : V, (y u ^ 2 + y v ^ 2 - 2 * y u * y v) =
      (Fintype.card V : ℝ) * y u ^ 2 + (∑ v : V, y v ^ 2) - 2 * y u * ∑ v : V, y v := fun u ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [hexp, Finset.sum_congr rfl fun u _ ↦ hinner u] at h2
  simp only [hy_sum, mul_zero, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have hdot : y ⬝ᵥ y = ∑ u : V, y u ^ 2 := by simp [dotProduct, sq]
  rw [hdot]; linarith

/-- `pairSqSum x` is strictly positive if and only if `x` is nonconstant. -/
theorem pairSqSum_pos_iff_isNonconstantVec [Fintype V] [DecidableEq V] (x : V → ℝ) :
    0 < pairSqSum x ↔ IsNonconstantVec x := by
  have h2 : 0 < pairSqSum x ↔ 0 < 2 * pairSqSum x := ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  rw [h2, two_mul_pairSqSum_eq_sum_pairs, isNonconstantVec_iff]
  refine ⟨fun hpos ↦ ?_, fun ⟨u, v, huv⟩ ↦ ?_⟩
  · by_contra! hall
    have h0 : ∑ u : V, ∑ v : V, (x u - x v) ^ 2 = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by rw [hall u v, sub_self, sq]; ring
    linarith
  · have hinner : 0 < ∑ w : V, (x u - x w) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨v, Finset.mem_univ v, sq_pos_of_ne_zero (sub_ne_zero.mpr huv)⟩
    exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨u, Finset.mem_univ u, hinner⟩

/-- Evaluating `pairSqSum` at the degree vector $d(u) = \deg_G(u)$ yields
`G.sigmaTotalIrregularity`. -/
theorem pairSqSum_degree_eq_sigmaTotalIrregularity [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    pairSqSum (fun u : V ↦ (G.degree u : ℝ)) = G.sigmaTotalIrregularity := by
  rw [pairSqSum_def, G.sigmaTotalIrregularity_eq_sum_top_edgeFinset]

end LaplacianQuadraticForms

/-! ### 2. Fiedler's Extremal Characterizations of $\mu_n$ and $\mu_2$ -/

section FiedlerCharacterizations
variable {V : Type*}

private lemma centeringProj_dotProduct_lapMatrix_mulVec [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    (Matrix.centeringProj V *ᵥ x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (Matrix.centeringProj V *ᵥ x)) =
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, G.lapMatrix_mul_centeringProj, dotProduct_comm,
    ← (Matrix.isSymm_centeringProj V).dotProduct_mulVec_comm, Matrix.mulVec_mulVec,
    G.centeringProj_mul_lapMatrix, dotProduct_comm]

/-- Unconditional product-form Rayleigh sandwich for `G.algebraicConnectivity` and
`G.maxLapEigenvalue` valid for all vectors `x : V → ℝ`. -/
theorem lapMatrix_pairSqSum_sandwich [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    G.algebraicConnectivity * pairSqSum x ≤
        (Fintype.card V : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) ∧
      (Fintype.card V : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) ≤
        G.maxLapEigenvalue * pairSqSum x := by
  obtain ⟨hlo, hhi⟩ := G.lapMatrix_rayleigh_sandwich (Matrix.sum_centeringProj_mulVec V x)
  rw [centeringProj_dotProduct_lapMatrix_mulVec] at hlo hhi
  have hcard : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  rw [pairSqSum_eq_card_mul_dotProduct_centeringProj]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hlo hcard],
    by nlinarith [mul_le_mul_of_nonneg_left hhi hcard]⟩

/-- Lower Rayleigh bound $\mu_2 \le |V|\,(x^T L x) / \sum_{\{u,v\}} (x_u - x_v)^2$ for every
nonconstant vector `x : V → ℝ`. -/
theorem algebraicConnectivity_le_card_mul_lapMatrix_div_pairSqSum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : IsNonconstantVec x) :
    G.algebraicConnectivity ≤
      (Fintype.card V : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) / pairSqSum x :=
  (le_div_iff₀ ((pairSqSum_pos_iff_isNonconstantVec x).mpr hx)).mpr
    (lapMatrix_pairSqSum_sandwich G x).1

/-- Upper Rayleigh bound $|V|\,(x^T L x) / \sum_{\{u,v\}} (x_u - x_v)^2 \le \mu_n$ for every
nonconstant vector `x : V → ℝ`. -/
theorem card_mul_lapMatrix_div_pairSqSum_le_maxLapEigenvalue [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : IsNonconstantVec x) :
    (Fintype.card V : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) / pairSqSum x ≤ G.maxLapEigenvalue :=
  (div_le_iff₀ ((pairSqSum_pos_iff_isNonconstantVec x).mpr hx)).mpr
    (lapMatrix_pairSqSum_sandwich G x).2

private lemma nonconstant_and_ratio_of_zero_sum_eigenvector [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} {μ : ℝ}
    (hu_ne : u ≠ 0) (hu_sum : ∑ v : V, u v = 0) (heig : G.lapMatrix ℝ *ᵥ u = μ • u) :
    IsNonconstantVec u ∧
      (Fintype.card V : ℝ) * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)) / pairSqSum u = μ := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hu_ne
  have huu_pos : 0 < u ⬝ᵥ u := by
    have hsum : 0 < ∑ v : V, u v ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩
    simpa [dotProduct, sq] using hsum
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpair : pairSqSum u = (Fintype.card V : ℝ) * (u ⬝ᵥ u) := by
    rw [pairSqSum_eq_card_mul_dotProduct_centeringProj,
      Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero V hu_sum]
  have hnonconst : IsNonconstantVec u :=
    (pairSqSum_pos_iff_isNonconstantVec u).mp (hpair ▸ mul_pos hcard_pos huu_pos)
  refine ⟨hnonconst, ?_⟩
  rw [heig, dotProduct_smul, smul_eq_mul, hpair]
  have hne_denom : (Fintype.card V : ℝ) * (u ⬝ᵥ u) ≠ 0 := (mul_pos hcard_pos huu_pos).ne'
  calc (Fintype.card V : ℝ) * (μ * (u ⬝ᵥ u)) / ((Fintype.card V : ℝ) * (u ⬝ᵥ u))
      = μ * ((Fintype.card V : ℝ) * (u ⬝ᵥ u)) / ((Fintype.card V : ℝ) * (u ⬝ᵥ u)) := by ring
    _ = μ := mul_div_cancel_right₀ μ hne_denom

/-- Fiedler's maximum characterization of `G.maxLapEigenvalue` ($\mu_n$) as the greatest value of
$|V|\,(x^T L x) / \sum_{\{u,v\}} (x_u - x_v)^2$ over nonconstant vectors `x : V → ℝ`. -/
theorem isGreatest_maxLapEigenvalue_nonconstantVec [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGreatest
      {q : ℝ | ∃ x : V → ℝ, IsNonconstantVec x ∧
        q = (Fintype.card V : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) / pairSqSum x}
      G.maxLapEigenvalue := by
  refine ⟨?_, fun _ ⟨x, hx, hq⟩ ↦ hq ▸ card_mul_lapMatrix_div_pairSqSum_le_maxLapEigenvalue G hx⟩
  by_cases hmax0 : G.maxLapEigenvalue = 0
  · obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
    let u : V → ℝ := fun w ↦ if w = u₀ then 1 else 0
    have hu_nc : IsNonconstantVec u := ⟨u₀, v₀, by simp [u, huv₀.symm]⟩
    have hle := card_mul_lapMatrix_div_pairSqSum_le_maxLapEigenvalue G hu_nc
    have hnn : 0 ≤ (Fintype.card V : ℝ) * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)) / pairSqSum u := by
      have hpos : 0 < pairSqSum u := (pairSqSum_pos_iff_isNonconstantVec u).mpr hu_nc
      have hl_nn : 0 ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
        rw [dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset]
        exact Finset.sum_nonneg fun e _ ↦ by
          induction e using Sym2.ind with | _ a b => exact sq_nonneg _
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hl_nn) hpos.le
    exact ⟨u, hu_nc, by linarith⟩
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    let hH := G.isHermitian_lapMatrix ℝ
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i₀ : V := e ⟨0, hpos⟩
    let u : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
    have heig : G.lapMatrix ℝ *ᵥ u = G.maxLapEigenvalue • u := by
      have hm := hH.mulVec_eigenvectorBasis i₀
      have hev : hH.eigenvalues i₀ = G.maxLapEigenvalue := by
        rw [G.maxLapEigenvalue_def]; simp [hpos, Matrix.IsHermitian.eigenvalues, i₀, e]
      simpa [u, hev] using hm
    have hproj : Matrix.centeringProj V *ᵥ (G.lapMatrix ℝ *ᵥ u) = G.maxLapEigenvalue • u := by
      rw [Matrix.mulVec_mulVec, G.centeringProj_mul_lapMatrix, heig]
    have hsum0 := Matrix.sum_centeringProj_mulVec V (G.lapMatrix ℝ *ᵥ u)
    rw [hproj] at hsum0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_eq_zero] at hsum0
    obtain ⟨hnc, hrat⟩ := nonconstant_and_ratio_of_zero_sum_eigenvector G hu_ne
      (hsum0.resolve_left hmax0) heig
    exact ⟨u, hnc, hrat.symm⟩

/-- Fiedler's minimum characterization of `G.algebraicConnectivity` ($\mu_2$) as the least value of
$|V|\,(x^T L x) / \sum_{\{u,v\}} (x_u - x_v)^2$ over nonconstant vectors `x : V → ℝ`. -/
theorem isLeast_algebraicConnectivity_nonconstantVec [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast
      {q : ℝ | ∃ x : V → ℝ, IsNonconstantVec x ∧
        q = (Fintype.card V : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) / pairSqSum x}
      G.algebraicConnectivity := by
  refine ⟨?_, fun _ ⟨x, hx, hq⟩ ↦
    hq ▸ algebraicConnectivity_le_card_mul_lapMatrix_div_pairSqSum G hx⟩
  obtain ⟨u, hu1, hu_sum, heig⟩ := G.exists_unit_eigenvector_algebraicConnectivity
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
  obtain ⟨hnc, hrat⟩ := nonconstant_and_ratio_of_zero_sum_eigenvector G hu_ne hu_sum heig
  exact ⟨u, hnc, hrat.symm⟩

/-- Connected-graph edge-sum form of Fiedler's maximum characterization for `G.maxLapEigenvalue`:
$\mu_n = |V|\,\max_{x} \sum_{uv \in E(G)} (x_u - x_v)^2 / \sum_{\{u,v\} \subseteq V} (x_u - x_v)^2$.
-/
theorem Connected.isGreatest_maxLapEigenvalue_edgeSum [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (_hG : G.Connected) :
    IsGreatest
      {q : ℝ | ∃ x : V → ℝ, IsNonconstantVec x ∧
        q = (Fintype.card V : ℝ) *
          (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun _ _ ↦ by ring⟩ e) /
          pairSqSum x}
      G.maxLapEigenvalue := by
  convert isGreatest_maxLapEigenvalue_nonconstantVec G using 1
  ext q; simp_rw [dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset]

/-- Connected-graph edge-sum form of Fiedler's minimum characterization for
`G.algebraicConnectivity`:
$\mu_2 = |V|\,\min_{x} \sum_{uv \in E(G)} (x_u - x_v)^2 / \sum_{\{u,v\} \subseteq V} (x_u - x_v)^2$.
-/
theorem Connected.isLeast_algebraicConnectivity_edgeSum [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (_hG : G.Connected) :
    IsLeast
      {q : ℝ | ∃ x : V → ℝ, IsNonconstantVec x ∧
        q = (Fintype.card V : ℝ) *
          (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun _ _ ↦ by ring⟩ e) /
          pairSqSum x}
      G.algebraicConnectivity := by
  convert isLeast_algebraicConnectivity_nonconstantVec G using 1
  ext q; simp_rw [dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset]

end FiedlerCharacterizations

/-! ### 3. Spectral Comparison Bounds Between $\sigma(G)$ and $\sigma_t(G)$ -/

section SpectralIrregularityBounds
variable {V : Type*}

/-- Non-divisive upper bound $|V|\,\sigma(G) \le \mu_n\,\sigma_t(G)$ valid for every finite simple
graph `G`. -/
theorem card_mul_sigmaIrregularity_le_maxLapEigenvalue_mul_sigmaTotalIrregularity [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) * G.sigmaIrregularity ≤
      G.maxLapEigenvalue * G.sigmaTotalIrregularity := by
  classical
  have h := (lapMatrix_pairSqSum_sandwich G (fun u : V ↦ (G.degree u : ℝ))).2
  rwa [dotProduct_lapMatrix_mulVec_degree_eq_sigmaIrregularity,
    pairSqSum_degree_eq_sigmaTotalIrregularity] at h

/-- Upper bound $\sigma(G) \le \frac{\mu_n}{|V|}\,\sigma_t(G)$ relating `G.sigmaIrregularity` and
`G.sigmaTotalIrregularity` via `G.maxLapEigenvalue` on any nonempty finite vertex set, proved by
splitting into regular and irregular cases and applying Fiedler's bound to the degree vector. -/
theorem sigmaIrregularity_le_maxLapEigenvalue_div_card_mul_sigmaTotalIrregularity
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaIrregularity ≤
      G.maxLapEigenvalue / (Fintype.card V : ℝ) * G.sigmaTotalIrregularity := by
  classical
  by_cases hreg : G.IsRegular
  · rw [hreg.sigmaIrregularity_eq_zero, hreg.sigmaTotalIrregularity_eq_zero, mul_zero]
  · have hnc : IsNonconstantVec (fun u : V ↦ (G.degree u : ℝ)) :=
      (isNonconstantVec_degree_iff_not_isRegular G).mpr hreg
    have hpos_t : 0 < G.sigmaTotalIrregularity := by
      rw [← pairSqSum_degree_eq_sigmaTotalIrregularity]
      exact (pairSqSum_pos_iff_isNonconstantVec _).mpr hnc
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hb := card_mul_lapMatrix_div_pairSqSum_le_maxLapEigenvalue G hnc
    rw [dotProduct_lapMatrix_mulVec_degree_eq_sigmaIrregularity,
      pairSqSum_degree_eq_sigmaTotalIrregularity, div_le_iff₀ hpos_t] at hb
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hcard_pos).mpr hb

private lemma sigma_le_maxLap_div_card [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaIrregularity ≤
      G.maxLapEigenvalue / (Fintype.card V : ℝ) * G.sigmaTotalIrregularity :=
  sigmaIrregularity_le_maxLapEigenvalue_div_card_mul_sigmaTotalIrregularity G

/-- Connected-graph specialization: for every finite connected graph `G`,
$\sigma(G) \le \frac{\mu_n}{|V|}\,\sigma_t(G)$. -/
theorem Connected.sigmaIrregularity_le_maxLapEigenvalue_div_card_mul_sigmaTotalIrregularity
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.sigmaIrregularity ≤
      G.maxLapEigenvalue / (Fintype.card V : ℝ) * G.sigmaTotalIrregularity :=
  let _ := hG.nonempty
  sigma_le_maxLap_div_card G

/-- Positivity guard for the denominator in the algebraic-connectivity irregularity bound: every
connected graph on a nontrivial finite vertex type satisfies `0 < G.algebraicConnectivity`. -/
theorem Connected.algebraicConnectivity_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : 0 < G.algebraicConnectivity :=
  G.algebraicConnectivity_pos_iff_connected.mpr hG

/-- Non-divisive lower bound $\mu_2\,\sigma_t(G) \le |V|\,\sigma(G)$ valid for every finite simple
graph `G`. -/
theorem algebraicConnectivity_mul_sigmaTotalIrregularity_le_card_mul_sigmaIrregularity [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.algebraicConnectivity * G.sigmaTotalIrregularity ≤
      (Fintype.card V : ℝ) * G.sigmaIrregularity := by
  classical
  have h := (lapMatrix_pairSqSum_sandwich G (fun u : V ↦ (G.degree u : ℝ))).1
  rwa [dotProduct_lapMatrix_mulVec_degree_eq_sigmaIrregularity,
    pairSqSum_degree_eq_sigmaTotalIrregularity] at h

/-- Connected-graph upper bound $\sigma_t(G) \le \frac{|V|}{\mu_2}\,\sigma(G)$ on a nontrivial
finite vertex set, proved by splitting into regular and irregular cases and applying Fiedler's
algebraic-connectivity bound to the degree vector. -/
theorem Connected.sigmaTotalIrregularity_le_card_div_algebraicConnectivity_mul_sigmaIrregularity
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.sigmaTotalIrregularity ≤
      (Fintype.card V : ℝ) / G.algebraicConnectivity * G.sigmaIrregularity := by
  classical
  have hμ2 : 0 < G.algebraicConnectivity := Connected.algebraicConnectivity_pos hG
  by_cases hreg : G.IsRegular
  · rw [hreg.sigmaTotalIrregularity_eq_zero, hreg.sigmaIrregularity_eq_zero, mul_zero]
  · have hnc : IsNonconstantVec (fun u : V ↦ (G.degree u : ℝ)) :=
      (isNonconstantVec_degree_iff_not_isRegular G).mpr hreg
    have hpos_t : 0 < G.sigmaTotalIrregularity := by
      rw [← pairSqSum_degree_eq_sigmaTotalIrregularity]
      exact (pairSqSum_pos_iff_isNonconstantVec _).mpr hnc
    have hb := algebraicConnectivity_le_card_mul_lapMatrix_div_pairSqSum G hnc
    rw [dotProduct_lapMatrix_mulVec_degree_eq_sigmaIrregularity,
      pairSqSum_degree_eq_sigmaTotalIrregularity, le_div_iff₀ hpos_t] at hb
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hμ2).mpr hb

end SpectralIrregularityBounds

/-! ### 4. Equality $\sigma(G) = \sigma_t(G)$ and Generalized Complete $k$-Partite Graphs -/

section SigmaEqualsSigmaTotal
variable {V : Type*}

private lemma degree_eq_add_ncard_compl_of_part [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {P : Fin k → Set V}
    (huniv : (⋃ i, P i) = Set.univ)
    (hadj : ∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v)
    {i : Fin k} {r : ℕ} (hr : ∀ u ∈ P i, Set.ncard {v ∈ P i | G.Adj u v} = r)
    {u : V} (hu : u ∈ P i) :
    G.degree u = r + Set.ncard (P i)ᶜ := by
  have hunion : G.neighborSet u = {v ∈ P i | G.Adj u v} ∪ (P i)ᶜ := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff]
    refine ⟨fun huv ↦ ?_, fun hv ↦ ?_⟩
    · by_cases hvP : v ∈ P i
      · exact Or.inl ⟨hvP, huv⟩
      · exact Or.inr hvP
    · rcases hv with ⟨_, huv⟩ | hvP
      · exact huv
      · obtain ⟨j, hvj⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ v)
        exact hadj i j (fun h ↦ hvP (h ▸ hvj)) u hu v hvj
  have hdisj : Disjoint {v ∈ P i | G.Adj u v} (P i)ᶜ :=
    Set.disjoint_left.mpr fun _ hv hvc ↦ hvc hv.1
  rw [← G.ncard_neighborSet u, hunion, Set.ncard_union_eq hdisj, hr u hu]

/-- Exact characterization of $\sigma(G) = \sigma_t(G)$: for every finite simple graph `G`,
`G.sigmaIrregularity = G.sigmaTotalIrregularity` holds if and only if `G` is a generalized complete
$k$-partite graph (`IsGeneralizedCompleteMultipartite G`). -/
theorem sigmaIrregularity_eq_sigmaTotalIrregularity_iff_isGeneralizedCompleteMultipartite
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaIrregularity = G.sigmaTotalIrregularity ↔ IsGeneralizedCompleteMultipartite G := by
  classical
  rw [G.sigmaIrregularity_eq_sigmaTotalIrregularity_iff, isGeneralizedCompleteMultipartite_iff]
  simp only [isGeneralizedCompleteKPartite_iff]
  refine ⟨fun hnonadj ↦ ?_, fun ⟨k, P, _, _, _, huniv, hreg, hadj⟩ u v huv hnadj ↦ ?_⟩
  · let D : Finset ℕ := Finset.univ.image fun v ↦ G.degree v
    let eD : Fin #D ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
    let P : Fin #D → Finset V := fun i ↦ Finset.univ.filter fun v ↦ G.degree v = (eD i).1
    refine ⟨#D, fun i ↦ (P i : Set V), fun i ↦ Finset.finite_toSet (P i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (eD i).2
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro v hvi hvj
      have hi : G.degree v = (eD i).1 := (Finset.mem_filter.mp hvi).2
      have hj : G.degree v = (eD j).1 := (Finset.mem_filter.mp hvj).2
      exact hij (eD.injective (Subtype.ext (hi.symm.trans hj)))
    · ext v
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
      have hvD : G.degree v ∈ D := Finset.mem_image_of_mem (fun w ↦ G.degree w) (Finset.mem_univ v)
      exact ⟨eD.symm ⟨G.degree v, hvD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp⟩⟩
    · intro i
      refine ⟨(eD i).1 - #(Finset.univ \ P i), fun u hu ↦ ?_⟩
      have hu_deg : G.degree u = (eD i).1 := (Finset.mem_filter.mp hu).2
      have hset : {v : V | v ∈ (P i : Set V) ∧ G.Adj u v} =
          ((G.neighborFinset u ∩ P i : Finset V) : Set V) := by
        ext v; simp [and_comm]
      have hsdiff : G.neighborFinset u \ P i = Finset.univ \ P i := by
        ext v
        simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and,
          and_iff_right_iff_imp]
        intro hvP
        have hv_ne : G.degree v ≠ (eD i).1 := fun hd ↦
          hvP (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd⟩)
        by_contra hnadj
        exact hv_ne ((hnonadj u v (fun h ↦ hv_ne (h ▸ hu_deg)) hnadj).symm.trans hu_deg)
      have hcard_add := Finset.card_inter_add_card_sdiff (G.neighborFinset u) (P i)
      rw [hsdiff, G.card_neighborFinset_eq_degree, hu_deg] at hcard_add
      rw [hset, Set.ncard_coe_finset]; omega
    · intro i j hij u hu v hv
      have hu_deg : G.degree u = (eD i).1 := (Finset.mem_filter.mp hu).2
      have hv_deg : G.degree v = (eD j).1 := (Finset.mem_filter.mp hv).2
      have hdeg_ne : G.degree u ≠ G.degree v := by
        rw [hu_deg, hv_deg]; exact fun h ↦ hij (eD.injective (Subtype.ext h))
      by_contra hnadj
      exact hdeg_ne (hnonadj u v (fun h ↦ hdeg_ne (h ▸ rfl)) hnadj)
  · obtain ⟨i, hui⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ u)
    obtain ⟨j, hvj⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ v)
    have hij : i = j := by by_contra hne; exact hnadj (hadj i j hne u hui v hvj)
    subst hij
    obtain ⟨r, hr⟩ := hreg i
    rw [degree_eq_add_ncard_compl_of_part G huniv hadj hr hui,
      degree_eq_add_ncard_compl_of_part G huniv hadj hr hvj]

private lemma not_triangle_of_cliqueFree_three {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  classical
  let s : Finset V := {x, y, z}
  have hcard : #s = 3 := by simp [s, G.ne_of_adj hxy, G.ne_of_adj hyz, G.ne_of_adj hxz]
  have hclq : G.IsClique (s : Set V) := by
    intro a ha b hb hab
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact (hab rfl).elim | exact hxy | exact hxy.symm | exact hyz |
      exact hyz.symm | exact hxz | exact hxz.symm
  exact hcf s ⟨hclq, hcard⟩

/-- An irregular bipartite finite graph is a generalized complete $k$-partite graph if and only if
it is a complete bipartite graph (`G.IsCompleteBipartite`). -/
theorem isGeneralizedCompleteMultipartite_iff_isCompleteBipartite_of_isBipartite [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hB : G.IsBipartite) (hirr : ¬ G.IsRegular) :
    IsGeneralizedCompleteMultipartite G ↔ G.IsCompleteBipartite := by
  refine ⟨fun hGCM ↦ ?_,
    fun hCB ↦ isGeneralizedCompleteMultipartite_of_isCompleteMultipartite
      hCB.isCompleteMultipartite⟩
  rw [isGeneralizedCompleteMultipartite_iff] at hGCM
  obtain ⟨k, hGk⟩ := hGCM
  rw [isGeneralizedCompleteKPartite_iff] at hGk
  obtain ⟨P, -, hne, hdisj, huniv, hreg, hadj⟩ := hGk
  have hcf : G.CliqueFree 3 := hB.cliqueFree (by omega)
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hempty : (Set.univ : Set V) = ∅ := by simpa using huniv.symm
    have : IsEmpty V := ⟨fun v ↦ by have : v ∈ (∅ : Set V) := hempty ▸ Set.mem_univ v; exact this⟩
    exact hirr ⟨0, fun v ↦ IsEmpty.elim ‹IsEmpty V› v⟩
  have hk1 : k ≠ 1 := by
    rintro rfl
    have hP0 : P 0 = Set.univ := by ext v; simpa [Fin.exists_fin_one] using Set.ext_iff.mp huniv v
    obtain ⟨r, hr⟩ := hreg 0
    refine hirr ⟨r, fun u ↦ ?_⟩
    have hdeg := hr u (hP0 ▸ Set.mem_univ u)
    rw [hP0] at hdeg
    have hns : {v : V | v ∈ (Set.univ : Set V) ∧ G.Adj u v} = G.neighborSet u := by
      ext v; simp [SimpleGraph.mem_neighborSet]
    rwa [hns, G.ncard_neighborSet u] at hdeg
  have hk_le : k ≤ 2 := by
    by_contra! hk3
    obtain ⟨v₀, hv₀⟩ := hne ⟨0, by omega⟩
    obtain ⟨v₁, hv₁⟩ := hne ⟨1, by omega⟩
    obtain ⟨v₂, hv₂⟩ := hne ⟨2, by omega⟩
    exact not_triangle_of_cliqueFree_three hcf
      (hadj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) v₀ hv₀ v₁ hv₁)
      (hadj ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) v₁ hv₁ v₂ hv₂)
      (hadj ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) v₀ hv₀ v₂ hv₂)
  have hk2 : k = 2 := by omega
  subst hk2
  have hunion : P 0 ∪ P 1 = Set.univ := by
    ext v; simpa [Fin.exists_fin_two] using Set.ext_iff.mp huniv v
  have hind0 : ∀ u ∈ P 0, ∀ v ∈ P 0, ¬ G.Adj u v := fun u hu v hv huv ↦ by
    obtain ⟨w, hw⟩ := hne 1
    exact not_triangle_of_cliqueFree_three hcf huv
      (hadj 0 1 (by decide) v hv w hw) (hadj 0 1 (by decide) u hu w hw)
  have hind1 : ∀ u ∈ P 1, ∀ v ∈ P 1, ¬ G.Adj u v := fun u hu v hv huv ↦ by
    obtain ⟨w, hw⟩ := hne 0
    exact not_triangle_of_cliqueFree_three hcf huv
      (hadj 1 0 (by decide) v hv w hw) (hadj 1 0 (by decide) u hu w hw)
  rw [SimpleGraph.isCompleteBipartite_iff]
  refine ⟨P 0, P 1, hne 0, hne 1, hdisj (by decide), hunion, fun u v ↦ ⟨fun huv ↦ ?_, ?_⟩⟩
  · rcases (hunion ▸ Set.mem_univ u : u ∈ P 0 ∪ P 1) with hu0 | hu1 <;>
      rcases (hunion ▸ Set.mem_univ v : v ∈ P 0 ∪ P 1) with hv0 | hv1
    · exact (hind0 u hu0 v hv0 huv).elim
    · exact Or.inl ⟨hu0, hv1⟩
    · exact Or.inr ⟨hu1, hv0⟩
    · exact (hind1 u hu1 v hv1 huv).elim
  · rintro (⟨hu0, hv1⟩ | ⟨hu1, hv0⟩)
    · exact hadj 0 1 (by decide) u hu0 v hv1
    · exact hadj 1 0 (by decide) u hu1 v hv0

/-- A finite tree `T` is a generalized complete $k$-partite graph if and only if `T` equals
`SimpleGraph.starGraph c` for some center `c : V`. -/
theorem IsTree.isGeneralizedCompleteMultipartite_iff_exists_starGraph [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    IsGeneralizedCompleteMultipartite T ↔ ∃ c : V, T = SimpleGraph.starGraph c := by
  classical
  have := Fintype.ofFinite V
  rw [← sigmaIrregularity_eq_sigmaTotalIrregularity_iff_isGeneralizedCompleteMultipartite,
    hT.sigmaIrregularity_eq_sigmaTotalIrregularity_iff_exists_starGraph]

end SigmaEqualsSigmaTotal

/-! ### 5. Open Conjectures and Unconditionally Proved Special Cases -/

section ConjecturesAndSpecialCases

private lemma sigmaTotalIrregularity_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] :
    (completeBipartiteGraph α β).sigmaTotalIrregularity =
      (Fintype.card α : ℝ) * (Fintype.card β : ℝ) *
        ((Fintype.card α : ℝ) - (Fintype.card β : ℝ)) ^ 2 := by
  classical
  have hdegL : ∀ x : α, (completeBipartiteGraph α β).degree (Sum.inl x) = Fintype.card β :=
    fun x ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        show (completeBipartiteGraph α β).neighborFinset (Sum.inl x) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ from
          Finset.ext fun z ↦ by rcases z with z | z <;> simp,
        Finset.card_map, Finset.card_univ]
  have hdegR : ∀ y : β, (completeBipartiteGraph α β).degree (Sum.inr y) = Fintype.card α :=
    fun y ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        show (completeBipartiteGraph α β).neighborFinset (Sum.inr y) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ from
          Finset.ext fun z ↦ by rcases z with z | z <;> simp,
        Finset.card_map, Finset.card_univ]
  have h2 := (completeBipartiteGraph α β).two_mul_sigmaTotalIrregularity_eq_sum_pairs
  simp only [Fintype.sum_sum_type, hdegL, hdegR, sub_self, zero_pow two_ne_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

/-- Fixed-order assertion that among connected triangle-free graphs on `n` vertices, some complete
bipartite graph $K_{a,b}$ ($a, b \ge 1$, $a + b = n$) attains at least as large a
$\sigma_t$-irregularity. -/
def TriangleFreeCompleteBipartiteMaxAt (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → G.CliqueFree 3 →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
        ∀ [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj],
          G.sigmaTotalIrregularity ≤
            (completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity

/-- Definitional expansion of `TriangleFreeCompleteBipartiteMaxAt`. -/
theorem triangleFreeCompleteBipartiteMaxAt_def (n : ℕ) :
    TriangleFreeCompleteBipartiteMaxAt n ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → G.CliqueFree 3 →
          ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
            ∀ [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj],
              G.sigmaTotalIrregularity ≤
                (completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity := by rfl

/-- Simplification expansion of `TriangleFreeCompleteBipartiteMaxAt`. -/
@[simp, grind =] theorem triangleFreeCompleteBipartiteMaxAt_iff (n : ℕ) :
    TriangleFreeCompleteBipartiteMaxAt n ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → G.CliqueFree 3 →
        ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
          ∀ [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj],
            G.sigmaTotalIrregularity ≤
              (completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity := by rfl

/-- Open conjecture asserting that for every vertex count `n ≥ 2`, complete bipartite graphs
maximize $\sigma_t$-irregularity among connected triangle-free graphs on `n` vertices. -/
def TriangleFreeCompleteBipartiteMaxConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → TriangleFreeCompleteBipartiteMaxAt n

/-- Definitional expansion of `TriangleFreeCompleteBipartiteMaxConjecture`. -/
theorem triangleFreeCompleteBipartiteMaxConjecture_def :
    TriangleFreeCompleteBipartiteMaxConjecture ↔
      ∀ n : ℕ, 2 ≤ n → TriangleFreeCompleteBipartiteMaxAt n := by rfl

/-- Simplification expansion of `TriangleFreeCompleteBipartiteMaxConjecture`. -/
@[simp, grind =] theorem triangleFreeCompleteBipartiteMaxConjecture_iff :
    TriangleFreeCompleteBipartiteMaxConjecture ↔
      ∀ n : ℕ, 2 ≤ n → TriangleFreeCompleteBipartiteMaxAt n := by rfl

/-- Unconditional verification of `TriangleFreeCompleteBipartiteMaxAt n` for all `2 ≤ n ≤ 7`,
witnessed by the star complete bipartite graph $K_{1, n-1}$ via Nikiforov–Rousseau's triangle-free
degree-square bound. -/
theorem triangleFreeCompleteBipartiteMaxAt_of_le_seven {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7) :
    TriangleFreeCompleteBipartiteMaxAt n := by
  intro G _ hconn hcf
  refine ⟨1, n - 1, Nat.one_pos, by omega, by omega, fun {_} ↦ ?_⟩
  have hm_ge : n - 1 ≤ #G.edgeFinset := by
    classical
    obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
    have hT_edges := hT.card_edgeFinset; rw [Fintype.card_fin] at hT_edges
    have hmono := Finset.card_le_card (SimpleGraph.edgeFinset_mono hTG); omega
  have hM1 : G.firstZagrebIndex ≤ (#G.edgeFinset : ℝ) * (n : ℝ) := by
    rw [G.firstZagrebIndex_eq_sum_degree_sq]
    have hnr := hcf.sum_sq_degree_le (r := 2) (by omega)
    rw [Fintype.card_fin] at hnr; linarith
  have hsig : G.sigmaTotalIrregularity ≤
      (#G.edgeFinset : ℝ) * ((n : ℝ) ^ 2 - 4 * (#G.edgeFinset : ℝ)) := by
    rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub, Fintype.card_fin]
    nlinarith [mul_le_mul_of_nonneg_left hM1 (Nat.cast_nonneg n)]
  rw [sigmaTotalIrregularity_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let m : ℝ := (#G.edgeFinset : ℝ)
  have hident : 1 * ((n : ℝ) - 1) * (1 - ((n : ℝ) - 1)) ^ 2 - m * ((n : ℝ) ^ 2 - 4 * m) =
      (m - ((n : ℝ) - 1)) * (4 * (m - (n : ℝ)) + ((7 - (n : ℝ)) * ((n : ℝ) - 1) + 3)) := by ring
  rcases eq_or_lt_of_le hm_ge with hm_eq | hm_gt
  · have hm_real : m = (n : ℝ) - 1 := by
      dsimp [m]; rw [← hm_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith [show 1 * ((n : ℝ) - 1) * (1 - ((n : ℝ) - 1)) ^ 2 - m * ((n : ℝ) ^ 2 - 4 * m) = 0 by
      rw [hident, hm_real, sub_self, zero_mul]]
  · have hm_n : (n : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    have hn7_r : (n : ℝ) ≤ 7 := by exact_mod_cast hn7
    have hdiff_nn : 0 ≤ (m - ((n : ℝ) - 1)) *
        (4 * (m - (n : ℝ)) + ((7 - (n : ℝ)) * ((n : ℝ) - 1) + 3)) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith

/-- Fixed-order assertion that every `n`-vertex tree `T` satisfies
$\sigma_t(T) \le (n - 2)\,\sigma(T)$, with equality if and only if $T \cong P_n$. -/
def TreeSigmaTotalBoundAt (n : ℕ) : Prop :=
  ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
    T.sigmaTotalIrregularity ≤ ((n : ℝ) - 2) * T.sigmaIrregularity ∧
      (T.sigmaTotalIrregularity = ((n : ℝ) - 2) * T.sigmaIrregularity ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))

/-- Definitional expansion of `TreeSigmaTotalBoundAt`. -/
theorem treeSigmaTotalBoundAt_def (n : ℕ) :
    TreeSigmaTotalBoundAt n ↔
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
        T.sigmaTotalIrregularity ≤ ((n : ℝ) - 2) * T.sigmaIrregularity ∧
          (T.sigmaTotalIrregularity = ((n : ℝ) - 2) * T.sigmaIrregularity ↔
            Nonempty (T ≃g SimpleGraph.pathGraph n)) := by rfl

/-- Simplification expansion of `TreeSigmaTotalBoundAt`. -/
@[simp, grind =] theorem treeSigmaTotalBoundAt_iff (n : ℕ) :
    TreeSigmaTotalBoundAt n ↔
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
        T.sigmaTotalIrregularity ≤ ((n : ℝ) - 2) * T.sigmaIrregularity ∧
          (T.sigmaTotalIrregularity = ((n : ℝ) - 2) * T.sigmaIrregularity ↔
            Nonempty (T ≃g SimpleGraph.pathGraph n)) := by rfl

/-- Open conjecture asserting `TreeSigmaTotalBoundAt n` for every positive vertex count `n ≥ 1`. -/
def TreeSigmaTotalBoundConjecture : Prop := ∀ n : ℕ, 1 ≤ n → TreeSigmaTotalBoundAt n

/-- Definitional expansion of `TreeSigmaTotalBoundConjecture`. -/
theorem treeSigmaTotalBoundConjecture_def :
    TreeSigmaTotalBoundConjecture ↔ ∀ n : ℕ, 1 ≤ n → TreeSigmaTotalBoundAt n := by rfl

/-- Simplification expansion of `TreeSigmaTotalBoundConjecture`. -/
@[simp, grind =] theorem treeSigmaTotalBoundConjecture_iff :
    TreeSigmaTotalBoundConjecture ↔ ∀ n : ℕ, 1 ≤ n → TreeSigmaTotalBoundAt n := by rfl

/-- For every `n : ℕ`, the path graph `SimpleGraph.pathGraph n` satisfies the exact equality
$\sigma_t(P_n) = (n - 2)\,\sigma(P_n)$. -/
theorem sigmaTotalIrregularity_pathGraph_eq_sub_two_mul_sigmaIrregularity (n : ℕ) :
    (SimpleGraph.pathGraph n).sigmaTotalIrregularity =
      ((n : ℝ) - 2) * (SimpleGraph.pathGraph n).sigmaIrregularity :=
  SimpleGraph.sigmaTotalIrregularity_pathGraph n

/-- Every finite star graph `SimpleGraph.starGraph r` satisfies the tree conjecture inequality
$\sigma_t(S_n) \le (n - 2)\,\sigma(S_n)$. -/
theorem sigmaTotalIrregularity_starGraph_le_sub_two_mul_sigmaIrregularity
    {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (SimpleGraph.starGraph r).sigmaTotalIrregularity ≤
      ((Fintype.card V : ℝ) - 2) * (SimpleGraph.starGraph r).sigmaIrregularity := by
  rw [sigmaTotalIrregularity_starGraph, sigmaIrregularity_starGraph]
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · rw [← hn1]; norm_num
  · have hn2' : 2 ≤ Fintype.card V := hn2
    rcases eq_or_lt_of_le hn2' with hn2_eq | hn3
    · rw [← hn2_eq]; norm_num
    · have hn3_r : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn3
      have hdiff : ((Fintype.card V : ℝ) - 2) *
            (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2) -
          ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 =
          ((Fintype.card V : ℝ) - 3) * ((Fintype.card V : ℝ) - 1) *
            ((Fintype.card V : ℝ) - 2) ^ 2 := by ring
      have hnn : 0 ≤ ((Fintype.card V : ℝ) - 3) * ((Fintype.card V : ℝ) - 1) *
          ((Fintype.card V : ℝ) - 2) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      linarith

/-- A star graph `SimpleGraph.starGraph r` on `Fin n` attains
$\sigma_t(S_n) = (n - 2)\,\sigma(S_n)$ if and only if $S_n \cong P_n$ (equivalently $n \le 3$). -/
theorem sigmaTotalIrregularity_starGraph_eq_sub_two_mul_iff_iso_pathGraph {n : ℕ} (r : Fin n) :
    (SimpleGraph.starGraph r).sigmaTotalIrregularity =
        ((n : ℝ) - 2) * (SimpleGraph.starGraph r).sigmaIrregularity ↔
      Nonempty (SimpleGraph.starGraph r ≃g SimpleGraph.pathGraph n) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · rw [sigmaTotalIrregularity_starGraph, sigmaIrregularity_starGraph, Fintype.card_fin] at heq
    have hn_le : n ≤ 3 := by
      by_contra! hn4
      have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hpos : 0 < ((n : ℝ) - 3) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 :=
        mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))
      linarith [show ((n : ℝ) - 2) * (((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2) -
        ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 =
        ((n : ℝ) - 3) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 by ring]
    have hiso := (SimpleGraph.isTree_starGraph r).nonempty_iso_pathGraph_of_degree_le_two fun u ↦ by
      have hlt := (SimpleGraph.starGraph r).degree_lt_card_verts u
      rw [Fintype.card_fin] at hlt; omega
    rwa [Fintype.card_fin] at hiso
  · rw [e.sigmaTotalIrregularity_eq, e.sigmaIrregularity_eq,
      SimpleGraph.sigmaTotalIrregularity_pathGraph]

/-- Unconditional verification of `TreeSigmaTotalBoundAt n` for all `n ≤ 4` (including all
`1 ≤ n ≤ 4`). -/
theorem treeSigmaTotalBoundAt_of_le_four {n : ℕ} (hn : n ≤ 4) : TreeSigmaTotalBoundAt n := by
  intro T _ hT
  by_cases hdeg2 : ∀ u : Fin n, T.degree u ≤ 2
  · obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2
    rw [Fintype.card_fin] at e
    have heq : T.sigmaTotalIrregularity = ((n : ℝ) - 2) * T.sigmaIrregularity := by
      rw [e.sigmaTotalIrregularity_eq, e.sigmaIrregularity_eq,
        SimpleGraph.sigmaTotalIrregularity_pathGraph]
    exact ⟨heq.le, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ heq⟩⟩
  · push Not at hdeg2; obtain ⟨c, hc⟩ := hdeg2
    have hlt := T.degree_lt_card_verts c; rw [Fintype.card_fin] at hlt
    have hn4 : n = 4 := by omega
    subst hn4
    have hc3 : T.degree c = 3 := by omega
    have hsub : T.neighborFinset c ⊆ Finset.univ.erase c := fun v hv ↦
      Finset.mem_erase.mpr
        ⟨(T.ne_of_adj ((T.mem_neighborFinset c v).mp hv)).symm, Finset.mem_univ v⟩
    have hcard : #(Finset.univ.erase c) ≤ #(T.neighborFinset c) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin,
        T.card_neighborFinset_eq_degree, hc3]
    have huniv_eq : T.neighborFinset c = Finset.univ.erase c :=
      Finset.eq_of_subset_of_card_le hsub hcard
    have huniv : T.IsUniversal c := fun v hvc ↦
      (T.mem_neighborFinset c v).mp
        (by rw [huniv_eq]; exact Finset.mem_erase.mpr ⟨hvc.symm, Finset.mem_univ v⟩)
    have hstar : T = SimpleGraph.starGraph c :=
      SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three huniv
        hT.isAcyclic.cliqueFree_three
    let iso : T ≃g SimpleGraph.starGraph c :=
      { toEquiv := Equiv.refl (Fin 4), map_rel_iff' := by simp [hstar] }
    rw [iso.sigmaTotalIrregularity_eq, iso.sigmaIrregularity_eq]
    refine ⟨?_, ?_⟩
    · simpa [Fintype.card_fin] using
        sigmaTotalIrregularity_starGraph_le_sub_two_mul_sigmaIrregularity c
    · rw [sigmaTotalIrregularity_starGraph_eq_sub_two_mul_iff_iso_pathGraph]
      exact ⟨fun ⟨ep⟩ ↦ ⟨iso.trans ep⟩, fun ⟨ep⟩ ↦ ⟨iso.symm.trans ep⟩⟩

end ConjecturesAndSpecialCases

end Papers.arxiv_2411_04881
